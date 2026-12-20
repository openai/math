module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Separation

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.M OAI.NumberTheory.HeckeWeil.M.Gauss Set MeasureTheory

/-- `D` indexes possible global targets. Each scene only uses a subset. -/
structure Scene (K D : Type*) where
  keys : Set K
  event : Set (Sample K)
  uses : Set D
  read : D → RV K

variable {K D Y : Type*} [Flags Y]
  {G : K → Y} {s : Scene K D}
  {aim : D → K} {hi : ℝ}

def Scene.hit (s : Scene K D) (hi : ℝ) (d : D) : Set (Sample K) :=
  {ω | hi ≤ s.read d ω}

structure Scene.Win (s : Scene K D) (G : K → Y) (aim : D → K) (hi : ℝ) : Prop where
  extend (k) : ∃ W : Plane G, s.keys ⊆ W.keys ∧ k ∈ W.keys
  meas : MeasurableSet[fields s.keys] s.event
  sees {d} : d ∈ s.uses → Measurable[fields s.keys] (s.read d)
  win : ∀ ω ∈ s.event, ∃ d ∈ s.uses, ω ∈ s.hit hi d
  decode {d} : d ∈ s.uses → ∀ W : Plane G, s.keys ⊆ W.keys → aim d ∈ W.keys →
    ∀ᵐ ω ∂W.P, s.read d ω = ω (aim d)

namespace Scene.Win

variable (win : s.Win G aim hi)
include win

lemma hit_meas {d} (hd : d ∈ s.uses) : MeasurableSet[fields s.keys] (s.hit hi d) :=
  measurableSet_le measurable_const (win.sees hd)

variable (V : Plane G) (hv : s.keys ⊆ V.keys)
include hv

lemma transfer_cov {d} (hd : d ∈ s.uses) {k} (hk : k ∈ s.keys) :
    V.c (coord k) (s.read d) = pair (G k) (G (aim d)) := by
  obtain ⟨W, hw, h⟩ := win.extend (aim d)
  rw [cov_agree V W hv hw (x := coord k) (fields_eval hk) (win.sees hd),
    ← W.cov (hw hk) h, ← Model.moment_eq, ← Model.moment_eq]
  apply integral_congr_ae
  filter_upwards [win.decode hd W hw h] with ω e
  exact congrArg (_ * ·) e

lemma variance {d} (hd : d ∈ s.uses) :
    V.c (s.read d) (s.read d) = size (G (aim d)) ^ 2 := by
  obtain ⟨W, hw, h⟩ := win.extend (aim d)
  rw [cov_agree V W hv hw (win.sees hd) (win.sees hd),
    ← W.var h, ← Model.moment_eq, ← Model.moment_eq]
  exact integral_congr_ae ((win.decode hd W hw h).mono (fun ω e => congrArg (fun z => z * z) e))

lemma gets [Fintype D] {P : Obj Y}
    (sub : ∀ d, cut (G (aim d)) hi ≤ P)
    {N : Obj Y} {loss} (read : Reads G V.keys N loss) :
    (hunt G P N).Gets s.keys (fun t => V.P.real ((t ∩ s.event) \ loss)) := by
  classical
  refine gets_cover (p := fun t => V.P.real (t \ loss)) ((Charge.measure _).restrict lossᶜ)
    s.uses.toFinset (s.hit hi) (fun d hd => win.hit_meas (mem_toFinset.mp hd)) ?_ win.meas
    (by simpa using win.win)
  intro d hd
  replace hd := mem_toFinset.mp hd
  obtain ⟨W, hw, h⟩ := win.extend (aim d)
  refine hunt_gets_win W V (sub d) (.cut h hi) read hw hv
    (win.hit_meas hd) ?_ (win.hit_meas hd) Subset.rfl
  filter_upwards [win.decode hd W hw h] with ω e
  exact congrArg (hi ≤ ·) e

end Scene.Win

/-- A threshold event. -/
def tall (k : K) (t : ℝ) : Set (Sample K) := {ω | t ≤ ω k}

lemma tall_meas (k : K) (t : ℝ) : MeasurableSet (tall k t) :=
  measurableSet_le measurable_const (measurable_pi_apply _)

/-- Condition on scene-weight lower bound. -/
def Scene.Weight (s : Scene K D) (G : K → Y) (w : ℝ) : Prop :=
  ∀ (V : Plane G), s.keys ⊆ V.keys → w ≤ V.P.real s.event

/-- Upper bound on scene covariance against test key. -/
def Scene.Cap (s : Scene K D) (G : K → Y) (k : K) (m q : ℝ) : Prop :=
  ∀ (V : Plane G), s.keys ⊆ V.keys → k ∈ V.keys →
    ∀ d ∈ s.uses, V.c (s.read d) (coord k) ≤ m * q

/-- Tail-bound parameters, to use with a family of scenes.
`t` is tilt rate for decoded score.
`σ` is target standard deviation, `m` a normalization for target/test
covariance, with Λ the corresponding threshold scale.
`b` bounds test score variance. `δ` is slack in the test threshold.
-/
structure Intent (G : K → Y) (P : Obj Y) (aim : D → K)
    (hi t σ m Λ : ℝ) : Prop where
  one : total (Obj Y) = 1
  sub (d) : cut (G (aim d)) hi ≤ P
  sigma (d) : size (G (aim d)) = σ
  nonneg : 0 ≤ t
  scale : Λ = t * m
  pos : 0 < Λ

def err (hi t σ Λ b δ : ℝ) : ℝ :=
  Real.exp ((t ^ 2 * σ ^ 2 + b) / 2 - t * hi - Λ * δ)

namespace Intent

variable {P : Obj Y} {t σ m Λ b δ : ℝ}

/-- Shift reflecting tilt by t times the transcript score plus the test score.
Crucially, this shift only depends on test and actual target, not on the transcript:
we only need it correct on the keys used by that transcript. -/
def drift (G : K → Y) (aim : D → K) (t : ℝ) (k : K) (d : D) : Sample K :=
  fun i => t * pair (G i) (G (aim d)) + pair (G i) (G k)

variable (h : Intent G P aim hi t σ m Λ)
include h

lemma error_one (win : s.Win G aim hi)
    {q r : ℝ} {k : K} (cap : s.Cap G k m q) (var : size (G k) ^ 2 ≤ b)
    (V : Plane G) (hv : s.keys ⊆ V.keys) (hk : k ∈ V.keys) (le : q + δ ≤ r)
    (d : D) (hd : d ∈ s.uses) :
    V.P.real (s.event ∩ tall k (Λ * r) ∩ s.hit hi d) ≤
      err hi t σ Λ b δ * V.P.real ((fun ω => ω + drift G aim t k d) ⁻¹' s.event) := by
  refine V.upper (t • s.read d + coord k) ?_ ?_ ?_
  · exact ((fields_le_full _ win.meas).inter (tall_meas _ _)).inter
      (fields_le_full _ (win.hit_meas hd))
  · rintro ω ⟨⟨_, tall⟩, hit⟩
    change Λ * r ≤ (coord k) ω at tall
    change hi ≤ s.read d ω at hit
    have cross := mul_le_mul_of_nonneg_left (cap V hv hk d hd) h.nonneg
    rw [← mul_assoc, ← h.scale] at cross
    simp only [Model.c_add_left, Model.c_add_right, Model.c_smul_left, Model.c_smul_right,
      V.symm (coord k) (s.read d), V.var hk, win.variance V hv hd, h.sigma, RV.add_eval,
      RV.smul_eval]
    linarith only [tall, cross, var, mul_le_mul_of_nonneg_left le h.pos.le,
      mul_le_mul_of_nonneg_left hit h.nonneg]
  · intro ω hω
    apply mem_of_same win.meas _ hω.1.1
    intro i hi'
    simp only [Model.shift, Model.c_add_right, Model.c_smul_right,
      win.transfer_cov V hv hd hi', V.cov (hv hi') hk]
    rfl

variable [Fintype D]

lemma error_scene (win : s.Win G aim hi)
    {q : ℝ} {k : K} (cap : s.Cap G k m q) (var : size (G k) ^ 2 ≤ b)
    {w : ℝ} (wt : s.Weight G w)
    (V : Plane G) (hv : s.keys ⊆ V.keys) (hk : k ∈ V.keys) (r : ℝ) :
    (Ioi (q + δ)).indicator (fun _ => w) r ≤
      V.P.real (s.event \ tall k (Λ * r)) +
      err hi t σ Λ b δ * ∑ d, V.P.real ((fun ω => ω + drift G aim t k d) ⁻¹' s.event) := by
  classical
  have nn : 0 ≤ err hi t σ Λ b δ := (Real.exp_pos _).le
  by_cases le : q + δ < r
  · rw [indicator_of_mem (mem_Ioi.mpr le), add_comm, Finset.mul_sum]
    apply (wt V hv).trans
    rw [← measureReal_inter_add_sdiff (tall_meas k (Λ * r))]
    apply add_le_add_left
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ s.uses.toFinset) (fun _ _ _ => mul_nonneg nn measureReal_nonneg))
    refine le_trans ?_ (Finset.sum_le_sum (fun d hd => h.error_one win cap var V hv hk le.le d
      (mem_toFinset.mp hd)))
    apply le_trans _ (measureReal_biUnion_finset_le _ _)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    obtain ⟨d, hd, m⟩ := win.win _ hω.1
    exact mem_iUnion₂.mpr ⟨d, mem_toFinset.mpr hd, hω, m⟩
  · rw [indicator_of_notMem (show r ∉ Ioi (q + δ) from le)]
    positivity

variable {I : Type*} [Fintype I] {S : I → Scene K D} {q w : I → ℝ}
  (sep : Separates (fun i => (S i).keys) (fun i => (S i).event))
  (win : ∀ i, (S i).Win G aim hi)
  (wt : ∀ i, (S i).Weight G (w i))

include sep win wt

lemma point {k : K} (cap : ∀ i, (S i).Cap G k m (q i))
    (var : size (G k) ^ 2 ≤ b) (r : ℝ) :
    (∑ i, (Ioi (q i + δ)).indicator (fun _ => w i) r) ≤
      gap P (cut (G k) (Λ * r)) + err hi t σ Λ b δ * Fintype.card D := by
  choose V hv hk using fun i => (win i).extend k
  apply (Finset.sum_le_sum fun i _ =>
    h.error_scene (win i) (cap i) var (wt i) (V i) (hv i) (hk i) r).trans
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · exact sep.sum_le_gap (fun i e => (V i).P.real (e \ tall k (Λ * r)))
      (fun _ => (Charge.measure _).restrict _)
      (fun i => (win i).gets _ (hv i) h.sub (.cut (hk i) _)) _
  · rw [← Finset.mul_sum, Finset.sum_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (Finset.sum_le_sum fun d _ => (sep.translate (drift G aim t k d)).sum_mass V hv
      (fun i => measurable_translate _ _ (win i).meas) _).trans ?_
    simp [h.one]

lemma two {f g : K}
    (cf : ∀ i, (S i).Cap G f m (q i))
    (cg : ∀ i, (S i).Cap G g m (q i))
    (vf : size (G f) ^ 2 ≤ b)
    (vg : size (G g) ^ 2 ≤ b)
    {l a u : ℝ} (la : l ≤ a) (au : a ≤ u) (floor : ∀ i, l ≤ q i + δ) :
    ∑ i, w i * max (u - (q i + δ)) 0 ≤
      (∫ r in l..a, gap P (cut (dil Λ⁻¹ (G f)) r)) +
      (∫ r in a..u, gap P (cut (dil Λ⁻¹ (G g)) r)) +
      (u - l) * (err hi t σ Λ b δ * Fintype.card D) := by
  let piece i := (Ioi (q i + δ)).indicator (fun _ => w i)
  let C := err hi t σ Λ b δ * Fintype.card D
  have one {x y} (i) : IntervalIntegrable (piece i) volume x y :=
    intervalIntegrable_iff.mpr
      ((intervalIntegrable_iff.mp intervalIntegrable_const).indicator measurableSet_Ioi)
  have all {x y} : IntervalIntegrable (fun r => ∑ i, piece i r) volume x y := by
    simpa only [← Finset.sum_apply] using
      IntervalIntegrable.sum Finset.univ (fun i _ => one (x := x) (y := y) i)
  have bound {k} (cap : ∀ i, (S i).Cap G k m (q i)) (var : size (G k) ^ 2 ≤ b)
      {x y} (le : x ≤ y) :
      (∫ r in x..y, ∑ i, piece i r) ≤
        (∫ r in x..y, gap P (cut (dil Λ⁻¹ (G k)) r)) + (y - x) * C := by
    have m : Monotone (fun r => gap P (cut (dil Λ⁻¹ (G k)) r)) :=
      fun _ _ h => gap_mono le_rfl ((isFil_cut _).anti h)
    rw [← smul_eq_mul, ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_add m.intervalIntegrable intervalIntegrable_const]
    refine intervalIntegral.integral_mono_on le all
      (m.intervalIntegrable.add intervalIntegrable_const) (fun r _ => ?_)
    rw [cut_dil (inv_pos.mpr h.pos), div_inv_eq_mul, mul_comm]
    exact h.point sep win wt cap var r
  calc
    _ = ∫ r in l..u, ∑ i, piece i r := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => one i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_of_le (la.trans au)]
      unfold piece
      rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right (floor i),
        setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_comm]
    _ ≤ _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) all all]
      exact (add_le_add (bound cf vf la) (bound cg vg au)).trans_eq (by dsimp [C]; ring)

end Intent

end OAI.NumberTheory.BSD.RADCOM.Find.Search
