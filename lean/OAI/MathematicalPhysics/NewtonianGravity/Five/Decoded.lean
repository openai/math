module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Decoded.Abstract
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Detector
import OAI.MathematicalPhysics.NewtonianGravity.Four.ThroughFive
import OAI.MathematicalPhysics.NewtonianGravity.Four.Metric
import OAI.MathematicalPhysics.NewtonianGravity.Four.Randomness
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Decoded

open MeasureTheory Filter Topology Set Four
open scoped FastWave RealInnerProductSpace
open scoped FastNormed

variable {N d n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "Q" => Config (Fin N) d

@[expose] public section

/-! ## Experiments -/

section

/-- Indices of the tests in the experiment. Left: the readings.
Right: the endpoint tests (false for `lo`, true for `hi`). -/
abbrev Test (n : ℕ) := Fin n ⊕ Bool

def time (R : Four.Readings N d n) : Test n → ℝ
  | .inl k => R.time k
  | .inr false => R.lo
  | .inr true => R.hi

def velocity (R : Four.Readings N d n) : Test n → Bool
  | .inl k => R.velocity k
  | .inr _ => false

def bin (R : Four.Readings N d n) (k : Fin n) (x : Config (Fin N) d) : ℕ :=
  Decoder.decode ⟪R.dir k, x (R.body k)⟫

def passes (m : Mass (Fin N)) (R : Four.Readings N d n) (r : ℝ) :
    Set (Phase (Fin N) d) :=
  {z | ∀ k, let x := (m.vf d).flow (time R k) z
            (if velocity R k then x.2 else x.1) ∈ cube r}

/-- Classical tuple weight with windows. -/
def window (m : Mass (Fin N)) (μ : Measure (Phase (Fin N) d))
    (R : Four.Readings N d n) (r : ℝ) (u : Fin n → ℕ) : ℝ :=
  μ.real (R.event m u ∩ passes m R r)

variable (P : Gravity (Fin N) d E) (ψ : ℝ → State E) (R : Four.Readings N d n)

def axis (k : Test n) : Axis := if velocity R k then .mom else .pos

/-- Endpoint tests have a unique success label. -/
def Label : Test n → Type
  | .inl _ => ℕ
  | .inr _ => Unit

def label : (k : Test n) → Q → Label k
  | .inl i => bin R i
  | .inr _ => fun _ => ()

def cell (k : Test n) (r : ℝ) (w : Label k) : Set Q :=
  cube r ∩ {x | label R k x = w}

lemma measurableSet_cell (k : Test n) (r : ℝ) (w : Label k) :
    MeasurableSet (cell R k r w) := by
  refine (isOpen_cube r).measurableSet.inter ?_
  cases k with
  | inl i =>
    change ℕ at w
    exact (Decoder.measurable_decode.comp
      (continuous_const.inner (continuous_apply _)).measurable) (measurableSet_singleton w)
  | inr _ => exact MeasurableSet.const (() = w)

def labels : (Fin n → ℕ) ≃ ((k : Test n) → Label k) where
  toFun u
    | .inl i => u i
    | .inr _ => ()
  invFun v i := v (.inl i)
  left_inv _ := rfl
  right_inv _ := by funext k; cases k <;> rfl

/-- Weight for success with specified readings. The test list `l` is in
operator product order (rightmost test acts first). -/
def quantum (l : List (Test n)) (h r : ℝ) (u : Fin n → ℕ) : ℝ :=
  (ψ h).weight (History.op P.system h () (l.map fun k =>
    (.sharp (axis R k) (P.window (cell R k r (labels u k)))
      (P.measurableSet_window (measurableSet_cell ..)), .const _ (time R k))))

end

def consensus (p : (Fin n → ℕ) → ℝ) : ℕ → ℝ :=
  fun x => p (fun _ => x)

def pair (R : Four.Readings N d n) (p : (Fin n → ℕ) → ℝ) : ℕ → ℝ :=
  p ∘ R.split ∘ Nat.unpair

/-! ## Conclusions -/

variable {X : Type}

/-- Total mass on the successful tuples (or words). -/
def success (p : X → ℝ) : ℝ := ∑' x, p x

/-- Assign all leftover mass to ⊥ (failure). -/
def complete (p : X → ℝ) (x : Option X) : ℝ := x.elim (1 - success p) p

/-- Total variation distance, including ⊥. -/
def tv (p q : X → ℝ) : ℝ := (∑' x, |complete p x - complete q x|) / 2

/-- After the semiclassical limit at finite windows, weights increase
to those without windows. -/
structure Approximates (w : ℝ → X → ℝ) (p : X → ℝ) : Prop where
  law : Law p
  window (r) : Law (w r)
  mono : Monotone w
  tendsto (x) : Tendsto (fun r => w r x) atTop (𝓝 (p x))

/-- Convergence of the law, including ⊥. First `h → 0+`, then `r → ∞`.
Also an upper bound on the limsup error as `h → 0+`, along *any*
growth of the radius. -/
structure Limits (q : ℝ → ℝ → X → ℝ) (w : ℝ → X → ℝ) (p : X → ℝ) (e : ℝ) :
    Prop extends Approximates w p where
  quantum (h r) : Law (q h r)
  fixed (r) : Tendsto (fun h => tv (q h r) (w r)) (𝓝[>] 0) (𝓝 0)
  remove : Tendsto (fun r => tv (w r) p) atTop (𝓝 0)
  growing (r : ℝ → ℝ) (hr : Tendsto r (𝓝[>] 0) atTop)
    (d : ℝ) (hd : e < d) : ∀ᶠ h in 𝓝[>] 0, tv (q h (r h)) p < d

/-- Every error in the indicated range is a limit for some growth. -/
def Attains (q : ℝ → ℝ → X → ℝ) (p : X → ℝ) (e : ℝ) : Prop :=
  ∀ d ∈ Icc 0 e, ∃ r : ℝ → ℝ, (∀ h, 0 < r h) ∧ Tendsto r (𝓝[>] 0) atTop ∧
    Tendsto (fun h => tv (q h (r h)) p) (𝓝[>] 0) (𝓝 d)

/-- Computability uniformly in the radius, and at computable radii
also stated explicitly in total variation. -/
structure EffectiveWindow [Rep X] (B : Oracle) (w : ℝ → X → ℝ) : Prop where
  weights : Comp B w
  total : Comp B (fun r => success (w r))
  table (r : ℝ) (hr : Comp B r) : TVEffective B (complete (w r))

/-- Error exceeds 1/n eventually on any uniformly computable increasing
sequence of radii going to infinity (and more; see `Four.Detector.Slow`). -/
structure Slow (B : Oracle) (w : ℝ → X → ℝ) (p : X → ℝ) : Prop where
  omega : IsOmega B (success p)
  distance (r : ℕ → ℝ) (hr : Detector.Radii B r) :
    Detector.Slow B (fun n => tv (w (r n)) p)

structure Universal (B : Oracle) (w : ℝ → ℕ → ℝ) (p : ℕ → ℝ) :
    Prop extends Slow B w p where
  law : IsUniversalLaw B p
  individual (r : ℕ → ℝ) (hr : Detector.Radii B r) (x : ℕ) :
    Detector.Slow B (fun n => p x - w (r n) x)

section Conclusions

variable (m : Mass (Fin N)) (l : Level d) (μ : Measure (Phase (Fin N) d))
  (R : Four.Readings N d n)

/-- Probability of failing to survive. -/
def escape : ℝ :=
  1 - μ.real (R.source m)

local notation "B" => volumeOracle m l
local notation "W" => window m μ R
local notation "e" => escape m μ R

/-- Conclusions under additional positivity and computability hypotheses. -/
structure EffectiveResults : Prop where
  finite : EffectiveWindow B W ∧ EffectiveWindow B (consensus ∘ W) ∧
    (R.Straddles → EffectiveWindow B (pair R ∘ W))
  short (h : N ≤ 5) : TVEffective B (complete (R.law m μ)) ∧
    TVEffective B (complete (R.consensus m μ))
  long (h : 6 ≤ N) (hne : R.lo < R.hi) : Slow B W (R.law m μ)
  universal (h : 6 ≤ N) (hn : R.Nonzero) :
    ((R.SameSide ∨ Varying l) → Universal B (consensus ∘ W) (R.consensus m μ)) ∧
    (Varying l → R.Straddles → Universal B (pair R ∘ W) (R.pairLaw m μ ∘ Nat.unpair))

structure Results (q : ℝ → ℝ → (Fin n → ℕ) → ℝ) : Prop where
  tupleLimits : Limits q W (R.law m μ) e
  attains : Attains q (R.law m μ) e
  consensusLimits : Limits (fun h => consensus ∘ q h) (consensus ∘ W) (R.consensus m μ) e
  pairLimits (hs : R.Straddles) :
    Limits (fun h => pair R ∘ q h) (pair R ∘ W) (R.pairLaw m μ ∘ Nat.unpair) e
  effective : PosDensity μ (m.vol l) (m.locus l) → Comp B μ → R.Effective B →
    EffectiveResults m l μ R

end Conclusions

variable (E) in
/-- Decoded measurements theorem for Newtonian gravity (normalized units),
including error results and simultaneous limits. -/
def Theory : Prop :=
  ∀ {N d n : ℕ} {P : Gravity (Fin N) d E} {l μ ψ}, P.Setup P.mass l μ ψ → P.G = 1 →
  ∀ (R : Four.Readings N d n), 0 < n →
  ∀ order : List (Test n), order.Nodup → (∀ k, k ∈ order) →
    Results P.mass l μ R (quantum P ψ R order)

end

/-! ## Transfer from quantum histories to classical windows -/

section

lemma finite_bin (R : Four.Readings N d n) (k : Fin n) (r : ℝ) :
    ((bin R k) '' cube r).Finite := by
  have c : Continuous (fun x : Config (Fin N) d => |⟪R.dir k, x (R.body k)⟫|) :=
    (continuous_const.inner (continuous_apply _)).abs
  obtain ⟨b, hb⟩ := ((isCompact_closedCube r).image c).bddAbove
  refine ((finite_Iic ⌊b⌋₊).image (fun i : ℕ => Decoder.decode i)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, Nat.floor_mono (hb ⟨x, openRect_subset_closedRect _ _ hx, rfl⟩),
    Decoder.decode_floor _⟩

variable (P : Gravity (Fin N) d E) (ψ : ℝ → State E) (R : Four.Readings N d n)

-- On wave configuration space, a radius is a continuity point for the
-- quantum windows. Use the sup norm after the linear change of variables;
-- spheres are Haar null, even at zero.
lemma ae_cube (r : ℝ) :
    ∀ᵐ x : E ∂volume, ∀ᶠ s in 𝓝 r, P.frame.pos x ∈ cube s ↔ P.frame.pos x ∈ cube r := by
  have := P.nontrivial
  let L : E →ₗ[ℝ] (Fin N × Fin d → ℝ) :=
    { toFun := fun x ij => P.frame.pos x ij.1 ij.2
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  have hL : Function.Injective L := by
    intro x y e
    apply Function.LeftInverse.injective P.frame.embed_pos
    ext i j
    exact congrFun e (i, j)
  let e : E ≃L[ℝ] LinearMap.range L :=
    (LinearEquiv.ofInjective L hL).toContinuousLinearEquiv
  have := e.injective.nontrivial
  have h := Measure.addHaar_sphere (Measure.map e volume) 0 r
  rw [Measure.map_apply e.continuous.measurable Metric.isClosed_sphere.measurableSet,
    measure_eq_zero_iff_ae_notMem] at h
  filter_upwards [h] with x hx
  have hx' : ‖L x‖ ≠ r := mt mem_sphere_zero_iff_norm.mpr hx
  have i := (Fintype.one_lt_card_iff_nontrivial.mp P.count).to_nonempty.some
  let j : Fin d := ⟨0, zero_lt_two.trans_le P.dim⟩
  have he (s) : P.frame.pos x ∈ cube s ↔ ‖L x‖ < s := by
    rw [mem_cube]
    exact ⟨fun a => (pi_norm_lt_iff ((abs_nonneg _).trans_lt (a i j))).mpr fun _ => a _ _,
      fun a k l => (norm_le_pi_norm (L x) (k, l)).trans_lt a⟩
  simp_rw [he]
  rcases lt_or_gt_of_ne hx' with h | h
  · exact (lt_mem_nhds h).mono fun _ h' => iff_of_true h' h
  · exact (gt_mem_nhds h).mono fun _ h' => iff_of_false (not_lt_of_gt h') h.not_gt

lemma read_axis (k : Test n) (z : Phase (Fin N) d) :
    (axis R k).read z = (if velocity R k then z.2 else z.1) := by
  unfold axis
  split <;> rfl

variable {P ψ} {a : Level d} {μ : ProbabilityMeasure (Phase (Fin N) d)}

lemma ae_label (hs : P.Setup P.mass a μ ψ) (k : Test n) :
    ∀ᵐ z ∂μ.toMeasure, z ∈ (P.mass.vf d).source (time R k) →
      let x := (axis R k).read ((P.mass.vf d).flow (time R k) z)
      ∀ᶠ y in 𝓝 x, label R k y = label R k x := by
  cases k with
  | inr _ => exact Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
  | inl i =>
    apply hs.ac.ae_le
    filter_upwards [R.ae_value_one hs.four a i] with z hz ht
    rw [read_axis]
    intro x
    have hc : Continuous (fun y : Q => ⟪R.dir i, y (R.body i)⟫) :=
      continuous_const.inner (continuous_apply _)
    exact ((hc.tendsto x).eventually ((Decoder.isOpen_openBand _).mem_nhds (hz ht))).mono
      fun _ hy => Decoder.decode_eq_of_open hy

lemma regular (hs : P.Setup P.mass a μ ψ) (k : Test n)
    (r : ℝ) (w : Label k) :
    Gravity.Regular P.mass μ (axis R k) (time R k) (cell R k r w) (cell R k r w) := by
  obtain ⟨⟨C, hc, h⟩, hre⟩ := hs.cube (axis R k) (time R k) r
  refine ⟨⟨C, hc, fun _ hx => h hx.1⟩, ?_⟩
  filter_upwards [hre, ae_label R hs k] with z hz hl ht
  filter_upwards [hz ht, hl ht] with y hy he
  exact and_congr hy (iff_of_eq (congrArg (· = w) he))

lemma survival (m : Mass (Fin N)) (z) :
    (∀ k, z ∈ (m.vf d).source (time R k)) ↔ z ∈ R.source m := by
  refine ⟨fun h => ⟨h (.inr false), h (.inr true)⟩, ?_⟩
  rintro hs (i | (_ | _))
  · exact R.source_time m i hs
  · exact hs.1
  · exact hs.2

lemma event (m : Mass (Fin N)) (z) (r : ℝ) (u : Fin n → ℕ) :
    (∀ k, z ∈ (m.vf d).source (time R k) ∧
      (axis R k).read ((m.vf d).flow (time R k) z) ∈ cell R k r (labels u k)) ↔
    z ∈ R.event m u ∩ passes m R r := by
  simp_rw [read_axis]
  rw [forall_and, survival]
  refine ⟨fun ⟨hs, h⟩ => ⟨⟨hs, fun i => (h (.inl i)).2⟩, fun k => (h k).1⟩, ?_⟩
  rintro ⟨⟨hs, hu⟩, hp⟩
  refine ⟨hs, fun k => ⟨hp k, ?_⟩⟩
  cases k with
  | inl i => exact hu i
  | inr _ => rfl

lemma transported (hs : P.Setup P.mass a μ ψ) (hg : P.G = 1)
    (hf : P.FiniteConclusion P.mass μ ψ)
    (r : ℝ) (u : Fin n → ℕ) :
    (P.embedLaw μ).toMeasure.real {z | ∀ k, (axis R k).proj (P.system.F (time R k) z) ∈
      P.window (cell R k r (labels u k))} = window P.mass μ R r u := by
  rw [Gravity.embedLaw, ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply P.embedPhase.continuous.measurable]
  · apply measureReal_congr
    filter_upwards [ae_all_iff.mpr fun k =>
      ((regular R hs k r (labels u k)).transfer hs hg hf).2] with z hz
    exact propext ((forall_congr' hz).trans (event R _ z r u))
  · rw [ofPred_forall]
    refine .iInter fun k => ?_
    have h : Measurable ((axis R k).proj (E := E)) := by
      cases axis R k; exact measurable_fst; exact measurable_snd
    exact h.comp (P.system.measurable_F _) (P.measurableSet_window (measurableSet_cell ..))

lemma Quantum.equiv {X Y : Type} {q : ℝ → ℝ → Y → ℝ} {w : ℝ → Y → ℝ}
    (h : Quantum q w) (e : X ≃ Y) {w' : ℝ → X → ℝ}
    (he : ∀ r x, w r (e x) = w' r x) :
    Quantum (fun h r x => q h r (e x)) w' where
  law a r := ⟨fun x => (h.law a r).nonneg _, e.summable_iff.mpr (h.law a r).summable,
    (e.tsum_eq _).trans_le (h.law a r).bound⟩
  fixed r x := he r x ▸ h.fixed r (e x)
  finite r := (h.finite r).preimage (f := e) e.injective.injOn
  lower r x c hc := h.lower r (e x) c (hc.trans_eq (he r x).symm)
  continuous a := by simpa only [e.tsum_eq] using h.continuous a
  tends a := by simpa only [e.tsum_eq] using h.tends a

variable (P) in
def experiment : Experiment E (Label (n := n)) where
  axis := axis R
  time := time R
  cell k r w := P.window (cell R k r w)
  meas k r w := P.measurableSet_window (measurableSet_cell ..)
  disjoint k r _ _ h := disjoint_left.mpr (by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    obtain rfl := OnePoint.coe_injective e
    exact h (hx.2.symm.trans hy.2))
  mono k w _ _ h := image_mono (preimage_mono (inter_subset_inter_left _ (cube_mono h)))
  cover k y := by
    obtain ⟨r, hr⟩ := exists_gt ‖P.frame.pos y‖
    exact ⟨r, _, y, ⟨mem_cube_of_norm_lt r hr, rfl⟩, rfl⟩
  finite k r := by
    have h : ((label R k) '' cube r).Finite := by
      cases k with
      | inl i => exact finite_bin R i r
      | inr _ => exact Set.toFinite (α := Unit) _
    exact h.subset fun _ ⟨_, x, hx, _⟩ => ⟨_, hx.1, hx.2⟩
  stable k r w := by
    filter_upwards [ae_cube P r] with y hy
    filter_upwards [hy] with s hs
    rw [← mem_preimage, P.preimage_window, ← mem_preimage (f := OnePoint.some), P.preimage_window]
    exact and_congr_left' hs

theorem quantum_spec (hs : P.Setup P.mass a μ ψ) (hg : P.G = 1)
    (hf : P.FiniteConclusion P.mass μ ψ)
    (hh : P.system.HistoryTheory)
    (R : Four.Readings N d n) (l : List (Test n))
    (hl : l.Nodup) (hall : ∀ k, k ∈ l) :
    Quantum (quantum P ψ R l) (window P.mass μ R) := by
  have : ∀ k : Test n, Countable (Label k) := by
    rintro (_ | _)
    · exact inferInstanceAs (Countable ℕ)
    · exact inferInstanceAs (Countable Unit)
  exact ((experiment P R).quantum P.system _ ψ hf.good
    (fun k r w => ((regular R hs k r w).transfer hs hg hf).1)
    (hh Unit ⟨tendsto_id, hs.launch⟩) l hl hall).equiv labels (transported R hs hg hf)

end

/-! ## Total variation -/

variable {X Y : Type} {p p' : X → ℝ}

lemma option_sum (f : Option X → ℝ) {a : ℝ} (hf : HasSum (fun x => f (some x)) a) :
    HasSum f (a + f none) := by
  apply (Equiv.optionEquivSumPUnit.{0} X).symm.hasSum_iff.mp
  apply HasSum.sum
  · exact hf
  change HasSum (fun _ : Unit => f none) (f none)
  simp

/-- Laws give genuine probability distributions with failure. -/
public lemma Law.complete_probability (hp : Law p) :
    (∀ x, 0 ≤ complete p x) ∧ HasSum (complete p) 1 := by
  refine ⟨?_, ?_⟩
  · rintro (_ | x)
    · exact sub_nonneg.mpr hp.bound
    · exact hp.nonneg x
  · have hs : HasSum p (success p) := hp.summable.hasSum
    have he : success p + complete p none = 1 := add_sub_cancel ..
    exact he ▸ (option_sum _ hs)

lemma Law.pull {f : Y → X} (hp : Law p) (hf : Function.Injective f) : Law (p ∘ f) :=
  ⟨fun _ => hp.nonneg _, hp.summable.comp_injective hf,
    (Summable.tsum_le_tsum_of_inj f hf (fun x _ => hp.nonneg x) (fun _ => le_rfl)
      (hp.summable.comp_injective hf) hp.summable).trans hp.bound⟩

def excess (p p' : X → ℝ) : ℝ := ∑' x, max 0 (p x - p' x)

lemma Law.excess (hp : Law p) (hp' : Law p') :
    HasSum (fun x => max 0 (p x - p' x)) (excess p p') :=
  (Summable.of_nonneg_of_le (fun _ => le_max_left ..)
    (fun x => max_le (hp.nonneg x) (sub_le_self _ (hp'.nonneg x))) hp.summable).hasSum

lemma tv_eq (hp : Law p) (hp' : Law p') :
    tv p p' = max (excess p p') (excess p' p) ∧
    tv p p' = excess p' p + max 0 (success p - success p') := by
  have hm : excess p p' - excess p' p = success p - success p' := by
    apply ((hp.excess hp').sub (hp'.excess hp)).unique
    refine (hp.summable.hasSum.sub hp'.summable.hasSum).congr_fun fun x => ?_
    est
  have h : HasSum (fun x => |p x - p' x|) (excess p p' + excess p' p) :=
    ((hp.excess hp').add (hp'.excess hp)).congr_fun fun _ => by est
  unfold tv
  rw [(option_sum (fun x => |complete p x - complete p' x|) h).tsum_eq]
  dsimp only [complete, Option.elim]
  constructor <;> est [hm]

lemma tv_nonneg : 0 ≤ tv p p' :=
  div_nonneg (tsum_nonneg fun _ => abs_nonneg _) zero_le_two

lemma tv_pull {f : Y → X} (hp : Law p) (hp' : Law p') (hf : Function.Injective f) :
    tv (p ∘ f) (p' ∘ f) ≤ tv p p' := by
  have he {a b : X → ℝ} (ha : Law a) (hb : Law b) :
      excess (a ∘ f) (b ∘ f) ≤ excess a b :=
    Summable.tsum_le_tsum_of_inj f hf (fun _ _ => le_max_left ..) (fun _ => le_rfl)
      ((ha.pull hf).excess (hb.pull hf)).summable (ha.excess hb).summable
  rw [(tv_eq hp hp').1, (tv_eq (hp.pull hf) (hp'.pull hf)).1]
  exact max_le_max (he hp hp') (he hp' hp)

variable {w : ℝ → X → ℝ} {q : ℝ → ℝ → X → ℝ} {e : ℝ}

/-- In particular, convergence at arbitrary growth when the
probability of escape is zero. -/
public lemma Limits.zero_escape (hl : Limits q w p e) (he : e = 0)
    {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) atTop) :
    Tendsto (fun h => tv (q h (r h)) p) (𝓝[>] 0) (𝓝 0) :=
  tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le tv_nonneg,
    fun _ h => hl.growing r hr _ (he ▸ h)⟩

lemma Limits.pull {f : Y → X} (hl : Limits q w p e) (hf : Function.Injective f) :
    Limits (fun h r => q h r ∘ f) (fun r => w r ∘ f) (p ∘ f) e where
  law := hl.law.pull hf
  window r := (hl.window r).pull hf
  mono _ _ h x := hl.mono h (f x)
  tendsto x := hl.tendsto (f x)
  quantum h r := (hl.quantum h r).pull hf
  fixed r := squeeze_zero (fun _ => tv_nonneg)
    (fun h => tv_pull (hl.quantum h r) (hl.window r) hf) (hl.fixed r)
  remove := squeeze_zero (fun _ => tv_nonneg)
    (fun r => tv_pull (hl.window r) hl.law hf) hl.remove
  growing r hr d hd := (hl.growing r hr d hd).mono fun _ h =>
    (tv_pull (hl.quantum ..) hl.law hf).trans_lt h

namespace Approximates

variable (ha : Approximates w p)
include ha

lemma le (r : ℝ) : w r ≤ p :=
  fun x => ge_of_tendsto (ha.tendsto x) ((eventually_ge_atTop r).mono fun _ h => ha.mono h x)

lemma mono_success : Monotone (fun r => success (w r)) :=
  fun _ _ h => (ha.window _).summable.tsum_le_tsum (ha.mono h) (ha.window _).summable

lemma tendsto_success : Tendsto (fun r => success (w r)) atTop (𝓝 (success p)) := by
  refine tendsto_tsum_of_dominated_convergence ha.law.summable ha.tendsto
    (.of_forall fun r x => ?_)
  rw [Real.norm_of_nonneg ((ha.window r).nonneg x)]
  exact ha.le r x

/-- Windows can only erase success. Thus total variation is just
the difference of success probabilities. -/
public lemma tv_window (r : ℝ) : tv (w r) p = success p - success (w r) := by
  have h0 : excess (w r) p = 0 := by
    refine (tsum_congr (g := fun _ => 0) fun x => max_eq_left (sub_nonpos.mpr (ha.le r x))).trans
      tsum_zero
  rw [(tv_eq (ha.window r) ha.law).1, max_comm, ← (tv_eq ha.law (ha.window r)).1,
    (tv_eq ha.law (ha.window r)).2, h0, zero_add]
  exact max_eq_right (sub_nonneg.mpr (ha.mono_success.ge_of_tendsto ha.tendsto_success r))

end Approximates

/-! ## Analyzing the limits -/

namespace Quantum

variable (hq : Quantum q w)
include hq

-- First limit: only finitely many words are possible at fixed radius.
lemma fixed_sum (r : ℝ) {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F)) (hz : F 0 0 = 0) :
    Tendsto (fun h => ∑' x, F (q h r x) (w r x)) (𝓝[>] 0)
      (𝓝 (∑' x, F (w r x) (w r x))) := by
  let s := (hq.finite r).toFinset
  have h0 x (hx : x ∉ s) : (∀ h, q h r x = 0) ∧ w r x = 0 := by
    have : ∀ h, q h r x = 0 := by simpa [s] using hx
    exact ⟨this, tendsto_nhds_unique ((hq.fixed r x).congr this) tendsto_const_nhds⟩
  rw [tsum_eq_sum (s := s) fun x hx => by rw [(h0 x hx).2, hz]]
  refine Tendsto.congr (fun h => (tsum_eq_sum (s := s) ?_).symm) ?_
  · intro x hx
    rw [(h0 x hx).1, (h0 x hx).2, hz]
  · exact tendsto_finsetSum _ fun x _ => (hc.tendsto _).comp
      ((hq.fixed r x).prodMk_nhds tendsto_const_nhds)

lemma fixed_success (r) : Tendsto (fun h => success (q h r)) (𝓝[>] 0) (𝓝 (success (w r))) :=
  hq.fixed_sum r (F := fun x _ => x) continuous_fst rfl

variable (ha : Approximates w p)
include ha

-- For growing radii, successful-tuple deficits vanish.
lemma deficits {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) atTop) :
    Tendsto (fun h => excess p (q h (r h))) (𝓝[>] 0) (𝓝 0) := by
  have e : (∑' _ : X, (0 : ℝ)) = 0 := tsum_zero
  conv_rhs => rw [← e]
  refine tendsto_tsum_of_dominated_convergence ha.law.summable (fun x => ?_)
    (.of_forall fun h x => ?_)
  · refine tendsto_order.2 ⟨fun _ hb => .of_forall fun _ => hb.trans_le (le_max_left ..), ?_⟩
    intro ε hε
    obtain ⟨R, hR⟩ := ((ha.tendsto x).eventually
      (lt_mem_nhds (sub_lt_self (p x) (half_pos hε)))).exists
    filter_upwards [hq.lower R x _ hR r (hr.eventually (eventually_ge_atTop _))] with h hh
    est [hε, hh]
  · rw [Real.norm_of_nonneg (le_max_left ..)]
    exact max_le (ha.law.nonneg _) (sub_le_self _ ((hq.law ..).nonneg _))

lemma limits : Limits q w p (1 - success p) where
  toApproximates := ha
  quantum := hq.law
  fixed r := by
    simp_rw [(tv_eq (hq.law _ r) (ha.window r)).2]
    have h₁ : Tendsto (fun h => excess (w r) (q h r)) (𝓝[>] 0) (𝓝 0) := by
      simpa [excess] using hq.fixed_sum r (F := fun x y => max 0 (y - x))
        (continuous_const.max (continuous_snd.sub continuous_fst)) (by simp)
    simpa using h₁.add ((tendsto_const_nhds (x := 0)).max
      ((hq.fixed_success r).sub_const (success (w r))))
  remove := by
    simp_rw [ha.tv_window]
    simpa using ha.tendsto_success.const_sub (success p)
  growing r hr d hd := by
    filter_upwards [(hq.deficits ha hr).eventually (gt_mem_nhds (sub_pos.mpr hd))]
      with h hh
    have hp : success p ≤ 1 := ha.law.bound
    have hq' : success (q h (r h)) ≤ 1 := (hq.law ..).bound
    rw [(tv_eq (hq.law ..) ha.law).2]
    est [hh, hp, hq']

lemma attains : Attains q p (1 - success p) := by
  intro d hd
  let a := success p + d
  have ge : success p ≤ a := le_add_of_nonneg_right hd.1
  have le : a ≤ 1 := by dsimp only [a]; est [hd.2]
  -- Slow diagonal gives success approaching classical success.
  let ρ (n : ℕ) := (n : ℝ) + 1
  have hρ : Tendsto ρ atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  obtain ⟨m, hm, ht⟩ := diagonal_tendsto tendsto_id _ (fun n => hq.fixed_success (ρ n))
    (ha.tendsto_success.comp hρ)
  -- Enlarge radii as needed to approach target success a instead.
  have exists_r (h : ℝ) : ∃ r, ρ (m h) ≤ r ∧ (0 < h →
      success (q h r) = max (success (q h (ρ (m h)))) (a - h)) := by
    by_cases hh : 0 < h
    · rcases le_total (a - h) (success (q h (ρ (m h)))) with hl | hl
      · exact ⟨_, le_rfl, fun _ => (max_eq_left hl).symm⟩
      · have lt := sub_lt_self a hh |>.trans_le le
        obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (ρ (m h))).and
          ((hq.tends h).eventually (lt_mem_nhds lt))).exists
        obtain ⟨r, hr, he⟩ := intermediate_value_Icc ht (hq.continuous h).continuousOn ⟨hl, ht'.le⟩
        exact ⟨r, hr.1, fun _ => he.trans (max_eq_right hl).symm⟩
    · exact ⟨_, le_rfl, fun h => (hh h).elim⟩
  choose r hr he using exists_r
  have hrt := tendsto_atTop_mono hr (hρ.comp hm)
  have hs : Tendsto (fun h => success (q h (r h))) (𝓝[>] 0) (𝓝 a) := by
    have hl : Tendsto (fun h => a - h) (𝓝[>] 0) (𝓝 a) := by
      conv_rhs => rw [← sub_zero a]
      exact tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [← max_eq_right ge]
    exact (ht.max hl).congr' (eventually_mem_nhdsWithin.mono fun h hh => (he _ hh).symm)
  refine ⟨r, fun h => lt_of_lt_of_le (by unfold ρ; positivity) (hr h), hrt, ?_⟩
  simp_rw [(tv_eq (hq.law _ _) ha.law).2]
  have hl := (hq.deficits ha hrt).add
    ((tendsto_const_nhds (x := 0)).max (hs.sub_const (success p)))
  simpa only [a, add_sub_cancel_left, max_eq_right hd.1, zero_add] using hl

end Quantum

/-! ## Effective window errors -/

variable {B : Oracle}

section

variable [Rep X] [Disc X]

/-- We can sum over selected words given lower semicomputable weights with
computable total, uniformly. Here the selection is described by a computable
embedding with computable left inverse. -/
lemma comp_selected {I : Type} [Rep I] [Rep Y] [Disc Y] {p : I → X → ℝ}
    (hp : ∀ i, Law (p i)) (hl : Comp B (fun i x => lower (p i x)))
    (ht : Comp B (fun i => success (p i)))
    {f : I → Y → X} {g : I → X → Y} (hf : Comp B f) (hg : Comp B g)
    (h : ∀ i, Function.LeftInverse (g i) (f i)) :
    Comp B (fun i => success (p i ∘ f i)) := by
  classical
  have hs (i) : HasSum (fun y => p i (f i y)) (success (p i ∘ f i)) :=
    ((hp i).summable.comp_injective (h i).injective).hasSum
  let selected i x := if f i (g i x) = x then p i x else 0
  have hs' i : HasSum (selected i) (success (p i ∘ f i)) := by
    apply ((h i).injective.hasSum_iff ?_).mp
    · refine (hs i).congr_fun fun y => ite_eq_left (congrArg _ (h i y))
    · exact fun _ hx => ite_eq_right fun e => hx ⟨_, e⟩
  have hr : Comp B (fun i => lower (success (p i) - success (p i ∘ f i))) := by
    apply Comp.lower_of_hasSum (f := fun i x => if f i (g i x) = x then 0 else p i x)
    · intro i
      refine ((hp i).summable.hasSum.sub (hs' i)).congr_fun fun x => ?_
      dsimp only [selected]
      split <;> simp
    · simp_rw [apply_ite lower]
      effective
    · exact fun i _ => ite_nonneg le_rfl ((hp i).nonneg _)
  apply Comp.of_cuts
  · exact Comp.lower_of_hasSum hs (by effective) fun i _ => (hp i).nonneg _
  · simpa using EffReal.upper_sub (f := fun i => success (p i)) (by effective) hr

lemma complete_table (hp : Law p) (hl : Comp B (fun x => lower (p x)))
    (ht : Comp B (success p)) :
    TVEffective B (complete p) := by
  obtain ⟨hn, hs⟩ := hp.complete_probability
  have h : Comp B (fun x : Option X =>
      x.elim (lower (1 - success p)) (fun y => lower (p y))) := by effective
  refine TVEffective.of_lower (h.congr ?_) hn hs (by effective)
  rintro (_ | _) <;> rfl

lemma effective_window (hw : ∀ r, Law (w r)) (hl : Comp B (fun r x => lower (w r x)))
    (ht : Comp B (fun r => success (w r))) : EffectiveWindow B w := by
  refine ⟨?_, ht, fun _ hr => complete_table (hw _) (hl.app hr) (ht.app hr)⟩
  have h := comp_selected (p := fun i : ℝ × X => w i.1) (fun _ => hw _)
    (hl.comp Comp.prod_fst) (ht.comp Comp.prod_fst)
    (f := fun i (_ : Unit) => i.2) (g := fun _ _ => ())
    (by effective) (by effective) (fun _ _ => rfl)
  apply Comp.curry
  simpa [success] using h

lemma EffectiveWindow.pull [Rep Y] [Disc Y] (he : EffectiveWindow B w)
    (hw : ∀ r, Law (w r)) {f : Y → X} {g : X → Y} (hf : Comp B f) (hg : Comp B g)
    (h : Function.LeftInverse g f) :
    EffectiveWindow B (fun r => w r ∘ f) := by
  have := he.weights
  apply effective_window (fun r => (hw r).pull h.injective) (by effective)
  exact comp_selected hw (by effective) he.total hf.const hg.const (fun _ => h)

end

lemma Approximates.slow [Rep X] (ha : Approximates w p) (he : EffectiveWindow B w)
    (hΩ : IsOmega B (success p)) : Slow B w p := by
  have hap : Detector.Approximates B (success p) (fun r => success (w r)) :=
    ⟨⟨ha.mono_success, ha.tendsto_success⟩, he.total⟩
  refine ⟨hΩ, fun r hr => ?_⟩
  simp_rw [ha.tv_window]
  exact (hap.along r hr.comp hr.mono hr.tends).slow hΩ.random

lemma universal {p : ℕ → ℝ} {w : ℝ → ℕ → ℝ} (ha : Approximates w p)
    (he : EffectiveWindow B w) (hu : IsUniversalLaw B p) : Universal B w p := by
  refine ⟨ha.slow he ?_, hu, fun r hr x => ?_⟩
  · obtain ⟨U, hu, rfl⟩ := hu
    exact ⟨U, hu, U.hasSum.tsum_eq.symm⟩
  · have := he.weights
    have hap : Detector.Approximates B (p x) (fun r => w r x) :=
      ⟨⟨fun _ _ h => ha.mono h x, ha.tendsto x⟩, by effective⟩
    exact (hap.along r hr.comp hr.mono hr.tends).slow (hu.mass_isOmega x).random

/-! ## Classical windows -/

variable (m : Mass (Fin N)) (μ : Measure (Phase (Fin N) d))
  (R : Four.Readings N d n)

lemma passes_mono : Monotone (passes m R) :=
  fun _ _ h _ hx k => cube_mono h (hx k)

public lemma measurableSet_passes (r : ℝ) : MeasurableSet (passes m R r) := by
  rw [passes, ofPred_forall]
  refine .iInter fun k => ?_
  have hf := (m.vf d).measurable_flow_const (time R k)
  have hc := (isOpen_cube (N := N) (d := d) r).measurableSet
  cases velocity R k
  · exact hf.fst hc
  · exact hf.snd hc
section

variable [IsProbabilityMeasure μ]

lemma window_sum (r) :
    HasSum (window m μ R r) (μ.real (R.source m ∩ passes m R r)) := by
  unfold window
  simp_rw [← measureReal_restrict_apply' (measurableSet_passes m R r)]
  exact R.hasSum_law ..

lemma approximates : Approximates (window m μ R) (R.law m μ) where
  law :=
    ⟨fun _ => measureReal_nonneg, (R.hasSum_law ..).summable,
     (R.hasSum_law ..).tsum_eq.le.trans measureReal_le_one⟩
  window _ :=
    ⟨fun _ => measureReal_nonneg, (window_sum ..).summable,
     (window_sum ..).tsum_eq.le.trans measureReal_le_one⟩
  mono _ _ h _ := measureReal_mono (inter_subset_inter_right _ (passes_mono _ _ h))
  tendsto u := by
    have he : ⋃ r, R.event m u ∩ passes m R r = R.event m u := by
      ext z
      rw [mem_iUnion]
      refine ⟨fun ⟨_, hz, _⟩ => hz, fun hz => ?_⟩
      obtain ⟨r, hr⟩ := Finite.exists_le fun k =>
        let x := (m.vf d).flow (time R k) z
        ‖if velocity R k then x.2 else x.1‖
      obtain ⟨s, hs⟩ := exists_gt r
      exact ⟨s, hz, fun k => mem_cube_of_norm_lt _ ((hr k).trans_lt hs)⟩
    rw [Four.Readings.law, ← he]
    refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop ?_)
    exact fun _ _ h => inter_subset_inter_right _ (passes_mono _ _ h)

end

variable {m μ R} {l : Level d}

open Detection

lemma decides_all [Rep X] [Rep Y] [MeasurableSpace Y] {ν : Measure Y}
    {I : Type} [Finite I] {f : I → X → Set Y} (h : ∀ i, Decides B ν (f i)) :
    Decides B ν (fun x => {y | ∀ i, y ∈ f i x}) := by
  classical
  suffices ∀ S : Finset I, Decides B ν (fun x => {y | ∀ i ∈ S, y ∈ f i x}) by
    let inst := Fintype.ofFinite I
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    refine ⟨by effective, fun _ => {_y | False}, by effective, fun _ =>
      .of_forall fun _ => by simp⟩
  | @insert i S _ ih =>
    simp only [Finset.forall_mem_insert]
    exact (h i).inter ih

lemma pass_test (hm : Comp B m) (base : Four.Setup m d)
    (hadm : m.Admissible l) (eff : R.Effective B) :
    Decides B (m.vol l) (fun r => R.source m ∩ passes m R r) := by
  let f (k : Test n) (r : ℝ) :=
    {z | z ∈ (m.vf d).source (time R k) ∧
      read (velocity R k) ((m.vf d).flow (time R k) z) ∈ cube r}
  have hf k : Decides B (m.vol l) (f k) := by
    have : Comp B (time R k) := by
      rcases k with k | (_ | _)
      · exact eff.time.app (Disc.comp k)
      · exact eff.lo
      · exact eff.hi
    have hc : Comp B (fun r : ℝ => (time R k, r)) := by effective
    exact (channel (lo := fun r => rectConst (-r)) (hi := rectConst) base hadm hm
      (by unfold rectConst; effective) (by unfold rectConst; effective)
      (Faces.ae_cube base _) (velocity R k)).comp hc
  have eqRead (b : Bool) (x : Phase (Fin N) d) :
      read b x = if b then x.2 else x.1 := by cases b <;> rfl
  have eq (r : ℝ) : R.source m ∩ passes m R r = {z | ∀ k, z ∈ f k r} := by
    ext z
    simp only [passes, f, mem_inter_iff, mem_ofPred, eqRead]
    rw [forall_and, survival]
  simp_rw [eq]
  exact decides_all hf

local notation "Ω" => volumeOracle m l

lemma window_effective (h : LevelExperiment m l μ) (hadm : m.Admissible l)
    (eff : R.Effective Ω) : EffectiveWindow Ω (window m μ R) := by
  have := h.prob
  have d := pass_test (Comp.volumeOracle_masses ..) h.toSetup hadm eff
  refine effective_window (approximates m μ R).window ?_ ?_
  · -- Lower approximations by effectively open events.
    obtain ⟨E, hc, he⟩ := eff.ae h
    let A (r : ℝ) := R.source m ∩ passes m R r
    have : Comp Ω A := d.1
    have : Comp Ω (fun i : ℝ × (Fin n → ℕ) => {z | z ∈ E i.2 ∧ z ∈ A i.1}) := by effective
    refine Comp.curry ((h.comp.lower_measureReal this).congr fun i =>
      congrArg lower (measureReal_congr ?_))
    filter_upwards [he] with z hz
    apply propext
    exact ⟨fun ⟨hu, _, hw⟩ => ⟨(hz _).mpr hu, hw⟩, fun ⟨hu, hw⟩ =>
      ⟨(hz _).mp hu, hu.1, hw⟩⟩
  · exact (d.price h.density.ac h.comp).congr fun _ => (window_sum ..).tsum_eq.symm

/-! ## Assembling tuple, consensus and past/future pair results -/

theorem results (large : UniversalLaws)
    [IsProbabilityMeasure μ] (base : Four.Setup m d) (hadm : m.Admissible l) (hn : 0 < n)
    {q : ℝ → ℝ → (Fin n → ℕ) → ℝ} (hq : Quantum q (window m μ R)) :
    Results m l μ R q := by
  have ha := approximates m μ R
  have lim := hq.limits ha
  have att := hq.attains ha
  have eq : success (R.law m μ) = μ.real (R.source m) := (R.hasSum_law ..).tsum_eq
  rw [eq] at lim att
  have lc := lim.pull (Four.Readings.injective_const hn)
  have nat : Function.LeftInverse (Function.uncurry Nat.pair) Nat.unpair := Nat.pair_unpair
  have lp (hs : R.Straddles) := lim.pull (hs.injective.comp nat.injective)
  refine ⟨lim, att, lc, lp, ?_⟩
  intro hd hμ eff
  have h : LevelExperiment m l μ := ⟨base, ‹_›, hd, hμ⟩
  have he := window_effective h hadm eff
  have hc : EffectiveWindow Ω (consensus ∘ window m μ R) :=
    he.pull ha.window (f := fun x _ => x) (g := fun u => u ⟨0, hn⟩)
      (by effective) (by effective) (fun _ => rfl)
  have hp (hs : R.Straddles) : EffectiveWindow Ω (pair R ∘ window m μ R) := by
    obtain ⟨_, hg, hi⟩ := hs.leftInverse (o := Ω)
    exact he.pull ha.window (R.comp_split.comp Comp.unpair)
      (Comp.nat_pair.uncurry.comp hg) (hi.comp nat)
  refine ⟨⟨he, hc, hp⟩, ?_, ?_, ?_⟩
  · intro hN
    have hl := eff.lower_law h
    obtain ⟨_, _, cons, all, _⟩ := Four.Results.short h hN hn eff
    rw [← eq] at all
    rw [← (R.hasSum_consensus m μ hn).tsum_eq] at cons
    exact ⟨complete_table ha.law hl all,
      complete_table lc.law (hl.comp (by effective)) cons⟩
  · intro hN hne
    exact ha.slow he (by rw [eq]; exact large.survival h hN hn eff hne)
  · intro hN hne
    obtain ⟨u, v, _⟩ := large h hN hn hne eff
    exact ⟨fun hor => universal lc.toApproximates hc (u hor),
      fun hv hs => universal (lp hs).toApproximates (hp hs) (v hv hs Comp.unpair nat.injective)⟩

public theorem theory (large : UniversalLaws)
    (fin : Gravity.PhysicalFinite) (hh : ∀ S : System E, S.HistoryTheory) :
    Theory E := by
  intro _ _ _ _ _ _ _ hs hG R hn order hnd hall
  exact results large hs.four hs.admissible hn
    (quantum_spec hs hG (fin hs) (hh _) R order hnd hall)

end OAI.MathematicalPhysics.NewtonianGravity.Five.Decoded
