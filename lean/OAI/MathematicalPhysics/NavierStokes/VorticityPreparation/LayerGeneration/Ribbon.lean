module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.LocalFourierGaugeOnHorizontalPlots
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Vertical


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration

open VortexLayer VortexLayer.Spec Set Metric Filter
open scoped ContDiff Topology

section

/-- Ordinary width and complexity. -/
structure Regular (p : TierBudgets) (w : Weight) : Prop where
  cap : w.cap ≤ p.tierBudget 149900
  allows : Allows w (p.κ ^ (0.984 : ℝ))
  lattice {k} : k ∈ w.low → ∃ i, k = perFreq 16 i
  size : w.size ≤ p.tierBudget 171000

/-- The cost of v is a fraction of that of w. -/
structure Discount (w v : Weight) (a : ℝ) : Prop where
  cost (k) : v.cost k ≤ a * w.cost k
  cap : v.cap ≤ a * w.cap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The jet in the vertical line, scaled like the anisotropic jet. -/
abbrev Column (q : ℕ) (d : ℝ) (f : R3 → E) (x : R3) (A : ℝ) :=
  JetBoundAt q 1 1 (fun z : ℝ => f (x + (d*z) • ez)) 0 A

def disc (x : R3) := closedBall (hor x) 1

/-- Spectrum in the unit disk at a label. -/
abbrev DiskSpectrum (w : Weight) (x : R3) (f : R3 → E) (A : ℝ) :=
  Purify.BoundOn w (disc x) (fun X => f (put X (x 2))) A

/-- A local `Spec.Vert`-style gauge: simultaneous horizontal
spectral control of the field and of all scaled pure vertical
derivatives through order q. -/
structure Ribbon (w : Weight) (q : ℕ) (d : ℝ) (f : R3 → E) (x : R3) (A : ℝ) : Prop where
  smooth (X) : X ∈ disc x → ContDiffAt ℝ q (fun z => f (put X z)) (x 2)
  band (i) : i ≤ q → Purify.BoundOn w (disc x) (verticalRow d f i (x 2)) A

def RibbonOn (w : Weight) (q : ℕ) (d : ℝ) (f : R3 → E) (s : Set R3) (A : ℝ) :=
  ∀ x ∈ s, Ribbon w q d f x A

end

/-! ## Price schedule -/

/-- Membership in the terminal carrier windows. -/
structure Windows (p : TierBudgets) (Λ : Carriers) (quiet : Bool)
    (A : ℝ) (w : Weight) : Prop extends Regular p w where
  large : p.tierBudget 141000 ≤ w.cap
  window (i : R2) : i ∈ w.low →
    ∃ c ∈ Λ.sums p.rows,
      (quiet = true → c = 0) ∧ ‖i - !₂[c, 0]‖ ≤ p.κ ^ (0.990 : ℝ) ∧
        A ^ (Λ.probe c).natAbs ≤ Real.exp (w.cost i)

/-- Schedule of spectral prices, from release through
second derivative read-off at the endpoint. -/
structure Fees (p : TierBudgets) (Λ : Carriers) (quiet : Bool) where
  release : Weight
  fast : Weight
  early : Weight
  after : Weight
  late : Weight
  endpt : Weight
  first : Weight
  second : Weight
  release_reg : Regular p release
  fast_reg : Regular p fast
  early_reg : Regular p early
  after_reg : Regular p after
  late_reg : Regular p late
  first_reg : Regular p first
  fast_cap : fast.cap = p.tierBudget 149000
  early_cap : early.cap = p.tierBudget 148000
  after_cap : after.cap = p.tierBudget 147500
  late_cap : late.cap = p.tierBudget 147000
  endpt_cap : endpt.cap = p.tierBudget 144000
  to_fast : Discount release fast 0.2
  to_early : Discount fast early 1
  to_after : Discount early after 1
  to_late : Discount after late 1e-35
  to_endpt : Discount late endpt 1
  to_first : Discount endpt first 0.97
  to_second : Discount first second 0.97

  release_cost (a) : a ∈ Λ.base → (quiet = true → a = 0) →
    ∀ j, ‖perFreq 16 j - a • unitVec 0‖ ≤ 2 →
      Real.exp (release.cost (perFreq 16 j)) ≤ p.tierBudget 201000
  late_cost (a) : a ∈ Λ.base → (quiet = true → a = 0) →
    ∀ j, ‖perFreq 16 j - a • unitVec 0‖ ≤ 2 →
      Real.exp (late.cost (perFreq 16 j)) ≤ 100 * (p.Λ ^ (0.5 : ℝ)) ^ (Λ.probe a).natAbs
  unit : Windows p Λ quiet (p.Λ ^ (0.5 : ℝ)) endpt
  cheap : Windows p Λ quiet (p.Λ ^ (0.4 : ℝ)) second

/-! ## Basic calculus -/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {x : R3} {f g : R3 → E} {w v : Weight} {q q' : ℕ} {A B d : ℝ}

lemma put_box (x : R3) {X : R2} {r : ℝ} (hX : dist (hor x) X ≤ r) (B : ℝ) :
    put X (x 2) ∈ box x B r := by
  have : put X (x 2) - x = put (X - hor x) 0 := by apply coord_ext <;> simp
  rw [mem_box, this, vertScale_put, mul_zero, norm_put_zero]
  rwa [← dist_eq_norm, dist_comm]

lemma disc_box (B : ℝ) {X} (hX : X ∈ disc x) : put X (x 2) ∈ box x B 1 :=
  put_box x ((dist_comm ..).le.trans hX) B

namespace Ribbon

lemma base (h : Ribbon w q d f x A) : DiskSpectrum w x f A := by
  unfold DiskSpectrum; simpa using h.band 0 (Nat.zero_le _)

lemma nonneg (h : Ribbon w q d f x A) : 0 ≤ A :=
  h.base.nonneg

lemma order (h : Ribbon w q d f x A) (hq : q' ≤ q) : Ribbon w q' d f x A :=
  ⟨fun X hx => (h.smooth X hx).of_le (by exact_mod_cast hq),
    fun i hi => h.band i (hi.trans hq)⟩

lemma mono (h : Ribbon w q d f x A) (hle : A ≤ B) : Ribbon w q d f x B :=
  ⟨h.smooth, fun i hi => (h.band i hi).mono hle⟩

lemma congr_vertical (h : Ribbon w q d f x A)
    (eq : ∀ X ∈ disc x, ∀ᶠ t in 𝓝 (x 2), g (put X t) = f (put X t)) :
    Ribbon w q d g x A := by
  refine ⟨fun X hx => (h.smooth X hx).congr_of_eventuallyEq (eq X hx),
    fun i hi => (h.band i hi).congr fun X => ?_⟩
  rw [verticalRow, verticalRow, EventuallyEq.iteratedDeriv_eq _ (eq X X.2)]

lemma congr_box (h : Ribbon w q d f x A) {B r} (hr : 1 < r) (eq : EqOn g f (box x B r)) :
    Ribbon w q d g x A := by
  refine h.congr_vertical fun X hx => ?_
  have tend := (continuous_put.comp (continuous_const.prodMk continuous_id) :
    Continuous (fun z => put X z)).tendsto (x 2)
  filter_upwards [tend (box_nhds (disc_box B hx) hr)] with z hz using eq hz

lemma resize {e : ℝ} (h : Ribbon w q d f x A) (he : |e| ≤ d) :
    Ribbon w q e f x A where
  smooth := h.smooth
  band i hi := by
    rcases (abs_nonneg e).trans he |>.eq_or_lt with eq|lt
    · obtain rfl := eq.symm
      obtain rfl := abs_nonpos_iff.mp he
      exact h.band i hi
    have le : |(e / d) ^ i| ≤ 1 := by
      rw [abs_pow, abs_div, abs_of_pos lt]
      exact pow_le_one₀ (by positivity) (div_le_one lt |>.mpr he)
    refine (((h.band i hi).csmul ((e / d) ^ i)).mono
      (mul_le_of_le_one_left h.nonneg le)).congr fun X => ?_
    rw [verticalRow, verticalRow, smul_smul, ← mul_pow, div_mul_cancel₀ _ lt.ne']

lemma discount (h : Ribbon w q d f x A) {a} (hd : Discount w v a) (ha : a ≤ 1) :
    Ribbon v q d f x A := by
  have hcost (k) : v.cost k ≤ w.cost k :=
    (hd.cost _).trans (mul_le_of_le_one_left (w.cost_nonneg _) ha)
  have hcap := hd.cap.trans (mul_le_of_le_one_left w.cap_nonneg ha)
  have cheap := Purify.Cheaper.one hcap fun k _ => hcost k
  exact ⟨h.smooth, fun i hi => one_mul A ▸ cheap.sheet (h.band i hi)⟩

lemma tiny (hd : 0 < d)
    (h : ∀ X ∈ disc x, DJetAt q d f (put X (x 2)) A)
    (hA : q.factorial * A ≤ Real.exp (-w.cap)) :
    Ribbon w q d f x 1 := by
  refine ⟨fun X hx => (jet_vertical hd (h X hx)).smooth, fun i hi => ?_⟩
  refine Purify.sheet_tiny zero_le_one fun X => ?_
  rw [one_mul]
  exact (jet_vertical_term hd (h X X.2) hi).trans hA

lemma of_vert [CompleteSpace E] (h : (Vert w d q).Bounds f A)
    (hs : ∀ X, ContDiff ℝ q (fun t => f (put X t))) :
    Ribbon w q d f x A :=
  ⟨fun X _ => (hs X).contDiffAt, fun i hi =>
    Purify.boundOn_of_hor ((vert_iter hs).mp h i hi (x 2))⟩

lemma const (a : E) : Ribbon w q d (fun _ => a) x ‖a‖ := by
  refine ⟨fun _ _ => contDiffAt_const, fun i _ => ?_⟩
  cases i with
  | zero => rw [row_zero]; exact (Purify.sheet ..).const _
  | succ i =>
    exact ((Purify.sheet w (disc x)).zero.mono (norm_nonneg _)).congr fun X =>
      by simp [verticalRow, iteratedDeriv_const]

lemma add (hf : Ribbon w q d f x A) (hg : Ribbon w q d g x B) :
    Ribbon w q d (fun y => f y + g y) x (A + B) := by
  refine ⟨fun X hx => (hf.smooth X hx).add (hg.smooth X hx),
    fun i hi => ((hf.band i hi).add (hg.band i hi)).congr fun X => ?_⟩
  simp only [verticalRow, iteratedDeriv_fun_add ((hf.order hi).smooth _ X.2)
    ((hg.order hi).smooth _ X.2), smul_add]

lemma map (hf : Ribbon w q d f x A) (L : E →L[ℝ] F) :
    Ribbon w q d (fun y => L (f y)) x (‖L‖ * A) := by
  refine ⟨fun X hx => L.contDiff.contDiffAt.comp _ (hf.smooth X hx),
    fun i hi => ((hf.band _ hi).map L).congr fun X => ?_⟩
  rw [verticalRow, verticalRow, map_smul]
  change _ = d ^ i • iteratedDeriv i (L ∘ fun t => f (put X t)) (x 2)
  rw [iteratedDeriv, iteratedDeriv, L.iteratedFDeriv_comp_left ((hf.order hi).smooth _ X.2) le_rfl]
  rfl

attribute [local simp] dropRow_put

private lemma drop (hf : Ribbon w (q+1) d f x A) : Ribbon w q d (dropRow d f) x A := by
  refine ⟨fun X hx => ?_, fun i hi => ?_⟩
  · simp only [dropRow_put]
    exact contDiffAt_const.smul (((hf.smooth X hx).fderiv_right (by simp)).clm_apply
      contDiffAt_const)
  · rw [← row_succ]; exact hf.band _ (by omega)

private lemma eventually_deriv (hf : Ribbon w (q+1) d f x A) (X) (hx : X ∈ disc x) :
    ∀ᶠ t in 𝓝 (x 2), HasDerivAt (fun s => f (put X s))
      (deriv (fun s => f (put X s)) t) t :=
  ((hf.smooth X hx).eventually (by simp)).mono fun _ h =>
    (h.differentiableAt (by simp)).hasDerivAt

lemma bilin (hf : Ribbon w q d f x A) {g : R3 → F} (hg : Ribbon w q d g x B)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Ribbon w q d (fun y => L (f y) (g y)) x (2^q * ‖L‖ * A * B) := by
  -- Follow a row down the derivative tree. The two Leibniz
  -- branches each use the same estimate at the previous order.
  induction q using Nat.strong_induction_on generalizing f g with
  | h q ih =>
    refine ⟨fun X hx =>
      (L.contDiff.contDiffAt.comp _ (hf.smooth X hx)).clm_apply (hg.smooth X hx),
      fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [row_zero]
      have := hf.nonneg
      have := hg.nonneg
      refine (hf.base.bilin hg.base L).mono ?_
      rw [Purify.sheet_loss]
      gcongr; exact one_le_pow₀ (by norm_num)
    | succ i =>
      rw [row_succ]
      obtain _|q := q
      · omega
      refine band (q := q) ?_ _ (by omega)
      have hh := (ih q (by omega) hf.drop (hg.order (by omega))).add
        (ih q (by omega) (hf.order (by omega)) hg.drop)
      refine (hh.congr_vertical fun X hx => ?_).mono (by exact le_of_eq (by ring))
      filter_upwards [hf.eventually_deriv X hx, hg.eventually_deriv X hx] with t ht ht'
      have he := ((L.hasFDerivAt.comp_hasDerivAt t ht).clm_apply ht').deriv
      simp only [Function.comp_def] at he
      simp [he, smul_add]

lemma map_small (hf : Ribbon w q d f x A) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    Ribbon w q d (fun y => L (f y)) x A :=
  (hf.map L).mono (mul_le_of_le_one_left hf.nonneg hL)

lemma neg (hf : Ribbon w q d f x A) : Ribbon w q d (fun y => -f y) x A :=
  hf.map_small (-ContinuousLinearMap.id ..)
    (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)

lemma sub (hf : Ribbon w q d f x A) (hg : Ribbon w q d g x B) :
    Ribbon w q d (fun y => f y - g y) x (A+B) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma csmul (hf : Ribbon w q d f x A) (c : ℝ) :
    Ribbon w q d (fun y => c • f y) x (|c| * A) :=
  (hf.map (c • ContinuousLinearMap.id ..)).mono (mul_le_mul_of_nonneg_right
    (by simpa [norm_smul] using (mul_le_of_le_one_right (abs_nonneg c)
      (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E := E)))) hf.nonneg)

lemma prod (hf : Ribbon w q d f x A) {g : R3 → F} (hg : Ribbon w q d g x B) :
    Ribbon w q d (fun y => (f y, g y)) x (A+B) := by
  simpa using (hf.map_small (ContinuousLinearMap.inl ℝ E F)
    (by apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; simp)).add
    (hg.map_small (ContinuousLinearMap.inr ℝ E F)
    (by apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; simp))

end Ribbon

lemma Regular.nice {p : TierBudgets} (h : Regular p w) : Purify.Nice p w where
  cap := h.cap.trans (by payfund [])
  allows := h.allows.mono (by payfund [])
  lattice := h.lattice

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
