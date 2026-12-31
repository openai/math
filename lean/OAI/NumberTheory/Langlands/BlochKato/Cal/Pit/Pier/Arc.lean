module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.View
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Iris

/-!
# Relative arcs

Density by side, exact masked mass and moments. Later we use
such arcs inside the grid frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier

open MeasureTheory.Langlands
open _root_.Filter _root_.MeasureTheory TimeGroup Set

/-- Positive short half-width. -/
structure Width where
  w : ℝ
  pos : 0 < w
  small : w ≤ 1/25

abbrev Width.span (r : Width) (x : ℝ) := Ioc (x-r.w) (x+r.w)

lemma Width.diff (r : Width) {x y} (h : y ∈ r.span x) : |y-x| ≤ r.w :=
  abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

lemma exp_little {x : ℝ} (h : x ≤ 1/25) : Real.exp x ≤ 5/4 := by
  have := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at this
  rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
  linarith

lemma exp_near {x y : ℝ} (h : |x - y| ≤ 1/25) : Real.exp x ≤ 2 * Real.exp y := by
  rw [← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  linarith [exp_little ((le_abs_self _).trans h)]

variable (μ : Mission)

def portion := (μ.C.mask.d : ℝ)⁻¹

def flat (r : Width) := 2*r.w * portion μ
def breadth (r : Width) := (Real.exp r.w - Real.exp (-r.w)) * portion μ

lemma mask_large : 1 ≤ (μ.C.mask.d : ℝ) := by
  rw [← GField.card_G]
  exact_mod_cast Nat.card_pos (α := μ.C.mask.G)

lemma portion_pos : 0 < portion μ := inv_pos.mpr (by linarith [mask_large μ])
lemma portion_le : portion μ ≤ 1 := inv_le_one_of_one_le₀ (mask_large μ)
lemma breadth_pos (r) : 0 < breadth μ r :=
  mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [r.pos]))) (portion_pos μ)
lemma flat_pos (r) : 0 < flat μ r :=
  mul_pos (mul_pos (by norm_num) r.pos) (portion_pos μ)
lemma breadth_le (r) : breadth μ r ≤ 1/2 := by
  rw [breadth, ← mul_one (1/2 : ℝ)]
  apply mul_le_mul _ (portion_le μ) (portion_pos μ).le (by norm_num)
  linarith [exp_little r.small, r.small, Real.add_one_le_exp (-r.w)]

lemma flat_le (r) : flat μ r ≤ 1/2 := by
  rw [flat, ← mul_one (1/2 : ℝ)]
  exact mul_le_mul (by linarith [r.small]) (portion_le μ) (portion_pos μ).le (by norm_num)

def sheet (k) : Set (μ.C.G k) := {g | μ.C.paint (μ.C.tr k g) = 1}

lemma sheet_meas (k) : MeasurableSet (sheet μ k) :=
  (isClosed_eq (μ.C.paint.continuous.comp (μ.C.tr k).continuous) continuous_const).measurableSet


lemma sheet_mass (k) : (haarProb _).real (sheet μ k) = portion μ := by
  borelize μ.C.mask.G
  refine ((haarProb_preserving (μ.C.paint.comp (μ.C.tr k))
    (μ.C.paint_surjective.comp (μ.C.tr_surjective k))).measureReal_preimage
      (measurableSet_singleton 1).nullMeasurableSet).trans ?_
  let ν := haarProb μ.C.mask.G
  let : Fintype μ.C.mask.G := Fintype.ofFinite _
  have m (x : μ.C.mask.G) : ν.real {x} = ν.real {1} := by
    rw [← (measurePreserving_mul_left ν x).measureReal_preimage
      (measurableSet_singleton x).nullMeasurableSet]
    exact congrArg _ (Set.ext (fun y => by simp))
  have : (μ.C.mask.d : ℝ) * ν.real {1} = 1 := by
    have i : Integrable (fun _ => (1:ℝ)) ν := integrable_const _
    have e := integral_fintype i
    rw [← GField.card_G,Nat.card_eq_fintype_card]
    simpa [m] using e.symm
  exact eq_inv_of_mul_eq_one_right this

/-- Shape of a relative arc. -/
inductive Pose | down | up | mid

def Pose.i : Pose → Bool
| .down => false
| .up | .mid => true

/-- Pulse is thickness except in up-pose, where it is age. -/
def Pose.falls : Pose → Bool
| .up => false
| .down | .mid => true

structure Arc (μ : Mission) (k : ℕ) where
  pose : Pose
  r : Width
  x : ℝ
  a : ℝ
  pos : 0 < a

/-- Side weight. -/
def tint (i : Bool) (x : ℝ) := if i then Real.exp x else 1

lemma tint_pos (i x) : 0 < tint i x := by cases i <;> simp [tint,Real.exp_pos]

namespace Arc

variable {μ} {k : ℕ} (b : Arc μ k)

abbrev i := b.pose.i
abbrev falls := b.pose.falls
abbrev win := b.r.span b.x
abbrev low := b.x - b.r.w
abbrev high := b.x + b.r.w

def zone : Set (Step μ k) := {z | pitch μ z ∈ b.win ∧ Masked μ z}

def depth (y : ℝ) := if b.falls then b.a * Real.exp (-y) else b.a
def density (j : Bool) (y : ℝ) := tint j y * b.depth y
def U (j : Bool) := b.density j b.x

def factor (j : Bool) := if j = b.falls then flat μ b.r else breadth μ b.r

def mass (j : Bool) := b.U j * b.factor j

abbrev T := b.mass b.i

def Framed := -(k : ℝ) ≤ b.low ∧ b.high ≤ k

lemma rise : b.low < b.high := by
  unfold low high; linarith [b.r.pos]

lemma short : b.high - b.low < 1/10 := by
  unfold high low; linarith [b.r.small]

lemma zone_eq : b.zone = (Multiplicative.toAdd ⁻¹' b.win) ×ˢ sheet μ k := rfl

lemma zone_meas : MeasurableSet b.zone :=
  (preserving_toAdd.measurable measurableSet_Ioc).prod (sheet_meas μ k)

instance : IsFiniteMeasure ((kappa _).restrict b.zone) := by
  constructor
  rw [Measure.restrict_apply_univ, zone_eq,kappa,Measure.prod_prod,
    preserving_toAdd.measure_preimage measurableSet_Ioc.nullMeasurableSet]
  exact ENNReal.mul_lt_top (measure_Ioc_lt_top) (measure_lt_top ..)

lemma zone_mass : (kappa _).real b.zone = flat μ b.r := by
  rw [zone_eq,kappa,measureReal_prod_prod,sheet_mass,
    preserving_toAdd.measureReal_preimage measurableSet_Ioc.nullMeasurableSet,
    Real.volume_real_Ioc_of_le b.rise.le,flat]
  unfold high low
  ring

lemma depth_pos (y) : 0 < b.depth y := by unfold depth; split; exact mul_pos b.pos (Real.exp_pos _); exact b.pos

lemma density_pos (j y) : 0 < b.density j y :=
  mul_pos (tint_pos ..) (b.depth_pos _)

lemma U_pos (j) : 0 < b.U j := b.density_pos ..

lemma factor_pos (j) : 0 < b.factor j := by
  unfold factor; split; exact flat_pos ..; exact breadth_pos ..

lemma factor_le (j) : b.factor j ≤ 1/2 := by
  unfold factor; split; exact flat_le ..; exact breadth_le ..

lemma mass_pos (j) : 0 < b.mass j := mul_pos (b.U_pos j) (b.factor_pos j)

lemma same (y) : b.density b.falls y = b.a := by
  simp only [density,tint,depth]
  split
  · rw [mul_left_comm, ← Real.exp_add]; simp
  · rw [one_mul]

lemma curving (j) (h : j ≠ b.falls) (y) :
    b.density j y = b.a * Real.exp (if j then y else -y) := by
  rw [density,tint,depth]
  cases j <;> cases e : b.falls <;> simp_all [mul_comm]

lemma ratio {x y} (h : |x-y| ≤ 1/25) (j) : b.density j x ≤ 2 * b.density j y := by
  by_cases e : j = b.falls
  · subst j
    rw [same,same]
    linarith [b.pos]
  rw [curving b j e,curving b j e,mul_left_comm]
  refine mul_le_mul_of_nonneg_left (exp_near ?_) b.pos.le
  split; exact h; rwa [← neg_sub',abs_neg]

lemma density_le {y} (h : y ∈ b.win) (j) : b.density j y ≤ 2 * b.U j :=
  b.ratio ((b.r.diff h).trans b.r.small) j

lemma mass_le {y} (h : y ∈ b.win) (j) : b.mass j ≤ b.density j y := by
  apply (mul_le_mul_of_nonneg_left (b.factor_le j) (b.U_pos j).le).trans
  have : b.U j ≤ 2 * b.density j y := b.ratio
    ((abs_sub_comm ..).trans_le ((b.r.diff h).trans b.r.small)) _
  linarith

lemma integrate_sheet (f : ℝ → ℝ) :
    ∫ z in b.zone, f (pitch μ z) ∂kappa _ = (∫ y in b.low..b.high, f y) * portion μ := by
  rw [zone_eq,kappa, ← Measure.prod_restrict]
  have e := integral_prod_mul (μ := volume.restrict (Multiplicative.toAdd ⁻¹' b.win))
    (ν := (haarProb _).restrict (sheet μ k)) (fun x => f x.toAdd) (fun _ => (1:ℝ))
  simp only [mul_one,setIntegral_const,sheet_mass,smul_eq_mul] at e
  rw [intervalIntegral.integral_of_le b.rise.le]
  exact e


lemma integrate (j) :
    ∫ z in b.zone, b.density j (pitch μ z) ∂kappa _ = b.mass j := by
  rw [mass,U,factor]
  by_cases e : j = b.falls
  · subst j; simp_rw [same]
    rw [ite_true,setIntegral_const,zone_mass,smul_eq_mul,mul_comm]
  rw [ite_eq_right e,integrate_sheet,breadth]
  simp_rw [b.curving j e]
  rw [intervalIntegral.integral_const_mul]
  cases j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [intervalIntegral.integral_comp_neg,integral_exp,show -b.low = -b.x + b.r.w by
        unfold low; ring,show -b.high = -b.x + -b.r.w by unfold high; ring,
      Real.exp_add,Real.exp_add]
    ring
  · simp only [↓reduceIte]
    rw [integral_exp,low,high,sub_eq_add_neg b.x, Real.exp_add,Real.exp_add]
    ring

lemma mass_same : b.mass b.falls = b.a * flat μ b.r := by
  rw [mass,U,same,factor,ite_eq_left rfl]

lemma mass_curving {j} (h : j ≠ b.falls) :
    b.mass j = b.a * Real.exp (if j then b.x else -b.x) * breadth μ b.r := by
  rw [mass,U,curving b _ h,factor,ite_eq_right h]

end Arc

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
