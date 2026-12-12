module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Forms

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# The view flipped to infinity

`flip` formulates regular continuation of logarithmic differentials.
Read the connection in the split-at-infinity basis of columns.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)
variable {p : B.H.Pt} {Y : Type} [TopologicalSpace Y] (V : View G p Y)

/-- Expression regular around t = 1/z for a form of weight ≤ d. -/
def flip (p : B.H.Pt) (x : Col n ℂ) (t : ℂ) (i : n) : ℂ :=
  (turn (x i) (G.d + L.K.δ i)).eval t / (turn (L.page p).g (G.d+1)).eval t

lemma atInfinity_entry (y) (i j) :
    ((L.fiberVariation V).atInfinity y).val i j =
      ((L.fiberVariation V).P y).val i j * V.z y ^ L.K.δ j := by
  rw [FiberVariation.atInfinity, Units.val_mul, gradeUnit_val, mul_diagonal, Units.val_zpow_eq_zpow_val]
  rfl

lemma infinity_peg (y) (i j) :
    ((L.fiberVariation V).atInfinity y).val i j = L.bell V y (peg (L.K.δ j) j) i := by
  have e : evalColumn (V.z y) (peg (L.K.δ j) j) = Pi.single j (V.z y ^ L.K.δ j) := by
    ext k; by_cases he : k = j
    · subst k; simp only [evalColumn_apply, peg, Pi.single_eq_same, laurentEval_T (V.nz y)]
    · simp [evalColumn_apply, peg, he]
  rw [atInfinity_entry,bell_eq,e,mulVec_single]; rfl

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

lemma analytic_flip (p) (x) :
    AnalyticAt ℂ (L.flip p x) 0 :=
  analyticAt_pi_iff.mpr fun _ => (analytic_poly _ _).div (analytic_poly _ _)
    (by rw [turn_zero,(h.reg p).g_top]; exact one_ne_zero)

lemma infinity_flip (y) {x} (hx : Wt L.K.δ x G.d) :
    ((L.fiberVariation V).atInfinity y).val *ᵥ L.flip p x (V.z y)⁻¹ =
      V.z y • L.note V y x := by
  rw [FiberVariation.atInfinity, Units.val_mul, gradeUnit_val, ← mulVec_mulVec, note_eq, bell_eq,
    ← mulVec_smul, ← mulVec_smul]
  congr 1
  ext i
  rw [mulVec_diagonal, flip, turn_eval (hx i) (inv_ne_zero (V.nz y)),
    turn_eval (h.reg p).g_up (inv_ne_zero (V.nz y)), inv_inv, laurentEval_g,
    Pi.smul_apply, Pi.smul_apply, evalColumn_apply, Units.val_zpow_eq_zpow_val]
  change V.z y ^ L.K.δ i * (_ / _) = _ * (_ * _)
  have e : (G.eval p).eval (V.z y) ≠ 0 := V.mem y
  have n := V.nz y
  dsimp only
  rw [_root_.inv_zpow, _root_.inv_zpow, zpow_add₀ n, zpow_add₀ n, zpow_one]
  field_simp

omit h in
lemma peg_wt (i) : Wt (R := ℂ) (L.page p).δ (peg (L.K.δ i) i) 0 :=
  Caps.peg (by change _ ≤ 0 + L.K.δ i; simp)

lemma infinity_res (i j) :
    -(L.flip p ((L.page p).D (peg (L.K.δ j) j)) 0 i) =
      ((2⁻¹ : ℂ) • (1 : Matrix n n ℂ)) i j := by
  have e := (h.reg p).D_top (peg_wt j) i
  rw [zero_add,add_comm, page_δ] at e
  rw [flip, turn_zero, turn_zero, (h.reg p).g_top, div_one,e]
  rcases eq_or_ne i j with rfl|a
  · simp [peg, LaurentComplex.factor]
  · simp [peg, a]

lemma log_infinity :
    FiberVariation.LogAt (fun y => (V.z y)⁻¹) (L.fiberVariation V).atInfinity ((2⁻¹:ℂ) • 1) := by
  refine ⟨fun t => Matrix.of fun i j =>
    -L.flip p ((L.page p).D (peg (L.K.δ j) j)) t i,
    fun i j => (analyticAt_pi_iff.mp (h.analytic_flip p _) i).neg,
    Matrix.ext (h.infinity_res), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t nt y e
  change t ≠ 0 at nt
  have z : V.z ∘ y =ᶠ[𝓝 t] (·⁻¹) :=
    e.2.mono fun _ a => (inv_inv _).symm.trans (congrArg Inv.inv a)
  have a : AnalyticAt ℂ (V.z ∘ y) t := (analyticAt_id.inv nt).congr z.symm
  have d := (hasDerivAt_inv nt).congr_of_eventuallyEq z
  apply der_mat.mpr
  intro i j
  simp_rw [infinity_peg]
  apply (hasDerivAt_pi.mp (h.diff_bell V e.1 a d (peg (L.K.δ j) j)) i).congr_deriv
  let x := (L.page p).D (peg (L.K.δ j) j)
  have wx : Wt L.K.δ x G.d := by simpa only [zero_add] using! (h.reg p).D_wt (peg_wt j)
  have b := h.infinity_flip V (y t) wx
  rw [show V.z (y t) = t⁻¹ from z.eq_of_nhds, inv_inv] at b
  change -(t^2)⁻¹ * _ = t⁻¹ *
    (((L.fiberVariation V).atInfinity (y t)).val *ᵥ -L.flip p x t) i
  rw [mulVec_neg, b, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, pow_two, mul_inv]
  ring
