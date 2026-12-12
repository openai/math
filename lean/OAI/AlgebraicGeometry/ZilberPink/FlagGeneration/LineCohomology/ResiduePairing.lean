module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Strictness
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.CupProduct

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Pairing by residue

Antiderivative of a Laurent polynomial less its (-1)-term.
Use to represent our pairing in the fiberVariation.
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

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

omit h in
lemma antidifferentiate (f : LP ℂ) :
    ∃ b, ∀ z, z ≠ 0 → HasDerivAt b (laurentEval z f - cf (-1) f / z) z := by
  let r := alter (fun k => (k:ℂ)⁻¹) (T 1 * f)
  have d : dz r = f - C (cf (-1) f) * T (-1) := by
    apply cf_ext; intro k
    rw [cf_dz, cf_alter, cf_T_mul, add_sub_cancel_right, map_sub, cf_C_mul, cf_T]
    split
    · subst k; simp
    · have e : k+1 ≠ 0 := by omega
      have n : ((k+1:ℤ):ℂ) ≠ 0 := by exact_mod_cast e
      rw [mul_inv_cancel_left₀ n, mul_zero, sub_zero]
  refine ⟨fun z => laurentEval z r, fun z hz => (laurentEval_der hz r).congr_deriv ?_⟩
  rw [d,map_sub,map_mul,laurentEval_C,laurentEval_T hz,_root_.zpow_neg,zpow_one,div_eq_mul_inv]

lemma pair {a f b g} (s : (L.page p).Cycle a f) (t : (L.page p).Cycle b g) :
    (L.wave V a f).Pair (L.wave V b g)
      (L.V.c.val * (L.page p).cupForm ((L.page p).cl a) ((L.page p).cl b)) := by
  let U := L.page p
  obtain ⟨r,d⟩ := antidifferentiate (U.ribbon a g - U.ribbon f (b-U.D g))
  refine ⟨fun z => L.V.c.val * r z, fun y =>
    ((d _ (V.nz y)).const_mul L.V.c.val).congr_deriv ?_⟩
  rw [(h.sound p).duet_cup s t, LaurentComplex.cup, LaurentComplex.chord_eq,LaurentComplex.chord_eq,
    map_sub,map_sub (cf (-1))]
  simp only [FiberVariation.Wave.differential, wave, ← map_sub (L.note V y),
    show (L.fiberVariation V).B = L.V.B from rfl, h.note_bell, h.bell_note,
    show (L.fiberVariation V).z = V.z from rfl]
  unfold U; ring

lemma signature (s : ¬ Geometry.Edge p)
    {a f b g} (u : (L.page p).Cycle a f) (v : (L.page p).Cycle b g)
    (q : (L.wave V a f).Conjugate (L.wave V b g)) :
    let r := L.V.c.val * (L.page p).cupForm ((L.page p).cl b) ((L.page p).cl a)
    r.im = 0 ∧ ∀ i, (L.page p).At i a f → (L.page p).At (L.V.w+1-i) b g →
      (L.page p).cl a ≠ 0 → 0 < (-1:ℝ)^i * r.re := by
  have t := (h.laws V).signature (h.clean V s) (h.tuned V u) (h.logs V s u)
    (h.tuned V v) (h.logs V s v) q (h.pair V v u)
  exact ⟨t.1, fun i ia ib n => t.2 i (high V ia) (high V ib) (fun e => n (h.cl_zero V s u e))⟩
