module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Formal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Components
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalQShellFacts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.PolyProof
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Frame calculus

Contents:

* Interpreting formal expressions
* Calculus in the lifted frame
* Lifted frame commutators
* Transport ODE with parameters
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Interpreting formal expressions

This file mediates between the two presentations (Defs analytic,
Formal polynomial). Keeping both is deliberate: despite near
duplication for the equations themselves, this lets the former be an
ordinary user-facing API while the latter suits computation and
verification. Below, mostly simp lemmas certifying the correspondence.
`sat_actual` etc. identify equations with key polynomial lists.
-/

namespace Formal
open PolyProof
open PolyProof.Exp (eval)

section
variable {V : Type} (ρ : V → ℝ)

@[simp] theorem eval_half (x) : eval ρ (half x) = eval ρ x / 2 := by
  simp [half, Lit.val, div_eq_mul_inv, one_add_one_eq_two]

@[simp] theorem eval_nat (n : Nat) : eval ρ (nat n) = n := Exp.eval_nat ..

@[simp] theorem eval_ite (p : Prop) [Decidable p] (x y) :
    eval ρ (if p then x else y) = if p then eval ρ x else eval ρ y :=
  apply_ite (eval ρ) ..

@[simp] theorem eval_sum2 (v) : eval ρ (sum2 v) = ∑ i, eval ρ (v i) := by
  rw [Fin.sum_univ_two]
  rfl

@[simp] theorem eval_sum3 (v) : eval ρ (sum3 v) = ∑ i, eval ρ (v i) := by
  rw [Fin.sum_univ_three]
  rfl

@[simp] theorem eval_sum4 (v) : eval ρ (sum4 v) = ∑ i, eval ρ (v i) := by
  rw [Fin.sum_univ_four]
  rfl

def ceval (x : C V) : ℂ := ⟨eval ρ x.re, eval ρ x.im⟩

@[simp] theorem eval_cre (x) : eval ρ (C.re x) = (ceval ρ x).re := rfl
@[simp] theorem eval_cim (x) : eval ρ (C.im x) = (ceval ρ x).im := rfl

@[simp] theorem ceval_zero : ceval ρ 0 = 0 :=
  Complex.ext (Exp.eval_zero ρ) (Exp.eval_zero ρ)

@[simp] theorem ceval_add (x y) : ceval ρ (x+y) = ceval ρ x + ceval ρ y := rfl
@[simp] theorem ceval_neg (x) : ceval ρ (-x) = -ceval ρ x := rfl
@[simp] theorem ceval_sub (x y) : ceval ρ (x-y) = ceval ρ x - ceval ρ y :=
  (sub_eq_add_neg (ceval ρ x) (ceval ρ y)).symm

@[simp] theorem ceval_mul (x y) : ceval ρ (x*y) = ceval ρ x * ceval ρ y := by
  apply Complex.ext
  · rw [Complex.mul_re]
    exact Exp.eval_sub ρ (x.re*y.re) (x.im*y.im)
  · rw [Complex.mul_im]
    rfl

@[simp] theorem ceval_ofPair (v) :
    ceval ρ (C.ofPair v) = cplx (fun i => eval ρ (v i)) := rfl

@[simp] theorem ceval_conj (x) :
    ceval ρ (C.conj x) = (starRingEnd ℂ) (ceval ρ x) := rfl

@[simp] theorem ceval_i (x) :
    ceval ρ (C.i x) = Complex.I * ceval ρ x := by
  apply Complex.ext
  · rw [Complex.I_mul_re]
    rfl
  · rw [Complex.I_mul_im]
    rfl

@[simp] theorem ceval_mulR (r x) :
    ceval ρ (C.mulR r x) = eval ρ r * ceval ρ x := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    rfl
  · rw [Complex.im_ofReal_mul]
    rfl

@[simp] theorem ceval_half (x) :
    ceval ρ (C.halfC x) = ceval ρ x / 2 := by
  apply Complex.ext <;> simp [ceval, C.halfC, -eval_cre, -eval_cim]

@[simp] theorem eval_part (x i) :
    eval ρ (C.part x i) = part (ceval ρ x) i := by
  simp [C.part, part]

@[simp] theorem eval_stf (x ij) :
    eval ρ (C.stf x ij) = stf (ceval ρ x) ij := by
  cases ij <;> rfl

theorem ceval_zero_iff (x) : x.eqs.sem (ZeroAt ρ) ↔ ceval ρ x = 0 := by
  rw [Complex.ext_iff]
  rfl
end

/-! ## Evaluation on jets -/

/-- Stores one derivative in the lifted frame. -/
structure Jet where
  y : ℝ
  s : State
  der : Dir → State

def coord (s : State) : Slot → ℝ := Sum.elim s.1 s.2

def Jet.env (J : Jet) : First → ℝ
  | .y => J.y
  | .f => DN.f J.s
  | .fi => (DN.f J.s)⁻¹
  | .slot i => coord J.s i
  | .d r i => coord (J.der r) i

variable (J : Jet)

@[simp] theorem eval_y : eval J.env y = J.y := rfl
@[simp] theorem eval_f : eval J.env f = DN.f J.s := rfl
@[simp] theorem eval_fi : eval J.env fi = (DN.f J.s)⁻¹ := rfl
@[simp] theorem eval_val (i) : eval J.env (val i) = coord J.s i := rfl
@[simp] theorem eval_d (r i) : eval J.env (d r i) = coord (J.der r) i := rfl

@[simp] theorem eval_sLL : eval J.env sLL = DN.sLL J.s := rfl

@[simp] theorem eval_sL (i) :
    eval J.env (sL i) = DN.sL J.s i := rfl
@[simp] theorem eval_ss (i j) :
    eval J.env (ss i j) = DN.ss J.s i j := rfl
@[simp] theorem eval_P (i) :
    eval J.env (P i) = DN.P J.s i := rfl
@[simp] theorem eval_χ (i j) :
    eval J.env (χ i j) = DN.chi J.s i j := rfl
@[simp] theorem eval_E (i j) :
    eval J.env (E i j) = DN.E J.s i j := rfl
@[simp] theorem eval_b (i) :
    eval J.env (b i) = DN.b J.s i := rfl
@[simp] theorem eval_k :
    eval J.env k = DN.k J.y J.s := rfl
@[simp] theorem eval_q (i) :
    eval J.env (q i) = DN.q J.y J.s i := rfl
@[simp] theorem eval_μ (i j) :
    eval J.env (μ i j) = DN.mu J.y J.s i j := rfl

@[simp] theorem ceval_dx_val (i) :
    ceval J.env (dx val i) = DN.dx J.s.1 i := rfl

@[simp] theorem ceval_dx_d (r i) :
    ceval J.env (dx (d r) i) = DN.dx (J.der r).1 i := rfl

@[simp] theorem ceval_dz_val (i) :
    ceval J.env (dz val i) = DN.dz J.s.2 i := rfl

@[simp] theorem ceval_dz_d (r i) :
    ceval J.env (dz (d r) i) = DN.dz (J.der r).2 i := rfl

@[simp] theorem ceval_w : ∀ n, ceval J.env (w n) = weyl J.s n
  | 0 | 1 | 2 | 3 | 4 => rfl
  | _+5 => ceval_zero _

@[simp] theorem eval_two {V : Type} (ρ : V → ℝ) :
    eval ρ 2 = 2 := Exp.eval_ofNat ρ 2
@[simp] theorem eval_four {V : Type} (ρ : V → ℝ) :
    eval ρ 4 = 4 := Exp.eval_ofNat ρ 4

theorem ceval_conn (t h r i) :
    ceval J.env (conn t h r i) =
      DN.conn J.s (eval J.env t)
        (fun a => eval J.env (h a)) (fun a => eval J.env (r a)) i := by
  simp [conn, DN.conn]

@[simp] theorem ceval_connL (i) :
    ceval J.env (connL i) = DN.connL J.y J.s i := by
  simp [connL, DN.connL, ceval_conn, Pi.zero_def]

@[simp] theorem ceval_connN (i) :
    ceval J.env (connN i) = DN.connN J.s i := by
  simp [connN, DN.connN, ceval_conn, Pi.zero_def]

@[simp] theorem ceval_connE (a i) :
    ceval J.env (connE a i) = DN.connE J.y J.s a i := by
  simp [connE, DN.connE, ceval_conn]

@[simp] theorem eval_wedge (v w) :
    eval J.env (wedge v w) = DN.wedge
      (fun a => eval J.env (v a)) (fun a => eval J.env (w a)) := by
  simp [wedge, DN.wedge]

@[simp] theorem eval_eps (i j) :
    eval J.env (eps i j) = DN.eps i j := by
  simp [eps, DN.eps]

@[simp] theorem eval_coul (i j) :
    eval J.env (coul i j) = DN.coul J.s i j := by
  simp [coul, DN.coul]

@[simp] theorem eval_incoming (j) :
    eval J.env (incoming j) = DN.incoming J.s j := by
  simp [incoming, DN.incoming]

@[simp] theorem eval_cLN :
    eval J.env cLN = DN.cLN J.y J.s := by
  simp [cLN, DN.cLN, DN.wedge]

@[simp] theorem eval_cLE (i) :
    eval J.env (cLE i) = DN.cLE J.y J.s i := by
  simp [cLE, DN.cLE, DN.wedge]

@[simp] theorem eval_cNE (i) :
    eval J.env (cNE i) = DN.cNE J.y J.s i := by
  simp [cNE, DN.cNE]

@[simp] theorem eval_cEE :
    eval J.env cEE = DN.cEE J.y J.s := by
  simp [cEE, DN.cEE]

@[simp] theorem eval_rhsL (i) :
    eval J.env (rhsL i) = DN.rhsL J.y J.s i := by
  cases i <;> simp [rhsL, DN.rhsL]

@[simp] theorem eval_rhsN (i) :
    eval J.env (rhsN i) = DN.rhsN J.y J.s i := by
  have quarter (z : ℝ) : z / 2 / 2 = z / 4 := by ring
  cases i <;> simp [rhsN, DN.rhsN, pow_two, quarter]

def Jet.scr (J : Jet) (i) := J.der (.e i)

@[simp] theorem eval_scrL (i) :
    eval J.env (scrL i) = DN.scrL J.scr i := by
  cases i <;> simp [scrL, DN.scrL, Jet.scr]

@[simp] theorem eval_scrN (i) :
    eval J.env (scrN i) = DN.scrN J.scr i := by
  cases i <;> simp [scrN, DN.scrN, Jet.scr]

@[simp] theorem eval_rot (v i) :
    eval J.env (rot v i) = DN.rot (fun j => eval J.env (v j)) i := by
  simp [rot, DN.rot]

@[simp] theorem eval_rot3 (v i) :
    eval J.env (rot3 v i) = DN.rot3 (fun j => eval J.env (v j)) i := by
  simp [rot3, DN.rot3]

@[simp] theorem eval_rot2 (v i) :
    eval J.env (rot2 v i) = DN.rot2 (fun j k => eval J.env (v j k)) i := by
  simp [rot2, DN.rot2]

@[simp] theorem eval_vA (i) :
    eval J.env (vA i) = DN.vA J.s i := by
  cases i <;> simp [vA, DN.vA, mul_assoc]

@[simp] theorem eval_vB (i) :
    eval J.env (vB i) = DN.vB J.s i := by
  cases i <;> simp [vB, DN.vB, mul_assoc]

@[simp] theorem eval_cross3 (v w i) :
    eval J.env (cross3 v w i) = DN.cross3
      (fun j => eval J.env (v j)) (fun j => eval J.env (w j)) i := by
  simp [cross3, DN.cross3]

@[simp] theorem eval_lapse (i) :
    eval J.env (lapse i) = DN.lapse J.y J.s J.scr i := by
  simp [lapse]
  rfl

@[simp] theorem eval_twist (i j) :
    eval J.env (twist i j) = DN.twist J.y J.s J.scr (J.der .N) i j := by
  simp [twist, DN.twist, div_eq_mul_inv]
  rfl

@[simp] theorem eval_ric (i j) :
    eval J.env (ric i j) = DN.ric J.y J.s J.scr (J.der .N) i j := by
  simp [ric, DN.ric]
  rfl

@[simp] theorem eval_cop (i) :
    eval J.env (cop i) = DN.cop J.y J.s J.scr (J.der .L) i := by
  simp [cop, DN.cop]
  rfl

@[simp] theorem eval_cot (i j) :
    eval J.env (cot i j) = DN.cot J.y J.s J.scr (J.der .L) i j := by
  simp [cot, DN.cot]
  rfl

@[simp] theorem eval_gauss (j) :
    eval J.env (gauss j) = DN.gauss J.y J.s J.scr j := by
  simp [gauss]
  rfl

@[simp] theorem eval_codazzi (j) :
    eval J.env (codazzi j) = DN.codazzi J.y J.s J.scr j := by
  simp [codazzi]
  rfl

@[simp] theorem eval_col :
    eval J.env col = DN.col J.y J.s J.scr := by
  simp [col, DN.col]
  rfl

@[simp] theorem eval_coeScr (j) :
    eval J.env (coeScr j) = DN.coeScr J.y J.s J.scr j := by
  simp [coeScr]
  rfl

/-! ## Equations -/

/-- Simultaneous vanishing on the jet. -/
def Holds (a : Eqs First) (J : Jet) := a.sem (ZeroAt J.env)

theorem holds_unit : Holds unit J := by
  change eval _ (f * fi - 1) = 0
  simp [DN.f, Real.exp_ne_zero]

theorem holds_dup : Holds dup J ↔ agree J.s := by
  refine forall_congr' (fun i => ?_)
  rw [ceval_zero_iff, dupOf, ceval_sub, ceval_dx_val, ceval_dz_val, sub_eq_zero]

theorem holds_rowsN :
    Holds rowsN J ↔ (J.der .N).1 = DN.rhsN J.y J.s + DN.scrN J.scr := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  change eval J.env (rowN i) = 0 ↔ _
  simp [rowN, sub_eq_zero]
  rfl

theorem holds_rowsL :
    Holds rowsL J ↔ (J.der .L).2 = DN.rhsL J.y J.s + DN.scrL J.scr := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  change eval J.env (rowL i) = 0 ↔ _
  simp [rowL, sub_eq_zero]
  rfl

theorem holds_spin : Holds spin J ↔ J.der .V = (DN.vA J.s, DN.vB J.s) := by
  rw [Prod.ext_iff, funext_iff, funext_iff]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · change eval J.env (spinA i) = 0 ↔ _
    simp [spinA, sub_eq_zero]
    rfl
  · change eval J.env (spinB i) = 0 ↔ _
    simp [spinB, sub_eq_zero]
    rfl

theorem holds_single (p) : Holds (.single p) J ↔ eval J.env p = 0 := .rfl

theorem holds_and (a b) : Holds (a ⋏' b) J ↔ Holds a J ∧ Holds b J := .rfl

theorem holds_each {α : Type} [Choices α] (f : α → Eqs First) :
    Holds (.each f) J ↔ ∀ i, Holds (f i) J := .rfl

theorem holds_outRes : Holds outRes J ↔
    (∀ i, DN.cop J.y J.s J.scr (J.der .L) i = 0) ∧
    (∀ i j, DN.cot J.y J.s J.scr (J.der .L) i j +
      DN.cot J.y J.s J.scr (J.der .L) j i = 0) := by
  simp [outRes, symCot, each2, each1, holds_and, holds_each, holds_single]

theorem holds_incomingRes : Holds incomingRes J ↔
    (∀ i, DN.lapse J.y J.s J.scr i = 0) ∧
    (∀ i j, DN.twist J.y J.s J.scr (J.der .N) i j = 0) ∧
    (∀ i j, DN.ric J.y J.s J.scr (J.der .N) i j = 0) := by
  simp [incomingRes, each2, each1, holds_and, holds_each, holds_single]

theorem holds_corner : Holds corner J ↔
    (∀ j, DN.gauss J.y J.s J.scr j = 0) ∧
    (∀ j, DN.codazzi J.y J.s J.scr j = 0) ∧
    DN.col J.y J.s J.scr = 0 ∧
    (∀ j, DN.coeScr J.y J.s J.scr j = 0) := by
  simp [corner, sectionRes, sectionCot, each1, holds_and, holds_each, holds_single, and_assoc]

/-! ## Realization by frame derivatives -/

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Derivative along a lifted frame direction. -/
def op (v : Field) (r : Dir) (g : Shell → T) (x : Shell) : T :=
  match r with
  | .L => - dy g x
  | .N => (DN.f (v x))⁻¹ • (du g x + ∑ j, DN.b (v x) j • dang j g x)
  | .e i => ∑ j, DN.E (v x) i j • dang j g x
  | .V => dv g x

def actual (v : Field) (x : Shell) : Jet :=
  ⟨x.1.2, v x, fun r => op v r v x⟩

variable {v : Field} {x : Shell}

theorem sat_actual :
    Sat v x ↔ Holds rowsN (actual v x) ∧ Holds rowsL (actual v x) := by
  rw [sat_iff, holds_rowsN, holds_rowsL]
  rfl

private theorem scr_actual : (actual v x).scr = DN.e v x := rfl

theorem out_actual :
    OutAt v x ↔ 0 < det (v x) ∧ Holds outFace (actual v x) := by
  simp only [outFace, holds_and, holds_spin, holds_dup, holds_rowsL, holds_outRes]
  rw [scr_actual, show (actual v x).der .L = L v x from rfl]
  refine ⟨fun h => ⟨h.det_pos, h.spin, h.dup, h.rowsL, h.cp, h.cs⟩, ?_⟩
  rintro ⟨hd, hv, hu, hr, h1, h2⟩
  exact ⟨⟨hd, hu, hv⟩, rowsL_iff.mp hr, h1, h2⟩

theorem in_actual :
    InAt v x ↔ 0 < det (v x) ∧ Holds inFace (actual v x) := by
  simp only [inFace, holds_and, holds_spin, holds_dup, holds_rowsN, holds_incomingRes]
  rw [scr_actual, show (actual v x).der .N = N v x from rfl]
  refine ⟨fun h => ⟨h.det_pos, h.spin, h.dup, h.rowsN, h.lapse_eq, h.twist_eq, h.ric_eq⟩, ?_⟩
  rintro ⟨hd, hv, hu, hr, h1, h2, h3⟩
  exact ⟨⟨hd, hu, hv⟩, rowsN_iff.mp hr, h1, h2, h3⟩

theorem corner_actual : CornerAt v x ↔ Holds corner (actual v x) := by
  rw [holds_corner, scr_actual]
  exact ⟨fun h => ⟨h.gauss_eq, h.codazzi_eq, h.col_eq, h.coeScr_eq⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end Formal

/-!
# Calculus in the lifted frame

Packages `op` derivative calculus. Evaluating a total derivative
gives an actual derivative (`read_D`); so on tubes we can formally
differentiate along tangential directions. Also trace congruences.
-/

section Calculus

/-! ## Slots and regularity -/

open Formal PolyProof

def projection (i : Slot) : State →L[ℝ] ℝ :=
  match i with
  | .inl j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ..)
  | .inr j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ..)

@[simp] theorem projection_apply (i : Slot) (s : State) : projection i s = coord s i := by
  cases i <;> rfl

section

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {n : ℕ∞} {x : T} {s : T → State}

theorem coord_reg (hs : CAt n s x) (i) : CAt n (fun t => coord (s t) i) x := by
  simp_rw [← projection_apply]
  exact (projection i).contDiff.contDiffAt.comp x hs

theorem state_reg_iff : CAt n s x ↔ ∀ i, CAt n (fun t => coord (s t) i) x :=
  ⟨fun h => coord_reg h, fun h =>
    (contDiffAt_pi.mpr fun i => h (.inl i)).prodMk
      (contDiffAt_pi.mpr fun i => h (.inr i))⟩

theorem f_reg (hs : CAt n s x) : CAt n (fun t => f (s t)) x :=
  (coord_reg hs (.inr .F)).exp

theorem fi_reg (hs : CAt n s x) : CAt n (fun t => (f (s t))⁻¹) x :=
  (f_reg hs).inv (Real.exp_ne_zero _)

theorem eval_reg {V : Type} {r : T → V → ℝ}
    (h : ∀ i, CAt n (fun t => r t i) x) (p : Exp V) :
    CAt n (fun t => p.eval (r t)) x := by
  induction p with
  | var i => exact h i
  | lit c => exact contDiffAt_const
  | neg _ ih => exact ih.neg
  | add _ _ ih j => exact ih.add j
  | mul _ _ ih j => exact ih.mul j

theorem env_reg {J : T → Jet}
    (hy : CAt n (fun t => (J t).y) x)
    (hs : CAt n (fun t => (J t).s) x)
    (hd : ∀ r, CAt n (fun t => (J t).der r) x) :
    ∀ i, CAt n (fun t => (J t).env i) x
  | .y => hy
  | .f => f_reg hs
  | .fi => fi_reg hs
  | .slot i => coord_reg hs i
  | .d r i => coord_reg (hd r) i

theorem rhs_reg (hs : CAt n s x) {y : T → ℝ} (hy : CAt n y x) :
    CAt n (fun t => rhsN (y t) (s t)) x ∧
      CAt n (fun t => rhsL (y t) (s t)) x := by
  let j (t : T) : Jet := ⟨y t, s t, 0⟩
  have h := eval_reg (env_reg (J := j) hy hs fun _ => contDiffAt_const)
  constructor
  · refine contDiffAt_pi.mpr fun i => ?_
    simpa only [eval_rhsN] using h (Formal.rhsN i)
  · refine contDiffAt_pi.mpr fun i => ?_
    simpa only [eval_rhsL] using h (Formal.rhsL i)

end

theorem b_reg {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {n : ℕ∞} {s : T → State} {x} (hs : CAt n s x) :
    CAt n (fun t => b (s t)) x :=
  contDiffAt_pi.mpr fun j => coord_reg hs (.inr (.b j))

theorem coeff_reg (n : ℕ∞) : ContDiff ℝ n coeff := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hs : CAt n Prod.snd x := contDiffAt_snd
  have hf := f_reg hs
  obtain ⟨ha, hb⟩ := rhs_reg hs contDiffAt_fst.fst.snd
  exact ((hf.smul ha).prodMk hb).prodMk
    ((b_reg hs).neg.prodMk ((contDiff_cross.contDiffAt.comp x hs).prodMk (hf.div_const 2)))

/-! ## Lifted frame -/

def vec (v : Field) (r : Dir) (x : Shell) : Shell :=
  match r with
  | .L => -((0, 1), 0)
  | .N => (f (v x))⁻¹ • (((1, 0), 0) + ∑ j, b (v x) j • angVec j x)
  | .e i => ∑ j, E (v x) i j • angVec j x
  | .V => angVec 2 x

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

theorem op_eq (v : Field) (r : Dir) (g : Shell → T) (x : Shell) :
    op v r g x = fderiv ℝ g x (vec v r x) := by
  cases r <;> simp only [op, vec, du, dy, dang_eq, ← dang_two,
    map_neg, map_add, map_sum, map_smul]

variable {m n : ℕ∞} {x : Shell} {v : Field}

theorem vec_joint {p : T} {v : T → State} {y : T → Shell}
    (hy : CAt n y p) (hv : CAt n v p) (r : Dir) :
    CAt n (fun t => vec (fun _ => v t) r (y t)) p := by
  have ha i := (angVec i).contDiff.contDiffAt.comp _ hy
  cases r with
  | L => exact contDiffAt_const
  | V => exact ha 2
  | N =>
    refine (fi_reg hv).smul (contDiffAt_const.add ?_)
    exact ContDiffAt.sum fun j _ =>
      (coord_reg hv (.inr (.b j))).smul (ha j)
  | e i =>
    exact ContDiffAt.sum fun j _ =>
      (coord_reg hv (.inr (.E i j))).smul (ha j)

theorem vec_reg (hv : CAt n v x) (r : Dir) : CAt n (vec v r) x :=
  vec_joint contDiffAt_id hv r

theorem op_reg (r : Dir) (hv : CAt m v x) {g : Shell → T}
    (hg : CAt n g x) (hm : m + 1 ≤ n) : CAt m (op v r g) x := by
  rw [show op v r g = _ from funext (op_eq v r g)]
  exact (hg.fderiv_right (by exact_mod_cast hm)).clm_apply (vec_reg hv r)

theorem op_self_reg (hv : CAt n v x) (hm : m + 1 ≤ n) (r : Dir) :
    CAt m (op v r v) x :=
  op_reg r (hv.of_le <| by exact_mod_cast (le_self_add.trans hm)) hv hm

theorem op_linear {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (r : Dir) (A : T →L[ℝ] U)
    {g : Shell → T} (hg : DifferentiableAt ℝ g x) :
    op v r (fun t => A (g t)) x = A (op v r g x) := by
  rw [op_eq, op_eq]
  exact DFunLike.congr_fun (A.hasFDerivAt.comp x hg.hasFDerivAt).fderiv _

theorem op_coord (r : Dir) (i : Slot) {g : Field} (hg : DifferentiableAt ℝ g x) :
    op v r (fun t => coord (g t) i) x = coord (op v r g x) i := by
  simp_rw [← projection_apply]
  exact op_linear _ _ hg

theorem op_const (v : Field) (r : Dir) (c : T) (x : Shell) :
    op v r (fun _ => c) x = 0 := by simp [op_eq]

theorem op_add (r : Dir) {g h : Shell → T}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    op v r (fun t => g t + h t) x = op v r g x + op v r h x := by
  simp [op_eq, fderiv_fun_add hg hh]

theorem op_neg (r : Dir) (g : Shell → T) :
    op v r (fun t => -g t) x = - op v r g x := by simp [op_eq]

theorem op_smul (r : Dir) {g : Shell → ℝ} {h : Shell → T}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    op v r (fun t => g t • h t) x =
      op v r g x • h x + g x • op v r h x := by
  simp [op_eq, fderiv_fun_smul hg hh, add_comm]

theorem op_f (r : Dir) (hv : DifferentiableAt ℝ v x) :
    op v r (fun t => f (v t)) x = f (v x) * F (op v r v x) := by
  let A := projection (.inr .F)
  rw [op_eq, op_eq]
  exact DFunLike.congr_fun (A.hasFDerivAt.comp x hv.hasFDerivAt).exp.fderiv _

theorem op_fi (r : Dir) (hv : DifferentiableAt ℝ v x) :
    op v r (fun t => (f (v t))⁻¹) x = - (f (v x))⁻¹ * F (op v r v x) := by
  -- Differentiate exp(-F).
  simp only [op_eq, f, ← Real.exp_neg]
  rw [neg_mul, ← mul_neg]
  let A := projection (.inr .F)
  exact DFunLike.congr_fun (A.hasFDerivAt.comp x hv.hasFDerivAt).neg.exp.fderiv _

theorem op_y (v : Field) (r : Dir) (x : Shell) :
    op v r (fun t => t.1.2) x = if r = .L then -1 else 0 := by
  rw [op_eq]
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).snd
  rw [h.fderiv]
  change (vec v r x).1.2 = _
  cases r <;> simp [vec, Prod.fst_sum, angVec_apply]

/-! ## Evaluate expressions as functions -/

namespace Formal

def env2 (v : Field) (x : Shell) : Second → ℝ
  | .low i => (actual v x).env i
  | .dd r s i => coord (op v r (op v s v) x) i

def read1 (v : Field) (p : Ex) (x : Shell) := p.eval (actual v x).env
def read2 (v : Field) (p : Ex2) (x : Shell) := p.eval (env2 v x)

lemma actual_reg (hv : CAt n v x) (hm : m + 1 ≤ n) :
    ∀ i, CAt m (fun t => (actual v t).env i) x :=
  env_reg contDiffAt_fst.snd (hv.of_le <| by exact_mod_cast (le_self_add.trans hm))
    (op_self_reg hv hm)

lemma read1_reg (hv : CAt n v x) (hm : m + 1 ≤ n) (p : Ex) :
    CAt m (read1 v p) x := eval_reg (actual_reg hv hm) p

lemma env2_reg (hv : CAt n v x) (hm : m + 1 + 1 ≤ n) :
    ∀ i, CAt m (fun t => env2 v t i) x := by
  have h₁ : m + 1 ≤ n := le_self_add.trans hm
  intro i
  cases i with
  | low i => exact actual_reg hv h₁ i
  | dd r s i =>
    exact coord_reg (op_reg r
      (hv.of_le <| by exact_mod_cast (le_self_add.trans h₁))
      (op_self_reg hv hm s) le_rfl) i

lemma read2_reg (hv : CAt n v x) (hm : m + 1 + 1 ≤ n) (p : Ex2) :
    CAt m (read2 v p) x := eval_reg (env2_reg hv hm) p

lemma read_up (p : Ex) : read2 v (up p) x = read1 v p x :=
  Exp.eval_bind p (env2 v x) _

def Holds2 (v : Field) (x : Shell) (Γ : Eqs Second) :=
  Γ.sem (ZeroAt (env2 v x))

theorem holds_lift {Γ : Eqs First} (h : Holds Γ (actual v x)) :
    Holds2 v x (Γ.map up) :=
  Γ.imp (Q := ZeroAt (env2 v x) ∘ up) (fun _ hp => (read_up _).trans hp) h

lemma read_dVar (r : Dir) (hv : CAt 2 v x) (i) :
    read2 v (dVar r i) x = op v r (fun t => (actual v t).env i) x := by
  have dv := hv.differentiableAt (by decide)
  cases i with
  | y =>
    change _ = op v r (fun t => t.1.2) x
    simp [op_y, dVar, read2]
  | f =>
    rw [dVar, read_up]
    exact (op_f r dv).symm
  | fi =>
    rw [dVar, read_up]
    exact (op_fi r dv).symm
  | slot i =>
    rw [dVar, read_up]
    exact (op_coord r i dv).symm
  | d s i =>
    exact (op_coord r i ((op_self_reg hv (m := 1) (by decide) s).differentiableAt
      (by decide))).symm

theorem read_D (r : Dir) (hv : CAt 2 v x) (p : Ex) :
    read2 v (D r p) x = op v r (read1 v p) x := by
  have dr (p : Ex) : DifferentiableAt ℝ (read1 v p) x :=
    (read1_reg hv (m := 1) (by decide) p).differentiableAt (by decide)
  induction p with
  | var i => exact read_dVar r hv i
  | lit l =>
    exact (Exp.eval_zero _).trans (op_const v r l.val x).symm
  | neg p ih =>
    exact (congrArg Neg.neg ih).trans (op_neg _ _).symm
  | add p q ih j =>
    exact (congrArg₂ (· + ·) ih j).trans (op_add r (dr p) (dr q)).symm
  | mul p q ih j =>
    change read2 v (D r p) x * read2 v (up q) x +
      read2 v (up p) x * read2 v (D r q) x = _
    rw [read_up, read_up, ih, j]
    exact (op_smul r (dr p) (dr q)).symm

end Formal

/-! ## Tangential directions -/

open Set

/-- The direction is tangential to the tube, for any choice
of field (in the sense of preserving equality of functions). -/
def Tangent (s : Set Plane) (r : Dir) : Prop :=
  ∀ {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {x : Shell}, x ∈ tube s → ∀ {v w : Field}, v x = w x →
    ∀ {g h : Shell → T}, CAt 1 g x → CAt 1 h x → EqOn g h (tube s) →
      op v r g x = op w r h x

private theorem op_N_congr {s : Set Plane} (hx : x ∈ tube s)
    {w : Field} (hvw : v x = w x)
    {g h : Shell → T} (hg : CAt 1 g x) (hh : CAt 1 h x)
    (eq : EqOn g h (tube s)) (hu : du g x = du h x) :
    op v .N g x = op w .N h x := by
  have hg' := hg.differentiableAt (by decide)
  have hh' := hh.differentiableAt (by decide)
  simp only [op, hvw, hu, fun j => dang_congr j hg' hh' hx eq]

theorem tangent_V {s} : Tangent s .V := by
  intro T _ _ x hx _ _ _ g h hg hh eq
  exact dv_congr (hg.differentiableAt (by decide))
    (hh.differentiableAt (by decide)) hx eq

theorem tangent_e {s} (i) : Tangent s (.e i) := by
  intro T _ _ x hx _ _ hvw g h hg hh eq
  have hg' := hg.differentiableAt (by decide)
  have hh' := hh.differentiableAt (by decide)
  simp only [op, hvw, fun j => dang_congr j hg' hh' hx eq]

theorem tangent_L_line {s : Set ℝ} {a b : ℝ} (hab : a ≠ b) :
    Tangent (s ×ˢ uIcc a b) .L := by
  intro T _ _ x hx _ _ _ g h hg hh eq
  exact congrArg Neg.neg (dy_congr_line hab hx.1.2
    (hg.differentiableAt (by decide)) (hh.differentiableAt (by decide))
    (fun _ hy => eq ⟨⟨hx.1.1, hy⟩, hx.2⟩))

theorem tangent_N_line {s : Set ℝ} {a b : ℝ} (hab : a ≠ b) :
    Tangent (uIcc a b ×ˢ s) .N := by
  intro T _ _ x hx _ _ hvw g h hg hh eq
  exact op_N_congr hx hvw hg hh eq (du_congr_line hab hx.1.1
    (hg.differentiableAt (by decide)) (hh.differentiableAt (by decide))
    (fun _ hu => eq ⟨⟨hu, hx.1.2⟩, hx.2⟩))

theorem tangent_all {s : Set Plane} (hs : s ⊆ closure (interior s)) :
    ∀ r, Tangent s r
  | .V => tangent_V
  | .e i => tangent_e i
  | .L => by
    intro hx _ _ _ g h hg hh eq
    exact congrArg Neg.neg (du_dy_congr hs hg hh hx eq).2
  | .N => by
    intro hx _ _ hvw g h hg hh eq
    exact op_N_congr hx hvw hg hh eq (du_dy_congr hs hg hh hx eq).1

namespace Formal

variable {s : Set Plane}

variable {K : Set Shell}

private theorem tree_point {α : Type} {P : Shell → α → Prop}
    (tr : PolyProof.Tree α) (h : ∀ x ∈ K, tr.All (P x)) :
    tr.All (fun a => ∀ x ∈ K, P x a) := by
  induction tr with
  | nil => trivial
  | leaf => exact h
  | node l r ih j =>
    exact ⟨ih (fun x hx => (h x hx).1), j (fun x hx => (h x hx).2)⟩

theorem sem_point {V : Type} {P : Shell → Exp V → Prop} {Γ : Eqs V}
    (h : ∀ x ∈ K, Γ.sem (P x)) :
    Γ.sem (fun p => ∀ x ∈ K, P x p) :=
  (Γ.all _).mp (tree_point _ (fun x hx => (Γ.all _).mpr (h x hx)))

/-- Differentiating tangentially equations holding on a tube. -/
theorem holds_D {r} (hr : Tangent s r) {Γ : Eqs First}
    (h : ∀ x ∈ tube s, Holds Γ (actual v x))
    (hx : x ∈ tube s) (hv : CAt 2 v x) :
    (Γ.map (D r)).sem (ZeroAt (env2 v x)) := by
  show Γ.sem (ZeroAt (env2 v x) ∘ D r)
  refine Γ.imp ?_ (sem_point h)
  intro p hp
  change read2 v (D r p) x = 0
  rw [read_D r hv,
    hr hx (show v x = v x from rfl)
      (read1_reg hv (by decide) p) (contDiffAt_const (c := (0 : ℝ)))
      (fun z hz => hp z hz), op_const]

end Formal

/-! ## Equality of duplicated derivatives -/

def gapProj (i : Fin 3) (a : Fin 2) :=
  projection (.inl (.d i.succ a)) - projection (.inr (.d i.castSucc a))

theorem agree_iff {s} : agree s ↔ ∀ i a, gapProj i a s = 0 := by
  simp only [agree, gapProj, sub_apply, projection_apply, sub_eq_zero]
  refine forall_congr' fun i => ?_
  constructor
  · intro h a
    rcases a with ⟨_ | _ | _, ha⟩
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
    · omega
  · exact fun h => Complex.ext (h 0) (h 1)

variable {s : Set Plane}

private theorem through_agree (hv : CAt 1 v x)
    (h : ∀ z ∈ tube s, agree (v z))
    {t : Shell}
    (hz : ∀ g : Shell → ℝ, CAt 1 g x → EqOn g (fun _ => 0) (tube s) →
      fderiv ℝ g x t = 0) :
    agree (fderiv ℝ v x t) := by
  rw [agree_iff]
  intro i a
  let g := gapProj i a
  have m := hv.differentiableAt (by decide)
  have r := DFunLike.congr_fun (g.hasFDerivAt.comp x m.hasFDerivAt).fderiv t
  exact r.symm.trans (hz _ (g.contDiff.contDiffAt.comp x hv)
    (fun z hz => agree_iff.mp (h z hz) i a))

theorem agree_op (hv : CAt 1 v x) (hx : x ∈ tube s)
    (h : ∀ z ∈ tube s, agree (v z)) {r} (hr : Tangent s r) :
    agree (op v r v x) := by
  rw [op_eq]
  apply through_agree hv h
  intro g hg hg0
  rw [← op_eq, hr hx (show v x = v x from rfl) hg contDiffAt_const hg0, op_const]

theorem agree_planar (hs : s ⊆ closure (interior s)) (hv : CAt 1 v x)
    (hx : x ∈ tube s) (h : ∀ z ∈ tube s, agree (v z)) :
    agree (du v x) ∧ agree (dy v x) := by
  constructor
  · apply through_agree hv h
    intro g hg hg0
    exact (du_dy_congr hs hg contDiffAt_const hx hg0).1.trans (by simp [du])
  · apply through_agree hv h
    intro g hg hg0
    exact (du_dy_congr hs hg contDiffAt_const hx hg0).2.trans (by simp [dy])

theorem agree_all (hv : CAt 1 v x) (hx : x ∈ tube s)
    (h : ∀ z ∈ tube s, agree (v z)) (hu : agree (du v x)) (hy : agree (dy v x)) (r) :
    agree (op v r v x) := by
  cases r with
  | L =>
    rw [agree_iff]
    intro i a
    rw [op, map_neg, agree_iff.mp hy, neg_zero]
  | N =>
    have ha (j) : agree (dang j v x) := by
      apply through_agree hv h
      intro g hg hg0
      exact (dang_congr j (hg.differentiableAt (by decide))
        (differentiableAt_const _) hx hg0).trans (by simp [dang])
    rw [agree_iff]
    intro i a
    simp only [op, map_smul, map_add, map_sum, agree_iff.mp hu,
      fun j => agree_iff.mp (ha j), smul_zero, Finset.sum_const_zero, add_zero]
  | V => exact agree_op hv hx h tangent_V
  | e i => exact agree_op hv hx h (tangent_e i)

/-! ## Congruence -/

private theorem scr_eq (J : Jet) : J.scr = fun i => J.der (.e i) := rfl

theorem out_congr {w : Field} (hl : Tangent s .L) (hv : CAt 1 v x)
    (hw : CAt 1 w x) (h : EqOn v w (tube s)) (hx : x ∈ tube s) :
    OutAt v x ↔ OutAt w x := by
  simp only [out_actual, outFace, holds_and, holds_spin, holds_dup,
    holds_rowsL, holds_outRes, actual, scr_eq,
    hl hx (h hx) hv hw h, tangent_V hx (h hx) hv hw h,
    fun i => tangent_e i hx (h hx) hv hw h, h hx]

theorem in_congr {w : Field} (hn : Tangent s .N) (hv : CAt 1 v x)
    (hw : CAt 1 w x) (h : EqOn v w (tube s)) (hx : x ∈ tube s) :
    InAt v x ↔ InAt w x := by
  simp only [in_actual, inFace, holds_and, holds_spin, holds_dup,
    holds_rowsN, holds_incomingRes, actual, scr_eq,
    hn hx (h hx) hv hw h, tangent_V hx (h hx) hv hw h,
    fun i => tangent_e i hx (h hx) hv hw h, h hx]

theorem corner_congr {w : Field} (hv : CAt 1 v x)
    (hw : CAt 1 w x) (h : EqOn v w (tube s)) (hx : x ∈ tube s) :
    CornerAt v x ↔ CornerAt w x := by
  simp only [corner_actual, holds_corner, actual, scr_eq,
    fun i => tangent_e i hx (h hx) hv hw h, h hx]

theorem perfect_iff :
    Perfect v x ↔ OutAt v x ∧ InAt v x ∧ CornerAt v x :=
  ⟨fun h => ⟨h.out, h.inc, h.corner⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem perfect_actual : Perfect v x ↔ 0 < det (v x) ∧ Holds complete (actual v x) := by
  rw [perfect_iff, out_actual, in_actual, corner_actual]
  exact ⟨fun ⟨⟨a, b⟩, ⟨_, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, ⟨a, c⟩, d⟩⟩

theorem perfect_tangent {w : Field} (ht : ∀ r, Tangent s r)
    (hv : CAt 1 v x) (hw : CAt 1 w x) (h : EqOn v w (tube s)) (hx : x ∈ tube s) :
    Perfect v x ↔ Perfect w x := by
  rw [perfect_iff, perfect_iff, out_congr (ht _) hv hw h hx,
    in_congr (ht _) hv hw h hx, corner_congr hv hw h hx]

theorem actual_same {w : Field} (hv : CAt 1 v x) (hw : CAt 1 w x)
    (h : EqOn v w (tube s)) (hx : x ∈ tube s)
    (hu : du v x = du w x) (hy : dy v x = dy w x) :
    actual v x = actual w x := by
  have hz := h hx
  have hd (r) : op v r v x = op w r w x := by
    cases r with
    | L => exact congrArg Neg.neg hy
    | N => exact op_N_congr hx hz hv hw h hu
    | e i => exact tangent_e i hx hz hv hw h
    | V => exact tangent_V hx hz hv hw h
  simp only [actual, hz, hd]

/-! ## Cauchy data traces at the gate -/

private theorem same_rhs {w : Field} (hv : CAt 1 v x) (hw : CAt 1 w x)
    (h : EqOn v w (tube s)) (hx : x ∈ tube s)
    (pv : Sat v x) (pw : Sat w x) :
    (du v x).1 = (du w x).1 ∧ (dy v x).2 = (dy w x).2 := by
  have hz := h hx
  have hd (j) : dang j v x = dang j w x :=
    dang_congr j (hv.differentiableAt (by decide)) (hw.differentiableAt (by decide)) hx h
  obtain ⟨vu, vy⟩ := pv
  obtain ⟨wu, wy⟩ := pw
  rw [Char.Coeff.uEq] at vu wu
  rw [Char.Coeff.yEq, neg_one_smul] at vy wy
  simp only [hz, hd] at vu vy
  exact ⟨vu.trans wu.symm, neg_injective (vy.trans wy.symm)⟩

-- Along a nonvertical planar graph.

private theorem graph_der {d : ℝ} {y : ℝ → ℝ}
    (hv : CAt 1 v x) (hy : y x.1.1 = x.1.2) (hd : HasDerivAt y d x.1.1) :
    HasDerivAt (fun u => v ((u, y u), x.2)) (du v x + d • dy v x) x.1.1 := by
  let p (u : ℝ) : Shell := ((u, y u), x.2)
  have hp : p x.1.1 = x := by simp [p, hy]
  have hp' : HasDerivAt p ((1, d), 0) x.1.1 :=
    (((hasDerivAt_id' x.1.1).prodMk hd).prodMk (hasDerivAt_const _ x.2) :)
  have hv' := (hv.differentiableAt (by decide)).hasFDerivAt
  rw [← hp] at hv'
  have h := hv'.comp_hasDerivAt x.1.1 hp'
  have e : (((1, d), 0) : Shell) = ((1, 0), 0) + d • (((0, 1), 0) : Shell) := by
    simp [Prod.smul_mk]
  rw [hp, e, map_add, map_smul] at h
  exact h

/-- Cauchy values determine all first derivatives:
the system already fixes one per block, then use tangential equality
(gate is a graph with nowhere zero slope). -/
theorem gate_trace {c g : ℝ} (hc : c < 0) (hg : 0 < g)
    (hs : s = {p | p.1 ≤ c ∧ (-p.1)*p.2 = g}) (hx : x ∈ tube s)
    {w : Field} (hv : CAt 1 v x) (hw : CAt 1 w x)
    (h : EqOn v w (tube s)) (pv : Sat v x) (pw : Sat w x) :
    du v x = du w x ∧ dy v x = dy w x := by
  obtain ⟨h₁, h₂⟩ := same_rhs hv hw h hx pv pw
  subst s
  let t := x.1.1
  have neg (u : ℝ) (hu : u ∈ Iic c) : u < 0 := lt_of_le_of_lt hu hc
  have ht : t ∈ Iic c := hx.1.1
  let y (u : ℝ) := g / -u
  let d := g / (-t)^2
  have nz (u) (hu : u ∈ Iic c) : -u ≠ 0 := neg_ne_zero.mpr (neg u hu).ne
  have hy : y t = x.1.2 :=
    (div_eq_iff (nz _ ht)).2 ((mul_comm ..).trans hx.1.2).symm
  have der : HasDerivAt y d t := by
    simpa [d] using! (hasDerivAt_const t g).div (hasDerivAt_id' t).neg (nz _ ht)
  have same : ∀ u ∈ Iic c, v ((u, y u), x.2) = w ((u, y u), x.2) := by
    intro u hu
    apply h
    exact ⟨⟨hu, (mul_comm ..).trans (div_mul_cancel₀ g (nz _ hu))⟩, hx.2⟩
  have hd : du v x + d • dy v x = du w x + d • dy w x :=
    (uniqueDiffOn_Iic c t ht).eq_deriv _
      (graph_der hv hy der).hasDerivWithinAt
      ((graph_der hw hy der).hasDerivWithinAt.congr same (same _ ht))
  rw [Prod.ext_iff, Prod.fst_add, Prod.fst_add, h₁, Prod.snd_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, Prod.smul_snd, h₂] at hd
  have nd : d ≠ 0 := div_ne_zero hg.ne' (pow_ne_zero _ (nz _ ht))
  exact ⟨Prod.ext h₁ (add_right_cancel hd.2),
    Prod.ext (smul_right_injective _ nd (add_left_cancel hd.1)) h₂⟩

end Calculus

/-!
# Lifted frame commutators

Expand a frame derivative `op` in background derivatives. Hence
`commutator`: bracket of these fields = prescribed bracket +
correction `delta` (expressed even if the frame degenerates).
`background_pair` is the contribution from bracketing purely
background derivatives (cross product in angular directions).
-/

namespace Formal
open scoped PolyProof.Tactic

open PolyProof

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Background frame U, Y, Ωj. -/
def background : Key → (Shell → T) → (Shell → T)
  | .inl a => if a = 0 then du else dy
  | .inr j => dang j

variable {x : Shell} {v : Field}

theorem background_reg {n : ℕ∞} {g : Shell → T} (hg : CAt (n+1) g x) (k) :
    CAt n (background k g) x := by
  cases k with
  | inl a =>
    rw [background]
    split
    · exact hg.du le_rfl
    · exact hg.dy le_rfl
  | inr j => exact hg.dang _ le_rfl

theorem sum_dir {U : Type} [AddCommMonoid U] (a : Dir → U) :
    ∑ r, a r = a .L + a .N + a (.e 0) + a (.e 1) + a .V := by
  rw [show Finset.univ = ({.L, .N, .e 0, .e 1, .V} : Finset Dir) by decide]
  simp [add_assoc]

@[simp] theorem eval_sumDir {V : Type} (ρ : V → ℝ) (f : Dir → Exp V) :
    (sumDir f).eval ρ = ∑ r, (f r).eval ρ := by rw [sum_dir]; rfl

theorem op_expansion (v : Field) (r : Dir) (g : Shell → T) (x : Shell) :
    op v r g x = ∑ k, read1 v (component r k) x • background k g x := by
  cases r <;> simp [Fintype.sum_sum_type, Fin.sum_univ_two, op, component,
    read1, background, smul_add, actual, Finset.smul_sum, mul_smul, dang_two]

theorem component_der (hv : CAt 1 v x) (r s k) :
    DifferentiableAt ℝ (read1 v (component s k)) x ∧
    op v r (read1 v (component s k)) x = read1 v (dComponent r s k) x := by
  have dv := hv.differentiableAt (by decide)
  have dc (i) := (coord_reg hv i).differentiableAt (by decide)
  have df := (fi_reg hv).differentiableAt (by decide)
  have nf : op v r (read1 v fi) x = read1 v (-fi * d r (.inr .F)) x :=
    op_fi r dv
  have z : read1 v 0 x = 0 := Exp.eval_zero _
  cases s with
  | N =>
    cases k with
    | inl a =>
      simp only [component, dComponent]
      split
      · exact ⟨df, nf⟩
      · exact ⟨differentiableAt_const _, (op_const ..).trans z.symm⟩
    | inr j =>
      have dd := dc (.inr (.b j))
      refine ⟨df.mul dd, (op_smul r df dd).trans ?_⟩
      rw [op_coord _ _ dv, op_fi _ dv]
      rfl
  | e i =>
    cases k with
    | inl a => exact ⟨differentiableAt_const _, (op_const ..).trans z.symm⟩
    | inr j => exact ⟨dc (.inr (.E i j)), op_coord _ (.inr (.E i j)) dv⟩
  | _ =>
    cases k <;> simp only [component] <;> (try split) <;>
      unfold read1 <;> simp only [dComponent, Exp.eval_zero, Exp.eval_one, Exp.eval_neg] <;>
      exact ⟨differentiableAt_const _, op_const ..⟩

theorem op_sum {ι : Type} [Fintype ι] {g : ι → Shell → T}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (r) :
    op v r (fun z => ∑ i, g i z) x = ∑ i, op v r (g i) x := by
  simp only [op_eq, fderiv_fun_sum (fun i _ => hg i), sum_apply]

variable {g : Shell → T}

private theorem twice (hv : CAt 1 v x) (hg : CAt 2 g x) (r s) :
    op v r (op v s g) x =
      (∑ k, read1 v (dComponent r s k) x • background k g x) +
      ∑ k, ∑ j, (read1 v (component r k) x * read1 v (component s j) x)
        • background k (background j g) x := by
  have bg (k) := (background_reg (n := 1) hg k).differentiableAt (by decide)
  have dc := component_der hv r s
  rw [show op v s g = _ from funext (op_expansion v s g),
    op_sum (fun k => (dc k).1.fun_smul (bg k)),
    Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [op_smul _ (dc k).1 (bg k), (dc k).2, op_expansion, Finset.smul_sum]
  simp only [← mul_smul, mul_comm]

private theorem angular_pair (A B : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → T)
    (c : Fin 3 → T) (h : ∀ i, H i (i+1) - H (i+1) i = c (i+2)) :
    ∑ i, ∑ j, (A i * B j) • (H i j - H j i) =
      ∑ k, (A (k+1) * B (k+2) - A (k+2) * B (k+1)) • c k := by
  have h' (i) : H (i+1) i - H i (i+1) = -c (i+2) := by rw [← h, neg_sub]
  simp only [Fin.sum_univ_three, sub_self, smul_zero, zero_add, add_zero]
  erw [h 0, h 1, h 2, h' 0, h' 1, h' 2]
  simp only [smul_neg, sub_smul]
  simp only [sub_eq_add_neg]
  simp only [show (1:Fin 3)+1=2 by rfl, show (2:Fin 3)+2=1 by rfl,
    show (1:Fin 3)+2=0 by rfl, show (2:Fin 3)+1=0 by rfl, zero_add]
  ac_rfl

private theorem background_pair (hg : CAt 2 g x) (r s) :
    ∑ k, ∑ j, (read1 v (component r k) x * read1 v (component s j) x) •
      (background k (background j g) x - background j (background k g) x) =
      ∑ k, read1 v (strike r s k) x • background k g x := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, background, ite_true,
    ite_false, one_ne_zero, du_dy hg, fun i => du_dang i hg, fun i => dy_dang i hg,
    sub_self, smul_zero, add_zero, Finset.sum_const_zero, zero_add, strike, read1,
    Exp.eval_zero, zero_smul, cross3, Exp.eval_sub, Exp.eval_mul, Function.comp_apply]
  exact angular_pair (fun i => read1 v (component r (.inr i)) x)
    (fun i => read1 v (component s (.inr i)) x)
    (fun i j => dang i (dang j g) x) _ (fun i => dang_comm i hg)

private theorem subtract_pair {ι : Type} [Fintype ι]
    (A B : ι → ℝ) (H : ι → ι → T) :
    (∑ k, ∑ j, (A k * B j) • H k j) - (∑ k, ∑ j, (B k * A j) • H k j) =
    ∑ k, ∑ j, (A k * B j) • (H k j - H j k) := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem commutator_raw (hv : CAt 1 v x) (hg : CAt 2 g x) (r s) :
    op v r (op v s g) x - op v s (op v r g) x =
      ∑ k, read1 v (rawBracket r s k) x • background k g x := by
  rw [twice hv hg, twice hv hg, add_sub_add_comm, subtract_pair
    (fun k => read1 v (component r k) x) (fun k => read1 v (component s k) x)
    (fun k j => background k (background j g) x), background_pair hg]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← sub_smul, ← add_smul,
    rawBracket, read1, Exp.eval_add, Exp.eval_sub]

theorem commutator (hv : CAt 1 v x) (hg : CAt 2 g x) (r s) :
    op v r (op v s g) x - op v s (op v r g) x -
      (∑ t, read1 v (bracket r s t) x • op v t g x) =
      ∑ k, read1 v (delta r s k) x • background k g x := by
  rw [commutator_raw hv hg]
  simp only [op_expansion, Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Finset.sum_sub_distrib, ← sub_smul, delta,
    read1, Exp.eval_sub, eval_sumDir, Exp.eval_mul]

theorem read_commDiff (hv : CAt 2 v x) (r s i) :
    read2 v (commDiff r s i) x = ∑ k, read1 v (delta r s k) x *
      coord (background k v x) i := by
  simp only [commDiff, read2, Exp.eval_sub]
  rw [show ∀ p, (up p).eval (env2 v x) = _ from fun p => read_up p]
  simp only [read1, eval_sumDir, Exp.eval_mul]
  have h := congrArg (projection i) (commutator (hv.of_le (by decide)) hv r s)
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, projection_apply] at h
  exact h

def baseVec (k : Key) (x : Shell) : Shell :=
  match k with
  | .inl a => if a = 0 then ((1, 0), 0) else ((0, 1), 0)
  | .inr j => angVec j x

theorem background_eq (k : Key) (g : Shell → T) (x : Shell) :
    background k g x = fderiv ℝ g x (baseVec k x) := by
  cases k with
  | inl a =>
    simp only [background, baseVec]
    split <;> rfl
  | inr j => exact congrFun (dang_eq _) x

/-- The full system implies the frame commutation laws. -/
theorem flat : Proves (unit ⋏' complete) flatBracket := by
  poly_conseq

end Formal

/-!
# Transport ODE with parameters

`Travel.evolve_smooth`: solve any smooth affine system along u or y,
from initial data on a graph. For characteristic-face data generation
and for frame construction in the geometric bridge.
-/

open Set

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Affine on rays from 0. A convenient polynomial test;
together with differentiability this already gives affine. -/
def RadAff (f : T → T) : Prop :=
  ∀ (t : ℝ) (z : T), f (t • z) = (1 - t) • f 0 + t • f z

private theorem aff_eq {f : T → T} (h : RadAff f)
    (hf : DifferentiableAt ℝ f 0) (z : T) :
    f z = fderiv ℝ f 0 z + f 0 := by
  have hd := hf.hasFDerivAt.hasLineDerivAt z
  simp only [HasLineDerivAt, zero_add, fun t => h t z, ← AffineMap.lineMap_apply_module] at hd
  exact sub_eq_iff_eq_add.mp (AffineMap.hasDerivAt_lineMap.unique hd)

theorem affine_flows [CompleteSpace T] {f : ℝ → T → T} {a b : ℝ}
    (hr : ∀ t ∈ uIcc a b, ∀ z, CAt 1 (Function.uncurry f) (t, z))
    (ha : ∀ t ∈ uIcc a b, RadAff (f t)) (x) :
    Ode.Flows f a b x := by
  let A (t : ℝ) := fderiv ℝ (f t) 0
  let g (t : ℝ) := f t 0
  have hA : Ode.Coeff A a b :=
    fun t ht => ContDiffAt.fderiv (g := fun _ => 0) (hr t ht 0) contDiffAt_const (by decide)
  have hg : ContinuousOn g (uIcc a b) := fun t ht =>
    ((hr t ht 0).continuousAt.comp (f := fun t => (t, (0:T)))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have h := hA.duhamel_hasDerivWithinAt hg x
  let y (r : ℝ) := Ode.prop A a r x +
    ∫ u in a..r, Ode.prop A u r (g u)
  refine ⟨y, fun t ht => ⟨Ode.regular_of_contDiffAt (hr t ht _) (by decide), ?_⟩, by simp [y]⟩
  have hd : CAt 1 (f t) 0 :=
    (hr t ht 0).comp (f := fun z => (t, z)) (0:T) (contDiffAt_const.prodMk contDiffAt_id)
  rw [aff_eq (ha t ht) (hd.differentiableAt (by decide))]
  exact h t ht

/-- Axis along which to solve a transport ODE. -/
inductive Travel
  | kU
  | kY

namespace Travel

variable (q : Travel)

def time (x : Shell) : ℝ :=
  match q with
  | .kU => x.1.1
  | .kY => x.1.2

def set (x : Shell) (t : ℝ) : Shell :=
  match q with
  | .kU => ((t, x.1.2), x.2)
  | .kY => ((x.1.1, t), x.2)

@[simp] theorem set_set (x t r) : q.set (q.set x t) r = q.set x r := by cases q <;> rfl
@[simp] theorem set_time (x) : q.set x (q.time x) = x := by cases q <;> rfl
@[simp] theorem time_set (x t) : q.time (q.set x t) = t := by cases q <;> rfl

theorem time_reg (n : ℕ∞) (x) : CAt n q.time x := by
  cases q with
  | kU => exact contDiffAt_fst.fst
  | kY => exact contDiffAt_fst.snd

theorem set_reg {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {n : ℕ∞} {x : S} {g : S → Shell} {t : S → ℝ}
    (hg : CAt n g x) (ht : CAt n t x) :
    CAt n (fun z => q.set (g z) (t z)) x := by
  cases q with
  | kU => exact (ht.prodMk hg.fst.snd).prodMk hg.snd
  | kY => exact (hg.fst.fst.prodMk ht).prodMk hg.snd

def rate (g : Shell → T) :=
  match q with
  | .kU => du g
  | .kY => dy g

variable {x : Shell} {n : ℕ∞}

theorem hasDeriv {g : Shell → T} (hg : CAt 1 g x) :
    HasDerivAt (fun r => g (q.set x r)) (q.rate g x) (q.time x) := by
  have d := hg.differentiableAt (by decide)
  cases q with
  | kU => exact hasDerivAt_u d
  | kY => exact hasDerivAt_y d

theorem hasDeriv_set {g : Shell → T} (t) (hg : CAt 1 g (q.set x t)) :
    HasDerivAt (fun r => g (q.set x r)) (q.rate g (q.set x t)) t := by
  simpa using q.hasDeriv hg

/-- Transport from an initial time; initial data evaluated on that slice. -/
def evolve (f : Shell → T → T) (a : Shell → ℝ) (g : Shell → T)
    (x : Shell) :=
  Ode.flow (fun t => f (q.set x t)) (a x) (q.time x) (g (q.set x (a x)))

variable {f : Shell → T → T} {g : Shell → T} {a : Shell → ℝ}

theorem evolve_start (hx : q.time x = a x) :
    q.evolve f a g x = g x := by simp [evolve, ← hx]

theorem evolve_set (ha : ∀ x t, a (q.set x t) = a x) (x t) :
    q.evolve f a g (q.set x t) =
      Ode.flow (fun t => f (q.set x t)) (a x) t (g (q.set x (a x))) := by
  simp [evolve, ha]

private theorem line_reg (x t z)
    (hf : CAt n (Function.uncurry f) (q.set x t, z)) :
    CAt n (Function.uncurry (fun t => f (q.set x t))) (t, z) :=
  hf.comp (t, z) (f := fun p => (q.set x p.1, p.2))
    ((q.set_reg contDiffAt_const contDiffAt_fst).prodMk contDiffAt_snd)

open Filter
open scoped Topology

/-- Given regular coefficients and initial data,
the evolution is regular and satisfies the ODE. Ambient
regularity (even if the interval is degenerate). We use affinity
to get existence for the given trajectory, then parameter
regularity of the flow. -/
theorem evolve_smooth [CompleteSpace T]
    (hn : 1 ≤ n) (ha : CAt n a x) (ha' : ∀ x t, a (q.set x t) = a x)
    (hg : CAt n g (q.set x (a x)))
    (hf : ∀ t ∈ uIcc (a x) (q.time x), ∀ z, CAt n (Function.uncurry f) (q.set x t, z))
    (hlin : ∀ t ∈ uIcc (a x) (q.time x), RadAff (f (q.set x t))) :
    CAt n (q.evolve f a g) x ∧
      ∀ᶠ y in 𝓝 x, HasDerivAt (fun r => q.evolve f a g (q.set y r))
        (f y (q.evolve f a g y)) (q.time y) := by
  let v x t := f (q.set x t)
  let start y := g (q.set y (a y))
  let args y := (y, a y, q.time y, start y)
  have flows : Ode.Flows (v x) (a x) (q.time x) (start x) :=
    affine_flows (fun t ht z => q.line_reg x t z
      ((hf t ht z).of_le (by exact_mod_cast hn))) hlin _
  have reg : CAt n args x := contDiffAt_id.prodMk (ha.prodMk ((q.time_reg n x).prodMk
    (hg.comp x (f := fun y => q.set y (a y)) (q.set_reg contDiffAt_id ha))))
  have param (t) (ht : t ∈ uIcc (a x) (q.time x)) (z) :
      CAt n (fun p : Shell × ℝ × T => v p.1 p.2.1 p.2.2) (x, t, z) :=
    (hf t ht z).comp (x, t, z) (f := fun p => (q.set p.1 p.2.1, p.2.2))
      ((q.set_reg contDiffAt_fst contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
  obtain ⟨hr, he⟩ := Ode.contDiffAt_flow_param hn flows
    (fun t ht => param t ht _)
  refine ⟨hr.comp x (f := args) reg, ?_⟩
  filter_upwards [reg.continuousAt.eventually he] with y hy
  simp_rw [q.evolve_set ha']
  change Ode.Flows (fun t => f (q.set y t)) (a y) (q.time y) (g (q.set y (a y))) at hy
  simpa only [set_time] using! hy.hasDerivAt

theorem evolve_unique
    (hf : ∀ t ∈ uIcc (a x) (q.time x), ∀ z, CAt 1 (Function.uncurry f) (q.set x t, z))
    (h : ∀ t ∈ uIcc (a x) (q.time x), HasDerivAt (fun r => g (q.set x r))
      (f (q.set x t) (g (q.set x t))) t) :
    q.evolve f a g x = g x := by
  have sol : Ode.Sol (fun t => f (q.set x t)) (fun r => g (q.set x r))
      (uIcc (a x) (q.time x)) :=
    fun t ht => ⟨Ode.regular_of_contDiffAt (q.line_reg x t _ (hf t ht _)) (by decide),
      (h t ht).hasDerivWithinAt⟩
  simpa only [set_time] using! sol.flow_eq

end Travel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
