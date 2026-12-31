module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Dirac
import Mathlib.Tactic.Module

/-!
# Second order identities for the spin two system

ADS qecho (spin two). We give the *scalarizing square* argument. The
Dirac system `D` and its compatibility system `Q` are first order. All
operators here are constant-coefficient combinations of the right-frame
derivatives (noncommuting). Writing

* `d = ∂ₜ + 2χ`, where `χ` is a square root of −1,
* `A = symcurl − 2`, `B = curl / 2 − 2`, `G` the trace-free symmetric
  gradient, `L` the divergence (`WCart.div`),

we have

* `D = (d + χ A, L)ᵗ`, `Q = (L, −d − χ B)`.

Define reverse operators

* `T = (d − χ A, −(3/2) G)`, `R = (−(3/2) G, −d + χ B)ᵗ`.

Then `QD = 0`, and

* `TD = □`, `DT + RQ = □`, `QR = □`, where

`□ = d² + 1 − ∆` is a **scalar operator**, acting componentwise; ∆
is the sum of squares of spatial frame derivatives on a scalar. In
particular one can launch `T u` to solve `D(Tu) = □u` whenever
`Qu = 0`. Conversely a homogeneous solution of D solves the scalar
equation.

Here these identities are stated purely algebraically on **2-jets**;
the hypothesis `Jet` says just that the second derivatives are consistent
with the first via the bracket. All tensor inputs are required symmetric
trace-free. No analysis.

We prove the spatial identities

* `LA = BL`, `AG = GB`,
* `A² − (3/2) GL = 1 − ∆`, `B² − (3/2) LG = 1 − ∆`

by elementary component calculations (exploiting cyclic symmetry);
then infer the spacetime relations by linear algebra. Also include the
noncharacteristic test for the spatial symbol (useful for a normal derivative
on a timelike wall).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.D2

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix WCart

variable {E : Type} [Field E]

def A (C : M3 E) (dC : Fin 3 → M3 E) : M3 E :=
  symcurl C dC - (2 : E) • C

def B (v : V3 E) (dv : Fin 3 → V3 E) : V3 E :=
  (1 / 2 : E) • curl v dv - (2 : E) • v

def G (dv : Fin 3 → V3 E) : M3 E :=
  .of fun i j => (dv i j + dv j i) / 2 -
                  (if i = j then 1 else 0) * ((∑ k, dv k k) / 3)

/-- Reverse first-order operator T, from Dirac sources to unknowns. -/
def back (χ : E) (b : RHS E) (db : Fin 4 → RHS E) : M3 E :=
  (db 0).1 + (2 * χ) • b.1 + (-χ) • A b.1 (fun i => (db i.succ).1)
    + (-(3 / 2 : E)) • G (fun i => (db i.succ).2)

/-- Reverse first-order operator R for the compatibility equation. -/
def co (χ : E) (v : V3 E) (dv : Fin 4 → V3 E) : RHS E :=
  (-(3 / 2 : E) • G (dv ∘ Fin.succ),
    (-1 : E) • (dv 0 + (2 * χ) • v) + χ • B v (dv ∘ Fin.succ))

variable {M : Type} [AddCommGroup M]

/-- Scalarizing square. Expanded form assumes χ² = −1. -/
def wave [Module E M] (χ : E)
    (f : M) (df : Fin 4 → M) (ddf : Fin 4 → Fin 4 → M) : M :=
  ddf 0 0 + (4 * χ) • df 0 - (3 : E) • f - ∑ i : Fin 3, ddf i.succ i.succ

def SpJet (df : Fin 3 → M) (ddf : Fin 3 → Fin 3 → M) : Prop :=
  ∀ i, ddf (fstC i) (sndC i) - ddf (sndC i) (fstC i) = -(df i + df i)

/-- The only jet constraint, from `[e_i, e_j] = -2 e_k`. -/
structure Jet (df : Fin 4 → M) (ddf : Fin 4 → Fin 4 → M) : Prop where
  space : SpJet (fun i => df i.succ) (fun i j => ddf i.succ j.succ)
  time (i : Fin 3) : ddf 0 i.succ = ddf i.succ 0

/-! ## Spatial identities -/

theorem A_symm {C : M3 E} (hc : Cᵀ = C) (dC) :
    (A C dC)ᵀ = A C dC := by
  ext i j
  have hs : C j i = C i j := congrFun (congrFun hc i) j
  simp only [A, symcurl, transpose_apply, Matrix.sub_apply, of_apply, Matrix.smul_apply, hs]
  rw [add_comm (_ - _)]

theorem G_symm (dv : Fin 3 → V3 E) :
    (G dv)ᵀ = G dv := by
  ext i j
  simp only [G, transpose_apply, of_apply]
  simp only [eq_comm, add_comm]

theorem sum_rotate (i : Fin 3) (f : Fin 3 → M) :
    ∑ j, f j = f i + f (fstC i) + f (sndC i) := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> abel

theorem cycle (i : Fin 3) :
    fstC (fstC i) = sndC i ∧ fstC (sndC i) = i ∧
    sndC (fstC i) = i ∧ sndC (sndC i) = fstC i ∧
    i ≠ fstC i ∧ fstC i ≠ sndC i ∧ sndC i ≠ i ∧
    fstC i ≠ i ∧ sndC i ≠ fstC i ∧ i ≠ sndC i := by
  fin_cases i <;> decide

theorem eliminate (i : Fin 3) {C : M3 E} (hc : Stf C) :
    C (fstC i) i = C i (fstC i) ∧
    C (sndC i) (fstC i) = C (fstC i) (sndC i) ∧
    C i (sndC i) = C (sndC i) i ∧
    C (sndC i) (sndC i) = -(C i i + C (fstC i) (fstC i)) := by
  have hs : ∀ a b, C b a = C a b :=
    fun a b => congrFun (congrFun hc.1 a) b
  have ht := hc.2
  rw [trace, sum_rotate i] at ht
  exact ⟨hs .., hs .., hs .., eq_neg_of_add_eq_zero_right ht⟩

theorem SpJet.eliminate {df : Fin 3 → M} {ddf} (hj : SpJet df ddf) (i : Fin 3) :
    ddf (fstC i) (sndC i) = -(df i + df i) + ddf (sndC i) (fstC i) ∧
    ddf (sndC i) i = -(df (fstC i) + df (fstC i)) + ddf i (sndC i) ∧
    ddf i (fstC i) = -(df (sndC i) + df (sndC i)) + ddf (fstC i) i := by
  simp only [← sub_eq_iff_eq_add]
  refine ⟨hj i, ?_, ?_⟩
  · simpa only [cycle i] using hj (fstC i)
  · simpa only [cycle i] using hj (sndC i)

omit [Field E] in
theorem symm_ext {C C' : M3 E} (h : Cᵀ = C) (h' : C'ᵀ = C')
    (diag : ∀ i, C i i = C' i i)
    (off : ∀ i, C i (fstC i) = C' i (fstC i)) : C = C' := by
  ext i j
  have : i = j ∨ j = fstC i ∨ i = fstC j := by
    fin_cases i <;> fin_cases j <;> decide
  rcases this with rfl|rfl|rfl
  · exact diag _
  · exact off _
  · rw [← h, ← h']
    exact off _

-- Normalize cycles, symmetry, trace and bracket before ring.

local macro "cycle_nf" i:term:max hj:term:max "[" h:term,* "]" : tactic =>
  `(tactic|
    simp only [A, B, div, G, symcurl, curl, of_apply,
      sum_rotate $i, cycle $i, SpJet.eliminate $hj $i,
      Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
      Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, ite_true, ite_false, $[$h:term],*])

/-- A² − 3/2 GL = 1 − ∆. -/
theorem AA [CharZero E] {C : M3 E} {dC ddC}
    (h : Stf C) (h1 : ∀ i, Stf (dC i)) (h2 : ∀ i j, Stf (ddC i j))
    (hj : SpJet dC ddC) :
    A (A C dC) (fun i => A (dC i) (ddC i)) -
      (3 / 2 : E) • G (fun i => div (ddC i)) =
    C - ∑ i, ddC i i := by
  apply symm_ext
  · rw [transpose_sub, A_symm (A_symm h.1 dC), transpose_smul, G_symm]
  · simp only [transpose_sub, h.1, transpose_sum, fun i => (h2 i i).1]
  all_goals
    intro i
    cycle_nf i hj [fun k => eliminate i (h1 k), fun k l => eliminate i (h2 k l)]
    ring

/-- LA = BL. -/
theorem div_A [CharZero E] {dC : Fin 3 → M3 E} {ddC}
    (h1 : ∀ i, Stf (dC i)) (h2 : ∀ i j, Stf (ddC i j))
    (hj : SpJet dC ddC) :
    div (fun i => A (dC i) (ddC i)) = B (div dC) (fun i => div (ddC i)) := by
  funext i
  cycle_nf i hj [fun k => eliminate i (h1 k), fun k l => eliminate i (h2 k l)]
  ring

/-- B² − 3/2 LG = 1 − ∆. -/
theorem BB [CharZero E] (v : V3 E) {dv ddv} (hj : SpJet dv ddv) :
    B (B v dv) (fun i => B (dv i) (ddv i)) -
      (3 / 2 : E) • div (fun i => G (ddv i)) =
    v - ∑ i, ddv i i := by
  funext i
  cycle_nf i hj []
  ring

/-- AG = GB. -/
theorem A_G [CharZero E] {dv : Fin 3 → V3 E} {ddv} (hj : SpJet dv ddv) :
    A (G dv) (fun i => G (ddv i)) = G (fun i => B (dv i) (ddv i)) := by
  apply symm_ext (A_symm (G_symm dv) _) (G_symm _)
  all_goals
    intro i
    cycle_nf i hj []
    ring

/-! ## Linearity

Stated in eta-expanded form to allow rewriting inside derivative formulas.
-/

local macro "by_component" : tactic =>
  `(tactic| (
    ext
    simp only [A, B, div, G, symcurl, curl, of_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    <;> ring))

theorem A_add (C C' : M3 E) (dC dC' : Fin 3 → M3 E) :
    A (C + C') (fun i => dC i + dC' i) = A C dC + A C' dC' := by
  by_component

theorem A_smul (t : E) (C : M3 E) (dC : Fin 3 → M3 E) :
    A (t • C) (fun i => t • dC i) = t • A C dC := by
  by_component

theorem div_add (dC dC' : Fin 3 → M3 E) :
    div (fun i => dC i + dC' i) = div dC + div dC' := by
  by_component

theorem div_smul (t : E) (dC : Fin 3 → M3 E) :
    div (fun i => t • dC i) = t • div dC := by
  by_component

theorem B_add (v v' : V3 E) (dv dv' : Fin 3 → V3 E) :
    B (v + v') (fun i => dv i + dv' i) = B v dv + B v' dv' := by
  by_component

theorem B_smul (t : E) (v : V3 E) (dv : Fin 3 → V3 E) :
    B (t • v) (fun i => t • dv i) = t • B v dv := by
  by_component

theorem G_add (dv dv' : Fin 3 → V3 E) :
    G (fun i => dv i + dv' i) = G dv + G dv' := by
  by_component

theorem G_smul (t : E) (dv : Fin 3 → V3 E) :
    G (fun i => t • dv i) = t • G dv := by
  by_component

theorem A_zero :
    A (0 : M3 E) (fun _ => 0) = 0 := by
  simpa only [zero_smul] using A_smul (0 : E) 0 0

theorem div_zero :
    div (fun _ => (0 : M3 E)) = 0 := by
  simpa only [zero_smul] using div_smul (0 : E) 0

theorem B_zero :
    B (0 : V3 E) (fun _ => 0) = 0 := by
  simpa only [zero_smul] using B_smul (0 : E) 0 0

theorem G_zero :
    G (fun _ => (0 : V3 E)) = 0 := by
  simpa only [zero_smul] using G_smul (0 : E) 0

theorem dirac_eq (χ : E) (C : M3 E) (dC : Fin 4 → M3 E) :
    dirac χ C dC =
      (dC 0 + (2 * χ) • C + χ • A C (dC ∘ Fin.succ), div (dC ∘ Fin.succ)) := by
  unfold dirac A
  exact Prod.ext (by dsimp only; module) rfl

theorem compat_eq (χ : E) (b : RHS E) (db : Fin 4 → RHS E) :
    compat χ b db = div (fun i => (db i.succ).1) +
      (-1 : E) • ((db 0).2 + (2 * χ) • b.2) +
      (-χ) • B b.2 (fun i => (db i.succ).2) := by
  unfold compat B
  module

/-! ## Spacetime identities -/

variable [CharZero E] {χ : E}

/-- TD = □. -/
theorem back_dirac (hχ : χ ^ 2 = -1) {C : M3 E} {dC ddC}
    (h : Stf C) (h1 : ∀ i, Stf (dC i)) (h2 : ∀ i j, Stf (ddC i j))
    (hj : Jet dC ddC) :
    back χ (dirac χ C dC) (fun i => dirac χ (dC i) (ddC i)) =
      wave χ C dC ddC := by
  have H := sub_eq_iff_eq_add.mp (AA h (fun _ => h1 _) (fun _ _ => h2 ..) hj.space)
  simp only [back, dirac_eq, Function.comp_def, hj.time, wave, A_add, A_smul]
  rw [H]
  match_scalars <;> ring_nf <;> rw [hχ] <;> ring

/-- QD = 0. -/
theorem compat_dirac (χ : E) (C : M3 E) {dC ddC}
    (h1 : ∀ i, Stf (dC i)) (h2 : ∀ i j, Stf (ddC i j))
    (hj : Jet dC ddC) :
    compat χ (dirac χ C dC) (fun i => dirac χ (dC i) (ddC i)) = 0 := by
  simp only [compat_eq, dirac_eq, Function.comp_def, hj.time, div_add, div_smul]
  rw [div_A (fun _ => h1 _) (fun _ _ => h2 ..) hj.space]
  module

/-- QR = □. -/
theorem compat_co (hχ : χ ^ 2 = -1) (v : V3 E) {dv ddv} (hj : Jet dv ddv) :
    compat χ (co χ v dv) (fun i => co χ (dv i) (ddv i)) =
      wave χ v dv ddv := by
  simp only [compat_eq, co, Function.comp_def, hj.time, wave, div_smul, B_add, B_smul]
  rw [sub_eq_iff_eq_add.mp (BB v hj.space)]
  match_scalars <;> ring_nf <;> rw [hχ] <;> ring

/-- DT + RQ = □. -/
theorem dirac_back (hχ : χ ^ 2 = -1) {b : RHS E} {db ddb}
    (h : Stf b.1) (h1 : ∀ i, Stf (db i : RHS E).1)
    (h2 : ∀ i j, Stf (ddb i j : RHS E).1) (hj : Jet db ddb) :
    dirac χ (back χ b db) (fun i => back χ (db i) (ddb i)) +
      co χ (compat χ b db) (fun i => compat χ (db i) (ddb i)) =
    wave χ b db ddb := by
  have hc : SpJet (fun i => (db i.succ).1) (fun i j => (ddb i.succ j.succ).1) :=
    fun i => congrArg Prod.fst (hj.space i)
  have hv : SpJet (fun i => (db i.succ).2) (fun i j => (ddb i.succ j.succ).2) :=
    fun i => congrArg Prod.snd (hj.space i)
  apply Prod.ext
  · simp only [dirac_eq, back, co, compat_eq, wave,
      Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Prod.fst_sum,
      Function.comp_def, hj.time, A_add, A_smul, G_add, G_smul]
    rw [sub_eq_iff_eq_add.mp (AA h (fun _ => h1 _) (fun _ _ => h2 ..) hc), A_G hv]
    match_scalars <;> ring_nf <;> rw [hχ] <;> ring
  · simp only [dirac_eq, back, co, compat_eq, wave,
      Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Prod.snd_sum,
      Function.comp_def, hj.time, div_add, div_smul, B_add, B_smul]
    rw [div_A (fun _ => h1 _) (fun _ _ => h2 ..) hc, sub_eq_iff_eq_add.mp (BB b.2 hv)]
    match_scalars <;> ring_nf <;> rw [hχ] <;> ring

/-! ## Preservation of symmetric trace-free tensors -/

omit [CharZero E] in
theorem stf_zero : Stf (0 : M3 E) :=
  ⟨transpose_zero, trace_zero _ _⟩

omit [CharZero E] in
theorem stf_add {C C' : M3 E} (h : Stf C) (h' : Stf C') :
    Stf (C + C') :=
  ⟨by rw [transpose_add, h.1, h'.1], by rw [trace_add, h.2, h'.2, add_zero]⟩

omit [CharZero E] in
theorem stf_smul (t : E) {C : M3 E} (h : Stf C) :
    Stf (t • C) :=
  ⟨by rw [transpose_smul, h.1], by rw [trace_smul, h.2, smul_zero]⟩

theorem A_stf {C : M3 E} {dC} (h : Stf C) (h1 : ∀ i, Stf (dC i)) :
    Stf (A C dC) := by
  refine ⟨A_symm h.1 _, ?_⟩
  let i : Fin 3 := 0
  simp only [A, trace, sum_rotate i, diag_apply, Matrix.sub_apply, symcurl,
    of_apply, Matrix.smul_apply, smul_eq_mul, cycle i,
    eliminate i h, fun k => eliminate i (h1 k)]
  ring

theorem G_stf (dv : Fin 3 → V3 E) : Stf (G dv) := by
  refine ⟨G_symm _, ?_⟩
  simp only [trace, diag_apply, G, of_apply, ite_true, Fin.sum_univ_three]
  ring

theorem dirac_stf (χ : E) {C : M3 E} {dC}
    (h : Stf C) (h1 : ∀ i, Stf (dC i)) :
    Stf (dirac χ C dC).1 := by
  rw [dirac_eq]
  exact stf_add (stf_add (h1 _) (stf_smul _ h))
    (stf_smul _ (A_stf h (fun _ => h1 _)))

theorem back_stf (χ : E) {b : RHS E} {db}
    (h : Stf b.1) (h1 : ∀ i, Stf (db i : RHS E).1) :
    Stf (back χ b db) :=
  stf_add (stf_add (stf_add (h1 _) (stf_smul _ h))
    (stf_smul _ (A_stf h (fun _ => h1 _)))) (stf_smul _ (G_stf _))

/-! ## Symbol -/

/-- No nonzero symmetric trace-free tensor lies in the joint kernel
of the principal symbols at a unit spatial normal. -/
theorem normal {n : V3 E} (hn : ∑ i, n i ^ 2 = 1)
    {C : M3 E} (hc : Stf C)
    (ha : A 0 (fun i => n i • C) = 0)
    (hl : div (fun i => n i • C) = 0) : C = 0 := by
  have hj : SpJet (fun _ => 0) (fun i j => n i • (n j • C)) := by
    intro i
    dsimp only
    rw [smul_comm, sub_self, zero_add, neg_zero]
  have h := AA stf_zero (fun _ => stf_zero) (fun _ _ => stf_smul _ (stf_smul _ hc)) hj
  have haa (i : Fin 3) : A 0 (fun j => n i • (n j • C)) = 0 := by
    simpa only [smul_zero, ha] using A_smul (n i) 0 (fun j => n j • C)
  simp only [haa, div_smul, hl, smul_zero, A_zero, G_zero, sub_zero] at h
  simpa only [smul_smul, ← sq, ← Finset.sum_smul, hn, one_smul, zero_sub, neg_eq_zero]
    using h.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.D2
