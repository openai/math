module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright.Profile
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Here
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# The board for symbolic positivity

The energy comparison has three terms that require subprincipal analysis.
Together their sheet (`scoreSheet`) can be computed purely algebraically
from the sheets for:

* A, B, P – principal multiplier, test and PDE principal, respectively
  (all from macro)
* K, C – kick and correction
* pure subprincipal from a patch (also derived from P).

Normalize everything so the calculations will involve only bounded (or
controlled) coefficients. We are then testing a `board`. In this file:

* normalization calculus and `score_balance` reducing to the board;
* A,B,P sheets, `slow_sheets` (bounds, exact components in terms of profile);
* conditions we'll need on K,C sheets: `Struck`, `Corrects`.

Continuation in `Ledger` (positivity given this data), `EchoKick` and
`Primitive` (providing it).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

attribute [local instance] Run.curr

open Solve
open scoped Matrix.Norms.Elementwise

/-! ## Normalization of score sheets

Normalize a sheet of order m as follows:
scale the principal and x-derivative by mass^(-m),
and the k-derivative and Weyl part by an additional mass.
With this convention truncated multiplication stays exactly the same.
-/

open Solve.Sheet (test weight)

abbrev balance (w : Loc) (m : ℝ) := weight (mass w) (mass w ^ (-m))

/-- The symbol being tested including patch. -/
@[expose] def board (x : X 4) (A B P K C : Sheet) (patch : ℝ) : Sheet :=
  test x B (Sheet.hash K A + Sheet.hash P (Sheet.sub (patch • P.a))) +
  test x C (Sheet.hash (P+K) A)

section

/-- Balanced scalar sheet. -/
abbrev scale (m : ℝ) (f : Loc → ℂ) (w : Loc) := balance w m (scalar f w)

variable [Cut] [Trial]

abbrev ASheet (u : X 4) := scale (-1) (music u).ia
abbrev BSheet (t : ℝ) (u : X 4) := scale (2*t) (leftSymbol t u)
abbrev PSheet (u : X 4) (w : Loc) := balance w 2 (left (unc u) w)
abbrev KSheet (s : Book) (u : X 4) (x : State) (w : Loc) := balance w 2 (kickSheet s u x w)

abbrev raise (η : ℝ) (w : Loc) := powN (8*η) * ultra (U/2) w.2

theorem raise_nn (η : ℝ) (w : Loc) : 0 ≤ raise η w :=
  mul_nonneg (powN_pos _).le (sub_nonneg.mpr (Real.smoothTransition.le_one _))

theorem raise_hot (η : ℝ) {w : Loc} (hw : U ≤ len w.2) : raise η w = powN (8*η) := by
  have hu : 0 < U := zero_lt_one.trans_le (DSS.level_one _)
  have h : 2 ≤ len w.2 / (U/2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  unfold raise ultra DSS.bump
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), sub_zero, mul_one]

theorem patch_balance (η : ℝ) (u : X 4) (w : Loc) :
    weight (mass w) (mass w ^ (-(-1:ℝ))) (Sheet.sub (patchSymbol η u w)) =
      Sheet.sub (raise η w • (PSheet u w).a) := by
  have hscale : mass w * mass w ^ (-(-1:ℝ)) * (raise η w / mass w ^ 4) =
      raise η w * mass w ^ (-2:ℝ) := by
    have hp := mass_pos w
    rw [neg_neg, Real.rpow_one, Real.rpow_neg hp.le, Real.rpow_two]
    field_simp
  rw [Sheet.weight_subSheet, patchSymbol, smul_smul, hscale, mul_smul]
  rfl

theorem score_balance (η : ℝ) (s : Book) (u : X 4) (x : State) (t : ℝ) (fix : Loc → ℂ) (w : Loc) :
    balance w (2*t+1) (scoreSheet η s u x t fix w) =
      board w.1 (ASheet u w) (BSheet t u w) (PSheet u w) (KSheet s u x w)
        (scale (2*t) fix w) (raise η w) := by
  dsimp only [scoreSheet]
  have e : mass w ^ (-(2*t+1)) =
      mass w ^ (-(2*t)) * (mass w ^ (-2:ℝ) * mass w ^ (-(-1:ℝ))) := by
    rw [← Real.rpow_add (mass_pos _), ← Real.rpow_add (mass_pos _)]
    congr 1
    ring
  simp only [balance, e, Sheet.weight_add, Sheet.weight_test _ _ _ rfl, Sheet.weight_hash,
    patch_balance]
  rfl

end

theorem q_balance (w : Loc) (m : ℝ) (S : Sheet) :
    (balance w (m+1) S).q = mass w ^ (-m) • S.q := by
  dsimp only [Sheet.q, balance, weight]
  rw [neg_add, add_comm, Real.rpow_add (mass_pos _), Real.rpow_neg_one, mul_inv_cancel_left₀
    (mass_pos _).ne']

theorem left_balance (w : Loc) (m : ℝ) (f : Loc → Staff) :
    balance w m (left f w) =
      (N0 m f w, fun i => N0 m (nx i f) w, fun i => NK m f i w,
       (Complex.I / 2) • ∑ i, NK m (nx i f) i w) := by
  dsimp only [balance, weight, left, Sheet.a, Sheet.dx, Sheet.dk, Sheet.q, Pi.smul_def, N0, NK]
  rw [smul_comm _ (_:ℂ), ← Finset.smul_sum]

theorem scale_eq (m : ℝ) (f : Loc → ℂ) (w : Loc) :
    scale m f w =
      (N0 m f w • 1, fun i => N0 m (nx i f) w • 1, fun i => NK m f i w • 1,
       (Complex.I / 2 * ∑ i, NK m (nx i f) i w) • 1) := by
  simp only [scale, balance, weight, scalar, Sheet.a, Sheet.dx, Sheet.dk, Sheet.q, Pi.smul_def,
    N0, NK, ← smul_assoc, ← mul_smul_comm, Finset.smul_sum]

section
open scoped Dominance Est
variable [Run] {s : ℋ ℝ}
open Gauge.Dom

theorem sheet_cost {a q : ℋ Staff} {x k : ℋ (Fin 4 → Staff)}
    (ha : N.g.Dom a s) (hx : ∀ i, N.g.Dom (x i) s) (hk : ∀ i, N.g.Dom (k i) s)
    (hq : N.g.Dom q s) :
    N.g.Dom (a, x, k, q) s :=
  prodMk ha (prodMk (Gauge.Dom.pi hx) (prodMk (Gauge.Dom.pi hk) hq))

variable {w : ℋ Loc} {m : ℝ}

theorem scalar_cost {f : ℋ (Loc → ℂ)}
    (ha : N.g.Dom (N0 m f w) s)
    (hx : ∀ i, N.g.Dom (N0 m (nx i f) w) s)
    (hk : ∀ i, N.g.Dom (NK m f i w) s)
    (hq : ∀ i, N.g.Dom (NK m (nx i f) i w) s) :
    N.g.Dom (scale m f w) s := by
  simp only [scale_eq]
  refine sheet_cost ?_ (fun i => ?_) (fun i => ?_) ?_
  all_goals est; dominance only

theorem slow_scalar {f : ℋ (Loc → ℂ)} (hf : slow.S m 1 f) (hw : Ev (w.1 ≠ 0)) :
    N.g.Dom (scale m f w) 1 := by
  have h := Sharp.of_standard (r := slow) hf
  exact scalar_cost (calm_N0 hf hw).val (fun i => (calm_N0 (h.dx i) hw).val)
    (fun i => (calm_NK hf hw i).val) (fun i => (calm_NK (h.dx i) hw i).val)

theorem slow_left {f : ℋ (Loc → Staff)} (hf : slow.S m 1 f) (hw : Ev (w.1 ≠ 0)) :
    N.g.Dom (balance w m (left f w)) 1 := by
  have h := Sharp.of_standard (r := slow) hf
  simp only [left_balance]
  refine sheet_cost (calm_N0 hf hw).val (fun i => (calm_N0 (h.dx i) hw).val)
    (fun i => (calm_NK hf hw i).val) ?_
  est [fun i => (calm_NK (h.dx i) hw i).val]
  dominance only

end

/-! ## Nominal sheets -/

open Complex (I)

/-- Principal and vertical derivative components used in the bracket. -/
structure Nom (p : Pad) (A B P : Sheet) : Prop where
  A0 : A.a = (I * p.a) • 1
  B0 : B.a = (p.S : ℂ) • 1
  P0 : P.a = lamp p.z
  starL : star (lamp p.z) = lamp p.z
  Ak (i) : A.dk i = (I * p.aK i) • 1
  Bk (i) : B.dk i = (p.SK i : ℂ) • 1
  Pk (i) : P.dk i = rise p.z (0, axis (X 4) i)

structure SlowSheets [Run] (p : ℋ Pad) (A B P : ℋ Sheet) : Prop where
  exact_eq : Ev (Nom p A B P)
  A : N.g.Dom A 1
  B : N.g.Dom B 1
  P : N.g.Dom P 1

section
variable [Cut] [Trial]
variable (t : ℝ) (u : X 4) (w : Loc)

private theorem pv (ht : Temporal (bg u w.1)) (hg : DifferentiableAt ℝ (bg u) w.1) (i) :
    NK 2 (unc u) i w = rise (pad t u w).z (0, axis (X 4) i) := by
  let z : Plane := (bg u w.1, w.2)
  let r := (mass w)⁻¹
  let v := axis (X 4) i
  have q := rise_smul (z := z) ht r 0 v
  change rise (pad t u w).z _ = _ at q
  rw [show (0, r • v) = r • ((0, v) : Plane) by simp, map_smul] at q
  have q' := congrArg (fun t => mass w • t) q
  dsimp only [r] at q'
  rw [smul_inv_smul₀ (mass_pos _).ne', smul_smul] at q'
  have nk' : nk i (unc u) w = rise z (0, v) := piField_nk ht hg i
  rw [q', NK, nk', Real.rpow_neg (mass_pos _).le, Real.rpow_two, inv_pow]

private theorem pc : N0 2 (unc u) w = lamp (pad t u w).z := by
  rw [N0, Real.rpow_neg (mass_pos _).le, Real.rpow_two, ← inv_pow]
  exact (lamp_smul (bg u w.1, w.2) (mass w)⁻¹).symm

private theorem nom (ht : Temporal (bg u w.1)) (hg : DifferentiableAt ℝ (bg u) w.1)
    (ha : DifferentiableAt ℝ (music u).ia w)
    (hb : DifferentiableAt ℝ (b0 u) w)
    (hl : DifferentiableAt ℝ (leftSymbol t u) w)
    (hs : DifferentiableAt ℝ (S0 t u) w) :
    Nom (pad t u w) (ASheet u w) (BSheet t u w) (PSheet u w) := by
  unfold ASheet BSheet PSheet
  rw [scale_eq, scale_eq, left_balance]
  refine ⟨congrArg (· • (1:Staff)) ?_, congrArg (· • (1:Staff)) ?_,
    pc t u w, principal_star _ ht, fun i => congrArg (· • (1:Staff)) ?_,
    fun i => congrArg (· • (1:Staff)) ?_, pv t u w ht hg⟩
  · simp only [pad, N0, Score.ia, smul_eq_mul, b0, rad, Complex.ofReal_mul, Complex.real_smul]
    ring
  · simp [pad, N0, leftSymbol, S0, Complex.real_smul]
  · have e : nk i (music u).ia w = I * ((rad w * nk i (b0 u) w : ℝ) : ℂ) :=
      (nk_deriv ha i).unique (((nk_deriv hb i).const_mul (rad w)).ofReal_comp.const_mul I)
    simp only [pad, NK, e, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
    ring
  · have e : nk i (leftSymbol t u) w = ((nk i (S0 t u) w : ℝ) : ℂ) :=
      (nk_deriv hl i).unique (nk_deriv hs i).ofReal_comp
    simp [pad, NK, e, Complex.real_smul]

end

theorem slow_sheets [Cut] [Run] {u : ℋ (X 4)} {w : ℋ Loc} {t : ℝ}
    (hu : Here u) (hx : Ev (w.1 ≠ 0)) (ht : t ∈ levels) :
    SlowSheets (pad t u w) (ASheet u w) (BSheet t u w) (PSheet u w) := by
  refine ⟨?_, slow_scalar hu.ia_standard hx, slow_scalar (hu.left_standard ht) hx,
    slow_left hu.principal_symbol.1 hx⟩
  evt [hx, (hu.sound_bg hx).temporal, slow_diff hu.ia_standard, slow_diff hu.b_standard,
    slow_diff (hu.left_standard ht), slow_diff (hu.S_standard ht),
    (hu.background.jet _ hx).uc 1 le_top] with hx ht ha hb hl hs hg
  exact nom t u w ht hg.diff1 (ha _ hx _) (hb _ hx _) (hl _ hx _) (hs _ hx _)

/-! ## Thin targets

Both the kick and correction sheets will be close to "thin": just
x-derivatives and Weyl q component, no principal or vertical derivatives.
For the kick the important Weyl term features vertical derivatives **of
the frequency cutoff**. Here that component can also include any Hermitian
matrix `n`; this freedom disappears when testing the final form.

For the correction the important term is the x-derivative contracted
with `dir` (from averaging along transport). No structure is required of
the correction's Weyl component!
-/

@[expose] def thin (X : Fin 4 → Staff) (q : Staff) : Sheet := (0, X, 0, q)

abbrev Hits := Fin 4 → Mat 4

/-- Gradient hits: wavelength-scaled derivatives of shadow. -/
@[expose] def hits [Trial] (s : Book) (u x : X 4) : Hits :=
  fun i => (len x / freq) • pd i (s u).shadow x

@[expose] def riseHit (p : Pad) (h : Hits) (i : Fin 4) : Staff := rise p.z (h i, 0)

@[expose] def thinK (p : Pad) (h : Hits) (n : Staff) : Sheet :=
  thin (fun i => p.χ • riseHit p h i)
    (n + (I / 2) • ∑ i, p.χK i • riseHit p h i)

@[expose] def thinC (X : X 4) (C : Sheet) := thin (fun i => X i • 1) C.q

@[expose] def target (p : Pad) (h : Hits) : Mat 4 :=
  ∑ i, p.W i • h i

variable [Run]

/-- Kick sheet matches a thin profile built from hits. -/
structure Struck (η : ℝ) (p : ℋ Pad) (h : ℋ Hits) (K : ℋ Sheet) : Prop where
  herm : Ev (star K.a = K.a)
  size : N.g.Dom K 1
  sym (i : Fin 4) : Ev ((h i).Symm)
  bounded (i : Fin 4) : N.g.Dom (h i) 1
  approx : ∃ n : ℋ Staff, Ev (star n = n) ∧ N.g.Dom (K - thinK p h n) (powN (-10*η))

/-- Correction sheet matches a thin profile with transport cancellation. -/
structure Corrects (η : ℝ) (p : ℋ Pad) (h : ℋ Hits) (C : ℋ Sheet) (X : ℋ (X 4)) :
    Prop where
  central : Ev (∃ r : ℝ, C.a = r • 1)
  size : N.g.Dom C (powN (2*η))
  bounded : N.g.Dom X (powN (2*η))
  approx : N.g.Dom (C - thinC X C) (powN (-10*η))
  transport : N.g.Dom (dir p.z ⬝ᵥ X - grad p.z (target p h, 0)) (powN (-η/10))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright
