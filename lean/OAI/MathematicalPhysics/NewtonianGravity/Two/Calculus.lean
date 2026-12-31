module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickDefs
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Kick calculus

Generators are polynomial Hamiltonians with complete flows.
For a step, and hence for a word:
* the phase-space map is analytic and symplectic;
* the differential of `K` is the change of primitive (`p dq` convention).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Symp ContinuousLinearMap
open ContinuousLinearMap renaming map_neg → clm_neg, map_add → clm_add, map_smul → clm_smul,
  map_zero → clm_zero
open scoped ContDiff

variable {d : ℕ}

namespace Gen

def equiv (g : Gen d) (t : ℝ) : PC d ≃ PC d := Word.equiv [(g, t)]

@[simp] theorem coe_equiv (g : Gen d) (t : ℝ) : (g.equiv t : PC d → PC d) = g.step t := rfl

theorem equiv_zero (g : Gen d) : g.equiv 0 = Equiv.refl _ := Equiv.ext g.step_zero

theorem equiv_add (g : Gen d) (s t : ℝ) : g.equiv (s + t) = (g.equiv s).trans (g.equiv t) :=
  Equiv.ext (g.step_add s t)

theorem equiv_neg (g : Gen d) (t : ℝ) : g.equiv (-t) = (g.equiv t).symm :=
  Equiv.ext (fun _ => rfl)

end Gen

theorem std_eQ (i : Fin d) (z : PC d) : std d (eQ i) z = z.2 i := by
  rw [std_apply, eQ, single_dotProduct, dotProduct_zero, one_mul, sub_zero]

theorem std_eP (i : Fin d) (z : PC d) : std d (eP i) z = -z.1 i := by
  rw [std_apply, eP, zero_dotProduct, dotProduct_single, mul_one, zero_sub]

namespace Gen

private theorem dq (i : Fin d) :
    (fun z : PC d => z.1 i) = (std d (-eP i) : PC d → ℝ) := by
  funext z
  rw [clm_neg, neg_apply, std_eP, neg_neg]

private theorem dp (i : Fin d) :
    (fun z : PC d => z.2 i) = (std d (eQ i) : PC d → ℝ) :=
  funext fun z => (std_eQ i z).symm

private theorem contDiff_H_X (g : Gen d) : ContDiff ℝ ω g.H ∧ ContDiff ℝ ω g.X := by
  have a (i : Fin d) : ContDiff ℝ ω fun z : PC d => z.1 i := dq i ▸ (std d (-eP i)).contDiff
  have b (i : Fin d) : ContDiff ℝ ω fun z : PC d => z.2 i := dp i ▸ (std d (eQ i)).contDiff
  cases g with
  | ct => exact ⟨contDiff_const, contDiff_const⟩
  | q i => exact ⟨a i, contDiff_const⟩
  | p i => exact ⟨b i, contDiff_const⟩
  | qs i => exact ⟨((a i).pow 2).div_const 2, ((a i).smul contDiff_const).neg⟩
  | ps i => exact ⟨((b i).pow 2).div_const 2, (b i).smul contDiff_const⟩
  | qc i => exact ⟨((a i).pow 3).div_const 3, (((a i).pow 2).smul contDiff_const).neg⟩
  | pc i => exact ⟨((b i).pow 3).div_const 3, ((b i).pow 2).smul contDiff_const⟩
  | mix i j =>
    exact ⟨(a i).mul (a j), (((a i).smul contDiff_const).add ((a j).smul contDiff_const)).neg⟩

theorem contDiff_H (g : Gen d) : ContDiff ℝ ω g.H := g.contDiff_H_X.1
theorem contDiff_X (g : Gen d) : ContDiff ℝ ω g.X := g.contDiff_H_X.2

private theorem power_aux {f : PC d → ℝ} {z : PC d} {u : PC d}
    (hf : HasFDerivAt f (std d u) z) (n : ℕ) (hn : n ≠ 0) :
    HasFDerivAt (fun y => f y ^ n / n) (std d (f z ^ (n - 1) • u)) z := by
  simp only [div_eq_mul_inv]
  refine ((hf.pow n).mul_const (n : ℝ)⁻¹).congr_fderiv ?_
  rw [smul_smul, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn), clm_smul]

theorem hasFDerivAt_H (g : Gen d) (z : PC d) :
    HasFDerivAt g.H (std d (g.X z)) z := by
  have a (i : Fin d) : HasFDerivAt (fun z : PC d => z.1 i) (std d (-eP i)) z := by
    rw [dq]; exact ContinuousLinearMap.hasFDerivAt _
  have b (i : Fin d) : HasFDerivAt (fun z : PC d => z.2 i) (std d (eQ i)) z := by
    rw [dp]; exact ContinuousLinearMap.hasFDerivAt _
  cases g with
  | ct => rw [X, clm_zero]; exact hasFDerivAt_const _ _
  | q i => exact a i
  | p i => exact b i
  | qs i =>
    simpa only [X, H, Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_neg] using
      power_aux (a i) 2 (by decide)
  | ps i =>
    simpa only [X, H, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      power_aux (b i) 2 (by decide)
  | qc i =>
    simpa only [X, H, Nat.cast_ofNat, Nat.reduceSub, smul_neg] using
      power_aux (a i) 3 (by decide)
  | pc i =>
    simpa only [X, H, Nat.cast_ofNat, Nat.reduceSub] using
      power_aux (b i) 3 (by decide)
  | mix i j =>
    refine ((a i).mul (a j)).congr_fderiv ?_
    rw [X, ← clm_smul, ← clm_smul, smul_neg, smul_neg, ← clm_add, ← neg_add]

theorem fderiv_H (g : Gen d) (z : PC d) : fderiv ℝ g.H z = std d (g.X z) :=
  (g.hasFDerivAt_H z).fderiv

theorem contDiff_step (g : Gen d) :
    ContDiff ℝ ω (fun p : ℝ × PC d => g.step p.1 p.2) :=
  contDiff_snd.add (contDiff_fst.smul (g.contDiff_X.comp contDiff_snd))

theorem contDiff_step_right (g : Gen d) (t : ℝ) : ContDiff ℝ ω (g.step t) :=
  contDiff_id.add ((contDiff_const (c := t)).smul g.contDiff_X)

theorem hasDerivAt_step (g : Gen d) (z : PC d) (t : ℝ) :
    HasDerivAt (fun s => g.step s z) (g.X (g.step t z)) t := by
  rw [X_step]
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (g.X z)).const_add z

end Gen

/-- One-sided primitive `p dq` as a bilinear form. -/
def kickPrimitive (d : ℕ) : Bil (PC d) :=
  (std d).flip.comp ((inr ℝ _ _).comp (snd ℝ _ _))

theorem kickPrimitive_apply (z v : PC d) :
    kickPrimitive d z v = z.2 ⬝ᵥ v.1 := by
  change std d v (0, z.2) = _
  rw [std_apply, zero_dotProduct, sub_zero, dotProduct_comm]

private theorem std_as_diff (z v : PC d) :
    std d z v = kickPrimitive d v z - kickPrimitive d z v := by
  rw [std_apply, kickPrimitive_apply, kickPrimitive_apply,
    dotProduct_comm z.1, dotProduct_comm z.2]

namespace Gen

variable (g : Gen d)

private theorem isotropic (z v : PC d) :
    kickPrimitive d (g.X z) (g.X v) = 0 := by
  rw [kickPrimitive_apply]
  rcases g.shear with h | h
  · rw [h.1, dotProduct_zero]
  · rw [h.1, zero_dotProduct]

end Gen

/-! ## The symplectic and primitive identities

We check both identities directly for shears. For symplecticity this uses
Hessian symmetry and the fact that the range of the vector field spans an
isotropic subspace.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private structure ActionFacts (Ω B : Bil E) (f : E → E) (k : E → ℝ) : Prop where
  cf : ContDiff ℝ ω f
  ck : ContDiff ℝ ω k
  symp (z) : Preserves Ω Ω (fderiv ℝ f z)
  prim (z v) : fderiv ℝ k z v = B (f z) (fderiv ℝ f z v) - B z v

private theorem ActionFacts.trans {Ω B : Bil E} {f g : E → E} {k l : E → ℝ}
    (hf : ActionFacts Ω B f k) (hg : ActionFacts Ω B g l) :
    ActionFacts Ω B (g ∘ f) (k + l ∘ f) := by
  have w : ω ≠ 0 := by decide
  have h := hf.cf.differentiable w
  have d z := fderiv_comp z (hg.cf.differentiable w _) (h z)
  refine ⟨hg.cf.comp hf.cf, hf.ck.add (hg.ck.comp hf.cf), fun z => ?_, fun z v => ?_⟩
  · rw [d]; exact (hg.symp _).comp (hf.symp _)
  · have l' := hg.ck.differentiable w
    rw [d, fderiv_add (hf.ck.differentiable w z) ((l' _).comp _ (h z)),
      fderiv_comp _ (l' _) (h z), add_apply, hf.prim, comp_apply, hg.prim]
    rw [add_comm, sub_add_sub_cancel]; rfl

private theorem ActionFacts.id (Ω B : Bil E) : ActionFacts Ω B id (fun _ => 0) where
  cf := contDiff_id
  ck := contDiff_const
  symp z := by rw [fderiv_id]; exact preserves_id _
  prim z v := by
    rw [fderiv_fun_const, fderiv_id]
    exact (sub_self (B z v)).symm

private theorem ActionFacts.kick {Ω B : Bil E} {H : E → ℝ} {X : E → E}
    (hΩ : ∀ z v, Ω z v = B v z - B z v)
    (hH : ContDiff ℝ ω H) (hX : ContDiff ℝ ω X)
    (ham : ∀ z, fderiv ℝ H z = Ω (X z))
    (iso : ∀ x y, B (X x) (X y) = 0) (t : ℝ) :
    ActionFacts Ω B (fun z => z + t • X z) (fun z => t * (B z (X z) - H z)) := by
  have w : ω ≠ 0 := by decide
  have hx := hX.differentiable w
  -- Every covector annihilating the range also annihilates the differentials.
  have dz (a : E →L[ℝ] ℝ) (h : ∀ z, a (X z) = 0) (z v : E) :
      a (fderiv ℝ X z v) = 0 := by
    have f := fderiv_comp z a.differentiableAt (hx z)
    rw [show a ∘ X = Function.const _ 0 from funext h, fderiv_const, a.fderiv] at f
    exact DFunLike.congr_fun f.symm v
  have iso' y z v := dz (B (X y)) (iso y) z v
  have iso'' z u v : B (fderiv ℝ X z u) (fderiv ℝ X z v) = 0 :=
    dz (B.flip (fderiv ℝ X z v)) (fun y => iso' y z v) z u
  have ds (z v) :
      fderiv ℝ (fun x => x + t • X x) z v = v + t • fderiv ℝ X z v := by
    have h := (hasFDerivAt_id z).add ((hx z).hasFDerivAt.const_smul t)
    exact DFunLike.congr_fun h.fderiv v
  refine ⟨contDiff_id.add ((contDiff_const (c := t)).smul hX),
    contDiff_const.mul ((B.contDiff.clm_apply hX).sub hH), fun z u v => ?_, fun z v => ?_⟩
  -- Symplecticity. Cross terms cancel from Hessian symmetry; pair of dx's isotropic.
  · have hsym : Ω (fderiv ℝ X z u) v = Ω (fderiv ℝ X z v) u := by
      have h := (hH.contDiffAt (x := z)).isSymmSndFDerivAt le_top u v
      rw [show fderiv ℝ H = Ω ∘ X from funext ham,
        fderiv_comp z Ω.differentiableAt (hx z), Ω.fderiv] at h
      exact h
    have hskew (a b) : Ω a b = -Ω b a := by rw [hΩ, hΩ, neg_sub]
    have hz : Ω (fderiv ℝ X z u) (fderiv ℝ X z v) = 0 := by
      rw [hΩ, iso'', iso'', sub_self]
    simp only [ds, clm_add, clm_smul, add_apply, smul_apply, hz, smul_zero, add_zero]
    rw [hsym, hskew u (fderiv ℝ X z v), smul_neg]
    abel
  -- Primitive change. Substitute dH; again, the highest term vanishes by isotropy.
  · have h := DFunLike.congr_fun
      (((B.hasFDerivAt.clm_apply (hx z).hasFDerivAt).sub
        (hH.differentiable w z).hasFDerivAt).const_smul t).fderiv v
    rw [ham, smul_apply, sub_apply, add_apply, comp_apply, flip_apply, hΩ] at h
    refine h.trans ?_
    simp only [ds, clm_add, clm_smul, add_apply, smul_apply, iso', smul_zero]
    simp only [smul_eq_mul]
    ring

end

namespace Gen

variable (g : Gen d) (t : ℝ)

private theorem facts :
    ActionFacts (std d) (kickPrimitive d) (g.step t) (g.K t) := by
  have h := ActionFacts.kick std_as_diff g.contDiff_H g.contDiff_X
    g.fderiv_H g.isotropic t
  simp only [kickPrimitive_apply] at h
  exact h

theorem preserves (z : PC d) :
    Preserves (std d) (std d) (fderiv ℝ (g.step t) z) :=
  (g.facts t).symp z

theorem contDiff_K : ContDiff ℝ ω (g.K t) := (g.facts t).ck

theorem fderiv_K (z v : PC d) :
    fderiv ℝ (g.K t) z v =
      kickPrimitive d (g.step t z) (fderiv ℝ (g.step t) z v) - kickPrimitive d z v :=
  (g.facts t).prim z v

end Gen

namespace Word

variable (w : Word d)

private theorem facts : ActionFacts (std d) (kickPrimitive d) w.act w.K := by
  induction w with
  | nil => exact ActionFacts.id _ _
  | cons a w ih => exact (a.1.facts a.2).trans ih

theorem contDiff_act : ContDiff ℝ ω w.act := w.facts.cf

theorem contDiff_K : ContDiff ℝ ω w.K := w.facts.ck

theorem preserves (z : PC d) : Preserves (std d) (std d) (fderiv ℝ w.act z) :=
  w.facts.symp z

theorem fderiv_K (z v : PC d) :
    fderiv ℝ w.K z v =
      kickPrimitive d (w.act z) (fderiv ℝ w.act z v) - kickPrimitive d z v :=
  w.facts.prim z v

theorem isChart : IsChart (std d) (std d) w.equiv 1 where
  ne := one_ne_zero
  analytic := w.contDiff_act
  preserves z := by rw [one_smul]; exact w.preserves z

theorem continuous_act : Continuous w.act := w.contDiff_act.continuous

end Word

theorem Gen.isChart (g : Gen d) (t : ℝ) : IsChart (std d) (std d) (g.equiv t) 1 :=
  Word.isChart [(g, t)]

end OAI.MathematicalPhysics.NewtonianGravity.Two
