module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.QForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Trace
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Normal laws for the deleted residual

In an ordinary outer chart, at scale one, package all deletion arguments
into a single tuple at which we can differentiate the residual. At the
origin (p=0, amplitude zero) this differential reads exactly the slow
linearization plus the linear transport operator.

Higher-order sources' dependence on new unknowns follows from that first
derivative. There's one modification: `pinned_trace`. This is for V.K7,
Hl, the shifted phase test. At row n+1 we may be varying the amplitude
at row n by a homogeneous wave, so must read one more derivative. That
extra term is the polarization of `fastQuad` between this wave and the
row-1 wave.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace WJ

section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def modGradL : V 4 →L[ℝ] E →L[ℝ] (Fin 4 → E) :=
  bundle₂ modGrad
    (fun _ _ _ => funext fun _ => add_smul ..)
    (fun ξ r v => funext fun i => smul_assoc r (ξ i) v)
    (fun _ _ _ => funext fun _ => smul_add ..)
    (fun _ _ _ => funext fun _ => smul_comm ..)

theorem modGradL_apply (ξ : V 4) (v : E) : modGradL E ξ v = modGrad ξ v := rfl

def crossJetL : Cov →L[ℝ] Jet1 E →L[ℝ] Jet2 E :=
  bundle₂ crossJet
    (fun _ _ _ => by
      simp only [crossJet, ← modGradL_apply, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, map_add,
        add_apply, zero_add]
      congr 1
      funext i j
      simp only [Pi.add_apply, add_smul]
      abel)
    (fun _ _ _ => by
      simp only [crossJet, ← modGradL_apply, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd,
        map_smul, smul_apply, smul_zero]
      congr 1
      funext i j
      simp only [Pi.smul_apply, smul_assoc, smul_add])
    (fun _ _ _ => by
      simp only [crossJet, ← modGradL_apply, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add,
        map_add, zero_add]
      congr 1
      funext i j
      simp only [Pi.add_apply, smul_add]
      abel)
    (fun _ r _ => by
      simp only [crossJet, ← modGradL_apply, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd,
        map_smul, smul_zero]
      congr 1
      funext i j
      simp only [Pi.smul_apply, smul_comm _ r, smul_add])

theorem crossJetL_apply (ξ : Cov) (v : Jet1 E) : crossJetL E ξ v = crossJet ξ v := rfl

end

section

variable {I K : Type*} [Fintype I] [NormedRing K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]

def LC.transportL (l : LC I K) (ξ : Cov) : Jet1 (I → K) →L[ℝ] I → K :=
  (LC.residL I K l).comp (crossJetL _ ξ)

theorem LC.transportL_apply (l : LC I K) (ξ : Cov) (w : Jet1 (I → K)) :
    l.transportL ξ w = l.transport ξ w := rfl

end

def symbL (ξ : V 4) : Mat 4 4 →L[ℝ] ℝ :=
  (boxJetL ℝ).flip (fun i j => ξ i * ξ j)

theorem symbL_apply (a : Mat 4 4) (ξ : V 4) : symbL ξ a = symb a ξ := rfl

namespace QForm

variable {P I : Type*} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (F : QForm P I)

local notation "U" => (I → ℝ)

def fastBil (z : P × U) (ξ : V 4) : Fast U →L[ℝ] Fast U →L[ℝ] U :=
  let μ := modGradL U ξ
  let S : U →L[ℝ] ℝ :=
    ((symbL ξ).comp (fderiv ℝ F.a z)).comp (ContinuousLinearMap.inr ..)
  bundle₂
    (fun v w => F.q z (μ v.2.1.1) (μ w.2.1.1) - S v.1.1.1 • w.2.2)
    (fun _ _ _ => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply, add_smul]
      exact add_sub_add_comm ..)
    (fun _ _ _ => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, smul_assoc, smul_sub])
    (fun _ _ _ => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
      exact add_sub_add_comm ..)
    (fun _ r _ => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_comm _ r, smul_sub])

lemma fastBil_apply (z : P × U) (ξ : V 4) (v w : Fast U) :
    F.fastBil z ξ v w = F.q z (modGrad ξ v.2.1.1) (modGrad ξ w.2.1.1) -
      symb (fderiv ℝ F.a z (0, v.1.1.1)) ξ • w.2.2 := rfl

lemma fastQuad_eq (z : P × U) (ξ : V 4) (v : Fast U) :
    F.fastQuad z ξ v = F.fastBil z ξ v v := rfl

def cross (z : P × U) (ξ : V 4) : Fast U →L[ℝ] Fast U →L[ℝ] U :=
  F.fastBil z ξ + (F.fastBil z ξ).flip

theorem cross_eq (z : P × U) (ξ : V 4) (v w : Fast U) :
    F.cross z ξ v w = F.fastBil z ξ v w + F.fastBil z ξ w v := rfl

/-! ## Absolute deletion data -/

abbrev Args (P I : Type*) := (ℝ × P × Jet2 (I → ℝ)) × Cov × Fast (I → ℝ)

/-- Deleted residual on absolute arguments (no radial scaling). -/
def Del (x : Args P I) : U :=
  F.del 1 x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2

def dDel (x : Args P I) : Args P I →L[ℝ] U := fderiv ℝ F.Del x

lemma Del_zero (j : P × Jet2 U) (ξ : Cov) (v : Fast U) (h : F.Smooth (j.1, j.2.1.1)) :
    F.Del ((0,j), ξ, v) = (F.form 1).resid j + ((F.form 1).lin j).transport ξ v.2.1 +
      F.fastQuad (j.1, j.2.1.1) ξ.1 v := F.del_zero _ _ _ _ _ h

lemma Del_no_amp (p : ℝ) (j : P × Jet2 U) (ξ : Cov) :
    F.Del ((p,j), ξ, 0) = (F.form 1).resid j := F.del_no_amp ..

variable [FiniteDimensional ℝ P]

lemma cd_Del (p : ℝ) (j : P × Jet2 U) (ξ : Cov) (v : Fast U)
    (h : F.Smooth (j.1, j.2.1.1))
    (h' : F.Smooth (j.1, j.2.1.1 + p • v.1.1.1)) :
    ContDiffAt ℝ ∞ F.Del ((p,j), ξ, v) := by
  let x : Args P I := ((p,j), ξ, v)
  have hx : ContDiffAt ℝ ∞ id x := contDiffAt_id
  exact F.smooth_del contDiffAt_const hx.fst.fst hx.fst.snd.fst hx.fst.snd.snd
    hx.snd.fst hx.snd.snd h h'

lemma cd_Del_zero (j : P × Jet2 U) (ξ : Cov) (v : Fast U) (h : F.Smooth (j.1, j.2.1.1)) :
    ContDiffAt ℝ ∞ F.Del ((0,j), ξ, v) :=
  F.cd_Del _ _ _ _ h (by simpa)

lemma cd_Del_no_amp (p : ℝ) (j : P × Jet2 U) (ξ : Cov)
    (h : F.Smooth (j.1, j.2.1.1)) :
    ContDiffAt ℝ ∞ F.Del ((p,j), ξ, 0) := F.cd_Del _ _ _ _ h (by simpa)

section

variable {X Y E : Type*}
variable [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup E]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ E]
variable {f : X → E} {x δ : X}

private theorem line_compare {g : Y → E} {y ε : Y}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g y)
    (h : ∀ t : ℝ, f (x + t • δ) = g (y + t • ε)) :
    fderiv ℝ f x δ = fderiv ℝ g y ε := by
  refine (hf.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt δ |>.unique ?_
  unfold HasLineDerivAt
  rw [funext h]
  exact (hg.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt ε

private theorem line_poly {d : E} (hf : ContDiffAt ℝ ∞ f x) (z q : E)
    (h : ∀ t : ℝ, f (x + t • δ) = z + t • d + t • t • q) :
    fderiv ℝ f x δ = d := by
  refine (hf.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt δ |>.unique ?_
  unfold HasLineDerivAt
  rw [funext h]
  have ht : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id ..
  simpa using! ((ht.smul_const d).const_add z).add (ht.smul (ht.smul_const q))

end

lemma dDel_no_amp (p p' : ℝ) (j j' : P × Jet2 U) (ξ ξ' : Cov)
    (h : F.Smooth (j.1, j.2.1.1)) :
    F.dDel ((p,j), ξ, 0) ((p',j'), ξ', 0) = fderiv ℝ (F.form 1).resid j j' := by
  have hr : ContDiffAt ℝ ∞ (F.form 1).resid j :=
    Smooth.resid (z := id) h contDiffAt_const contDiffAt_id
  refine line_compare (F.cd_Del_no_amp _ _ _ h) hr fun t => ?_
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Del_no_amp]

lemma dDel_fast (j : P × Jet2 U) (ξ : Cov) (v w : Fast U) (h : F.Smooth (j.1, j.2.1.1)) :
    F.dDel ((0,j), ξ, v) (0, 0, w) = ((F.form 1).lin j).transport ξ w.2.1 +
      F.cross (j.1, j.2.1.1) ξ.1 v w := by
  refine line_poly (F.cd_Del_zero _ _ _ h) (F.Del ((0,j), ξ, v))
    (F.fastQuad (j.1, j.2.1.1) ξ.1 w) fun t => ?_
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Del_zero _ _ _ _ h, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, ← LC.transportL_apply, fastQuad_eq, cross_eq,
    map_add, add_apply, map_smul, smul_apply, smul_add]
  abel

lemma dDel_origin (j : P × Jet2 U) (ξ : Cov) (δ : Args P I)
    (h : F.Smooth (j.1, j.2.1.1)) :
    F.dDel ((0,j), ξ, 0) δ = fderiv ℝ (F.form 1).resid j δ.1.2 +
      ((F.form 1).lin j).transport ξ δ.2.2.2.1 := by
  rcases δ with ⟨⟨p',j'⟩, ξ', w⟩
  have ha : (((p',j'), ξ', (0 : Fast U)) + (0, 0, w)) = ((p',j'), ξ', w) := by simp
  conv_lhs => rw [← ha]
  rw [map_add, dDel_no_amp _ _ _ _ _ _ _ h, dDel_fast _ _ _ _ _ h, map_zero]
  exact congrArg (_ + ·) (add_zero _)

end QForm

end WJ

namespace Stab.Laser

/-! ## Smooth changes and tangents -/

variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℝ X] [NormedSpace ℝ Y]
variable {f : X → Y} {z : X}
variable {n m : ℕ} {x y v c : ℝ → X}

lemma Weak.app {f : ℝ → X →L[ℝ] Y} (hf : Weak n f) (hx : Weak m x) :
    Weak (n+m) (fun b => f b (x b)) := hf.bilinear hx (.id ℝ _)

lemma Trace.app {f g : ℝ → X →L[ℝ] Y} (hf : Trace n f g) (hx : Trace m x c) :
    Trace (n+m) (fun b => f b (x b)) (fun r => g r (c r)) :=
  hf.bilinear hx (.id ℝ _)

lemma Trace.of_close (hx : Weak 1 (fun b => x b - z)) : Trace 0 x (fun _ => z) :=
  (const z).of_sub hx

lemma Trace.tangent (hv : Trace n v c) (hf : ContDiffAt ℝ ∞ f z)
    (hx : Weak 1 (fun b => x b - z)) :
    Trace n (fun b => fderiv ℝ f (x b) (v b)) (fun r => fderiv ℝ f z (c r)) := by
  have h := hx.comp (hf.fderiv_right (m := ∞) (by simp))
  simpa only [Nat.zero_add] using (of_close h).app hv

lemma Weak.tangent_congr (h : Weak n (fun b => x b - y b))
    (hf : ContDiffAt ℝ ∞ f z)
    (hx : Weak 1 (fun b => x b - z)) (hy : Weak 1 (fun b => y b - z))
    (hv : Weak m v) :
    Weak (n+m) (fun b => fderiv ℝ f (x b) (v b) - fderiv ℝ f (y b) (v b)) :=
  (h.comp_sub (hf.fderiv_right (by simp)) hx hy).app hv

/-- Comparison law when a homogeneous change, one order bigger than usual,
annuls the leading differential. -/
lemma Trace.tangent_special {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hf : ContDiffAt ℝ ∞ f z) (hy : Weak 1 (fun b => y b - z))
    (hx : Weak 2 (fun b => x b - y b))
    (embed : V →L[ℝ] X) (read : V →L[ℝ] Y)
    {s : ℝ → V} {d : ℕ} (hs : P1 d s)
    (hw : ∀ b r, fderiv ℝ f (y b) (embed (s r)) = b • read (s r))
    (hv : Trace (n+1) (fun b => v b - b ^ n • embed (s (Real.log b))) c) :
    Trace (n+1) (fun b => fderiv ℝ f (x b) (v b))
      (fun r => fderiv ℝ f z (c r) + read (s r)) := by
  have hx' : Weak 1 (fun b => x b - z) := by
    simpa only [sub_add_sub_cancel] using (hx.mono (by decide)).add hy
  let u b := b ^ n • embed (s (Real.log b))
  have hu : Weak n u := (monomial n (hs.clm embed)).weak
  have ty : Trace (n+1) (fun b => fderiv ℝ f (y b) (u b)) (fun r => read (s r)) := by
    simp only [u, map_smul, hw, smul_smul, ← pow_succ]
    exact monomial _ (hs.clm read)
  have tx : Trace (n+1) (fun b => fderiv ℝ f (x b) (u b)) (fun r => read (s r)) :=
    ty.of_sub ((hx.tangent_congr hf hx' hy hu).mono (by omega))
  simpa only [map_sub, u, sub_add_cancel] using (hv.tangent hf hx').add tx

end Stab.Laser

namespace WJ.QForm

open Stab.Laser

variable {P I : Type*} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "U" => (I → ℝ)

def inFast : Fast U →L[ℝ] Args P I :=
  (ContinuousLinearMap.inr ..).comp (ContinuousLinearMap.inr ..)

variable [FiniteDimensional ℝ P] (F : QForm P I)
variable {n : ℕ} {x : ℝ → Args P I}

lemma pinned_trace {v c : ℝ → Args P I} {j : P × Jet2 U} {ξ : Cov}
    (h : F.Smooth (j.1, j.2.1.1)) {a : Fast U}
    (hx : Weak 2 (fun b => x b - ((0,j), ξ, b • a)))
    {s : ℝ → Fast U} {d : ℕ} (hs : P1 d s)
    (hw : ∀ r, ((F.form 1).lin j).transport ξ (s r).2.1 = 0)
    (hv : Trace (n+1) (fun b => v b - b ^ n • (0, 0, s (Real.log b))) c) :
    Trace (n+1) (fun b => F.dDel (x b) (v b))
      (fun r => F.dDel ((0,j), ξ, 0) (c r) + F.cross (j.1, j.2.1.1) ξ.1 a (s r)) := by
  refine Trace.tangent_special (F.cd_Del_zero j ξ 0 h) ?_ hx inFast
    (F.cross (j.1, j.2.1.1) ξ.1 a) hs ?_ hv
  · simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    exact Weak.zero.prodMk (Weak.zero.prodMk (Weak.id.smul (.const _)))
  · intro b r
    change F.dDel _ (0, 0, s r) = _
    rw [dDel_fast _ _ _ _ _ h, hw, zero_add, map_smul, smul_apply]

omit [FiniteDimensional ℝ P] in
lemma Del_zero_smul (j : P × Jet2 U) (ξ : Cov) (v : Fast U)
    (h : F.Smooth (j.1, j.2.1.1)) (b : ℝ) :
    F.Del ((0,j), ξ, b • v) =
      (F.form 1).resid j +
      b • ((F.form 1).lin j).transport ξ v.2.1 +
      b ^ 2 • F.fastQuad (j.1, j.2.1.1) ξ.1 v := by
  rw [Del_zero _ _ _ _ h]
  simp only [Prod.smul_fst, Prod.smul_snd, ← LC.transportL_apply, fastQuad_eq,
    map_smul, smul_apply, smul_smul, sq]

lemma trace_two {c : ℝ → Args P I} {j : P × Jet2 U} {ξ : Cov} {v : Fast U}
    (h : F.Smooth (j.1, j.2.1.1)) (hz : (F.form 1).resid j = 0)
    (hw : ((F.form 1).lin j).transport ξ v.2.1 = 0)
    (hx : Trace 2 (fun b => x b - ((0,j), ξ, b • v)) c) :
    Trace 2 (fun b => F.Del (x b))
      (fun r => F.dDel ((0,j), ξ, 0) (c r) + F.fastQuad (j.1, j.2.1.1) ξ.1 v) := by
  let y (b : ℝ) : Args P I := ((0,j), ξ, b • v)
  let z : Args P I := ((0,j), ξ, 0)
  have wy : Weak 1 (fun b => y b - z) := by
    simp only [y, z, Prod.mk_sub_mk, sub_self, sub_zero]
    exact Weak.zero.prodMk (Weak.zero.prodMk (Weak.id.smul (.const _)))
  change Trace 2 (fun b => x b - y b) c at hx
  have wx : Weak 1 (fun b => x b - z) := by
    simpa only [sub_add_sub_cancel] using (hx.weak.mono (by decide)).add wy
  have ty : Trace 2 (fun b => F.Del (y b)) (fun _ => F.fastQuad (j.1, j.2.1.1) ξ.1 v) := by
    simp only [y, Del_zero_smul _ _ _ _ h, hz, zero_add, hw, smul_zero]
    exact Trace.monomial _ (P1.const (d := 0) _)
  have t := hx.comp_sub (F.cd_Del_zero j ξ 0 h) wx wy
  simpa only [sub_add_cancel, dDel] using t.add ty

end WJ.QForm

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
