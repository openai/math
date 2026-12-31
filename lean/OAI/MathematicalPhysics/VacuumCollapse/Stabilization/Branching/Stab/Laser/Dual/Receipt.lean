module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.DualReceipt
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspAlign
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import Mathlib.Tactic.ScopedNS
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Receipt

open scoped Names

open_stabilization_methods

/-!
# Assembling the slot register

Read a cusp lens from a pile. Differentiating the lens uses not just
the pile variation at the tip, but also one more derivative from the
base pile and the tip motion from the slot variation.
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

open Branching.Cusp SmoothBranching.Cusp Branching.Frame SmoothBranching.Frame SmoothBranching.Taylor ContinuousLinearMap
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ContDiff
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Cusp.Fast

sb_fix_matrix

variable {θ : Turf}

/-- Assemble a lens by projection. -/
private def cut {m : ℕ} (h : m ≤ depth θ) : Pile θ →L[ℝ] Lens θ m :=
  let p := fst ℝ (Post θ) (Slots θ)
  let q := snd ℝ (Post θ) (Slots θ)
  let w := (snd ℝ _ _).comp p
  ((fst ℝ _ _).comp p).prod (q.prod (pi fun k =>
    let k' : Key θ := ⟨k.1, through_mono h k.2⟩
    ((ContinuousLinearMap.proj k').comp ((fst ℝ _ _).comp w)).prod
      ((ContinuousLinearMap.proj k').comp ((snd ℝ _ _).comp w))))

private lemma cut_fine {m : ℕ} (h : m ≤ depth θ) {p} (g : Good p) :
    (cut h p).Fine := ⟨g.1, g.2.1, g.2.2⟩

private lemma cut_eq {m : ℕ} (h : m ≤ depth θ)
    {i v : Input θ} {T} (hv : v.Class m T) {t} (ht : t ∈ T) :
    cut h (post i v t, v.q t) = (v.r, v.q t, jar m v.g (i.tip t)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext s
  have le : (s.1.toList.length : ℕ∞ω) ≤ (m : ℕ∞ω) := by
    exact_mod_cast (show s.1.toList.length ≤ m by simpa using mem_through.mp s.2)
  exact (pds_prodMk ((hv.s _ ht _).of_le le) ((hv.u _ ht _).of_le le)).symm

private def tipL : Pile θ →L[ℝ] V 4 :=
  let tx0 : V 3 →L[ℝ] V 4 := LinearMap.toContinuousLinearMap {
    toFun := tx 0
    map_add' := fun _ _ => by rw [← tx_add, zero_add]
    map_smul' := fun _ _ => by dsimp; rw [← tx_smul, mul_zero]
  }
  tx0.comp (((Slot.lin_X 0).mk' _).toContinuousLinearMap.comp
    ((fst ℝ _ _).comp (snd ℝ _ _)))

private def motion {m : ℕ} (h : m+1 ≤ depth θ) :
    Pile θ →L[ℝ] Pile θ →L[ℝ] Jar (Fin 4) m Aux :=
  let j := (snd ℝ _ _).comp ((snd ℝ _ _).comp (cut h))
  ∑ i, (smulRightL ℝ _ _ ((ContinuousLinearMap.proj i).comp tipL)).comp
    ((Jar.up i).comp j)

private lemma motion_eq {m} (h : m+1 ≤ depth θ) (p v : Pile θ) :
    motion h p v = (cut h p).g.step (tipL v) := by
  simp only [motion, sum_apply]
  rfl

private def variation {m} (h : m+1 ≤ depth θ) (p : Pile θ) : Pile θ →L[ℝ] Lens θ m :=
  cut (Nat.le_of_succ_le h) + ((inr ℝ _ _).comp (inr ℝ _ _)).comp (motion h p)

private lemma variation_eq {m} (h : m+1 ≤ depth θ)
    {i v : Input θ} {T} (hi : i.Class (m+1) T) (hv : v.Class m T)
    {t} (ht : t ∈ T) :
    variation h (pile i t) (post i v t, v.q t) = i.dlens v m t := by
  rw [variation, add_apply, comp_apply, motion_eq, pile, cut_eq _ hv ht, cut_eq _ hi ht]
  exact Prod.ext (add_zero _) (Prod.ext (add_zero _) rfl)

public theorem makeRegister [Engine] [LocatorAPI] : Register where
  factory {θ} hθ := by
    have h : Cusp.depth θ + 1 ≤ depth θ := by
      unfold Cusp.depth depth N
      upar at hθ.tower
    have le := Nat.le_of_succ_le h
    have hb : depth θ ≤ buffer θ := by unfold depth buffer; omega
    refine ⟨fun p => (fderiv ℝ cook (cut le p)).comp (variation h p), ⟨?_, ?_⟩⟩
    · intro p hp
      apply ContDiffAt.clm_comp
      · exact ((LocatorAPI.smooth hθ (cut_fine le hp)).fderiv_right (by simp)).comp p
          (cut le).contDiff.contDiffAt
      · exact contDiffAt_const.add
          (contDiffAt_const.clm_comp (motion h).contDiff.contDiffAt)
    · intro i v T r t ht
      have hv := r.var.of_le (le.trans hb)
      have c : ContDiffAt ℝ (Cusp.depth θ) v.g (i.tip t) :=
        (hv.s t ht _).prodMk (hv.u t ht _)
      rw [LocatorAPI.dfield c, comp_apply, variation_eq h (r.base.of_le (h.trans hb)) hv ht,
        pile, cut_eq _ (r.base.of_le (le.trans hb)) ht]
      rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Dual.Receipt.makeRegister

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Receipt
