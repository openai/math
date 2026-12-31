module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof.Site

/-!
# Differentiation on centered widths

Pulling the centered expression for the derivative back to the
author's coordinates is useful here because geometric widths are
quite different at different pitches. The simple chain rule does
not cost any width; centering makes this estimate visible.
We include a direct rule `Hard.D_site`, which does not require a
charge bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc ProfileProof

variable [Zoom] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Cal.ZoomTheory] [PlaneTheory]
  {p : Plane} {N : ℝ}
  {A S : Type} [Arcs A] [Reps A S]
  [AddCommGroup A] [Module K A] [Prices A] [Cart A]
  {f : K4 → A}

theorem centered_D_eq (hp : p.Valid N) (hf : Reg f) (y i X) :
    p.centered y (Cal.D i f) X =
      ∑ j, (Cal.Jac (p.site y) X)⁻¹ j i • Cal.D j (p.centered y f) X := by
  have g (Z) : HolAt (p.centered y f) Z :=
    (hf.holAt _).comp ((reg_site hp y).holAt Z)
  have s := (reg_site hp (-y)).holAt (p.site y X)
  have h := (g _).difZ_comp s (Pi.single i 1)
  rw [show (fun Z => p.centered y f (p.site (-y) Z)) = f by
        change p.centered (-y) (p.centered y f) = _
        rw [centered_centered, add_neg_cancel, centered_zero],
      Plane.site_site, neg_add_cancel, Plane.site_zero,
      Cal.difZ_eq_sum_D (f := p.centered y f) (g X)] at h
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [jac_inv hp, ← s.difZ_apply]
  rfl

theorem Within.centered_D {q y} (h : Within N q (p.centered y f))
    (hp : p.Valid N) (hf : Reg f) (i) :
    Within N q (p.centered y (Cal.D i f)) := by
  intro X e
  by_contra hx
  apply e
  rw [centered_D_eq hp hf]
  exact Finset.sum_eq_zero fun j _ => by rw [(h.D j).eq_zero hx, smul_zero]

variable [Module KC A] [IsScalarTower K KC A] {l : Label} {y : K}

theorem hol_centered_D (hp : p.Valid N) (hf : Reg f) (hu : Flo l f) {x s}
    (h : Hol (onSlice (p.centered y f)) (ratioDisc N x ×ˢ disc N s)) (i) :
    Hol (onSlice (p.centered y (Cal.D i f))) (ratioDisc N x ×ˢ disc N s) := by
  obtain ⟨a,hx⟩ := exists_exact (Roc.weight_low x).ne_zero
  rw [Roc.ratioDisc_eq hx] at h ⊢
  unfold onSlice
  simp only [centered_D_eq hp hf]
  apply Hol.sum
  intro j _
  exact .smul (((sleeve_inv_jac hp (N+a) y).entry j i).hol x s)
    ((flo_centered hp hu y).hol_D h j)

theorem Ratio.D_site (h : Ratio p N y f) (hp : p.Valid N) (hf : Reg f) (hu : Flo l f) (i) :
    Ratio p N y (Cal.D i f) :=
  fun x s hx => hol_centered_D hp hf hu (h x s hx) i

variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem Hard.D_site (h : Hard p N l f) (hp : p.Valid N) (i) :
    Hard p N l (Cal.D i f) :=
  ⟨h.toProfile.D i, h.within.centered_D hp h.reg i,
    fun x s => hol_centered_D hp h.reg h.flo (h.hol x s) i⟩

theorem Plait.D_site (h : Plait p N y l f) (hp : p.Valid N) (i) :
    Plait p N y l (Cal.D i f) :=
  ⟨h.reg.D i, h.flo.D h.reg.holAt i, h.within.centered_D hp h.reg i,
    h.ratio.D_site hp h.reg h.flo i⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
