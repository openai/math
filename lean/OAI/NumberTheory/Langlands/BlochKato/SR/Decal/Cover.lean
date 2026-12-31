module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Decal
public import OAI.NumberTheory.Langlands.BlochKato.SR.Carry
public import OAI.NumberTheory.Langlands.BlochKato.SR.Tack.Coat
import OAI.NumberTheory.Langlands.BlochKato.AssaySplit
import OAI.NumberTheory.Langlands.BlochKato.SR.Sponsor
import OAI.NumberTheory.Langlands.BlochKato.Script.Products
import OAI.NumberTheory.Langlands.BlochKato.PlanRead

/-!
# Covering decals
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

variable {O : Outline T} {i : T.I} {Y Z W : Lab finiteKit}

namespace Decal

variable (j : Tack Y Z W)

def cover (d : Decal O i Y) : Decal O i W where
  leg a l := j.carry (d.leg a l)
  axis b k l := j.carry (d.axis b k l)

variable {d : Decal O i Y}

theorem OK.cover (h : d.OK) : (d.cover j).OK where
  outline := h.outline
  leg _ _ := j.carry_good (h.leg ..)
  axis _ _ _ := j.carry_good (h.axis ..)

theorem OK.cover_set (h : d.OK) (q) :
    (d.cover j).set (j.patchRig q) = j.coat (d.set q) := by
  have f := h.valid q
  have v := (h.cover j).valid (j.patchRig q)
  have relEq : ((d.cover j).set (j.patchRig q)).rel = j.patch (d.set q).rel := by
    refine by_read (fun z => ?_) (fun b p z => ?_)
    · rw [Tack.patch,Script.rel_pull,Script.rel_product,← Script.see_readRel (s := 0),Script.see_zero]
      obtain ⟨k,hk⟩ := h.outline.single (T.blur i z)
      rw [rel _ _ _ _ hk,rel _ _ _ _ hk]
      exact (j.carry_smul _ (h.outline.nonneg k (T.blur i z))).symm
    · rw [Tack.patch,Script.axis_pull,Script.axis_product,← Script.see_readAxis (s := 0),
        Script.see_zero,v.axis_rel,f.axis_rel]
      exact j.carry_zero.symm
  have ax (b k) :
      ((d.cover j).set (j.patchRig q)).axis b k = j.patch ((d.set q).axis b k) := by
    refine by_read (fun z => ?_) (fun c p z => ?_)
    · rw [Tack.patch,Script.rel_pull,Script.rel_product,← Script.see_readRel (s := 0),
        Script.see_zero,v.rel_axis,f.rel_axis]
      exact j.carry_zero.symm
    · rw [Tack.patch,Script.axis_pull,Script.axis_product,← Script.see_readAxis (s := 0),
        Script.see_zero]
      by_cases eq : c = b
      · subst c
        by_cases ep : p = O.A.p
        · subst p
          rw [at_axis _ _ h.outline, at_axis _ _ h.outline]; rfl
        · rw [away _ _ _ _ ep, away _ _ _ _ ep]; exact j.carry_zero.symm
      · rw [v.off eq,f.off eq]; exact j.carry_zero.symm
  dsimp only [set,Tack.coat]
  exact congrArg₂ (fun r a => Plan.mk _ r a _) relEq (funext fun b => funext (ax b))


private lemma math {a b c e f g l r x : ℝ} (h : a+c ≤ b+e+r*x)
    (k : f-c-(g-e) ≤ l*x) : a+f ≤ b+g+(l+r)*x := by
  linear_combination h+k

/-- Pay a Lipschitz gap above a covered decal. -/
theorem loss_of_cover {e : Decal O i W} (h : d.OK) (g : e.OK)
    {q Q} (hq : Q = j.patchRig q)
    (b : Bool) {y r L} (s : (((O.E i).free Z).side b).SlopeLe y r)
    (gap : ∀ x z, e.fire b x - (d.cover j).fire b x -
      (e.fire b z - (d.cover j).fire b z) ≤ L * dist x z) :
    j.Loss (((O.E i).obj (e.set Q)).side b) y (L+r) := by
  subst Q
  have u := j.coat_loss (h.outline.sound _ _).toWorks (h.valid q) b s
  rw [← h.cover_set] at u
  have dom := (Engine.obj_side_dom (E := O.E i) (e.set (j.patchRig q)) b).trans
    (Engine.obj_side_dom ((d.cover j).set (j.patchRig q)) b).symm
  intro x hx
  rw [dom] at hx ⊢
  obtain ⟨hy,v⟩ := u x hx
  rw [(h.cover j).obj,(h.cover j).obj] at v
  refine ⟨hy,?_⟩
  rewrite [g.obj,g.obj]
  exact math v (gap x _)

end Decal
end OAI.NumberTheory.Langlands.BlochKato.SR
