module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Wings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.ExposureBounds

/-!
# Wide probes for compact readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Stars

universe v

section
variable {s t : Scene} {a : ℝ}

private lemma strip (k : Trim s t) (i) (hi : s.Leaf i) :
    tsupport (t.wind i () : ℝ → ℝ) ⊆ tsupport (s.wind i () : ℝ → ℝ) :=
  closure_mono fun x hx ↦
    (((t.wind i ()).nonneg x).lt_of_ne (Ne.symm hx)).trans_le (k.wind i hi () x) |>.ne'

lemma Thin.trim (h : Thin s a) (k : Trim s t) : Thin t a := by
  intro i hi x
  rw [← k.leaf] at hi
  exact (mul_le_mul_of_nonneg_left (k.wind i hi () x) (Real.exp_pos x).le).trans_lt (h i hi x)

lemma Clear.trim {f} (h : Clear f s a) (k : Trim s t) : Clear f t a :=
  ⟨by rw [← k.root]; exact h.le,h.thin.trim k,fun i hi x hx ↦ by
    rw [← k.leaf] at hi
    exact h.leaf i hi x (strip k i hi hx)⟩

lemma Gen.trim {A} (h : Gen s A) (k : Trim s t) : Gen t A := by
  refine ⟨k.face.symm.trans h.face,?_,fun i hi x hx ↦ ?_⟩
  · rw [← k.root]; exact h.thin.trim k
  · rw [← k.root]
    rw [← k.leaf] at hi
    exact h.generous i hi x (strip k i hi hx)

end

open scoped QuickProLimit
open Truss Category

namespace Valid

attribute [local instance_reducible] IP.const PIP.const

variable {p : Cfg} [fl : Flooring p] {C : Type*} [Category.{v} C] [Abelian C]
    {X : Raw p C} (x : Valid X) {i : Finset ℝ}


variable (s : Scene) (h : i ⊆ s.face) (a : ℝ) (c : Clear p.level s a)

/-- Wide probe for compact readings by probing each actual short trim. -/
def wProbe (s : Scene) (h : i ⊆ s.face) (a : ℝ) (c : Clear p.level s a) :
    x.R.obj i ⟶ x.wE s a :=
  limit.lift _
    { pt := x.R.obj i
      π :=
        { app := fun j ↦ x.probe (p.hand j) (h.trans j.property.2.face.le) a
            (c.trim j.property.2)
          naturality := fun j k f ↦
            (id_comp _).trans
              (x.probe_go ((p.crew s).elem f |>.passTail le_rfl)
                (c.trim j.property.2) (c.trim k.property.2)
                (h.trans j.property.2.face.le)).symm } }

@[reassoc]
lemma wProbe_π (j) :
    x.wProbe s h a c ≫ limit.π (x.bE s a) j =
      x.probe (p.hand j) (h.trans j.property.2.face.le) a (c.trim j.property.2) := by
  unfold wProbe
  rw [limit.lift_π]

@[reassoc]
lemma GR_wProbe :
    x.GR.app i ≫ x.wProbe s h a c = x.wGG s h ≫ x.wGE s a := by
  unfold wGG wGE
  refine limit.hom_ext fun j ↦ ?_
  rw [assoc,wProbe_π,x.GR_probe,assoc,limMap_π,project_π_assoc]
  rfl

@[reassoc]
lemma KR_wProbe :
    x.KR.app i ≫ x.wProbe s h a c = project x.K s h ≫ x.wKE s a := by
  unfold wKE
  refine limit.hom_ext fun j ↦ ?_
  rw [assoc,wProbe_π,x.KR_probe,assoc,limMap_π,project_π_assoc]
  rfl

omit fl in
lemma wKE_S {a} {I : Slab} (i : a ≤ I.lo) : x.wKE s a ≫ x.wES s i = 0 := by
  unfold wKE wES
  refine limit.hom_ext fun j ↦ ?_
  rw [assoc,limMap_π,limMap_π_assoc,zero_comp]
  exact (congrArg _ (Panel.inc_get (x.panel (p.hand j)) i)).trans comp_zero

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
