module

public import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding

/-!
Wet operations: positive bivariant maps preserving top multiplicities up to positive scales, with dimensional condition.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {X Y Z : Space k}

structure Wet {f : Y ⟶ X} (α : Op f) (d : ℤ) : Prop where
  degree : α.HasDegree (-d)
  dim (y : Y.Pt) : iDim y ≤ iDim (ptMap f y) + d
  lift (y : Y.Pt) {x : X.Pt} (h : x ≤ ptMap f y) :
    ∃ v ≤ y, ptMap f v = x ∧ iDim v = iDim x + d
  drip (y : Y.Pt) (h : iDim y = iDim (ptMap f y) + d) :
    ∃ c : ℚ, 0 < c ∧ ∀ {i : ℤ} (z : Cy X), z ∈ Cy.graded X i →
      Cy.cut α z y = z (ptMap f y) * c

namespace Wet
variable [CycleAPI k] [Good X] [Good Y] [Good Z] {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
variable {α : Op f} {β : Op g} {d e : ℤ}

lemma comp (s : Wet α d) (t : Wet β e) (w : g ≫ f = h) :
    Wet (α.thenAs β w) (d+e) := by
  subst h
  have m (z : Z.Pt) : iDim z ≤ iDim (ptMap (g ≫ f) z) + (d+e) := by
    rw [ptMap_comp]
    have := s.dim (ptMap g z); have := t.dim z; omega
  refine ⟨?_,m,?_,?_⟩
  · rw [neg_add]
    exact s.degree.thenAs t.degree _
  · intro z x hz
    rw [ptMap_comp] at hz
    obtain ⟨y,hy,ey,dy⟩ := s.lift _ hz
    obtain ⟨v,hv,ev,dv⟩ := t.lift z hy
    exact ⟨v,hv,by rw [ptMap_comp,ev,ey],by omega⟩
  · intro z hz
    rw [ptMap_comp] at hz
    have := s.dim (ptMap g z); have := t.dim z
    obtain ⟨u,hu,U⟩ := s.drip (ptMap g z) (by omega)
    obtain ⟨v,hv,V⟩ := t.drip z (by omega)
    refine ⟨_,mul_pos hu hv, fun {i} r hr => ?_⟩
    rw [← Cy.cut_cut rfl s.degree t.degree hr,V _ (Cy.cut_graded s.degree hr),U _ hr,ptMap_comp,mul_assoc]
    intro y hy
    have h : iDim (ptMap (g ≫ f) y) ≤ i := Cy.carrier_dimLE (CycleAPI.dim_finite _) hr hy
    change iDim y ≤ _
    have := m y
    omega

lemma of_cover (deg : α.HasDegree (-d))
    (cover : ∀ y : Y.Pt, ∃ Z, ∃ (_ : Good Z) (g : Z ⟶ Y) (β : Op g) (e : ℤ),
      y ∈ Set.range (ptMap g) ∧ Wet β e ∧ Wet (α.thenAs β rfl) (d+e)) : Wet α d := by
  have D (y : Y.Pt) : iDim y ≤ iDim (ptMap f y) + d := by
    obtain ⟨Z,_,g,_,_,⟨z,ez⟩,t,s⟩ := cover y
    obtain ⟨v,_,ev,dv⟩ := t.lift z ez.ge
    have := s.dim v
    rw [ptMap_comp,ev] at this; omega
  refine ⟨deg,D,?_,?_⟩
  · intro y x hx
    obtain ⟨Z,_,g,_,_,⟨z,ez⟩,t,s⟩ := cover y
    obtain ⟨v,hv,ev,dv⟩ := s.lift (x:=x) z (by rw [ptMap_comp,ez]; exact hx)
    rw [ptMap_comp] at ev
    refine ⟨_,?_,ev,?_⟩
    · exact ((ptMap_mono g) hv).trans_eq ez
    · have := D (ptMap g v)
      rw [ev] at this; have := t.dim v; omega
  · intro y hy
    obtain ⟨Z,_,g,β,e,⟨z,ez⟩,t,s⟩ := cover y
    obtain ⟨v,_,ev,dv⟩ := t.lift z ez.ge
    obtain ⟨a,ha,A⟩ := t.drip v (by rw [ev]; exact dv)
    obtain ⟨b,hb,B⟩ := s.drip v (by rw [ptMap_comp,ev]; omega)
    refine ⟨_,div_pos hb ha, fun {i} z hz => ?_⟩

    rw [← ev,← mul_div_assoc,eq_div_iff ha.ne',← A _ (Cy.cut_graded deg hz),
      Cy.cut_cut rfl deg t.degree hz,B z hz,ptMap_comp]
    intro w hw
    have h : iDim (ptMap (g ≫ f) w) ≤ i := Cy.carrier_dimLE (CycleAPI.dim_finite _) hz hw
    change iDim w ≤ _
    have := s.dim w; omega

omit [CycleAPI k] in
lemma flat [Orientation k] [FlatCyclesAPI k] {n : ℕ} (b : BFlat f n) :
    Wet (flatOp f) n where
  degree := b.degree
  dim := b.dim_le
  lift _ _ h := FlatCyclesAPI.exists_pt b h
  drip _ h := ⟨_, FlatCyclesAPI.pull_pos b rfl h, fun z _ => Cy.pull_apply b z _⟩

lemma of_post (p : BProper g) (i : Function.Bijective (ptMap g))
    {c : Op h} (deg : c.HasDegree (-d)) (w : g ≫ f = h)
    (s : Wet (c.post g w) d) : Wet c d := by
  subst h
  have r := p.embedding_of_injective i.1
  have D (z : Z.Pt) := iDim_eq_of_dimCl (dimCl_of_closedEmbedding r z)
  refine ⟨deg,fun z => ?_,?_,?_⟩
  · rw [ptMap_comp,← D z]
    exact s.dim _
  · intro z x hx
    rw [ptMap_comp] at hx
    obtain ⟨y,hy,ey,dy⟩ := s.lift _ hx
    obtain ⟨v,rfl⟩ := i.2 y
    exact ⟨v,r.isEmbedding.isInducing.specializes_iff.mp hy,
      by rw [ptMap_comp,ey], by rw [← D,dy]⟩
  · intro z hz
    rw [ptMap_comp,← D] at hz
    obtain ⟨a,ha,A⟩ := s.drip _ hz
    have hp := pushWeight_pos p (D z)
    refine ⟨_,div_pos ha hp, fun {n} v hv => ?_⟩
    rw [ptMap_comp, ← mul_div_assoc, eq_div_iff hp.ne', mul_comm, ← Cy.push_apply i.1,
      Cy.push_cut p rfl deg hv, A _ hv]
    intro y hy
    have : iDim (ptMap f y) ≤ n := Cy.carrier_dimLE (CycleAPI.dim_finite _) hv hy
    change iDim y ≤ _
    have := s.dim y; omega

end OAI.NumberTheory.Langlands.AG.Wet
