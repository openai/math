module

public import OAI.DifferentialTopology.Handles.VariableHeight
public import OAI.DifferentialTopology.Handles.SurgerySite

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {P U W X Y I : Type}
 [TopologicalSpace P] [CompactSpace P] [T2Space P]
 [TopologicalSpace U] [CompactSpace U] [T2Space U]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace I] [CompactSpace I] [T2Space I]

def prodMapRight (I : Type) {P U : Type} (f : P → U) := Prod.map (id : I → I) f

omit [CompactSpace P] [T2Space P] [CompactSpace U] [T2Space U] [CompactSpace I] [T2Space I] in
lemma continuousInjection_prodMapRight {f : P → U} (I : Type) [TopologicalSpace I]
    (u : ContinuousInjection f) :
    ContinuousInjection (prodMapRight I f) := (ContinuousInjection.identity _).prod u

omit [CompactSpace I] [T2Space I] [CompactSpace U] [T2Space U] [TopologicalSpace P] [CompactSpace
    P] [T2Space P] [TopologicalSpace U] [TopologicalSpace I] in
lemma range_prodMapRight (f : P → U) (z : I × U) :
    z ∈ range (prodMapRight I f) ↔ z.2 ∈ range f := by simp [prodMapRight, Set.range_prodMap]

omit [CompactSpace X] [T2Space X] [CompactSpace W] [T2Space W] in
lemma VariableCylinder.prod {x y : X → W} {f : W → X × ℝ} {h : X → ℝ}
    (a : VariableCylinder x y f h) (I : Type) [TopologicalSpace I] :
    VariableCylinder (prodMapRight I x) (prodMapRight I y)
      ((Homeomorph.prodAssoc I X ℝ).symm ∘ prodMapRight I f) (fun z => h z.2) := by
  refine ⟨(continuousInjection_prodMapRight I a.continuousInjection).join (.of_homeomorph _),?_,?_,?_⟩
  · intro z t
    rw [range_comp, Homeomorph.image_symm, mem_preimage, range_prodMapRight]
    exact a.range_iff z.2 t
  · simp [prodMapRight, Prod.map, a.bottom]; intros; rfl
  · simp [prodMapRight, Prod.map, a.top]; intros; rfl

variable {l m : P → U} {x : X → W} {y : Y → W} {n : I × U → W}
def IdentifiesOverBase (x : X → W) (y : Y → W) (e : X ≃ₜ Y) :=
  ∀ z v, x z = y v → e z = v

omit [T2Space U] [CompactSpace P] [T2Space P] [T2Space I] in
lemma hasCompatibleHomeomorphism_trace
    (d : HasCompatibleHomeomorphism l m)
    (a : SurgerySite (prodMapRight I l) x n) (b : SurgerySite (prodMapRight I m) y n) :
    ∃ e, IdentifiesOverBase x y e ∧ (a.exteriorInjection.trace b.exteriorInjection).withCylinder = (homeomorphTrace e).withCylinder := by
  obtain ⟨k, h⟩ := d.1
  obtain ⟨_, _, p⟩ := d.2 k h
  obtain ⟨e, c, u⟩ := a.column
    (b.iso ((Homeomorph.refl I).prodCongr k)) (p.prod I)
  exact ⟨e, c.exterior, u⟩

variable [Unique I]
omit [T2Space U] in
lemma trace_eq_of_identifiesOverBase
    (d : HasCompatibleHomeomorphism l m)
    (a : SurgerySite (prodMapRight I l) x n) (b : SurgerySite (prodMapRight I m) y n)
    {e : X ≃ₜ Y} (z : IdentifiesOverBase x y e) :
    (a.exteriorInjection.trace b.exteriorInjection).withCylinder = (homeomorphTrace e).withCylinder := by
  obtain ⟨f, h, k⟩ := a.exterior b z
  obtain ⟨u, w⟩ := ((ContinuousInjection.identity P).pair_left (default : I)).exists_homeomorph (by
    rintro ⟨i, p⟩; exact ⟨p, Prod.ext (Subsingleton.elim _ _) rfl⟩)
  let g := (u.trans f).trans u.symm
  obtain ⟨_, _, p⟩ := d.2 g (fun z v j => u.symm_apply_eq.mpr (k _ _ (by
    simp [w, prodMapRight, j])))
  have h' := p.prod I
  rw [show prodMapRight I (m ∘ g) = (prodMapRight I m ∘ f) from by
    funext z
    obtain ⟨v, rfl⟩ := u.surjective z
    have F : f (u v) = u (g v) := by simp [g]
    rw [comp_apply, F]; simp [prodMapRight, w]] at h'
  obtain ⟨e', h1, h2⟩ := a.column (b.iso f) h'
  rwa [h.eq h1 a b.exteriorInjection b.cover]

end DifferentialTopology.Handles

end

end

end OAI
