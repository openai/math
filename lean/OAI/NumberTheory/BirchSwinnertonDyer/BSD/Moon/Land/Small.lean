module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
Smallness of étale neighborhoods.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon

open Land

variable {P X Y Z : Land}

namespace Land

/-- Small supply of affine test lands. -/
private structure Shape extends Test where
  noeth : letI := ring; IsNoetherianRing carrier

private def Shape.space (s : Shape) : Land :=
  letI := s.ring
  have := s.noeth
  spec s.carrier

private theorem model (X : Land) (x : X.Pt) :
    ∃ (s : Shape) (j : s.space ⟶ X) (y : s.space.Pt), Op j ∧ j y = x := by
  obtain ⟨U,hx,hU,hcnt⟩ := X.modest x.top
  obtain ⟨t,⟨i⟩⟩ := Test.exists_spec Γ(X.scm,U)
  let e : t.scm ≅ (U : Scheme) := i ≪≫ hU.isoSpec.symm
  let f := e.hom ≫ U.ι
  have hf : IsOpenImmersion f := by unfold f; infer_instance
  let := t.ring
  have hn := LocallyOfFiniteType.isLocallyNoetherian f
  have hNoeth : IsNoetherianRing t.carrier :=
    (isLocallyNoetherian_Spec (R := .of t.carrier)).mp hn
  let s : Shape := ⟨t,hNoeth⟩
  let j : s.space ⟶ X := arrow f
  have hj : Op j := by unfold Op j; rw [arrow_scm]; exact hf
  have : x ∈ Set.range j := by
    rw [hj.ft.mem_range]
    unfold j
    rw [arrow_scm]
    change x.top ∈ Set.range f
    obtain ⟨p,hp⟩ := (show x.top ∈ Set.range U.ι by rwa [U.range_ι])
    refine ⟨e.inv p, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    unfold f
    rw [e.inv_hom_id_assoc]
    exact hp
  obtain ⟨y,hy⟩ := this
  exact ⟨s,j,y,hj,hy⟩

theorem et_small (x : X.Pt) :
    ∃ (I : Type) (Y : I → Land) (f : ∀ i, Y i ⟶ X) (y : ∀ i, (Y i).Pt),
      (∀ i, Et (f i) ∧ f i (y i) = x) ∧
      ∀ {Z : Land} (g : Z ⟶ X), Et g → ∀ z : Z.Pt, g z = x →
        ∃ (i : I) (u : Y i ⟶ Z), u ≫ g = f i ∧ u (y i) = z := by
  let I := Σ s : Shape, {p : (s.space ⟶ X) × s.space.Pt // Et p.1 ∧ p.1 p.2 = x}
  refine ⟨I, fun i => i.1.space, fun i => i.2.val.1, fun i => i.2.val.2,
          fun i => i.2.property, ?_⟩
  intro Z g hg z hz
  obtain ⟨s,u,y,hu,rfl⟩ := model Z z
  exact ⟨⟨s,⟨(u ≫ g, y), hu.et.comp hg, hz⟩⟩, u, rfl, rfl⟩

end Land
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
