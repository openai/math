module

public import OAI.NumberTheory.Langlands.DSt

/-!
# Functoriality of Frobenius and monodromy

See also the exactness lemmas for `periodsMap`, applied to each ring.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open Function

variable {E G : Type} [Field E] [Group G]
    {X Y : FRep E G}

section

variable {k A B : Type} [Field k] [Algebra k E] [AddCommGroup A] [Module k A]

theorem PT.map_swap [AddCommGroup B] [Module k B]
    {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module E U] [Module E V]
    (f : U →ₗ[E] V) (g : A →ₗ[k] B) (x : PT k E U A) :
    map f LinearMap.id (map LinearMap.id g x) =
      map LinearMap.id g (map f LinearMap.id x) := by
  rw [map_map, map_map]; rfl

theorem FRep.periodsMap_bijective (σ : Representation k G A)
    (f : X.Hom Y) (hf : Bijective f) :
    Bijective (periodsMap σ f) := by
  refine ⟨periodsMap_injective σ f hf.1, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := PT.map_surjective (f := f.toLinearMap) (g := LinearMap.id)
    hf.2 surjective_id y
  exact ⟨⟨x, (map_left_mem_periods_iff f hf.1).mp hy⟩, rfl⟩

end

namespace FRep

variable [PeriodRings] {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] E]
    (i : G →* Gp p) (f : X.Hom Y)

abbrev DCrisMap : X.DCris i →ₗ[E] Y.DCris i :=
  periodsMap (BCris.rep i) f

abbrev DStMap : X.DSt i →ₗ[E] Y.DSt i :=
  periodsMap (BSt.rep i) f

variable [PeriodRingFacts]

theorem DCrisMap_phi (x : X.DCris i) :
    DCrisMap i f (X.DCrisPhi i x) = Y.DCrisPhi i (DCrisMap i f x) :=
  Subtype.ext (PT.map_swap f.toLinearMap (BCris.phi p).toLinearMap x)

theorem DStMap_phi (x : X.DSt i) :
    DStMap i f (X.DStPhi i x) = Y.DStPhi i (DStMap i f x) :=
  Subtype.ext (PT.map_swap f.toLinearMap (BSt.phi p).toLinearMap x)

theorem DStMap_N (x : X.DSt i) :
    DStMap i f (X.DStN i x) = Y.DStN i (DStMap i f x) :=
  Subtype.ext (PT.map_swap f.toLinearMap (BSt.N p) x)

theorem DStMap_DCrisToSt (x : X.DCris i) :
    DStMap i f (X.DCrisToSt i x) = Y.DCrisToSt i (DCrisMap i f x) :=
  Subtype.ext (PT.map_swap f.toLinearMap
    (IsScalarTower.toAlgHom ℚ_[p] (BCris p) (BSt p)).toLinearMap x)

end FRep
end OAI.NumberTheory.Langlands
