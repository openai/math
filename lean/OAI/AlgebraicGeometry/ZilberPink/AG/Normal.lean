module

public import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen

/-!
# Normal stalks
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

def NormalVar (X : Type) [Var X] : Prop :=
  ∀ x, IsDomain ((model X).X.Os x) ∧ IsIntegrallyClosed ((model X).X.Os x)

variable {X Y : Type} [Var X] [Var Y]

lemma normalVar_of_smooth (h : Smooth (model X).π) : NormalVar X := by
  intro x
  have := (model X).π.isRegularLocalRing x
  have := IsRegularLocalRing.uniqueFactorizationMonoid ((model X).X.Os x)
  have := (model X).π.isDomain_os x
  exact ⟨inferInstance, inferInstance⟩

lemma OpenImm.normalVar {f : X → Y} (hf : OpenImm f) (h : NormalVar Y) : NormalVar X := by
  have := hf.prop
  intro x
  obtain ⟨_,_⟩ := h (hf.morph.arrow.hom x)
  let e := RingEquiv.ofBijective _ (hf.morph.arrow.hom.bijective_mapOs x)
  exact ⟨e.symm.injective.isDomain _, IsIntegrallyClosed.of_equiv e⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
