module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Neutral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeutralImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LangPoints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothBC

/-!
# Néron models and Tamagawa numbers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD BSD.Common
open CategoryTheory Function

variable {R : Type} [CommRing R]

namespace Neron

variable {K : Type} [Field K]
variable [Algebra R K] (B : GS K) (N : Neron R B.spec)

@[instance_reducible]
def usual : GroupModel R B :=
  ⟨N.G.gs ⟨N.model⟩, Points.homEquiv _ _ N.generic⟩

theorem usual_isNeron : (usual B N).IsNeron where
  smooth := ⟨Points.modelEquiv _ N.model, N.smooth⟩
  separated := ⟨Points.modelEquiv _ N.model, N.separated⟩
  iso := (GS.isIso_iff_app _).mpr N.iso
  ump X h := by
    obtain ⟨m, hm⟩ := h
    exact (bijective_bc_iff m (Points.modelEquiv _ N.model) _).mpr (N.mapping _ hm)

@[instance_reducible]
def ofModel {B : GS K} (M : GroupModel R B) (h : M.IsNeron) [M.scheme.FiniteType] :
    Neron R B.spec where
  G := M.scheme.spec
  model := (Points.modelEquiv _).symm M.scheme.model
  smooth := letI := h.smooth; GS.IsSmooth.onModel _ M.scheme.model
  separated := letI := h.separated; GS.Separated.onModel _ M.scheme.model
  qc := (GS.FiniteType.onModel _ M.scheme.model).2
  generic := (Points.homEquiv _ _).symm M.generic
  iso := (GS.isIso_iff_app _).mp h.iso
  mapping X hx :=
    let m : (Sch.ofOver X).Model := ⟨X, fun _ => Equiv.refl _, fun _ _ _ => rfl⟩
    (bijective_bc_iff m M.scheme.model _).mp (h.ump _ ⟨m, hx⟩)

section
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

@[instance_reducible]
def canonical (A : AV F) : Neron (LocalInt F) A.spec :=
  ofModel A.localNeron A.localNeron_spec

def canonical_special (A : AV F) : (canonical A).special.Model :=
  (Points.modelEquiv A.special.spec).symm A.special.model

def compare (A : AV F) (N : Neron (LocalInt F) A.spec) :
    (usual A.toGS N).scheme ≅ A.localNeron.scheme :=
  (usual_isNeron _ N).mapIso A.localNeron_spec (.refl _)

end
end Neron


namespace Components

variable {k : Type} [Field k] (G : GS k) [G.IsSmooth] [G.FiniteType]

local notation "alg" => algebraMap k (AlgebraicClosure k)

open AlgebraicGeometry in
lemma neutral_iff {X : GS k} (m : X.spec.Model) (e : X ≅ G) (x : X.spec.geom) :
    m.Neutral x ↔ e.hom.app alg x ∈ (G.neutralι.app alg).range := by
  let s := Points.modelEquiv X.spec m
  let i : X.space ≅ G.space := (GS.forgetSpace k).mapIso e
  let u : m.obj.left ≃ₜ G.scheme.left :=
    Scheme.homeoOfIso ((Over.forget _).mapIso (Sch.modelMapIso s G.model i))
  have hu (y : X.spec.geom) :
      u (m.support y) = G.space.support (e.hom.app alg y) := by
    have h := congrArg (·.left) (Sch.modelHom_app s G.model i.hom alg y)
    exact congr($(h) (IsLocalRing.closedPoint (AlgebraicClosure k)))
  have hu0 := hu 0
  rw [map_zero, G.support_zero] at hu0
  rw [G.isNeutral.range_app, G.originComp_contains, ← hu, ← hu0]
  refine ⟨fun h => u.continuous.mapsTo_connectedComponent _ h, fun h => ?_⟩
  simpa [Points.Model.Neutral] using u.symm.continuous.mapsTo_connectedComponent _ h

/-- Lang: geometric point fixed modulo the neutral component
has a rational representative modulo that component. -/
lemma represent [Finite k] (x : G.pt alg)
    (hx : G.lang.app alg x ∈ (G.neutralι.app alg).range) :
    ∃ y : G.pts k, x - G.map alg rfl y ∈ (G.neutralι.app alg).range := by
  obtain ⟨u, hu⟩ := hx
  have := G.neutral.separated_field
  obtain ⟨z, hz⟩ := G.neutral.surjective_lang alg u
  have h : G.lang.app alg (x - G.neutralι.app alg z) = 0 := by
    rw [map_sub, ← hu, ← hz, sub_eq_zero]
    exact congr($(GS.lang_naturality G.neutralι).app alg z)
  obtain ⟨y, hy⟩ := (G.frob_fixed_iff alg _).mp (sub_eq_zero.mp h)
  exact ⟨y, z, by rw [hy, sub_sub_cancel]⟩

/-- Reflect neutrality of a rational point after extending. -/
lemma neutral_rat (y : G.pts k) :
    G.map (g := alg) alg rfl y ∈ (G.neutralι.app alg).range ↔
      y ∈ (G.neutralι.app (algebraMap k k)).range := by
  rw [G.isNeutral.range_app, G.isNeutral.range_app, G.originComp_contains, G.originComp_contains]
  exact iff_of_eq (congrArg (· ∈ connectedComponent G.origin)
    (Sch.support_map (X := G.space) (g := alg) alg rfl y))

private lemma card_quotients {P Q H : Type} {s : P → P → Prop} {t : Setoid Q}
    (f : P → H) (g : Q → H)
    (hf : ∀ x y, s x y ↔ f x = f y)
    (hg : ∀ x y, Quotient.mk t x = Quotient.mk t y ↔ g x = g y)
    (fg : ∀ x, ∃ y, f x = g y) (gf : ∀ y, ∃ x, f x = g y) :
    Nat.card (Quot s) = Nat.card (Quotient t) := by
  choose p hp using fg
  have rel x y : s x y ↔ Quotient.mk t (p x) = Quotient.mk t (p y) := by
    rw [hf, hg, ← hp, ← hp]
  refine Nat.card_congr (Equiv.ofBijective
    (Quot.lift (fun x => Quotient.mk t (p x)) (fun x y => (rel x y).mp)) ⟨?_,?_⟩)
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quot.sound ((rel x y).mpr h)
  · rintro ⟨y⟩
    obtain ⟨x, h⟩ := gf y
    exact ⟨Quot.mk _ x, (hg _ _).mpr ((hp x).symm.trans h)⟩

lemma card [Finite k] {X : GS k} (m : X.spec.Model) (e : X ≅ G) :
    Nat.card m.ComponentPoints =
      Nat.card (G.pts k ⧸ (G.neutralι.app (algebraMap k k)).range) := by
  refine card_quotients (H := G.pt alg ⧸ (G.neutralι.app alg).range)
    (fun x => ↑(e.hom.app alg x.val)) (fun y => ↑(G.map (g := alg) alg rfl y)) ?_ ?_ ?_ ?_

  · intro x y
    rw [QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
    exact neutral_iff G m e _
  · intro x y
    simp only [QuotientAddGroup.eq_iff_sub_mem, ← map_sub, neutral_rat]
    exact QuotientAddGroup.eq_iff_sub_mem
  · rintro ⟨x, hx⟩
    let := Fintype.ofFinite k
    let σ := AlgEquiv.ofBijective _ (Algebra.IsAlgebraic.algHom_bijective
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)))
    have hs : X.spec.act σ x = X.frob.app alg x := by
      rw [X.frob_app]
      exact X.map_congr (qfrob_algebraMap (k := k)).symm x
    have xn : m.Neutral (X.lang.app alg x) := show m.Neutral (X.frob.app alg x - x) from hs ▸ hx σ
    have en := (neutral_iff G m e _).mp xn
    have : e.hom.app alg (X.lang.app alg x) = G.lang.app alg (e.hom.app alg x) :=
      congr($(GS.lang_naturality e.hom).app alg x)
    obtain ⟨y, hy⟩ := represent G _ (this ▸ en)
    exact ⟨y, QuotientAddGroup.eq_iff_sub_mem.mpr hy⟩
  · intro y
    obtain ⟨x, rfl⟩ := (GS.isoPt e (algebraMap k k)).surjective y
    refine ⟨⟨X.map alg rfl x, ?_⟩, congrArg _ (e.hom.naturality ..)⟩
    intro σ
    have hs : X.spec.act σ (X.map alg rfl x) = X.map alg rfl x := by
      exact (X.map_map _ _ _ _ _).trans (X.map_congr σ.toAlgHom.comp_algebraMap x)
    rw [hs, sub_self]
    exact mem_connectedComponent

end Components

namespace Neron

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
  (A : AV F) (N : Neron (LocalInt F) A.spec)

lemma lie_range : (usual A.toGS N).lie.range = A.localLie :=
  (usual_isNeron _ N).lie_range_eq A.localNeron_spec

lemma tamagawa (m : N.special.Model) :
    Nat.card m.ComponentPoints = A.localTamagawa :=
  Components.card A.special (X := (usual A.toGS N).scheme.bc _) m
    ((GS.baseChange (IsLocalRing.residue _)).mapIso (compare A N))

end Neron

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
