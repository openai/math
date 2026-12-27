module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct

/-!
# Tori, semi-abelian varieties, and smooth extensions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace GS

variable {G H J : GS R}

/-- A short exact sequence of group schemes with smooth final map. Kernel exactness
on affine-test-scheme points and smooth surjectivity. -/
structure SmoothExact (i : G ⟶ H) (p : H ⟶ J) : Prop where
  injective {S : Type} [CommRing S] (a : R →+* S) : Function.Injective (i.app a)
  exact {S : Type} [CommRing S] (a : R →+* S) : Function.Exact (i.app a) (p.app a)
  smooth : Smooth p.scheme.left
  surjective : Surjective p.scheme.left

lemma SmoothExact.bc {i : G ⟶ H} {p : H ⟶ J} (h : SmoothExact i p)
    (a : R →+* S) : SmoothExact (i.bc a) (p.bc a) where
  injective b := h.injective (b.comp a)
  exact b := h.exact (b.comp a)
  smooth := prop_bc _ _ h.smooth a
  surjective := prop_bc _ _ h.surjective a

lemma SmoothExact.comp {i : G ⟶ H} {p : H ⟶ J} (h : SmoothExact i p) : i ≫ p = 0 :=
  hom_ext (fun a x => (h.exact a _).mpr ⟨x, rfl⟩)

lemma SmoothExact.right (G : GS R) : SmoothExact (0 : trivial R ⟶ G) (𝟙 G) where
  injective _ := fun _ _ _ => rfl
  exact _ _ := ⟨fun h => ⟨0,h.symm⟩, fun ⟨_,h⟩ => h.symm⟩
  smooth := by rw [scheme_id, Over.id_left]; infer_instance
  surjective := by rw [scheme_id, Over.id_left]; infer_instance

lemma prop_to_trivial (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
    (p : G ⟶ trivial R) : P p.scheme.left ↔ P G.scheme.hom := by
  rw [← Sch.prop_modelHom_iff P G.model (Sch.trivialModel R) p.space]
  rw [← Over.w (Sch.modelHom G.model (Sch.trivialModel R) p.space)]
  apply iff_of_eq; congr 1

lemma SmoothExact.left (G : GS R) [G.IsSmooth] :
    SmoothExact (𝟙 G) (0 : G ⟶ trivial R) where
  injective _ := fun _ _ h => h
  exact _ x := ⟨fun _ => ⟨x,rfl⟩, fun _ => rfl⟩
  smooth := (prop_to_trivial _ _).mpr (by infer_instance)
  surjective := by
    have e : (0 : trivial R ⟶ G) ≫ (0 : G ⟶ trivial R) = 𝟙 _ :=
      hom_ext (fun _ _ => rfl)
    have : (0 : trivial R ⟶ G).scheme.left ≫ (0 : G ⟶ trivial R).scheme.left = 𝟙 _ := by
      rw [← Over.comp_left, ← scheme_comp, e, scheme_id, Over.id_left]
    constructor
    intro y
    exact ⟨_, congr($(this) y)⟩

/-- The standard split torus on a finite set of coordinates. -/
abbrev splitTorus (R : Type) [CommRing R] (ι : Type) [Finite ι] : GS R :=
  pi (fun _ : ι => Gm R)

def Split (G : GS R) : Prop :=
  ∃ n : ℕ, Nonempty (G ≅ splitTorus R (Fin n))

lemma Split.of_pi {ι : Type} [Finite ι] (e : G ≅ splitTorus R ι) : G.Split := by
  let := Fintype.ofFinite ι
  exact ⟨_, ⟨e ≪≫ piReindex _ (Fintype.equivFin ι).symm⟩⟩

lemma Split.bc (h : G.Split) (a : R →+* S) : (G.bc a).Split := by
  obtain ⟨n,⟨e⟩⟩ := h
  exact ⟨n, ⟨(baseChange a).mapIso e⟩⟩

variable {K L : Type} [Field K] [Field L]

/-- An algebraic torus over a field, defined by geometric splitting. We explicitly
include smooth finite type and geometric connectedness to keep dependencies short. -/
class IsTorus (G : GS K) : Prop where
  smooth : G.IsSmooth
  finiteType : G.FiniteType
  geomConnected : G.GeomConnected
  geometric_split {L : Type} [Field L] [IsAlgClosed L] (a : K →+* L) : (G.bc a).Split

class IsSplitTorus (G : GS K) : Prop extends IsTorus G where
  split : G.Split

lemma IsSplitTorus.of_split (G : GS K) [G.IsSmooth] [G.FiniteType]
    [G.GeomConnected] (h : G.Split) : G.IsSplitTorus where
  smooth := inferInstance
  finiteType := inferInstance
  geomConnected := inferInstance
  geometric_split a := h.bc a
  split := h

instance : (trivial K).IsSplitTorus :=
  .of_split _ ⟨0, ⟨(piEmpty (fun _ : Fin 0 => Gm K)).symm⟩⟩

instance (G : GS K) [h : G.IsTorus] (a : K →+* L) : (G.bc a).IsTorus where
  smooth := by have := h.smooth; infer_instance
  finiteType := by have := h.finiteType; infer_instance
  geomConnected := by have := h.geomConnected; infer_instance
  geometric_split b := h.geometric_split (b.comp a)

instance (G : GS K) [h : G.IsSplitTorus] (a : K →+* L) : (G.bc a).IsSplitTorus where
  split := h.split.bc a

/-- Semi-abelian variety: extension of an abelian variety by a torus. -/
class IsSemiAV (G : GS K) : Prop where
  smooth : G.IsSmooth
  finiteType : G.FiniteType
  geomConnected : G.GeomConnected
  exists_extension : ∃ (T : GS K) (A : AV K) (i : T ⟶ G) (p : G ⟶ A.toGS),
    T.IsTorus ∧ SmoothExact i p

class IsSplitSemiAV (G : GS K) : Prop extends IsSemiAV G where
  exists_split_extension : ∃ (T : GS K) (A : AV K) (i : T ⟶ G) (p : G ⟶ A.toGS),
    T.IsSplitTorus ∧ SmoothExact i p

lemma IsSplitSemiAV.of_extension (T G : GS K) (A : AV K)
    [T.IsSplitTorus] [G.IsSmooth] [G.FiniteType] [G.GeomConnected]
    {i : T ⟶ G} {p : G ⟶ A.toGS} (h : SmoothExact i p) : G.IsSplitSemiAV where
  smooth := inferInstance
  finiteType := inferInstance
  geomConnected := inferInstance
  exists_extension := ⟨T,A,i,p,inferInstance,h⟩
  exists_split_extension := ⟨T,A,i,p,inferInstance,h⟩

instance (priority := low) (G : GS K) [h : G.IsAV] : G.IsSplitSemiAV :=
  .of_extension (trivial K) G ⟨G,h⟩ (.right _)

instance (priority := low) (G : GS K) [h : G.IsTorus] : G.IsSemiAV where
  smooth := h.smooth
  finiteType := h.finiteType
  geomConnected := h.geomConnected
  exists_extension := by
    have := h.smooth
    exact ⟨G,AV.trivial K,𝟙 G,0,h,.left G⟩

attribute [instance low] IsSemiAV.smooth IsSemiAV.finiteType IsSemiAV.geomConnected

instance (priority := low) (G : GS K) [G.IsSplitTorus] : G.IsSplitSemiAV :=
  .of_extension G G (AV.trivial K) (.left G)

instance (G : GS K) [h : G.IsSemiAV] (a : K →+* L) : (G.bc a).IsSemiAV where
  smooth := inferInstance
  finiteType := inferInstance
  geomConnected := inferInstance
  exists_extension := by
    obtain ⟨T,A,i,p,hT,h⟩ := h.exists_extension
    exact ⟨T.bc a, A.bc a, i.bc a, p.bc a, inferInstance, h.bc a⟩

instance (G : GS K) [h : G.IsSplitSemiAV] (a : K →+* L) : (G.bc a).IsSplitSemiAV where
  exists_split_extension := by
    obtain ⟨T,A,i,p,hT,h⟩ := h.exists_split_extension
    exact ⟨T.bc a, A.bc a, i.bc a, p.bc a, inferInstance, h.bc a⟩

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
