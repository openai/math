module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC

/-!
# Maps out of a compactification
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


namespace QP

lemma epi_of_dense (u : X ⟶ Y) [IsSchemeTheoreticallyDominant u.hom.scheme.left] : Epi u :=
  ⟨fun _ _ h => hom_ext (Sch.hom_ext_sd u.hom (congrArg Hom.hom h))⟩

/-- If u is schematically dense and f extends an open immersion from its source,
then f is unchanged over that open. -/
lemma pb_dense (u : Z ⟶ X) [IsSchemeTheoreticallyDominant u.hom.scheme.left]
    (j : Z ⟶ Y) [IsOpenImmersion j.hom.scheme.left] (f : X ⟶ Y) (w : u ≫ f = j) :
    PB u (𝟙 Z) f j := by
  have g := fiberSmooth' f j inferInstance
  let p := fiberFst g
  let q := fiberSnd g
  have sq : PB p q f j := fiberSquare g
  have : IsOpenImmersion p.hom.scheme.left := (PB.flip sq).prop _ inferInstance
  let d := fiberLift g u (𝟙 _) w
  have sq' : PB (𝟙 Z) d u p :=
    ⟨rfl, fun h _ => h, fun z _ h =>
      ⟨z,rfl,p.hom.app_injective_of_mono _ h⟩⟩
  have : IsSchemeTheoreticallyDominant d.hom.scheme.left :=
    .of_isPullback sq'.scheme
  have := epi_of_dense d
  have eq : q ≫ u = p := (cancel_epi d).mp rfl
  refine ⟨congrArg Hom.hom w, fun _ h => h, fun x z e => ?_⟩
  obtain ⟨t,rfl,rfl⟩ := sq.lift x z e
  exact ⟨_, congr($(eq).hom.app _ t), rfl⟩


lemma Realizes.pull_dense {V : Y.space.OpenSub} {j : Z ⟶ Y} (h : Realizes V j)
    (u : Z ⟶ X) [IsSchemeTheoreticallyDominant u.hom.scheme.left] (f : X ⟶ Y)
    (w : u ≫ f = j) :
    Realizes (V.pull f.hom) u := by
  have := h.isOpen
  exact h.of_pb (PB.flip (pb_dense u j f w))

end QP

lemma Boundary.Complement.open_pull {D : Boundary X} {u : Z ⟶ X} (h : D.Complement u)
    {V : Y.space.OpenSub} {j : Z ⟶ Y} (g : QP.Realizes V j)
    (f : X ⟶ Y) (w : u ≫ f = j) :
    V.pull f.hom = D.openSub := by
  have := h.dense
  exact (g.pull_dense u f w).unique h

namespace SNC

lemma open_pull (K : SNC R) {V : Y.space.OpenSub} {j : K.U ⟶ Y} (g : QP.Realizes V j)
    (f : K.X ⟶ Y) (w : K.j ≫ f = j) :
    V.pull f.hom = K.D.openSub :=
  K.good.open_pull g f w

variable {K L : SNC R}

lemma Hom.cartesian_iff (u : K ⟶ L) :
    u.Cartesian ↔ L.D.openSub.pull u.outer.hom = K.D.openSub :=
  ⟨fun h => (L.good.of_pb (QP.PB.flip h)).unique K.good,
    fun h => QP.PB.flip (L.good.pb (by rw [h]; exact K.good) u.comm.symm)⟩


lemma Hom.cartesian_of_inner_iso (u : K ⟶ L) [IsIso u.inner] : u.Cartesian :=
  u.cartesian_iff.mpr (K.open_pull (L.good.of_iso (asIso u.inner)) u.outer u.comm)

/-- For an SNC morphism, properness on interiors is characterized by
exact set-theoretic inverse image of the boundary (here: cartesian square of interiors). -/
lemma Hom.cartesian_iff_proper (u : K ⟶ L) :
    u.Cartesian ↔ IsProper u.inner.hom.scheme.left := by
  constructor
  · intro h
    exact QP.PB.prop h _ (K.proj.proper _)
  intro hp
  have g := QP.fiberSmooth' u.outer L.j inferInstance
  let p := QP.fiberFst g
  let q := QP.fiberSnd g
  have sq : QP.PB p q u.outer L.j := QP.fiberSquare g
  have : IsOpenImmersion p.hom.scheme.left := (QP.PB.flip sq).prop _ inferInstance
  let d := QP.fiberLift g K.j u.inner u.comm
  have sq' : QP.PB (𝟙 K.U) d K.j p :=
    ⟨rfl, fun h _ => h, fun z _ h =>
      ⟨z,rfl,p.hom.app_injective_of_mono _ h⟩⟩
  have : IsSchemeTheoreticallyDominant d.hom.scheme.left :=
    .of_isPullback sq'.scheme
  have : IsOpenImmersion d.hom.scheme.left := sq'.prop _ inferInstance
  have : IsProper (d.hom.scheme.left ≫ q.hom.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp]
    exact hp
  have := IsProper.of_comp d.hom.scheme.left q.hom.scheme.left

  have : IsClosedImmersion d.hom.scheme.left :=
    ⟨⟨d.hom.scheme.left.isOpenEmbedding.isEmbedding,
      d.hom.scheme.left.isClosedMap.isClosed_range⟩⟩
  have := Sch.isIso_of_sd d.hom
  exact u.cartesian_iff.mpr
    (((L.good.of_pb (QP.PB.flip sq)).of_iso (QP.isoMk (asIso d.hom))).unique K.good)

end SNC
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
