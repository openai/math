module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Hor
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Regular everywhere implies extends

Use LocalYoneda. Stalk extensions agree along generizations by
flatness; hence define a natural transformation on all local rings.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {W X Y Z : SFT B.X}

open SFT
variable {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
variable {s : B.X.pt R} {t : B.X.pt R'}

namespace Hor

section
variable {f : Hor X Y}
  (y : ∀ x : X.X, Y.pt (osBase x))
  (h : ∀ x, f.Match (osPt x) (y x))

private def evalOs (a : X.pt s) : Y.pt s :=
  mv _ (mv_osPt a rfl).choose (y (loc a))

include h

private lemma match_evalOs (a : X.pt s) : f.Match a (evalOs y a) := by
  have m := (h (loc a)).map _ (mv_osPt a rfl).choose
  rwa [(mv_osPt a rfl).choose_spec] at m

variable [Flat X.π]

private lemma evalOs_any (a : X.pt s) (x : X.X)
    (φ : X.X.Os x →+* R) (e : (osBase x).map φ = s) (ha : mv φ e (osPt x) = a) :
    evalOs y a = mv φ e (y x) := by
  have le : x ≤ loc a :=
    (loc_osPt x).ge.trans (ha ▸ loc_le_mv φ e (osPt x))
  obtain ⟨ψ,v,hψ⟩ := mv_osPt_le le
  have m := (h x).map ψ v
  rw [hψ] at m
  rw [evalOs, (h _).unique m (osDense _)]
  obtain ⟨u,hu⟩ := mv_osPt a rfl
  rw [← hψ,mv_mv] at hu
  have eq := Scheme.ptOs_map_injective x (congrArg Subtype.val (hu.trans ha.symm))
  subst φ
  rw [mv_mv]

private lemma evalOs_map (a : X.pt s) (φ : R →+* R') :
    evalOs y (a.map φ) = (evalOs y a).map φ := by
  change _ = mv φ rfl (evalOs y a)
  conv_rhs => rw [evalOs,mv_mv]
  apply evalOs_any y h
  rw [← mv_mv _ (mv_osPt a rfl).choose φ rfl, (mv_osPt a rfl).choose_spec]
  rfl

end

lemma exists_hom [Flat X.π] (f : Hor X Y) (h : ∀ x, f.Reg x) :
    ∃ p : X ⟶ Y, ofHom p = f := by
  choose y hy using h
  obtain ⟨p,hp⟩ := SFT.exists_hom_of_localPt (evalOs y) (evalOs_map y hy)
  refine ⟨p, ext ?_⟩
  intro R _ _ s hs a
  rw [ofHom_app, hp]
  exact ((match_evalOs y hy a).eq hs).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.Hor
