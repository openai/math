module

public import OAI.NumberTheory.Transcendence.Shared.SchemeFrobenius
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift

/-!
# Relative Frobenius

Use arbitrary pullback squares. Relative Frobenius is integral,
surjective and radicial. The naturality square for absolute Frobenius
is Cartesian along étale maps.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

variable {S X X' : Scheme.{0}} {p : ℕ} [Fact p.Prime] {n : ℕ}

namespace AlgebraicGeometry.Scheme

variable (X) (p : ℕ) [Fact p.Prime] (h : (p : Γ(X, ⊤)) = 0) (n : ℕ)


instance : Surjective (X.iterateFrobenius p h n) := ⟨fun x => ⟨x, rfl⟩⟩

instance : IsIntegralHom (X.iterateFrobenius p h n) where
  isAffine_preimage _ h := h
  isIntegral_app U _ x := by
    let a : Γ(X, U) := x
    refine ⟨Polynomial.X ^ p ^ n - Polynomial.C a,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero n (Fact.out : p.Prime).ne_zero), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, sub_eq_zero]
    rfl

instance : UniversallyInjective (X.iterateFrobenius p h n) := by
  apply ((tfae_universallyInjective _).out 1 2).mpr
  intro K _ x y e
  have hK := x.natCast_zero p h
  let F := (Sp K).iterateFrobenius p hK n
  have : Epi F := Flat.epi_of_flat_of_surjective F
  rw [← cancel_epi F]
  exact (iterateFrobenius_naturality ..).symm.trans (e.trans (iterateFrobenius_naturality ..))

end AlgebraicGeometry.Scheme


namespace CategoryTheory.IsPullback

variable {t : X' ⟶ X} {f : X ⟶ S} {f' : X' ⟶ S} {h : (p : Γ(S, ⊤)) = 0}
  (sq : IsPullback t f' f (S.iterateFrobenius p h n))

/-- Relative Frobenius for `X/S`, landing in the twist `X'`. -/
def relFrob : X ⟶ X' :=
  sq.lift (X.iterateFrobenius p (f.natCast_zero p h) n) f
    (Scheme.iterateFrobenius_naturality ..).symm

@[reassoc]
lemma relFrob_fst :
    sq.relFrob ≫ t = X.iterateFrobenius p (f.natCast_zero p h) n :=
  sq.lift_fst ..

@[reassoc]
lemma relFrob_snd : sq.relFrob ≫ f' = f := sq.lift_snd ..

instance : IsIntegralHom sq.relFrob := by
  have : IsIntegralHom t := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsIntegralHom (sq.relFrob ≫ t) := by rw [relFrob_fst]; infer_instance
  exact IsIntegralHom.of_comp _ t


lemma fst_relFrob_apply (x : X) : t (sq.relFrob x) = x := by
  rw [← Scheme.Hom.comp_apply, relFrob_fst]
  rfl

lemma relFrob_fst_apply (x : X') : sq.relFrob (t x) = x :=
  have : UniversallyInjective t := MorphismProperty.of_isPullback sq.flip inferInstance
  t.injective (sq.fst_relFrob_apply _)

instance : Surjective sq.relFrob := ⟨fun x => ⟨_, sq.relFrob_fst_apply x⟩⟩

instance : UniversallyInjective sq.relFrob := by
  apply ((tfae_universallyInjective _).out 1 2).mpr
  intro K _ x y e
  change x ≫ sq.relFrob = y ≫ sq.relFrob at e
  have : UniversallyInjective (sq.relFrob ≫ t) := by rw [relFrob_fst]; infer_instance
  have hi := ((tfae_universallyInjective (sq.relFrob ≫ t)).out 1 2).mp this
  exact hi K (by dsimp; rw [← Category.assoc, e, Category.assoc])

instance [LocallyOfFiniteType f] : IsFinite sq.relFrob := by
  have : LocallyOfFiniteType (sq.relFrob ≫ f') := by rw [relFrob_snd]; infer_instance
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨inferInstance, locallyOfFiniteType_of_comp _ f'⟩

instance [LocallyOfFinitePresentation f] : LocallyOfFinitePresentation sq.relFrob := by
  have : LocallyOfFiniteType f' := MorphismProperty.of_isPullback sq inferInstance
  have : LocallyOfFinitePresentation (sq.relFrob ≫ f') := by rw [relFrob_snd]; infer_instance
  exact locallyOfFinitePresentation_of_comp_ft _ f'


instance [Etale f] : IsIso sq.relFrob := by
  have : Etale f' := MorphismProperty.of_isPullback sq inferInstance
  have : Etale (sq.relFrob ≫ f') := by rw [relFrob_snd]; infer_instance
  have : Etale sq.relFrob := Etale.of_comp _ f'
  exact (isIso_iff_isOpenImmersion_and_surjective _).mpr
    ⟨Etale.open_of_universallyInjective _, inferInstance⟩

end CategoryTheory.IsPullback


namespace AlgebraicGeometry.Scheme.Hom

/-- Étale naturality square. -/
lemma isPullback_iterateFrobenius (f : X ⟶ S) [Etale f]
    (p : ℕ) [Fact p.Prime] (h : (p : Γ(S, ⊤)) = 0) (n : ℕ) :
    IsPullback (X.iterateFrobenius p (f.natCast_zero p h) n) f f
      (S.iterateFrobenius p h n) :=
  let sq := IsPullback.of_hasPullback f (S.iterateFrobenius p h n)
  IsPullback.of_iso_pullback ⟨(iterateFrobenius_naturality ..).symm⟩
    (asIso sq.relFrob) sq.relFrob_fst sq.relFrob_snd

end AlgebraicGeometry.Scheme.Hom


namespace CategoryTheory.IsPullback

variable {t : X' ⟶ X} {f : X ⟶ S} {f' : X' ⟶ S} {h : (p : Γ(S, ⊤)) = 0}
  (sq : IsPullback t f' f (S.iterateFrobenius p h n))
  {Y Y' : Scheme.{0}} {u : Y' ⟶ Y} {a : X ⟶ Y}

section

variable {T : Scheme.{0}} {g : Y ⟶ T} {g' : Y' ⟶ T} {k : (p : Γ(T, ⊤)) = 0}
  (sq' : IsPullback u g' g (T.iterateFrobenius p k n))
  {b : S ⟶ T} (w : a ≫ g = f ≫ b)

/-- Map on Frobenius twists. -/
def twistFr : X' ⟶ Y' :=
  sq'.lift (t ≫ a) (f' ≫ b) (by
    rw [Category.assoc, w, sq.w_assoc, Category.assoc, Scheme.iterateFrobenius_naturality p h k n b])

@[reassoc]
lemma twistFr_fst : sq.twistFr sq' w ≫ u = t ≫ a := sq'.lift_fst ..

@[reassoc]
lemma twistFr_snd : sq.twistFr sq' w ≫ g' = f' ≫ b := sq'.lift_snd ..

@[reassoc]
lemma relFrob_natural :
    sq.relFrob ≫ sq.twistFr sq' w = a ≫ sq'.relFrob := by
  apply sq'.hom_ext
  · rw [Category.assoc, twistFr_fst, relFrob_fst_assoc, Category.assoc, relFrob_fst]
    exact (Scheme.iterateFrobenius_naturality ..).symm
  · rw [Category.assoc, twistFr_snd, relFrob_snd_assoc, Category.assoc, relFrob_snd, w]


lemma twistFr_bc (cart : IsPullback a f g b) :
    IsPullback (sq.twistFr sq' cart.w) f' g' b := by
  refine of_right ?_ (sq.twistFr_snd ..) sq'
  rw [twistFr_fst, Scheme.iterateFrobenius_naturality p h k]
  exact sq.paste_horiz cart

/-- Base change compatibility. -/
lemma relFrob_bc (cart : IsPullback a f g b) :
    IsPullback a sq.relFrob sq'.relFrob (sq.twistFr sq' cart.w) := by
  refine of_bot ?_ (sq.relFrob_natural ..).symm (sq.twistFr_bc sq' cart)
  rw [relFrob_snd, relFrob_snd]
  exact cart

end

variable {g : Y ⟶ S} {g' : Y' ⟶ S}
  (sq' : IsPullback u g' g (S.iterateFrobenius p h n)) (w : a ≫ g = f ≫ 𝟙 S)

lemma twistFr_over : IsPullback t (sq.twistFr sq' w) a u := by
  refine of_bot ?_ (sq.twistFr_fst ..).symm sq'
  rw [twistFr_snd, w, Category.comp_id, Category.comp_id]
  exact sq

/-- Compatibility with étale charts. -/
lemma relFrob_etale [Etale a] :
    IsPullback a sq.relFrob sq'.relFrob (sq.twistFr sq' w) := by
  refine (of_right ?_ (sq.relFrob_natural ..) (sq.twistFr_over ..)).flip
  rw [relFrob_fst, relFrob_fst]
  exact a.isPullback_iterateFrobenius ..

end CategoryTheory.IsPullback
