module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Relative
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Scheme.RankComp
import OAI.RingTheory.Frobenius.AlgebraicIndependence

/-!
# Frobenius for smooth morphisms

Relative Frobenius is finite locally free of rank given by
relative dimension. Similarly for absolute Frobenius over a
perfect field. Proof by étale coordinates, reducing to the absolute
map for affine space over the prime field; use p-bases there.
-/

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace CategoryTheory.IsPullback

variable {S X X' : Scheme.{0}} {p : ℕ} [Fact p.Prime] {n : ℕ}

private structure Good {Y : Scheme.{0}} (f : X ⟶ Y) (d : ℕ) : Prop where
  finite : IsFinite f
  flat : Flat f
  rank : ∀ y, f.finrank y = d


private lemma Good.bc {S' : Scheme.{0}} {t : X' ⟶ X} {f : X ⟶ S}
    {f' : X' ⟶ S'} {g : S' ⟶ S} {d} (h : Good f d) (sq : IsPullback t f' f g) : Good f' d := by
  have := h.finite
  have := h.flat
  exact ⟨MorphismProperty.of_isPullback sq h.finite,
    MorphismProperty.of_isPullback sq h.flat,
    fun x => (Scheme.Hom.finrank_of_isPullback _ _ _ _ sq x).trans (h.rank _)⟩

private lemma Good.iterate {h : (p : Γ(X, ⊤)) = 0} {d}
    (h₁ : Good (X.frobenius p h) d) (n : ℕ) :
    Good (X.iterateFrobenius p h n) (d ^ n) := by
  induction n with
  | zero =>
    rw [Scheme.iterateFrobenius_zero, pow_zero]
    exact ⟨inferInstance, inferInstance,
      congrFun (Scheme.Hom.finrank_eq_one_of_isIso _)⟩
  | succ n ih =>
    unfold Scheme.frobenius at h₁
    have := h₁.finite
    have := h₁.flat
    have := ih.finite
    have := ih.flat
    rw [Scheme.iterateFrobenius_add, pow_succ']
    refine ⟨inferInstance, inferInstance, fun x => ?_⟩
    rw [Scheme.Hom.finrank_comp _ _ x (fun y _ => ih.rank y), h₁.rank]


private lemma good_map {A B ι : Type} [CommRing A] [Nontrivial A] [CommRing B] [Fintype ι]
    (f : A →+* B) (v : ι → B) (h : Function.Bijective (fun c : ι → A => ∑ i, f (c i) * v i)) :
    Good (Sp.map f) (Nat.card ι) := by
  let := f.toAlgebra
  have he : ⇑(Fintype.linearCombination A v) = (fun c => ∑ i, f (c i) * v i) := by
    funext c; exact Fintype.linearCombination_apply ..
  let e := LinearEquiv.ofBijective _ (he.symm ▸ h : Function.Bijective (Fintype.linearCombination A v))
  have := Module.Finite.equiv e
  have := Module.Flat.of_linearEquiv e.symm
  change Good (Spec.map (CommRingCat.ofHom (algebraMap A B))) _
  refine ⟨(IsFinite.SpecMap_iff _).mpr ?_, Flat.SpecMap_iff.mpr ?_, fun x => ?_⟩
  · exact (RingHom.finite_algebraMap).mpr inferInstance
  · exact (RingHom.flat_algebraMap_iff).mpr inferInstance
  change PrimeSpectrum A at x
  rw [Scheme.Hom.finrank_SpecMap_algebraMap A B x, ← Module.rankAtStalk_eq_of_equiv e,
    Module.rankAtStalk_pi]
  simp only [Module.rankAtStalk_self]
  simp [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]


private lemma good_pbasis {R ι : Type} [CommRing R] [Nontrivial R] [CharP R p] [Finite ι]
    (h : (p : Γ(Sp R, ⊤)) = 0) (v : ι → R) (hv : OAI.RingTheory.Frobenius.IsPBasis p v) :
    Good ((Sp R).frobenius p h) (p ^ Nat.card ι) := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [Scheme.frobenius_Sp, show p ^ Nat.card ι = Nat.card (ι → Fin p) from by
    rw [Nat.card_fun, Nat.card_fin]]
  apply good_map _ (OAI.RingTheory.Frobenius.pMonomial v)
  have he : OAI.RingTheory.Frobenius.pSum p v =
      (fun c => ∑ i, frobenius R p (c i) * OAI.RingTheory.Frobenius.pMonomial v i) :=
    funext (OAI.RingTheory.Frobenius.pSum_eq p v)
  rw [← he]; exact hv


private lemma good_affine_abs {ι : Type} [Finite ι]
    (h : (p : Γ(𝔸(ι; Sp (ZMod p)), ⊤)) = 0) :
    Good ((𝔸(ι; Sp (ZMod p))).iterateFrobenius p h n) ((p^n) ^ Nat.card ι) := by
  let e : 𝔸(ι; Sp (ZMod p)) ≅ Sp (MvPolynomial ι (ZMod p)) := AffineSpace.SpecIso ι _
  have : PerfectRing (ZMod p) p := ⟨by
    change Function.Bijective (frobenius (ZMod p) p)
    rw [Subsingleton.elim (frobenius (ZMod p) p) (.id _)]
    exact Function.bijective_id⟩
  rw [pow_right_comm]
  exact ((good_pbasis (e.inv.natCast_zero p h) _
    (OAI.RingTheory.Frobenius.isPBasis_mvPolynomial_X p (ZMod p) ι)).iterate n).bc
      (e.hom.isPullback_iterateFrobenius p _ n).flip


private lemma good_affine_rel {ι : Type} [Finite ι] {t : X' ⟶ 𝔸(ι; S)} {f' : X' ⟶ S}
    {h : (p : Γ(S, ⊤)) = 0} (sq : IsPullback t f' (𝔸(ι; S) ↘ S) (S.iterateFrobenius p h n)) :
    Good sq.relFrob ((p^n) ^ Nat.card ι) := by
  have hd : ringChar Γ(S, ⊤) ∣ p := (CharP.cast_eq_zero_iff _ _ _).mp h
  let a : S ⟶ Sp (ZMod p) := S.toSpecΓ ≫ Sp.map (ZMod.castHom hd Γ(S, ⊤))
  have k := Scheme.natCast_zero_Sp p (CharP.cast_eq_zero (ZMod p) p)
  let g := (𝔸(ι; Sp (ZMod p)) ↘ Sp (ZMod p))
  have base : IsPullback (𝟙 _) g g ((Sp (ZMod p)).iterateFrobenius p k n) := by
    rw [Scheme.iterateFrobenius_Sp, Subsingleton.elim (iterateFrobenius (ZMod p) p n) (.id _),
      Sp.map_id]
    exact of_horiz_isIso ⟨by simp⟩
  refine Good.bc ?_ (sq.relFrob_bc base (AffineSpace.isPullback_map a))
  rw [← Category.comp_id base.relFrob, base.relFrob_fst]
  exact good_affine_abs _


variable {t : X' ⟶ X} {f : X ⟶ S} {f' : X' ⟶ S} {h : (p : Γ(S, ⊤)) = 0}
  (sq : IsPullback t f' f (S.iterateFrobenius p h n))

private lemma local_good [Smooth f] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ (Y : Scheme.{0}) (r : U.toScheme ⟶ Y) (b : Y ⟶ X'),
      IsPullback U.ι r sq.relFrob b ∧ IsOpenImmersion b ∧ Good r ((p^n) ^ f.rdim x) := by
  obtain ⟨U, hxU, a, _, ha⟩ := (f.smoothAt x).exists_affineSpace
  let ι := ULift.{0} (Fin (f.rdim x))
  let sqA := of_hasPullback (𝔸(ι; S) ↘ S) (S.iterateFrobenius p h n)
  let sqU := of_hasPullback (U.ι ≫ f) (S.iterateFrobenius p h n)
  let w : U.ι ≫ f = (U.ι ≫ f) ≫ 𝟙 S := (Category.comp_id _).symm
  refine ⟨U, hxU, _, _, _, sqU.relFrob_etale sq w, ?_, ?_⟩
  · exact MorphismProperty.of_isPullback (sqU.twistFr_over sq w) inferInstance
  · have hg := good_affine_rel sqA
    rw [show Nat.card ι = f.rdim x by simp [ι]] at hg
    exact hg.bc (sqU.relFrob_etale sqA (ha.trans w))


public instance [Smooth f] : Flat sq.relFrob := by
  have hloc (x : X) : ∃ U : X.Opens, x ∈ U ∧ Flat (U.ι ≫ sq.relFrob) := by
    obtain ⟨U, hx, Y, r, b, cart, _, hg⟩ := sq.local_good x
    have := hg.flat
    refine ⟨U, hx, ?_⟩
    rw [cart.w]
    infer_instance
  choose U hx hU using hloc
  have : IsZariskiLocalAtSource @Flat.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  exact IsZariskiLocalAtSource.of_iSup_eq_top U
    (top_unique fun x _ => (le_iSup U x) (hx x)) hU

/-- Rank of relative Frobenius. -/
public lemma relFrob_finrank [Smooth f] (y : X') :
    sq.relFrob.finrank y = (p^n) ^ f.rdim (t y) := by
  obtain ⟨U, hx, Y, r, b, cart, _, hg⟩ := sq.local_good (t y)
  let x : U.toScheme := ⟨t y, hx⟩
  have hy : b (r x) = y := by
    rw [← Scheme.Hom.comp_apply, ← cart.w, Scheme.Hom.comp_apply]
    exact sq.relFrob_fst_apply y
  have e := Scheme.Hom.finrank_of_isPullback _ _ _ _ cart (r x)
  rw [hg.rank, hy] at e
  exact e.symm

end CategoryTheory.IsPullback


namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type} [Field k] [PerfectField k] {X : Scheme.{0}}
  (f : X ⟶ Sp k) (p : ℕ) [Fact p.Prime] [CharP k p]
  (h : (p : Γ(X, ⊤)) = 0) (n : ℕ)

local notation "Φ" => Scheme.iterateFrobenius (Sp k) p
  (Scheme.natCast_zero_Sp p (CharP.cast_eq_zero k p)) n

private lemma abs_as_rel :
    ∃ (f' : X ⟶ Sp k) (sq : IsPullback (𝟙 X) f' f Φ),
      X.iterateFrobenius p h n = sq.relFrob := by
  have : IsIso Φ := by
    rw [Scheme.iterateFrobenius_Sp]
    have : PerfectRing k p := PerfectField.toPerfectRing p
    have : IsIso (CommRingCat.ofHom (_root_.iterateFrobenius k p n)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (iterateFrobeniusEquiv k p n).bijective
    unfold Sp.map
    infer_instance
  have sq : IsPullback (𝟙 X) (f ≫ inv Φ) f Φ :=
    .of_horiz_isIso ⟨by simp⟩
  exact ⟨_, sq, sq.relFrob_fst.symm.trans (Category.comp_id _)⟩


public lemma iterateFrobenius_finite [LocallyOfFiniteType f] :
    IsFinite (X.iterateFrobenius p h n) := by
  obtain ⟨_, _, e⟩ := f.abs_as_rel p h n
  rw [e]
  infer_instance

public lemma iterateFrobenius_flat [Smooth f] :
    Flat (X.iterateFrobenius p h n) := by
  obtain ⟨_, _, e⟩ := f.abs_as_rel p h n
  rw [e]
  infer_instance

public lemma iterateFrobenius_finrank [Smooth f] (x : X) :
    (X.iterateFrobenius p h n).finrank x = (p^n) ^ f.rdim x := by
  obtain ⟨_, sq, e⟩ := f.abs_as_rel p h n
  rw [e]
  exact sq.relFrob_finrank x

end AlgebraicGeometry.Scheme.Hom
