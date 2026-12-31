module

public import OAI.NumberTheory.Langlands.AG.Fibers
public import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
public import OAI.NumberTheory.Langlands.AG.Fiber
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.T0
import OAI.NumberTheory.Langlands.Dimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Dimension and field extension

For schemes locally of finite expansion, after any field
extension the dimension of the closure of a point equals
that of any generic lift; it bounds that of any lift. The
proof reduces to affine space via Noether normalization.
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {K L A B : CommAlgCat.{0} k}

lemma fibersPureDim_mono (f : X ⟶ Y) [Mono f] : FibersPureDim f 0 := by
  intro K hK T u g v sq
  let := hK.toField
  have := sq.mono_snd_of_mono
  have : Subsingleton T.Pt := ((ptSpec K).injective.comp (injective_ptMap g)).subsingleton
  exact pureDim_zero

open AffSpace

namespace AffSpace

private lemma pureDim_poly (ι : Type) [Finite ι] (hK : IsField K) :
    PureDim (Spec (Poly K ι)) (Nat.card ι) := by
  let := hK.toField
  intro x hx
  have e : ptSpec _ x = ⊥ := le_bot_iff.mp (by
    change ptSpecOrder _ x ≤ ⊥
    rw [← (ptSpecOrder (Poly K ι)).le_symm_apply]
    exact hx (by rw [OrderIso.symm_apply_le]; exact bot_le))
  rw [dimCl_spec, e, ← WithBot.coe_eq_coe, Order.coheight_bot_eq_krullDim]
  change ringKrullDim (MvPolynomial ι K) = _
  simp

lemma pureDim (ι : Type) [Finite ι] (hK : IsField K) :
    PureDim (AffSpace (Spec K) ι) (Nat.card ι) :=
  (pureDim_poly ι hK).of_homeo (ptHomeo (asIso (ofSpec K ι)))

lemma fibersPureDim_π (X : Space k) (ι : Type) [Finite ι] :
    FibersPureDim (π X ι) (Nat.card ι) :=
  fun _ hK _ _ _ y sq => (pureDim ι hK).of_homeo
    (ptHomeo (IsPullback.isoIsPullback _ _ (isPullback y ι) sq))

end AffSpace

lemma flat_from_field (φ : A ⟶ B) (h : IsField A) : Flat (Spec.map φ) := by
  let := h.toField
  let := φ.hom.toRingHom.toAlgebra
  exact locally_spec.mpr (inferInstance : Module.Flat A B)

private lemma flat_into_field [IsDomain A] (φ : A ⟶ B) (h : IsField B)
    (hi : Function.Injective φ.hom.toRingHom) : Flat (Spec.map φ) := by
  let := h.toField
  let ψ := IsFractionRing.lift (K := FractionRing A) hi
  have e : ψ.comp (algebraMap A (FractionRing A)) = φ.hom.toRingHom :=
    RingHom.ext (IsFractionRing.lift_algebraMap hi)
  apply locally_spec.mpr
  rw [RingProperty.holds, ← e]
  let := ψ.toAlgebra
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
    (inferInstance : Module.Flat (FractionRing A) B)

/-- Geometric Noether normalization of the closure in an affine chart. -/
private lemma normalize {f : X ⟶ Spec K} (hK : IsField K)
    (hf : LocallyFiniteExpansion f) (x : X.Pt) :
    ∃ (n : ℕ) (U : Space k) (i : U ⟶ X) (p : U ⟶ Spec (Poly K (Fin n)))
      (E : CommAlgCat.{0} k) (j : Spec E ⟶ U) (t : (Spec E).Pt),
      i ≫ f = p ≫ Spec.map (polyMap ..) ∧
      Mono i ∧ LocallyFiniteExpansion i ∧ IntegralMap p ∧
      IsField E ∧ Flat (j ≫ p) ∧ ptMap (j ≫ i) t = x := by
  have := hf.representable.scheme
  obtain ⟨A, s, hs, y, rfl⟩ := IsScheme.exists_chart x
  let B := CommAlgCat.of k (A ⧸ y.asIdeal)
  let a : K ⟶ A := f.app s
  let q : A ⟶ B := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k y.asIdeal)
  have hq : ClosedImm (Spec.map q) := (closedImm_spec q).mpr Ideal.Quotient.mk_surjective
  let := hK.toField
  let := (a ≫ q).hom.toRingHom.toAlgebra
  have : IsScalarTower k K B := .of_algebraMap_eq fun r => ((a ≫ q).hom.commutes r).symm
  have hb : Algebra.FiniteExpansion K B :=
    (RingHom.FiniteType.of_surjective q.hom.toRingHom
      Ideal.Quotient.mk_surjective).finiteExpansion.comp (hf.onCharts s hs)
  obtain ⟨n, p, hp, hp'⟩ := hb.normalization
  let b : Poly K (Fin n) ⟶ B := CommAlgCat.ofHom (p.restrictScalars k)
  have hpq : polyMap K _ ≫ b = a ≫ q := by ext; exact p.commutes _
  let j := toResidue (⊥ : PrimeSpectrum B)
  have hj : Function.Injective j := by
    change Function.Injective j.hom
    rw [RingHom.injective_iff_ker_eq_bot]
    exact Ideal.ker_algebraMap_residueField _
  have := hq.mono
  have := hs.mono
  refine ⟨n, Spec B, Spec.map q ≫ ofPoint s, Spec.map b, _, Spec.map j,
    (ptSpec _).symm ⊥, ?_, inferInstance, ?_, (integralMap_spec b).mpr hp', Field.toIsField _,
    flat_into_field (b ≫ j) (Field.toIsField _) (hj.comp hp), ?_⟩
  · rw [Category.assoc, ofPoint_comp]
    change _ = Spec.map (polyMap _ _ ≫ b)
    rw [hpq]
    rfl
  · exact hq.finiteMap.integralMap.locallyFiniteExpansion.comp (hs.locally _)
  · rw [ptMap_comp, ptMap_comp, ptMap_ofPoint, ptSpec_ptMap, ptSpec_ptMap,
      (ptSpec _).apply_symm_apply, primeMap_toResidue]
    exact congrArg _ (PrimeSpectrum.ext Ideal.mk_ker)

/-- Generic in the set-theoretic fiber of a map. -/
@[expose] def MinOver {X Y : Space k} (a : Y ⟶ X) (y : Y.Pt) : Prop :=
  ∀ z, z ≤ y → ptMap a z = ptMap a y → z = y

namespace LocallyFiniteExpansion

variable {f : X ⟶ Spec K} {g : Y ⟶ Spec L} {a : Y ⟶ X} {b : Spec L ⟶ Spec K}

/-- Dimension after field extension. -/
lemma extension (hf : LocallyFiniteExpansion f)
    (hK : IsField K) (hL : IsField L)
    (sq : IsPullback a g f b) (y : Y.Pt) :
    dimCl y ≤ dimCl (ptMap a y) ∧
    (MinOver a y → dimCl y = dimCl (ptMap a y)) := by
  obtain ⟨n, U, i, p, E, j, t, e, _, hi, hp, hE, hj, ht⟩ := normalize hK hf (ptMap a y)
  let := hE.toField
  have : Subsingleton (Spec E).Pt := (ptSpec E).injective.subsingleton
  have hLK (F : CommAlgCat.{0} k) :
      LocallyFiniteExpansion (π (Spec F) (Fin n)) :=
    (smooth_π ..).locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion
  -- Downstairs dimension via normalization.
  have hx : dimCl (ptMap a y) = Nat.card (Fin n) := by
    have hu : LocallyFiniteExpansion (Spec.map (polyMap K (Fin n))) :=
      ofSpec_π (A := K) (ι := Fin n) ▸ (BaseStable.of_iso LocallyFiniteExpansion (ofSpec K _)).comp (hLK K)
    rw [← ht, ptMap_comp, (fibersPureDim_mono i).dimCl_spec hi hf hK,
      ← hp.fibersPureDim.dimCl_spec hp.locallyFiniteExpansion hu hK, ← ptMap_comp]
    exact pureDim_poly _ hK _ (hj.isMin (fun _ _ => le_of_eq (Subsingleton.elim ..)))
  -- Base change diagram.
  let V := pb i a
  let i' : V ⟶ Y := pb.snd _ _
  let u : V ⟶ U := pb.fst _ _
  have si : IsPullback u i' i a := pb.isPullback ..
  have := si.mono_snd_of_mono
  have s := AffSpace.isPullback_spec b (Fin n)
  have tall := si.paste_vert sq
  rw [e] at tall
  obtain ⟨p', hp₁, hp₂⟩ := s.exists_lift (u ≫ p) (i' ≫ g) (by rw [Category.assoc, tall.w])
  have sp := IsPullback.of_bot (h₁₁ := u) (v₁₁ := p') (by rw [hp₂]; exact tall) hp₁.symm s
  let j' := pb.snd j u
  have sj := pb.isPullback j u
  obtain ⟨z, _, hz⟩ := (sj.paste_vert si).exists_pt t y ht
  -- Upstairs dimension and upper bound.
  let w := ptMap (j' ≫ p') z
  have hy : dimCl y = dimCl w := by
    rw [← hz, ptMap_comp, (fibersPureDim_mono i').dimCl_spec (hi.base si) (hf.base sq) hL,
      ← (IntegralMap.fibersPureDim (hp.base sp)).dimCl_spec (hp.locallyFiniteExpansion.base sp)
        (hLK L) hL]
    exact (congrArg dimCl (ptMap_comp ..)).symm
  rw [hy, hx]
  have pure := AffSpace.pureDim (Fin n) hL
  constructor
  · obtain ⟨w', hm, h⟩ := pt_exists_isMin_scheme w
    exact (dimCl_le h).trans_eq (pure w' hm)
  -- Minimal over a maps to the generic of affine space, by flatness
  -- of the field witness.
  intro hm
  apply pure
  intro w' h
  obtain ⟨z', hz', rfl⟩ := Flat.goingDown (hj.base (sj.paste_vert sp)) h
  have ee : ptMap (j' ≫ i') z' = y := by
    apply hm
    · exact (ptMap_mono _ hz').trans_eq hz
    · rw [← ptMap_comp, ← (sj.paste_vert si).w, ptMap_comp, Subsingleton.elim (ptMap _ z') t, ht]
  have ez : ptMap j' z' = ptMap j' z :=
    injective_ptMap i' ((ptMap_comp ..).symm.trans ((ee.trans hz.symm).trans (ptMap_comp ..)))
  rw [show w = ptMap (j' ≫ p') z from rfl, ptMap_comp, ptMap_comp, ez]

private lemma surj (hK : IsField K) (hL : IsField L)
    (sq : IsPullback a g f b) : Function.Surjective (ptMap a) := by
  let := hK.toField
  let := hL.toField
  have : Subsingleton (Spec K).Pt := (ptSpec K).injective.subsingleton
  intro x
  obtain ⟨y, hy, _⟩ := sq.exists_pt x ((ptSpec L).symm ⊥) (Subsingleton.elim ..)
  exact ⟨y, hy⟩

lemma extension_dimSet (hf : LocallyFiniteExpansion f)
    (hK : IsField K) (hL : IsField L)
    (sq : IsPullback a g f b) (s : Set X.Pt) :
    dimSet (ptMap a ⁻¹' s) = dimSet s := by
  refine le_antisymm (dimSet_le_iff.mpr fun y hy =>
    (WithBot.coe_le_coe.mpr (hf.extension hK hL sq y).1).trans (dimCl_le_dimSet hy))
    (dimSet_le_iff.mpr ?_)
  intro x hx
  have := hf.representable.scheme
  have := hf.representable sq
  obtain ⟨y, hy⟩ := surj hK hL sq x
  obtain ⟨z, _⟩ := fiber.exists_pt a x y hy
  obtain ⟨w, hw, _⟩ := pt_exists_isMin_scheme z
  have hm : MinOver a (ptMap (fiber.ι a x) w) := by
    intro v hv hv'
    obtain ⟨v, rfl⟩ := fiber.exists_pt a x v (hv'.trans (fiber.maps ..))
    exact (Specializes.antisymm hv (ptMap_mono _
      (hw ((fiber.embedding _ _).isInducing.specializes_iff.mp hv)))).eq
  have e := (hf.extension hK hL sq _).2 hm
  rw [fiber.maps] at e
  rw [← e]
  exact dimCl_le_dimSet (by rwa [Set.mem_preimage, fiber.maps])

lemma extension_pure (hf : LocallyFiniteExpansion f)
    (hK : IsField K) (hL : IsField L)
    (sq : IsPullback a g f b) (d : ℕ) :
    PureDim Y d ↔ PureDim X d := by
  have := hf.representable.scheme
  have := hf.representable sq
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  have ha : Flat a := (flat_from_field φ hK).base sq.flip
  have hc (y : Y.Pt) (hy : IsMin y) : dimCl y = dimCl (ptMap a y) :=
    (hf.extension hK hL sq y).2 fun _ h _ => (Specializes.antisymm h (hy h)).eq
  refine ⟨fun h x hx => ?_, fun h y hy => (hc y hy).trans (h _ (ha.isMin hy))⟩
  obtain ⟨y, rfl⟩ := surj hK hL sq x
  obtain ⟨z, hz, hle⟩ := pt_exists_isMin_scheme y
  have hh := ptMap_mono a hle
  rw [← (Specializes.antisymm hh (hx hh)).eq, ← hc z hz]
  exact h z hz

end LocallyFiniteExpansion

lemma fibersPureDim_spec_iff {f : X ⟶ Spec K}
    (hf : LocallyFiniteExpansion f) (hK : IsField K) (d : ℕ) :
    FibersPureDim f d ↔ PureDim X d :=
  ⟨fun h => h hK .of_id_fst, fun h _ hL _ _ _ _ sq =>
    (hf.extension_pure hK hL sq d).mpr h⟩

variable {d : ℕ}

lemma FibersPureDim.of_cover {f : X ⟶ Y} (hf : LocallyFiniteExpansion f)
    (h : ∀ y : Y.Pt, ∃ (Y' : Space k) (j : Y' ⟶ Y), FibersPureDim (pb.snd f j) d ∧
      y ∈ Set.range (ptMap j)) :
    FibersPureDim f d := by
  intro K hK T a p t sq
  let := hK.toField
  obtain ⟨Y', j, hj, y', hy⟩ := h (ptMap t ((ptSpec K).symm ⊥))
  obtain ⟨z, _⟩ := (pb.isPullback j t).exists_pt y' _ hy
  suffices ∀ _ : (pb j t).Pt, PureDim T d from this z
  intro w
  induction w using Pt.inductionField with
  | @point L _ _ x =>
    let a' := ofPoint x ≫ pb.snd j t
    let b := ofPoint x ≫ pb.fst j t
    have e : a' ≫ t = b ≫ j := by
      simp only [a', b, Category.assoc, (pb.isPullback j t).w]
    have s := pb.isPullback p a'
    apply (LocallyFiniteExpansion.extension_pure (hf.base sq) hK (Field.toIsField L) s d).mp
    have s' := s.paste_horiz sq
    rw [e] at s'
    let i : _ ⟶ pb f j := pb.lift (pb.fst p a' ≫ a) (pb.snd p a' ≫ b) ((s'.w).trans (Category.assoc _ b j).symm)
    apply hj (Field.toIsField L) (u := i) (p := pb.snd p a') (q := b)
    exact .of_right (by exact s') rfl (pb.isPullback f j)


lemma FibersPureDim.of_fiber [IsScheme Y] {f : X ⟶ Y} (hf : LocallyFiniteExpansion f)
    (h : ∀ y, PureDim (AG.fiber f y) d) :
    FibersPureDim f d :=
  of_cover hf fun y => ⟨_, ofResidue y,
    (fibersPureDim_spec_iff (hf.pb_snd _) (Field.toIsField _) _).mpr (h y),
    (ptSpec _).symm ⊥, ptMap_ofResidue ..⟩

lemma fibersPureDim_toPt_iff {k : Type} [Field k] {X : Space k}
    (hf : LocallyFiniteExpansion (toPt X)) (d : ℕ) :
    FibersPureDim (toPt X) d ↔ PureDim X d := by
  have s : IsPullback (𝟙 X) (toPt X ≫ (ptIso k).hom) (toPt X) (ptIso k).inv :=
    .of_horiz_isIso ⟨rfl⟩
  refine ⟨fun h => h (Field.toIsField k) s, fun h => ?_⟩
  have h' := (fibersPureDim_spec_iff (hf.base s) (Field.toIsField k) d).mpr h
  exact h'.base (i := 𝟙 X) (j := (ptIso k).hom) (.of_horiz_isIso ⟨rfl⟩)

end OAI.NumberTheory.Langlands.AG
