module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest

/-!
# Algebraic triviality
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange

lemma algTrivial_iff {p : X.X.Pic} :
    AlgTrivial X p ↔
    ∃ (Y : SchFT k) (_ : ConnectedSpace Y.X) (L : Lines X (over Y)) (s t : star k ⟶ Y),
      atRat s L = p ∧ atRat t L = 0 := by
  simp only [atRat, fiber_slice]
  rfl

lemma AlgTrivial.pull {p : X.X.Pic} (hp : AlgTrivial X p) (f : Y ⟶ X) :
    AlgTrivial Y (f.hom.picMap p) := by
  obtain ⟨S, hS, L, s, t, hs, ht⟩ := algTrivial_iff.mp hp
  have hf : (SFT.Cart.id Y).Comm (.id X) f f := by simp [SFT.Cart.Comm]
  exact algTrivial_iff.mpr ⟨S, hS, restrictLine f L, s, t,
    by rw [atRat, fiber_restrict hf, hs],
    by rw [atRat, fiber_restrict hf, ht, map_zero]⟩

lemma algTrivial_zero : AlgTrivial X 0 :=
  algTrivial_iff.mpr ⟨star k, inferInstanceAs (ConnectedSpace (Sp k)), 0,
    𝟙 _, 𝟙 _, map_zero _, map_zero _⟩

lemma AlgTrivial.neg {p : X.X.Pic} (hp : AlgTrivial X p) : AlgTrivial X (-p) := by
  obtain ⟨S, hS, L, s, t, hs, ht⟩ := algTrivial_iff.mp hp
  exact algTrivial_iff.mpr ⟨S, hS, -L, s, t, by rw [map_neg, hs], by rw [map_neg, ht, neg_zero]⟩

lemma atRat_specialize {W : SchFT k} (y : star k ⟶ Y) (f : Y ⟶ W) (L : Lines X (over W)) :
    atRat y (specializeLine X (toOver f) L) = atRat (y ≫ f) L :=
  fiber_specialize _ _ _ _

lemma AlgTrivial.add [IsAlgClosed k] {p q : X.X.Pic} (hp : AlgTrivial X p)
    (hq : AlgTrivial X q) : AlgTrivial X (p + q) := by
  obtain ⟨S, hS, L, s, t, hs, ht⟩ := algTrivial_iff.mp hp
  obtain ⟨W, hW, M, u, v, hu, hv⟩ := algTrivial_iff.mp hq
  have : GeometricallyConnected W.π := W.π.geometricallyConnected_iff_of_algClosed.mpr hW
  have hc : ConnectedSpace (S.prod W).X := inferInstanceAs (ConnectedSpace ↥(pullback S.π W.π : Scheme))
  refine algTrivial_iff.mpr ⟨_, hc,
    specializeLine X (toOver (SFT.fst ..)) L + specializeLine X (toOver (SFT.snd ..)) M,
    SFT.pair s u, SFT.pair t v, ?_, ?_⟩
  · simp only [map_add, SFT.pair_fst, SFT.pair_snd, atRat_specialize, hs, hu]
  · simp only [map_add, SFT.pair_fst, SFT.pair_snd, atRat_specialize, ht, hv, add_zero]

lemma algTrivial_fiber_of_fiber (c : SFT.Cart i X' X)
    {W : SchFT K} (d : SFT.Cart i W X) {t : Over.mk i ⟶ T} {L : Lines X T}
    (h : AlgTrivial X' (fiber c t L)) : AlgTrivial W (fiber d t L) := by
  rw [← picMap_fiber c d (d.iso_hom c) t t (by simp)]
  exact h.pull _

lemma Neutral.alg [IsAlgClosed K] {L : Lines X T} (h : Neutral X L)
    (c : SFT.Cart i X' X) (t : Over.mk i ⟶ T) :
    AlgTrivial X' (fiber c t L) :=
  algTrivial_fiber_of_fiber (X.cart i) c (h i t)

lemma Neutral.specialize {L : Lines X U} (h : Neutral X L) (f : T ⟶ U) :
    Neutral X (specializeLine X f L) := by
  intro K _ _ i t
  rw [specializeLine_specializeLine]
  exact h i _

lemma Neutral.restrict {L : Lines X T} (h : Neutral X L) (f : Y ⟶ X) :
    Neutral Y (restrictLine f L) := by
  intro K _ _ i t
  rw [← fiber_cart, fiber_restrict (SFT.comm_baseChange f i)]
  exact (h.alg _ _).pull _

lemma neutral_zero (X : SchFT k) (T : Over (Sp k)) : Neutral X (0 : Lines X T) := by
  intro K _ _ i t
  rw [map_zero]
  exact algTrivial_zero

lemma Neutral.neg {L : Lines X T} (h : Neutral X L) : Neutral X (-L) := by
  intro K _ _ i t
  rw [map_neg]
  exact (h i t).neg

lemma Neutral.add {L M : Lines X T} (h : Neutral X L) (h' : Neutral X M) :
    Neutral X (L + M) := by
  intro K _ _ i t
  rw [map_add]
  exact (h i t).add (h' i t)

lemma neutral_normalize (x : star k ⟶ X) (L : Lines X T) :
    Neutral X (normalize x L) ↔ Neutral X L := by
  simp only [Neutral, ← fiber_cart, fiber_normalize]

private lemma unpromote_aux {F : Type} [Field F] [IsAlgClosed F]
    (c : SFT.Cart i X' X) {L : Lines X (down i T')} (h : Neutral X' (promote c T' L))
    (j : Sp F ⟶ Sp k) (a : Sp F ⟶ Sp K) (e : a ≫ i = j)
    (t : Over.mk j ⟶ down i T') (ht : t.left ≫ T'.hom = a) :
    AlgTrivial (X.baseChange j) (specializeLine X t L) := by
  subst j
  apply algTrivial_fiber_of_fiber ((X'.cart a).comp c) (X.cart _)
  exact fiber_promote c (X'.cart a) (Over.homMk _ ht) L ▸ h a (Over.homMk _ ht)

lemma neutral_promote (c : SFT.Cart i X' X) (L : Lines X (down i T')) :
    Neutral X' (promote c T' L) ↔ Neutral X L := by
  constructor
  · intro h F _ _ j t
    exact unpromote_aux c h _ _ ((Category.assoc ..).trans (Over.w t)) t rfl
  · intro h F _ _ a t
    rw [← fiber_cart, fiber_promote]
    exact h.alg _ _

lemma Neutral.baseLine {L : Lines X (over Y)} (h : Neutral X L)
    (c : SFT.Cart i X' X) (d : SFT.Cart i Y' Y) : Neutral X' (baseLine c d L) := by
  rw [baseLine_eq, neutral_promote]
  exact h.specialize _

/-- Families on geometrically connected varieties passing through zero are neutral. -/
lemma neutral_of_conn [GeometricallyConnected Y.π]
    {y : star k ⟶ Y} {L : Lines X (over Y)} (h : atRat y L = 0) : Neutral X L := by
  intro K _ _ i t
  obtain ⟨s, hs⟩ := exists_atRat_baseLine (X.cart i) (Y.cart i) t L
  obtain ⟨u, hu⟩ := exists_atRat_baseLine_rat (X.cart i) (Y.cart i) y L
  rw [h, map_zero] at hu
  exact algTrivial_iff.mpr ⟨Y.baseChange i,
    GeometricallyConnected.geometrically_connectedSpace i _ _ (Y.cart i).pb,
    _, s, u, hs, hu⟩

lemma AlgTrivial.base [IsAlgClosed k] {p : X.X.Pic} (hp : AlgTrivial X p)
    (c : SFT.Cart i X' X) : AlgTrivial X' (c.hom.picMap p) := by
  obtain ⟨S, hS, L, s, t, hs, ht⟩ := algTrivial_iff.mp hp
  have : GeometricallyConnected S.π := S.π.geometricallyConnected_iff_of_algClosed.mpr hS
  obtain ⟨a, ha⟩ := exists_atRat_baseLine_rat c (S.cart i) s L
  obtain ⟨b, hb⟩ := exists_atRat_baseLine_rat c (S.cart i) t L
  rw [hs] at ha
  rw [ht, map_zero] at hb
  exact algTrivial_iff.mpr ⟨S.baseChange i,
    GeometricallyConnected.geometrically_connectedSpace i _ _ (S.cart i).pb,
    _, a, b, ha, hb⟩

lemma neutral_field_iff [IsAlgClosed K] (c : SFT.Cart i X' X)
    (L : Lines X (Over.mk i)) : Neutral X L ↔ AlgTrivial X' (fiberEquiv c L) := by
  rw [← fiber_id]
  refine ⟨fun h => h.alg .., ?_⟩
  intro h F _ _ j t
  let b := X'.cart t.left
  let d := (b.comp c).cast (Over.w t)
  rw [← fiber_cart]
  apply algTrivial_fiber_of_fiber d
  rw [← picMap_fiber c d (a := b.hom) rfl (𝟙 _) _ b.over]
  exact h.base b

/-- The group valued subfunctor we represent. -/
def picZero (X : SchFT k) (x : star k ⟶ X) (T : Over (Sp k)) :
    AddSubgroup (Lines X T) where
  carrier := {L | Neutral X L ∧ Based X x L}
  add_mem' h j := ⟨Neutral.add h.1 j.1, (atBase x).ker.add_mem h.2 j.2⟩
  neg_mem' h := ⟨Neutral.neg h.1, (atBase x).ker.neg_mem h.2⟩
  zero_mem' := ⟨neutral_zero _ _, map_zero _⟩

lemma mem_picZero {L : Lines X T} : L ∈ picZero X x T ↔ Neutral X L ∧ Based X x L := .rfl

def specializeZero (X : SchFT k) (x : star k ⟶ X) (f : T ⟶ U) :
    picZero X x U →+ picZero X x T :=
  ((specializeLine X f).comp (picZero X x U).subtype).codRestrict _
    fun L => ⟨Neutral.specialize L.property.1 f, L.property.2.specialize f⟩

@[simp] lemma coe_specializeZero (f : T ⟶ U) (L : picZero X x U) :
    (specializeZero X x f L : Lines X T) = specializeLine X f L := rfl

def promoteZero (c : SFT.Cart i X' X) {x' : star K ⟶ X'}
    (hx : x'.hom ≫ c.hom = i ≫ x.hom) (T' : Over (Sp K)) :
    picZero X x (down i T') ≃+ picZero X' x' T' where
  __ := (promote c T').toEquiv.subtypeEquiv fun _ => (and_congr
    (neutral_promote c _) (based_promote hx _)).symm
  map_add' a b := Subtype.ext (map_add (promote c T') a.val b.val)

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
