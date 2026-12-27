module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair.QuasiIso
import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Maps
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Removing positive tails

For a paired diagram of finite Laurent objects with a contracting
pivot deviation at positive depths, the projection onto the head
is a quasi-isomorphism. Indeed, the pivot on the tail is invertible
by the geometric series.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Category Preadditive SharedCat

open P3.Paired Wide

variable {C : Type*} [Category* C] [Abelian C]

private theorem pow_advances {X : Band C} (d : End X) {a : ℝ}
    (h : ∀ s, a ≤ s → (d : X ⟶ X).Allows s (s + 1))
    (s : ℝ) (hs : a ≤ s) (n : ℕ) :
    ((d ^ n : End X) : X ⟶ X).Allows s (s + n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero, pow_zero]
    exact .id X le_rfl
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, ← add_assoc]
    exact ih.comp (h _ (hs.trans (le_add_of_nonneg_right (by positivity))))

open Band.Hom

private lemma pow_nil {X : Band C} (d : X ⟶ X) {a l : ℝ}
    (h : ∀ s, a ≤ s → d.Allows s (s + 1))
    (a' : d.Allows a a) (l' : d.Allows l l) :
    IsNilpotent (show End (X.B a l) from d.app a' l') := by
  let d' : End X := d
  have e (n : ℕ) :
      let m : X ⟶ X := d' ^ n
      ∃ (x : m.Allows a a) (y : m.Allows l l),
        (show End (X.B a l) from d.app a' l') ^ n = m.app x y := by
    induction n with
    | zero =>
      dsimp only
      rw [pow_zero, pow_zero]
      exact ⟨.id X le_rfl, .id X le_rfl, (app_id_self X _ _).symm⟩
    | succ n ih =>
      dsimp only
      obtain ⟨x,y,v⟩ := ih
      rw [pow_succ', pow_succ', v]
      exact ⟨x.comp a', y.comp l', app_app x y a' l'⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (l - a)
  refine ⟨n, ?_⟩
  obtain ⟨x, y, v⟩ := e n
  rw [v]
  exact (app_eq_zero _ x y).mpr <|
    (pow_advances d' h a le_rfl n).mono le_rfl (by linarith)


private lemma pow_iso {X : Band C} (p : X ⟶ X) {a : ℝ}
    (h : ∀ s, a ≤ s → (𝟙 X - p).Allows s (s + 1))
    (ha : p.Allows a a) (l : ℝ) :
    ∃ e : IP.const.obj (X.B a l) ⟶ IP.const.obj (X.B a l), IsIso e ∧
      p.tailMap ha ≫ X.tailπ a l = X.tailπ a l ≫ e := by
  rcases le_total a l with hl | hl
  · have hd : (𝟙 X - p).Allows l l := (h l hl).mono le_rfl (by linarith)
    have hb : p.Allows l l := by
      simpa using (Allows.id X le_rfl).sub hd
    have hn := pow_nil (𝟙 X - p) h
      ((Allows.id X le_rfl).sub ha) ((Allows.id X le_rfl).sub hb)
    rw [app_sub (.id X le_rfl) (.id X le_rfl) ha hb, app_id_self] at hn
    have hu := hn.isUnit_one_sub
    have : IsIso (p.app ha hb) := by
      apply (isUnit_iff_isIso _).mp
      let z : End (X.B a l) := p.app ha hb
      change IsUnit (1 - (1-z)) at hu
      simpa only [sub_sub_cancel] using hu
    exact ⟨_, inferInstance, p.tailMap_π ha hb⟩
  · have hz := IP.const.map_isZero (X.empty hl)
    exact ⟨𝟙 _, inferInstance, hz.eq_of_tgt _ _⟩


lemma tail_iso {X : Band C} (p : X ⟶ X) {a : ℝ}
    (ha : p.Allows a a)
    (h : ∀ s, a ≤ s → (𝟙 X - p).Allows s (s + 1)) :
    IsIso (p.tailMap ha) := by
  choose e he heq using pow_iso p h ha
  let t (l : ℝ) := X.tailπ a l ≫ inv (e l)
  have hp (l l' : ℝ) (h : l' ≤ l) :
      t l ≫ IP.const.map (X.tr (le_refl _) h) = t l' := by
    have eq :
        e l ≫ IP.const.map (X.tr (le_refl _) h) =
          IP.const.map (X.tr (le_refl _) h) ≫ e l' := by
      rw [← cancel_epi (X.tailπ a l), ← reassoc_of% heq,
        X.tailπ_tr, heq, X.tailπ_tr_assoc]
    unfold t
    rw [← cancel_mono (e l'), assoc, ← eq, assoc, IsIso.inv_hom_id_assoc, X.tailπ_tr,
      assoc, IsIso.inv_hom_id, comp_id]
  refine ⟨X.tailLift t hp, ?_, ?_⟩
  · apply X.tail_ext
    intro l
    rw [assoc, X.tailLift_π]
    unfold t
    rw [reassoc_of% heq, IsIso.hom_inv_id, comp_id, id_comp]
  · apply X.tail_ext
    intro l
    rw [assoc, heq, X.tailLift_π_assoc]
    unfold t
    rw [assoc, IsIso.inv_hom_id, comp_id, id_comp]

variable {ι : Type} [Finite ι]
variable {D : Type*} [Category* D]
variable (F : ι → D ⥤ Band C)

/-- Finite Laurent aggregate. -/
@[instance_reducible]
def sound : D ⥤ IP C where
  obj X := ⨁ fun v => ((F v).obj X).laur
  map f := biproduct.map (fun v => ((F v).map f).laurMap)
  map_id X := by
    apply biproduct.hom_ext
    intro v
    rw [biproduct.map_π, (F v).map_id, laurMap_id, comp_id, id_comp]
  map_comp f g := by
    apply biproduct.hom_ext
    intro v
    rw [assoc, biproduct.map_π, biproduct.map_π, biproduct.map_π_assoc,
      (F v).map_comp, laurMap_comp]

lemma sound_map {X Y : D} (f : X ⟶ Y) :
    (sound F).map f = biproduct.map (fun v => ((F v).map f).laurMap) := rfl

instance [Preadditive D] [∀ v, (F v).Additive] : (sound F).Additive where
  map_add {_ _ _ _} := by
    dsimp only [sound]
    apply biproduct.hom_ext
    intro v
    rw [add_comp, biproduct.map_π, biproduct.map_π, biproduct.map_π, (F v).map_add,
      laurMap_add, comp_add]

abbrev top (X : D) (p : ι → ℝ) : IP C := ⨁ fun v => ((F v).obj X).head (p v)

def clip (X : D) (p : ι → ℝ) : (sound F).obj X ⟶ top F X p :=
  biproduct.map (fun v => ((F v).obj X).headπ (p v))

abbrev deep (X : D) (p : ι → ℝ) : IP C := ⨁ fun v => ((F v).obj X).tail (p v)

variable {A : Type*} [Category* A] [Abelian A] [HasFiniteBiproducts A]
lemma ses_biproduct {X Y Z : ι → A}
    {f : ∀ v, X v ⟶ Y v} {g : ∀ v, Y v ⟶ Z v} (h : ∀ v, IsSES (f v) (g v)) :
    IsSES (biproduct.map f) (biproduct.map g) := by
  have : ∀ v, Mono (f v) := fun v => (h v).mono
  have : ∀ v, Epi (g v) := fun v => (h v).epi
  refine ⟨.of_comp_eq_zero ?_ ?_, inferInstance, inferInstance⟩
  · apply biproduct.hom_ext
    intro v
    rw [Category.assoc, biproduct.map_π, biproduct.map_π_assoc,
      (h v).zero, comp_zero, zero_comp]
  intro B C a b ha hb
  let := Fintype.ofFinite ι
  rw [← Category.id_comp b, ← biproduct.total, Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_eq_zero
  intro v _
  rw [Category.assoc, ← Category.assoc]
  apply (h v).toExactPair.comp_eq_zero
  · rw [Category.assoc, ← biproduct.map_π, ← Category.assoc, ha, zero_comp]
  · rw [← biproduct.ι_map_assoc, hb, comp_zero]


def dip (X : D) (p : ι → ℝ) : deep F X p ⟶ (sound F).obj X :=
  biproduct.map (fun v => ((F v).obj X).tailι (p v))

lemma sound_ses (X : D) (p : ι → ℝ) : IsSES (dip F X p) (clip F X p) :=
  ses_biproduct fun v => ((F v).obj X).isSES_laur (p v)

variable {X Y : D} (f : X ⟶ Y) {p q : ι → ℝ}
  (a : ∀ v, ((F v).map f).Allows (p v) (q v))

def topMap (a : ∀ v, ((F v).map f).Allows (p v) (q v)) :
    top F X p ⟶ top F Y q :=
  biproduct.map (fun v => ((F v).map f).headMap (a v))

def deepMap (a : ∀ v, ((F v).map f).Allows (p v) (q v)) :
    deep F X p ⟶ deep F Y q :=
  biproduct.map (fun v => ((F v).map f).tailMap (a v))


@[reassoc]
lemma map_clip :
    (sound F).map f ≫ clip F Y q = clip F X p ≫ topMap F f a := by
  dsimp only [sound, clip, topMap]
  apply biproduct.hom_ext
  intro v
  rw [assoc, biproduct.map_π, biproduct.map_π_assoc,
    assoc, biproduct.map_π, biproduct.map_π_assoc, map_headπ _ (a v)]

@[reassoc]
lemma dip_map :
    dip F X p ≫ (sound F).map f = deepMap F f a ≫ dip F Y q := by
  dsimp only [sound, dip, deepMap]
  apply biproduct.hom_ext
  intro v
  rw [assoc, biproduct.map_π, biproduct.map_π_assoc,
    assoc, biproduct.map_π, biproduct.map_π_assoc, tailι_map _ (a v)]

variable [Preadditive D] [∀ v, (F v).Additive]
variable {C' : Type*} [Category* C'] [Abelian C']
  (E : IP C ⥤ C') [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]

structure Wear (x : Pair D ℤ) (a : ℤ → ι → ℝ) : Prop where
  allows (t : Tag) (i : ℤ) (v : ι) :
    ((F v).map (x.blocks.get t i)).Allows (a i v) (a (t.dst i) v)
  pivot (i : ℤ) (v : ι) (s : ℝ) (h : a i v ≤ s) :
    ((F v).map (x.blocks.p i - 𝟙 _)).Allows s (s+1)

namespace Wear
variable {F} {x : Pair D ℤ} {a : ℤ → ι → ℝ} (w : Wear F x a)

def blocks : Blocks (fun i => E.obj (top F (x.R i) (a i))) :=
  Blocks.of (fun t i => E.map (topMap F (x.blocks.get t i) (w.allows t i)))

omit [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
lemma inter :
    P3.Paired.Inter (x.map (sound F ⋙ E)).blocks (w.blocks E)
      (fun i => E.map (clip F (x.R i) (a i))) := by
  apply P3.Paired.Inter.of_get
  intro t i
  rw [blocks, Blocks.of_apply]
  change _ = (x.blocks.map (sound F ⋙ E)).get _ _ ≫ _
  rw [Blocks.map_get, Functor.comp_map, ← E.map_comp, ← E.map_comp,
    map_clip F _ (w.allows t i)]


@[instance_reducible]
def crown : Pair C' ℤ where
  R i := E.obj (top F (x.R i) (a i))
  blocks := w.blocks E
  isDiff := by
    have : ∀ i, Epi (E.map (clip F (x.R i) (a i))) :=
      fun i => ((sound_ses F ..).map E).epi
    exact IsDiff.of_epi (x.map (sound F ⋙ E)).isDiff (w.inter E)

def π : x.map (sound F ⋙ E) ⟶ w.crown E :=
  ⟨_, w.inter E⟩

omit [Finite ι] [∀ v, (F v).Additive] in
include w in
private lemma aa (i : ℤ) (v : ι) : ((F v).map (x.blocks.p i)).Allows (a i v) (a i v) := w.allows .p i v

private lemma liquid (i : ℤ) : IsIso (deepMap F (x.blocks.p i) (w.aa i)) := by
  unfold deepMap
  have : ∀ v, IsIso (((F v).map (x.blocks.p i)).tailMap (w.aa i v)) := by
    intro v
    apply tail_iso
    intro s h
    have h' := w.pivot i v s h
    rw [(F v).map_sub, (F v).map_id] at h'
    simpa using h'.neg
  let e := biproduct.mapIso (fun v => asIso (((F v).map (x.blocks.p i)).tailMap (w.aa i v)))
  exact inferInstanceAs (IsIso e.hom)


private lemma clear {A' B' : Pair C' ℤ} (f : A' ⟶ B') (i : ℤ)
    {Z : C'} {j : Z ⟶ A'.R i} {v : Z ⟶ Z} (h : IsSES j (f.f i))
    (hv : IsIso v) (e : j ≫ A'.blocks.p i = v ≫ j) :
    IsIso (Pair.kernelPivot f i) := by
  let k := kernel.ι (f.f i)
  let iso : Z ≅ kernel (f.f i) :=
    h.isKernel.conePointUniqueUpToIso (limit.isLimit _)
  have fac : iso.hom ≫ k = j :=
    IsLimit.conePointUniqueUpToIso_hom_comp h.isKernel (limit.isLimit _) WalkingParallelPair.zero
  have pv : Pair.kernelPivot f i ≫ k = k ≫ A'.blocks.p i :=
    kernel.lift_ι ..
  have comm : iso.hom ≫ Pair.kernelPivot f i = v ≫ iso.hom := by
    rw [← cancel_mono k, assoc, pv, reassoc_of% fac, e, assoc, fac]
  rw [← isIso_comp_left_iff iso.hom, comm]
  infer_instance


lemma quasiIso (s : Sums (x.map (sound F ⋙ E)).R) (t : Sums (w.crown E).R) :
    QuasiIso (Pair.complexMap' s t (w.π E)) := by
  have row (i : ℤ) : IsSES (E.map (dip F _ _)) ((w.π E).f i) :=
    (sound_ses F _ _).map E
  refine Pair.quasiIso_complexMap' s t _ ?_ ?_
  · intro i
    have := w.liquid i
    refine clear _ _ (row i) (v := E.map (deepMap F (x.blocks.p i) (w.aa i))) ?_ ?_
    · infer_instance
    · change _ ≫ E.map ((sound F).map _) = _
      rw [← E.map_comp, ← E.map_comp, dip_map F _ (w.aa i)]
  · intro i
    have := (row i).epi
    exact Pair.isIso_cokernelPivot_of_epi _ _

end Wear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe
