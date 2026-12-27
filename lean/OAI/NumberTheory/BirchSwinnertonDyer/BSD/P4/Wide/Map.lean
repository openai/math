module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Action of a wide morphism on realizations

A band morphism realizes to a map of Laurent objects. This map
takes jets to jets precisely on the allowed depth pairs.
A wide morphism realizes to a map on total sections extending
the given maps on sections and compatible with the band realizations.
-/

public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite BSD.SharedCat
namespace BSD.P4.Wide

variable {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfSize.{0,0} C]

namespace Band.Hom

variable {X Y Z : Band C} (m : X ⟶ Y)
variable {i k k' l l' : ℝ}

private def toBand (hk : m.Allows k k') (l' : ℝ) : X.J k ⟶ Y.B k' l' :=
  X.jetπ k _ ≫ m.app hk (m.high l').choose_spec

private lemma toBand_eq (hk : m.Allows k k') (hl : m.Allows l l') :
    m.toBand hk l' = X.jetπ k l ≫ m.app hk hl := by
  unfold toBand
  rcases le_total (m.high l').choose l with h | h
  · rw [← X.jetπ_tr k h, Category.assoc, tr_app]
  · rw [← X.jetπ_tr k h, Category.assoc, tr_app]

/-- Map on allowed local jets. -/
def mapJ (hk : m.Allows k k') : X.J k ⟶ Y.J k' :=
  Y.jetLift (m.toBand hk) (by
    intro i j hij
    obtain ⟨l,h⟩ := m.high j
    rw [toBand_eq _ _ h, Category.assoc, app_tr, ← toBand_eq])

@[reassoc] lemma mapJ_π (hk : m.Allows k k') (hl : m.Allows l l') :
    m.mapJ hk ≫ Y.jetπ k' l' = X.jetπ k l ≫ m.app hk hl := by
  rw [mapJ, Band.jetLift_π, toBand_eq _ _ hl]

@[reassoc (attr := simp)] lemma jetInc_mapJ (h : i ≤ k) (hk : m.Allows i k') :
    X.jetInc h ≫ m.mapJ hk = m.mapJ (hk.mono h le_rfl) := by
  apply Y.jet_ext
  intro l'
  obtain ⟨l,hl⟩ := m.high l'
  rw [Category.assoc, mapJ_π _ _ hl, mapJ_π _ _ hl, Band.jetInc_π_assoc, tr_app]

@[reassoc (attr := simp)] lemma mapJ_inc (hk : m.Allows k k') (h : i ≤ k') :
    m.mapJ hk ≫ Y.jetInc h = m.mapJ (hk.mono le_rfl h) := by
  apply Y.jet_ext
  intro l'
  obtain ⟨l,hl⟩ := m.high l'
  rw [Category.assoc, Band.jetInc_π, mapJ_π_assoc _ _ hl, app_tr, mapJ_π _ _ hl]

@[reassoc] lemma mapJ_id (X : Band C) (h : i ≤ k) :
    mapJ (𝟙 X) (Allows.id X h) = X.jetInc h := by
  apply X.jet_ext
  intro l
  rw [mapJ_π _ _ (Allows.id X le_rfl), app_id _ h le_rfl, Band.jetInc_π]

@[simp] lemma mapJ_id_self (X : Band C) (k : ℝ) :
    mapJ (𝟙 X) (Allows.id X (le_refl k)) = 𝟙 _ := by
  rw [mapJ_id _ le_rfl, Band.jetInc_refl]

@[simp] lemma mapJ_zero (X Y : Band C) (k k' : ℝ) :
    mapJ (0 : X ⟶ Y) (Allows.zero X Y k k') = 0 := by
  apply Y.jet_ext
  intro l
  rw [mapJ_π _ _ (Allows.zero X Y l l), app_zero, comp_zero, zero_comp]

variable {m}

@[reassoc] lemma congr_mapJ {s : X ⟶ Y} (e : m = s) (hk : m.Allows k k') :
    m.mapJ hk = s.mapJ (e ▸ hk) := by subst s; rfl

@[reassoc] lemma mapJ_mapJ {n : Y ⟶ Z} (h : m.Allows k i) (h' : n.Allows i k') :
    m.mapJ h ≫ n.mapJ h' = mapJ (m ≫ n) (h.comp h') := by
  apply Z.jet_ext
  intro l'
  obtain ⟨j,hj⟩ := n.high l'
  obtain ⟨l,hl⟩ := m.high j
  rw [Category.assoc, mapJ_π _ _ hj, mapJ_π_assoc _ _ hl, app_app, mapJ_π _ _ (hl.comp hj)]

@[reassoc] lemma mapJ_add {s : X ⟶ Y} (hk : m.Allows k k') (hk' : s.Allows k k') :
    (m+s).mapJ (hk.add hk') = m.mapJ hk + s.mapJ hk' := by
  apply Y.jet_ext
  intro l'
  obtain ⟨f,hm,hs⟩ := m.both s
  obtain ⟨l,h⟩ := f.edge_high l'
  rw [Preadditive.add_comp, mapJ_π _ _ (hm.allows h), mapJ_π _ _ (hs.allows h),
    mapJ_π _ _ ((hm.allows h).add (hs.allows h)),
    app_add hk (hm.allows h) hk' (hs.allows h), Preadditive.comp_add]

@[reassoc] lemma mapJ_neg (hk : m.Allows k k') :
    (-m).mapJ hk.neg = -m.mapJ hk := by
  apply Y.jet_ext
  intro l'
  obtain ⟨l,h⟩ := m.high l'
  rw [Preadditive.neg_comp, mapJ_π _ _ h, mapJ_π _ _ h.neg,
    app_neg hk h, Preadditive.comp_neg]

variable (m)
variable [HasColimitsOfSize.{0,0} C]

private def toLaur (k : ℝ) : X.J k ⟶ Y.L :=
  m.mapJ (m.low k).choose_spec ≫ Y.jetι _

private lemma toLaur_eq (hk : m.Allows k k') :
    m.toLaur k = m.mapJ hk ≫ Y.jetι k' := by
  unfold toLaur
  rcases le_total (m.low k).choose k' with h | h
  · rw [← Y.jetInc_ι h, mapJ_inc_assoc]
  · rw [← Y.jetInc_ι h, mapJ_inc_assoc]

/-- Map on Laurent objects. -/
def mapL : X.L ⟶ Y.L :=
  X.laurDesc m.toLaur (by
    intro d d' h
    obtain ⟨k,hk⟩ := m.low d'
    rw [toLaur_eq _ hk, jetInc_mapJ_assoc, ← toLaur_eq])

@[reassoc] lemma jetι_mapL (hk : m.Allows k k') :
    X.jetι k ≫ m.mapL = m.mapJ hk ≫ Y.jetι k' := by
  rw [mapL, jetι_laurDesc, toLaur_eq _ hk]

@[simp] lemma mapL_id (X : Band C) : mapL (𝟙 X) = 𝟙 _ := by
  apply X.laur_ext; intro k
  rw [jetι_mapL _ (Allows.id X le_rfl), mapJ_id_self, Category.id_comp, Category.comp_id]

@[reassoc (attr := simp)] lemma mapL_comp (n : Y ⟶ Z) : mapL (m ≫ n) = m.mapL ≫ n.mapL := by
  apply X.laur_ext; intro k
  obtain ⟨i,h⟩ := m.low k
  obtain ⟨k',h'⟩ := n.low i
  rw [jetι_mapL _ (h.comp h'), jetι_mapL_assoc _ h, jetι_mapL _ h', mapJ_mapJ_assoc]

@[simp] lemma mapL_add (s : X ⟶ Y) : (m+s).mapL = m.mapL + s.mapL := by
  apply X.laur_ext; intro k
  obtain ⟨f,hm,hs⟩ := m.both s
  rw [jetι_mapL _ ((hm k).add (hs k)), mapJ_add (hm k) (hs k),
    Preadditive.add_comp, ← jetι_mapL, ← jetι_mapL, Preadditive.comp_add]

@[simp] lemma mapL_zero (X Y : Band C) : mapL (0 : X ⟶ Y) = 0 := by
  simpa using mapL_add (0 : X ⟶ Y) 0

@[simp] lemma mapL_neg : (-m).mapL = -m.mapL := by
  rw [eq_neg_iff_add_eq_zero, ← mapL_add, neg_add_cancel, mapL_zero]

@[simp] lemma mapL_sub (s : X ⟶ Y) : (m-s).mapL = m.mapL - s.mapL := by
  simp [sub_eq_add_neg]

@[simp] lemma mapL_sum {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    (∑ i ∈ s, f i).mapL = ∑ i ∈ s, (f i).mapL := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp [h, ih]

open Subobject

lemma mapL_depth (hk : m.Allows k k') :
    X.depth k ≤ (Y.depth k').pull m.mapL := by
  rw [← push_le_iff_le_pull, depth_eq_image, ← image_comp, jetι_mapL _ hk, image_comp]
  exact push_le_image _ _

variable [AB5OfSize.{0,0} C] [Replete C]

lemma allows_iff_depth (k l' : ℝ) :
    m.Allows k l' ↔ X.depth k ≤ (Y.depth l').pull m.mapL := by
  refine ⟨m.mapL_depth, fun h => ?_⟩
  obtain ⟨k',hk⟩ := m.low k
  obtain ⟨l,hl⟩ := m.high l'
  rw [← push_le_iff_le_pull, depth_eq_image, ← image_comp, jetι_mapL _ hk,
    image_comp, push_le_iff_le_pull, pull_depth] at h
  rw [← m.app_eq_zero hk hl, ← cancel_epi (X.jetπ k l), comp_zero, ← mapJ_π,
    ← image_le_kernel_iff]
  exact h

lemma mapL_injective : Function.Injective (fun m : X ⟶ Y => m.mapL) := by
  intro m n h; change m.mapL = n.mapL at h
  refine ext_app m n ?_
  intro k i j l a b c d
  have hJ : m.mapJ a = n.mapJ c := by
    rw [← cancel_mono (Y.jetι i), ← jetι_mapL, ← jetι_mapL, h]
  rw [← cancel_epi (X.jetπ k j), ← mapJ_π, ← mapJ_π, hJ]

end Band.Hom

namespace Hom

variable {V : Type} {X Y Z : Wide V C} (m : X ⟶ Y)
variable {a b : Pole V}

/-- Preservation of S-integrality outside the open places. -/
@[expose] def Integral (S : Set V) : Prop := ∀ v ∉ S, (m.localMap v).Allows 0 0

omit [HasLimitsOfSize.{0,0} C] in
lemma integral_of_fits (S : Set V) {f : Fee V} (hf : m.Fits f)
    (h : ∀ v ∉ S, f v 0 ≤ 0) : m.Integral S := by
  intro v hv
  apply (hf v).allows
  simpa [Toll.edge] using h v hv

section
variable {m} {S T : Set V}
omit [HasLimitsOfSize.{0,0} C]

lemma Integral.mono (h : m.Integral S) (g : S ⊆ T) : m.Integral T :=
  fun v hv => h v (fun hv' => hv (g hv'))

lemma Integral.comp {n : Y ⟶ Z} (h : m.Integral S) (h' : n.Integral S) :
    Integral (m ≫ n) S :=
  fun v hv => (h v hv).comp (h' v hv)

lemma Fits.integral (h : m.Fits 1) (S : Set V) : m.Integral S :=
  m.integral_of_fits S h (fun _ _ => le_rfl)

lemma Integral.id (X : Wide V C) (S : Set V) : Integral (𝟙 X) S :=
  (Fits.id X).integral S

variable [Nonempty V]

lemma Integral.zero (X Y : Wide V C) (S : Set V) : Integral (0 : X ⟶ Y) S :=
  (Fits.zero X Y 1).integral S

lemma Integral.add {n : X ⟶ Y} (h : m.Integral S) (h' : n.Integral S) :
    (m+n).Integral S :=
  fun v hv => (h v hv).add (h' v hv)

omit [Nonempty V] in
lemma Integral.neg (h : m.Integral S) : (-m).Integral S :=
  fun v hv => (h v hv).neg

lemma Integral.sub {n : X ⟶ Y} (h : m.Integral S) (h' : n.Integral S) :
    (m-n).Integral S := by rw [sub_eq_add_neg]; exact h.add h'.neg

lemma Integral.sum {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) (h : ∀ i, (f i).Integral S) :
    (∑ i ∈ s, f i).Integral S := by
  intro v hv
  rw [localMap_sum]
  exact Band.Hom.Allows.sum _ s (fun i => h i v hv)

end

@[reassoc] lemma onE_jetRead (ha : X.High a) (hb : Y.High b) (h : m.Allows a b)
    (v : V) :
    m.onE ha hb h ≫ Y.jetRead v hb le_rfl =
      X.jetRead v ha le_rfl ≫ (m.localMap v).mapJ (h v) := by
  apply Band.jet_ext; intro e'
  obtain ⟨e,he⟩ := (m.localMap v).high e'
  rw [Category.assoc, Category.assoc, jetRead_π, Band.Hom.mapJ_π _ _ he, jetRead_π_assoc]
  exact (m.read_app ha hb h v he).symm

variable [HasColimitsOfSize.{0,0} C]

private lemma onE_total (ha : X.High a) (hb : Y.High b) (h : m.Allows a b)
    (v : V) :
    (m.onE ha hb h ≫ Y.intoTotal hb) ≫ Y.expand v =
      X.intoTotal ha ≫ X.expand v ≫ (m.localMap v).mapL := by
  rw [Category.assoc, intoTotal_expand _ _ _ le_rfl, onE_jetRead_assoc,
    ← Band.Hom.jetι_mapL, ← Category.assoc, ← intoTotal_expand, Category.assoc]

variable [AB5OfSize.{0,0} C] [Nonempty V]

private lemma exists_total :
    ∃ f : X.total ⟶ Y.total, ∀ v, f ≫ Y.expand v = X.expand v ≫ (m.localMap v).mapL := by
  have one (a) (ha : X.High a) :
      ∃ f : X.E a ⟶ Y.total, ∀ v, f ≫ Y.expand v =
        X.intoTotal ha ≫ X.expand v ≫ (m.localMap v).mapL := by
    obtain ⟨b,hb,h,_⟩ := m.both_high m a
    exact ⟨_, m.onE_total ha hb h⟩
  choose f hf using one
  refine ⟨X.totalDesc (fun ha => f _ ha) ?_, ?_⟩
  · intro a b ha hab
    let v : V := Classical.arbitrary _
    rw [← cancel_mono (Y.expand v), Category.assoc, hf, inc_intoTotal_assoc, hf]
  intro v
  apply X.total_ext; intro a ha
  rw [intoTotal_desc_assoc, hf]

/-- Map on total meromorphic sections. -/
def mapTotal : X.total ⟶ Y.total := m.exists_total.choose

@[reassoc (attr := simp)] lemma mapTotal_expand (v : V) :
    m.mapTotal ≫ Y.expand v = X.expand v ≫ (m.localMap v).mapL :=
  m.exists_total.choose_spec v

@[reassoc (attr := simp)] lemma onE_intoTotal (ha : X.High a) (hb : Y.High b)
    (h : m.Allows a b) :
    m.onE ha hb h ≫ Y.intoTotal hb = X.intoTotal ha ≫ m.mapTotal := by
  rw [← cancel_mono (Y.expand (Classical.arbitrary _)),
    onE_total, Category.assoc, mapTotal_expand]

@[simp] lemma mapTotal_id (X : Wide V C) : mapTotal (𝟙 X) = 𝟙 _ := by
  rw [← cancel_mono (X.expand (Classical.arbitrary _))]; simp

@[reassoc (attr := simp)] lemma mapTotal_comp (n : Y ⟶ Z) :
    mapTotal (m ≫ n) = m.mapTotal ≫ n.mapTotal := by
  rw [← cancel_mono (Z.expand (Classical.arbitrary _))]; simp

@[simp] lemma mapTotal_zero (X Y : Wide V C) :
    mapTotal (0 : X ⟶ Y) = 0 := by
  rw [← cancel_mono (Y.expand (Classical.arbitrary _))]; simp

@[simp] lemma mapTotal_add (n : X ⟶ Y) :
    (m+n).mapTotal = m.mapTotal + n.mapTotal := by
  rw [← cancel_mono (Y.expand (Classical.arbitrary _))]; simp

@[simp] lemma mapTotal_neg :
    (-m).mapTotal = -m.mapTotal := by
  rw [← cancel_mono (Y.expand (Classical.arbitrary _))]; simp

variable [SubobjectComplete C]
open Subobject

lemma mapTotal_cap (h : m.Allows a b) :
    (X.cap a).push m.mapTotal ≤ Y.cap b := by
  refine le_iInf fun v => ?_
  rw [push_le_iff_le_pull, ← pull_comp, mapTotal_expand, pull_comp]
  exact (iInf_le _ v).trans (pull_mono _ ((m.localMap v).mapL_depth (h v)))

lemma mapTotal_mero {S : Set V} (h : m.Integral S) :
    (X.mero S).push m.mapTotal ≤ Y.mero S := by
  refine le_iInf fun v => le_iInf fun hv => ?_
  rw [push_le_iff_le_pull, ← pull_comp, mapTotal_expand, pull_comp]
  exact (iInf₂_le v hv).trans (pull_mono _ ((m.localMap v).mapL_depth (h v hv)))

variable {S : Set V}

/-- Map on meromorphic sections with poles allowed in S. -/
def mapM (h : m.Integral S) : X.M S ⟶ Y.M S :=
  (Y.mero S).factorThru ((X.mero S).arrow ≫ m.mapTotal)
    (image_le_iff.mp (m.mapTotal_mero h))

@[reassoc (attr := simp)] lemma mapM_arrow (h : m.Integral S) :
    m.mapM h ≫ (Y.mero S).arrow = (X.mero S).arrow ≫ m.mapTotal :=
  factorThru_arrow ..

@[reassoc (attr := simp)] lemma mapM_loc (h : m.Integral S) (v : V) :
    m.mapM h ≫ Y.loc S v = X.loc S v ≫ (m.localMap v).mapL := by simp [loc]

@[reassoc] lemma mapM_locJet (h : m.Integral S) {v : V} (hv : v ∉ S) :
    m.mapM h ≫ Y.locJet hv = X.locJet hv ≫ (m.localMap v).mapJ (h v hv) := by
  rw [← cancel_mono ((Y.band v).jetι 0),
    Category.assoc, locJet_ι, mapM_loc, Category.assoc, ← Band.Hom.jetι_mapL, locJet_ι_assoc]

@[reassoc] lemma mapM_enlarge (h : m.Integral S) {T : Set V} (g : S ⊆ T) :
    m.mapM h ≫ Y.enlarge g = X.enlarge g ≫ m.mapM (h.mono g) := by
  rw [← cancel_mono (Y.mero T).arrow]; simp

@[reassoc] lemma ofE_mapM (h : m.Integral S) (ha : X.High a) (hb : Y.High b)
    (hs : Allowed S a) (hs' : Allowed S b) (g : m.Allows a b) :
    X.ofE S ha hs ≫ m.mapM h = m.onE ha hb g ≫ Y.ofE S hb hs' := by
  rw [← cancel_mono (Y.mero S).arrow]; simp

@[simp] lemma mapM_id (X : Wide V C) (S : Set V) :
    mapM (𝟙 X) (Integral.id X S) = 𝟙 _ := by
  rw [← cancel_mono (X.mero S).arrow]; simp

@[simp] lemma mapM_zero (X Y : Wide V C) (S : Set V) :
    mapM (0 : X ⟶ Y) (Integral.zero X Y S) = 0 := by
  rw [← cancel_mono (Y.mero S).arrow]; simp

variable {m}

@[reassoc] lemma congr_mapM {n : X ⟶ Y} (e : m = n) (h : m.Integral S) :
    m.mapM h = n.mapM (e ▸ h) := by subst n; rfl

@[reassoc] lemma mapM_mapM {n : Y ⟶ Z} (h : m.Integral S) (h' : n.Integral S) :
    m.mapM h ≫ n.mapM h' = mapM (m ≫ n) (h.comp h') := by
  rw [← cancel_mono (Z.mero S).arrow]; simp

@[reassoc] lemma mapM_add {n : X ⟶ Y} (h : m.Integral S) (h' : n.Integral S) :
    (m+n).mapM (h.add h') = m.mapM h + n.mapM h' := by
  rw [← cancel_mono (Y.mero S).arrow]; simp

@[reassoc] lemma mapM_neg (h : m.Integral S) :
    (-m).mapM h.neg = -m.mapM h := by
  rw [← cancel_mono (Y.mero S).arrow]; simp

variable (m)
section
omit [AB5OfSize.{0,0} C] [SubobjectComplete C] [Nonempty V]

/-- Map on Laurent adeles. -/
def mapA (S : Set V) : X.adeles S ⟶ Y.adeles S :=
  Pi.lift fun v => Pi.π _ v ≫ (m.localMap v.val).mapL

@[reassoc (attr := simp)] lemma mapA_π (S : Set V) (v : S) :
    m.mapA S ≫ Pi.π _ v =
      Pi.π (fun v : S => (X.band v.val).L) v ≫ (m.localMap v.val).mapL :=
  Pi.lift_comp_π ..

@[simp] lemma mapA_id (X : Wide V C) (S : Set V) : mapA (𝟙 X) S = 𝟙 _ := by
  apply Pi.hom_ext; simp

@[reassoc (attr := simp)] lemma mapA_comp (n : Y ⟶ Z) (S : Set V) :
    mapA (m ≫ n) S = m.mapA S ≫ n.mapA S := by
  apply Pi.hom_ext; simp

variable {d e : S → ℝ}

@[expose] def AllowsTails (d e : S → ℝ) : Prop :=
  ∀ v : S, (m.localMap v.val).Allows (d v) (e v)

def mapTails (g : m.AllowsTails d e) : X.tails S d ⟶ Y.tails S e :=
  Pi.lift fun v => Pi.π _ v ≫ (m.localMap v.val).mapJ (g v)

omit [HasColimitsOfSize.{0,0} C] in
@[reassoc (attr := simp)] lemma mapTails_π (g : m.AllowsTails d e) (v : S) :
    m.mapTails g ≫ Pi.π _ v =
      Pi.π (fun v : S => (X.band v.val).J (d v)) v ≫ (m.localMap v.val).mapJ (g v) :=
  Pi.lift_comp_π ..

@[reassoc (attr := simp)] lemma mapTails_in (g : m.AllowsTails d e) :
    m.mapTails g ≫ Y.tailsIn S e = X.tailsIn S d ≫ m.mapA S := by
  apply Pi.hom_ext; intro v
  simp [Band.Hom.jetι_mapL _ (g v)]

end

section
omit [AB5OfSize.{0,0} C] [SubobjectComplete C]

@[simp] lemma mapA_zero (X Y : Wide V C) (S : Set V) : mapA (0 : X ⟶ Y) S = 0 := by
  apply Pi.hom_ext; simp

@[simp] lemma mapA_add (n : X ⟶ Y) (S : Set V) :
    (m+n).mapA S = m.mapA S + n.mapA S := by
  apply Pi.hom_ext; simp

@[simp] lemma mapA_neg (S : Set V) :
    (-m).mapA S = -m.mapA S := by
  rw [eq_neg_iff_add_eq_zero, ← mapA_add, neg_add_cancel, mapA_zero]

end

@[reassoc (attr := simp)] lemma mapM_diag (h : m.Integral S) :
    m.mapM h ≫ Y.diag S = X.diag S ≫ m.mapA S := by
  apply Pi.hom_ext; simp

/-- Map on adelic quotient. -/
def mapY (h : m.Integral S) : X.Y S ⟶ Y.Y S :=
  cokernel.desc _ (m.mapA S ≫ cokernel.π _)
    (by rw [← Category.assoc, ← mapM_diag _ h, Category.assoc,
      cokernel.condition, comp_zero])

@[reassoc (attr := simp)] lemma π_mapY (h : m.Integral S) :
    cokernel.π (X.diag S) ≫ m.mapY h = m.mapA S ≫ cokernel.π (Y.diag S) :=
  cokernel.π_desc ..

variable {d e : S → ℝ}

@[reassoc] lemma tailsY_mapY (h : m.Integral S) (g : m.AllowsTails d e) :
    X.tailsY S d ≫ m.mapY h = m.mapTails g ≫ Y.tailsY S e := by simp [tailsY]

lemma mapY_stage (h : m.Integral S) (g : m.AllowsTails d e) :
    X.stage S d ≤ (Y.stage S e).pull (m.mapY h) := by
  rw [← push_le_iff_le_pull, stage, ← image_comp,
    tailsY_mapY _ h g, image_comp]
  exact push_le_image _ _

@[simp] lemma mapY_id (X : Wide V C) (S : Set V) :
    mapY (𝟙 X) (Integral.id X S) = 𝟙 _ := by
  rw [← cancel_epi (cokernel.π (X.diag S))]; simp

@[simp] lemma mapY_zero (X Y : Wide V C) (S : Set V) :
    mapY (0 : X ⟶ Y) (Integral.zero X Y S) = 0 := by
  rw [← cancel_epi (cokernel.π (X.diag S))]; simp

variable {m}

@[reassoc] lemma congr_mapY {n : X ⟶ Y} (e : m = n) (h : m.Integral S) :
    m.mapY h = n.mapY (e ▸ h) := by subst n; rfl

@[reassoc] lemma mapY_mapY {n : Y ⟶ Z} (h : m.Integral S) (h' : n.Integral S) :
    m.mapY h ≫ n.mapY h' = mapY (m ≫ n) (h.comp h') := by
  rw [← cancel_epi (cokernel.π (X.diag S))]; simp

@[reassoc] lemma mapY_add {n : X ⟶ Y} (h : m.Integral S) (h' : n.Integral S) :
    (m+n).mapY (h.add h') = m.mapY h + n.mapY h' := by
  rw [← cancel_epi (cokernel.π (X.diag S))]; simp

@[reassoc] lemma mapY_neg (h : m.Integral S) :
    (-m).mapY h.neg = -m.mapY h := by
  rw [← cancel_epi (cokernel.π (X.diag S))]; simp

end Hom
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
