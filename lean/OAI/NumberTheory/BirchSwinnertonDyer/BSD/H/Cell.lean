module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.HBand
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Frequency cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H

open MeasureTheory
open scoped RealInnerProductSpace

/-- A cell is a finite intersection of strict half-spaces with cuts avoiding the origin. -/
inductive IsCell : Set Plane → Prop
| univ : IsCell Set.univ
| inter_cut {s : Set Plane} (hs : IsCell s) (x : Plane) {b : ℝ} (hb : b ≠ 0) :
    IsCell (s ∩ {q | ⟪x,q⟫ < b})

namespace IsCell

lemma cut (x : Plane) {b : ℝ} (hb : b ≠ 0) : IsCell {q | ⟪x,q⟫ < b} := by
  simpa using univ.inter_cut x hb

lemma inter {s t : Set Plane} (hs : IsCell s) (ht : IsCell t) : IsCell (s ∩ t) := by
  induction ht with
  | univ => simpa using hs
  | inter_cut _ x hb ih => rw [← Set.inter_assoc]; exact ih.inter_cut x hb

lemma empty : IsCell ∅ := by
  simpa [not_lt_of_ge (zero_le_one' ℝ)] using cut 0 (b := -1) (by norm_num)

end IsCell

/-- Frequency cell; an actual subset of the apartment, ignoring choice of presentation. -/
structure Cell where
  carrier : Set Plane
  spec : IsCell carrier

namespace Cell

instance : SetLike Cell Plane where
  coe := carrier
  coe_injective := by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

instance : PartialOrder Cell := .lift _ SetLike.coe_injective

instance : IsConcreteLE Cell Plane := ⟨Iff.rfl⟩

instance : SemilatticeInf Cell where
  inf U V := ⟨_, U.spec.inter V.spec⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

instance : BoundedOrder Cell where
  top := ⟨_, .univ⟩
  bot := ⟨_, .empty⟩
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _

instance : Inhabited Cell := ⟨⊤⟩

@[ext] lemma ext {U V : Cell} (h : ∀ q, q ∈ U ↔ q ∈ V) : U = V := SetLike.ext h

@[simp, norm_cast] lemma coe_top : (↑(⊤ : Cell) : Set Plane) = Set.univ := rfl
@[simp, norm_cast] lemma coe_bot : (↑(⊥ : Cell) : Set Plane) = ∅ := rfl
@[simp, norm_cast] lemma coe_inf (U V : Cell) :
    (↑(U ⊓ V) : Set Plane) = ↑U ∩ ↑V := rfl

variable {U V : Cell} {q x : Plane} {b : ℝ}

@[simp] lemma mem_top (q : Plane) : q ∈ (⊤ : Cell) := trivial
@[simp] lemma notMem_bot (q : Plane) : q ∉ (⊥ : Cell) := not_false
@[simp] lemma mem_inf : q ∈ U ⊓ V ↔ q ∈ U ∧ q ∈ V := Iff.rfl

/-- Strict half-space; defaults to top at intercept zero. -/
def cut (x : Plane) (b : ℝ) : Cell := if hb : b ≠ 0 then ⟨_, .cut x hb⟩ else ⊤

@[simp] lemma cut_zero (x : Plane) : cut x 0 = ⊤ := by simp [cut]

lemma mem_cut (hb : b ≠ 0) : q ∈ cut x b ↔ ⟪x,q⟫ < b := by
  rw [cut, _root_.dite_eq_left hb]; exact Iff.rfl

lemma coe_cut (hb : b ≠ 0) : (↑(cut x b) : Set Plane) = {q | ⟪x,q⟫ < b} := by
  ext; exact mem_cut hb

@[elab_as_elim]
lemma induction_on (U : Cell) {P : Cell → Prop} (top : P ⊤)
    (inf_cut : ∀ (U : Cell) (x : Plane) (b : ℝ) (_ : b ≠ 0), P U → P (U ⊓ cut x b)) : P U := by
  obtain ⟨s, hs⟩ := U
  induction hs with
  | univ => exact top
  | @inter_cut s hs x b hb ih =>
    specialize inf_cut ⟨s,hs⟩ x b hb ih
    rw [cut, _root_.dite_eq_left hb] at inf_cut
    exact inf_cut

lemma convex (U : Cell) : Convex ℝ (U : Set Plane) := by
  induction U using Cell.induction_on with
  | top => exact convex_univ
  | inf_cut U x b hb ih =>
    rw [coe_inf, coe_cut hb]
    exact ih.inter (convex_halfSpace_lt (innerSL ℝ x).isLinear _)

lemma isOpen (U : Cell) : IsOpen (U : Set Plane) := by
  induction U using Cell.induction_on with
  | top => exact isOpen_univ
  | inf_cut U x b hb ih =>
    rw [coe_inf, coe_cut hb]
    exact ih.inter (isOpen_lt (innerSL ℝ x).continuous continuous_const)

lemma measurableSet (U : Cell) : MeasurableSet (U : Set Plane) := U.isOpen.measurableSet

lemma exists_mem (h : U ≠ ⊥) : ∃ q, q ∈ U := by
  by_contra! H
  exact h (Cell.ext (by simp [H]))

/-- If the origin is not in the cell, some containing half-space strictly avoids it. -/
lemma away_cut (h : 0 ∉ U) : ∃ x : Plane, ∃ b < 0, U ≤ cut x b := by
  induction U using induction_on with
  | top => exact False.elim (h trivial)
  | inf_cut U x b hb ih =>
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · exact ⟨_, _, hneg, inf_le_right⟩
    · obtain ⟨y, d, hd, hy⟩ := ih (by
        intro hz
        exact h ⟨hz, (mem_cut hb).mpr (by simpa using hpos)⟩)
      exact ⟨y, d, hd, le_trans inf_le_left hy⟩

lemma eventually_notMem (h : 0 ∉ U) : ∀ᶠ q in 𝓝 (0 : Plane), q ∉ U := by
  obtain ⟨x,b,hb,hU⟩ := away_cut h
  have : ∀ᶠ q in 𝓝 (0 : Plane), b < ⟪x,q⟫ :=
    (isOpen_lt continuous_const (innerSL ℝ x).continuous).mem_nhds
      (show b < ⟪x,(0:Plane)⟫ from by simpa using hb)
  filter_upwards [this] with q hq hmem
  exact hq.not_gt ((mem_cut hb.ne).mp (hU hmem))

lemma pull_smul (u : ℝ) (U : Cell) : IsCell {q : Plane | u • q ∈ U} := by
  induction U using induction_on with
  | top => exact IsCell.univ
  | inf_cut U x b hb ih =>
    simpa [mem_cut hb, Set.inter_def, real_inner_smul_left, real_inner_smul_right]
      using ih.inter_cut (u • x) hb

/-- Dilation by `t`. For `t=0`, the top or empty cell according as U does or doesn't contain 0. -/
def dilate (U : Cell) (t : ℝ) : Cell := ⟨_, pull_smul t⁻¹ U⟩

variable {t : ℝ}

lemma mem_dilate : q ∈ U.dilate t ↔ t⁻¹ • q ∈ U := Iff.rfl

lemma smul_mem_dilate (ht : t ≠ 0) : t • q ∈ U.dilate t ↔ q ∈ U := by
  rw [mem_dilate, inv_smul_smul₀ ht]

@[simp] lemma zero_mem_dilate : (0 : Plane) ∈ U.dilate t ↔ 0 ∈ U := by simp [mem_dilate]

open scoped Pointwise in
@[norm_cast] lemma coe_dilate (ht : t ≠ 0) :
    (↑(U.dilate t) : Set Plane) = t • (U : Set Plane) := by
  ext
  rw [SetLike.mem_coe, mem_dilate, Set.mem_smul_set_iff_inv_smul_mem₀ ht]
  exact Iff.rfl

lemma dilate_mono (h : U ≤ V) (t : ℝ) : U.dilate t ≤ V.dilate t :=
  fun _ hx ↦ h hx

@[simp] lemma dilate_one (U : Cell) : U.dilate 1 = U := by ext; simp [mem_dilate]

lemma dilate_mul (U : Cell) (s t : ℝ) : U.dilate (s*t) = (U.dilate t).dilate s := by
  ext; simp [mem_dilate, smul_smul]

lemma dilate_cancel (ht : t ≠ 0) : (U.dilate t).dilate t⁻¹ = U := by
  rw [← dilate_mul, inv_mul_cancel₀ ht, dilate_one]

def dilateIso (t : ℝ) (ht : t ≠ 0) : Cell ≃o Cell where
  toFun U := U.dilate t
  invFun U := U.dilate t⁻¹
  left_inv _ := dilate_cancel ht
  right_inv _ := by dsimp only; rw [← dilate_mul, mul_inv_cancel₀ ht, dilate_one]
  map_rel_iff' := by
    intro U V
    refine ⟨fun h ↦ ?_, (dilate_mono · t)⟩
    simpa only [Equiv.coe_fn_mk, dilate_cancel ht] using dilate_mono h t⁻¹

lemma dilate_le (ht : t ≠ 0) : U.dilate t ≤ V.dilate t ↔ U ≤ V :=
  (dilateIso t ht).le_iff_le

lemma dilate_injective (ht : t ≠ 0) : Function.Injective (fun U : Cell ↦ U.dilate t) :=
  (dilateIso t ht).injective

@[simp] lemma dilate_top (t : ℝ) : (⊤ : Cell).dilate t = ⊤ := rfl
@[simp] lemma dilate_bot (t : ℝ) : (⊥ : Cell).dilate t = ⊥ := rfl
lemma dilate_inf (U V : Cell) (t : ℝ) :
    (U ⊓ V).dilate t = U.dilate t ⊓ V.dilate t := rfl

lemma dilate_cut (ht : 0 < t) (x : Plane) (b : ℝ) :
    (cut x b).dilate t = cut x (t*b) := by
  by_cases hb : b = 0
  · simp [hb]
  ext
  rw [mem_dilate, mem_cut hb, mem_cut (mul_ne_zero ht.ne' hb),
      real_inner_smul_right, inv_mul_lt_iff₀ ht]

/-- Two-sided interval along x. A zero endpoint means omit that cut (intended for
endpoints ≠ 0). -/
def slab (x : Plane) (a b : ℝ) : Cell := cut (-x) (-a) ⊓ cut x b

lemma mem_slab {a : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    q ∈ slab x a b ↔ a < ⟪x,q⟫ ∧ ⟪x,q⟫ < b := by
  rw [slab, mem_inf, mem_cut (neg_ne_zero.mpr ha), mem_cut hb, inner_neg_left, neg_lt_neg_iff]

lemma dilate_slab (ht : 0 < t) (x : Plane) (a b : ℝ) :
    (slab x a b).dilate t = slab x (t*a) (t*b) := by
  rw [slab, dilate_inf, dilate_cut ht, dilate_cut ht, mul_neg]; rfl

def band (e : Axis) (a b : ℝ) : Cell := slab (Base.plane e) a b

lemma mem_band {e : Axis} {a : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    q ∈ band e a b ↔ a < horizontal e q ∧ horizontal e q < b := mem_slab ha hb

lemma dilate_band (ht : 0 < t) (e : Axis) (a b : ℝ) :
    (band e a b).dilate t = band e (t*a) (t*b) := dilate_slab ht _ _ _

@[simp] lemma mem_finset_inf {ι : Type*} (s : Finset ι) (f : ι → Cell) :
    q ∈ s.inf f ↔ ∀ i ∈ s, q ∈ f i := by
  classical
  induction s using Finset.induction_on <;> simp_all

lemma disjoint_iff : Disjoint U V ↔ ∀ ⦃q : Plane⦄, q ∈ U → q ∉ V := by
  rw [disjoint_iff_inf_le]
  constructor
  · intro h q hx hy; exact h ⟨hx,hy⟩
  · intro h q hq; exact False.elim (h hq.1 hq.2)

@[norm_cast] lemma disjoint_coe : Disjoint (U : Set Plane) (V : Set Plane) ↔ Disjoint U V :=
  Set.disjoint_left.trans disjoint_iff.symm

lemma disjoint_dilate (h : Disjoint U V) (t : ℝ) :
    Disjoint (U.dilate t) (V.dilate t) :=
  disjoint_iff.mpr fun _ hu hv => disjoint_iff.mp h (mem_dilate.mp hu) (mem_dilate.mp hv)

lemma disjoint_cut (x : Plane) (hb : b ≠ 0) :
    Disjoint (cut x b) (cut (-x) (-b)) := by
  rw [disjoint_iff]
  simp [mem_cut hb, mem_cut (neg_ne_zero.mpr hb), inner_neg_left]
  intros
  linarith

lemma ae_cut (x : Plane) (hb : b ≠ 0) :
    ∀ᵐ q ∂volume, ⟪x,q⟫ ≠ b := by
  let H : AffineSubspace ℝ Plane := ⟨{q | ⟪x,q⟫ = b}, by
    simp +contextual [-WithLp.prod_inner_apply, inner_add_right, inner_sub_right, real_inner_smul_right]⟩
  have htop : H ≠ ⊤ := by
    intro h
    have : (0 : Plane) ∈ H := h ▸ AffineSubspace.mem_top _ _ _
    exact hb ((inner_zero_right x).symm.trans this).symm
  rw [ae_iff]
  simp only [not_not]
  exact volume.addHaar_affineSubspace H htop

lemma ae_mem_cut_or (x : Plane) (hb : b ≠ 0) :
    ∀ᵐ q ∂volume, q ∈ cut x b ∨ q ∈ cut (-x) (-b) := by
  filter_upwards [ae_cut x hb] with q h
  rw [mem_cut hb, mem_cut (neg_ne_zero.mpr hb), inner_neg_left, neg_lt_neg_iff]
  exact lt_or_gt_of_ne h

end Cell

def Band.cell (I : Band) (e : Axis) : Cell := .band e I.a I.b

lemma Band.mem_cell {I : Band} {e : Axis} {q : Plane} :
    q ∈ I.cell e ↔ I.a < horizontal e q ∧ horizontal e q < I.b :=
  Cell.mem_band I.pos.ne' I.pos_b.ne'

@[simp] lemma Band.zero_notMem_cell (I : Band) (e : Axis) : 0 ∉ I.cell e := by
  rw [Band.mem_cell, map_zero]
  exact fun h ↦ I.pos.not_gt h.1

/-- `a` is a partition of S up to null (boundary) sets. Empty cells allowed. -/
structure Tiling {ι : Type*} (S : Cell) (s : Finset ι) (U : ι → Cell) : Prop where
  le : ∀ {i}, i ∈ s → U i ≤ S
  disjoint : Set.Pairwise (s : Set ι) (fun i j ↦ Disjoint (U i) (U j))
  cover : ∀ᵐ q ∂volume, q ∈ S → ∃ i ∈ s, q ∈ U i

abbrev Tiles (S : Cell) (a : Finset Cell) := Tiling S a id

namespace Tiling

variable {ι κ : Type*} {S T : Cell} {s : Finset ι} {U : ι → Cell}

lemma exists_mem_zero (h : Tiling S s U) (h0 : 0 ∈ S) : ∃ i ∈ s, 0 ∈ U i := by
  contrapose! h0
  have hz : ∀ᶠ q : Plane in 𝓝 0, ∀ i ∈ s, q ∉ U i :=
    (eventually_all_finset _).mpr fun i hi ↦ Cell.eventually_notMem (h0 i hi)
  intro hS
  apply (volume.measure_pos_of_mem_nhds (inter_mem (S.isOpen.mem_nhds hS) hz)).ne'
  suffices ∀ᵐ q ∂volume, ¬(q ∈ S ∧ ∀ i ∈ s, q ∉ U i) by
    simpa only [ae_iff,not_not] using! this
  filter_upwards [h.cover] with q hq hq'
  obtain ⟨i,hi,hm⟩ := hq hq'.1
  exact hq'.2 i hi hm

lemma inter (h : Tiling S s U) (T : Cell) :
    Tiling (S ⊓ T) s (fun i ↦ U i ⊓ T) where
  le hi := inf_le_inf_right _ (h.le hi)
  disjoint _ hi _ hj ne := (h.disjoint hi hj ne).mono inf_le_left inf_le_left
  cover := by
    filter_upwards [h.cover] with q hq hqq
    obtain ⟨i,hi,hm⟩ := hq hqq.1
    exact ⟨i,hi,hm,hqq.2⟩

lemma dilate (h : Tiling S s U) (t : ℝ) :
    Tiling (S.dilate t) s (fun i ↦ (U i).dilate t) where
  le hi := Cell.dilate_mono (h.le hi) t
  disjoint _ hi _ hj ne := Cell.disjoint_dilate (h.disjoint hi hj ne) t
  cover := by
    by_cases ht : t = 0
    · simp only [Cell.mem_dilate, ht, inv_zero, zero_smul]
      exact Eventually.of_forall fun _ ↦ h.exists_mem_zero
    · exact (volume.quasiMeasurePreserving_smul (inv_ne_zero ht)).ae h.cover

lemma pair {t : Finset κ} {V : κ → Cell}
    (h : Tiling S s U) (k : Tiling T t V) :
    Tiling (S ⊓ T) (s ×ˢ t) (fun p ↦ U p.1 ⊓ V p.2) where
  le hi := inf_le_inf (h.le (Finset.mem_product.mp hi).1) (k.le (Finset.mem_product.mp hi).2)
  disjoint := by
    rintro ⟨i,j⟩ h1 ⟨i',j'⟩ h2 ne
    rw [Finset.mem_coe,Finset.mem_product] at h1 h2
    by_cases e : i = i'
    · exact (k.disjoint h1.2 h2.2 (fun f ↦ ne (Prod.ext e f))).mono inf_le_right inf_le_right
    · exact (h.disjoint h1.1 h2.1 e).mono inf_le_left inf_le_left
  cover := by
    filter_upwards [h.cover,k.cover] with q hq kq hq'
    obtain ⟨i,hi,hu⟩ := hq hq'.1
    obtain ⟨j,hj,hv⟩ := kq hq'.2
    exact ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩,hu,hv⟩

lemma tiles [DecidableEq Cell] (h : Tiling S s U) : Tiles S (s.image U) where
  le hi' := by obtain ⟨_,hi,rfl⟩ := Finset.mem_image.mp hi'; exact h.le hi
  disjoint _ hi' _ hj' ne := by
    obtain ⟨_, hi, rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨_, hj, rfl⟩ := Finset.mem_image.mp hj'
    exact h.disjoint hi hj (fun e ↦ ne (congrArg U e))
  cover := by
    filter_upwards [h.cover] with q hq hs
    obtain ⟨_,hi,hm⟩ := hq hs
    exact ⟨_,Finset.mem_image_of_mem U hi,hm⟩

lemma cut (x : Plane) {b : ℝ} (hb : b ≠ 0) :
    Tiling ⊤ Finset.univ (fun j : Bool ↦ cond j (Cell.cut x b) (Cell.cut (-x) (-b))) where
  le _ := le_top
  disjoint := by
    rintro (_|_) _ (_|_) _ hn
    · exact (hn rfl).elim
    · exact (Cell.disjoint_cut x hb).symm
    · exact Cell.disjoint_cut x hb
    · exact (hn rfl).elim
  cover := by
    filter_upwards [Cell.ae_mem_cut_or x hb] with q h _
    rcases h with h|h
    · exact ⟨true,Finset.mem_univ _,h⟩
    · exact ⟨false,Finset.mem_univ _,h⟩

end Tiling

lemma tiles_singleton (S : Cell) : Tiles S {S} where
  le h := le_of_eq (Finset.mem_singleton.mp h)
  disjoint _ hi _ hj ne := (ne ((Finset.mem_singleton.mp hi).trans
    (Finset.mem_singleton.mp hj).symm)).elim
  cover := Eventually.of_forall fun _ h => ⟨S, Finset.mem_singleton_self _, h⟩

lemma Cell.exists_tiles_mem (U : Cell) : ∃ a, Tiles ⊤ a ∧ U ∈ a := by
  classical
  induction U using Cell.induction_on with
  | top => exact ⟨_, tiles_singleton _, Finset.mem_singleton_self _⟩
  | inf_cut U x b hb ih =>
    obtain ⟨a,ha,hu⟩ := ih
    have h := ha.pair (Tiling.cut x hb)
    rw [inf_top_eq] at h
    exact ⟨_, h.tiles, Finset.mem_image_of_mem _ (show (U,true) ∈ a ×ˢ Finset.univ from
      Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩)⟩

/-- Partition the plane (up to boundaries) according to any finite collection of cells. -/
lemma exists_tiles (s : Finset Cell) :
    ∃ a, Tiles ⊤ a ∧ ∀ V ∈ a, ∀ W ∈ s, V ≤ W ∨ Disjoint V W := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, tiles_singleton _, by simp⟩
  | @insert U s _ ih =>
    obtain ⟨a,ha,ha'⟩ := ih
    obtain ⟨b,hb,hu⟩ := U.exists_tiles_mem
    have h := ha.pair hb
    rw [inf_top_eq] at h
    refine ⟨_, h.tiles, ?_⟩
    intro V hv W hw
    obtain ⟨⟨i,j⟩, hij,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    rcases Finset.mem_insert.mp hw with e|hw
    · subst W
      by_cases hju : j = U
      · exact Or.inl (le_trans inf_le_right (le_of_eq hju))
      · exact Or.inr ((hb.disjoint hj hu hju).mono_left inf_le_right)
    · exact (ha' i hi W hw).imp (le_trans inf_le_left) (fun h => h.mono_left inf_le_left)

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
