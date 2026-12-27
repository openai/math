module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin

/-!
# Intervals: definitions and elementary moves
-/

/-!
## Intervals

Given an upper spoke star `a` in a cabin, choose also lower windows
`w i ≤ a.spoke i` on leaves (elsewhere arbitrary). The interval
`(w,a]` defines a folio:
subtract the lower-window seams from the twist, cut by the differences.
Here: construction, admissibility and elementary sizes.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P3.Raw.Cabin

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Stars

abbrev Offsets := ℝ → Spoke

open scoped Classical in
def remainder (u v : Window) : Window :=
  if h : v ≤ u then
    ⟨fun t => u t - v t, fun t => sub_nonneg.mpr (h t), u.smooth.sub v.smooth, u.compact.sub v.compact⟩
  else 0

lemma remainder_apply {u v} (h : v ≤ u) (t) :
    (remainder u v) t = u t - v t := by
  rw [remainder,dite_eq_left h]

@[simp] lemma remainder_zero (u) : remainder u 0 = u :=
  Window.ext (funext (fun t => (remainder_apply u.zero_le t).trans (sub_zero _)))

/-- Cut star of the interval. -/
@[instance_reducible] def residual (a : Spokes) (w : Offsets) : Spokes :=
  { a with wind := fun i g => remainder (a.wind i g) (w i g) }

@[simp] lemma residual_zero (a : Spokes) : residual a 0 = a := by simp [residual]

abbrev blades (a : Spokes) := a.face.erase a.root

lemma mem_blades {a i} : i ∈ blades a ↔ a.Leaf i := by
  simp [blades,Aster.Leaf,and_comm]

variable {C : Context} (b : Cabin C)
variable (D : Sheet C)

@[instance_reducible] def ground (a : Spokes) (w : Offsets) : Spokes :=
  { a with wind := w }

def lower (a : Spokes) (w : Offsets) (i : ℝ) : b.T :=
  b.seam (ground a w) i

def sumLow (a : Spokes) (w : Offsets) : b.T :=
  ∑ i ∈ blades a, b.lower a w i

/-- Interval folio. -/
@[instance_reducible]
def pair (a : Spokes) (w : Offsets) (o : Ceiling) : Folio b.T :=
  ⟨b.spokes (residual a w), b.top D a o - b.sumLow a w⟩

structure PairOK (a : Spokes) (w : Offsets) : Prop extends b.Covers D a where
  lc : ∀ i, IsLocallyConstant (w i)
  le : ∀ i, a.Leaf i → w i ≤ a.spoke i

lemma seam_val (a : Spokes) (i) :
    (b.seam a i).val = Twist.pair (b.axis i) (b.axis a.root) (a.spoke i).seam := rfl

lemma lower_val (a : Spokes) (w : Offsets) (i) :
    b.lower a w i = Twist.pair (b.axis i) (b.axis a.root) (w i).seam := rfl

lemma lower_nonneg (a w i) : 0 ≤ b.lower a w i := (b.seam (ground a w) i).property

lemma sumLow_nonneg (a w) : 0 ≤ b.sumLow a w :=
  Finset.sum_nonneg fun _ _ => b.lower_nonneg ..

lemma lower_eq_zero {a w i} (hz : w i = 0) : b.lower a w i = 0 := by simp [lower_val, hz]

@[simp] lemma lower_zero (a i) : b.lower a 0 i = 0 := b.lower_eq_zero rfl
@[simp] lemma sumLow_zero (a) : b.sumLow a 0 = 0 := by simp [sumLow]

lemma lower_le_sumLow {a w i} (hi : a.Leaf i) : b.lower a w i ≤ b.sumLow a w :=
  Finset.single_le_sum (f := b.lower a w) (fun _ _ => b.lower_nonneg ..) (mem_blades.mpr hi)

@[simp] lemma pair_zero (a o) : b.pair D a 0 o = b.upper D a o := by
  simp [pair,upper]

lemma pair_mono (a w) : Monotone (b.pair D a w) :=
  fun _ _ e => Folio.le_of_subset (sub_le_sub_right ((b.top_le ..).mpr e) _) (by simp [pair])

variable {b D} {a a' : Spokes} {w w' : Offsets}

lemma Covers.pair_zero (h : b.Covers D a) : b.PairOK D a 0 :=
  ⟨h, fun _ => .const _, fun _ _ _ => Window.zero_le _⟩

namespace PairOK

variable (h : b.PairOK D a w)
include h

lemma groundOK : b.Covers D (ground a w) :=
  ⟨h.room,h.face,⟨h.valid.live,h.lc⟩⟩

lemma spoke (i) : (w i).Valid := h.groundOK.valid.spoke i

lemma residualOK : b.Covers D (residual a w) :=
  ⟨h.room,h.face,⟨h.valid.live, fun i => (h.valid.lc i).comp₂ (h.lc i) remainder⟩⟩

lemma residual_seam {i} (hi : a.Leaf i) :
    ((residual a w).spoke i).seam = (a.spoke i).seam - (w i).seam := by
  ext z
  change ((residual a w).spoke i).profile z = (a.spoke i).profile z - (w i).profile z
  rw [(h.residualOK.valid.spoke i).apply, (h.valid.spoke i).apply, (h.spoke i).apply]
  exact remainder_apply (h.le i hi _) _

lemma residual_val {i} (hi : a.Leaf i) :
    (b.seam (residual a w) i).val = (b.seam a i).val - b.lower a w i := by
  rw [seam_val, h.residual_seam hi]
  exact map_sub (Twist.pairHom ..) _ _

end PairOK

/-- Shrink both ceilings, allow face enlargement with offset zero on new leaves.
These conditions imply a folio comparison. -/
structure Advance (a : Spokes) (w : Offsets) (a' : Spokes) (w' : Offsets) : Prop where
  root : a.root = a'.root
  face : a.face ⊆ a'.face
  spoke (i) : a.Leaf i → a'.spoke i ≤ a.spoke i
  off (i) : a.Leaf i → w' i ≤ w i
  zero (i) : a'.Leaf i → ¬ a.Leaf i → w' i = 0

lemma seam_le (h : b.Covers D a) (h' : b.Covers D a') (r : a.root = a'.root)
    {i} (g : a'.spoke i ≤ a.spoke i) :
    (b.seam a' i).val ≤ (b.seam a i).val := by
  rw [seam_val,seam_val,r]
  apply OrderHomClass.monotone (Twist.pairHom ..)
  exact ((h'.valid.spoke i).profile_le (h.valid.spoke i)).mpr g

namespace Advance
variable (e : Advance a w a' w')
include e

lemma leaf {i} (hi : a.Leaf i) : a'.Leaf i := ⟨e.face hi.1, by rw [←e.root]; exact hi.2⟩

lemma blades_subset : blades a ⊆ blades a' :=
  fun _ hi => mem_blades.mpr (e.leaf (mem_blades.mp hi))

lemma le : a ≤ a' := Aster.le_root e.face e.root e.spoke

variable (h : b.PairOK D a w) (h' : b.PairOK D a' w')
include h h'

lemma lower_le {i} (hi : a.Leaf i) :
    b.lower a' w' i ≤ b.lower a w i :=
  seam_le h.groundOK h'.groundOK e.root (e.off i hi)

omit h h' in
lemma diff_sum :
    b.sumLow a w - b.sumLow a' w' = ∑ i ∈ blades a, (b.lower a w i - b.lower a' w' i) := by
  unfold sumLow
  rw [Finset.sum_sub_distrib]
  refine congrArg (_ - ·) (Finset.sum_subset e.blades_subset ?_).symm
  intro i hi hn
  exact b.lower_eq_zero (e.zero i (mem_blades.mp hi) (mt mem_blades.mpr hn))

lemma sumLow_le : b.sumLow a' w' ≤ b.sumLow a w := by
  rw [← sub_nonneg,e.diff_sum]
  exact Finset.sum_nonneg fun _ hi => sub_nonneg.mpr (e.lower_le h h' (mem_blades.mp hi))

lemma pair_le {o o'} (g : o ≤ o') :
    b.pair D a w o ≤ b.pair D a' w' o' := by
  have t := b.top_mono D a le_rfl e.root g
  refine ⟨sub_le_sub t (e.sumLow_le h h'), ?_⟩
  intro p hp
  obtain ⟨i,(hi : a.Leaf i),rfl⟩ := (b.mem_spokes _).mp hp
  refine ⟨_,b.seam_mem _ (e.leaf hi),?_⟩
  change b.top D a o - b.sumLow a w - _ ≤ b.top D a' o' - b.sumLow a' w' - _
  rw [h.residual_val hi,h'.residual_val (e.leaf hi),
    sub_sub_sub_comm, sub_sub_sub_comm (b.top D a' o')]
  apply sub_le_sub (sub_le_sub t (seam_le h.toCovers h'.toCovers e.root (e.spoke i hi)))
  rw [← sub_nonneg,sub_sub_sub_comm,sub_nonneg,e.diff_sum]
  exact Finset.single_le_sum (fun _ hj => sub_nonneg.mpr (e.lower_le h h' (mem_blades.mp hj)))
    (mem_blades.mpr hi)
end Advance

lemma upper_le_of_spoke (h : b.Covers D a) (h' : b.Covers D a')
    (r : a.root = a'.root) (f : a.face ⊆ a'.face)
    (s : ∀ i, a.Leaf i → a'.spoke i ≤ a.spoke i)
    {o o'} (g : o ≤ o') : b.upper D a o ≤ b.upper D a' o' := by
  have e : Advance a 0 a' 0 := ⟨r,f,s,fun _ _ => le_rfl,fun _ _ _ => rfl⟩
  simpa using e.pair_le h.pair_zero h'.pair_zero g

/-- Forget all offsets. -/
lemma PairOK.pair_le (h : b.PairOK D a w) (o) :
    b.pair D a w o ≤ b.upper D a o := by
  have e : Advance a w a 0 :=
    ⟨rfl,le_rfl,fun _ _ => le_rfl,fun _ _ _ => Window.zero_le _,fun _ _ _ => rfl⟩
  simpa using e.pair_le h h.toCovers.pair_zero (le_refl o)

/-- Sufficient fee for endpoint calculations on the interval. -/
structure Safe (D : Sheet C) (f : ℝ) (a : Spokes) (w : Offsets) : Prop where
  root : D.width a.root ≤ f
  cash (i) : a.Leaf i → ∀ s ∈ ({a.spoke i, w i, 0} : Set Spoke),
    D.width a.root + a.face.card * s.cash 1 (D.width i) ≤ f

open Filter in
lemma eventually_safe (D : Sheet C) (a w) :
    ∀ᶠ f in atTop, Safe D f a w := by
  have bound : ∀ᶠ f in atTop, ∀ i ∈ blades a, ∀ s ∈ ({a.spoke i, w i, 0} : Set Spoke),
      D.width a.root + a.face.card * s.cash 1 (D.width i) ≤ f := by
    rw [eventually_all_finset]
    intro i _
    rw [eventually_all_finite (by simp)]
    exact fun _ _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (D.width a.root),bound] with f hr hf
  exact ⟨hr,fun i hi => hf i (mem_blades.mpr hi)⟩

namespace Safe

variable {f : ℝ} (hf : Safe D f a w)
include hf

lemma pos : 0 < f := (D.width_pos _).trans_le hf.root

lemma mono {g} (h : f ≤ g) : Safe D g a w :=
  ⟨hf.root.trans h, fun i hi s hs => (hf.cash i hi s hs).trans h⟩

lemma smaller (r : a'.root = a.root) (fa : a'.face ⊆ a.face)
    (he : ∀ i, a'.Leaf i → ({a'.spoke i, w' i, 0} : Set Spoke) ⊆ {a.spoke i, w i, 0}) :
    Safe D f a' w' := by
  refine ⟨r ▸ hf.root, ?_⟩
  intro i hi s hs
  rw [r]
  refine le_trans ?_ (hf.cash i ⟨fa hi.1,r ▸ hi.2⟩ s (he i hi hs))
  gcongr
  exact s.cash_nonneg ..

lemma buffer_le : (D.ribbon a).buffer ≤ f - D.width a.root := by
  let q := (f - D.width a.root) / a.face.card
  have cp : 0 < (a.face.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr a.nonempty
  have qp : 0 ≤ q := div_nonneg (sub_nonneg.mpr hf.root) cp.le
  have qe : q * a.face.card = f - D.width a.root := div_mul_cancel₀ _ cp.ne'
  calc
    _ ≤ ∑ _ ∈ blades a, q := by
      apply Finset.sum_le_sum
      intro i hi
      apply (le_div_iff₀ cp).mpr
      rw [mul_comm,le_sub_iff_add_le']
      exact hf.cash i (mem_blades.mp hi) _ (Set.mem_insert _ _)
    _ ≤ q * a.face.card := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      gcongr
      exact Finset.erase_subset ..
    _ = _ := qe

lemma ceil : (D.ribbon a).ceil C ≤ f := by
  rw [Ribbon.ceil, D.ribbon_margin, zero_add, D.ribbon_star, D.ribbon_width]
  linarith [hf.buffer_le,D.width_pos a.root]

lemma floor : -f ≤ (D.ribbon a).floor C := by
  rw [Ribbon.floor, D.ribbon_margin, zero_add, D.ribbon_star, D.ribbon_width]
  linarith [hf.buffer_le]

lemma ground : Safe D f (ground a w) w := by
  refine hf.smaller rfl (Finset.Subset.refl _) ?_
  intro i hi s
  change s ∈ ({w i,w i,0} : Set Spoke) → s ∈ _
  simp only [Set.mem_insert_iff]
  tauto

end Safe

@[simp] lemma setWind_spoke_self (a : Spokes) (i) (s : Spoke) :
    (a.setWind i s).spoke i = s := a.setWind_wind_self ..

lemma setWind_spoke_ne (a : Spokes) {i j} (e : j ≠ i) (s : Spoke) :
    (a.setWind i s).spoke j = a.spoke j := a.setWind_wind_of_ne e _

lemma Covers.setWind_capsule (h : b.Covers D a) (i) {s : Spoke} (hs : IsLocallyConstant s) :
    b.Covers D (a.setWind i s) := by
  refine ⟨h.room,h.face,⟨h.valid.live,?_⟩⟩
  intro j
  obtain rfl | e := eq_or_ne j i
  · simpa using hs
  · rw [a.setWind_wind_of_ne e]
    exact h.valid.lc _

lemma PairOK.drop_covers (h : b.PairOK D a w) (i) :
    b.Covers D (a.setWind i (w i)) :=
  h.toCovers.setWind_capsule i (h.lc i)

lemma PairOK.drop_le (h : b.PairOK D a w) (i o) :
    b.upper D a o ≤ b.upper D (a.setWind i (w i)) o := by
  refine upper_le_of_spoke h.toCovers (h.drop_covers i) rfl (Finset.Subset.refl _) ?_ le_rfl
  intro j hj
  obtain rfl | e := eq_or_ne j i
  · simpa using h.le _ hj
  rw [setWind_spoke_ne _ e]

end BSD.P3.Raw.Cabin

end

/-!
## More moves on intervals

Fixing the root throughout, we can
* shrink any of the upper spokes, keeping offsets fixed (`Narrow`),
* shrink just one spoke (`Snip`, ignoring offsets),
* add a leaf with zero offset (`Attach`).

The degree-indexed comparisons on folios will correspond to maps
on the first cohomology slots.
-/

@[expose] public noncomputable section

namespace BSD.P3.Raw.Cabin

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Stars

structure Narrow (a : Spokes) (w : Offsets) (a' : Spokes) (w' : Offsets) : Prop where
  root : a.root = a'.root
  face : a.face = a'.face
  spoke (i) : a.Leaf i → a'.spoke i ≤ a.spoke i
  off (i) : a.Leaf i → w' i = w i

structure Snip (i : ℝ) (a a' : Spokes) : Prop where
  root : a.root = a'.root
  face : a.face = a'.face
  leaf : a.Leaf i
  le : a'.spoke i ≤ a.spoke i
  away (j) : a.Leaf j → j ≠ i → a'.spoke j = a.spoke j

structure Attach (i : ℝ) (a : Spokes) (w : Offsets) (a' : Spokes) (w' : Offsets) : Prop where
  root : a.root = a'.root
  face : a'.face = insert i a.face
  fresh : i ∉ a.face
  spoke (j) : a.Leaf j → a'.spoke j = a.spoke j
  off (j) : a.Leaf j → w' j = w j
  zero : w' i = 0

variable {C : Context} {b : Cabin C} {D : Sheet C}
  {a a' : Spokes} {w w' : Offsets} {i : ℝ}

namespace Narrow

lemma refl (a w) : Narrow a w a w :=
  ⟨rfl,rfl,fun _ _ => le_rfl,fun _ _ => rfl⟩

variable (e : Narrow a w a' w')
include e

lemma blades_eq : blades a = blades a' := by
  rw [blades,blades,e.face,e.root]

lemma leaf_iff (j) : a.Leaf j ↔ a'.Leaf j := by
  rw [←mem_blades,←mem_blades,e.blades_eq]

lemma advance : Advance a w a' w' :=
  ⟨e.root,e.face.le,e.spoke,fun j h => (e.off j h).le,fun j h n => (n ((e.leaf_iff j).mpr h)).elim⟩

lemma pair_le (h : b.PairOK D a w) (h' : b.PairOK D a' w') {o o'} (p : o ≤ o') :
    b.pair D a w o ≤ b.pair D a' w' o' :=
  e.advance.pair_le h h' p

lemma sumLow_eq (b : Cabin C) : b.sumLow a w = b.sumLow a' w' := by
  unfold sumLow
  rw [← e.blades_eq]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [lower_val,lower_val,e.root,e.off j (mem_blades.mp hj)]

lemma degree_eq (b : Cabin C) (D o) :
    (b.pair D a w o).d = (b.pair D a' w' o).d := by
  simp [pair,e.sumLow_eq,top,rise_apply,e.root]

end Narrow

namespace Snip

lemma setWind (hi : a.Leaf i) {s} (hs : s ≤ a.spoke i) :
    Snip i a (a.setWind i s) :=
  ⟨rfl,rfl,hi,by simpa,fun _ _ ne => setWind_spoke_ne a ne _⟩

variable (e : Snip i a a')
include e

lemma spoke (j) (hj : a.Leaf j) : a'.spoke j ≤ a.spoke j := by
  obtain rfl|ne := eq_or_ne j i
  · exact e.le
  exact (e.away j hj ne).le

lemma narrow (w) : Narrow a w a' w :=
  ⟨e.root,e.face,e.spoke,fun _ _ => rfl⟩

lemma leaf' : a'.Leaf i := ((e.narrow 0).leaf_iff i).mp e.leaf

lemma upper_le (h : b.Covers D a) (h' : b.Covers D a') (o) :
    b.upper D a o ≤ b.upper D a' o :=
  upper_le_of_spoke h h' e.root e.face.le e.spoke le_rfl

end Snip

namespace Attach

variable (e : Attach i a w a' w')
include e

lemma ne : i ≠ a.root := ne_of_mem_of_not_mem a.root_mem e.fresh |>.symm

lemma blades_eq : blades a' = insert i (blades a) := by
  rw [blades,e.face,← e.root,Finset.erase_insert_of_ne e.ne]

lemma notMem : i ∉ blades a := mt (fun h => (mem_blades.mp h).1) e.fresh

lemma leaf_iff (j) : a'.Leaf j ↔ j = i ∨ a.Leaf j := by
  rw [←mem_blades,←mem_blades,e.blades_eq,Finset.mem_insert]

lemma leaf : a'.Leaf i := (e.leaf_iff i).mpr (.inl rfl)

lemma advance : Advance a w a' w' := by
  refine ⟨e.root, ?_, fun j h => (e.spoke j h).le, fun j h => (e.off j h).le, ?_⟩
  · rw [e.face]
    exact Finset.subset_insert ..
  intro j hj n
  rw [((e.leaf_iff j).mp hj).resolve_right n,e.zero]

lemma pair_le (h : b.PairOK D a w) (h' : b.PairOK D a' w') (o) :
    b.pair D a w o ≤ b.pair D a' w' o :=
  e.advance.pair_le h h' le_rfl

lemma safe {f} (hf : Safe D f a' w') : Safe D f a w :=
  hf.smaller e.root e.advance.face fun j hj => by rw [e.spoke j hj,e.off j hj]

lemma sumLow_eq (b : Cabin C) : b.sumLow a w = b.sumLow a' w' := by
  unfold sumLow
  rw [e.blades_eq, Finset.sum_insert e.notMem,b.lower_eq_zero e.zero,zero_add]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [lower_val,lower_val,e.root,e.off j (mem_blades.mp hj)]

lemma degree_eq (b : Cabin C) (D o) :
    (b.pair D a w o).d = (b.pair D a' w' o).d := by
  simp [pair,e.sumLow_eq,top,rise_apply,e.root]

end Attach
end BSD.P3.Raw.Cabin

end
end OAI.NumberTheory.BirchSwinnertonDyer
