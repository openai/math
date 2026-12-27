module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Layout

/-!
# Splitting off lane coordinates

In both the shrink and port layouts, cells are first encoded as (tag,site).
Tags and some auxiliary coordinates Z (part of site) are encoded in the
bits of the high lanes, leaving residual lanes. For old grids, each slot
descends to a permutation of sites. This still respects shifts in the
residual lanes; changes of tag and of Z only depend on old base.

No finite-size conditions on Z/tag until later; the LaneShift and Index
language is that of `Grid` and `Layout`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle

open Rows
variable {q : ℕ} {S : Shape q}

/-! ## Coordinate splittings -/

structure Plane (S : Shape q) (Tag Z : Type) [AddCommGroup Tag] [AddCommGroup Z] where
  t : ℕ
  axes : Binary S.h ≃+ Tag × Z × Binary t


variable {Tag Z : Type} [AddCommGroup Tag] [AddCommGroup Z]

def bitPair {n t r : ℕ} (h : n = t+r) : Binary n ≃+ Binary t × Binary r :=
  let cut : Fin n ≃ Fin t ⊕ Fin r := Fintype.equivOfCardEq (by simpa using h)
  { (cut.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow ..) with
    map_add' := fun _ _ => rfl }

def bitBlock (k r : ℕ) : Binary (k*r) ≃+ (Fin k → Binary r) :=
  let cell : Fin (k*r) ≃ Fin k × Fin r := Fintype.equivOfCardEq (by simp)
  { (cell.arrowCongr (Equiv.refl _)).trans (Equiv.curry ..) with
    map_add' := fun _ _ => rfl }

def newPlane {t a b : ℕ} (e : Binary a ≃+ Tag) (f : Binary b ≃+ Z)
    (h : S.h = a + (b+t)) : Plane S Tag Z where
  t := t
  axes := (bitPair h).trans (e.prodCongr ((bitPair rfl).trans
    (f.prodCongr (AddEquiv.refl _))))

namespace Plane

variable (p : Plane S Tag Z)

abbrev Lane := Binary p.t × Binary q
abbrev Site := (S.B × Z) × p.Lane

/-- Image of old address. -/
def cut : S.Cell ≃ Tag × p.Site where
  toFun v :=
    let a := p.axes v.2.1
    (a.1, (v.1,a.2.1), a.2.2, v.2.2)
  invFun y :=
    let x := y.2
    (x.1.1, p.axes.symm (y.1,x.1.2,x.2.1), x.2.2)
  left_inv v := by simp
  right_inv y := by simp

lemma cut_shift : ShiftEq (Binary q) p.cut := fun _ _ => rfl

def tag (v : S.Cell) := (p.cut v).1
def site (v : S.Cell) := (p.cut v).2
def cell (k : Tag) (x : p.Site) : S.Cell := p.cut.symm (k,x)

@[simp] lemma cell_inv (v : S.Cell) : p.cell (p.tag v) (p.site v) = v :=
  p.cut.symm_apply_apply v

@[simp] lemma tag_cell (k : Tag) (x : p.Site) : p.tag (p.cell k x) = k :=
  congrArg Prod.fst (p.cut.apply_symm_apply (k,x))

@[simp] lemma site_cell (k : Tag) (x : p.Site) : p.site (p.cell k x) = x :=
  congrArg Prod.snd (p.cut.apply_symm_apply (k,x))

@[simp] lemma base_cell (k : Tag) (x : p.Site) : (p.cell k x).1 = x.1.1 := rfl

@[simp] lemma base_site (v : S.Cell) : (p.site v).1.1 = v.1 := rfl

@[simp] lemma tag_shift (v : S.Cell) (u : Binary q) : p.tag (shift v u) = p.tag v := rfl

lemma site_shift : ShiftEq (Binary q) p.site := fun _ _ => rfl

lemma cell_shift (k : Tag) : ShiftEq (Binary q) (p.cell k) := fun _ _ => rfl

lemma site_surj : Function.Surjective p.site := fun x => ⟨_, p.site_cell 0 x⟩

end Plane

/-! ## Old walks. Using slots as signed colors (either direction). -/

variable (g : Grid S)

def rev (s : S.Slot) : S.Slot := (!s.1,s.2)

def walk (s : S.Slot) : Equiv.Perm S.Cell :=
  if s.1 then (g.step s.2).symm else g.step s.2

@[simp] lemma walk_out (c : Fin S.d) : walk g (false,c) = g.step c := rfl
@[simp] lemma walk_in (c : Fin S.d) : walk g (true,c) = (g.step c).symm := rfl

@[simp] lemma rev_rev (s : S.Slot) : rev (rev s) = s := by simp [rev]
lemma walk_rev (s : S.Slot) : walk g (rev s) = (walk g s).symm := by
  rcases s with ⟨_|_,c⟩ <;> rfl

lemma walk_respects (s : S.Slot) : ShiftEq S.Lane (walk g s) := by
  rcases s with ⟨_|_,c⟩
  · exact g.respects c
  · exact (g.respects c).symm

def nbr (s : S.Slot) : Equiv.Perm S.B :=
  rowEquiv (walk g s) (walk_respects g s)
def offset (s : S.Slot) (b : S.B) : S.Lane := (walk g s (b,0)).2

@[simp] lemma base_walk (s : S.Slot) (v : S.Cell) : (walk g s v).1 = nbr g s v.1 :=
  (rowMap_row (walk_respects g s) v).symm

lemma walk_eq (s : S.Slot) (v : S.Cell) :
    walk g s v = (nbr g s v.1,offset g s v.1 + v.2) :=
  Rows.apply_eq (walk_respects g s) v

@[simp] lemma nbr_rev (s : S.Slot) : nbr g (rev s) = (nbr g s).symm := by
  rcases s with ⟨_|_,c⟩ <;> rfl

lemma nbr_ne (s : S.Slot) (b : S.B) : nbr g s b ≠ b := by
  rcases s with ⟨_|_,c⟩
  · exact g.base_diff c b
  · exact fun h => g.base_diff c b (((g.base c).symm_apply_eq).mp h).symm

def dart (s : S.Slot) (v : S.Cell) : S.Arc := (g.inc s v).2

@[simp] lemma dart_color (s : S.Slot) (v : S.Cell) : (dart g s v).1 = s.2 := rfl
@[simp] lemma place_dart (s : S.Slot) (v : S.Cell) : g.place (s.1,dart g s v) = v :=
  g.place_inc s v
@[simp] lemma place_dart_far (s : S.Slot) (v : S.Cell) :
    g.place (!s.1,dart g s v) = walk g s v := by
  rcases s with ⟨_|_,c⟩ <;> rfl

lemma dart_shift (s : S.Slot) : ShiftEq (Binary q) (dart g s) :=
  fun v u => congrArg Prod.snd (g.shift_inc s v u)

/-! ## Projected walks -/

namespace Plane

variable (p : Plane S Tag Z) (g : Grid S)

def tOff (s : S.Slot) (b : S.B) : Tag :=
  (p.axes (offset g s b).1).1

def zOff (s : S.Slot) (b : S.B) : Z :=
  (p.axes (offset g s b).1).2.1

def lOff (s : S.Slot) (b : S.B) : p.Lane :=
  ((p.axes (offset g s b).1).2.2,(offset g s b).2)

@[simp] lemma tag_walk (s : S.Slot) (v : S.Cell) :
    p.tag (walk g s v) = p.tOff g s v.1 + p.tag v := by
  rw [walk_eq]
  change (p.axes (_ + _)).1 = _
  rw [map_add]; rfl

def hop (s : S.Slot) : Equiv.Perm p.Site where
  toFun x :=
    let b := x.1.1
    ((nbr g s b,p.zOff g s b + x.1.2),p.lOff g s b + x.2)
  invFun x :=
    let b := (nbr g s).symm x.1.1
    ((b,-p.zOff g s b + x.1.2),-p.lOff g s b + x.2)
  left_inv x := by simp
  right_inv x := by simp

lemma hop_eq (s : S.Slot) (x : p.Site) :
    p.hop g s x = ((nbr g s x.1.1,p.zOff g s x.1.1 + x.1.2),p.lOff g s x.1.1 + x.2) :=
  rfl

@[simp] lemma base_hop (s : S.Slot) (x : p.Site) :
    (p.hop g s x).1.1 = nbr g s x.1.1 := rfl

@[simp] lemma z_hop (s : S.Slot) (x : p.Site) :
    (p.hop g s x).1.2 = p.zOff g s x.1.1 + x.1.2 := rfl

lemma diff (s : S.Slot) (x : p.Site) : (p.hop g s x).1 ≠ x.1 :=
  fun h => nbr_ne g s x.1.1 (congrArg Prod.fst h)

lemma hop_respects (s : S.Slot) : ShiftEq p.Lane (p.hop g s) :=
  fun _ _ => Prod.ext rfl (add_assoc ..).symm

lemma hop_shift (s : S.Slot) : ShiftEq (Binary q) (p.hop g s) :=
  fun _ _ => Prod.ext rfl (Prod.ext rfl (add_assoc ..).symm)

@[simp] lemma site_walk (s : S.Slot) (v : S.Cell) :
    p.site (walk g s v) = p.hop g s (p.site v) := by
  rw [walk_eq]
  simp [site,cut]
  rfl

lemma hop_rev (s : S.Slot) : p.hop g (rev s) = (p.hop g s).symm := by
  apply Equiv.ext
  intro x
  obtain ⟨v,rfl⟩ := p.site_surj x
  apply (p.hop g s).injective
  rw [← site_walk, ← site_walk, walk_rev]
  simp

lemma site_step (c : Fin S.d) (v : S.Cell) :
    p.site (g.step c v) = p.hop g (false,c) (p.site v) :=
  p.site_walk g (false,c) v

end Plane

/-! ## Padding grids to exact degree

A collection of `Strand` colors (full permutations respecting lane shifts).
Used both for port restoration (bypass plus expander colors) and for
shrinking (colors indexed by old color and retained supply label).
-/

structure Strand (S : Shape q) where
  step : Equiv.Perm S.Cell
  respects : ShiftEq S.Lane step
  diff : ∀ v, (step v).1 ≠ v.1

structure Padding (I : Type) (d : ℕ) where
  slot : I ↪ Fin d
  get : Fin d → I
  leftInv : Function.LeftInverse get slot

namespace Padding
variable {I : Type}

theorem exists_of_card [Fintype I] [Nonempty I] {d : ℕ} (h : Fintype.card I ≤ d) :
    Nonempty (Padding I d) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (h.trans_eq (Fintype.card_fin d).symm)
  obtain ⟨g,hg⟩ := f.injective.hasLeftInverse
  exact ⟨⟨f,g,hg⟩⟩

variable (pad : Padding I S.d) (s : I → Strand S)

def grid : Grid S where
  step c := (s (pad.get c)).step
  respects c := (s (pad.get c)).respects
  diff c := (s (pad.get c)).diff

@[simp] lemma step_slot (i : I) :
    (pad.grid s).step (pad.slot i) = (s i).step :=
  congrArg (fun j => (s j).step) (pad.leftInv i)

end Padding

/-! ## Counting -/

/-- Convenience: for estimating fiber size, encode each object by a tag
of bounded type, such that value of f and tag together distinguish objects. -/
lemma fiber_bound {α β σ : Type} [Fintype σ] (f : α → β) (tag : α → σ)
    (h : ∀ x y, f x = f y → tag x = tag y → x = y) (b : β) :
    Nat.card {x // f x = b} ≤ Fintype.card σ := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun x => tag x.1) ?_
  intro x y htag
  exact Subtype.ext (h x y (x.2.trans y.2.symm) htag)

lemma fiber_bound_one {α β : Type} (f : α → β) (h : Function.Injective f) (b : β) :
    Nat.card {x // f x = b} ≤ 1 := by
  simpa using fiber_bound f (fun _ => ()) (fun _ _ hxy _ => h hxy) b

/-! ## Row format -/

namespace Plane
variable (p : Plane S Tag Z)

abbrev SiteRow := (S.B × Z) × Binary p.t

def unrow : p.SiteRow × Binary q ≃ p.Site := Equiv.prodAssoc ..

lemma unrow_shift : ShiftEq (Binary q) p.unrow := fun _ _ => rfl

end Plane

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle
