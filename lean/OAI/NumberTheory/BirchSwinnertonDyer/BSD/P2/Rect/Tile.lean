module
public import OAI.NumberTheory.BirchSwinnertonDyer.Unary
import Mathlib.Tactic.Abel

/-! Geometry of lattice squares and critical representatives. -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C] [Preadditive C]

section
variable {P : Type*} [Lattice P] {a b c d e f : P}

theorem Tile.refl (h : a ≤ b) : Tile a b a b := ⟨inf_eq_right.mpr h, sup_eq_left.mpr h⟩

theorem Tile.trans (t : Tile a b c d) (u : Tile c d e f) : Tile a b e f := by
  constructor
  · calc
      b ⊓ e = (b ⊓ d) ⊓ e := by rw [inf_eq_left.mpr t.bd]
      _ = a := by rw [inf_assoc, u.inf_eq, t.inf_eq]
  · calc
      b ⊔ e = b ⊔ (c ⊔ e) := by rw [sup_eq_right.mpr u.ac]
      _ = f := by rw [← sup_assoc,t.sup_eq,u.sup_eq]

end

variable {P : Type*} [AddCommGroup P] [Lattice P] {a b c d e f : P}

/-- Off each other: disjoint effective increments. -/
def Off (p q : P) : Prop := p ⊓ q = 0

theorem Off.left (h : Off a b) : 0 ≤ a := le_trans (le_of_eq h.symm) inf_le_left
theorem Off.right (h : Off a b) : 0 ≤ b := le_trans (le_of_eq h.symm) inf_le_right

theorem Off.symm (h : Off a b) : Off b a := (inf_comm _ _).trans h

theorem Off.mono_left (h : Off a b) (hc : 0 ≤ c) (ca : c ≤ a) : Off c b :=
  le_antisymm ((inf_le_inf ca le_rfl).trans (le_of_eq h)) (le_inf hc h.right)
theorem Off.mono_right (h : Off a b) (hc : 0 ≤ c) (cb : c ≤ b) : Off a c :=
  (h.symm.mono_left hc cb).symm
theorem Off.mono (h : Off a b) (hc : 0 ≤ c) (ca : c ≤ a) (hd : 0 ≤ d) (db : d ≤ b) : Off c d :=
  (h.mono_left hc ca).mono_right hd db

variable [IsOrderedAddMonoid P]

theorem Off.sup_eq_add (h : Off a b) : a ⊔ b = a + b := by
  simpa [show a ⊓ b = 0 from h] using inf_add_sup a b

theorem Off.sup_right (h : Off a b) (k : Off a c) : Off a (b ⊔ c) := by
  let := AddCommGroup.toDistribLattice P
  unfold Off at *
  rw [inf_sup_left, h, k, sup_idem]

theorem Off.add_right (h : Off a b) (k : Off a c) : Off a (b + c) := by
  refine le_antisymm ?_ (le_inf h.left (add_nonneg h.right k.right))
  have sc : a ⊓ (b + c) ≤ c := calc
    _ ≤ (a + c) ⊓ (b + c) := inf_le_inf_right _ (le_add_of_nonneg_right k.right)
    _ = c := by rw [← inf_add, show a ⊓ b = 0 from h, zero_add]
  exact (le_inf inf_le_left sc).trans (le_of_eq k)

theorem Off.add_left (h : Off a c) (k : Off b c) : Off (a + b) c := (h.symm.add_right k.symm).symm

namespace Tile

theorem sum (t : Tile a b c d) : a + d = b + c := by rw [← t.inf_eq, ← t.sup_eq, inf_add_sup]

theorem diff (t : Tile a b c d) : d - c = b - a := by
  rw [sub_eq_sub_iff_add_eq_add,add_comm d,t.sum]

theorem off (t : Tile a b c d) : Off (b - a) (c - a) := by
  unfold Off; rw [← inf_sub, t.inf_eq, sub_self]

theorem add (t : Tile a b c d) (p : P) : Tile (a+p) (b+p) (c+p) (d+p) :=
  ⟨by rw [← inf_add,t.inf_eq], by rw [← sup_add,t.sup_eq]⟩

theorem sub (t : Tile a b c d) (p : P) : Tile (a-p) (b-p) (c-p) (d-p) :=
  ⟨by rw [← inf_sub,t.inf_eq], by rw [← sup_sub,t.sup_eq]⟩

theorem reflect (t : Tile a b c d) (p : P) : Tile (p-d) (p-c) (p-b) (p-a) :=
  ⟨by rw [← sub_sup,t.flip.sup_eq], by rw [← sub_inf,t.flip.inf_eq]⟩

theorem of_off (o : Off (b - a) (c - a)) (dif : d - c = b - a) : Tile a b c d := by
  have i : b ⊓ c = a := sub_eq_zero.mp ((inf_sub ..).trans o)
  refine ⟨i, ?_⟩
  rw [sub_eq_sub_iff_add_eq_add, add_comm d] at dif
  have h := inf_add_sup b c
  rw [i,← dif] at h
  exact add_left_cancel h

theorem of_le (t : Tile a b c d) (u : Tile a b e f) (h : c ≤ e) : Tile c d e f := by
  apply of_off
  · rw [t.diff]
    exact u.off.mono_right (sub_nonneg.mpr h) (sub_le_sub_left t.ac _)
  · rw [t.diff,u.diff]

theorem sup (t : Tile a b c d) (u : Tile a b e f) : Tile a b (c ⊔ e) (d ⊔ f) := by
  let := AddCommGroup.toDistribLattice P
  constructor
  · rw [inf_sup_left,t.inf_eq,u.inf_eq,sup_idem]
  · rw [← t.sup_eq,← u.sup_eq,sup_sup_sup_comm b c b e,sup_idem]

end Tile

theorem Off.tile_add (o : Off (b - a) c) : Tile a b (a + c) (b + c) :=
  Tile.of_off (by simpa) (by abel)

theorem Off.tile_sub (o : Off (b - a) c) : Tile (a - c) (b - c) a b := by
  simpa using o.tile_add.sub c

variable {W : Type*} [AddCommGroup W] [Lattice W] [Mass P W] [IsOrderedAddMonoid W] {o : W}

-- use the same assumptions in width lemmas

/-- Width gain. -/
theorem gain {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {W : Type*} [AddCommGroup W] [Lattice W] [Mass P W] [IsOrderedAddMonoid W]
    (o : W) (a b : P) :
    mass (b-a) = (mass b + o) - (mass a + o) := by simp

theorem width_add {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {W : Type*} [AddCommGroup W] [Lattice W] [Mass P W] [IsOrderedAddMonoid W]
    (o : W) (a p : P) :
    mass (a+p) + o = mass a + o + mass p := by rw [map_add]; abel

theorem width_sub {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {W : Type*} [AddCommGroup W] [Lattice W] [Mass P W] [IsOrderedAddMonoid W]
    (o : W) (a p : P) :
    mass (a-p) + o = mass a + o - mass p := by rw [map_sub]; abel

theorem width_mono {P : Type*} [AddCommGroup P] [Lattice P] {a b : P} [IsOrderedAddMonoid P]
    {W : Type*} [AddCommGroup W] [Lattice W] [Mass P W] [IsOrderedAddMonoid W]
    (o : W) (h : a ≤ b) : mass a + o ≤ mass b + o :=
  add_le_add_left (mass.monotone' h) _

theorem width_mp (wa : 0 ≤ mass a + o) (h : a ≤ b) : 0 ≤ mass b + o :=
  wa.trans (width_mono _ h)

theorem cap_iff {a b : P} :
    mass (b-a) = (mass a + o)⁻ ↔ mass b + o = (mass a + o)⁺ := by
  rw [gain o, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add.mp (posPart_sub_negPart _)]

theorem cap_iff' {a b : P} :
    mass (b-a) = (mass b + o)⁺ ↔ mass a + o = -(mass b + o)⁻ := by
  rw [gain o, sub_eq_iff_eq_add, add_comm _ (mass a + o), ← sub_eq_iff_eq_add, eq_comm]
  rw [show ∀ x : W, x - x⁺ = -x⁻ from fun x => by rw [sub_eq_iff_eq_add, neg_add_eq_sub, posPart_sub_negPart]]

/-- A choice function for fresh increments (needed to make strict
objectwise choices stable in changing families). -/
structure Pad (P : Type*) [AddCommGroup P] [Lattice P]
    {W : Type*} [AddCommGroup W] [Lattice W] [Mass P W] where
  fill : P → W → P
  off {p w} : 0 ≤ p → 0 ≤ w → Off p (fill p w)
  exact_mass {p w} : 0 ≤ p → 0 ≤ w → mass (fill p w) = w

namespace Pad
variable (f : Pad P)

def repSlot (o : W) {a b : P} (h : a ≤ b) : RepSlot o a b :=
  let u := f.fill (b-a) (mass a + o)⁻
  let v := f.fill (b-a) (mass a + o)⁺
  have s := sub_nonneg.mpr h
  { r := a+u-v
    s := b+u-v
    c := a+u
    d := b+u
    fromSlot := (f.off s (negPart_nonneg _)).tile_add
    fromRep := Off.tile_sub (by simpa [v] using f.off s (posPart_nonneg (mass a + o)))
    critical := by
      unfold v u
      rw [width_sub, width_add, f.exact_mass s (posPart_nonneg _),
        f.exact_mass s (negPart_nonneg _), ← sub_eq_iff_eq_add.mp (posPart_sub_negPart _),
        sub_self] }

def zoom (o : W) : Zoom P o where
  atSlot := f.repSlot o
  top a := a + f.fill 0 (mass a + o)⁻
  le_top _ := le_add_of_nonneg_right (f.off le_rfl (negPart_nonneg _)).right
  cap _ := by simpa using f.exact_mass (p := 0) le_rfl (negPart_nonneg _)

end Pad

variable [Flexible P]

theorem fresh {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    {W : Type*} [AddCommGroup W] [Lattice W] [Mass P W] [IsOrderedAddMonoid W]
    [Flexible P] {p : P} {w : W} (hp : 0 ≤ p) (hw : 0 ≤ w) : ∃ q : P, Off p q ∧ mass q = w :=
  let ⟨q,_,m,h⟩ := Flexible.fresh p hp w hw
  ⟨q,h,m⟩

instance : Nonempty (Pad P) := by
  classical
  refine ⟨⟨fun p w => (fresh (posPart_nonneg p) (posPart_nonneg w)).choose, ?_, ?_⟩⟩
  · intro p w hp _
    have h := (fresh (posPart_nonneg p) (posPart_nonneg w)).choose_spec.1
    simpa only [posPart_eq_self.mpr hp] using h
  · intro p w _ hw
    exact (fresh (posPart_nonneg p) (posPart_nonneg w)).choose_spec.2.trans
      (posPart_eq_self.mpr hw)

instance : Nonempty (Zoom P o) := ⟨(Classical.ofNonempty : Pad P).zoom o⟩

theorem exists_cap (o : W) (a : P) :
    ∃ b, a ≤ b ∧ mass b + o = (mass a + o)⁺ :=
  let z : Zoom P o := Classical.ofNonempty
  ⟨_,z.le_top a,cap_iff.mp (z.cap a)⟩

theorem exists_zero_below {b : P} (w : 0 ≤ mass b + o) :
    ∃ a, a ≤ b ∧ mass a + o = 0 := by
  obtain ⟨q,h,m⟩ := fresh (p := (0 : P)) le_rfl w
  exact ⟨b-q, sub_le_self _ h.right, by rw [width_sub,m,sub_self]⟩

/-- A section/complementary section square at a nonnegative-width bottom. -/
theorem critical_tile (h : a ≤ b) (w : 0 ≤ mass a + o) :
    ∃ r s, Tile r s a b ∧ mass r + o = 0 := by
  obtain ⟨q,g,m⟩ := fresh (sub_nonneg.mpr h) w
  exact ⟨_,_,g.tile_sub,by rw [width_sub,m,sub_self]⟩

theorem fresh_wide (o : W) (a : P) {p : P} (hp : 0 ≤ p) :
    ∃ q, Off p q ∧ 0 ≤ mass (a+q) + o := by
  obtain ⟨q,g,m⟩ := fresh hp (negPart_nonneg (mass a + o))
  exact ⟨q,g,by
    rw [width_add, m, ← sub_eq_iff_eq_add.mp (posPart_sub_negPart _)]
    exact posPart_nonneg _⟩

theorem wide_tile (o : W) (h : a ≤ b) :
    ∃ c d, Tile a b c d ∧ 0 ≤ mass c + o := by
  obtain ⟨q,g,w⟩ := fresh_wide o a (sub_nonneg.mpr h)
  exact ⟨_,_,g.tile_add,w⟩

omit [Flexible P] in
theorem cut_width [Fine P] (h : a ≤ b) {x : W} (xa : mass a + o ≤ x) (xb : x ≤ mass b + o) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ mass c + o = x := by
  obtain ⟨q,g,m,l⟩ := Fine.cut _ (sub_nonneg.mpr h) _ (sub_nonneg.mpr xa)
    (by rw [gain o]; exact sub_le_sub xb le_rfl)
  exact ⟨a+q, le_add_of_nonneg_right g, le_sub_iff_add_le'.mp l,
    by rw [width_add,m]; abel⟩

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
