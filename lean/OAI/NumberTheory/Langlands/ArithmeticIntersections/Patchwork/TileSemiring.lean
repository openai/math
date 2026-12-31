module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Tile
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# The commutative semiring of block classes

Binary markers glue comparisons; this gives all the sum/distributive
identities in the antisymmetrization of tile restriction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open scoped Ac
open Measurements

variable {C : Ac.{0}} [Tensor C] {K : Canvas C}

namespace Panel.Bit

omit [Tensor C] in
@[instance_reducible] def const (X : Panel K) (b : Bool) : X.Bit :=
  ⟨fun _ => b, by rw [State.pull_const]; exact bot_le⟩

variable {X Y : Panel K}

@[instance_reducible] def sum (p : X.Bit) (r : Y.Bit)
    (v : K.Valid) (hx : X.Good) (hy : Y.Good) : (X.sum Y).Bit where
  tag := Sum.elim p.tag r.tag
  held := by
    apply (v.guard.pull _).glue_sum ((hx.sum hy v).state)
    · rw [sum_state]
      exact Mosaic.tag_le ..
    · rw [sum_state, Mosaic.paste_inl, ← State.pull_comp]
      exact p.held
    · rw [sum_state, Mosaic.paste_inr, ← State.pull_comp]
      exact r.held

@[instance_reducible] def mul (p : X.Bit) (Y : Panel K) : (X * Y).Bit where
  tag := p.tag ∘ Prod.fst
  held := by
    rw [State.pull_comp, mul_state]
    exact le_sup_of_le_left (State.pull_mono _ p.held)

end Panel.Bit

namespace Tile

variable {v : K.Valid} {x y z : Tile v}

lemma re_congr (x : Tile v) {f g} (e : f = g) : x.re f = x.re g := congrArg _ e

lemma mul_matrix (x y : Tile v) : (x*y).matrix = x.matrix ⊗ₛ y.matrix := rfl

namespace Mark

open CategoryTheory.Langlands

@[instance_reducible] def const (x : Tile v) (b : Bool) : x.Mark :=
  ⟨.const _ b, .const _ b, fun _ => rfl⟩

@[instance_reducible] def add (p : x.Mark) (r : y.Mark) : (x+y).Mark where
  lower := p.lower.sum r.lower v x.good.lower y.good.lower
  upper := p.upper.sum r.upper v x.good.upper y.good.upper
  match_tag := by
    rw [add_matrix]
    rintro (i|i) (j|j) h
    · rw [Mat.pad_inl_inl] at h
      exact p.match_tag (by intro e; simp [e] at h)
    · exact (h (Mat.pad_inl_inr ..)).elim
    · exact (h (Mat.pad_inr_inl ..)).elim
    · rw [Mat.pad_inr_inr] at h
      exact r.match_tag (by intro e; simp [e] at h)

@[instance_reducible] def mul (p : x.Mark) (y : Tile v) : (x*y).Mark where
  lower := p.lower.mul y.lower
  upper := p.upper.mul y.upper
  match_tag {i j} h := by
    exact p.match_tag fun e => h (by rw [mul_matrix, Mat.tensor_apply, e, zero_tMap])

lemma cut_const (x : Tile v) (b : Bool) : (const x b).cut b = x :=
  re_congr x (g := x.matrix) <| Mat.ext fun _ _ => ite_eq_left rfl

lemma cut_const_zero (x : Tile v) {a b : Bool} (h : a ≠ b) :
    ((const x a).cut b).matrix = 0 := Mat.ext fun _ _ => ite_eq_right h

lemma cut_add (p : x.Mark) (r : y.Mark) (b : Bool) :
    (p.add r).cut b = p.cut b + r.cut b := by
  refine re_congr (x+y) (f := ((p.add r).cut b).matrix) (g := (p.cut b + r.cut b).matrix) ?_
  refine Mat.ext ?_
  rintro (i|i) (j|j) <;> rw [cut_apply, add_matrix, add_matrix]
  · rw [Mat.pad_inl_inl, Mat.pad_inl_inl, cut_apply]
    change (if p.lower.tag i = b then _ else _) = _
    split <;> simp
  · rw [Mat.pad_inl_inr, Mat.pad_inl_inr, ite_self]
  · rw [Mat.pad_inr_inl, Mat.pad_inr_inl, ite_self]
  · rw [Mat.pad_inr_inr, Mat.pad_inr_inr, cut_apply]
    change (if r.lower.tag i = b then _ else _) = _
    split <;> simp

lemma cut_mul (p : x.Mark) (y : Tile v) (b : Bool) :
    (p.mul y).cut b = p.cut b * y := by
  refine re_congr (x*y) (f := ((p.mul y).cut b).matrix) (g := (p.cut b * y).matrix) ?_
  refine Mat.ext fun i j => ?_
  rw [cut_apply, mul_matrix, mul_matrix, Mat.tensor_apply, Mat.tensor_apply, cut_apply]
  change (if p.lower.tag i.1 = b then _ else _) = _
  split <;> simp

/-- Left marked true, right false. -/
@[instance_reducible] def halves (x y : Tile v) : (x+y).Mark :=
  (const x true).add (const y false)

lemma halves_left (x y : Tile v) : q ((halves x y).cut true) = q x := by
  rw [halves, cut_add, cut_const, drop_right (cut_const_zero _ (by decide))]

lemma halves_right (x y : Tile v) : q ((halves x y).cut false) = q y := by
  rw [halves, cut_add, cut_const, drop_left (cut_const_zero _ (by decide))]

end Mark

open Mark

lemma add_mono {w : Tile v} (hxy : x ≤ y) (hzw : z ≤ w) : x + z ≤ y + w := by
  apply Mark.le (halves x z) (halves y w)
  rintro (_|_) <;> rw [← q_le]
  · rw [halves_right, halves_right]; exact hzw
  · rw [halves_left, halves_left]; exact hxy

instance : Add (Class v) := ⟨Class.op _ add_mono⟩

lemma q_add (x y : Tile v) : q (x+y) = q x + q y := rfl

lemma split_q (p : x.Mark) : q x = q (p.cut true) + q (p.cut false) := by
  refine Mark.eq p (halves (p.cut true) (p.cut false)) ?_
  rintro (_|_)
  · rw [halves_right]
  · rw [halves_left]

namespace Class

lemma q_add_assoc (x y z : Tile v) : q (x+y+z) = q (x+(y+z)) := by
  rw [split_q ((halves x y).add (const z false)), cut_add, cut_add,
    drop_right (cut_const_zero _ (by decide)), cut_const, q_add, halves_left, halves_right]
  rfl

lemma q_add_comm (x y : Tile v) : q (x+y) = q (y+x) := by
  rw [split_q ((const x false).add (const y true)), cut_add, cut_add,
    drop_left (cut_const_zero _ (by decide)), drop_right (cut_const_zero _ (by decide)),
    cut_const, cut_const]
  rfl

lemma q_right_distrib (x y z : Tile v) : q ((x+y)*z) = q (x*z+y*z) := by
  rw [split_q ((halves x y).mul z), cut_mul, cut_mul, q_mul, q_mul, halves_left, halves_right]
  rfl

instance : CommSemiring (Class v) where
  add_assoc a b c := ind a fun x => ind b fun y => ind c fun z => q_add_assoc x y z
  add_comm a b := ind a fun x => ind b fun y => q_add_comm x y
  zero_add a := ind a fun x => drop_left (x := 0) (y := x) rfl
  add_zero a := ind a fun x => drop_right (x := x) (y := 0) rfl
  nsmul := nsmulRec
  right_distrib a b c := ind a fun x => ind b fun y => ind c fun z => q_right_distrib x y z
  left_distrib a b c := by
    rw [mul_comm, mul_comm a, mul_comm a c]
    exact ind a fun x => ind b fun y => ind c fun z => q_right_distrib y z x

end Class

section Count

open scoped Classical
variable {a : Abc}

structure Count (v : K.Valid) (a : Abc) where
  state : State K.data a
  mosaic : Mosaic K.guard state
  bit (f : a → Bool) : K.guard.pull f ≤ state

namespace Count

variable (c : Count v a)

@[instance_reducible] def panel : Panel K :=
  .of K ⟨a, tUnit C⟩ 0 c.state

lemma state_panel : c.panel.state = c.state := Panel.state_of ..

lemma good : c.panel.Good :=
  ⟨v.unit, by rw [state_panel]; exact c.mosaic⟩

/-- Counting tile, representing n·1 where n is the alphabet size. -/
@[instance_reducible] def tile : Tile v :=
  ⟨⟨c.panel, c.panel, .id _⟩, .mk c.good c.good⟩

@[instance_reducible] def part (t : Finset a) : Tile v :=
  c.tile.re fun i j => if i ∈ t then Mat.id _ i j else 0

lemma part_apply (t : Finset a) (i j : a) :
    (c.part t).matrix i j = if i ∈ t then (if i = j then aid _ else 0) else 0 := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma q_part_singleton (i : a) : q (c.part {i}) = 1 := by
  let u : Mat 1 c.panel.space := Mat.jump (fun _ => i) (aid _)
  let d : Mat c.panel.space 1 := fun j _ => if j = i then aid _ else 0
  have hu : Strand 1 c.panel u :=
    Strand.jump_of_score v (.one v) c.good
      (fun _ _ _ => rfl)
      ((Panel.one_state).trans (State.pull_const c.panel.state i).symm)
      (fun _ => rfl) (v.id v.unit)
  have hd : Strand c.panel 1 d := by
    refine Strand.graph v c.good (.one v) (l := fun _ : Unit => i) (r := fun _ => ())
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by rw [State.pull_const, State.pull_const]) ?_ ?_
    · intro _
      change K.allows (if i = i then aid _ else 0) (0 - 0)
      rw [ite_eq_left rfl, sub_self]
      exact v.id v.unit
    · intro j _ hj
      exact ⟨(), (of_not_not fun e => hj (ite_eq_right e)).symm, rfl⟩
  have e : u ≫ₛ d = .id _ := by
    refine Mat.ext fun j k => ?_
    rw [Space.Iso.id_one_apply]
    simp [u, d, Mat.jump_seq_apply]
    rfl
  have f : (c.part {i}).matrix = d ≫ₛ u := by
    let : Unique (1 : Space C).abc := inferInstanceAs (Unique Unit)
    refine Mat.ext fun j k => ?_
    rw [part_apply, Mat.seq_apply, Fintype.sum_unique]
    by_cases h : j = i
    · subst j
      simp [u, d, Mat.jump]
      rfl
    · simp [u, d, h]
  change _ = q 1
  refine q_eq.mpr ⟨⟨_, _, hd, hu, ?_⟩, ⟨_, _, hu, hd, ?_⟩⟩
  · change _ = d ≫ₛ Mat.id _ ≫ₛ u
    rw [Mat.id_seq, f]
  · rw [f, Mat.seq_assoc, e, Mat.seq_id, e]
    rfl

@[instance_reducible] def mark (t : Finset a) (f : a → Bool) : (c.part t).Mark :=
  let b : c.panel.Bit := ⟨f, (c.bit f).trans c.state_panel.ge⟩
  ⟨b, b, fun {i j} h => by
    have : i = j := by by_contra e; exact h (by simp [part_apply, e])
    rw [this]⟩

lemma mark_cut (t : Finset a) (f : a → Bool) (b : Bool) :
    (c.mark t f).cut b = c.part (t.filter (fun i => f i = b)) := by
  refine re_congr c.tile (f := ((c.mark t f).cut b).matrix)
    (g := (c.part (t.filter (fun i => f i = b))).matrix) ?_
  refine Mat.ext fun i j => ?_
  rw [cut_apply, part_apply, part_apply]
  change (if f i = b then _ else _) = _
  by_cases h : f i = b <;> simp [h]
  rfl

lemma q_part (t : Finset a) : q (c.part t) = t.card := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using q_zero (x := c.part ∅) (Mat.ext fun _ _ => by simp [part_apply])
  | @insert i t hi ih =>
    let f (j : a) := decide (j ≠ i)
    have t₁ : (insert i t).filter (fun j => f j = true) = t := by
      ext j; by_cases h : j = i <;> simp [f, h, hi]
    have t₂ : (insert i t).filter (fun j => f j = false) = {i} := by
      ext j; by_cases h : j = i <;> simp [f, h]
    rw [split_q (c.mark _ f), mark_cut, mark_cut, t₁, t₂, ih, q_part_singleton,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]

lemma q_tile : q c.tile = Fintype.card a := by
  have : c.part Finset.univ = c.tile :=
    re_congr c.tile (g := c.tile.matrix) (Mat.ext fun i _ => ite_eq_left (Finset.mem_univ i))
  rw [← this, q_part, Finset.card_univ]

end Count
end Count
end Tile
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
