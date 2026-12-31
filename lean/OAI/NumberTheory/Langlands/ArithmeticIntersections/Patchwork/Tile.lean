module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Strand

/-!
# Tile order: restriction of good blocks by strands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open scoped Ac
open Measurements

variable {C : Ac.{0}} [Tensor C] {K : Canvas C}


structure Tile (v : K.Valid) extends Block K where
  good : toBlock.Good

namespace Tile

variable {v : K.Valid} {x y z : Tile v}

/-- Replace matrix but keep panels. -/
@[instance_reducible] def re (x : Tile v) (f : Mat x.lower.space x.upper.space) : Tile v :=
  ⟨⟨x.lower, x.upper, f⟩, .mk x.good.lower x.good.upper⟩

instance : Add (Tile v) :=
  ⟨fun x y => ⟨x.toBlock + y.toBlock, x.good.add y.good v⟩⟩

instance : Mul (Tile v) :=
  ⟨fun x y => ⟨x.toBlock * y.toBlock, x.good.mul y.good v⟩⟩

instance : One (Tile v) :=
  ⟨⟨⟨1, 1, .id _⟩, .mk (.one v) (.one v)⟩⟩

instance : Zero (Tile v) := ⟨re 1 0⟩

instance : Preorder (Tile v) where
  le x y := ∃ l u, Strand x.lower y.lower l ∧ Strand y.upper x.upper u ∧
    x.matrix = l ≫ₛ y.matrix ≫ₛ u
  le_refl x := ⟨_, _, .id v x.good.lower, .id v x.good.upper, by simp⟩
  le_trans x y z := by
    rintro ⟨l, u, hl, hu, ex⟩ ⟨m, t, hm, ht, ey⟩
    exact ⟨_, _, hl.seq v hm x.good.lower y.good.lower z.good.lower,
      ht.seq v hu z.good.upper y.good.upper x.good.upper, by simp [ex, ey]⟩

lemma le_of_zero (hx : x.matrix = 0) (y : Tile v) : x ≤ y :=
  ⟨_, _, .zero v x.good.lower y.good.lower, .zero v y.good.upper x.good.upper, by simp [hx]⟩

lemma mul_mono {w : Tile v} (hxy : x ≤ y) (hzw : z ≤ w) : x * z ≤ y * w := by
  obtain ⟨l, u, hl, hu, ex⟩ := hxy
  obtain ⟨m, t, hm, ht, ez⟩ := hzw
  refine ⟨_, _, hl.tensor v hm x.good.lower y.good.lower z.good.lower w.good.lower,
    hu.tensor v ht y.good.upper x.good.upper w.good.upper z.good.upper, ?_⟩
  change x.matrix ⊗ₛ z.matrix = _ ≫ₛ y.matrix ⊗ₛ w.matrix ≫ₛ _
  rw [Mat.tensor_seq, Mat.tensor_seq, ex, ez]

def Class (v : K.Valid) := Antisymmetrization (Tile v) (· ≤ ·)

instance : PartialOrder (Class v) := inferInstanceAs (PartialOrder (Antisymmetrization ..))

def q (x : Tile v) : Class v := toAntisymmetrization _ x

theorem q_le : q x ≤ q y ↔ x ≤ y := .rfl

theorem q_eq : q x = q y ↔ x ≤ y ∧ y ≤ x := le_antisymm_iff

namespace Class

@[elab_as_elim]
lemma ind {P : Class v → Prop} (a : Class v) (h : ∀ x, P (q x)) : P a :=
  Antisymmetrization.induction_on _ a h

def lift {β : Type*} [PartialOrder β] (f : Tile v → β) (h : Monotone f) : Class v → β :=
  Quotient.lift f fun _ _ e => le_antisymm (h e.1) (h e.2)

def op (f : Tile v → Tile v → Tile v)
    (h : ∀ {a b c d}, a ≤ c → b ≤ d → f a b ≤ f c d) : Class v → Class v → Class v :=
  Quotient.map₂ f fun _ _ e _ _ e' => ⟨h e.1 e'.1, h e.2 e'.2⟩

instance : Mul (Class v) := ⟨op _ mul_mono⟩

instance : One (Class v) := ⟨q 1⟩

instance : Zero (Class v) := ⟨q 0⟩

end Class

lemma q_zero (hx : x.matrix = 0) : q x = 0 :=
  q_eq.mpr ⟨le_of_zero hx _, le_of_zero rfl _⟩

lemma q_mul (x y : Tile v) : q (x * y) = q x * q y := rfl

lemma q_iso (x y : Tile v)
    {l : x.lower.space.Iso y.lower.space} {u : x.upper.space.Iso y.upper.space}
    (hl : Strand x.lower y.lower l.hom ∧ Strand y.lower x.lower l.inv)
    (hu : Strand x.upper y.upper u.hom ∧ Strand y.upper x.upper u.inv)
    (e : x.matrix ≫ₛ u.hom = l.hom ≫ₛ y.matrix) : q x = q y := by
  refine q_eq.mpr ⟨⟨_, _, hl.1, hu.2, ?_⟩, ⟨_, _, hl.2, hu.1, ?_⟩⟩
  · rw [← Mat.seq_assoc, ← e]
    simp
  · simp [e]

open Space.Iso in
instance : CommMonoidWithZero (Class v) where
  mul_assoc := by
    refine fun t => Class.ind t fun x => ?_
    refine fun t => Class.ind t fun y => ?_
    refine fun t => Class.ind t fun z => ?_
    exact q_iso ((x*y)*z) (x*(y*z))
      (Strand.assoc v x.good.lower y.good.lower z.good.lower)
      (Strand.assoc v x.good.upper y.good.upper z.good.upper)
      (assoc_nat x.matrix y.matrix z.matrix)
  mul_comm := by
    refine fun t => Class.ind t fun x => ?_
    refine fun t => Class.ind t fun y => ?_
    exact q_iso (x*y) (y*x)
      (Strand.braid v x.good.lower y.good.lower)
      (Strand.braid v x.good.upper y.good.upper)
      (braid_nat x.matrix y.matrix)
  one_mul := by
    refine fun t => Class.ind t fun x => ?_
    exact q_iso (1*x) (x)
      (Strand.lunit v x.good.lower)
      (Strand.lunit v x.good.upper)
      (lunit_nat x.matrix)
  mul_one := by
    refine fun t => Class.ind t fun x => ?_
    exact q_iso (x*1) (x)
      (Strand.runit v x.good.lower)
      (Strand.runit v x.good.upper)
      (runit_nat x.matrix)
  zero_mul t := Class.ind t fun x => q_zero (x := 0 * x) (Mat.zero_tensor _)
  mul_zero t := Class.ind t fun x => q_zero (x := x * 0) (Mat.tensor_zero _)

lemma add_matrix (x y : Tile v) : (x+y).matrix = x.matrix.pad y.matrix := rfl

lemma left_le_add (x y : Tile v) : x ≤ x + y :=
  ⟨_, _, .inl v x.good.lower y.good.lower, .fst v x.good.upper y.good.upper,
    by rw [add_matrix, Mat.pad_fst, Mat.inl_fst_seq]⟩

lemma drop_right (hy : y.matrix = 0) : q (x+y) = q x :=
  q_eq.mpr ⟨⟨_, _, .fst v x.good.lower y.good.lower, .inl v x.good.upper y.good.upper,
    by simp [add_matrix, Mat.pad, hy]⟩, left_le_add x y⟩

lemma right_le_add (x y : Tile v) : y ≤ x + y :=
  ⟨_, _, .inr v x.good.lower y.good.lower, .snd v x.good.upper y.good.upper,
    by rw [add_matrix, Mat.pad_snd, Mat.inr_snd_seq]⟩

lemma drop_left (hx : x.matrix = 0) : q (x+y) = q y :=
  q_eq.mpr ⟨⟨_, _, .snd v x.good.lower y.good.lower, .inr v x.good.upper y.good.upper,
    by simp [add_matrix, Mat.pad, hx]⟩, right_le_add x y⟩

end Tile

namespace Panel

structure Bit (X : Panel K) where
  tag : X.space.abc → Bool
  held : K.guard.pull tag ≤ X.state

namespace Bit

variable {X Y : Panel K} (p : Bit X) (q : Bit Y)
variable (f : Bool → Mat X.space Y.space)

omit [Tensor C] in
def stitch : Mat X.space Y.space :=
  fun i j => if p.tag i = q.tag j then f (p.tag i) i j else 0

omit [Tensor C] in
lemma stitch_ne {i j} (h : stitch p q f i j ≠ 0) : p.tag i = q.tag j ∧ f (p.tag i) i j ≠ 0 := by
  by_cases ht : p.tag i = q.tag j <;> simp_all [stitch]

lemma strand_stitch (hf : ∀ b, Strand X Y (f b)) (v : K.Valid) (hx : X.Good) (hy : Y.Good) :
    Strand X Y (stitch p q f) := by
  refine Strand.make v hx hy ?_ ?_ ?_ ?_
  · exact fun i j j' h h' => (hf _).row (stitch_ne p q f h).2 (stitch_ne p q f h').2
  · intro i i' j h h'
    obtain ⟨e, H⟩ := stitch_ne p q f h
    obtain ⟨e', H'⟩ := stitch_ne p q f h'
    rw [e] at H
    rw [e'] at H'
    exact (hf _).col H H'
  · intro i j h
    rw [stitch, ite_eq_left (stitch_ne p q f h).1]
    exact (hf _).cost _ _
  · intro I _ l r h
    have he (i : Bool) (g : I → I) (hg : ∀ j, p.tag (l (g j)) = i) :
        (X.state.pull l).pull g = (Y.state.pull r).pull g := by
      rw [← State.pull_comp, ← State.pull_comp]
      refine (hf i).state _ _ fun j => ?_
      rw [← hg j]
      exact (stitch_ne p q f (h _)).2
    apply le_antisymm
    · refine (hx.state.pull l).glue (hy.state.pull r) (p.tag ∘ l) ?_ fun _ _ e => (he _ _ e).le
      have : p.tag ∘ l = q.tag ∘ r := funext fun j => (stitch_ne p q f (h j)).1
      rw [this, State.pull_comp]
      exact State.pull_mono r q.held
    · refine (hy.state.pull r).glue (hx.state.pull l) (p.tag ∘ l) ?_ fun _ _ e => (he _ _ e).ge
      rw [State.pull_comp]
      exact State.pull_mono l p.held

end Bit
end Panel

namespace Tile

variable {v : K.Valid} {x y z : Tile v}

structure Mark (x : Tile v) where
  lower : x.lower.Bit
  upper : x.upper.Bit
  match_tag {i j} : x.matrix i j ≠ 0 → lower.tag i = upper.tag j

namespace Mark

variable (p : Mark x) (r : Mark y)

@[instance_reducible] def cut (b : Bool) : Tile v :=
  x.re fun i j => if p.lower.tag i = b then x.matrix i j else 0

lemma cut_apply (b : Bool) (i j) :
    (p.cut b).matrix i j = if p.lower.tag i = b then x.matrix i j else 0 := rfl

open Panel.Bit in
lemma le (h : ∀ b, p.cut b ≤ r.cut b) : x ≤ y := by
  have h' (b : Bool) : ∃ l u, Strand x.lower y.lower l ∧ Strand y.upper x.upper u ∧
      (p.cut b).matrix = l ≫ₛ (r.cut b).matrix ≫ₛ u := h b
  choose l u hl hu he using h'
  refine ⟨_, _, strand_stitch p.lower r.lower l hl v x.good.lower y.good.lower,
    strand_stitch r.upper p.upper u hu v y.good.upper x.good.upper, Mat.ext fun i j => ?_⟩
  by_cases e : p.lower.tag i = p.upper.tag j
  swap
  · rw [not_ne_iff.mp (mt p.match_tag e)]
    symm
    by_contra hn
    obtain ⟨k, h₁, h₂⟩ := Mat.seq_ne hn
    obtain ⟨m, h₃, h₄⟩ := Mat.seq_ne h₂
    exact e (((stitch_ne _ _ _ h₁).1.trans (r.match_tag h₃)).trans (stitch_ne _ _ _ h₄).1)
  have : x.matrix i j = (p.cut (p.lower.tag i)).matrix i j := by simp [cut_apply]
  rw [this, he, Mat.seq_apply, Mat.seq_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [stitch]
  split
  next htag =>
    congr 1
    rw [Mat.seq_apply, Mat.seq_apply]
    apply Finset.sum_congr rfl
    intro m _
    rw [cut_apply, ite_eq_left htag.symm, stitch]
    by_cases hm : y.matrix k m = 0
    · simp [hm]
    rw [← r.match_tag hm, ← htag, ite_eq_left e]
  next htag =>
    simp [Mat.seq_apply, cut_apply, Ne.symm htag]

lemma eq (h : ∀ b, q (p.cut b) = q (r.cut b)) : q x = q y :=
  q_eq.mpr ⟨le p r fun b => q_le.mp (h b).le, le r p fun b => q_le.mp (h b).ge⟩

end Mark
end Tile
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
