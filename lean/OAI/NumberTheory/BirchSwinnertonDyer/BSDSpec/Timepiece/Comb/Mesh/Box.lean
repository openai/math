module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh.Pinch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Biproduct

/-!
# Joint tests after grading
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb.Mesh

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Filter Topology
open scoped Classical
variable {C D : Type*} [Category* C] [Abelian C] [Length C]
  [Category* D] [Abelian D] [Length D]
  {X : C} {Y : D} {I : Type}
open Keys Function

variable {E F : Type}

/-- Entries supported on the indicated axes and in A. -/
@[expose] def Localized (e : E ↪ I) (A : Subring (End X)) (x : LM I (End X)) : Prop :=
  ∃ y : LM E (End X), x = onAxes e y ∧ ∀ i j, y.entry i j ∈ A

/--
Three early equations in a primary and an auxiliary variable (true and false),
one late equation on the primary. Finite input rectangle `s × t`; early outputs tested
on `u × t`; late output on `s × t`.
-/
structure Box (E F : Type) where
  s : Finset (Cell E)
  t : Finset (Cell F)
  u : Finset (Cell E)

@[expose] def cat : Cell E × Cell F ≃ Cell (E ⊕ F) :=
  (Equiv.sumArrowEquivProdArrow ..).symm

section
variable {A : Type*} [Ring A]

lemma cat_inl (y : LM E A) (i j : Cell E) (p q : Cell F) :
    (onAxes .inl y).entry (cat (i,p)) (cat (j,q)) = if p = q then y.entry i j else 0 := by
  rw [LM.entry_onAxes, show Off .inl (cat (i,p)) (cat (j,q)) ↔ p = q from ?_]
  · rfl
  constructor
  · intro h
    exact funext fun k => h (.inr k) (by rintro ⟨_,⟨⟩⟩)
  · rintro rfl (k|k) h
    · exact (h ⟨k, rfl⟩).elim
    · rfl

lemma cat_inr (y : LM F A) (i j : Cell E) (p q : Cell F) :
    (onAxes .inr y).entry (cat (i,p)) (cat (j,q)) = if i = j then y.entry p q else 0 := by
  rw [LM.entry_onAxes, show Off .inr (cat (i,p)) (cat (j,q)) ↔ i = j from ?_]
  · rfl
  constructor
  · intro h
    exact funext fun k => h (.inl k) (by rintro ⟨_,⟨⟩⟩)
  · rintro rfl (k|k) h
    · rfl
    · exact (h ⟨k, rfl⟩).elim

end

abbrev Eqn := Option Bool
abbrev Coeff := Eqn × Bool

namespace Box

variable (b : Box E F)

abbrev Out := ((Eqn × b.u) × b.t) ⊕ (b.s × b.t)
abbrev In := (Bool × b.s) × b.t

@[expose] def stencil : Stencil (E ⊕ F) (Option Eqn × Bool) b.Out b.In where
  row := Sum.elim (fun o => cat (o.1.2, o.2)) (fun o => cat (o.1, o.2))
  col i := cat (i.1.2, i.2)
  label r i := (Sum.elim (fun o => some o.1.1) (fun _ => none) r, i.1.1)

@[expose] def tests (x : Coeff → LM I (End X)) (y : LM I (End X)) :
    Option Eqn × Bool → LM I (End X)
  | (some r,p) => x (r,p)
  | (none,true) => y
  | (none,false) => 0

@[expose] def table (x : Coeff → LM (E ⊕ F) (End X)) (y : LM (E ⊕ F) (End X)) :=
  b.stencil.test (tests x y)

@[expose] def null (x : Coeff → LM (E ⊕ F) (End X)) (y : LM (E ⊕ F) (End X)) : ℝ :=
  nullity (b.table x y)

@[expose] def cost (x : Coeff → LM (E ⊕ F) (End X)) (y : LM (E ⊕ F) (End X)) : ℝ :=
  b.null x 0 - b.null x y

/-- Product formula in one box. -/
@[expose] def Factor (x : Coeff → LM (E ⊕ F) (End X)) (y : LM (E ⊕ F) (End X)) : Prop :=
  b.cost x y * b.cost (X := X) 0 1 = b.cost x 1 * b.cost 0 y

variable {A B : Subring (End X)}

private lemma cost_axes (h : Independent A B)
    (a : Coeff → LM E (End X)) (c : LM F (End X))
    (ha : ∀ i m n, (a i).entry m n ∈ A) (hc : ∀ m n, c.entry m n ∈ B) :
    let early := Matrix.of fun j : Eqn × b.u => fun i : Bool × b.s =>
      (a (j.1,i.1)).entry j.2 i.2
    let late (d : LM F (End X)) := Matrix.of fun l k : b.t => d.entry l k
    b.cost (fun i => onAxes .inl (a i)) (onAxes .inr c) * len X =
      visible (fun i => (true,i)) early * matrixRank len (late c) := by
  intro early late
  let x : Coeff → LM (E ⊕ F) (End X) := fun i => onAxes .inl (a i)
  have e d (hd : ∀ i j, d.entry i j ∈ B) :
      (Nat.card b.t * nullity early - b.null x (onAxes .inr d)) * len X =
        visible (fun i => (true,i)) early * matrixRank len (late d) := by
    rw [← h, null]
    · congr 3
      ext r p
      rcases r with ⟨j,k⟩|⟨i,l⟩
      · simp [table, x, stencil, Stencil.test, tests, cat_inl, joint, early]
      · rcases p with ⟨⟨_|_,_⟩,_⟩ <;>
          simp [table, stencil, Stencil.test, tests, cat_inr, joint, late]
    · intro j i; exact ha ..
    · intro l k; exact hd ..
  have z := e 0 (by simp)
  rw [map_zero, (zero_rank _).mpr (by simp [late]), mul_zero, sub_mul, sub_eq_zero] at z
  rw [cost, ← e c hc, sub_mul, sub_mul, z]

private lemma null_empty (e : len X = 0) (x : Coeff → LM (E ⊕ F) (End X)) (y : LM (E ⊕ F) (End X)) :
    b.null x y = 0 := by
  rw [null, nullity_len]
  exact le_antisymm ((len_kernel_le _).trans (by rw [rows_len, e, mul_zero])) (len_nonneg _)

lemma factor (h : Independent A B) {x : Coeff → LM (E ⊕ F) (End X)} {y : LM (E ⊕ F) (End X)}
    (hx : ∀ i, Localized .inl A (x i)) (hy : Localized .inr B y) :
    b.Factor x y := by
  unfold Factor
  by_cases e : len X = 0
  · simp [cost, null_empty _ e]
  choose a ha da using hx
  obtain ⟨c,rfl,dc⟩ := hy
  rw [funext ha]
  have z (i : Coeff) (m n : Cell E) : (0 : LM E (End X)).entry m n ∈ A := by simp
  have w (m n : Cell F) : (1 : LM F (End X)).entry m n ∈ B := by
    rw [LM.entry_one]
    split
    · exact B.one_mem
    · exact B.zero_mem
  rw [show (0 : Coeff → LM (E ⊕ F) (End X)) = fun _ => onAxes .inl 0 from
    funext fun _ => (map_zero _).symm, ← map_one (onAxes (.inr : F ↪ E ⊕ F) (A := End X))]
  apply mul_right_cancel₀ (mul_ne_zero e e)
  rw [mul_mul_mul_comm, mul_mul_mul_comm (b.cost _ (onAxes _ 1)) (b.cost _ (onAxes .inr c)),
    cost_axes b h a c da dc, cost_axes b h (fun _ => 0) 1 z w,
    cost_axes b h a 1 da w, cost_axes b h (fun _ => 0) c z dc]
  ring

variable (g : Loupe X Y) (k f : Keys (E ⊕ F) (End X))

omit [Length C] in
private lemma tests_map {C' : Type*} [Category* C'] [Abelian C'] {Z : C'}
    (x : Coeff → LM I (End X)) (y : LM I (End X))
    (p : LM I (End X) → LM I (End Z)) (z : p 0 = 0) :
    p ∘ tests x y = tests (p ∘ x) (p y) := by
  funext ⟨i,k⟩
  cases i <;> cases k <;> first | rfl | exact z

private lemma fixed_zero : k.Fixed g f 0 := by
  constructor
  · intro; simp [Triangular]
  · intro; rw [grade_zero]; exact Commute.zero_right _

private lemma match_zero : k.Match g f 0 := ⟨fixed_zero .., fixed_zero ..⟩
lemma tendsto (c : ∀ a d, Commute (k.cut a) (f.cut d))
    {x : Coeff → LM (E ⊕ F) (End X)} {y : LM (E ⊕ F) (End X)}
    (mx : ∀ i, k.Match g f (x i)) (my : k.Match g f y) :
    Tendsto (fun l => b.null (f.pinch l ∘ x) (f.pinch l y)) g.u
      (𝓝 (b.null (k.grade g.lim ∘ x) (k.grade g.lim y))) := by
  have h : ∀ i, k.Match g f (tests x y i)
    | (none,true) => my
    | (none,false) => match_zero ..
    | (some _,_) => mx _
  have r := b.stencil.limit g f (tests x y)
  rw [← b.stencil.rank_eq c h] at r
  simp only [tests_map _ _ _ (grade_zero ..),
    tests_map _ _ _ (f.pinch_fixed (fun _ => Commute.zero_right _) _)] at r
  unfold null nullity
  rw [g.len_eq]
  exact tendsto_const_nhds.sub r

private lemma fixed_one : k.Fixed g f 1 := by
  constructor
  · intro; rw [Triangular, one_mul, sub_mul, one_mul, k.idem, sub_self]
  · intro; rw [grade_one]; exact Commute.one_right _

lemma factor_grade (c : ∀ a d, Commute (k.cut a) (f.cut d))
    {x : Coeff → LM (E ⊕ F) (End X)} {y : LM (E ⊕ F) (End X)}
    (mx : ∀ i, k.Match g f (x i)) (my : k.Match g f y)
    (h : Independent A B)
    (hx : ∀ i l, Localized .inl A (f.pinch l (x i)))
    (hy : ∀ l, Localized .inr B (f.pinch l y)) :
    b.Factor (k.grade g.lim ∘ x) (k.grade g.lim y) := by
  have z : k.Match g f 0 := ⟨fixed_zero .., fixed_zero ..⟩
  have w : ∀ i, k.Match g f ((0 : Coeff → _) i) := fun _ => z
  have pz (l) : f.pinch l 0 = 0 := f.pinch_fixed (fun _ => Commute.zero_right _) l
  have cz (l) : f.pinch l ∘ (0 : Coeff → _) = 0 := funext fun _ => pz l
  have gz : k.grade g.lim ∘ (0 : Coeff → _) = 0 := funext fun _ => grade_zero ..
  have po (l) : f.pinch l 1 = 1 := f.pinch_fixed (fun _ => Commute.one_right _) l
  have o : k.Match g f 1 := ⟨fixed_one .., fixed_one ..⟩
  have u := ((b.tendsto g k f c mx z).sub (b.tendsto g k f c mx my)).mul
    ((b.tendsto g k f c w z).sub (b.tendsto g k f c w o))
  have v := ((b.tendsto g k f c mx z).sub (b.tendsto g k f c mx o)).mul
    ((b.tendsto g k f c w z).sub (b.tendsto g k f c w my))
  simp only [cz, pz, gz, po, grade_zero, grade_one] at u v
  exact tendsto_nhds_unique_of_eventuallyEq u v
    (.of_forall fun l => b.factor h (fun i => hx i l) (hy l))

end Box

end BSDSpec.Timepiece.Comb.Mesh

/-!
# From finite boxes to Laurent series
-/

namespace BSDSpec.Timepiece.Comb.Mesh

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
open FM Function


private lemma len_le [Length C] (a : X ⟶ Y) (b : X ⟶ Z)
    (h : ∀ v, ap a v = 0 → ap b v = 0) :
    len (kernel a) ≤ len (kernel b) ∧
    (len (kernel b) = len (kernel a) → ∀ v, ap b v = 0 → ap a v = 0) := by
  have e : kernel.ι a ≫ b = 0 := by
    apply ap_ext; intro v
    rw [ap_comp]; simp
    exact h _ ((FM.kernel_iff _ _).mpr ⟨v,rfl⟩)
  have : Mono (kernel.lift _ _ e) := mono_of_mono_fac (kernel.lift_ι ..)
  refine ⟨len_le_of_mono (kernel.lift _ _ e), ?_⟩
  intro eq
  have s : Epi (kernel.lift _ _ e) := by
    rw [← rk_eq_len_target_iff, eq, rk_eq_len_source_iff]
    infer_instance
  intro v hv
  obtain ⟨w,rfl⟩ := (FM.kernel_iff _ _).mp hv
  obtain ⟨u,rfl⟩ := (FM.epi_iff_surjective _).mp s w
  rw [← ap_comp _ (kernel.ι b), kernel.lift_ι]
  exact (FM.kernel_iff _ _).mpr ⟨u,rfl⟩

variable {E F : Type}

@[expose] def solves {I : Type} (x : Coeff → LM I (End X)) (w : Bool → Series I X) : Prop :=
  ∀ r, (x (r,true)).act (w true) + (x (r,false)).act (w false) = 0

namespace Box

variable (b : Box E F)

private def feed (v : El (Rows b.In X)) (p : Bool) : Series (E ⊕ F) X :=
  ∑ i : b.s × b.t, Series.single (cat (i.1,i.2)) (ap (biproduct.π _ ((p,i.1),i.2)) v)

private lemma feed_act (v : El (Rows b.In X)) (z : Bool → LM (E ⊕ F) (End X)) (j) :
    ((z true).act (b.feed v true) + (z false).act (b.feed v false)) j = ∑ i : b.In,
      ap ((z i.1.1).entry j (cat (i.1.2,i.2))).asHom (ap (biproduct.π _ i) v) := by
  simp [feed, Fintype.sum_prod_type]
  rfl

private lemma feed_onto (z : Bool → Series (E ⊕ F) X)
    (h : ∀ r i k, z r (cat (i,k)) ≠ 0 → i ∈ b.s ∧ k ∈ b.t) :
    ∃ v, b.feed v = z := by
  use tuple _ (fun i => z i.1.1 (cat (i.1.2,i.2)))
  funext r
  ext j
  simp only [feed, Series.sum_apply, Series.single_apply, ap_π_tuple]
  by_cases ne : z r j ≠ 0
  · obtain ⟨⟨p,q⟩,rfl⟩ := cat.surjective j
    obtain ⟨hp,hq⟩ := h r p q ne
    rw [Finset.sum_eq_single_of_mem ((⟨p,hp⟩,⟨q,hq⟩) : b.s × b.t) (Finset.mem_univ _)]
    · simp
    · rintro ⟨i,k⟩ - hik
      rw [_root_.ite_eq_right]
      intro e
      cases cat.injective e
      exact hik rfl
  · simp only [not_ne_iff] at ne
    rw [ne]
    apply Finset.sum_eq_zero
    intro i _
    split
    · subst j; exact ne
    · rfl

@[expose] def Fits (x : Coeff → LM (E ⊕ F) (End X)) : Prop :=
  ∀ i ∈ b.s, ∀ k ∈ b.t, ∀ r j l,
    (x r).entry (cat (j,l)) (cat (i,k)) ≠ 0 → j ∈ b.u ∧ l ∈ b.t

variable {x : Coeff → LM (E ⊕ F) (End X)} {y : LM (E ⊕ F) (End X)}


private lemma left (v : El (Rows b.In X)) (r) (m : b.u) (n : b.t) :
    ((x (r,true)).act (b.feed v true) + (x (r,false)).act (b.feed v false)) (cat (m,n)) =
    ap (biproduct.π _ (.inl ((r,m),n))) (ap (block (b.table x y)) v) := by
  rw [feed_act b v (fun p => x (r,p)), block, ap_π_matrix]
  rfl

private lemma right (v : El (Rows b.In X)) (m : b.s) (n : b.t) :
    (y.act (b.feed v true)) (cat (m,n)) =
    ap (biproduct.π _ (.inr (m,n))) (ap (block (b.table x y)) v) := by
  rw [block, ap_π_matrix]
  rw [← add_zero (y.act _), ← LM.act_zero (b.feed v false)]
  exact b.feed_act v (fun p => tests x y (none,p)) (cat (m,n))

private lemma vanishes {v : El (Rows b.In X)}
    (hx : solves x (b.feed v)) (hy : y.act (b.feed v true) = 0) :
    ap (block (b.table x y)) v = 0 := by
  apply biproduct_ext
  rintro (⟨⟨r,m⟩,n⟩|⟨m,n⟩)
  · rw [← left, hx, Series.zero_apply, map_zero]
  · rw [← right, hy, Series.zero_apply, map_zero]

private lemma detects (fit : b.Fits x) {v : El (Rows b.In X)}
    (h : ap (block (b.table x y)) v = 0) :
    solves x (b.feed v) := by
  intro r
  ext j
  obtain ⟨⟨m,n⟩,rfl⟩ := cat.surjective j
  rw [Series.zero_apply]
  by_cases ok : m ∈ b.u ∧ n ∈ b.t
  · exact (b.left (y := y) v r ⟨m,ok.1⟩ ⟨n,ok.2⟩).trans (by rw [h, map_zero])
  · rw [feed_act b v (fun p => x (r,p))]
    apply Finset.sum_eq_zero
    rintro ⟨⟨p,i⟩,k⟩ -
    rw [not_ne_iff.mp (mt (fit i i.property k k.property (r,p) m n) ok)]
    change ap (0 : X ⟶ X) _ = _
    simp

variable [Length C]

private lemma cost_zero (fit : b.Fits x)
    (kill : ∀ z, solves x z → y.act (z true) = 0) :
    b.cost x y = 0 := by
  rw [cost, sub_eq_zero, null, null, nullity_len, nullity_len]
  apply le_antisymm
  · exact (len_le _ _ (fun _ hv =>
      b.vanishes (b.detects fit hv) (kill _ (b.detects fit hv)))).1
  · exact (len_le _ _ (fun _ hv =>
      b.vanishes (b.detects fit hv) (LM.act_zero _))).1

lemma table_zero (h : b.Factor x y) (fit : b.Fits x)
    (z : Bool → Series (E ⊕ F) X) (ne : z true ≠ 0)
    (sub : ∀ r i k, z r (cat (i,k)) ≠ 0 → i ∈ b.s ∧ k ∈ b.t)
    (early : solves x z)
    (kill : ∀ w, solves x w → y.act (w true) = 0) :
    ∀ r c, b.table 0 y r c = 0 := by
  have pos : b.cost x 1 ≠ 0 := by
    obtain ⟨v,rfl⟩ := b.feed_onto z sub
    rw [cost, Ne, sub_eq_zero, null, null, nullity_len, nullity_len]
    intro eq
    have hv : ap (block (b.table x 1)) v = 0 :=
      (len_le _ _ (fun _ hu => b.vanishes (b.detects fit hu) (LM.act_zero _))).2 eq _
        (b.vanishes early (LM.act_zero _))
    apply ne; ext j
    rw [Series.zero_apply]
    obtain ⟨⟨m,n⟩,rfl⟩ := cat.surjective j
    by_contra fail
    obtain ⟨hm,hn⟩ := sub true m n fail
    have := b.right (x := x) (y := 1) v ⟨m,hm⟩ ⟨n,hn⟩
    rw [hv, map_zero, LM.act_one] at this
    exact fail this
  rw [Factor, b.cost_zero fit kill, zero_mul, eq_comm, mul_eq_zero_iff_left pos,
    cost, sub_eq_zero, null, null, nullity, nullity, sub_right_inj] at h
  rw [← zero_rank, ← h, zero_rank]
  rintro (r|r) ⟨⟨_|_,_⟩,_⟩ <;> exact LM.entry_zero ..

end Box

variable [Length C]

/-- Every column is finite, and entries zero across spectator cells. -/
@[expose] def BoundedColumn (x : LM (E ⊕ F) (End X)) : Prop :=
  (∀ j, Set.Finite {i | x.entry i j ≠ 0}) ∧
  ∀ i k j l, x.entry (cat (j,l)) (cat (i,k)) ≠ 0 → l = k

/-- If the box identity holds and a nonzero early PP subgroup is annihilated,
the whole late operator is zero. -/
lemma force {x : Coeff → LM (E ⊕ F) (End X)} {y : LM (E ⊕ F) (End X)}
    (box : ∀ b : Box E F, b.Factor x y) (boundedColumn : ∀ r, BoundedColumn (x r))
    (z : Bool → Series (E ⊕ F) X) (ne : z true ≠ 0) (fin : ∀ r, Set.Finite {j | z r j ≠ 0})
    (early : solves x z) (kill : ∀ w, solves x w → y.act (w true) = 0) :
    y = 0 := by
  ext row col
  obtain ⟨⟨i,k⟩,rfl⟩ := cat.surjective col
  obtain ⟨⟨j,l⟩,rfl⟩ := cat.surjective row
  have finite := Set.finite_iUnion fin
  let s := insert j (insert i (finite.toFinset.image fun a => (cat.symm a).1))
  let t := insert l (insert k (finite.toFinset.image fun a => (cat.symm a).2))
  let u := s.biUnion fun p => t.biUnion fun q => Finset.univ.biUnion fun r =>
    ((boundedColumn r).1 (cat (p,q))).toFinset.image (fun a => (cat.symm a).1)
  let b : Box E F := ⟨s,t,u⟩
  have fit : b.Fits x := by
    intro p hp q hq r m n h
    cases (boundedColumn r).2 p q m n h
    refine ⟨Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_biUnion.mpr ⟨_,hq,Finset.mem_biUnion.mpr
      ⟨r,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,Set.Finite.mem_toFinset _ |>.mpr h, ?_⟩⟩⟩⟩, hq⟩
    simp
  rw [LM.entry_zero]
  refine b.table_zero (box b) fit z ne ?_ early kill
    (.inr (⟨j,by simp [b,s]⟩,⟨l,by simp [b,t]⟩)) ((true,⟨i,by simp [b,s]⟩), ⟨k,by simp [b,t]⟩)
  intro r p q h
  have he := finite.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨r,h⟩)
  constructor <;> exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨_,he,by simp⟩))

end BSDSpec.Timepiece.Comb.Mesh

end OAI.NumberTheory.BirchSwinnertonDyer
