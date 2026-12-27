module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Embedding
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Thermal laws

An elementary sentence in the unbased theory of a geometry. Each such
law concerns matrices evaluated on windows of the lattice, with copies
of an arbitrary array as input and output sorts. Crucially, the condition
uses no tensors, and the estimate scales.

We start with a small API for copies and matrices in additive categories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Preadditive Limits

namespace BSD.H2

universe u v u' v'

section
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]

inductive Copies (A : C) : ℕ → C → Type (max u v)
| one : Copies A 1 A
| more {n B E} (b : Copies A n B) (s : SumFrame A B E) : Copies A (n + 1) E

namespace Copies

variable {A B E : C} {m n : ℕ}

theorem pos (a : Copies A m B) : 0 < m := by cases a <;> simp

@[simp] def image (F : C ⥤ D) [F.Additive] {m B} :
    Copies A m B → Copies (F.obj A) m (F.obj B)
  | one => one
  | more b s => more (image F b) (s.image F)

def ι {m B} : Copies A m B → Fin m → (A ⟶ B)
  | one => fun _ => 𝟙 A
  | more b s => Fin.cases s.inl (fun j => ι b j ≫ s.inr)

def π {m B} : Copies A m B → Fin m → (B ⟶ A)
  | one => fun _ => 𝟙 A
  | more b s => Fin.cases s.fst (fun j => s.snd ≫ π b j)

variable (a : Copies A m B) (s : SumFrame A B E)

@[simp] theorem ι_one (A : C) (i) : (one (A:=A)).ι i = 𝟙 A := by rw [ι]
@[simp] theorem π_one (A : C) (i) : (one (A:=A)).π i = 𝟙 A := by rw [π]
@[simp] theorem ι_zero : (more a s).ι 0 = s.inl := by simp [ι]
@[simp] theorem π_zero : (more a s).π 0 = s.fst := by simp [π]
@[simp] theorem ι_succ (i) : (more a s).ι i.succ = a.ι i ≫ s.inr := by simp [ι]
@[simp] theorem π_succ (i) : (more a s).π i.succ = s.snd ≫ a.π i := by simp [π]

@[reassoc (attr := simp)]
theorem ι_π (i j) : a.ι i ≫ a.π j = if i = j then 𝟙 _ else 0 := by
  induction a with
  | one => simp [Subsingleton.elim i j]
  | more _ _ ih =>
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [ih, (Fin.succ_ne_zero _).symm]

theorem total : ∑ i, a.π i ≫ a.ι i = 𝟙 B := by
  induction a with
  | one => simp
  | more _ _ ih =>
    simp only [Fin.sum_univ_succ, π_zero, ι_zero, π_succ, ι_succ, Category.assoc]
    rw [← comp_sum]
    simp only [← Category.assoc]
    rw [← sum_comp, ih]
    simp

theorem hom_ext {f g : E ⟶ B} (h : ∀ i, f ≫ a.π i = g ≫ a.π i) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← a.total]
  simp only [comp_sum, ← Category.assoc, h]

theorem hom_ext' {f g : B ⟶ E} (h : ∀ i, a.ι i ≫ f = a.ι i ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← a.total]
  simp only [sum_comp, Category.assoc, h]

variable (b : Copies A n E) (M : Matrix (Fin n) (Fin m) ℤ)

def mat : B ⟶ E := ∑ i, a.π i ≫ ∑ j, M j i • b.ι j

theorem ι_mat (i) : a.ι i ≫ a.mat b M = ∑ j, M j i • b.ι j := by
  rw [mat, comp_sum]
  simp [ite_comp]

@[reassoc (attr := simp)]
theorem ι_mat_π (i j) :
    a.ι i ≫ a.mat b M ≫ b.π j = M j i • 𝟙 _ := by
  rw [← Category.assoc, ι_mat]
  simp [sum_comp, apply_ite]

@[simp] theorem mat_one (A : C) (M : Matrix (Fin 1) (Fin 1) ℤ) :
    one.mat one M = M 0 0 • 𝟙 A := by simp [mat]

theorem mat_π (j) : a.mat b M ≫ b.π j = ∑ i, M j i • a.π i := by
  apply a.hom_ext'
  intro i
  simp [comp_sum, apply_ite]

variable (F : C ⥤ D) [F.Additive]

theorem map_ι (i) : F.map (a.ι i) = (a.image F).ι i := by
  induction a with
  | one => simp
  | more _ _ ih => cases i using Fin.cases <;> simp [ih, SumFrame.image_inl, SumFrame.image_inr]

theorem map_π (i) : F.map (a.π i) = (a.image F).π i := by
  induction a with
  | one => simp
  | more _ _ ih => cases i using Fin.cases <;> simp [ih, SumFrame.image_fst, SumFrame.image_snd]

theorem map_mat : F.map (a.mat b M) = (a.image F).mat (b.image F) M := by
  simp [mat, F.map_zsmul, map_ι, map_π]

end Copies
end

variable {G : Rig} {X : Raw G} {A B C D : G} {n : ℕ}

namespace Copies

variable (a : Copies A n B)

include a in
theorem gd : Gd A B := by
  cases a with
  | one => exact .refl _
  | more _ s => exact s.gd₁

include a in
theorem cnt_eq : cnt B = n * cnt A := by
  induction a with
  | one => simp
  | more _ s ih => rw [s.cnt_eq, ih, add_mul, one_mul, add_comm]

include a in
theorem wt_eq : wt B = n * wt A := by
  simp [wt, a.cnt_eq]

theorem exists_of_pos (A : G) (hn : 0 < n) : ∃ B, Nonempty (Copies A n B) := by
  induction n with
  | zero => simp at hn
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨_, ⟨one⟩⟩
    obtain ⟨_, ⟨a⟩⟩ := ih (Nat.pos_of_ne_zero h)
    obtain ⟨_, ⟨s⟩⟩ := a.gd.sum
    exact ⟨_, ⟨more a s⟩⟩

@[simp] def rep {n B} : Copies A n B → X.pt A → X.pt B
  | one, x => x
  | more b s, x => s⟬x, rep b x⟭

variable (x y : X.pt A)

@[simp] theorem rep_zero : a.rep (0 : X.pt A) = 0 := by induction a <;> simp_all

@[simp] theorem rep_shift (t) : a.rep (shift t x) = shift t (a.rep x) := by
  induction a <;> simp_all [Raw.blk_shift]

@[simp] theorem vol_rep : vol (a.rep x) = vol x := by
  induction a <;> simp_all [← add_mul]

@[simp] theorem rep_sup : a.rep (x ⊔ y) = a.rep x ⊔ a.rep y := by
  induction a <;> simp_all [Raw.blk_sup]

@[simp] theorem rep_inf : a.rep (x ⊓ y) = a.rep x ⊓ a.rep y := by
  induction a <;> simp_all [Raw.blk_inf]

@[simp] theorem dist_rep : dist (a.rep x) (a.rep y) = dist x y := by
  induction a with
  | one => simp
  | more _ _ ih =>
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp [Raw.dist_blk_sq, ih, ← add_mul]

@[simp] theorem rep_inj : a.rep x = a.rep y ↔ x = y := by
  rw [← dist_eq_zero, dist_rep, dist_eq_zero]

@[simp] theorem rep_le : a.rep x ≤ a.rep y ↔ x ≤ y := by
  rw [← sup_eq_right, ← rep_sup, rep_inj, sup_eq_right]

end Copies

/-- A unit of the thermal theory. No positivity requirements here;
the dimensions are automatically positive at instantiation. -/
structure Law where
  a : ℕ
  b : ℕ
  m : ℕ
  M : Fin m → Matrix (Fin b) (Fin a) ℤ
  W : Matrix (Fin b) (Fin a) ℤ
  k : ℝ
  c : ℝ

namespace Law

section
variable {α : Type*} [SemilatticeSup α]

@[simp] def stack (u : α) : {n : ℕ} → (Fin n → α) → α
  | 0, _ => u
  | _ + 1, f => f 0 ⊔ stack u (fun i => f i.succ)

theorem stack_le (u : α) (f : Fin n → α) (t : α) :
    stack u f ≤ t ↔ u ≤ t ∧ ∀ i, f i ≤ t := by
  induction n with
  | zero => simp
  | succ n ih => rw [stack, sup_le_iff, ih, Fin.forall_fin_succ, and_left_comm]

end

/-- Image of a matrix, by shear followed by projection. -/
def img {a b : ℕ} (p : Copies A a B) (q : Copies A b C) (s : SumFrame B C D)
    (x : X.pt A) (z : X.pt B) (M : Matrix (Fin b) (Fin a) ℤ) : X.pt C :=
  prj s.swap (s.shearIso (p.mat q M) ◃ s⟬z, q.rep x⟭)

variable (L : Law) (p : Copies A L.a B) (q : Copies A L.b C) (s : SumFrame B C D)
  (x : X.pt A) (z : X.pt B) (v : ℝ)

def den : X.pt C := stack (q.rep x) (fun i => img p q s x z (L.M i))

def num : X.pt C := den L p q s x z ⊔ shift (-L.k * v) (img p q s x z L.W)

theorem den_le (t : X.pt C) :
    L.den p q s x z ≤ t ↔ q.rep x ≤ t ∧ ∀ i, img p q s x z (L.M i) ≤ t :=
  stack_le ..

def Holds : Prop :=
  p.rep x ≤ z → z ≤ shift v (p.rep x) →
    (vol (L.num p q s x z v) - vol (L.den p q s x z)) * L.b ≤ L.c * v

end Law

def Raw.Obeys (X : Raw G) (L : Law) : Prop :=
  ∀ ⦃A B C D : G⦄ (p : Copies A L.a B) (q : Copies A L.b C) (s : SumFrame B C D)
    (x : X.pt A) (z : X.pt B) {v : ℝ}, 0 < v → L.Holds p q s x z v

/-! ## Transfer

Interpret points using an indexed family of other geometries; this may involve
rescaling, and averaging or limiting operations. One needn't exhibit a single
interpretation valid for all points at once.
-/

variable {I : Type*} {H : I → Rig} {Y : ∀ i, Raw (H i)}

structure SpanLaws (X : Raw G) (Y : ∀ i, Raw (H i)) where
  F (i : I) : G ⥤ H i
  [additive (i) : (F i).Additive]
  r : I → ℝ
  pos i : 0 < r i
  good : I → Prop
  rel {A : G} : X.pt A → (∀ i, (Y i).pt ((F i).obj A)) → Prop
  sup {A : G} {x y : X.pt A} {a b} :
    rel x a → rel y b → rel (x ⊔ y) (fun i => a i ⊔ b i)
  inf {A : G} {x y : X.pt A} {a b} :
    rel x a → rel y b → rel (x ⊓ y) (fun i => a i ⊓ b i)
  move {A : G} (t) {x : X.pt A} {a} :
    rel x a → rel (shift t x) (fun i => shift (r i * t) (a i))
  act {A B : G} (e : A ≅ B) {x : X.pt A} {a} :
    rel x a → rel (e ◃ x) (fun i => (F i).mapIso e ◃ a i)
  blk {A B C : G} (s : SumFrame A B C) {x : X.pt A} {y : X.pt B} {a b} :
    rel x a → rel y b → rel s⟬x, y⟭ (fun i => (s.image (F i))⟬a i, b i⟭)
  proj {A B C : G} (s : SumFrame A B C) {z : X.pt C} {a} :
    rel z a → rel (prj s z) (fun i => prj (s.image (F i)) (a i))
  gap {A : G} {x y : X.pt A} {a b} {t} :
    rel x a → rel y b → (∀ i, good i → vol (a i) - vol (b i) ≤ r i * t) →
      vol x - vol y ≤ t

namespace SpanLaws
attribute [instance] additive

open Law
variable (T : SpanLaws X Y)

theorem rep (p : Copies A n B) {x : X.pt A} {a} (h : T.rel x a) :
    T.rel (p.rep x) (fun i => (p.image (T.F i)).rep (a i)) := by
  induction p with
  | one => simpa using h
  | more _ s ih => simpa using T.blk s h ih

theorem stack_rel {x : X.pt A} {a} (h : T.rel x a) (y : Fin n → X.pt A)
    {b : ∀ i, Fin n → (Y i).pt ((T.F i).obj A)} (hy : ∀ j, T.rel (y j) (fun i => b i j)) :
    T.rel (stack x y) (fun i => stack (a i) (b i)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [stack]
    exact T.sup (hy 0) (ih _ fun j => hy j.succ)

theorem holds (L : Law) (h : ∀ i, T.good i → (Y i).Obeys L)
    (p : Copies A L.a B) (q : Copies A L.b C) (s : SumFrame B C D)
    {x : X.pt A} {z : X.pt B} (hx : ∃ a, T.rel x a) (hz : ∃ b, T.rel z b)
    {v : ℝ} (hv : 0 < v) :
    L.Holds p q s x z v := by
  intro hz₁ hz₂
  obtain ⟨a, ha⟩ := hx
  let p' := fun i => p.image (T.F i)
  let q' := fun i => q.image (T.F i)
  let s' := fun i => s.image (T.F i)
  let v' := fun i => T.r i * v
  have hv' (i) : 0 < v' i := mul_pos (T.pos i) hv
  obtain ⟨b, hb, hl, hr⟩ : ∃ b, T.rel z b ∧ (∀ i, (p' i).rep (a i) ≤ b i) ∧
      ∀ i, b i ≤ shift (v' i) ((p' i).rep (a i)) := by
    obtain ⟨b, hb⟩ := hz
    have t := T.rep p ha
    have h' := T.sup t (T.inf hb (T.move v t))
    rw [inf_of_le_left hz₂, sup_of_le_right hz₁] at h'
    refine ⟨_, h', fun _ => le_sup_left, fun i => sup_le ?_ inf_le_right⟩
    simpa using shift_mono (hv' i).le (le_refl ((p' i).rep (a i)))
  have hi (M) : T.rel (img p q s x z M)
      (fun i => img (p' i) (q' i) (s' i) (a i) (b i) M) := by
    have := T.proj s.swap (T.act (s.shearIso (p.mat q M)) (T.blk s hb (T.rep q ha)))
    simp only [SumFrame.map_shearIso, Copies.map_mat] at this
    exact this
  have hd : T.rel (L.den p q s x z)
      (fun i => L.den (p' i) (q' i) (s' i) (a i) (b i)) :=
    T.stack_rel (T.rep q ha) _ fun j => hi (L.M j)
  have hn : T.rel (L.num p q s x z v)
      (fun i => L.num (p' i) (q' i) (s' i) (a i) (b i) (v' i)) := by
    simp only [num, v', mul_left_comm (-L.k) (T.r _)]
    exact T.sup hd (T.move _ (hi L.W))
  have hbpos : 0 < (L.b : ℝ) := Nat.cast_pos.mpr q.pos
  apply (le_div_iff₀ hbpos).mp
  apply T.gap hn hd
  intro i hi
  rw [← mul_div_assoc, mul_left_comm, le_div_iff₀ hbpos]
  exact h i hi (p' i) (q' i) (s' i) (a i) (b i) (hv' i) (hl i) (hr i)

theorem obeys (L : Law) (h : ∀ i, T.good i → (Y i).Obeys L)
    (hex : ∀ {A : G} (x : X.pt A), ∃ a, T.rel x a) :
    X.Obeys L :=
  fun _ _ _ _ p q s x z => T.holds L h p q s (hex x) (hex z)

end SpanLaws

theorem Raw.obeys_of_map {H : Rig} {Y : Raw H} {L : Law} (h : Y.Obeys L)
    (F : G ⥤ H) [F.Additive] (f : ∀ {A : G}, X.pt A → Y.pt (F.obj A)) {c : ℝ} (hc : 0 < c)
    (hSup : ∀ {A : G} (x y : X.pt A), f (x ⊔ y) = f x ⊔ f y)
    (hInf : ∀ {A : G} (x y : X.pt A), f (x ⊓ y) = f x ⊓ f y)
    (hMove : ∀ {A : G} t (x : X.pt A), f (shift t x) = shift (c * t) (f x))
    (hAct : ∀ {A B : G} (e : A ≅ B) (x : X.pt A), f (e ◃ x) = F.mapIso e ◃ f x)
    (hBlk : ∀ {A B C : G} (s : SumFrame A B C) (x y), f s⟬x, y⟭ = (s.image F)⟬f x, f y⟭)
    (hGap : ∀ {A : G} (x y : X.pt A), vol (f x) - vol (f y) = c * (vol x - vol y)) :
    X.Obeys L := by
  let T : SpanLaws X (fun _ : Unit => Y) := {
    F := fun _ => F
    r := fun _ => c
    pos := fun _ => hc
    good := fun _ => True
    rel := fun x a => f x = a ()
    sup := fun ha hb => by rw [hSup, ha, hb]
    inf := fun ha hb => by rw [hInf, ha, hb]
    move := fun _ _ _ h => by rw [hMove, h]
    act := fun _ _ _ h => by rw [hAct, h]
    blk := fun _ _ _ _ _ h g => by rw [hBlk, h, g]
    proj := fun {_ _ _} s {z _} h => by
      beta_reduce
      rw [← h]
      exact (Raw.grade_map _ _ _ _ _ hSup hInf (hBlk s) z).1.symm
    gap := fun {A x y _ _ _} h g ht =>
      le_of_mul_le_mul_left (by rw [← hGap, h, g]; exact ht () trivial) hc
  }
  exact T.obeys L (fun _ _ => h) (fun x => ⟨fun _ => f x, rfl⟩)

theorem Raw.Embedding.obeys {H : Rig} {Y : Raw H} {F : G ⥤ H} [F.Additive] [F.Braided]
    {c : ℝ} (f : X.Embedding Y F c) {L : Law} (h : Y.Obeys L) :
    X.Obeys L :=
  Raw.obeys_of_map h F f.map f.pos f.map_sup f.map_inf f.map_shift f.map_act f.map_blk
    (by intros; simp [mul_sub])

end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
