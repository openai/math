module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Pattern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Rank


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat FM

namespace BSD.P2.Purify.Species

variable {C : Type*} [Category* C] [Abelian C]
variable {X : C}
variable {I J : Shape}

/-! ### Packing disjoint blocks -/

structure Blocks (i k : Type) (j : k → Type) where
  idx : ∀ a, j a → i
  inj : Function.Injective (fun p : Sigma j => idx p.1 p.2)

namespace Blocks

variable {i k : Type} {j : k → Type} (D : Blocks i k j)

def rem : Set i := (Set.range (fun p : Sigma j => D.idx p.1 p.2))ᶜ

lemma rem_or (b : i) : b ∈ D.rem ∨ ∃ a n, D.idx a n = b := by
  by_cases h : b ∈ D.rem
  · exact .inl h
  · obtain ⟨p, hp⟩ := not_not.mp h
    exact .inr ⟨_, _, hp⟩


lemma assemble {M : Type*} [Zero M] (x : ∀ a, j a → M) :
    ∃ y : i → M, (∀ a, (fun n => y (D.idx a n)) = x a) ∧ ∀ b ∈ D.rem, y b = 0 :=
  ⟨Function.extend _ (fun p => x p.1 p.2) (fun _ => 0),
    fun a => funext (fun n => D.inj.extend_apply _ _ ⟨a,n⟩),
    fun _ hb => Function.extend_apply' _ _ _ hb⟩

variable [Finite i] [∀ a, Finite (j a)] [Fintype k]

def paste (A : ∀ a, PCut X (j a)) : PCut X i :=
  conj (fun a => PCut.pullVar (D.idx a) (A a)) ⊓
    conj (fun b : D.rem => PCut.add X b b b)

lemma mem_paste {A : ∀ a, PCut X (j a)} {x} :
    x ∈ PCut.rows (D.paste A) ↔
      (∀ a, (fun n => x (D.idx a n)) ∈ PCut.rows (A a)) ∧
      ∀ b ∈ D.rem, x b = 0 := by
  simp [paste, Subtype.forall]

lemma pattern_paste [Length C] [System X] {s}
    {A : ∀ a, Equiv.Perm ℕ → PCut X (j a)}
    (h : ∀ a, Pattern s (A a)) :
    Pattern s (fun σ => D.paste (fun a => A a σ)) :=
  (Pattern.all (fun a => (h a).pull _)).inf (Pattern.all (fun _ => .add ..))


lemma size_paste [Length C] (A : ∀ a, PCut X (j a)) :
    size (D.paste A) = ∑ a, size (A a) := by
  let f := biproduct.lift (fun a => Power.select X (D.idx a))
  have hf (x) :
      ap f (Power.pack x) = tuple _ (fun a => Power.pack (fun n => x (D.idx a n))) := by
    simp [f]
  have im : (D.paste A).push f = Subobject.directSum A := by
    apply le_antisymm <;> rw [FM.le_iff]
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (mem_push ..).mp hy
      obtain ⟨x, rfl⟩ := Power.pack.surjective x
      rw [hf, Subobject.tuple_mem_directSum]
      exact (D.mem_paste.mp hx).1
    · intro y hy
      obtain ⟨y, rfl⟩ := (tuple _).surjective y
      rw [Subobject.tuple_mem_directSum] at hy
      obtain ⟨x, hx, hx'⟩ := D.assemble (fun a => Power.pack.symm (y a))
      refine (mem_push ..).mpr ⟨Power.pack x, D.mem_paste.mpr ⟨?_, hx'⟩, by simp [hf, hx]⟩
      intro a
      rw [hx, PCut.mem_rows, Power.pack.apply_symm_apply]
      exact hy a
  have ker : D.paste A ⊓ kernelSubobject f = ⊥ := by
    apply le_bot_iff.mp
    rw [FM.le_iff]
    intro x
    obtain ⟨x, rfl⟩ := Power.pack.surjective x
    simp only [FM.mem_inf, mem_kernelSubobject, hf, EmbeddingLike.map_eq_zero_iff,
      FM.mem_bot]
    rintro ⟨hx, he⟩
    funext b
    rcases D.rem_or b with hb | ⟨a,n,rfl⟩
    · exact (D.mem_paste.mp hx).2 _ hb
    · have : (fun n => x (D.idx a n)) = 0 := by simpa using congrFun he a
      exact congrFun this n
  rw [← size_inf_add_size_push f, im, ker, size_bot, zero_add, size_directSum]

end Blocks

/-! ### Tiles of a product -/

abbrev Subtile (s : Finset ℕ) := ↥(s.powerset)

variable {s : Finset ℕ}

lemma ssub (a : Subtile s) : a.val ⊆ s :=
  Finset.mem_powerset.mp a.property

def tiles (I J : Shape) (s : Finset ℕ) :
    Blocks ((I.mul J).fiber s) (Subtile s)
      (fun a => I.fiber a.val × J.fiber (s \ a.val)) where
  idx a p := ⟨(p.1.val,p.2.val), by
    rw [Shape.supp_mul, p.1.property, p.2.property, Finset.union_sdiff_of_subset (ssub a)]⟩
  inj := by
    rintro ⟨a, i, j⟩ ⟨b, k, l⟩ h
    have hi : i.val = k.val := congrArg (fun p => p.val.1) h
    have hj : j.val = l.val := congrArg (fun p => p.val.2) h
    have : a = b := Subtype.ext (by rw [← i.property, hi, k.property])
    subst b
    rw [Subtype.ext hi, Subtype.ext hj]


lemma compl_eq {a b : Finset ℕ} (d : Disjoint a b) :
    (a ∪ b) \ a = b := by
  rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint d.symm]

lemma mem_tiles_rem (p : (I.mul J).fiber s) :
    p ∈ (tiles I J s).rem ↔ ¬ Disjoint (I.supp p.val.1) (J.supp p.val.2) := by
  unfold Blocks.rem
  rw [Set.mem_compl_iff, not_iff_not]
  constructor
  · rintro ⟨⟨a,i,j⟩, rfl⟩
    change Disjoint (I.supp i.val) (J.supp j.val)
    rw [i.property, j.property]
    exact Finset.disjoint_sdiff
  · rcases p with ⟨⟨i,j⟩,rfl⟩
    intro d
    exact ⟨⟨⟨_, Finset.mem_powerset.mpr Finset.subset_union_left⟩,
      ⟨i,rfl⟩, ⟨j,(compl_eq d).symm⟩⟩, rfl⟩

def tile (A : Families X I) (B : Families X J) : Families X (I.mul J) :=
  fun s => (tiles I J s).paste fun a => PCut.box (A a.val) (B _)


section

variable [Length C] [System X]
variable {A : Equiv.Perm ℕ → Families X I} {B : Equiv.Perm ℕ → Families X J}
variable (h : ∀ s, Pattern s (fun σ => A σ s)) (g : ∀ s, Pattern s (fun σ => B σ s))
include h g

lemma pattern_tile (s) : Pattern s (fun σ => tile (A σ) (B σ) s) :=
  (tiles I J s).pattern_paste (fun a =>
    ((h _).mono (ssub a)).box ((g _).mono Finset.sdiff_subset))

lemma size_tile (s) :
    size (tile (A (Equiv.refl _)) (B (Equiv.refl _)) s) =
      ∑ a ∈ s.powerset,
        size (A (Equiv.refl _) a) * size (B (Equiv.refl _) (s \ a)) := by
  rw [tile, Blocks.size_paste, ← Finset.sum_attach s.powerset]
  apply Finset.sum_congr
  · exact Finset.attach_eq_univ.symm
  · intro a _
    have := (h a.val).size_box_id (g (s \ a.val)) Finset.disjoint_sdiff
    exact this

end


def Arr.subarray {M : Type*} (x : Arr M (I.mul J)) (σ : Equiv.Perm ℕ)
    (a b) (k : I.fiber a × J.fiber b) : M :=
  x (I.move σ k.1, J.move σ k.2)

lemma Splits.box {σ : Equiv.Perm ℕ} {p q}
    {A : Families X I} {B : Families X J}
    (h : Splits σ p A) (g : Splits σ q B) :
    Splits σ (Box p q) (tile A B) := by
  intro x
  simp only [tile, Blocks.mem_paste, mem_tiles_rem]
  constructor
  · intro hx s
    constructor
    · intro a
      rw [PCut.mem_rows_box]
      constructor
      · intro j
        exact (h _).mp (hx.col (J.move σ j.val)) _
      · intro i
        exact (g _).mp (hx.row (I.move σ i.val)) _
    · rintro ⟨⟨i,j⟩,_⟩ ho
      exact hx.overlap _ _ (by simpa [Finset.disjoint_image σ.injective])
  · intro hx
    have ho (i : I) (j : J) (hn : ¬Disjoint (I.supp i) (J.supp j)) :
        x (I.move σ i, J.move σ j) = 0 :=
      (hx _).2 ⟨(i,j),rfl⟩ hn
    have ht (a b : Finset ℕ) :
        x.subarray σ a b ∈ PCut.rows (PCut.box (A a) (B b)) := by
      by_cases d : Disjoint a b
      · rw [← compl_eq d]
        exact (hx (a ∪ b)).1 ⟨a, Finset.mem_powerset.mpr Finset.subset_union_left⟩
      · have : x.subarray σ a b = 0 :=
          funext fun k => ho _ _ (by rw [k.1.property, k.2.property]; exact d)
        simp [this]

    constructor
    · intro j
      obtain ⟨j, rfl⟩ := (J.move σ).surjective j
      exact (h _).mpr fun s => (PCut.mem_rows_box.mp (ht s (J.supp j))).1 ⟨j,rfl⟩
    · intro i
      obtain ⟨i, rfl⟩ := (I.move σ).surjective i
      exact (g _).mpr fun s => (PCut.mem_rows_box.mp (ht (I.supp i) s)).2 ⟨i,rfl⟩
    · intro i j
      obtain ⟨i, rfl⟩ := (I.move σ).surjective i
      obtain ⟨j, rfl⟩ := (J.move σ).surjective j
      simpa [Finset.disjoint_image σ.injective] using ho i j

variable [Length C] [System X]

lemma Coded.box {p : Arr (El X) I → Prop} {q : Arr (El X) J → Prop}
    (h : Coded p) (g : Coded q) : Coded (Box p q) := by
  obtain ⟨_, h, h'⟩ := h
  obtain ⟨_, g, g'⟩ := g
  exact ⟨_, pattern_tile h g, fun σ e => (h' σ e).box (g' σ e)⟩

/-! ### The species language of the system -/

scoped instance : Language (El X) where
  Def := Coded
  def_true := Coded.top
  def_and := Coded.inf
  def_add := Coded.add
  def_pull := Coded.pull
  def_push := Coded.push
  def_box := Coded.box
  mem_zero := Coded.zero
  mem_sub := Coded.sub


/-- In raw mode any family of PP cuts with the correct supports is available. -/
lemma raw (h : ¬System.equivariant X)
    (f : ∀ s, Fml (SysLab X) (I.fiber s)) (hf : ∀ s, (f s).axes ⊆ s) :
    Def (fun x : Arr (El X) I =>
      ∀ s, (fun i => x i.val) ∈ PCut.rows ((f s).eval System.model)) := by
  refine ⟨fun σ s => (f s).eval (System.model ∘ Lab.rename σ),
    fun s => ⟨_, hf s, fun _ => rfl⟩, fun σ e x => ?_⟩
  obtain rfl := e.resolve_left h
  have he s : x.block (Equiv.refl _) s = fun i => x i.val := by funext; simp [Arr.block]
  simp [he]

namespace Cut

variable (A B : Cut (El X) I)

lemma coded : Coded (fun x => x ∈ A) := A.code

def blocks (σ : Equiv.Perm ℕ) : Families X I := A.coded.choose σ

lemma splits (σ) (e : System.equivariant X ∨ σ = Equiv.refl _) :
    Splits σ (fun x => x ∈ A) (A.blocks σ) :=
  A.coded.choose_spec.2 σ e

lemma pattern (s) : Pattern s (fun σ => A.blocks σ s) :=
  A.coded.choose_spec.1 s

abbrev fiber : Families X I := A.blocks (Equiv.refl _)

lemma fiber_splits :
    Splits (Equiv.refl _) (fun x => x ∈ A) A.fiber :=
  A.splits _ (.inr rfl)

lemma mem_iff (x : Arr (El X) I) :
    x ∈ A ↔ ∀ s, (fun i => x i.val) ∈ PCut.rows (A.fiber s) := by
  have e (s) : x.block (Equiv.refl _) s = fun i => x i.val := by funext; simp [Arr.block]
  simpa [e] using A.fiber_splits x

lemma fiber_le_fiber {A B : Cut (El X) I} (h : A ≤ B) (s) :
    A.fiber s ≤ B.fiber s :=
  A.fiber_splits.mono B.fiber_splits (fun _ hx => h hx) s

@[simp] lemma fiber_top (s) : (⊤ : Cut (El X) I).fiber s = ⊤ :=
  (fiber_splits (⊤ : Cut (El X) I)).unique Splits.top s

@[simp] lemma fiber_bot (s) : (⊥ : Cut (El X) I).fiber s = ⊥ :=
  (fiber_splits (⊥ : Cut (El X) I)).unique Splits.bot s

lemma fiber_inf (s) : (A ⊓ B).fiber s = A.fiber s ⊓ B.fiber s :=
  (A ⊓ B).fiber_splits.unique (A.fiber_splits.inf B.fiber_splits) s


lemma fiber_push (v : V I J) (s) :
    (A.push v).fiber s = PCut.pushVar (v.fiber s) (A.fiber s) :=
  (A.push v).fiber_splits.unique (A.fiber_splits.push v) s

lemma fiber_pull (v : V J I) (s) :
    (A.pull v).fiber s = PCut.pullVar (v.fiber s) (A.fiber s) :=
  (A.pull v).fiber_splits.unique (A.fiber_splits.pull v) s

lemma size_push_add (v : V I J) (s) :
    size ((A.push v).fiber s) + size ((A.ker v).fiber s) = size (A.fiber s) := by
  rw [add_comm, ker, fiber_inf, fiber_pull, fiber_bot, fiber_push,
    PCut.pullVar, PCut.pushVar, Subobject.pull_bot]
  exact size_inf_add_size_push _ _

lemma size_box (D : Cut (El X) J) (s) :
    size ((A.box D).fiber s) =
      ∑ a ∈ s.powerset, size (A.fiber a) * size (D.fiber (s \ a)) := by
  rw [(A.box D).fiber_splits.unique (A.fiber_splits.box D.fiber_splits)]
  exact size_tile A.pattern D.pattern s


lemma fiber_pointwise (f : I → Subobject X)
    (h : ∀ x, x ∈ A ↔ ∀ i, x i ∈ f i) (s) :
    A.fiber s = Subobject.directSum (fun i => f i.val) := by
  refine A.fiber_splits.unique (B := fun _ => Subobject.directSum (fun i => f i.val)) ?_ s
  intro x
  dsimp only
  rw [h]
  have mem (f : I → Subobject X) (s) (y : I.fiber s → El X) :
      y ∈ PCut.rows (Subobject.directSum (fun i => f i.val)) ↔ ∀ i, y i ∈ f i.val :=
    Subobject.tuple_mem_directSum ..
  simp [mem, Arr.block, Subtype.forall]
  exact ⟨fun h _ i _ => h i, fun h i => h _ _ rfl⟩

end Cut

/-- Rank by the lengths of the fibers. -/
scoped instance : Rank (El X) where
  rk A s := size (A.fiber s)
  strict := by
    intro I A B h
    have w s := Cut.fiber_le_fiber h.le s
    refine lt_of_le_not_ge (fun s => size_strictMono.monotone (w s)) (fun g => h.ne ?_)
    have e s : A.fiber s = B.fiber s := by
      rcases (w s).eq_or_lt with e|e
      · exact e
      · exact (not_lt.mpr (g s) (size_strictMono e)).elim
    exact Cut.ext fun x => by simp only [Cut.mem_iff,e]
  rk_bot' := funext fun s => by simp
  rk_push_add' A v := funext (A.size_push_add v)
  rk_box' A B := funext (A.size_box B)

lemma Cut.rk_eq (A : Cut (El X) I) (s : Finset ℕ) :
    A.rk s = size (A.fiber s) := rfl

end BSD.P2.Purify.Species

end OAI.NumberTheory.BirchSwinnertonDyer
