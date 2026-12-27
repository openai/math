module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TensorDefs
public import Mathlib.Basic.Finite.Sigma

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

/-!
Block sums on finite point sets. Given boxes `b : L → Box P` supported
on a nonempty finite set `s`, take a larger box `c` (still on `s`)
and disjoint embeddings on **every** alphabet at points of `s`. This is
the structure `B : Box.Blocks s b c`; for arrays in the given boxes,
`B.stack` is a new array on `c` supported on these blocks.

This model includes canonical direct sums `Ten.dsum` yet avoids coherence
issues of concrete associators etc. E.g., on a product of two such boxes,
just take the product block embeddings. Most importantly any family of
separated kernels (on `s`) out of the boxes `b l` extends simultaneously
to `c` (even with same integrality or digital property; see block API).
-/

namespace Box

/-- Embedding of boxes. The reflection direction here means each
point map is injective (automatic for jointly injective pointwise maps). -/
structure Emb (b c : Box P) where
  toFun : b.I → c.I
  agrees_iff {p i j} : c.fmt.agrees p (toFun i) (toFun j) ↔ b.fmt.agrees p i j

variable {a b c d : Box P}

instance : CoeFun (Emb b c) (fun _ => b.I → c.I) := ⟨Emb.toFun⟩

namespace Emb

variable (e : Emb b c)

attribute [simp] agrees_iff

@[ext] theorem ext {e f : Emb b c} (h : ∀ i, e i = f i) : e = f := by
  cases e; cases f; cases funext h; rfl

theorem morph : b.fmt.Morph c.fmt e := fun _ _ _ => e.agrees_iff.mpr

theorem injective : Function.Injective e := fun _ _ h =>
  b.fmt.sep fun _ => e.agrees_iff.mp (h ▸ c.fmt.refl ..)

include e in
theorem on {s} (hc : c.On s) : b.On s := fun _ hp _ _ => e.agrees_iff.mp (hc _ hp ..)

def id (b : Box P) : Emb b b := ⟨fun i => i,Iff.rfl⟩

def trans (f : Emb c d) : Emb b d :=
  ⟨fun i => f (e i), f.agrees_iff.trans e.agrees_iff⟩

def prod (f : Emb a d) : Emb (b.prod a) (c.prod d) :=
  ⟨fun z => (e z.1,f z.2), and_congr e.agrees_iff f.agrees_iff⟩

def pi [Finite L] {b c : L → Box P} (e : ∀ l, Emb (b l) (c l)) :
    Emb (Box.pi b) (Box.pi c) :=
  ⟨fun i l => e l (i l), forall_congr' fun l => (e l).agrees_iff⟩

def point (i : b.I) : Emb (unit P) b :=
  ⟨fun _ => i, iff_of_true (b.fmt.refl ..) trivial⟩

def push (f : P → Q) : Emb (b.push f) (c.push f) :=
  ⟨e, forall_congr' fun _ => forall_congr' fun _ => e.agrees_iff⟩

variable [Zero K]

def extend (u : b.I → K) : c.I → K := Function.extend e u 0

@[simp] theorem extend_apply (u : b.I → K) (i) :
    e.extend u (e i) = u i := e.injective.extend_apply ..

theorem extend_of_not_mem (u : b.I → K) {j} (hj : j ∉ Set.range e) :
    e.extend u j = 0 := Function.extend_apply' _ _ _ hj

end Emb

/-- A system of disjoint blocks, over a nonempty finite set of points -/
structure Blocks (s : Finset P) (b : L → Box P) (c : Box P) where
  ne : s.Nonempty
  on : c.On s
  emb : ∀ l, Emb (b l) c
  disjoint {l l' i j p} : p ∈ s → c.fmt.agrees p (emb l i) (emb l' j) → l = l'

namespace Blocks

variable {s : Finset P} {b : L → Box P} (B : Blocks s b c)

include B in
theorem on_src (l) : (b l).On s := (B.emb l).on B.on

def index (x : Σ l, (b l).I) : c.I := B.emb x.1 x.2

theorem index_injective : Function.Injective B.index := by
  obtain ⟨p,hp⟩ := B.ne
  rintro ⟨l,i⟩ ⟨m,j⟩ h
  change B.emb l i = B.emb m j at h
  have e : l = m := B.disjoint (i := i) (j := j) hp (h ▸ c.fmt.refl p (B.emb m j))
  subst m
  rw [(B.emb l).injective h]

variable [Zero K]

/-- Stack arrays in the corresponding blocks -/
def stack (u : ∀ l, (b l).I → K) : c.I → K :=
  Function.extend B.index (fun x => u x.1 x.2) 0

@[simp] theorem stack_index (u : ∀ l, (b l).I → K) (x) :
    B.stack u (B.index x) = u x.1 x.2 := B.index_injective.extend_apply ..

@[simp] theorem stack_apply (u : ∀ l, (b l).I → K) (l i) :
    B.stack u (B.emb l i) = u l i := B.stack_index u ⟨_,_⟩

theorem stack_of_not_mem (u : ∀ l, (b l).I → K) {j} (hj : j ∉ Set.range B.index) :
    B.stack u j = 0 := Function.extend_apply' _ _ _ hj

theorem eq_stack {u : ∀ l, (b l).I → K} {v : c.I → K}
    (h : ∀ l i, v (B.emb l i) = u l i) (h' : ∀ j ∉ Set.range B.index, v j = 0) :
    v = B.stack u := by
  funext j
  by_cases hj : j ∈ Set.range B.index
  · obtain ⟨x,rfl⟩ := hj
    rw [stack_index]
    exact h ..
  · rw [h' j hj,B.stack_of_not_mem u hj]

@[simp] theorem stack_zero : B.stack (fun _ _ => (0:K)) = 0 :=
  (B.eq_stack (fun _ _ => rfl) (fun _ _ => rfl)).symm

end Blocks

/-- Canonical direct-sum box via disjoint alphabet unions -/
@[instance_reducible] def dsum [Finite L] (s : Finset P) (b : L → Box P) : Box P :=
  legs ((↑) : s → P) (fun p => Σ l, (b l).fmt.Class p)

def dsumIndex [Finite L] (s : Finset P) (b : L → Box P)
    (x : Σ l, (b l).I) : (dsum s b).I :=
  fun p => ⟨x.1,(b x.1).fmt.coord p x.2⟩

def dsumBlocks [Finite L] {s : Finset P} (hs : s.Nonempty) (b : L → Box P)
    (h : ∀ l, (b l).On s) : Blocks s b (dsum s b) where
  ne := hs
  on := Format.legs_on (fun p => p.property)
  emb l := {
    toFun i := dsumIndex s b ⟨l,i⟩
    agrees_iff := by
      intro p i j
      constructor
      · intro he
        by_cases hp : p ∈ s
        · have e := sigma_mk_injective (he ⟨p,hp⟩ rfl)
          exact (b l).fmt.coord_eq.mp e
        · exact h l p hp ..
      · rintro he q rfl
        exact congrArg _ ((b l).fmt.coord_eq.mpr he)
  }
  disjoint := by
    intro l l' i j p hp he
    exact congrArg Sigma.fst (he ⟨p,hp⟩ rfl)

theorem dsumBlocks_index [Finite L] {s : Finset P} (hs : s.Nonempty) (b : L → Box P)
    (h : ∀ l, (b l).On s) :
    (dsumBlocks hs b h).index = dsumIndex s b := rfl

end Box

namespace Ten

/-- Canonical disjoint sum. Intended only with `s.Nonempty` and
`∀ l, (t l).On s`; in general `Function.extend` fallback. -/
@[instance_reducible] def dsum [Zero K] [Finite L] (s : Finset P)
    (t : L → Ten P K) : Ten P K :=
  (Box.dsum s (fun l => (t l).toBox)).tensor (
    Function.extend (Box.dsumIndex s (fun l => (t l).toBox))
      (fun x => (t x.1).val x.2) 0)

variable [Zero K]

theorem dsum_val [Finite L] {s : Finset P} (hs : s.Nonempty)
    (t : L → Ten P K) (h : ∀ l, (t l).On s) :
    (dsum s t).val =
      (Box.dsumBlocks hs _ h).stack (fun l => (t l).val) := rfl

/-- Block presentation certificate -/
def IsStack (s : Finset P) (t : L → Ten P K) (u : Ten P K) : Prop :=
  ∃ B : Box.Blocks s (fun l => (t l).toBox) u.toBox,
    u.val = B.stack (fun l => (t l).val)

theorem isStack_dsum [Finite L] {s : Finset P} (hs : s.Nonempty)
    (t : L → Ten P K) (h : ∀ l, (t l).On s) : IsStack s t (dsum s t) :=
  ⟨_,dsum_val hs t h⟩

theorem IsStack.nz_iff {s : Finset P} {t : L → Ten P K} {u : Ten P K}
    (hu : IsStack s t u) : u.NZ ↔ ∃ l, (t l).NZ := by
  obtain ⟨B,h⟩ := hu
  simp only [Ten.nz_iff,h]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨⟨l,j⟩,rfl⟩ : i ∈ Set.range B.index := by
      by_contra hn
      exact hi (B.stack_of_not_mem _ hn)
    rw [Box.Blocks.stack_index] at hi
    exact ⟨l,j,hi⟩
  · rintro ⟨l,i,h⟩
    exact ⟨B.emb l i, by simpa⟩

variable [Finite P]

instance : Add (Ten P K) :=
  ⟨fun t u => dsum (full P) (fun i : Bool => cond i t u)⟩

theorem isStack_add [Nonempty P] (t u : Ten P K) :
    IsStack (full P) (fun i : Bool => cond i t u) (t+u) :=
  isStack_dsum (full_nonempty P) _ (fun _ => Box.on_full _)

@[simp] theorem add_nz [Nonempty P] (t u : Ten P K) :
    (t+u).NZ ↔ t.NZ ∨ u.NZ := by
  rw [(isStack_add t u).nz_iff]
  simp [or_comm]

end Ten
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
