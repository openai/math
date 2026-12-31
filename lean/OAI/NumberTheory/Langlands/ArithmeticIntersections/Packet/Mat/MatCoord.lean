module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat

/-!
# Coordinate morphisms and array slices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat
open scoped Ac

variable {a b c : Mat}

theorem get_sum {ι : Type*} (s : Finset ι) (f : ι → Mor a b) (i j) :
    get (∑ k ∈ s, f k) i j = ∑ k ∈ s, get (f k) i j :=
  map_sum (AddMonoidHom.mk' (fun g : Mor a b => get g i j) (by intros; rfl)) f s

/-- Matrix transpose. -/
def tr (f : Mor a b) : Mor b a := of fun i j => get f j i

@[simp] theorem get_tr (f : Mor a b) (i j) : get (tr f) i j = get f j i := rfl
@[simp] theorem tr_tr (f : Mor a b) : tr (tr f) = f := rfl

@[simp] theorem tr_seq (f : Mor a b) (g : Mor b c) :
    tr (f ≫ₐ g) = tr g ≫ₐ tr f := by
  apply ext; intro i j
  simp only [get_seq, get_tr, mul_comm]

@[simp] theorem tr_aid (a : Mat) : tr (aid a) = aid a := by
  apply ext; intro i j
  simp only [get_tr, get_aid, eq_comm]

@[simp] theorem tr_zero : tr (0 : Mor a b) = 0 := rfl
@[simp] theorem tr_add (f g : Mor a b) : tr (f + g) = tr f + tr g := rfl

/-- Coordinate pullback matrix. -/
def pull (f : Idx b → Idx a) : Mor a b :=
  of fun i j => if f i = j then 1 else 0

/-- Coordinate pushforward matrix. -/
def push (f : Idx a → Idx b) : Mor a b := tr (pull f)

@[simp] theorem get_pull (f : Idx b → Idx a) (i j) :
    get (pull f) i j = if f i = j then 1 else 0 := rfl

@[simp] theorem get_push (f : Idx a → Idx b) (i j) :
    get (push f) i j = if i = f j then 1 else 0 := by
  simp only [push, get_tr, get_pull, eq_comm]

@[simp] theorem tr_pull (f : Idx b → Idx a) : tr (pull f) = push f := rfl
@[simp] theorem tr_push (f : Idx b → Idx a) : tr (push f) = pull f := rfl

@[simp] theorem get_seq_pull (f : Mor a b) (g : Idx c → Idx b) (i j) :
    get (f ≫ₐ pull g) i j = get f (g i) j := by simp [get_seq]

@[simp] theorem get_push_seq (f : Idx a → Idx b) (g : Mor b c) (i j) :
    get (push f ≫ₐ g) i j = get g i (f j) := by simp [get_seq]

theorem pull_comp (f : Idx b → Idx a) (g : Idx c → Idx b) :
    pull (f ∘ g) = pull f ≫ₐ pull g :=
  ext fun i j => (get_seq_pull (pull f) g i j).symm

theorem push_comp (g : Idx b → Idx c) (f : Idx a → Idx b) :
    push (g ∘ f) = push f ≫ₐ push g := by
  rw [push, pull_comp, tr_seq]; rfl

@[simp] theorem pull_id : pull id = aid a := ext fun _ _ => (get_aid ..).symm
@[simp] theorem push_id : push id = aid a := by rw [push, pull_id, tr_aid]

theorem push_pull {f : Idx a → Idx b} (hf : Function.Injective f) :
    push f ≫ₐ pull f = aid a := by
  apply ext; intro i j
  rw [get_seq_pull, get_push, get_aid]
  simp only [hf.eq_iff]

/-- Permutation matrix isomorphism. -/
def iso (e : Idx a ≃ Idx b) : IsoA a b where
  hom := push e
  inv := push e.symm
  hom_inv := by rw [← push_comp, Equiv.symm_comp_self, push_id]
  inv_hom := by rw [← push_comp, Equiv.self_comp_symm, push_id]

/-- Single-coordinate projection. -/
def pr (i : Idx a) : Mor a one := pull fun _ => i

/-- Single-coordinate inclusion. -/
def iota (i : Idx a) : Mor one a := push fun _ => i

@[simp] theorem get_pr (k : Idx a) (i j) :
    get (pr k) i j = if k = j then 1 else 0 := rfl

@[simp] theorem get_iota (k : Idx a) (i j) :
    get (iota k) i j = if i = k then 1 else 0 :=
  get_push (fun _ : Idx one => k) i j

@[simp] theorem tr_pr (i : Idx a) : tr (pr i) = iota i := rfl
@[simp] theorem tr_iota (i : Idx a) : tr (iota i) = pr i := rfl

@[simp] theorem pull_pr (f : Idx b → Idx a) (i) :
    pull f ≫ₐ pr i = pr (f i) := by rw [pr, ← pull_comp]; rfl

@[simp] theorem iota_push (f : Idx a → Idx b) (i) :
    iota i ≫ₐ push f = iota (f i) := by rw [iota, ← push_comp]; rfl

@[simp] theorem iota_pr (i j : Idx a) :
    iota i ≫ₐ pr j = if i = j then aid one else 0 := by
  apply ext; intro k l
  rw [pr, get_seq_pull, get_iota]
  split
  · rename_i h; rw [ite_eq_left h.symm, get_aid, ite_eq_left (Subsingleton.elim ..)]
  · rename_i h; rw [ite_eq_right (Ne.symm h), get_zero]

@[simp] theorem sum_pr_iota (a : Mat) :
    ∑ i : Idx a, pr i ≫ₐ iota i = aid a := by
  apply ext; intro i j
  simp [get_sum, get_seq]

/-- Pair coordinates on product arrays. -/
def pair (i : Idx a) (j : Idx b) : Idx (prod a b) := (i,j)

@[simp] theorem pair_inj {i i' : Idx a} {j j' : Idx b} :
    pair i j = pair i' j' ↔ i = i' ∧ j = j' :=
  Prod.mk.injEq .. |>.to_iff

@[elab_as_elim] def prodCases {motive : Idx (prod a b) → Sort*}
    (mk : ∀ i j, motive (pair i j)) : ∀ k, motive k :=
  Prod.rec mk

/-- Extract one row of a product array. -/
def row (i : Idx a) : Mor (prod a b) b := pull (pair i)

/-- Extract one column of a product array. -/
def col (j : Idx b) : Mor (prod a b) a := pull (pair · j)

@[simp] theorem row_pr (i : Idx a) (j : Idx b) :
    row i ≫ₐ pr j = pr (pair i j) := pull_pr (pair i) j

@[simp] theorem col_pr (i : Idx a) (j : Idx b) :
    col j ≫ₐ pr i = pr (pair i j) := pull_pr (pair · j) i

theorem fst_eq_pull : bip.fst = pull (left (a := a) (b := b)) := ext get_fst
theorem snd_eq_pull : bip.snd = pull (right (a := a) (b := b)) := ext get_snd

theorem inl_eq_push : bip.inl = push (left (a := a) (b := b)) :=
  ext fun i j => (get_inl i j).trans (get_push ..).symm

theorem inr_eq_push : bip.inr = push (right (a := a) (b := b)) :=
  ext fun i j => (get_inr i j).trans (get_push ..).symm

@[simp] theorem fst_pr (i : Idx a) : bip.fst ≫ₐ pr i = pr (left (b := b) i) := by
  rw [fst_eq_pull, pull_pr]

@[simp] theorem snd_pr (j : Idx b) : bip.snd ≫ₐ pr j = pr (right (a := a) j) := by
  rw [snd_eq_pull, pull_pr]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat
