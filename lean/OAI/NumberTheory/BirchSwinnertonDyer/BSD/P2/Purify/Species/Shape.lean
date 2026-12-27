module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Algebra.Group.Pi.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

/-- Variable shape: finite-arity fibers, bounded degree. -/
structure Shape where
  carrier : Type
  supp : carrier → Finset ℕ
  finite (s : Finset ℕ) : Finite {i // supp i ⊆ s}
  bound : ∃ d, ∀ i, (supp i).card ≤ d
  move : Equiv.Perm ℕ → carrier ≃ carrier
  supp_move (σ) (i) : supp (move σ i) = (supp i).image σ
  move_id (i) : move (Equiv.refl _) i = i
  move_trans (σ τ) (i) : move (σ.trans τ) i = move τ (move σ i)
  move_congr {σ τ : Equiv.Perm ℕ} (i) : Set.EqOn σ τ ↑(supp i) → move σ i = move τ i

instance : CoeSort Shape (Type) := ⟨Shape.carrier⟩
attribute [simp] Shape.supp_move Shape.move_id

namespace Shape

variable (I J : Shape)

abbrev fiber (s : Finset ℕ) := {i // I.supp i = s}

instance (s : Finset ℕ) : Finite (I.fiber s) := by
  have := I.finite s
  exact Finite.of_injective (fun i => (⟨i.val, i.property.le⟩ : {i // I.supp i ⊆ s}))
    (by intro _ _ h; have := congrArg Subtype.val h; exact Subtype.ext this)

def one : Shape where
  carrier := Unit
  supp _ := ∅
  finite _ := inferInstance
  bound := ⟨0, fun _ => le_rfl⟩
  move _ := Equiv.refl _
  supp_move _ _ := (Finset.image_empty ..).symm
  move_id _ := rfl
  move_trans _ _ _ := rfl
  move_congr _ _ := rfl

def sum : Shape where
  carrier := I ⊕ J
  supp := Sum.elim I.supp J.supp
  finite s := by
    have := I.finite s
    have := J.finite s
    exact Finite.of_equiv ({i // I.supp i ⊆ s} ⊕ {j // J.supp j ⊆ s})
      (Equiv.subtypeSum (p := fun i => Sum.elim I.supp J.supp i ⊆ s)).symm
  bound := by
    obtain ⟨a, ha⟩ := I.bound
    obtain ⟨b, hb⟩ := J.bound
    exact ⟨max a b, fun | .inl i => le_max_of_le_left (ha i) | .inr j => le_max_of_le_right (hb j)⟩
  move σ := .sumCongr (I.move σ) (J.move σ)
  supp_move σ k := by cases k <;> simp
  move_id k := by cases k <;> simp
  move_trans σ τ k := by cases k <;> simp [move_trans]
  move_congr := by
    rintro σ τ (i | j) h
    · exact congrArg Sum.inl (I.move_congr _ h)
    · exact congrArg Sum.inr (J.move_congr _ h)

/-- Keep even overlapping coordinates; tensor cuts will require zero there. -/
def mul : Shape where
  carrier := I × J
  supp k := I.supp k.1 ∪ J.supp k.2
  finite s := by
    have := I.finite s
    have := J.finite s
    refine Finite.of_surjective (fun p : {i // I.supp i ⊆ s} × {j // J.supp j ⊆ s} =>
      ⟨(p.1, p.2), Finset.union_subset p.1.property p.2.property⟩) ?_
    rintro ⟨⟨i, j⟩, h⟩
    obtain ⟨hi, hj⟩ := Finset.union_subset_iff.mp h
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
  bound := by
    obtain ⟨a, ha⟩ := I.bound
    obtain ⟨b, hb⟩ := J.bound
    exact ⟨a+b, fun p => (Finset.card_union_le ..).trans (Nat.add_le_add (ha _) (hb _))⟩
  move σ := .prodCongr (I.move σ) (J.move σ)
  supp_move σ k := by simp [Finset.image_union]
  move_id k := by cases k; simp
  move_trans σ τ k := by cases k; simp [move_trans]
  move_congr k h :=
    Prod.ext (I.move_congr _ (fun _ hx => h (Finset.mem_union_left _ hx)))
      (J.move_congr _ (fun _ hx => h (Finset.mem_union_right _ hx)))

@[simp] lemma supp_one (i : one) : one.supp i = ∅ := rfl
@[simp] lemma move_one (σ) (i : one) : one.move σ i = i := rfl

@[simp] lemma supp_inl (i : I) : (I.sum J).supp (.inl i) = I.supp i := rfl
@[simp] lemma supp_inr (j : J) : (I.sum J).supp (.inr j) = J.supp j := rfl
@[simp] lemma move_inl (σ) (i : I) : (I.sum J).move σ (.inl i) = .inl (I.move σ i) := rfl
@[simp] lemma move_inr (σ) (j : J) : (I.sum J).move σ (.inr j) = .inr (J.move σ j) := rfl

@[simp] lemma supp_mul (p : I.mul J) :
    (I.mul J).supp p = I.supp p.1 ∪ J.supp p.2 := rfl
@[simp] lemma move_mul (σ) (p : I.mul J) :
    (I.mul J).move σ p = (I.move σ p.1, J.move σ p.2) := rfl

end Shape

abbrev Arr (M : Type*) (I : Shape) := I → M

variable {M : Type*} {I J K E : Shape}

namespace Arr

def l (x : Arr M (I.sum J)) : Arr M I := fun i => x (.inl i)
def r (x : Arr M (I.sum J)) : Arr M J := fun j => x (.inr j)
def pair (x : Arr M I) (y : Arr M J) : Arr M (I.sum J) := Sum.elim x y

@[simp] lemma pair_l (x : Arr M I) (y : Arr M J) : (x.pair y).l = x := rfl
@[simp] lemma pair_r (x : Arr M I) (y : Arr M J) : (x.pair y).r = y := rfl
@[simp] lemma pair_lr (x : Arr M (I.sum J)) : x.l.pair x.r = x := by
  funext k; cases k <;> rfl

lemma ext {x y : Arr M (I.sum J)} (hl : x.l = y.l) (hr : x.r = y.r) : x = y := by
  rw [← x.pair_lr, hl, hr, pair_lr]

def col (x : Arr M (I.mul J)) (j : J) : Arr M I := fun i => x (i, j)
def row (x : Arr M (I.mul J)) (i : I) : Arr M J := fun j => x (i, j)

lemma col_ext {x y : Arr M (I.mul J)} (h : ∀ j, x.col j = y.col j) : x = y :=
  funext fun p => congrFun (h p.2) p.1

lemma row_ext {x y : Arr M (I.mul J)} (h : ∀ i, x.row i = y.row i) : x = y :=
  funext fun p => congrFun (h p.1) p.2

end Arr

/-- Variable selection (support-preserving and equivariant). -/
structure V (E I : Shape) where
  idx : I → E
  supp_idx (i) : E.supp (idx i) = I.supp i
  idx_move (σ i) : idx (I.move σ i) = E.move σ (idx i)

namespace V

attribute [simp] supp_idx idx_move

def sel (v : V E I) (x : Arr M E) : Arr M I := fun i => x (v.idx i)
@[simp] lemma sel_apply (v : V E I) (x : Arr M E) (i) : v.sel x i = x (v.idx i) := rfl

def id : V I I := ⟨fun i => i, fun _ => rfl, fun _ _ => rfl⟩

def seq (v : V E I) (w : V I J) : V E J where
  idx j := v.idx (w.idx j)
  supp_idx j := by simp
  idx_move σ j := by simp

def L : V (I.sum J) I := ⟨.inl, fun _ => rfl, fun _ _ => rfl⟩
def R : V (I.sum J) J := ⟨.inr, fun _ => rfl, fun _ _ => rfl⟩

def l (v : V E (I.sum J)) := v.seq L
def r (v : V E (I.sum J)) := v.seq R

def pair (v : V E I) (w : V E J) : V E (I.sum J) where
  idx := Sum.elim v.idx w.idx
  supp_idx k := by cases k <;> simp
  idx_move σ k := by cases k <;> simp

lemma sel_pair (v : V E I) (w : V E J) (x : Arr M E) :
    (v.pair w).sel x = (v.sel x).pair (w.sel x) := Arr.ext rfl rfl

def mul {K' : Shape} (v : V E I) (w : V K K') : V (E.mul K) (I.mul K') where
  idx k := (v.idx k.1, w.idx k.2)
  supp_idx k := by simp
  idx_move σ k := by simp

end V

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species
