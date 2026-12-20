module

public import OAI.NumberTheory.EllipticRank.Geo.Inventory
public import OAI.NumberTheory.EllipticRank.Housing.Closure
public import Mathlib.Logic.Equiv.PartialEquiv

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

/-- Slot mask. -/
abbrev Scope (p : Stage) := Slot p → Prop
abbrev ChipScalar (p : Stage) := p.stock.Scalar
abbrev Gates (p : Stage) := p.stock.Table

def diag (P : Scope p) : ChipScalar p :=
  fun z x => if P x ∧ z = x then 1 else 0

/-- Color-preserving partial permutation. -/
structure Switch (p : Stage) extends PartialEquiv (Slot p) (Slot p) where
  booth : ∀ {x}, x ∈ source → (toFun x).booth = x.booth

namespace Switch

variable (S : Switch p)

abbrev src : Scope p := fun x => x ∈ S.source
abbrev dst : Scope p := fun x => x ∈ S.target

def rev : Switch p where
  toPartialEquiv := S.toPartialEquiv.symm
  booth {x} h := by
    have e := (S.booth (S.map_target' h)).symm
    rw [S.right_inv' h] at e
    exact e

@[simp] theorem rev_rev : S.rev.rev = S := rfl

def op : ChipScalar p :=
  fun z x => if S.src x ∧ z = S.toFun x then 1 else 0

variable {x z : Slot p}

theorem hit (h : S.src x) : S.op (S.toFun x) x = 1 := ite_eq_left ⟨h,rfl⟩

theorem op_ne : S.op z x ≠ 0 ↔ S.src x ∧ z = S.toFun x := by simp [op]

theorem op_ne' : S.op z x ≠ 0 ↔ S.dst z ∧ x = S.invFun z := by
  rw [op_ne]
  constructor
  · rintro ⟨hx,rfl⟩; exact ⟨S.map_source' hx,(S.left_inv' hx).symm⟩
  · rintro ⟨hz,rfl⟩; exact ⟨S.map_target' hz,(S.right_inv' hz).symm⟩

theorem hit' (h : S.dst z) : S.op z (S.invFun z) = 1 :=
  ite_eq_left ⟨S.map_target' h,(S.right_inv' h).symm⟩

theorem scalar : Scalar p.stock S.op where
  trit z x := by unfold op; split <;> simp
  row h h' := (S.op_ne'.mp h).2.trans (S.op_ne'.mp h').2.symm
  col h h' := (S.op_ne.mp h).2.trans (S.op_ne.mp h').2.symm
  color h := by
    obtain ⟨hx,rfl⟩ := S.op_ne.mp h
    exact color_of (S.booth hx)

theorem pre (g : Gates p) (z x y) :
    p.stock.pre g S.op z x y = if S.src x then g z (S.toFun x) y else 0 := by
  split
  · rename_i h
    rw [S.scalar.pre_apply ((S.hit h).trans_ne one_ne_zero),S.hit h,mul_one]
  · by_contra e
    obtain ⟨_,_,a⟩ := Stock.edge_pre e
    exact absurd (S.op_ne.mp a).1 (by assumption)

theorem post (g : Gates p) (z x y) :
    p.stock.post S.op g z x y = if S.dst z then g (S.invFun z) x y else 0 := by
  split
  · rename_i h
    rw [S.scalar.post_apply ((S.hit' h).trans_ne one_ne_zero),S.hit' h,one_mul]
  · by_contra e
    obtain ⟨_,a,_⟩ := Stock.edge_post e
    exact absurd (S.op_ne'.mp a).1 (by assumption)

theorem mul_left (u : ChipScalar p) (z x) :
    p.stock.mul S.op u z x = if S.dst z then u (S.invFun z) x else 0 := by
  split
  · rename_i h
    rw [S.scalar.mul_left ((S.hit' h).trans_ne one_ne_zero),S.hit' h,one_mul]
  · by_contra e
    obtain ⟨_,a,_⟩ := Stock.edge_mul e
    exact absurd (S.op_ne'.mp a).1 (by assumption)

theorem mul_right (u : ChipScalar p) (z x) :
    p.stock.mul u S.op z x = if S.src x then u z (S.toFun x) else 0 := by
  split
  · rename_i h
    rw [S.scalar.mul_right ((S.hit h).trans_ne one_ne_zero),S.hit h,mul_one]
  · by_contra e
    obtain ⟨_,_,a⟩ := Stock.edge_mul e
    exact absurd (S.op_ne.mp a).1 (by assumption)

theorem undo : p.stock.mul S.rev.op S.op = diag S.src := by
  funext z x
  rw [mul_right]
  by_cases h : S.src x
  · rw [ite_eq_left h]
    change (if S.toFun x ∈ S.target ∧ z = S.invFun (S.toFun x) then (1:ℤ) else 0) = _
    simp [S.map_source' h,S.left_inv' h,diag,h]
  simp [diag,h]

theorem redo : p.stock.mul S.op S.rev.op = diag S.dst := S.rev.undo

def mask (P : Scope p) : Switch p where
  toPartialEquiv := PartialEquiv.ofSet {x | P x}
  booth _ := rfl

end Switch

namespace diag

variable (P : Scope p)

theorem scalar : Scalar p.stock (diag P) := (Switch.mask P).scalar

theorem left (u : ChipScalar p) (z x) :
    p.stock.mul (diag P) u z x = if P z then u z x else 0 := (Switch.mask P).mul_left ..

theorem right (u : ChipScalar p) (z x) :
    p.stock.mul u (diag P) z x = if P x then u z x else 0 := (Switch.mask P).mul_right ..

theorem pre (g : Gates p) (z x y) :
    p.stock.pre g (diag P) z x y = if P x then g z x y else 0 := (Switch.mask P).pre ..

theorem post (g : Gates p) (z x y) :
    p.stock.post (diag P) g z x y = if P z then g z x y else 0 := (Switch.mask P).post ..

theorem identity (h : ∀ x, P x) : diag P = p.stock.identity := by
  funext z x
  simp [diag,Stock.identity,h]

theorem zero (h : ∀ x, ¬ P x) : diag P = 0 := by
  funext z x
  simp [diag,h]

variable {P Q R : Scope p}

theorem mul (eq : ∀ x, R x ↔ P x ∧ Q x) :
    p.stock.mul (diag P) (diag Q) = diag R := by
  funext z x
  rw [right]
  by_cases h : Q x <;> simp [diag,eq,h]

theorem add (eq : ∀ x, R x ↔ P x ∨ Q x) (disj : ∀ x, P x → ¬ Q x) :
    diag R = diag P + diag Q := by
  funext z x
  by_cases h : P x
  · simp [diag,eq,h,disj x h]
  · simp [diag,eq,h]

end diag

/-- Restrict gate on both sides by masks. -/
def onGate (Q : Scope p) (g : Gates p) (P : Scope p) :=
  p.stock.post (diag Q) (p.stock.pre g (diag P))

theorem onGate_eval (Q : Scope p) (g : Gates p) (P : Scope p) (z x y) :
    onGate Q g P z x y = if P x ∧ Q z then g z x y else 0 := by
  rw [onGate,diag.post,diag.pre]
  split_ifs <;> grind

theorem gate_fix {Q : Scope p} {g : Gates p} {P : Scope p}
    (h : ∀ z x y, g z x y ≠ 0 → P x ∧ Q z) : onGate Q g P = g := by
  funext z x y
  rw [onGate_eval]
  by_cases e : g z x y = 0
  · simp [e]
  · rw [ite_eq_left (h _ _ _ e)]

end OAI.NumberTheory.EllipticRank.Geo
