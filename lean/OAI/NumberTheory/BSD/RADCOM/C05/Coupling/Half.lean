module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Marked
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindMask
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Image

/-!
# One kind extended trivially to two kinds

Given a rational tensor wall system of one kind, restrict the widths to
that kind, letting all other walls act by identity. Gives a coherent
system. For true kind we can do this with marker as well.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Sheet.Arr Kinds
open scoped Classical

def side (k : Kinds) (c : Bool) (pool : Set ℕ) : Set ℕ :=
  {i ∈ pool | k i = c}

structure Half (C : Sheet) [C.Tensor] [C.Length] (k : Kinds) (pool : Set ℕ) (c : Bool) where
  Y : TensorWalls C
  std : Y.IsStd (side k c pool) false

namespace Half

variable {C : Sheet} [C.Tensor] [C.Length] {k : Kinds} {pool : Set ℕ} {c : Bool}
  (F : Half C k pool c)

def pr (_F : Half C k pool c) (A : HMat ℕ) := A.onSet (k ⁻¹' {c})
abbrev pt (_F : Half C k pool c) := k.part c

def X (s A) := F.Y.X (F.pt s) (F.pr A)
def mul (s t A B) := F.Y.mul (F.pt s) (F.pt t) (F.pr A) (F.pr B)
def d (s) (p : Wall ℤ) (A) :=
  if c = k.rayKind p.v then F.Y.d (F.pt s) p (F.pr A) else (F.X s A).id

def W : TensorWalls C where
  wall s := ⟨F.X s, F.d s⟩
  mul := F.mul


variable {s t u : Finset ℕ} {A B H : HMat ℕ} {p q : Wall ℤ}
abbrev D (k : Kinds) (s) := k.dom s false

theorem sub (hs : ↑s ⊆ pool) : ↑(F.pt s) ⊆ side k c pool :=
  fun _ hi ↦ ⟨hs (part_subset k c s hi), kind_of_mem_part hi⟩

theorem dj (st : Disjoint s t) : Disjoint (F.pt s) (F.pt t) :=
  st.mono (part_subset ..) (part_subset ..)

theorem un : F.pt (s ∪ t) = F.pt s ∪ F.pt t := part_union ..

theorem empty : F.pt ∅ = ∅ := part_empty ..

theorem add : F.pr (A+B) = F.pr A + F.pr B := by simp [pr]
theorem zero : F.pr 0 = 0 := by simp [pr]

theorem valid (h : (D k s).Valid A) : (WallDom.rat (F.pt s)).Valid (F.pr A) :=
  (h.part c).axes

theorem step (hp : (D k s).Step p) (e : c = k.rayKind p.v) :
    (WallDom.rat (F.pt s)).Step p := by
  subst c; exact (dom_le_axes ..).step (step_part hp)

theorem pos (hp : (D k s).Step p) (e : c = k.rayKind p.v) :
    F.pr (A+p.wt) = F.pr A + p.wt := by
  subst c; rw [F.add]; exact congrArg _ (wt_onSet_eq hp)

theorem neg (hp : (D k s).Step p) (e : c ≠ k.rayKind p.v) :
    F.pr (A+p.wt) = F.pr A := by
  have j : F.pr p.wt = 0 := wt_onSet_eq_zero hp e
  rw [F.add, j, add_zero]


theorem old (hs : ↑s ⊆ pool) :
    (F.Y.wall (F.pt s)).IsRat (F.pt s) 1 := F.std.std (F.sub hs)

theorem on (hs : ↑s ⊆ pool) (a : (D k s).Valid A) (hp : (D k s).Step p) :
    F.d s p A :ₒ F.X s A ⟶ F.X s (A + p.wt) := by
  unfold d X
  split
  · rw [F.pos hp ‹_›]
    exact (F.old hs).laws.on (F.valid a) (F.step hp ‹_›)
  · rw [F.neg hp ‹_›]; exact ⟨rfl,rfl⟩

theorem id_d (e : c ≠ k.rayKind p.v) (s A) :
    F.d s p A = (F.X s A).id := ite_eq_right e

private theorem comm_neg (hs : ↑s ⊆ pool) (a : (D k s).Valid A)
    (hp : (D k s).Step p) (hq : (D k s).Step q) (e : c ≠ k.rayKind p.v) :
    F.d s q (A + p.wt) ⊚ F.d s p A = F.d s p (A + q.wt) ⊚ F.d s q A := by
  have h := F.on hs a hq
  have eqn : F.d s q (A+p.wt) = F.d s q A := by unfold d X; rw [F.neg hp e]
  rw [eqn, F.id_d e, F.id_d e, id_comp h.tgt, comp_id h.src]

theorem laws (hs : ↑s ⊆ pool) : (F.W.wall s).Laws (D k s) := by
  change WallRep.Laws ⟨F.X s, F.d s⟩ _
  constructor
  · exact fun a p ↦ F.on hs a p
  all_goals dsimp only

  · intro A p a hp z; unfold d; split
    · exact (F.old hs).laws.zero (F.valid a) (F.step hp ‹_›) z
    · rfl
  · intro A p q a hp hq same
    unfold d X
    rw [Wall.v_add, ← same.1]
    split
    · rw [F.pos hp ‹_›]
      exact (F.old hs).laws.add (F.valid a) (F.step hp ‹_›)
        (F.step hq (by rwa [← same.1])) same
    · rw [F.neg hp ‹_›, id_comp]; rfl
  · intro A p q a hp hq
    by_cases e : c = k.rayKind p.v
    case neg => exact F.comm_neg hs a hp hq e
    by_cases j : c = k.rayKind q.v
    case neg => exact (F.comm_neg hs a hq hp j).symm
    simp only [d, ite_eq_left e, ite_eq_left j, F.pos hp e, F.pos hq j]
    exact (F.old hs).laws.comm (F.valid a) (F.step hp e) (F.step hq j)

theorem cover_active (hs : ↑s ⊆ pool) (a : (D k s).Valid A)
    (hp : (D k s).Step p) (hq : (D k s).Step q) (alt : p.Alt q)
    (ne : (F.X s A).full ≠ ⊥) (e : c = k.rayKind p.v) :
    (F.d s q (A+p.wt)).im ⊔ (F.d s p (A+q.wt)).im = (F.X s (A+p.wt+q.wt)).full := by
  have j : c = k.rayKind q.v := by rwa [← alt.1]
  simp only [d, X, ite_eq_left e, ite_eq_left j, F.pos hp e, F.pos hq j]
  exact (F.old hs).cover (F.valid a) (F.step hp e) (F.step hq j) alt ne


theorem on_mul (hs : ↑s ⊆ pool) (ht : ↑t ⊆ pool) (st : Disjoint s t)
    (a : (D k s).Valid A) (b : (D k t).Valid B) :
    F.mul s t A B :ₒ F.X s A * F.X t B ⟶ F.X (s ∪ t) (A+B) := by
  unfold X; rw [F.un, F.add]
  exact F.std.coherent.on (F.sub hs) (F.sub ht) (F.dj st) (F.valid a) (F.valid b)

theorem action : F.W.RightAction pool (D k) (D k) F.W := by
  constructor
  · exact fun hs ht st a b ↦ F.on_mul hs ht st a b
  · exact fun hs ht st a b ↦ F.std.coherent.iso (F.sub hs) (F.sub ht) (F.dj st)
      (F.valid a) (F.valid b)
  all_goals dsimp only [TensorWalls.d, TensorWalls.X, W]
  · intro s A hs a
    unfold mul; rw [F.empty, F.zero]
    exact F.std.coherent.mul_unit (F.sub hs) (F.valid a)
  · intro s t u A B H hs ht hu st su tu a b h
    simp only [mul, F.un, F.add]
    exact F.std.coherent.assoc (F.sub hs) (F.sub ht) (F.sub hu)
      (F.dj st) (F.dj su) (F.dj tu) (F.valid a) (F.valid b) (F.valid h)
  all_goals
    intro s t A B p hs ht st a b hp
    unfold mul d X
    rw [F.un, F.add (A:=A) (B:=B)]
    have m := F.std.coherent.on (F.sub hs) (F.sub ht) (F.dj st) (F.valid a) (F.valid b)
    split
    case isFalse => rw [F.neg hp ‹_›, ← Ob.id_mul, comp_id m.src, id_comp m.tgt]
    rw [F.pos hp ‹_›]
  · exact F.std.coherent.d_left (F.sub hs) (F.sub ht) (F.dj st)
      (F.valid a) (F.valid b) (F.step hp ‹_›)
  · exact F.std.coherent.d_right (F.sub hs) (F.sub ht) (F.dj st)
      (F.valid a) (F.valid b) (F.step hp ‹_›)

theorem unit : F.X ∅ 0 = 1 := by
  rw [X, F.empty, F.zero]
  exact F.std.coherent.unit

theorem coherent : F.W.Coherent pool (D k) where
  toRightAction := F.action
  unit := F.unit
  comm hs ht st a b :=
    F.std.coherent.comm (F.sub hs) (F.sub ht) (F.dj st) (F.valid a) (F.valid b)

theorem pt_self (hs : k.Mono c s) : F.pt s = s := hs.part_eq_self

theorem pr_self (hs : k.Mono c s) (a : (WallDom.rat s).Valid A) :
    F.pr A = A := hs.onSet_eq_self a.on

theorem X_self (hs : k.Mono c s) (a : (WallDom.rat s).Valid A) :
    F.X s A = F.Y.X s A := by rw [X, F.pt_self hs, F.pr_self hs a]

theorem mul_self (hs : k.Mono c s) (ht : k.Mono c t)
    (a : (WallDom.rat s).Valid A) (b : (WallDom.rat t).Valid B) :
    F.mul s t A B = F.Y.mul s t A B := by
  rw [mul, F.pt_self hs, F.pt_self ht, F.pr_self hs a, F.pr_self ht b]


theorem kind (hs : k.Mono c s) (hp : (WallDom.rat s).Step p) :
    k.rayKind p.v = c :=
  hs.rayKind_eq (hs.rayOn hp.ray)

theorem d_self (hs : k.Mono c s) (a : (WallDom.rat s).Valid A)
    (hp : (WallDom.rat s).Step p) : F.d s p A = F.Y.d s p A := by
  rw [d, ite_eq_left (kind hs hp).symm, F.pt_self hs, F.pr_self hs a]

variable {i : Bool} (ne : c ≠ i)
include ne

theorem pt_other (hs : k.Mono i s) : F.pt s = ∅ := hs.part_eq_empty ne

theorem pr_other (hs : k.Mono i s) (a : (WallDom.rat s).Valid A) :
    F.pr A = 0 := hs.onSet_eq_zero ne a.on

theorem X_other (hs : k.Mono i s) (a : (WallDom.rat s).Valid A) :
    F.X s A = 1 := by rw [X, F.pt_other ne hs, F.pr_other ne hs a, F.std.coherent.unit]

theorem mul_other (hs : k.Mono i s) (ht : k.Mono i t)
    (a : (WallDom.rat s).Valid A) (b : (WallDom.rat t).Valid B) :
    F.mul s t A B = 1 := by
  rw [mul, F.pt_other ne hs, F.pt_other ne ht, F.pr_other ne hs a, F.pr_other ne ht b,
    F.std.coherent.mul_unit (by simp) (WallDom.valid_zero ..), F.std.coherent.unit, Ob.id_one]

theorem d_other (hs : k.Mono i s) (a : (WallDom.rat s).Valid A)
    (hp : (WallDom.rat s).Step p) : F.d s p A = 1 := by
  rw [F.id_d (by rwa [kind hs hp]), F.X_other ne hs a, Ob.id_one]

end Half

end OAI.NumberTheory.BSD.RADCOM.C05
