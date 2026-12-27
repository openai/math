module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetSlotPane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MotionDefs
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Locally varying fees

For a shiftless motion, `AtFee` tests the existence of a representative
worthy of a prescribed local bound at a single place. If several such
tests are required we don't ask the same representative to witness them.

This file establishes fee calculus and a predicate `Allows` under which
an action on slots will be defined for locally constant families of
motions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory SharedCat P2

variable {C : Type*} [Category* C] {W : Pole ⥤ C}

namespace SharedCat.Motion

def AtFee (a : Motion W W) (x : Label) (r : ℝ) : Prop :=
  ∃ k : Pole, a.Admits k ∧ k x ≤ r

variable {x : Label} {r t : ℝ} {a b : Motion W W} {k : Pole}

lemma Admits.atFee (h : a.Admits k) (x) : a.AtFee x (k x) :=
  ⟨_, h, le_rfl⟩

namespace AtFee

lemma mono : a.AtFee x r → r ≤ t → a.AtFee x t
  | ⟨_,h,h'⟩, le => ⟨_, h, h'.trans le⟩

variable [Preadditive C]

lemma one : AtFee (1 : Motion W W) x 0 :=
  Admits.one.atFee x

lemma zero : AtFee (0 : Motion W W) x r := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  obtain ⟨c,hc⟩ : ∃ c : Cell, x ∈ c.set := by
    rcases x with x | x
    · exact ⟨.place F (x.res F), x, rfl, rfl⟩
    · exact ⟨.time ⟨F, F.res x.g, x.t, x.t+1, by simp⟩,
        x, ⟨⟨le_rfl, show x.t < x.t+1 by simp⟩, rfl⟩, rfl⟩
  exact ⟨r • c.pole, .zero, by simp [c.pole_apply_mem hc]⟩

lemma add : a.AtFee x r → b.AtFee x r → (a + b).AtFee x r
  | ⟨k,h,h'⟩, ⟨l,g,g'⟩ =>
    ⟨k ⊔ l, (h.mono le_sup_left).add (g.mono le_sup_right), sup_le h' g'⟩

lemma neg : a.AtFee x r → (-a).AtFee x r
  | ⟨_,h,h'⟩ => ⟨_, h.neg, h'⟩

lemma sub (ha : a.AtFee x r) (hb : b.AtFee x r) : (a - b).AtFee x r := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

lemma mul : a.AtFee x r → b.AtFee x t → (a * b).AtFee x (r + t)
  | ⟨_,h,h'⟩, ⟨_,g,g'⟩ => ⟨_, h.mul g, add_le_add h' g'⟩

lemma nsmul : a.AtFee x r → (n : ℕ) → (n • a).AtFee x r
  | ⟨_,h,h'⟩, n => ⟨_, h.nsmul n, h'⟩

lemma zsmul : a.AtFee x r → (z : ℤ) → (z • a).AtFee x r
  | ⟨_,h,h'⟩, z => ⟨_, h.zsmul z, h'⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Motion W W}
    (h : ∀ i ∈ s, (f i).AtFee x r) : (∑ i ∈ s, f i).AtFee x r :=
  Finset.sum_induction f (fun p => p.AtFee x r) (fun _ _ => add) zero h

end AtFee

end SharedCat.Motion

namespace P3.Pane

variable {v : Place ℚ} {S T U : Pane v} {k : Pole}

/-- Pointwise allowed increase. Used on `T.region`. -/
def room (S T : Pane v) : Pole := (T.hi - S.hi) ⊓ (T.lo - S.lo)

lemma le_room (S T : Pane v) (x : Label) (r : ℝ) :
    r ≤ S.room T x ↔ S.hi x + r ≤ T.hi x ∧ S.lo x + r ≤ T.lo x := by
  simp [room, le_sub_iff_add_le']

lemma canMove_iff : S.CanMove k T ↔
    T.region ⊆ S.region ∧ ∀ x ∈ T.region, k x.lab ≤ S.room T x.lab := by
  simp only [le_room]
  exact ⟨fun h => ⟨h.sub, fun x hx => ⟨h.hi x hx, h.lo x hx⟩⟩,
    fun h => ⟨h.1, fun x hx => (h.2 x hx).1, fun x hx => (h.2 x hx).2⟩⟩

lemma CanMove.le_room (h : S.CanMove k T) : ∀ x ∈ T.region, k x.lab ≤ S.room T x.lab :=
  (canMove_iff.mp h).2

@[simp] lemma room_self (S : Pane v) : S.room S = 0 := by simp [room]

lemma add_room_le (S T U : Pane v) : S.room T + T.room U ≤ S.room U := by
  intro x
  obtain ⟨h₁,h₂⟩ := (S.le_room T x _).mp le_rfl
  obtain ⟨h₃,h₄⟩ := (T.le_room U x _).mp le_rfl
  rw [le_room, Pole.add_apply]
  constructor <;> linarith

structure Allows (S T : Pane v)
    (a : LocallyConstant (PlaceOver v) (Motion W W)) : Prop where
  subset : T.region ⊆ S.region
  fee : ∀ x ∈ T.region, (a x).AtFee x.lab (S.room T x.lab)

lemma CanMove.allows (h : S.CanMove k T) {a : Motion W W} (ha : a.Admits k) :
    S.Allows T (LocallyConstant.const _ a) :=
  ⟨h.sub, fun x hx => (ha.atFee x.lab).mono (h.le_room x hx)⟩

lemma CanMove.allows_motion (h : S.CanMove k T) (f : Sat W W k) :
    S.Allows T (LocallyConstant.const _ f.motion) :=
  h.allows (Motion.admits_motion f)

namespace Allows

variable {a b : LocallyConstant (PlaceOver v) (Motion W W)}

lemma congr (ha : S.Allows T a) (e : ∀ x ∈ T.region, a x = b x) :
    S.Allows T b :=
  ⟨ha.subset, fun x hx => (e x hx) ▸ ha.fee x hx⟩

variable [Preadditive C]

lemma zero (h : T.region ⊆ S.region) : Allows (W := W) S T 0 :=
  ⟨h, fun _ _ => .zero⟩

lemma one (h : S.CanMove 0 T) : Allows (W := W) S T 1 :=
  h.allows .one

lemma refl (S : Pane v) : Allows (W := W) S S 1 :=
  .one (.refl _)

lemma add (ha : S.Allows T a) (hb : S.Allows T b) : S.Allows T (a+b) :=
  ⟨ha.subset, fun x hx => (ha.fee x hx).add (hb.fee x hx)⟩

lemma neg (ha : S.Allows T a) : S.Allows T (-a) :=
  ⟨ha.subset, fun x hx => (ha.fee x hx).neg⟩

lemma sub (ha : S.Allows T a) (hb : S.Allows T b) : S.Allows T (a-b) :=
  ⟨ha.subset, fun x hx => (ha.fee x hx).sub (hb.fee x hx)⟩

lemma nsmul (ha : S.Allows T a) (n : ℕ) : S.Allows T (n • a) :=
  ⟨ha.subset, fun x hx => (ha.fee x hx).nsmul n⟩

lemma zsmul (ha : S.Allows T a) (z : ℤ) : S.Allows T (z • a) :=
  ⟨ha.subset, fun x hx => (ha.fee x hx).zsmul z⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → LocallyConstant (PlaceOver v) (Motion W W)}
    (h : T.region ⊆ S.region) (hf : ∀ i ∈ s, S.Allows T (f i)) :
    S.Allows T (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) (zero h) hf

lemma mul (hb : T.Allows U b) (ha : S.Allows T a) : S.Allows U (b * a) := by
  refine ⟨hb.subset.trans ha.subset, fun x hx => ?_⟩
  apply ((hb.fee x hx).mul (ha.fee x (hb.subset hx))).mono
  rw [add_comm]
  exact S.add_room_le T U x.lab

lemma pre (hb : T.Allows U b) (h : S.CanMove 0 T) : S.Allows U b := by
  simpa using hb.mul (.one h)

lemma post (ha : S.Allows T a) (h : T.CanMove 0 U) : S.Allows U a := by
  simpa using (one h).mul ha

end Allows
end P3.Pane
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
