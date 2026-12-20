module
public import OAI.NumberTheory.EllipticRank.Oscillator.Guest.Lens
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Haven

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

open Stove

theorem limit_breaths : limit < breaths := by
  exact_mod_cast (show (limit:ℝˢ) < breaths by trop)

theorem limit_rooms : limit ≤ Radio.rooms := by
  exact_mod_cast (show (limit:ℝˢ) ≤ Radio.rooms by trop)

namespace Menu

/-- History contained in menu, usable for a spectator:
at each step, a session to play in its own fresh room. -/
abbrev Stay (m : Menu E) := HFin (limit+1) ×ᵢ (HFin limit ⟶ᵢ Pipe ⟶ᵢ m.Index)

variable {m : Menu E}

@[internal] def len (s : m.Stay) : ℕˢ := ★(s.1.val)

theorem length (s : m.Stay) : len s ≤ limit := by
  standardize; exact Nat.le_of_lt_succ s.1.isLt

@[internal] def strip (s : m.Stay) : ℕˢ ⟶ᵢ Session E :=
  ★[a := limit, b := (2:ℕˢ)^full, e := dimmer E](fun i j =>
    if h : i < a ∧ j < b then (s.2 ⟨i,h.1⟩ ⟨j,h.2⟩).val else e)

theorem mem (s : m.Stay) (i j) : strip s i j ∈ m.pred := by
  have h := m.get dimmer_quick
  standardize with h; beta_reduce; split
  · exact (s.2 _ _).property
  exact h

theorem vacant (m : Menu E) : ∃ s : m.Stay, len s = 0 := by
  have n : Nonempty m.Index := inferInstance
  standardize with n
  exact ⟨(⟨0,by omega⟩,fun _ _ => Classical.choice n),rfl⟩

instance : Testable (m.Stay) := by
  have : Testable (HFin (limit+1)) := by
    rw [testable_iff_card,hcard_hFin]
    rw [hnatCast_add,hnatCast_one]; trop
  have : Testable (HFin limit ⟶ᵢ Pipe ⟶ᵢ m.Index) := by
    apply info_testable
    rw [info_array,info_array,hcard_hFin,hcard_hFin]
    have : info m.Index ≤ _ := m.light
    have e : (2:ℕˢ)^full = QN 1200000 := rfl
    rw [e]
    trop [info_nonneg m.Index]
  unfold Stay; infer_instance

theorem extend (s : m.Stay) (p : len s < limit) {u : Session E}
    (g : Swift full u) :
    ∃ t : m.Stay, len t = len s + 1 ∧
      (∀ i < len s, strip t i = strip s i) ∧
      (∀ j < 2^full, strip t (len s) j = u j) := by
  have k : ∀ j < 2^full, u j ∈ m.pred := fun j hj => m.get (g j hj)
  standardize with p k
  refine ⟨(⟨_,?_⟩,fun i j =>
    if i.val = s.1.val then ⟨u j.val,k _ j.isLt⟩ else s.2 i j),
    rfl, fun i hi => funext fun j => ?_,fun j hj => ?_⟩
  · omega
  · simp [hi.ne]
  · beta_reduce; rw [dite_eq_left (And.intro p hj)]
    simp
