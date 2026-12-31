module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Afford
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.View
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentAPI

/-!
Paid views and transfer of broad price estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}
variable {pmt : A.Cargo}

/-- Section after paying passive input. -/
abbrev paid (pmt : A.Cargo) (r : A.Route) : A.View :=
  ⟨r, fun n => (pmt n (r n)).val⟩

def Home (pmt : A.Cargo) : Prop :=
  ∀ᶠ n in A.U, ∀ i, Resident (A.scene n i) (pmt n i)

namespace World

private lemma through_self {c : LocalScene p N} [Finite M] (K : Kit c.s p N M)
    (x : State c.D.data M) : Through c x.val K x.val 0 := by
  intro _ _ g H _ _ T _
  rw [EReal.coe_zero, Probe.shift_zero, total, mul_right_comm, ← Probe.pull_mul]
  rw [show x.val * x.val = _ from State.mul_self x]

lemma paid_free (pmt : A.Cargo) (w : A.World) (r : A.Route) :
    (w.seat (paid pmt r)).Allows (fun n => pmt n (r n)) := by
  intro z hz
  apply Eventually.of_forall
  intro n
  exact Through.mono (through_self _ (pmt n (r n))) le_rfl hz.le

lemma Permit.extend (h : u.Permit pmt a) (s : u ≤ v) :
    v.Permit pmt a := by
  intro z hz
  filter_upwards [h z hz, sub s] with _ h s i
  exact (h i).extend s

variable [Process] [Helpers]

lemma Permit.of_via
    (h : ∀ r, (w.via r).Permit (fun n => pmt n (r n)) a) :
    w.Permit pmt a := by
  intro z hz
  apply Family.uniform
  exact fun r => (h r z hz).mono fun _ h => Fund.of_through h

lemma Permit.of_free (h : v.Permit pmt a) (hm : Home pmt) (s : u.Free v) :
    u.Permit pmt a := by
  intro z hz
  obtain ⟨b, ha, hb⟩ := exists_between hz
  filter_upwards [s (z-b) (sub_pos.mpr hb), u.safe, hm, h b ha] with _ c hs hm h i
  obtain ⟨_, c⟩ := c
  exact (Fund.reflect (c i) hs (hm i) (h i)).mono le_rfl (by linarith)

lemma permit_back (hm : Home pmt)
    (h : ∀ᶠ v in w.future, ∀ r, (v.via r).Permit (fun n => pmt n (r n)) a) :
    w.Permit pmt a :=
  let ⟨_, s, h⟩ := attained h
  (Permit.of_via h).of_free hm s

lemma Allows.buy (h : w.Allows pmt) (k : ∀ r, (w.seat (paid pmt r)).Has S)
    (hp : w.Prepared S) : w.Has S := by
  intro z hz
  apply Family.uniform
  intro r
  filter_upwards [h _ (half_pos hz), k r _ (half_pos hz), hp.program] with n h k hp
  exact ((h (r n)).buy k (hp _)).mono (by linarith)

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
