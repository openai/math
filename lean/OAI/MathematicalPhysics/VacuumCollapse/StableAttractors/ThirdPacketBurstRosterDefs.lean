module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstOp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitTime

/-!
# Birth schedule properties

Per pulse (`Timed`): times and corresponding frequencies, depths.
`flight` covers early launch through slot ramp; `span` from there
to freeze; `season` for fire/flash (through depth a little above 1).

For the system (`Roster`): also echo (period shifts), counting,
and a choice of finite range of summation to use near any time.

These properties hold usually (`Roster` file).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section
public section

/-! ## Flight windows -/

section
namespace Packet

open Ep (K p rates slotLag)

namespace Birth

variable [Epoch]
variable (b : Birth)

theorem d_pos (t : ℝ) : 0 < b.d t := Real.exp_pos _

theorem d_mul_exp (s t : ℝ) : b.d s * Real.exp (rates.κ * (t - s)) = b.d t := by
  unfold d Wedge.depth
  rw [← Real.exp_add]
  congr 1
  ring

theorem L_mul_exp (s t : ℝ) : b.L s * Real.exp (-rates.κ * (t - s)) = b.L t := by
  unfold L
  rw [← b.d_mul_exp s t, neg_mul, Real.exp_neg, div_mul_eq_mul_div]
  ring

@[expose] section

variable [Cur]

def flight : Set ℝ := Set.Icc (b.early - 2 * slotLag) (b.early + 2 * slotLag)

def span : Set ℝ := Set.Icc (b.slot - 5) (b.freeze + 5)

def season : Set ℝ := Set.Icc (b.slot - 10) (b.atDepth (-0.03))

end
end Birth

@[expose] section
variable [Epoch]

/-- Timing estimates. -/
structure Timed (b : ℋ Birth) : Prop where
  freq : Ev (∀ t : ℝ, b.L t / (K.val ^ p * Real.exp (-rates.κ * (t - b.early))) ∈
    Set.Icc 1 (Real.exp (rates.κ * Ep.Δ)))
  flight {t : ℋ ℝ} : Ev (t ∈ b.flight) → Air b t
  time : Ev (100 < slotLag ∧ b.slot + 2 * slotLag < b.freeze ∧ b.span ⊆ b.season)
  freeze : K.Mag (-0.65 * p) (b.d b.freeze)
  age : K.Bd (-10000 * Ep.theta) (Real.exp (b.slot - b.freeze))
  span {t : ℋ ℝ} : Ev (t ∈ b.span) → K.Lo (-1.01 * p) (b.d t) ∧ K.Bd (-0.65 * p) (b.d t)
  season {t : ℋ ℝ} : Ev (t ∈ b.season) → K.Lo (-1.01 * p) (b.d t) ∧ K.Bd (0.03 * p) (b.d t)
  localize : Ev (b.season ⊆ Set.Icc
    (b.early - 1.1 * Ep.s * p * Real.log K.val) (b.early + 1.1 * Ep.s * p * Real.log K.val))

end

end Packet
end

/-! ## System -/

@[expose] def Packet.BID.shift (i : Packet.BID) (j : ℤ) : Packet.BID :=
  (i.1 + j, i.2)

namespace Ep

open Packet

@[expose] section
variable [Epoch]

/-- Testing a single packet: the key identifies a valid birth family. -/
def Born (i : ℋ BID) : Prop := Ev (i.2 ∈ origins)

def watchLength : ℋ ℝ := 2 * s * p * Real.log K.val

/-- A finite (subpower size) set of packets covering all those potentially active
at the given time (or within 1). -/
def watch : ℋ (ℝ → Finset BID) :=
  fun t =>
    let b := t - printTime false
    let I := Finset.Icc ⌊(b - watchLength) / Δ⌋ ⌈(b + watchLength) / Δ⌉
    I ×ˢ origins

/-- Absolute schedule. -/
structure Roster : Prop where
  proper {i : ℋ BID} : Born i → Proper (birth i)
  timed {i : ℋ BID} : Born i → Timed (birth i)
  early : Ev (∀ i : BID, i.2 ∈ origins → (birth i).early = earlyTime i.1)
  echo : Ev (∀ i : BID, i.2 ∈ origins → ∀ j, birth (i.shift j) = (birth i).shift (mark j))
  card : K.Bd 0 (origins.card : ℋ ℝ)
  watch (t : ℋ ℝ) : K.Bd 0 ((Ep.watch t).card : ℋ ℝ)
  keys : Ev (∀ t, ∀ i ∈ Ep.watch t, i.2 ∈ origins)
  cover : Ev (∀ i : BID, i.2 ∈ origins → ∀ s t : ℝ, |s - t| ≤ 1 →
    s ∈ (birth i).season ∪ (birth i).flight → i ∈ Ep.watch t)

end

end Ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
