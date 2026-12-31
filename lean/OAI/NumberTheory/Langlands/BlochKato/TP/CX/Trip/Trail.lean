module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Wire
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathLocks
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathFerry

/-!
# Trail to the other vertex

Along an edge, transfer deep classes by a relay followed by movement. When
it is time to move them back (for the edge part of the Ticket criterion),
one obtains the original classes.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path Trip

variable {I : ℕ → Type} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {R : Type} [Ring R] {D ι : Type}
variable {U F : Fabric R (HD I G)}
variable {x y z x' : ℕ} {K L : Set (HD I G)} {fee : HD I G}


namespace Trip

variable {J : Type} [Fintype J] {v : Roll F J}
variable {a : Trip I G x y} {b : Trip I G y x} {pay cost : HD I G}
variable {f : F.Op F K fee} {i : ℤ}

def trail (a : Trip I G x y) (v : Roll F J) (f : F.Op F K fee) (i) :=
  (op f i).pow J ≫ₛ a.ride v K i

@[simp] theorem trail_fee (a : Trip I G x y) (v : Roll F J) (f : F.Op F K fee) (i) :
    (a.trail v f i).fee = fee + a.fee := rfl

theorem trail_wire (hf : f.Relay pay) (m : F.Monic K cost) (p : pay ≤ fee+cost)
    {r} {o : F.Op F ∅ r} (s : a.Silent v o) (k : a.Board F K) (i) :
    a.trail v f i ≫ₛ (wire o K i).pow J =
    (wire o K i).pow J ≫ₛ a.trail v f i :=
  square_join (s.ride k i) (pow_pair (relay_op _ hf hf m p i) _)

variable {d d' e t : HD I G}
variable {α : J → (F.slot K d).H i} {w : J → (F.slot K e).H i}

theorem trail_locked (hf : f.Relay pay) (m : F.Monic K cost) (p : pay ≤ fee+cost)
    {o : F.Op F ∅ 0} (s : a.Silent v o) (k : a.Board F K)
    (ha : Locks ((wire o K i).pow J) α) (h : Lands (a.trail v f i) α w) :
    Locks ((wire o K i).pow J) w :=
  ha.forward h rfl (trail_wire hf m p s k i)

theorem trail_reverse [DecidableEq J] {can : Admit I G}
    (g : v.Glides can)
    (ca : a.Ok can) (cb : b.Ok can) (k : a.Board F K)
    (flip : b.line = turn a.line) (nn : 0 ≤ a.fee+b.fee)
    (hf : f.Relay pay) (h : Lands (a.trail v f i) α w)
    {ζ : J → (F.slot K t).H i} (target : Lands (unit ((stage F K i).pow _)) α ζ)
    (cost : d+pay ≤ t) (due : e+b.fee ≤ t) :
    Lands (b.ride v K i) w ζ := by
  obtain ⟨z, hz⟩ := (b.ride v K i).land due w
  have l : Lands ((op f i).pow J) α z :=
    (h.seq hz).cheaper (by
      rw [trail, Path.seq_assoc]
      simpa using preSeq ((op f i).pow J) (ride_back g ca cb flip k nn i))
  exact (l.erase_relay hf cost).uniq target ▸ hz

/-- From a trail between lifted positions, recover the trail at ordinary positions. -/
theorem trail_restore (hf : f.Relay pay) (m : F.Monic K cost) (p : pay ≤ fee+cost)
    {r} {o : F.Op F ∅ r} (s : a.Silent v o) (k : a.Board F K)
    {α' : J → (F.slot K d').H i} {z : J → (F.slot K t).H i}
    (h : Lands (a.trail v f i) α w)
    (ha : Lands ((wire o K i).pow J) α α') (hw : Lands ((wire o K i).pow J) w z)
    (le : d'+(fee + a.fee) ≤ t) :
    Lands (a.trail v f i) α' z := by
  have l := h.seq hw
  rw [trail_wire hf m p s k] at l
  exact l.of_seq ha le

end Trip

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
