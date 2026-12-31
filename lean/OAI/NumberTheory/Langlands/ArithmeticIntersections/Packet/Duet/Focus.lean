module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Spiel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Ledger.Ticket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Bid

/-!
# Ticket for the normalized target on the two-packet word
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {K : WordKit}
namespace Duet
variable {A : Station G ι K} {j : ι} {T : K.Stabilization}

def ask (A : Station G ι K) (Q : Chart G ι) (j : ι) (f : Profile G) : Row K (port Q.pack) :=
  A.slot Q.pack.level (Q.base + Finsupp.single j f)

def focus (A : Station G ι K) (T : K.Stabilization)
    (Q : Chart G ι) (j : ι) (f : Profile G) : Cut T.space :=
  dot T Q.wire.place (ask A Q j f)

theorem focus_bid (m : A.MDS) {Q : Chart G ι} (high : 2 ≤ Q.pack.level)
    (f : Profile G) {d : ℝ} (hd : 0 ≤ d) :
    (T.gauge (A.gauge j)).bid d ((A.forum T m).slots.slot Q (.single j f)) =
      Q.pack.size * (T.gauge (A.gauge j)).bid d (focus A T Q j f) := by
  change (T.gauge (A.gauge j)).bid d (Cut.copies Q.pack.keys
    ((A.forum T m).slot Q.pack (Q.base + Finsupp.single j f))) = _
  rw [A.slot_forum_high T m _ high, Space.Gauge.bid_copies _ hd, Pack.card_keys]
  rfl

namespace Pair

variable {p : Pack} {Q : Chart G ι} (m : A.MDS) (P : Pair p Q.pack)
variable {f : Profile G} {a d : ℝ}

private theorem fare {b : ℝ} (lb : ∀ x w, Pays (A.gauge j _ x) w →
    b ≤ w + d * (dot T P.loc x).rk + a * (focus A T Q j f).gap (dot T P.loc x)) :
    (P.ledger A T m j).Fare a d ((A.forum T m).slots.slot Q (.single j f))
      (Q.pack.size * b) := by
  rintro c ⟨X, u, pay, le⟩
  obtain ⟨x, w, rfl, px, pw⟩ := pay
  let F := K.cyl ((port Q.pack).inl (port p)) (ask A Q j f)
  have blown : Cut.axis p.keys ⊗ᵤ (A.forum T m).slots.slot Q (.single j f)
      = blow T P.loc P.keys F := P.blow_hor A T m _
  have fc : dot T P.loc F = focus A T Q j f := dot_cyl ..
  rw [blown, blow_gap, blow_rk, ← dot_rk T P.loc x, fc, P.card] at le
  rw [P.card] at pw
  have n := mul_pos p.size_pos Q.pack.size_pos
  linear_combination pw + le + (p.size * Q.pack.size) * lb x w px

variable [NoMinOrder ι] [T2Space G] [SecondCountableTopology G]

theorem ticket (gen : (A.forum T m).slots.Generated) (hq : Q.Fresh j) (hf : f.Jordan) :
    Ticket T (A.gauge j) P.loc (focus A T Q j f) := by
  intro d a hd ha ε he
  by_contra! fail
  have k := (P.ledger A T m j).fare_le_bid gen (A.weak_forum T m) hq hf ha hd
    (P.fare m (fun x w p => (fail x w p).le))
  change _ ≤ (T.gauge (A.gauge j)).bid d _ at k
  rw [focus_bid m P.hor _ hd, mul_le_mul_iff_right₀ Q.pack.size_pos] at k
  exact (lt_add_of_pos_right _ he).not_ge k

end Pair
end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
