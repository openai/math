module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Ticket
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.OpenRide

/-!
# Ticket with conditional edges

Vertex part always; edge payment conditional on a coin predicate.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
open Scale Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {J : Type}

abbrev OpenPass {I : Batch} {X P : Fabric R (HD I K)} [Fintype J]
    (S : Finset (Place ℚ)) (active : ℕ → Prop) (v : Roll P J)
    (sp : P.Spin) (A : Set (Ship X J S))
    (coin : ℕ → ℕ → HS I K → Ship X J S → Prop)
    (r : Crossing P X J S) : Prop :=
  ∀ ζ ∈ A,
    (∀ x, active x → ∃ p : Wharf P J S x ∅, (∀ i, p i ∈ sp.dot ∅ (port S x) 1) ∧
       ∀ k, Star active x k → (incident p k, incident (ζ x) k) ∈ r x k) ∧
    ∀ x y a, active x → active y → x ≠ y → Mail a → coin x y a ζ →
      ∃ w, (wMove S v x y a w, incident (ζ x) _) ∈ r x {seam x y a} ∧
        (wUp S x y _ w, incident (ζ y) _) ∈ r y {seam x y a}

def OpenTicket {I : Batch} {X P : Fabric R (HD I K)} [Fintype J]
    (S : Finset (Place ℚ)) (trial : HS I K → Prop) (active : ℕ → Prop)
    (z : ℕ) (v : Roll P J) (tp : Roll P MonoT) (tx : Roll X MonoT)
    (sp : P.Spin) (A : Set (Ship X J S))
    (coin : ℕ → ℕ → HS I K → Ship X J S → Prop) : Prop :=
  ∃ r : Crossing P X J S,
    (∀ x k, Star active x k → ∀ p a, (p, a) ∈ r x k →
      ∀ h, trial h → ∀ d e, 0 < d → 0 < e →
        (test S tp x z k h d e p = 0 ↔ test S tx x z k h d e a = 0)) ∧
    OpenPass S active v sp A coin r

variable {I : Batch} {X P : Fabric R (HD I K)} [Fintype J]
  {S : Finset (Place ℚ)} {trial : HS I K → Prop} {active : ℕ → Prop}
  {z : ℕ} {v : Roll P J} {tp : Roll P MonoT} {tx : Roll X MonoT}
  {sp : P.Spin} {A : Set (Ship X J S)}

theorem OpenTicket.ticket {coin : ℕ → ℕ → HS I K → Ship X J S → Prop}
    (h : OpenTicket S trial active z v tp tx sp A coin)
    {B : Set (Ship X J S)} (hs : B ⊆ A)
    (hc : ∀ ζ ∈ B, ∀ x y a, active x → active y → x ≠ y → Mail a → coin x y a ζ) :
    Ticket S trial active z v tp tx sp B := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun ζ hz => ?_⟩
  obtain ⟨hver, he⟩ := h ζ (hs hz)
  exact ⟨hver, fun x y a hx hy ne ma =>
    he x y a hx hy ne ma (hc ζ hz x y a hx hy ne ma)⟩

open _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream in
theorem OpenTicket.surface {vx : Roll X J} {sx : X.Spin}
    (h : OpenTicket S trial active z v tp tx sp
      {ζ | OpenSurf S active sx ζ} (OpenEdge S vx sx)) :
    Ticket S trial active z v tp tx sp {ζ | Surface S active vx sx ζ} := by
  apply h.ticket
  · rintro _ ⟨α, rfl, j⟩
    exact ⟨α, rfl, j.single⟩
  · rintro _ ⟨α, rfl, j⟩ x y _ hx hy ne ⟨e, he, rfl⟩
    exact ⟨α, e, he, rfl, rfl, j.single x hx, j.rides y x _ hy hx ne.symm he.turn⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
