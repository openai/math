module

public import OAI.Geometry.Langlands.EF.Shrink.Frame
public import OAI.Geometry.Langlands.EF.XorCore
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Seed: initial frame

Place a graph presentation of a lane tensor in a frame for the Euclidean-flat
argument.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Seed

open Page Filter

/-- Initial frame property. Width and XV bounds are per lane. Packet layout
depends on the type of pins, not the tensor. Row labels are constant across
each node; all live slots have bundle width `s.f`. -/
def At (s : Scale) (d : ℕ) : Prop :=
  ∀ (α : Type) [Bits α], width α ≤ s.e * s.t^20 / s.H →
    ∃ l : Layout s α, l.count ≤ s.e ∧
      ∀ N : (s.Lane → α) → ℤ, XV (s.e * s.t^20 / s.H) N →
        ∀ u : ℕ, 2^u ≤ s.b →
          ∃ (S : Schema s d u) (r : S.Floor l.count) (x : Node s → S.X),
            S.Fits s.b ∧
            Nat.card r.Active * s.f ≤ 2 * s.e * s.t^20 ∧
            (∀ x' i, S.width x' i = s.f) ∧
            ∀ z, S.tensor r (fun v => x v.1) (l.pins z) = N z

def Theorem : Prop :=
  ∀ (L : ℕ), 100 ≤ L → ∀ d : ℕ, 4 ≤ d → ∀ᶠ n in atTop, At ⟨L, n⟩ d

end OAI.Geometry.Langlands.EF.Shrink.Seed
