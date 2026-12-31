module

public import OAI.Geometry.PlaneColoring.Regal.Plan.ObservationSemantics
public import OAI.Geometry.PlaneColoring.Regal.Schema

/-!
# Semantics of Regal symbols
-/

open OAI.Tactic

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Regal

open Fan FiniteModel Filter _root_.Topology
open scoped InnerProductSpace

variable {H : Cover}

def Missing (H : Cover) (x : ℂ) (p : Palette) : Prop :=
  H.Crown x ∧ p.card = 2 ∧ p ⊆ H.M x ∧ ¬ PairHas p (H.Edge x) ∧ ¬ H.Letter x p

def Shine (s : Pipes.Score H) (x : ℂ) (θ : ℝ) (t k : Bool) (c : Color) : Prop :=
  ∃ (hx : H.Crown x) (n : ℤ),
    let S := s.sectors x hx
    S.color n = c ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ),
        0 < ⟪ray (S.angle (if k then n+1 else n)), ray (shift θ t ε)⟫_ℝ

def Tan (s : Pipes.Score H) (x : ℂ) (θ : ℝ) (t : Bool) (c : Color) : Prop :=
  ∃ (hx : H.Crown x) (n : ℤ),
    let S := s.sectors x hx
    S.color n = c ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ),
        shift θ t ε + 3 / 2 ∈ Set.Ioo (S.angle n) (S.angle (n+1))

namespace Plan

variable [H.Good] [H.HasParity] (p : Plan) (s : Pipes.Score H)

def nodes : Nodes p.stage where
  toObs := p.obs s
  seat i v a := H.Crown (p.point i v) ∧ color a ∈ H.M (p.point i v)
  missing i v q := Missing H (p.point i v) (palette q)

def shade : Shade p.stage where
  toNodes := p.nodes s
  shine i v d t k a := Shine s (p.point i v) (p.angle i d) t k (color a)
  tan i v d t a := Tan s (p.point i v) (p.angle i d) t (color a)

def light : Light p.stage where
  toShade := p.shade s
  rim i v d a := H.Crown (p.point i v) ∧ H.Hull (p.point i v) (color a) (p.angle i d + 3 / 2)

def links : Links p.stage where
  toLight := p.light s
  coin i v d q := H.Crown (p.point i v) ∧ H.Pay (p.point i v) (p.angle i d) (palette q)

def force : Force p.stage where
  toLinks := p.links s
  dodge i v d q := (p.obs s).miss i v d false q ∨ (p.obs s).miss i v d true q

def symbols : Symbols p.stage where
  toForce := p.force s
  wave _ v d a u := ∃ i : Slot p,
    (color a ∈ s.letter (p.point i v) (p.angle i d) false ↔ u = true) ∧
    (color a ∈ s.letter (p.point i v) (p.angle i d) true ↔ u = false)
  exactA i v d t q := s.letter (p.point i v) (p.angle i d) t = palette q

end Plan
end OAI.Geometry.PlaneColoring.Regal
