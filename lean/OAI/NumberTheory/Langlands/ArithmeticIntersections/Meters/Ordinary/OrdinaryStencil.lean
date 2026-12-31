module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Ordinary
public import OAI.NumberTheory.Langlands.Digit.Moves
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.Digit.MovesBound
import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryLimit
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-! # Stencil for ordinary systems -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary

open Filter Topology BLine

variable {K : LabelKit} {p : Nat.Primes}

local notation "Gr" => Tilt p (Cp p)

open Digit

inductive Motion (o : OrdFrame) (S : Study Gr) (V : Set (BLine Gr)) :
    ∀ A, (Gr → (samples o).Draw p A) → Prop
  | mk (D : o.replica) [∀ i, PPower p (D.seq i)]
      (U : Gr → OShell p (fun i => D.seq i)) (hU : OMovesOn o.digitScale S V U) :
      Motion o S V D.obj.lab (fun z => .mk (σ := samples o) (p := p) ⟨D, U z⟩)

def stencil (o : OrdFrame) : Stencil (samples o) := fun _ S V => Motion o S V

theorem stencil_valid [API] (o : OrdFrame) (Y : Shots o.kit) (E : Extra o Y) :
    (stencil o).Valid (script o Y E) := by
  intro p S V A hV h x hx
  cases hx with
  | mk D U hU =>
    have : o.digitScale.Rate (fun i => D.seq i) := ⟨o.finiteRate D⟩
    constructor
    · obtain ⟨a,b, hb⟩ := hU.bounded
      have hb' (z) (hz : pt z ∈ V) : o.digitScale.Between a b (U z) := by
        filter_upwards [hU.moves, hb] with i hi hbi
        exact ⟨hi.isShell hz, hbi z hz⟩
      refine ⟨(2 * (max b 0 - min a 0))^2 * (o.digit p D).mass, fun z hz => ?_⟩
      have ok : Name.ok (p := p) ⟨D, U z⟩ := ⟨inferInstance, hU.valid hz⟩
      simpa only [Samples.Draw.sq, script, samples, ite_eq_left ok] using
        (hb' z hz).window.dSq_std_bound
    · intro z hz ε hε
      have hy : ∀ᶠ y in 𝓝 z, pt y ∈ V := continuous_pt.continuousAt (hV.mem_nhds hz)
      obtain ⟨W,hW,hW'⟩ := hU.equicont z hz (ε/2) (by positivity)
      filter_upwards [hy, hW] with y hy hy'
      refine ⟨_, lt_of_le_of_lt ?_ (half_lt_self hε),
        .inl ⟨rfl, Test.dist D (hU.valid hy) (hU.valid hz)⟩⟩
      exact le_of_tendsto (Scale.tendsto_dSq (hU.valid hy) (hU.valid hz))
        (hW'.mono fun i hi => (hi y hy').le)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary
