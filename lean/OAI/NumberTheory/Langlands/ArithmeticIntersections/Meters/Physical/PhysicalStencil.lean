module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical
public import OAI.NumberTheory.Langlands.Digit.Moves
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
import OAI.NumberTheory.Langlands.Digit.MovesBound
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-! # Stencil for physical systems -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical

open Filter Topology BLine

variable {K : LabelKit} {p : Nat.Primes}

local notation "Gr" => Tilt p (Cp p)

open Digit

inductive Motion (S : Study Gr) (V : Set (BLine Gr)) :
    ∀ A, (Gr → samples.Draw p A) → Prop
  | mk (D : ALab finiteKit) [PPower p D] (U : Gr → DShell p D)
      (hU : MovesOn S V U) :
      Motion S V D.lab (fun z => .mk (σ := samples) (p := p) ⟨D, U z⟩)

def stencil : Stencil samples := fun _ S V => Motion S V

theorem stencil_valid [ShellAPI] (T : PlaceTower) : stencil.Valid (script T) := by
  intro p S V A hV h x hx
  cases hx with
  | mk D U hU =>
    constructor
    · obtain ⟨M,hM⟩ := hU.presented.dSq_bounded
      refine ⟨M, fun z hz => ?_⟩
      have ok : Name.ok (p := p) ⟨D, U z⟩ := ⟨inferInstance, hU.isShell hz⟩
      simpa only [Samples.Draw.sq, script, samples, ite_eq_left ok] using hM z hz
    · intro z hz ε hε
      have hy : ∀ᶠ y in 𝓝 z, pt y ∈ V := continuous_pt.continuousAt (hV.mem_nhds hz)
      filter_upwards [hy, hU.presented.locallyConstant h hV hz] with y hy he
      exact ⟨_, (physical_dSq_zero_of_eqOn (hU.isShell hy) he).trans_lt hε,
        Test.dist D (hU.isShell hy) (hU.isShell hz)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical
