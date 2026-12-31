module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.GaussRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.PlainShows
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.StepIntegral

/-!
# Integrated rank limit for scrolls.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit Mist Filter BLine Study TensorProduct
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable [IsAlgClosed (Tilt p (Cp p))]
variable {V : Set (BLine (Tilt p (Cp p)))}
variable {D : Type} [AddCommGroup D]

open MeasureTheory

lemma bill_limit [ShellAPI] (hv : IsOpen V)
    [Finite D] [PPower p D]
    {U : K → DShell p D} {w : ℝ} (hw : 0 ≤ w)
    {c : Scroll V D} (h : c.Writes U w)
    (d : Disk K) (hd : d.g ∈ V) (z : K) (hz : pt z ∈ V) :
    IntegrableOn (fun u => Real.exp u * (c.nib u).gaussRank d hd z) (slit p) ∧
      Tendsto (fun y => (physical p D).rank (U y) (U z)) d.fronds
        (𝓝 (c.bill d hd z)) := by
  refine ⟨integrable_step h.step (fun a ↦ a.gaussRank d hd z), ?_⟩
  let g (y : K) (a : Nib V D c.rack) :=
    (fiber p (DA p D)).rank (a.cut y) (a.cut z)
  have t := tendsto_step (neg_neg_of_pos (logP_pos p)) h.step
    (g := g) (fun a ↦ a.tendsto_rank d hd z)
  refine t.congr' ?_
  have e : ∀ᶠ y in d.fronds, pt y ∈ V :=
    fronds_cn d (preimage_mem_comap (hv.mem_nhds hd))
  filter_upwards [e] with y hy
  refine Eq.trans ?_ (rank_shellOn ((h.plain hw).shell hw hy) ((h.plain hw).shell hw hz)).symm
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  dsimp only [g]
  rw [h.shape y hy u hu, h.shape z hz u hu]
