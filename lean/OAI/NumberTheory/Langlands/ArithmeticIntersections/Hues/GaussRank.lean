module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.SpreadRange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.ScrollBasic
import OAI.NumberTheory.Langlands.Digit.DABasic

/-!
# Specialization of nib rank.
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

namespace Nib

open ArithmeticGeometry.Langlands Combinatorics.Langlands

variable {R : Rack p} (a : Nib V D R)
variable (d : Disk (Tilt p (Cp p))) (hd : d.g ∈ V) (z : Tilt p (Cp p))

def stream (hd : d.g ∈ V) : D →+ Film d ⊗[A] a.Target :=
  (spout (spray d hd)).toAddMonoidHom.comp a.etch

def pool (z : K) : D →+ Film d ⊗[A] a.Target :=
  (drip A (Film d)).toAddMonoidHom.comp (a.feel z)

lemma ker_stream : (relay (mistify d) (a.stream d hd)).ker = a.gauze d hd := rfl

lemma ker_pool : (relay (mistify d) (a.pool d z)).ker = a.middle d z := by
  have h : (spout (mistify d)).toAddMonoidHom.comp (a.pool d z) =
      (drip A (Haze d)).toAddMonoidHom.comp (a.feel z) :=
    AddMonoidHom.ext fun _ ↦ spout_drip _ _
  rw [relay, h]
  rfl

lemma flush_stream (y : K) :
    flush (blot d y) (a.stream d hd) = DA.extend p (a.feel y) := by
  unfold flush
  refine congrArg (DA.extend p) ?_
  exact (AddMonoidHom.ext fun x ↦
    soak_spout (stain _ y) (spray d hd) (blot d y) (fun _ ↦ rfl) (a.etch x))

lemma flush_pool (y : K) :
    flush (blot d y) (a.pool d z) = DA.extend p (a.feel z) := by
  unfold flush
  refine congrArg (DA.extend p) ?_
  exact (AddMonoidHom.ext fun x ↦ soak_drip (blot d y) (a.feel z x))

lemma finite :
    valGap (hazeVal d) (a.gauze d hd) (a.middle d z) ≠ ⊤ ∧
    valGap (hazeVal d) (a.middle d z) (a.gauze d hd) ≠ ⊤ := by
  obtain ⟨_, _, h⟩ := a.bounded
  rw [← ker_stream, ← ker_pool]
  constructor <;>
    exact (gap_ker_lt_top _ ((hazeAdhere d).finite h _ _) _).ne

variable [Finite D] [PPower p D]

lemma boxOut_cut (y z : K) :
    boxOut p (a.cut y) (a.cut z) =
    boxOut p (DA.extend p (a.feel y)).ker (DA.extend p (a.feel z)).ker := by
  rw [cut_ker, cut_ker]
  refine boxOut_map_eq _ _ ?_
  rw [LinearMap.ker_eq_bot.mpr (DA.inc_injective p D)]
  exact bot_le

lemma tendsto_rank :
    Tendsto (fun y ↦ (fiber p (DA p D)).rank (a.cut y) (a.cut z))
      d.fronds (𝓝 (a.gaussRank d hd z)) := by
  obtain ⟨_, _, h⟩ := a.bounded
  obtain ⟨hf, hf'⟩ := a.finite d hd z
  have t := spread_ker d h (a.stream d hd) (a.pool d z)
  have t' := spread_ker d h (a.pool d z) (a.stream d hd)
  simp only [flush_stream, flush_pool, ← boxOut_cut, ker_stream, ker_pool] at t t'
  exact ((ENNReal.tendsto_toReal hf).comp t).add ((ENNReal.tendsto_toReal hf').comp t')
