module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ETransportAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Transport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Transition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

/-!
# Transport API closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith

private lemma window : Blend.WindowAPI where
  mono {R} v A B f {a b c d} hf h₁ h₂ h₃ := by
    have h : a ≤ d := (h₁.trans h₂).trans h₃
    have := Place.torsion_isogeny hf.generic
    rw [← sub_le_sub_iff_left (R.deg B.obj - R.deg A.obj),
      v.tail_eq hf.generic h, v.tail_eq hf.generic h₂,
      ← v.trans_seq_trans (h₁.trans h₂) h₃, Mor.range_seq, R.deg_push]
    refine (sub_le_self _ (R.deg_nonneg _)).trans (R.deg_strictMono.monotone ?_)
    rw [← v.trans_seq_trans h₁ h₂]
    exact Mor.range_seq_le ..

theorem ETape.TransportAPI.proved : ETape.TransportAPI :=
  @Blend.transportAPI window

end OAI.NumberTheory.Langlands.ArithmeticIntersections
