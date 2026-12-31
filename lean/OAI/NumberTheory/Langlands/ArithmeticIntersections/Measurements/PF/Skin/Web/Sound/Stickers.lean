module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Pair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Matching
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Stencil

/-!
# Matching arbitrary literal readings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin

namespace Web.Sound

open OC Oscillator
variable {s : Scale} {f : Frame s}
variable {p : ℕ} [Fact p.Prime] {N : Type} {c d : FixedScene f p N}
variable {L K : Type} [Finite L] [Finite K]

open Literal
variable {w : Web c d} (h : w.Sound) {T : Tag N}
include h

private theorem sticker (A B : Slots s) (u v)
    {m : Entries (QpBar p) L ((Bundle.ofSlots A).rescore u) ((Bundle.ofSlots B).rescore v) T}
    (hm : Valid (localBudget f p) ((Bundle.ofSlots A).rescore u)
      ((Bundle.ofSlots B).rescore v) T m) :
    w.Match
      (c.reader.read ((Bundle.ofSlots A).rescore u) ((Bundle.ofSlots B).rescore v) T m)
      (d.reader.read ((Bundle.ofSlots A).rescore u) ((Bundle.ofSlots B).rescore v) T m) := by
  refine Match.approx fun ε he => ?_
  let n := (Nat.card A.wire.pos : ℝ) + Nat.card B.wire.pos
  have hn : 0 ≤ n := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let δ := ε / (n + 1)
  have hd : 0 < δ := div_pos he (by positivity)
  have e : ((n*δ:ℝ) : EReal) ≤ ε :=
    EReal.coe_le_coe_iff.mpr
      ((mul_le_mul_of_nonneg_right (show n ≤ n+1 by simp) hd.le).trans_eq
        (mul_div_cancel₀ _ (by positivity : n+1 ≠ 0)))
  obtain ⟨x,hx⟩ := Pattern.exists_fine ((Bundle.ofSlots A).rescore u) hd
  obtain ⟨y,hy⟩ := Pattern.exists_fine ((Bundle.ofSlots B).rescore v) hd
  obtain ⟨ok,a,b⟩ := c.readerLaw.price_sticker _ _ _ _ hm x y hx hy
  obtain ⟨_,a',b'⟩ := d.readerLaw.price_sticker _ _ _ _ hm x y hx hy
  exact ⟨_,_,h.slots _ _ ok,a.trans (Probe.shift_mono le_rfl e),
    b.trans (Probe.shift_mono le_rfl e),
    a'.trans (Probe.shift_mono le_rfl e), b'.trans (Probe.shift_mono le_rfl e)⟩

theorem read {A B : Bundle s} {m : Entries (QpBar p) L A B T}
    (hm : Valid (localBudget f p) A B T m) :
    w.Match (c.reader.read A B T m) (d.reader.read A B T m) := by
  obtain ⟨A',u,⟨i⟩⟩ := A.has_slots
  obtain ⟨B',v,⟨j⟩⟩ := B.has_slots
  let g := fun l t k b a => m l t k (j.row k b) (i.row k a)
  obtain ⟨ok,e⟩ := c.readerLaw.rewire hm i j (g := g)
    (fun _ _ => .of_forall fun _ _ _ => rfl)
  obtain ⟨_,e'⟩ := d.readerLaw.rewire hm i j (g := g)
    (fun _ _ => .of_forall fun _ _ _ => rfl)
  rw [← e, ← e']
  exact sticker h _ _ _ _ ok

theorem score (b : Book N) (r : L → K) (v : K → ℝ) :
    w.Match (c.D.score b r v) (d.D.score b r v) := by
  change w.Match (c.toLocalScene.D.score b r v) (d.toLocalScene.D.score b r v)
  rw [← LocalScene.reader_ticket,← LocalScene.reader_ticket]
  apply h.read
  exact .forward rfl (fun i => Empty.elim i) fun _ _ =>
    .of_bool rfl (by intros; split <;> simp)

end Web.Sound
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin
