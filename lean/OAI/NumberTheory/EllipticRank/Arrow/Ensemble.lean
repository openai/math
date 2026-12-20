module
public import OAI.NumberTheory.EllipticRank.Arrow.Tune

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg padWire

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

variable {x y : z.Mark} {a b c d : z.Table}

@[internal] private def chorus (x y : z.Mark) (a b c d : z.Table) : z.input.Ore z.choir :=
  let j u v := z.input.prodOre (z.note u) (z.note v)
  z.input.prodOre (j x y)
    (z.input.prodOre (j (z.gate a) (z.gate b)) (j (z.gate c) (z.gate d)))

private theorem fine_chorus : z.input.Fine (z.chorus x y a b c d) := by
  unfold chorus; dsimp only
  with_reducible_and_instances repeat' first | apply z.input.fine_prodOre | apply fine_note

private theorem lines_chorus (ha : z.Valid a) (hb : z.Valid b)
    (hc : z.Valid c) (hd : z.Valid d) :
    (Chime.lines (z.line m x) (z.line m y) (z.play m a) (z.play m b)
      (z.play m c) (z.play m d)).zone =
      m.ingot (z.chorus x y a b c d) := by
  unfold Chime.lines chorus
  rw [z.graph_play m ha,z.graph_play m hb,z.graph_play m hc,z.graph_play m hd]
  dsimp only
  rw [m.prod_ingot,m.prod_ingot,m.prod_ingot,m.prod_ingot,m.prod_ingot]
  · rfl
  all_goals with_reducible_and_instances repeat' first | apply z.input.fine_prodOre | apply fine_note

/-- Rate at the ticket world instead of posted rate. -/
@[internal] def pulse (w : Oracle.Worlds) (x : z.Mark) : ℝˢ := ℙᵖ((P.db w).rate x)

omit [z.Airy] in
theorem pulse_ok (w x) : z.pulse w x ≤ₐ[z.G.v] z.rate x := by
  have : z.pulse w x ≤ z.rate x + z.input.M⁻¹ := by
    pstd; exact P.on_rate ..
  trop

set_option maxHeartbeats 500000 in
private theorem fee_echo {l : z.Tune} {w e}
    (h : z.Echo w l x y a b c d e) :
    z.input.feeMap (z.chorus x y a b c d) (z.chord l) w ≤
      4*z.volume + z.pulse w y + e := by
  pstd with h
  exact le_of_eq_of_le (P.on_chorus w x y (.gate a) (.gate b) (.gate c) (.gate d) l) h

/-- Transfer echoes at good worlds to the HX echo (rank bound).
Uses that world target rate plus echo error is bounded by posted target rate
through negligible error, and `dim_image_le` applied to six-note product. -/
theorem ensemble {L : Chime (z.hall m)} (ha : z.Valid a) (hb : z.Valid b)
    (hc : z.Valid c) (hd : z.Valid d)
    (h : ∀ w, z.input.Good w →
      ∃ e, z.pulse w y + e ≤ₐ[z.G.v] z.rate y ∧ z.Echo w (z.tune m L) x y a b c d e) :
    L.Echo (z.line m x) (z.line m y) (z.play m a) (z.play m b) (z.play m c) (z.play m d) := by
  unfold Chime.Echo
  rw [z.lines_chorus m ha hb hc hd, tune_chord, dim_hall]
  apply m.dim_image_le (z.fine_chorus)
  intro w hw
  obtain ⟨e,hp,he⟩ := h w hw
  rtrop only [hp,z.dim_line m y,z.fee_echo he]

/-- For graph equations. World error `s` negligible. -/
theorem quartet {L : Chime (z.hall m)} (ha : z.Valid a) (hb : z.Valid b)
    (hc : z.Valid c) (hd : z.Valid d)
    (h : ∀ w, z.input.Good w →
      z.Echo w (z.tune m L) (z.gate a) (z.gate a) a b c d z.s) :
    L.Echo (z.play m a).graph (z.play m a).graph
      (z.play m a) (z.play m b) (z.play m c) (z.play m d) := by
  rw [z.graph_play m ha]
  apply z.ensemble m ha hb hc hd
  exact fun w hw => ⟨z.s, by trop [z.pulse_ok w (z.gate a)], h w hw⟩

end OAI.NumberTheory.EllipticRank.Casting.Performance
