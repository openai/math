module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Extra.ExtraTask
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.SliceReindex

/-!
# Frame restriction to a low strip
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra Grid

namespace Low
variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1) (d : ℝ)

abbrev grid (g : Grid C (Context A (Option μ))) (d : ℝ) :=
  g.reindex (strip d) (strip_mono d)

abbrev rein (S : (grid g d).Slice) :=
  g.reinSlice (strip d) (strip_mono d) S

def insert := embed (μ := μ) (d, 0)

omit [Measured C] in
lemma cost_strip (p : Base μ) (t : Tw μ) (a : A) :
    strip d ((p + cost t).attach a) =
      ((insert d (p, t)).1 + cost (raise t)).attach a := by
  change ((p + cost t).extend _).attach a = _
  rw [extend_add, cost_raise]; rfl

def box (z : Stamp μ) : (grid g d).Slice :=
  let c := (z.1 + cost z.2).full
  (grid g d).send (p := c) ((F.box (insert d z)).atWire (strip d c))

lemma rein_box (z) : rein d (box F d z) = F.box (insert d z) := by
  rw [box, rein, rein_send]
  refine Slice.send_atWire_of ?_
  rw [Base.full, cost_strip]
  exact F.bound _ _

lemma rein_term (t : Term μ) :
    rein d (t.eval (box F d)) = (t.map (insert d)).eval F.box := by
  rw [Term.eval_map]
  exact Term.eval_hom _ (rein_bot ..) (rein_inf _ _ _) (rein_sup _ _ _) t (rein_box F d)

variable [Finite μ] {d}

def drop (hd : 0 ≤ d) : Frame (grid g d) d where
  rect := {
    length c := (F.rect.length (strip d c)).trans (by rw [one_mul, vol_strip hd])
    inf := Meet.reindex F.rect.inf (strip d) (strip_mono d) (strip_inf d) }
  box := box F d
  empty p := by
    apply g.rein_inj (strip d) (strip_mono d)
    rw [rein_piece]
    change rein d (box F d _) = _
    rw [rein_box]
    change F.box (_, raise 0) = _
    rw [map_zero, F.empty]
    rfl
  anchor p t a := by
    rw [← g.rein_rank (strip d) (strip_mono d), rein_inf, rein_piece, cost_strip]
    change (rein d (box F d _) ⊓ _).rank = _
    rw [rein_box, ← vol_strip (A := A) hd]
    exact (F.anchor (insert d (p, t)).1 (raise t) a).trans (one_mul _)
  obey h := by
    apply (g.rein_le (strip d) (strip_mono d)).mp
    change rein d _ ≤ rein d _
    rw [rein_term, rein_term]
    exact F.obey (Extra.req _ h)

lemma defect (hd : 0 ≤ d) (a S) :
    (drop F hd).rect.defect a S = F.rect.defect a (rein d S) := by
  obtain ⟨p, h⟩ := exists_full S
  have k : rein d S ≤ g.piece (strip d p.full) := by
    rw [← g.rein_piece _ (strip_mono d)]; exact (g.rein_le ..).mpr h
  unfold Rect.defect
  rw [(drop F hd).rect.cut_eq_inf_piece _ h,
    F.rect.cut_eq_inf_piece _ (p := p.extend (d, 0)) k,
    ← g.rein_rank _ (strip_mono d) S,
    ← g.rein_rank _ (strip_mono d) (_ ⊓ _), rein_inf, rein_piece]
  rfl

end Low
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
