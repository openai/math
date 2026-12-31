module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Script
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Roof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Bands

/-!
Seeing the sensor in the spectrum of a scripted system is the semantic goal at bottom.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L I J W : Type} [Finite L]
variable {a : Apt N} {r : Config I J W} {t : Tape I L (QpBar p)}

def Seen (r : Config I J W) (t : Tape I L (QpBar p)) (a : Apt N)
    {f : Book N → Set L → Prop} (S : Spectrum p f) : Prop :=
  (∀ j, Bits f (a.site (r.w j)) id) ∧
  ∀ i, S.Accepts a 0 id (Reading.physical (t.color i)) (r.trunc i)

lemma seen_rehold {f g : Book N → Set L → Prop} (h : f = g) (S : Spectrum p f) :
    Seen r t a (rehold h S) ↔ Seen r t a S := by
  subst g
  rfl

variable [Engine] [Nontrivial N] [ProfileAPI]
variable [Finite W] [Finite J] [Nonempty J]

lemma seen_model (hr : r.Valid)
    {D : Stage p N (.fixed L)} {w : World D} (hw : D.rawData.Proper w) :
    Seen r t a (D.model.spectrum hw) ↔ Goal r t a w := by
  refine and_congr_right (fun (hf : Filed r a w) => forall_congr' fun i => ?_)
  let S := D.model.spectrum hw
  constructor
  · intro h
    filter_upwards [show ∀ᵐ q : Plane ∂volume, q ≠ 0 from by simp [ae_iff]] with q hq
    exact (hf.layer_iff hw hr ..).mpr (h.2 q hq)
  · intro h
    refine ⟨hf.center hr,S.profile_glue (Reading.valid_physical _) (hr.trunc_lsc i) ?_⟩
    rw [ae_Λ]
    exact h.mono fun _ => (hf.layer_iff hw hr ..).mp

lemma seen_script [Nonempty L] (s : Script) (hr : r.Valid)
    (w : Window p N) (z : w.State L) :
    letI := s.system
    Seen r t a (w.spectrum z) ↔ Goal r t a (⊥ : World (stateStage w.hU w.c z)) :=
  (seen_rehold (stateStage_holds w.hU w.c z) _).trans (seen_model hr _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
