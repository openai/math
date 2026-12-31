module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Brush
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Manifest
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Radar.Accuracy
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Frequency
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Cash

/-!
# Sampled entry and rounded colors
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale MUL _root_.Filter

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} {r : Radar K J} {I : ℕ → Type} {D : Dial K I}

def Dial.entry (D : Dial K I) (r : Radar K J) : Entry I K :=
  ⟨D.brush r, D.x, D.y, D.E, false, D.pin r.S⟩

lemma Heard.valid (s : Heard r D) (h : D.OK) : (D.entry r).Valid r.R :=
  ⟨h.ne, s.etches h⟩

def Dial.tone (D : Dial K I) (r : Radar K J) (i j : J) :
    Zrows (D.entry r).brush.teeth :=
  fun n t => r.sample (D.p n) (D.e n t.1) i j t.2

lemma Heard.effects (s : Heard r D) (h : D.OK)
    {l : LieQuotient K} (rate : Rated r l) (i j : J) :
    ∃ w, Round (Factor D.p) (D.tone r i j) w ∧
      (D.entry r).Exhibits w (fun _ _ z => r.X z i j) := by
  let w : Aqp (D.entry r).brush.teeth :=
    ⟨_, rowQP_iff.mp ((s.etches h).sample (f := fun _ _ z => r.X z i j) (rate.letter i j).cash)⟩
  refine ⟨w, ⟨h.juiced.den, fun a => qp_one.of_abs_le ?_⟩,
    s.read h rate i j, Eventually.of_forall fun _ _ => rfl⟩
  simp only [abs_mul, abs_of_pos (one_pos.trans_le den_Q.one_le)]
  apply le_trans (mul_le_mul_of_nonneg_right h.juiced.factor_le (abs_nonneg _))
  have hp := one_pos.trans_le h.juiced.den.one_le
  nth_rw 1 [← abs_of_pos hp]

  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hp.ne']
  unfold Factor
  ultra [a.large, a.eval_eq (D.tone r i j), a.eval_eq w.val] with n hn hz hw
  rw [hz hn, hw hn, Int.cast_natCast]
  exact r.sample_error _ _ i j _

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
