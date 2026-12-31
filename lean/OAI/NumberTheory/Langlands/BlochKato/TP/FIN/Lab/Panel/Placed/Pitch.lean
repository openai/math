module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Pilot
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Faceplate
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.ShaderMul
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.ToneSpeed
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel.Songs

/-!
# Frequency bounds and rise identification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF ENV

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  (K : Kit p ι)

namespace Panel.Placed

variable {d : Panel p} {b : Board} (h : d.Placed b)

lemma ladder_eq_rise {l u : IndexFn p} {a c : ℝ}
    (hl : ∀ r, ix p a r = l r) (hu : ∀ r, ix p c r = u r) (e) :
    Panel.ladder K l u = (Shader.ofKit K).rise a e c e := by
  apply eq_light_matrix
  intro r
  rw [Shader.map_rise,jump_self,one_pow,one_smul,hl,hu]
  rfl

include h

lemma restore_eq_rise (e) :
    Panel.ladder K d.l d.u = (Shader.ofKit K).rise b.a e b.C e :=
  ladder_eq_rise K h.low h.mid e

lemma next_eq_rise (e) :
    Panel.ladder K d.u d.b = (Shader.ofKit K).rise b.C e b.B e :=
  ladder_eq_rise K h.mid h.high e

lemma pitch : (d.tone).Pitch (b.C / p) b.C where
  ne := d.tone_ne_zero
  low r := by
    have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    rw [d.tone_tv,zpow_sub₀ hp.ne',zpow_one,← mul_div_assoc, mul_comm]
    apply div_le_div_of_nonneg_right _ hp.le
    exact le_of_lt (ix_le.mp (h.mid r).le)
  high r := by
    rw [d.tone_tv,mul_comm]
    apply lt_ix.mp
    rw [h.mid, WithBot.coe_lt_coe]
    omega

end Panel.Placed

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
