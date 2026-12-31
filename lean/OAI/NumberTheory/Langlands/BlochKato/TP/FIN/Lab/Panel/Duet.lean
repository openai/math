module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel.Songs
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel.Sheet

/-!
# Integral reverse for high frequency raise
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Kit p ι}

namespace Panel

variable (d : Panel p)

lemma ignite_beat : ignite p d.beatZ = d.fast :=
  Steps.ext fun i => by
    change incQ p (d.beatZ i) = Zq p ^ tempo p (d.u i)
    rw [d.beat_eq, Zq,← map_pow,tempo_z p (d.upos i)]

lemma bass_low (w : ℕ) :
    d.low ^ w ∣ deepPoly p d.fast (d.bass w) := by
  have := map_dvd (ignite p) (d.bass_dvd w)
  rw [map_pow,map_deepPoly,d.ignite_beat] at this
  exact this

variable (K)

/-- Light matrix for a frequency step. -/
def raiseMat (l u : IndexFn p) : Matrix ι ι (Light p) :=
  distribute (l.map₂ u fun i j => K.up i j)

abbrev hiMat := raiseMat K d.u d.b

def reverse : Matrix ι ι (Light p) :=
  (d.treble_dvd K.w).choose • distribute (d.u.map₂ d.b fun i j => K.dn i j)

abbrev trebleOp (w : ℕ) := highPoly p d.beatZ (d.treble w)

variable {K}

lemma duet (h : K.Basic) :
    d.reverse K * d.hiMat K = d.trebleOp K.w • 1 ∧
      d.hiMat K * d.reverse K = d.trebleOp K.w • 1 := by
  rw [trebleOp,(d.treble_dvd K.w).choose_spec,reverse,
      Matrix.smul_mul,Matrix.mul_smul,mul_comm,← smul_smul]
  constructor <;> apply congrArg _ <;> apply mat_st_ext <;> intro x <;>
    rw [Matrix.map_mul,mmap_smul,mmap_one]
  · exact h.dn_up (WithBot.coe_le_coe.mpr (d.ub x))
  · exact h.up_dn (WithBot.coe_le_coe.mpr (d.ub x))

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
