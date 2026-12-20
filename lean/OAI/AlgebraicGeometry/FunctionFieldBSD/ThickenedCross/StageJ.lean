module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Shift
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Inflate
public import Mathlib.RingTheory.Ideal.Operations

/-! Stage ideal of the initial thickening. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Jet

variable {k S : Type} [Field k] {A q w : ℕ}

def stageJ : Ideal (Band k S (q*A) w) := Ideal.span {e ^ A}

lemma mem_stageJ_pow (r : ℕ) {z : Band k S (q*A) w} :
    z ∈ stageJ ^ r ↔ z.X (r * A : ℕ) := by
  rw [stageJ, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← pow_mul, Nat.mul_comm A r, e_pow_dvd]

lemma stageJ_pow : (stageJ : Ideal (Band k S (q*A) w)) ^ q = ⊥ := by
  apply bot_unique
  intro z hz
  exact ((mem_stageJ_pow q).mp hz).vanish le_rfl

lemma kills_stageJ [NeZero q] (hd : q*A ≤ q*(q*A)) (hw : w ≤ q*w)
    {z : Band k S (q*A) w} (hz : z ∈ stageJ) :
    bandInflate q hd hw z = 0 := by
  rw [stageJ, Ideal.mem_span_singleton, e_pow_dvd] at hz
  exact (hz.bandInflate q hd hw).vanish (by simp)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Jet
