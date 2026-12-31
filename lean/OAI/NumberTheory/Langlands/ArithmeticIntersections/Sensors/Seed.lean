module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Query
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Cat
public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI

/-!
# Short bit readings as input to the query construction
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real
open Meters

variable {F : GField} {A C : Letter} {w : FinPlace F} {I J : Band}
  {y : A → 𝓞 F} {b : ℕ}

/-- A short positive piece supporting the bit-pair activation. -/
structure Active (y : A → 𝓞 F) (I : Band) : Prop where
  pos : 0 < I.len
  short : I.len ≤ log 2
  bit : Bit y

def Active.reading (h : Active y I) : Meters.Reading where
  lab := A
  F := F
  y := y
  active v := by
    obtain ⟨f, i, hf⟩ := h.bit
    refine ⟨f, i, fun a => ?_⟩
    have hn : (1 : 𝓞 F) ∉ v.asIdeal := fun hh =>
      v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hh)
    rcases hf a with e | e
    · rw [← e, sub_add_cancel_left]; simpa
    · rw [← e, add_sub_cancel_left]; exact hn
  a := exp (-I.hi)
  b := exp (-I.lo)
  a_pos := exp_pos _
  lt := exp_lt_exp.mpr (neg_lt_neg (sub_pos.mp h.pos))
  le := by
    conv_rhs => lhs; rw [← exp_log (by norm_num : (0:ℝ) < 2)]
    rw [← exp_add, exp_le_exp]
    have := h.short
    unfold Band.len at this
    linarith

def cpEmb (h : w.Split) : F →+* Cp w.p :=
  (algebraMap ℚ_[w.p.val] (Cp w.p)).comp (emb h)

structure Seed (W : WorldF F) where
  meter (w : FinPlace F) : PhysicalModel w.p (W.loc w)

class Seed.Good {W : WorldF F} (d : Seed W) : Prop where
  player (w : FinPlace F) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Player (d.meter w) 1
  bit {A : Letter} {y : A → 𝓞 F} {I : Band} (h : Active y I) :
    ∃ x : State W.gen A,
      (∀ c ∈ h.reading.budget, W.height x ≤ (c : ℝ)) ∧
      ∀ (w : FinPlace F) (hs : w.Split), ∀ t : ℝ, 0 < t →
        (d.meter w).IsReading h.reading (cpEmb hs) t (W.sun w (dilate t x))

lemma avg_expect {ι : Type} [Finite ι] [Nonempty ι] (f : ι → ℝ) :
    favg f = (FinLaw.unif ι).expect f := by
  let := Fintype.ofFinite ι
  rw [favg, finsum_eq_sum_of_fintype, FinLaw.expect_unif, div_eq_inv_mul]

lemma Active.coarse [Narrow] (h : Active y I) {r} (hr : Moment y r) :
    ∃ c ∈ h.reading.budget, c ≤ I.volume * arch r + 100 * exp I.hi := by
  have m : h.reading.Moment r := by
    intro σ; rw [avg_expect]; exact hr σ
  obtain ⟨c, hc, e⟩ := Narrow.coarse _ _ m
  refine ⟨c,hc,e.trans ?_⟩
  change (1 / exp (-I.hi) - 1 / exp (-I.lo)) * favg r + 100 / exp (-I.hi) ≤ _
  simp [exp_neg, Band.volume, avg_expect, arch]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
