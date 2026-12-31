module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Solver
public import OAI.Analysis.Fourier.RectangularTorus.Integral
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies


open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Glass

open SDK Set Metric
open scoped ContDiff FastVector

variable {ι : Type}

/-! ## Timetable -/

abbrev start : ℝ := 0.137
abbrev stop : ℝ := 0.143
abbrev span : ℝ := 0.00075

abbrev tick (n : ℕ) := start + (n+1 : ℝ) * span
abbrev atTip (j : Fin 3) : ℕ := ![0, 1, 5] j
abbrev middle (n : ℕ) :=
  Icc ((2 * tick n + tick (n+1)) / 3) ((tick n + 2 * tick (n+1)) / 3)
abbrev tips (j : Fin 3) := middle (atTip j)

lemma atTip_lt (j) : atTip j < 6 := by fin_cases j <;> decide

lemma step_length (n) : tick (n+1) - tick n = span := by
  unfold tick
  push_cast
  ring

lemma tick_lt (n) : tick n < tick (n+1) :=
  sub_pos.mp (by rw [step_length]; norm_num [span])

lemma tick_mono : Monotone tick :=
  monotone_nat_of_le_succ fun n => (tick_lt n).le

lemma middle_inside (n) : middle n ⊆ Ioo (tick n) (tick (n+1)) := by
  apply Icc_subset_Ioo <;> linarith only [tick_lt n]

lemma tips_scheduled (j) : tips j ⊆ Ioo (tick 0) (tick 6) :=
  (middle_inside _).trans (Ioo_subset_Ioo (tick_mono (Nat.zero_le _)) (tick_mono (atTip_lt j)))

lemma tips_in (j : Fin 3) : tips j ⊆ Ioo 0.1371 0.1429 :=
  (tips_scheduled j).trans
    (Ioo_subset_Ioo (by norm_num [tick, start, span]) (by norm_num [tick, start, span]))

lemma tips_subset (j : Fin 3) : tips j ⊆ Ioo start stop :=
  (tips_in j).trans (Ioo_subset_Ioo (by norm_num [start]) (by norm_num [stop]))

/-! ## Detector -/

structure Coupon (c : Caps) (φ : VF) : Prop where
  per : IsPer c.L φ
  smooth : ContDiff ℝ ∞ φ
  sup : SupLe φ c.V
  curl (x) : ‖x‖ ≤ 3 * c.outer → curl φ x = unitVec 0

def readout (L g : ℝ) (φ : VF) (J : ℝ → VF) (t : ℝ) : ℂ :=
  (g : ℂ) * samplePair L φ (J t)

theorem hol_samplePair {L B : ℝ} {φ : VF} {J : ℂ → VF} {d : Set ℂ}
    (hd : IsOpen d) (hφ : Continuous φ) (hc : ∀ z ∈ d, Continuous (J z))
    (hb : ∀ z ∈ d, SupLe (J z) B) (hj : ∀ x, DifferentiableOn ℂ (fun z => J z x) d) :
    DifferentiableOn ℂ (fun z => samplePair L φ (J z)) d :=
  Holo.differentiableOn_integral (B := fun x => ‖φ x‖ * B) hd
    (.of_forall fun x => (dotCLM ℂ (φ x)).differentiable.comp_differentiableOn (hj x))
    (fun z hz => samplePair.dotInt _ hφ (hc z hz))
    (.of_forall fun x z hz => (norm_dot_le ..).trans
      (mul_le_mul_of_nonneg_left (hb z hz x) (norm_nonneg _)))
    (continuous_integrableOn_perBox (hf := (hφ.norm.mul continuous_const)) _)

structure Pure (c : Caps) (e : Env) (ζ : ℂ) : Prop where
  vel : EqOn e.w 0 (Ioo start stop)
  pulse (t) : t ∈ Ioo start stop → e.ζ c.toRoom t = ζ

structure Reading (c : Caps) (E : ℝ) (e : Env) (s : ℂ) (f : ℝ → ℂ) : Prop where
  bound (j) (t) : t ∈ tips j → ‖f t‖ ≤ E ^ (0.2 : ℝ)
  first {ζ} : Pure c e ζ →
    ∀ t ∈ tips 0, ‖f t - s‖ ≤ c.N ^ (-0.5 : ℝ)
  signal {ζ} : Pure c e ζ →
    ∀ t ∈ tips 0, ∀ u ∈ tips 1, ∀ v ∈ tips 2,
      ‖(E : ℂ) ^ 12 / 6 * (f v - f u) - (1 + ζ) * f t‖ ≤ E ^ (-7 : ℝ)

/-! ## Script-grade interface -/

abbrev capacity (c : Caps) := c.N ^ (0.01 : ℝ)

structure Admits (c : Caps) (E : ℝ) (S : MotionSchedule) (e : Env) (x : ι → VF) : Prop where
  mild : c.Mild E S.I e
  packet (i) : IsPacket (c.cell E).regRad (x i)
  sup (i) : SupLe (x i) (capacity c)

structure Solver (ι : Type) where
  score : MotionSchedule
  gain : ℝ
  emission : Env → (ι → VF) → ℝ → VF

structure Sound [Fintype ι] (c : Caps) (E : ℝ) (base : ι → R3) (D : Solver ι) : Prop where
  gain : D.gain ∈ Icc (c.V ^ (0.9999 : ℝ)) (c.V ^ (1.0001 : ℝ))
  radiant {e x} : Admits c E D.score e x →
    Radiant.Plain c E D.score e (D.emission e x)
  pace {e x k B} : Admits c E D.score e x →
    k ≤ c.depth → B ∈ Icc 1 c.high →
    Pace D.score.I k B e.w → (∀ i, Jets k B (x i)) →
    Pace D.score.I k ((c.tax k) ^ 10 * B) (D.emission e x)
  test {m e} {x : ℂ → ι → VF} :
    TestEnv m D.score.I e → (∀ i, TestVF m (fun z => x z i)) →
    (∀ z ∈ disk, Admits c E D.score (e z) (x z)) →
    TestTape m univ (fun z => D.emission (e z) (x z))
  shadow {e x} : Admits c E D.score e x →
    Shadow c D.score (c.cut E base) (Board.empty : Board Empty)
      e x 0 (D.emission e x) (Book.price c) (Book.cost c)
  reading {e x φ b J} : Admits c E D.score e x → Coupon c φ →
    ‖b‖ ≤ 4 → (∀ i, ‖c.reg.read (x i) - b‖ ≤ c.N⁻¹) →
    EqOn J (D.emission e x) (Ioo start stop) →
    Reading c E e b (readout c.L D.gain φ J)

/-! ## Requesting a solver -/

/-- Request on a Reel. Poses `base` here are absolute. -/
structure Deal [Fintype ι] (c : Caps) (l : Reel) (E : ℝ) (z : R3) (R : ℝ)
    (base : ι → R3) : Prop where
  fits : l.Fits c z R
  allows : c.Allows E
  virtual : c.Allows (E ^ 7)
  bank : Bank (c.cell E) R (fun i => base i - z)
  aligned (i) : ∃ k : ℤ, (base i - z) 2 = (c.cell (E ^ 7)).h * k
  card : (Fintype.card ι : ℝ) = (c.cell E).h ^ (-3 : ℝ) * E ^ (-120 : ℝ)

def License (c : Caps) (l : Reel) : Prop :=
  ∀ {ι : Type} [Fintype ι] {E z R} {base : ι → R3}, Deal c l E z R base →
    ∃ D, Sound c E base D ∧ Book.Paid c (closedBall z (l.seat R)) start stop D.score

class API : Prop where
  license : ForReels License

end VorticityPreparation.LocalizedVorticity.Glass

end

end OAI.MathematicalPhysics.NavierStokes
