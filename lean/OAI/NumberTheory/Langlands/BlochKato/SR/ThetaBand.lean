module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Shot.Drops

/-!
# Bands for area estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Set intervalIntegral

lemma arθ_nonneg {B} (h : 1 ≤ B) {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ f s) :
    0 ≤ arθ B f :=
  integral_nonneg (by linarith) fun s _ => mul_nonneg (θ_nonneg s) (hf s)

structure ThetaBand (B c a b : ℝ) : Prop where
  left : -B ≤ a
  right : b ≤ 0
  nn : 0 ≤ c
  weight (s : ℝ) : s ∈ Icc a b → 1 ≤ c * θ s

namespace ThetaBand
variable {B c a b : ℝ}

lemma sub {s t : ℝ} (h : ThetaBand B c a b) (ha : a ≤ s) (hb : t ≤ b) :
    ThetaBand B c s t where
  left := h.left.trans ha
  right := hb.trans h.right
  nn := h.nn
  weight s hs := h.weight s ⟨ha.trans hs.1, hs.2.trans hb⟩

lemma leftBand (ha : -B ≤ a) (hb : b ≤ -1) : ThetaBand B 1 a b where
  left := ha
  right := by linarith
  nn := zero_le_one
  weight s hs := by rw [one_mul, θ_left (hs.2.trans hb)]

lemma of_weight (ha : -B ≤ a) (hb : b ≤ 0) (hc : 1 ≤ c) (h : 1 ≤ c * (-b)^8) :
    ThetaBand B c a b where
  left := ha
  right := hb
  nn := zero_le_one.trans hc
  weight s hs := by
    by_cases e : s ≤ -1
    · rwa [θ_left e,mul_one]
    rw [θ_right ⟨le_of_not_ge e,(hs.2.trans hb)⟩,
      ← show (-s)^8 = s^8 by ring]
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (neg_le_neg hs.2) _) (zero_le_one.trans hc))

lemma integral {f : ℝ → ℝ} (h : ThetaBand B c a b) (hab : a ≤ b)
    (hc : Continuous f) (hn : ∀ s, 0 ≤ f s) :
    ∫ s in a..b, f s ≤ c * arθ B f := by
  have mid : (∫ s in a..b, f s) ≤ c * ∫ s in a..b, θ s * f s := by
    rw [← integral_const_mul]
    refine integral_mono_on hab (hc.intervalIntegrable ..)
      ((continuous_const.mul (continuous_θ.mul hc)).intervalIntegrable ..) ?_
    intro s hs
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hn s) (h.weight s hs)
  refine mid.trans (mul_le_mul_of_nonneg_left ?_ h.nn)
  exact integral_mono_interval h.left hab h.right
    (Filter.Eventually.of_forall fun s => mul_nonneg (θ_nonneg s) (hn s))
    ((continuous_θ.mul hc).intervalIntegrable ..)

end ThetaBand

lemma meanLow {a b : ℝ} {f : ℝ → ℝ} (hc : Continuous f) (hab : a ≤ b) :
    ∃ s ∈ Icc a b, (b-a) * f s ≤ ∫ t in a..b, f t := by
  obtain ⟨s,hs,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc.continuousOn
  refine ⟨s,hs,?_⟩
  simpa using integral_mono_on (μ := MeasureTheory.volume) hab (f := fun _ => f s) intervalIntegrable_const
    (hc.intervalIntegrable ..) (fun _ hx => h hx)

lemma ThetaBand.low {B c a b} (h : ThetaBand B c a b) (hab : a ≤ b)
    {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ s, 0 ≤ f s) :
    ∃ s ∈ Icc a b, (b-a) * f s ≤ c * arθ B f := by
  obtain ⟨s,hs,low⟩ := meanLow hc hab
  exact ⟨s,hs,low.trans (h.integral hab hc hn)⟩

lemma compose₂ {A : Type*} [TopologicalSpace A] {f : ℝ → ℝ → ℝ} {s r : A → ℝ}
    (h : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (hs : Continuous s) (hr : Continuous r) :
    Continuous (fun x => f (s x) (r x)) :=
  h.comp (hs.prodMk hr)

namespace Shot
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι} {K : ℝ}
  (z : Shot R K)

def Ev (s) := arθ z.B (z.S s)
def Eh (r) := arθ z.B (z.S · r)

lemma Ev_nn (s) : 0 ≤ z.Ev s := arθ_nonneg z.one_le (z.S_nn s)
lemma Eh_nn (r) : 0 ≤ z.Eh r := arθ_nonneg z.one_le (fun s => z.S_nn s r)
lemma arθ_Eh : arθ z.B z.Eh = z.energy := z.energy_eq'.symm

variable [Nonempty ι]

lemma arθ_Ev : arθ z.B z.Ev = z.energy := z.energy_eq.symm
lemma continuous_Ev : Continuous z.Ev := continuous_arθ z.continuous_S
lemma continuous_Eh : Continuous z.Eh :=
  continuous_arθ (compose₂ z.continuous_S continuous_snd continuous_fst)

lemma continuous_hS (r) : Continuous (z.S · r) :=
  compose₂ z.continuous_S continuous_id' continuous_const

lemma continuous_vS (s) : Continuous (z.S s) :=
  compose₂ z.continuous_S continuous_const continuous_id'

lemma arθ_DH : arθ z.B z.DH ≤ z.doubling := by
  rw [z.doubling_eq]
  exact le_add_of_nonneg_right (arθ_nonneg z.one_le z.DV_nn)

lemma arθ_DV : arθ z.B z.DV ≤ z.doubling := by
  rw [z.doubling_eq]
  exact le_add_of_nonneg_left (arθ_nonneg z.one_le z.DH_nn)

end Shot
end OAI.NumberTheory.Langlands.BlochKato.SR
