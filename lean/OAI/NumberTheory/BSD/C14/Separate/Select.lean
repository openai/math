module

public import OAI.NumberTheory.BSD.C14.Separate.Tests

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR MeasureTheory

variable {σ : Type*} {B : Bank σ}

def Regular {X : Type*} [Flags X] (x : X) (r t : ℝ) : Prop :=
  tail x (t-r) ≤ tail x t + 1000 * r

private abbrev μ := volume.restrict (Set.Ioc (-3:ℝ) 3)
private def density (x : B.X) (r t : ℝ) : ℝ := (tail x (t-r) - tail x t) / r

private lemma tail_int (x : B.X) : Integrable (tail x) μ :=
  (tail_anti x).intervalIntegrable.1

private lemma sdens (x : B.X) (r : ℝ) :
    density x r = (tail (shift x r) - tail x) / (fun _ => r) := by
  funext t; simp only [Pi.div_apply, Pi.sub_apply, density, tail, cut_shift]

private lemma den_int (x : B.X) (r : ℝ) : Integrable (density x r) μ := by
  rw [sdens]
  exact ((tail_int _).sub (tail_int _)).div_const r

private lemma den_val {x : B.X} (hx : Boxed x) {r : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    ∫ t, density x r t ∂μ = 1 := by
  rw [sdens]; simp only [Pi.div_apply, integral_div]
  rw [integral_sub' (tail_int _) (tail_int _)]
  have h1 : InCap (-3) 3 (shift x r) :=
    (hx.inCap.shift _).mono (by linarith [hr.1]) (by linarith [hr.2])
  rw [integral_tail (by norm_num) h1,
    integral_tail (by norm_num) (hx.inCap.mono (by norm_num) (by norm_num)),
    len_shift, B.rate_eq, div_eq_one_iff_eq (ne_of_gt hr.1)]
  ring

private lemma den_nonneg (x : B.X) {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 ≤ density x r t :=
  div_nonneg (sub_nonneg.mpr (tail_anti x (by linarith))) hr.le

private lemma regular {x : B.X} {r t : ℝ} (hr : 0 < r) (h : density x r t ≤ 1000) : Regular x r t :=
  sub_le_iff_le_add'.mp ((div_le_iff₀ hr).mp h)

lemma select {x : B.X} (hx : Boxed x) {g : Gate} (hm : 0.04 ≤ move B g x)
    {r s z : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) (hs : s ∈ Set.Ioc (0:ℝ) 1)
    (hz : z ∈ Set.Ioc (0:ℝ) 1) :
    ∃ t ∈ Set.Icc (-1:ℝ) 1, Regular x r t ∧ Regular x s t ∧ Regular x z t ∧
      0.001 ≤ len (cut x t) - len (cut x t ⊓ B.gate g (cut x t)) := by
  let y := x ⊓ B.act g x
  have hy : Boxed y := hx.inf (hx.act g)
  obtain ⟨t, ht⟩ : ∃ t, tail y t + (1 + density x r t + density x s t + density x z t)/1000 <
      tail x t := by
    by_contra! h
    have hr' := (integrable_const 1).add (den_int x r)
    have hs' := hr'.add (den_int x s)
    have hz' := (hs'.add (den_int x z)).div_const 1000
    have b := integral_mono (tail_int x) ((tail_int y).add hz') h
    rw [integral_add' (tail_int _) hz', integral_div, integral_add' hs' (den_int _ _),
      integral_add' hr' (den_int _ _), integral_add' (integrable_const _) (den_int _ _),
      den_val hx hr, den_val hx hs, den_val hx hz,
      integral_tail (by norm_num) (hx.inCap.mono (by norm_num) (by norm_num)),
      integral_tail (by norm_num) (hy.inCap.mono (by norm_num) (by norm_num)),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc] at b
    norm_num at b
    rw [move, d1, gap, gap, inf_comm _ x, B.len_act] at hm
    linarith only [hm,b]
  have hx1 : tail x t ≤ 1 := (len_mono le_top).trans_eq B.total_eq
  have hy0 : 0 ≤ tail y t := len_nonneg _
  have r0 := den_nonneg x hr.1 t
  have s0 := den_nonneg x hs.1 t
  have z0 := den_nonneg x hz.1 t
  have hl : 0.001 ≤ tail x t - tail y t := by linarith
  refine ⟨t, ⟨?_, ?_⟩, regular hr.1 (by linarith), regular hs.1 (by linarith),
    regular hz.1 (by linarith), ?_⟩
  · by_contra! h
    rw [tail, tail, hx.inCap.cut_top h.le, hy.inCap.cut_top h.le] at hl
    linarith only [hl]
  · by_contra! h
    rw [tail, tail, hx.inCap.cut_bot h, hy.inCap.cut_bot h] at hl
    linarith only [hl]
  · rw [← B.cut_act, ← cut_inf]
    exact hl

end OAI.NumberTheory.BSD.C14.Separate
