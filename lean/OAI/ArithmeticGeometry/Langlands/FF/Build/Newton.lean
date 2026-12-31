module

public import OAI.ArithmeticGeometry.Langlands.FF.Build.Xi
public import Mathlib.Analysis.Convex.Slope

/-!
# Secant slopes and separation at the θ-point

A fixed nonzero element on the unit circle cannot be divisible by arbitrarily
high powers of ξ. The reason is that its Newton profile is well-defined as a
germ around the circle, up to arbitrarily small errors in the representative
which don't affect this germ. Its slope break would have to be arbitrarily
large. This proof avoids discussing graded fields or Newton polygons.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Build

open NumberTheory.Langlands

open Filter Topology

open B

section Secant

def sec (f : ℝ → ℝ) (a b : ℝ) : ℝ := (f b - f a) / (b-a)

lemma sec_mono {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    {a b c d : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    sec f a b ≤ sec f c d := by
  rcases hbc.eq_or_lt with rfl | hlt
  · exact hf.slope_mono_adjacent ha hd hab hcd
  exact (hf.slope_mono_adjacent ha hc hab hlt).trans (hf.slope_mono_adjacent hb hd hlt hcd)

lemma break_bounded {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ∃ C, ∀ (g : ℝ → ℝ), ConvexOn ℝ (Set.Ioi 0) g → ∀ d : ℝ,
      (∀ᶠ s in 𝓝 1, f s = g s - d * min s 1) → d ≤ C := by
  refine ⟨sec f 2 3 - sec f (1/4) (1/2), fun g hg d he => ?_⟩
  obtain ⟨a, hea, ha₀, ha⟩ :=
    ((he.filter_mono nhdsWithin_le_nhds).and
      (((lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)).filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Set.Iio 1)))).exists
  obtain ⟨b, heb, hb₀, hb⟩ :=
    ((he.filter_mono nhdsWithin_le_nhds).and
      (((gt_mem_nhds (by norm_num : (1:ℝ) < 2)).filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Set.Ioi 1)))).exists
  change a < 1 at ha
  change 1 < b at hb
  have ha' : a ∈ Set.Ioi 0 := lt_trans (by norm_num) ha₀
  have hb' : b ∈ Set.Ioi 0 := one_pos.trans hb
  have hl : sec f (1/4) (1/2) ≤ sec f a 1 :=
    sec_mono hf (by norm_num) (by norm_num) ha' (by norm_num) (by norm_num) ha₀.le ha
  have hr : sec f 1 b ≤ sec f 2 3 :=
    sec_mono hf (by norm_num) hb' (by norm_num) (by norm_num) hb hb₀.le (by norm_num)
  have e1 : sec f a 1 = sec g a 1 - d := by
    rw [sec, sec, he.self_of_nhds, hea, min_eq_left ha.le, min_self]
    have := sub_pos.mpr ha
    field_simp
    ring
  have e2 : sec f 1 b = sec g 1 b := by
    rw [sec, sec, he.self_of_nhds, heb, min_eq_right hb.le, min_self]
    ring
  have hc : sec g a 1 ≤ sec g 1 b := hg.slope_mono_adjacent ha' hb' ha hb
  linarith

lemma antitone_of_growth {I : Set ℝ} (upper : ∀ a ∈ I, ∀ b : ℝ, a ≤ b → b ∈ I)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {c : ℝ} (hc : 1 < c) (d : ℝ) (bound : ∀ s ∈ I, 0 < s → f (s*c) - f s ≤ d) :
    AntitoneOn f I := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  by_contra! hl
  have hp : 0 < sec f a b := div_pos (sub_pos.mpr hl) (sub_pos.mpr h)
  obtain ⟨s, hs⟩ := exists_gt (max (max b 0) (d / sec f a b / (c-1)))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ (sub_pos.mpr hc), div_lt_iff₀ hp] at hs
  obtain ⟨⟨hs, hs'⟩, hs''⟩ := hs
  rw [mul_sub, mul_one, mul_comm] at hs''
  have hi := upper b hb s hs.le
  have hsc : s < s*c := lt_mul_of_one_lt_right hs' hc
  have hlo : sec f a b ≤ sec f s (s*c) :=
    sec_mono hf ha hb hi (upper _ hi _ hsc.le) h hs.le hsc
  have hlo' := (le_div_iff₀ (sub_pos.mpr hsc)).mp hlo
  exact hs''.not_ge (hlo'.trans (bound _ hi hs'))

end Secant

variable [Theory] {p : ℕ} [Fact p.Prime]

section Newton

variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I : Region}

def newton (x : B p R I) (s : ℝ) : ℝ := Real.log (gauss s x)

lemma convex_newton (x : B p R I) : ConvexOn ℝ I.carrier (newton x) := by
  refine ⟨I.ordConnected.convex, fun s hs t ht a b ha hb hab => ?_⟩
  by_cases hx : x = 0
  · simp [newton, hx]
  have hpa := gauss_pos s hx
  have hpb := gauss_pos t hx
  have h := Real.log_le_log (gauss_pos _ hx) (gauss_logConvex x hs ht ha hb hab)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hpa, Real.log_rpow hpb] at h
  exact h

lemma gauss_eq_near {x y : B p R .all} (h : gauss 1 (y-x) < gauss 1 x) :
    ∀ᶠ s in 𝓝 1, gauss s y = gauss s x := by
  have c (z : B p R .all) : ContinuousAt (fun s => gauss s z) 1 :=
    (continuousOn_gauss z).continuousAt (lt_mem_nhds one_pos)
  exact ((c (y-x)).eventually_lt (c x) h).mono fun _ hs => gauss_eq_of_sub_lt _ _ hs

end Newton

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable [NormedAlgebra (Cp p) A]

variable [WittData]

lemma newton_xiP {I : Region} {s : ℝ} (hs : s ∈ I) :
    newton (xiP p A I) s = -(Real.log p * min s 1) := by
  rw [newton, gauss_xiP hs]
  rcases le_total s 1 with h | h
  · have hl : (p : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ ^ s := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (inv_pos_p p) (inv_lt_one_p p).le h
    rw [min_eq_left h, max_eq_left hl, Real.log_rpow (inv_pos_p p), Real.log_inv, mul_neg, mul_comm]
  · have hl : (p : ℝ)⁻¹ ^ s ≤ (p : ℝ)⁻¹ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (inv_pos_p p) (inv_lt_one_p p).le h
    rw [min_eq_right h, max_eq_right hl, Real.log_inv, mul_one]

lemma separated_xiP {x : Bt p A .unit} (h : ∀ n : ℕ, xiP p A .unit ^ n ∣ x) : x = 0 := by
  by_contra hx
  let r := res p (Tilt p A) (Region.unit_le (I := .all) (by simp))
  have dr : DenseRange r := denseRange_res _ not_false
  -- Pick a global representative f for the germ.
  have ho : IsOpen {y | gauss 1 (y-x) < gauss 1 x} :=
    isOpen_lt ((continuous_gauss _).comp (continuous_id.sub continuous_const)) continuous_const
  obtain ⟨f, hf⟩ := dr.exists_mem_open ho ⟨x, by simpa using gauss_pos 1 hx⟩
  change gauss 1 (r f - x) < gauss 1 x at hf
  obtain ⟨C, hC⟩ := break_bounded (convex_newton f)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / Real.log p)
  rw [div_lt_iff₀ (Real.log_pos (one_lt_p p))] at hn
  -- Use divisibility on the unit circle to find another representative divisible globally.
  obtain ⟨y, hy⟩ := h n
  let V := {z | gauss 1 (xiP p A .unit ^ n * z - r f) < gauss 1 (r f)}
  have hv : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hyv : y ∈ V := by
    unfold V
    rw [Set.mem_ofPred, ← hy, gauss_eq_of_sub_lt _ _ hf, ← neg_sub (r f),
      gauss_neg]
    exact hf
  obtain ⟨g, hg⟩ := dr.exists_mem_open hv ⟨y, hyv⟩
  have he : gauss 1 (xiP p A .all ^ n * g - f) < gauss 1 f := by
    have h1 : (1 : ℝ) ∈ Region.unit := by simp
    have e (u) : gauss 1 (r u) = gauss 1 u := gauss_res h1 _
    rw [← e, ← e f, map_sub, map_mul, map_pow, res_xiP]
    exact hg
  have hg0 : g ≠ 0 := by
    intro hz
    rw [hz, mul_zero, zero_sub, gauss_neg] at he
    exact lt_irrefl _ he
  refine hn.not_ge <| hC (newton g) (convex_newton g) _ ?_
  filter_upwards [gauss_eq_near he, lt_mem_nhds one_pos] with s hs hsp
  have hi : s ∈ Region.all := hsp
  have hl := newton_xiP (A := A) (p := p) hi
  unfold newton at *
  rw [← hs, (strict_xiP.pow n).eq hi, Real.log_mul
    (gauss_pos _ (strict_xiP.pow n).ne).ne' (gauss_pos _ hg0).ne',
    gauss_pow, Real.log_pow, hl]
  ring

end OAI.ArithmeticGeometry.Langlands.FF.Build
