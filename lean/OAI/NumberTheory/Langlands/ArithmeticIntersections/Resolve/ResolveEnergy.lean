module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Resolve.ResolvePos
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ShortTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectralEnergy.Input
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.NumberTheory.Langlands.PoleCoeff
import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.CompactFourierBasic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Markov contraction from the mixed inequality
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Resolve

open Analysis.Langlands MeasureTheory.Langlands
open _root_.MeasureTheory
open Complex TimeGroup
open scoped Real ComplexConjugate ENNReal

lemma trace_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.trace.re ^ 2 ≤ n * hsSq A := by
  have e := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => (A i i).re) (g := fun i => ∑ j, ‖A i j‖ ^ 2)
    (f := fun _ => 1) (fun _ _ => by positivity) (fun _ _ => by positivity)
  simpa [Matrix.trace, hsSq] using e (fun i _ => by
    rw [one_mul, ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) _).trans
      (Finset.single_le_sum (f := fun j => ‖A i j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))

lemma hs_scale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    hsSq (c • A) = ‖c‖^2 * hsSq A := by
  simp [hsSq,mul_pow,Finset.mul_sum]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma fi (f : C(G,ℝ)) : Integrable (fun x => (f x : ℂ)) (haarProb G) :=
  (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).ofReal

def factor (f : C(G,ℝ)) (ρ : UDual G) : ℝ :=
  ρ.dim * hsSq (ρ.fourier (fun x => (f x : ℂ)))

lemma factor_le (f : C(G,ℝ)) (ρ : UDual G) :
    (cf ρ f)^2 ≤ factor f ρ := by
  have ne : (ρ.dim : ℂ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  have e := ρ.proj_apply (fi f) 1
  rw [UDual.proj, ρ.poly_apply, map_one, mul_one, mul_right_inj' ne] at e
  simp only [mul_one, show ∀ x, ρ.char x⁻¹ = conj (ρ.char x) from ρ.urep.char_inv] at e
  rw [cf_eq,← e]
  exact trace_sq _

open scoped Classical in
lemma Expansion.factor_eq {f : C(G,ℝ)} {s} (h : Expansion s f) (ρ : UDual G) :
    factor f ρ = if ρ ∈ s then (cf ρ f)^2 else 0 := by
  let c σ := (cf σ f : ℂ) / σ.dim
  let a (σ : UDual G) : σ.Mat := c σ • 1
  have e : (fun x => (f x : ℂ)) = ⇑(∑ σ ∈ s, σ.poly (a σ)) := by
    ext x : 1
    rw [h x, ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have ne : (σ.dim : ℂ) ≠ 0 := by exact_mod_cast σ.dim_pos.ne'
    simp [a,c,σ.poly_smul,σ.poly_one_apply,← mul_assoc,ne]
  rw [factor,e]
  split_ifs with hm
  · rw [ρ.fourier_sum_poly_of_mem hm]
    have ne : (ρ.dim : ℝ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
    simp only [a,hs_scale]
    simp [hsSq,Matrix.one_apply,apply_ite Norm.norm,ite_pow,c, div_pow]
    field_simp
  · rw [ρ.fourier_sum_poly_of_notMem hm]
    simp [hsSq]

def packet (B : ℝ → ℝ) (f : C(G,ℝ)) (z : TimeGroup G) : ℝ :=
  B z.1.toAdd * f z.2

def pEnergy (B : ℝ → ℝ) (M : UDual G → Measure ℝ) (f : C(G,ℝ)) : ℝ≥0∞ :=
  spectralEnergy M (fun z => (packet B f z : ℂ))

variable {B : ℝ → ℝ} {M : UDual G → Measure ℝ}
  (hb : ShortTest B) (hi : ∀ ρ, Integrable (shortPower B) (M ρ))

section
include hb hi

lemma pEnergy_eq (f : C(G,ℝ)) :
    pEnergy B M f = ∑' ρ, ENNReal.ofReal (shortCost B (M ρ) * factor f ρ / 2) := by
  unfold pEnergy spectralEnergy packet
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun ρ => ?_
  let c := hsSq (ρ.fourier (fun x => (f x : ℂ)))
  have cn : 0 ≤ c := by unfold c hsSq; positivity
  have e := ofReal_integral_eq_lintegral_ofReal ((hi ρ).mul_const c)
    (ae_of_all _ (fun _ => mul_nonneg (shortPower_nonneg ..) cn))
  rw [integral_mul_const] at e
  simp_rw [ofReal_mul, sample_sep hb.intC (fi f), hs_scale]
  change ENNReal.ofReal _ * (_ *
    ∫⁻ t, ENNReal.ofReal (shortPower B t * c) ∂M ρ) = _
  rw [← e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  unfold shortCost factor c
  congr 1
  ring

lemma pEnergy_bounds (f : C(G,ℝ)) (s) :
    let x : EReal := (form (fun ρ => shortCost B (M ρ)) s f / 2 : ℝ)
    x ≤ pEnergy B M f ∧ (Expansion s f → x = pEnergy B M f) := by
  classical
  dsimp only
  rw [form, Finset.sum_div, pEnergy_eq hb hi]
  have nn ρ : 0 ≤ shortCost B (M ρ) * (cf ρ f)^2 / 2 :=
    div_nonneg (mul_nonneg (shortCost_nonneg ..) (sq_nonneg _)) (by norm_num)
  rw [← max_eq_left (Finset.sum_nonneg (s := s) (fun ρ _ => nn ρ)),
    ← EReal.coe_ennreal_ofReal, ENNReal.ofReal_sum_of_nonneg (fun ρ _ => nn ρ)]
  constructor
  · rw [EReal.coe_ennreal_le_coe_ennreal_iff]
    refine le_trans ?_ (ENNReal.sum_le_tsum s)
    exact Finset.sum_le_sum fun _ _ => ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (factor_le _ _) (shortCost_nonneg ..)) (by norm_num))
  · intro hf
    rw [tsum_eq_sum (s := s)]
    · exact congrArg _ (Finset.sum_congr rfl fun ρ hρ => by rw [hf.factor_eq,ite_eq_left hρ])
    · intro ρ hρ
      simp [hf.factor_eq,hρ]

end

variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

lemma packet_int (f : C(G,ℝ)) (w : ℝ → ℝ) :
    (∫ z, packet B f z * w z.1.toAdd ∂kappa G) = (∫ x, w x * B x) * cf 1 f := by
  rw [cf_one]
  refine Eq.trans ?_ (integral_prod_mul (μ := (volume : Measure (Multiplicative ℝ)))
    (fun x => w x.toAdd * B x.toAdd) f)
  exact integral_congr_ae (ae_of_all _ (fun z => by unfold packet; ring))

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma packet_add (f g : C(G,ℝ)) : packet B f + packet B g = packet B (f+g) :=
  funext fun _ => (mul_add ..).symm

include hb

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma packet_nn {f : C(G,ℝ)} (hn : 0 ≤ f) : 0 ≤ packet B f :=
  fun _ => mul_nonneg (hb.nonneg _) (hn _)

lemma packet_forward (f g : C(G,ℝ)) :
    rawForward S h (packet B f) (packet B g) =
      shortPole B * cf 1 f * cf 1 g / 2 := by
  unfold rawForward
  rw [packet_int f (fun t => Real.exp (-t/2)), packet_int g (fun t => Real.exp (t/2))]
  have zero (q : Nat.Primes × ℕ+) :
      (∫ z, packet B f z *
        (∫ k, packet B g (z * (Multiplicative.ofAdd (primeTime q),k^q.2.val)) ∂h q.1)
        ∂kappa G) = 0 := by
    refine (integral_congr_ae (ae_of_all _ (fun z => ?_))).trans (integral_zero _ ℝ)
    by_cases hx : B z.1.toAdd = 0
    · simp [packet,hx]
    · have hy : B (z.1.toAdd + primeTime q) = 0 := by
        by_contra hy
        have := (hb.span hx hy).trans_lt hb.short
        linarith [log_two_le_primeTime q]
      simp [packet,hy]
  simp only [zero,mul_zero,tsum_zero,sub_zero,shortPole]
  ring

lemma packet_cross (f g : C(G,ℝ)) :
    rawCross S h (packet B f) (packet B g) = shortPole B * cf 1 f * cf 1 g := by
  rw [rawCross,packet_forward hb,packet_forward hb]
  ring

lemma packet_signal (f : C(G,ℝ)) : IsSignal (packet B f) := by
  have h1 : IsSignal (fun z : TimeGroup G => B z.1.toAdd) := by
    refine hb.signal.comp (φ := fun z : TimeGroup G => z.1.toAdd) measurable_fst ?_
    have hk : IsCompact (tsupport B : Set (Multiplicative ℝ)) := hb.compact
    exact HasCompactSupport.of_support_subset_isCompact (hk.prod isCompact_univ)
      (fun _ h => ⟨subset_tsupport B h, Set.mem_univ _⟩)
  exact h1.mul_continuous (f.continuous.comp continuous_snd)

variable {E : (TimeGroup G → ℝ) → ℝ≥0∞}
  (he : IsSpectralEnergy E S h)
  (eq : ∀ F : TimeGroup G → ℝ, IsSignal F → 0 ≤ F →
      E F = spectralEnergy M (fun z => (F z : ℂ)))

include he eq

lemma pEnergy_mixed {w u v : C(G,ℝ)} (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : ∀ x, u x * v x = 0) :
    (pEnergy B M (w+u+v) : EReal) + pEnergy B M w ≤
      pEnergy B M (w+u) + (pEnergy B M (w+v) : EReal) + (shortPole B * cf 1 u * cf 1 v : ℝ) := by
  have e (f : C(G,ℝ)) (hf : 0 ≤ f) : E (packet B f) = pEnergy B M f :=
    eq _ (packet_signal hb _) (packet_nn hb hf)
  have ae : ∀ᵐ z ∂kappa G, packet B u z * packet B v z = 0 := by
    filter_upwards with z
    rw [packet, packet, mul_mul_mul_comm, hz, mul_zero]
  have h := he.mixed (packet_signal hb _) (packet_signal hb _) (packet_signal hb _)
    (packet_nn hb hw) (packet_nn hb hu) (packet_nn hb hv) ae
  rwa [packet_add, packet_add, packet_add, packet_cross hb, e _ hw,
    e _ (add_nonneg hw hu), e _ (add_nonneg hw hv),
    e _ (add_nonneg (add_nonneg hw hu) hv)] at h

include hi

public lemma contracts : Contracts (fun ρ => shortCoeff (M ρ) (poleCoeff ρ) B) := by
  classical
  intro s hs f hf
  let b : C(G,ℝ) := ContinuousMap.const _ ‖f‖
  have h0 := expansion_const hs ‖f‖
  have hw : 0 ≤ b - |f| := sub_nonneg.mpr (fun x => f.norm_coe_le_norm x)
  have hu : 0 ≤ |f| + f := neg_le_iff_add_nonneg.mp (neg_le_abs _)
  have hv := sub_nonneg.mpr (le_abs_self f)
  have hz (x) : (|f|+f) x * (|f|-f) x = 0 := by
    rw [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.abs_apply,
      ← sq_sub_sq, sq_abs, sub_self]
  have e := pEnergy_mixed hb he eq hw hu hv hz
  rw [show b - |f| + (|f|+f) = b + f by abel,
    show b - |f| + (|f|-f) = b - f by abel,
    show b+f + (|f|-f) = b + |f| by abel,
    ← (pEnergy_bounds hb hi _ s).2 (h0.add hf),
    ← (pEnergy_bounds hb hi _ s).2 (h0.sub hf),
    map_add,map_sub] at e
  have l := (add_le_add (pEnergy_bounds hb hi _ s).1
    (pEnergy_bounds hb hi _ s).1).trans e
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← add_div, form_parallelogram, ← add_div, form_parallelogram] at l
  have sub (g) :
      form (fun ρ => shortCoeff (M ρ) (poleCoeff ρ) B) s g =
        form (fun ρ => shortCost B (M ρ)) s g - shortPole B * (cf 1 g)^2 := by
    simp [form, shortCoeff_eq, sub_mul, Finset.sum_sub_distrib,
      poleCoeff_ite_of_iso (e := 1) _ UDual.rep_one.symm, hs]
  rw [sub, sub]
  linarith only [l]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Resolve
