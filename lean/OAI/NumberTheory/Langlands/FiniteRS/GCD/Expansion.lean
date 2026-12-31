module
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Laurent
public import OAI.NumberTheory.Langlands.FiniteRS.Continuation
import OAI.MeasureTheory.Langlands.HaarProb
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Analytic deformation principle for a zeta functional equation

Compare two zeta functions, given initially on opposite halfplanes
and depending also on a deformation parameter z. We assume identity
when z is imaginary, where the series also converge on a center line.
It follows that the coefficients there agree; assuming they are
entire in z, they are equal at z=1 too. Opposite finite-end support
then forces a finite Laurent expansion common to the two functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open MeasureTheory.Langlands
open _root_.MeasureTheory Filter


private lemma integral_circle_zpow [MeasurableSpace Circle] [BorelSpace Circle] {n : ℤ} (hn : n ≠ 0) :
    ∫ z : Circle, (z:ℂ)^n ∂(haarProb Circle) = 0 := by
  let a := Circle.exp (Real.pi/n)
  have ha : (a:ℂ)^n = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_int_mul]
    push_cast
    rw [← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hn),Complex.exp_pi_mul_I]
  have e := integral_mul_left_eq_self (μ:=haarProb Circle) (fun z => (z:ℂ)^n) a
  simp only [Circle.coe_mul,mul_zpow,ha,integral_const_mul] at e
  linear_combination -e/2

private lemma circle_unique (b : ℤ → ℂ)
    (h : ∀ z : Circle, HasSum (fun i => b i * (z:ℂ)^i) 0) (j : ℤ) : b j = 0 := by
  borelize Circle
  let f i (z : Circle) := b i * (z:ℂ)^(i-j)
  have e z : ∑' i, f i z = 0 := by
    have hz := (h z).mul_right ((z:ℂ)^(-j))
    rw [zero_mul] at hz
    exact (hz.congr_fun (fun i => by simp [f,sub_eq_add_neg,zpow_add₀,mul_assoc])).tsum_eq
  have hs : Summable b := by simpa using (h 1).summable
  have hi i : Integrable (f i) (haarProb Circle) :=
    (show Continuous (f i) by unfold f; fun_prop (disch := simp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have a := integral_tsum_of_summable_integral_norm hi (by simpa [f] using hs.norm)
  rw [tsum_eq_single j] at a
  · simp_rw [e] at a
    simpa [f] using a
  · intro i hij; simp [f, integral_const_mul, integral_circle_zpow (sub_ne_zero.mpr hij)]


private lemma series_unique {q : ℕ} (hq : 1 < q) (a b : ℤ → ℂ) (g : ℂ → ℂ)
    (ha : ∀ s : ℂ, s.re = 1/2 → HasSum (fun i => a i * Q q s ^ i) (g s))
    (hb : ∀ s : ℂ, s.re = 1/2 → HasSum (fun i => b i * Q q s ^ i) (g s)) (i) :
    a i = b i := by
  suffices (a i - b i) * Q q (1/2) ^ i = 0 from
    sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (zpow_ne_zero _ (Q_ne_zero _ _)))
  refine circle_unique (fun i => (a i - b i) * Q q (1/2) ^ i) ?_ i
  intro z
  obtain ⟨t,e⟩ := Q_surj hq z (by simp)
  have hp : (1:ℝ) < q := by exact_mod_cast hq
  have re : t.re = 0 := by
    have hn := congrArg norm e
    rw [Q_apply hq, Complex.norm_natCast_cpow_of_pos (by positivity),
      Complex.neg_re] at hn
    have : -t.re = 0 := (Real.strictMono_rpow_of_base_gt_one hp).injective (by simpa using hn)
    simpa using this
  have hs : (1/2 + t).re = 1/2 := by simp [re]
  have h := (ha _ hs).sub (hb _ hs)
  rw [sub_self] at h
  exact h.congr_fun fun i => by rw [Q_add,e,mul_zpow,← sub_mul,mul_assoc]


inductive Side | right | left

def endHalf : Side → Filter ℂ
  | .right => rightHalf
  | .left => leftHalf

def tail : Side → Filter ℤ
  | .right => atBot
  | .left => atTop

def SeriesAt (q : ℕ) (a : ℤ → ℂ) (Z : Mer) (s : ℂ) :=
  Z ∈ Mer.Reg s ∧ HasSum (fun i => a i * Q q s ^ i) (Z s)

structure SeriesData (q : ℕ) (e : Side) (Z : ℂ → Mer) (a : ℂ → ℤ → ℂ) : Prop where
  entire i : Differentiable ℂ (fun z => a z i)
  finite : ∀ᶠ i in tail e, a 1 i = 0
  line (z : ℂ) (h : z.re = 0) (s : ℂ) (hs : s.re = 1/2) : SeriesAt q (a z) (Z z) s
  one : ∀ᶠ s in endHalf e, SeriesAt q (a 1) (Z 1) s

def Expansion (q : ℕ) (e : Side) (Z : ℂ → Mer) :=
  ∃ a, SeriesData q e Z a

private lemma unique_on_axis {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z : ℂ, z.re = 0 → f z = g z) : f = g := by
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀:=0) (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z)
  intro bad
  have ht : Tendsto (fun x : ℝ => x*Complex.I) (nhdsWithin 0 {0}ᶜ)
      (nhdsWithin 0 {0}ᶜ) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within

    · simpa using ((show Continuous (fun x : ℝ => x*Complex.I) by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  obtain ⟨x,hx⟩ := (ht.eventually bad).exists
  exact hx (h _ (by simp))


variable {q : ℕ} {F G : ℂ → Mer}

lemma meet (hq : 1 < q) (hf : Expansion q .right F) (hg : Expansion q .left G)
    (h : ∀ z : ℂ, z.re = 0 → F z = G z) :
    F 1 = G 1 ∧ F 1 ∈ Laurent q := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  obtain rfl : a = b := by
    funext z i
    refine congrFun (unique_on_axis (ha.entire i) (hb.entire i) (fun z hz => ?_)) z
    exact series_unique hq _ _ (F z) (fun s hs => (ha.line z hz s hs).2)
      (fun s hs => h z hz ▸ (hb.line z hz s hs).2) i
  obtain ⟨l,hl⟩ := eventually_atBot.mp ha.finite
  obtain ⟨u,hu⟩ := eventually_atTop.mp hb.finite
  let t i := Mer.const (a 1 i) * Q q ^ i
  have ht i : t i ∈ Laurent q :=
    mul_mem (const_Laurent q _) (Q_zpow_Laurent q _)
  have eq {Z : Mer} {s} (hZ : SeriesAt q (a 1) Z s) :
      Z s = (∑ i ∈ Finset.Icc l u, t i) s := by
    rw [Mer.sum_apply (fun i _ => Laurent_reg q s (ht i))]
    simp only [t,Mer.const_mul_apply, Mer.zpow_apply]
    rw [← hZ.2.tsum_eq, tsum_eq_sum]
    intro i hi
    rw [show a 1 i = 0 from ?_, zero_mul]
    rw [Finset.mem_Icc] at hi
    rcases le_total l i with x|x
    · exact hu i (by omega)
    · exact hl i x

  rw [mer_ext right_neBot (ha.one.mono fun _ => eq), mer_ext left_neBot (hb.one.mono fun _ => eq)]
  exact ⟨rfl,sum_mem (fun i _ => ht i)⟩

def Multiplier (q : ℕ) (M : ℂ → Mer) : Prop :=
  ∀ ⦃e Z⦄, Expansion q e Z → Expansion q e (M * Z)

namespace Multiplier

lemma one (q : ℕ) : Multiplier q 1 :=
  fun _ _ h => by rwa [one_mul]

lemma mul (hf : Multiplier q F) (hg : Multiplier q G) : Multiplier q (F * G) := by
  intro e Z h
  rw [mul_assoc]
  exact hf (hg h)

private lemma sub_series {e} (hf : Expansion q e F) (hg : Expansion q e G) :
    Expansion q e (F - G) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have aux {z s} (fa : SeriesAt q (a z) (F z) s) (gb : SeriesAt q (b z) (G z) s) :
      SeriesAt q ((a - b) z) ((F - G) z) s := by
    refine ⟨sub_mem fa.1 gb.1, ?_⟩
    rw [Pi.sub_apply F,Mer.sub_apply fa.1 gb.1]
    exact (fa.2.sub gb.2).congr_fun (fun i => sub_mul ..)
  refine ⟨a-b,fun i => (ha.entire i).sub (hb.entire i), ?_,
    fun z h s hs => aux (ha.line z h s hs) (hb.line z h s hs),
    (ha.one.and hb.one).mono (fun _ h => aux h.1 h.2)⟩
  filter_upwards [ha.finite,hb.finite] with i hi hi'
  simp [hi,hi']


lemma sub (hf : Multiplier q F) (hg : Multiplier q G) : Multiplier q (F - G) := by
  intro e Z h
  rw [sub_mul]
  exact sub_series (hf h) (hg h)

lemma monomial (q : ℕ) (c : ℂ → ℂ) (hc : Differentiable ℂ c) (k : ℤ) :
    Multiplier q (fun z => Mer.const (c z) * Q q ^ k) := by
  rintro e Z ⟨a,ha⟩
  let M z := Mer.const (c z) * Q q ^ k
  let b z i := c z * a z (i-k)
  have aux {z s} (fa : SeriesAt q (a z) (Z z) s) : SeriesAt q (b z) ((M*Z) z) s := by
    have hm : M z ∈ Mer.Reg s :=
      Laurent_reg q s (mul_mem (const_Laurent q _) (Q_zpow_Laurent q _))
    refine ⟨mul_mem hm fa.1,?_⟩
    rw [Pi.mul_apply,Mer.mul_apply hm fa.1]
    apply ((Equiv.addRight k).hasSum_iff).mp
    refine (fa.2.mul_left _).congr_fun (fun i => ?_)
    simp only [Function.comp_apply,Equiv.coe_addRight,b,add_sub_cancel_right,
      M,Mer.const_mul_apply, Mer.zpow_apply,zpow_add₀ (Q_ne_zero _ _)]
    ring
  refine ⟨b,fun i => hc.mul (ha.entire _),?_,fun z h s hs => aux (ha.line z h s hs),
    ha.one.mono fun _ => aux⟩
  have ht : Tendsto (· - k) (tail e) (tail e) := by
    cases e <;> simp only [tail, sub_eq_add_neg]
    · exact tendsto_atBot_add_const_right _ _ tendsto_id

    · exact tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [ht.eventually ha.finite] with i hi
  exact show c 1 * _ = 0 from by rw [hi,mul_zero]

end Multiplier

end OAI.NumberTheory.Langlands.FiniteRS.GCD
