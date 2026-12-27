module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Banker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Coffer
import Mathlib.Analysis.PSeries

/-!
# Sharp tail from moments or shell-splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
open Real

def Tail (R : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ Y V : ℝ, 1 ≤ Y → 0 ≤ V →
    volume {y | y ∈ Set.Icc Y (Y+1) ∧ V < |R y|}
      ≤ .ofReal (C * exp (-c * √V))

def squallSet (R : ℝ → ℝ) (Y V : ℝ) : Set ℝ :=
  {y | y ∈ Set.Icc Y (Y+1) ∧ V < |R y|}

def Squall (d : ℝ) (R : ℝ → ℝ) : Prop :=
  ∃ K C c : ℝ, 0 < K ∧ 0 ≤ C ∧ 0 < c ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ n : ℕ, 2 ≤ n →
    volume (squallSet R Y (K * (n:ℝ)^(d+1))) ≤ .ofReal (C * exp (-c*n))

section
variable {d : ℝ} {R R' : ℝ → ℝ}

lemma Squall.mono (h : Squall d R) (hd : 0 ≤ d) {B : ℝ}
    (b : ∀ y : ℝ, 1 ≤ y → |R' y - R y| ≤ B) : Squall d R' := by
  obtain ⟨K,C,c,hK,hC,hc,t⟩ := h
  have b0 := (abs_nonneg _).trans (b 1 le_rfl)
  refine ⟨K+B,C,c,by positivity,hC,hc,fun Y hY n hn =>
    (measure_mono ?_).trans (t Y hY n hn)⟩
  rintro y ⟨hy,hv⟩
  refine ⟨hy,?_⟩
  have : 1 ≤ (n:ℝ)^(d+1) := one_le_rpow
    (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
  nlinarith [abs_sub_abs_le_abs_sub (R' y) (R y), b y (hY.trans hy.1)]

lemma Squall.roll (h : Squall d R) (hd : 0 ≤ d) : ∃ c C : ℝ, 0 < c ∧
    ∀ Y V : ℝ, 1 ≤ Y → 0 ≤ V →
      volume (squallSet R Y V) ≤ .ofReal (C * exp (-c * V^((d+1)⁻¹))) := by
  obtain ⟨K,C,c,hK,hC,hc,t⟩ := h
  have hne : d+1 ≠ 0 := by positivity
  let p := (d+1)⁻¹
  refine ⟨c/K^p, (C+1)*exp (2*c), by positivity, fun Y V hY hv => ?_⟩
  let x := (V/K)^p
  let n := ⌊x⌋₊
  rw [show -(c/K^p) * V^((d+1)⁻¹) = -c*x by
    unfold x p; rw [div_rpow hv hK.le]; ring, mul_assoc, ← exp_add]
  by_cases hn : 2 ≤ n
  · have hv' : K*(n:ℝ)^(d+1) ≤ V := by
      rw [mul_comm, ← le_div_iff₀ hK]
      calc
        _ ≤ x^(d+1) := by gcongr; exact Nat.floor_le (by positivity)
        _ = _ := rpow_inv_rpow (by positivity) hne
    refine ((measure_mono ?_).trans (t Y hY n hn)).trans (ENNReal.ofReal_le_ofReal ?_)
    · exact fun y hy => ⟨hy.1,hv'.trans_lt hy.2⟩
    · gcongr
      · linarith
      · have : x < n+1 := Nat.lt_floor_add_one _; nlinarith
  · have hx : x < 2 := by
      by_contra! hx
      exact hn (Nat.le_floor (by simpa))
    refine (measure_mono (t := Set.Icc Y (Y+1)) (fun y hy => hy.1)).trans ?_
    rw [Real.volume_Icc, show Y+1-Y = 1 by ring]
    exact ENNReal.ofReal_le_ofReal
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_exp (by nlinarith)))

lemma Squall.tail (h : Squall 1 R) : Tail R := by
  simpa [Tail, sqrt_eq_rpow, squallSet, one_div,
    show (1:ℝ)+1=2 by norm_num] using h.roll zero_le_one

private lemma mark {Y V C U : ℝ} {E : Type} [NormedAddCommGroup E] {f : ℝ → E} {p : ℕ}
    (h : Pays (tile Y) p f C) (hU : 0 < U) (g : ∀ y ∈ squallSet R Y V, U ≤ ‖f y‖) :
    volume (squallSet R Y V) ≤ .ofReal ((C/U)^p) := by
  have k := (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ => pow_nonneg (norm_nonneg _) p) h.imoment (U^p)).trans h.moment
  rw [mul_comm, ← le_div_iff₀ (by positivity), ← div_pow] at k
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal k)
  rw [ofReal_measureReal, tile, restrict_Ioc_eq_restrict_Icc,
    Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono (fun y hy => ⟨pow_le_pow_left₀ hU.le (g y hy) p,hy.1⟩)

variable {m : ℂ → ℝ} {h : Shoal m d} {F : ℝ → ℝ}

lemma Render.squall (hf : Render h F) : Squall d F := by
  obtain ⟨C,hC,f⟩ := hf.bulk
  refine ⟨exp 1 * (C+1), 1, 1, by positivity, zero_le_one, zero_lt_one, fun Y hY n hn => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have r := f n (by omega) Y hY
  rw [max_eq_left hn] at r
  refine (mark r (U := exp 1 * (C+1) * (n:ℝ)^(d+1)) (by positivity)
    (fun y hy => hy.2.le)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [one_mul, mul_comm (-1:ℝ), exp_nat_mul, exp_neg]
  gcongr
  field_simp
  linarith

lemma Render.spray (hf : Render h F) (k : Taut m d) : Squall 1 F := by
  obtain ⟨C,g⟩ := h.current zero_lt_one
  obtain ⟨D,hD,f⟩ := h.early k zero_lt_one
  have hC := g.nonneg
  refine ⟨2*(D+1), (C*2^(d+1))^2 * exp 1, 1, by positivity, by positivity,
    zero_lt_one, fun Y hY n hn => ?_⟩
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  rw [Nat.cast_add, Nat.cast_one, show (1:ℝ)+1=2 by norm_num, rpow_two]
  have r := hf.tail g (p := 2) (by decide) zero_le_one hY j _ (Finset.Subset.refl _)
  rw [wallet_two] at r
  refine (mark r (U := (D+1)*((j:ℝ)+1)^2) (by positivity) ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro y hy
    have e := norm_sub_norm_le (F y : ℂ) (∑ z ∈ h.through j, slice m z y)
    rw [Complex.norm_real, Real.norm_eq_abs] at e
    linarith [hy.2, f j y (hY.trans hy.1.1), sq_nonneg ((j:ℝ)+1)]
  · calc
      _ ≤ (C*2^(d+1)*exp (-j/2))^2 := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        rw [mul_comm _ (exp _), ← mul_assoc]
        gcongr
        refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
        rw [← rpow_two]
        exact rpow_le_rpow_of_exponent_le (by linarith) k.hi
      _ = _ := by
        rw [mul_pow, ← exp_nat_mul, mul_assoc _ (exp 1), ← exp_add]
        push_cast
        ring_nf

end

lemma Tail.bad {R : ℝ → ℝ} (h : Tail R) :
    ∃ K : ℝ, 0 ≤ K ∧ volume {y | 1 ≤ y ∧ K * log y ^ 2 < |R y|} < ⊤ := by
  obtain ⟨c,C,hc,e⟩ := h
  let K := (2/c)^2
  refine ⟨K, by positivity, ?_⟩
  let t (Y : ℝ) := {y | y ∈ Set.Icc Y (Y+1) ∧ K * log Y ^ 2 < |R y|}
  have ht Y (hy : 1 ≤ Y) : volume (t Y) ≤ .ofReal (|C| * (Y^2)⁻¹) := by
    refine (e Y _ hy (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : -c * √(K * log Y ^ 2) = -log (Y^2) := by
      rw [log_pow, sqrt_mul (by positivity), show K = _^2 from rfl,
        sqrt_sq (by positivity), sqrt_sq (log_nonneg hy)]
      norm_num; field_simp
    rw [this, exp_neg, exp_log (by nlinarith)]
    gcongr; exact le_abs_self _
  have hs : {y | 1 ≤ y ∧ K * log y ^ 2 < |R y|} ⊆ ⋃ n : ℕ, t (n+1) := by
    rintro y ⟨hy,he⟩
    let n := ⌊y-1⌋₊
    have lo : (n:ℝ)+1 ≤ y := by
      linarith [Nat.floor_le (by linarith : 0 ≤ y-1)]
    refine Set.mem_iUnion.mpr ⟨n,⟨lo,?_⟩, lt_of_le_of_lt ?_ he⟩
    · linarith [Nat.lt_floor_add_one (y-1)]
    · gcongr; exact log_nonneg (by linarith)
  refine ((measure_mono hs).trans (measure_iUnion_le _)).trans_lt
    ((ENNReal.tsum_le_tsum (fun n => ht _ (by linarith))).trans_lt ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)]
  · exact ENNReal.ofReal_lt_top
  · apply Summable.mul_left
    simpa using ((summable_nat_add_iff 1).mpr
      (summable_nat_pow_inv.mpr (by decide : 1 < 2)))

lemma Tail.exception {R L : ℝ → ℝ} (h : Tail R)
    (hL : ∀ y : ℝ, 0 < y → exp (R y/y) = L y) :
    ∃ s : Set ℝ, volume s ≠ ⊤ ∧
      (fun y => L y - 1) =O[atTop ⊓ 𝓟 sᶜ] fun y => log y ^ 2 / y := by
  obtain ⟨K,hK,b⟩ := h.bad
  have t : Tendsto (fun y => log y ^ 2 / y) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero
  refine ⟨_, b.ne, .of_bound (2*K) (eventually_inf_principal.mpr ?_)⟩
  filter_upwards [eventually_ge_atTop 1, (t.const_mul K).eventually
    (ge_mem_nhds (by simp : K*0 < 1))] with y hy d s
  have yp : 0 < y := by linarith
  have e : |R y/y| ≤ K * (log y ^ 2 / y) := by
    rw [abs_div, abs_of_pos yp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_of_not_gt fun h => s ⟨hy,h⟩) yp.le
  rw [Real.norm_eq_abs, ← hL y yp, Real.norm_of_nonneg (by positivity), mul_assoc]
  exact (abs_exp_sub_one_le (e.trans d)).trans (by gcongr)

structure Lees (m : ℂ → ℝ) (d : ℝ) (R : ℝ → ℝ) : Prop where
  shoal : Shoal m d
  meas : Measurable R
  bdd (b : ℝ) : ∃ C, ∀ y ∈ Set.Icc 1 b, ‖R y‖ ≤ C
  fading {p : ℕ} (hp : p ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y in atTop, Pays (tile Y) p (fun y => R y - Z m (phase y)) ε
  squall : Squall d R
  gust : Taut m d → Squall 1 R

variable {d : ℝ} {m : ℂ → ℝ} {F R : ℝ → ℝ}

lemma Banker.lees {h : Shoal m d} (b : Banker h F) : Lees m d F := by
  refine ⟨h,b.meas,?_,?_,b.render.squall,b.render.spray⟩
  · intro a
    obtain ⟨C,c⟩ := b.bdd a
    exact ⟨C,fun y hy => c y ⟨zero_le_one.trans hy.1,hy.2⟩⟩
  · intro p hp ε hε
    filter_upwards [h.fading hp hε, eventually_ge_atTop 0] with Y s hy
    refine s.congr ?_
    filter_upwards [tile_mem Y, ae_restrict_of_ae b.render] with y u v
    rw [v (hy.trans_lt u.1)]

lemma Lees.reads (l : Lees m d F) : Reads F (Z m) :=
  ⟨(l.shoal.perfect.mono le_top).perturb l.meas (fun hp _ he => l.fading hp he),l.bdd⟩

lemma Lees.perturb (l : Lees m d F) (hm : Measurable R)
    (hb : ∀ b : ℝ, ∃ C, ∀ y ∈ Set.Icc 1 b, ‖R y‖ ≤ C)
    (t : Tendsto (fun y => R y - F y) atTop (𝓝 0)) : Lees m d R := by
  have small ε (he : 0 < ε) : ∀ᶠ y in atTop, ‖R y - F y‖ ≤ ε :=
    t.norm.eventually (ge_mem_nhds (by simpa))
  obtain ⟨B,b⟩ : ∃ B, ∀ y, 1 ≤ y → |R y - F y| ≤ B := by
    obtain ⟨a,s⟩ := eventually_atTop.mp (small _ zero_lt_one)
    obtain ⟨C,f⟩ := hb a
    obtain ⟨D,g⟩ := l.bdd a
    refine ⟨max (C+D) 1,fun y hy => ?_⟩
    rcases le_total a y with h | h
    · exact le_max_of_le_right (s y h)
    · exact le_max_of_le_left ((norm_sub_le ..).trans
        (add_le_add (f _ ⟨hy,h⟩) (g _ ⟨hy,h⟩)))
  refine ⟨l.shoal, hm, hb, ?_, l.squall.mono l.shoal.nonneg b,
    fun k => (l.gust k).mono zero_le_one b⟩
  intro p hp ε hε
  filter_upwards [l.fading hp (half_pos hε),
    eventually_forall_ge_atTop.mpr (small _ (half_pos hε))] with Y hf hs
  simpa using (pays_bound hp (hm.sub l.meas).aestronglyMeasurable
    ((tile_mem Y).mono (fun y hy => hs y hy.1.le))).add hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
