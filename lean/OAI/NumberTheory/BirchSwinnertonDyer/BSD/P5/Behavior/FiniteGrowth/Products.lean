module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Crop


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track
namespace FiniteGrowth

variable {P : ℂ → ℝ} (h : FiniteGrowth P)
variable {x z w : ℂ} {k n : ℕ} {R : ℝ}

variable {q r : ℝ} {f g : ℂ → ℂ}

lemma bound_pos (hf : Bound f q) :
    ∃ C > 0, ∀ z, ‖f z‖ ≤ exp (C * (1 + ‖z‖^q)) := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨max A 1, by positivity, fun z => (hA z).trans ?_⟩
  gcongr
  exact le_max_left ..

lemma bound_mul (hf : Bound f q) (hg : Bound g q) : Bound (fun z => f z * g z) q := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B, fun z => ?_⟩
  rw [norm_mul, add_mul, exp_add]
  exact mul_le_mul (hA _) (hB _) (by positivity) (by positivity)

lemma bound_phase (hf : Bound f q) {c : ℂ} (hc : ‖c‖ = 1) :
    Bound (fun z => c * f z) q :=
  let ⟨A,hA⟩ := hf
  ⟨A, fun z => by simpa [hc] using hA z⟩

lemma max_pow {t : ℝ} (ht : 0 ≤ t) (q : ℝ) :
    max 1 t ^ q ≤ 1 + t^q := by
  rcases le_total t 1 with le|ge
  · rw [max_eq_left le,one_rpow]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right ge]
    linarith

lemma bound_mono (hf : Bound f q) (hq : 0 ≤ q) (hr : q ≤ r) : Bound f r := by
  obtain ⟨A,ha,hA⟩ := bound_pos hf
  refine ⟨A*2, fun z => (hA z).trans ?_⟩
  rw [exp_le_exp,mul_assoc]
  have h : ‖z‖^q ≤ 1 + ‖z‖^r :=
    (rpow_le_rpow (norm_nonneg _) (le_max_right 1 _) hq).trans
      ((rpow_le_rpow_of_exponent_le (le_max_left ..) hr).trans (max_pow (norm_nonneg _) _))
  exact mul_le_mul_of_nonneg_left (by linarith [rpow_nonneg (norm_nonneg z) r]) ha.le

lemma bound_monomial (hq : 0 < q) (n : ℕ) : Bound (fun z => z^n) q := by
  refine ⟨n/q, fun z => ?_⟩
  have h1 := le_exp_pow hq (show 0 < max 1 ‖z‖ by positivity)
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((le_max_right ..).trans h1) n).trans ?_
  rw [← exp_nat_mul,exp_le_exp,← mul_div_assoc,div_mul_eq_mul_div]
  gcongr
  exact max_pow (norm_nonneg _) _

variable {J : Polynomial ℂ}

lemma poly_growth (hd : J.natDegree ≤ k) :
    ∃ C ≥ 0, ∀ R : ℝ, 1 ≤ R → ∀ z, ‖z‖ ≤ R → ‖J.eval z‖ ≤ C*R^k := by
  refine ⟨∑ i ∈ Finset.range (k+1), ‖J.coeff i‖, by positivity, fun R hR z hz => ?_⟩
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul,norm_pow]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
    (pow_le_pow_right₀ hR (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

lemma bound_poly (hd : J.natDegree ≤ k) (hq : k ≤ q) (n : ℕ) :
    Bound (fun z => Complex.exp (n * J.eval z)) q := by
  obtain ⟨A,ha,hA⟩ := poly_growth hd
  refine ⟨n*A, fun z => ?_⟩
  rw [Complex.norm_exp,exp_le_exp,mul_assoc]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_natCast]
  gcongr
  refine (hA _ (le_max_left ..) z (le_max_right ..)).trans ?_
  rw [← rpow_natCast]
  gcongr
  exact (rpow_le_rpow_of_exponent_le (le_max_left ..) hq).trans (max_pow (norm_nonneg _) _)

private lemma ratio_pow {p m : ℕ} {b t : ℝ} (hb : b = p - (m:ℝ)) (ht : 0 < t) :
    t^p = exp (b * log t) * t^m := by
  rw [hb, sub_mul,exp_sub, exp_nat_mul,exp_nat_mul,exp_log ht]
  field_simp

private lemma ratio_crop (k : ℕ) (u p m : ℂ → ℕ)
    (diff : ∀ w, n * residue P w = p w - (m w : ℝ))
    (hz : residue P z = 0) (R : ℝ) :
    ‖h.crop k u p R z‖ =
      exp (n * ∑ w ∈ h.atoms R, logTerm (residue P) k w z) * ‖h.crop k u m R z‖ := by
  rw [crop,crop,norm_prod,norm_prod,Finset.mul_sum,exp_sum,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hneq : z / w ≠ 1 := by
    by_cases h0 : w = 0
    · simp [h0]
    rw [Ne,div_eq_one_iff_eq h0]
    rintro rfl
    exact (h.mem_atoms.mp hw).2 hz
  rw [twin,twin,norm_mul,norm_pow,ratio_pow (diff w) (norm_pos_iff.mpr (primary_ne k hneq)),
    mul_assoc, logTerm, mul_assoc, norm_mul, norm_pow (primary k (z/w))]

def Radial (h : FiniteGrowth P) (k : ℕ) : Prop :=
  Summable (invWeight P (k+1)) ∧
    ∃ J : Polynomial ℂ, J.natDegree ≤ k ∧
      ∀ z, residue P z = 0 →
        Tendsto (fun R => ∑ w ∈ h.atoms R, logTerm (residue P) k w z)
          atTop (𝓝 (centered P 0 z - (J.eval z).re))

lemma radial_base : h.Radial 2 :=
  let ⟨J,d,_,r⟩ := h.radial_two
  ⟨h.moment (by norm_num) h.slope_two (by norm_num), J,d,r⟩

lemma Exponent.ge (e : Exponent P k q) : k ≤ q ∧ 0 < q := by
  rcases e with ⟨rfl,rfl⟩|⟨a,-⟩
  · norm_num
  · exact ⟨a.le, lt_of_le_of_lt (Nat.cast_nonneg _) a⟩

private lemma decompose (b : ℝ) (hi : ∃ k : ℤ, n*b = k) :
    ∃ p m : ℕ, p ≤ n*|b| ∧ m ≤ n*|b| ∧ n*b = p-(m:ℝ) := by
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨k,e⟩ := hi
  rw [e]
  refine ⟨k.toNat, (-k).toNat, ?_⟩
  norm_cast
  rw [abs_eq_max_neg, Int.subNatNat_eq_coe]
  omega

structure Presents (P : ℂ → ℝ) (n : ℕ) (U V : ℂ → ℂ) : Prop where
  top : AnalyticOnNhd ℂ U univ
  bottom : AnalyticOnNhd ℂ V univ
  nonzero : ∃ z, V z ≠ 0
  relation (z : ℂ) : z ≠ 0 → residue P z = 0 →
    ‖U z‖ = exp (n*regular P z) * ‖V z‖

lemma products (hr : h.Radial k) (hi : IntegralAtoms (residue P) n) :
    ∃ U V, Presents P n U V ∧ ∀ q, Exponent P k q → Bound U q ∧ Bound V q := by
  obtain ⟨hs,J,d,rad⟩ := hr
  choose p m hp hm diff using fun w => decompose _ (hi w)
  let u := if k = 2 then p else (fun _ : ℂ => 0)
  have hu (w) : u w ≤ n * |residue P w| := by
    unfold u
    split
    · exact hp w
    · simp only [Nat.cast_zero]; positivity
  have wp : Weights P k n u p :=
    ⟨hu,hp,fun e => ⟨0,by simp [u,e]⟩⟩
  have wm : Weights P k n u m := by
    refine ⟨hu,hm,fun e => ⟨-(n:ℝ), fun w => ?_⟩⟩
    rw [neg_mul,diff,neg_sub]
    simp [u,e]
  obtain ⟨f,af,_,lf,bf⟩ := h.harvest wp hs
  obtain ⟨g,ag,g0,lg,bg⟩ := h.harvest wm hs
  refine ⟨fun z => z^(p 0) * (Complex.exp (n*J.eval z)*f z),
    fun z => z^(m 0) * g z, ⟨?_, ?_, ?_, ?_⟩, fun q e =>
    ⟨bound_mul (bound_monomial e.ge.2 _) (bound_mul (bound_poly d e.ge.1 n) (bf q e)),
      bound_mul (bound_monomial e.ge.2 _) (bg q e)⟩⟩
  · intro z hz
    exact (analyticAt_id.pow _).mul
      ((analyticAt_const.mul (J.differentiable.analyticAt z)).cexp.mul (af z hz))
  · intro z hz
    have := ag z hz
    fun_prop
  · have : ∀ᶠ z in 𝓝[≠] (0:ℂ), g z ≠ 0 :=
      ((ag 0 (mem_univ _)).continuousAt.eventually_ne (by simp [g0])).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨z,hz,hg⟩ := (eventually_mem_nhdsWithin.and this).exists
    exact ⟨z, mul_ne_zero (pow_ne_zero _ hz) hg⟩
  · intro z nz hz
    have key : ‖f z‖ = exp (n * (centered P 0 z - (J.eval z).re)) * ‖g z‖ :=
      tendsto_nhds_unique ((lf z).norm.congr (h.ratio_crop k u p m diff hz))
        (((rad z hz).const_mul _).rexp.mul (lg z).norm)
    rw [norm_mul,norm_pow,ratio_pow (diff 0) (norm_pos_iff.mpr nz),
      norm_mul,Complex.norm_exp,← Complex.ofReal_natCast, Complex.re_ofReal_mul,key,
      norm_mul,norm_pow]
    have e : n*regular P z = n * residue P 0 * log ‖z‖ + n*(J.eval z).re +
        n*(centered P 0 z - (J.eval z).re) := by rw [centered,sub_zero]; ring
    rw [e,exp_add,exp_add]
    ring

include h in
lemma products_all
    (rad : ∀ ρ : ℝ, 0 ≤ ρ → Sloped (residue P) ρ → h.Radial ⌊ρ⌋₊)
    (hi : IntegralAtoms (residue P) n) :
    ∃ U V, Presents P n U V ∧ Growth (residue P) U ∧ Growth (residue P) V := by
  classical
  let feasible k := ∃ ρ : ℝ, 0 ≤ ρ ∧ Sloped (residue P) ρ ∧ ⌊ρ⌋₊ = k
  have two : feasible 2 := ⟨2, by norm_num,h.slope_two,by norm_num⟩
  have ex : ∃ k, feasible k := ⟨_,two⟩
  let k := Nat.find ex
  have kle : k ≤ 2 := Nat.find_min' ex two
  have r : h.Radial k := by
    obtain ⟨ρ,hρ,hs,e⟩ := Nat.find_spec ex
    change ⌊ρ⌋₊ = k at e
    exact e ▸ rad ρ hρ hs
  have top : Exponent P k (k+1) := Or.inr ⟨by linarith,le_rfl,r.1⟩
  have complete (U) (a : AnalyticOnNhd ℂ U univ)
      (b : ∀ q, Exponent P k q → Bound U q) : Growth (residue P) U := by
    refine ⟨a, ?_, ?_⟩
    · rcases kle.eq_or_lt with e | lt
      · exact b _ (Or.inl ⟨e,rfl⟩)
      · exact bound_mono (b _ top) (by positivity) (by exact_mod_cast lt)
    intro ρ hρ hs q hq
    rcases le_total (k+1:ℝ) q with le | le
    · exact bound_mono (b _ top) (by positivity) le
    have lk : k ≤ ⌊ρ⌋₊ := Nat.find_min' ex ⟨ρ,hρ,hs,rfl⟩
    exact b q (Or.inr ⟨lt_of_le_of_lt ((Nat.le_floor_iff hρ).mp lk) hq,le,h.moment hρ hs hq⟩)
  obtain ⟨U,V,p,b⟩ := h.products r hi
  exact ⟨U,V,p,complete _ p.top (fun q e => (b q e).1),
    complete _ p.bottom (fun q e => (b q e).2)⟩

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
