module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continuous
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.Chebyshev

/-!
# Elementary estimates, Euler expansions and transform bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar
open Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
variable {ι : Type}

namespace Studio

/-! ## Sizes of prime powers -/

lemma q_eq [Places K] (v : FPlace K) : q (FPlace.equivPrime v) = v.q := v.q_eq.symm

lemma rational_primes :
    ∃ e : Nat.Primes ≃ FinitePrime ℚ, ∀ p, q (e p) = p.val := by
  have h : ∃ e : FPlace ℚ ≃ FinitePrime ℚ, ∀ p, q (e p) = p.q :=
    ⟨FPlace.equivPrime, q_eq⟩
  exact h

section
variable [Places K]

lemma below_eq {i j : FPlace K × ℕ}
    (h : size FPlace.q i = size FPlace.q j) :
    i.1.below ℚ = j.1.below ℚ := by
  rw [size,size,FPlace.q_eq_p_pow,j.1.q_eq_p_pow,← pow_mul,← pow_mul] at h
  rw [FPlace.below_rat,FPlace.below_rat]
  exact congrArg ratPlace (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq i.1.p.prop j.1.p.prop).mp
      (i.1.p.prop.dvd_of_dvd_pow (n := _ * _) (by
        rw [← h]
        exact dvd_pow_self _ (mul_ne_zero (i.1.inertiaDeg_pos ℚ).ne' (Nat.succ_ne_zero _))))))

lemma band_aux : Band (FPlace.q (K := K)) where
  two_le v := v.one_lt_q
  thin := by
    refine ⟨Module.finrank ℚ K, fun n s hs => ?_⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    rw [← Fintype.card_coe]
    apply le_trans _ (FPlace.card_fiber_le K (i.1.below ℚ))
    refine Fintype.card_le_of_injective (fun j => ⟨j.val.1,
      below_eq ((hs _ j.prop).trans (hs _ hi).symm)⟩) ?_
    rintro ⟨⟨v,j⟩,hj⟩ ⟨⟨w,k⟩,hk⟩ e
    have : v = w := congrArg Subtype.val e
    subst w
    have : j = k := Nat.succ.inj ((Nat.pow_right_inj v.one_lt_q).mp
      ((hs _ hj).trans (hs _ hk).symm))
    subst k
    rfl

lemma q_comp :
    q = (FPlace.q (K := K)) ∘ FPlace.equivPrime.symm := by
  ext v
  simp [← q_eq]

end

lemma band (K : Type) [Field K] [NumberField K] : Band (q (K := K)) := by
  let := Places.canonical K
  rw [q_comp]
  exact band_aux.reindex _

lemma log_q_nonneg [Places K] (v : FPlace K) :
    0 ≤ Real.log v.q := Real.log_nonneg (by exact_mod_cast v.one_lt_q.le)

lemma log_q_fiber [Places K] (u : FPlace ℚ) (s : Finset (FPlace K))
    (hs : ∀ v ∈ s, v.below ℚ = u) :
    ∑ v ∈ s, Real.log v.q ≤ Module.finrank ℚ K * Real.log u.q := by
  let e : {v : FPlace K // v.below ℚ = u} ↪ FPlace K := Function.Embedding.subtype _
  have hs' : s ⊆ Finset.univ.map e := fun v hv =>
    Finset.mem_map.mpr ⟨⟨v,hs _ hv⟩,Finset.mem_univ _,rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => log_q_nonneg _)).trans ?_
  rw [Finset.sum_map, ← u.sum_ramification_inertia K, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  rintro ⟨v,hv⟩ -
  change Real.log v.q ≤ _
  rw [v.q_eq_pow ℚ, hv, Nat.cast_pow, Real.log_pow]
  apply mul_le_mul_of_nonneg_right _ (log_q_nonneg _)
  exact_mod_cast Nat.le_mul_of_pos_left _ (v.ramificationIdx_pos ℚ)

lemma chebyshev_aux [Places K] {x : ℝ} (hx : 1 ≤ x) (s : Finset (FPlace K))
    (hs : ∀ v ∈ s, (v.q : ℝ) ≤ x) :
    ∑ v ∈ s, Real.log v.q ≤ Module.finrank ℚ K * Real.log 4 * x := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Chebyshev.theta_le_log4_mul_x (by linarith : 0 ≤ x)) (by positivity))
  have hp (v) (hv : v ∈ s) : v.p.val ∈ ⌊x⌋₊.primesLE := by
    have he := v.q_below_le ℚ
    rw [v.below_rat] at he
    exact Nat.mem_primesLE.mpr ⟨he.trans (Nat.le_floor (hs _ hv)), v.p.prop⟩
  rw [← Finset.sum_fiberwise_of_maps_to hp, Chebyshev.theta_eq_sum_primesLE, Finset.mul_sum]
  refine Finset.sum_le_sum fun p h => log_q_fiber
    (ratPlace ⟨p,(Nat.mem_primesLE.mp h).2⟩) _ (fun v hv => ?_)
  rw [v.below_rat]
  exact congrArg ratPlace (Subtype.ext (Finset.mem_filter.mp hv).2)

lemma chebyshev (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ s : Finset (FinitePrime K),
      (∀ v ∈ s, (q v : ℝ) ≤ x) → ∑ v ∈ s, Real.log (q v) ≤ C * x := by
  let := Places.canonical K
  rw [q_comp]
  refine ⟨Module.finrank ℚ K * Real.log 4, fun x hx s hs => ?_⟩
  have := chebyshev_aux hx (s.map FPlace.equivPrime.symm.toEmbedding)
    (by simpa only [Finset.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] using! hs)
  rw [Finset.sum_map] at this
  exact this

/-! ## Absolute convergence -/

section
variable {q : ι → ℕ} {t : ι → ℕ → ℂ}

lemma summable_size (h : Band q) {σ : ℝ} (hs : 1 < σ) :
    Summable (fun i => (size q i : ℝ) ^ (-σ)) := by
  have u := Real.summable_nat_rpow.mpr (neg_lt_neg hs)
  obtain ⟨d,hd⟩ := h.thin
  refine summable_of_sum_le (c := (d : ℝ) * ∑' n : ℕ, (n : ℝ)^(-σ))
    (fun i => Real.rpow_nonneg (by positivity) _) (fun s => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (u.sum_le_tsum (s.image (size q)) (fun _ _ => by positivity)) (by positivity))
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := size q)
    (t := s.image (size q)) (fun _ => Finset.mem_image_of_mem _)]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (n : ℝ)^(-σ))
    (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact hd n _ (fun _ hi => (Finset.mem_filter.mp hi).2)

lemma summable_q (h : Band q) {σ : ℝ} (hs : 1 < σ) :
    Summable (fun v => (q v : ℝ) ^ (-σ)) := by
  simpa [Function.comp_def, size] using (summable_size h hs).comp_injective
    (i := fun v => (v,0)) (fun _ _ he => congrArg Prod.fst he)

lemma summable_amp (h : Carrier q t) {σ : ℝ} (hs : 1/2 < σ) :
    Summable (fun i => ‖amp q t i‖ * Real.exp (-σ * time q i)) := by
  obtain ⟨C,hC⟩ := h.weil
  refine ((summable_size h.toBand (by linarith : 1 < 1/2 + σ)).mul_left C).of_nonneg_of_le
    (fun _ => by positivity) (fun i => ?_)
  have hn : (0:ℝ) < size q i := by exact_mod_cast h.size_pos i
  have hu : ‖amp q t i‖ ≤ C * Real.sqrt (size q i) / size q i := by
    rw [amp,norm_div,norm_div,norm_neg,Complex.norm_natCast]
    gcongr
    apply le_trans _ (hC i)
    apply div_le_self (by positivity)
    rw [← Nat.cast_add_one,Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos _
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
  rw [← h.exp_time i, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos (by positivity), Real.log_exp,
    mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]
  exact le_of_eq (by congr 2; ring)

lemma summable_atom (h : Carrier q t) {σ : ℝ} (hs : 1/2 < σ) :
    Summable (fun i => ‖atom q t i‖ * Real.exp (-σ * time q i)) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hs
  refine ((summable_amp h hr).div_const (σ-r)).of_nonneg_of_le
    (fun _ => by positivity) (fun i => ?_)
  rw [le_div_iff₀ (sub_pos.mpr hr'), atom_eq, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (h.time_pos i).le]
  calc
    _ = ‖amp q t i‖ * (Real.exp (-σ * time q i) * ((σ-r) * time q i)) := by ring
    _ ≤ ‖amp q t i‖ * (Real.exp (-σ * time q i) * Real.exp ((σ-r) * time q i)) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
           ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity))
           (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end

/-! ## Logarithm of an Euler factor -/

lemma local_expansion (P : Polynomial ℂ) (m : ℕ) (x : ℂ)
    (h : ∀ a ∈ reciprocalRoots P, ‖a^m * x‖ < 1) :
    ∃ u : ℂ,
      HasSum (fun j : ℕ => -jet P (m * (j+1)) * x^(j+1) / (j+1 : ℂ)) u ∧
      Complex.exp u = ((reciprocalRoots P).map (fun a => 1 - a^m*x)).prod := by
  unfold jet
  generalize reciprocalRoots P = s at *
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @cons a s ih =>
    obtain ⟨u,hu,heu⟩ := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    have ha := h a (Multiset.mem_cons_self _ _)
    have hl : HasSum (fun j : ℕ => -(a^(m * (j+1))) * x^(j+1) / (j+1 : ℂ))
        (Complex.log (1-a^m*x)) := by
      simpa [pow_mul,mul_pow, neg_div] using
        ((hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log ha)).neg
    refine ⟨Complex.log (1-a^m*x) + u,?_,?_⟩
    · simpa only [Multiset.map_cons,Multiset.sum_cons,neg_add,add_mul,add_div]
        using hl.add hu
    · have ne : 1 - a^m*x ≠ 0 :=
        sub_ne_zero.mpr (fun h => by rw [← h,norm_one] at ha; exact lt_irrefl _ ha)
      rw [Complex.exp_add,Complex.exp_log ne,heu,Multiset.map_cons,Multiset.prod_cons]

lemma centered_cpow (v : FinitePrime K) (z : ℂ) (j : ℕ) :
    ((q v : ℂ)^(-(1+z)))^(j+1) =
      Complex.exp (-z * time q (v,j)) / size q (v,j) := by
  have h : Complex.exp (time q (v,j)) = (size q (v,j) : ℂ) := by
    rw [← Complex.ofReal_exp,(band K).exp_time,Complex.ofReal_natCast]
  rw [← h, Complex.cpow_def_of_ne_zero
    (by exact_mod_cast ((band K).q_pos v).ne'), ← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1
  rw [time_eq]
  simp only [Complex.ofReal_mul,Complex.ofReal_log (by positivity : (0:ℝ) ≤ q v)]
  push_cast
  ring

variable {D : EulerProduct K}

lemma played_factor (v : FinitePrime K) {d : ℕ} (h : WellTuned (D v) (q v) d)
    {z : ℂ} (hz : 1/2 < z.re) :
    ∃ u : ℂ, HasSum (fun j =>
      amp q (tones D) (v,j) * Complex.exp (-z * time q (v,j))) u ∧
      Complex.exp (-u) = D.factor v (1+z) := by
  obtain ⟨u,hu,eu⟩ := local_expansion (D v) 1 ((q v : ℂ)^(-(1+z))) (by
    intro a ha
    rw [pow_one, norm_mul, Complex.norm_natCast_cpow_of_pos ((band K).q_pos v)]
    refine (mul_le_mul_of_nonneg_right (h.norm_le a ha) (by positivity)).trans_lt ?_
    have hq : (1:ℝ) < q v := by exact_mod_cast (band K).two_le v
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by simp; linarith))
  refine ⟨u, ?_, ?_⟩
  · convert hu using 1
    funext j
    rw [amp, tones, one_mul, centered_cpow]
    ring
  · simp only [Complex.exp_neg, eu, pow_one, EulerProduct.factor, eval_reciprocalRoots h.coeff]

lemma played {d : ℕ} (h : ∀ v, WellTuned (D v) (q v) d) : Played D := by
  intro z hz
  have hs : Summable (fun i => amp q (tones D) i * Complex.exp (-z * time q i)) :=
    .of_norm (by simpa [Complex.norm_exp] using summable_amp ((band K).carrier h) hz)
  choose u hu eu using fun v => played_factor v (h v) hz
  have he := (hs.hasSum.prod_fiberwise hu).neg.cexp.tprod_eq
  simp only [Function.comp_def,eu] at he
  exact ⟨_,hs.hasSum,he.symm⟩

lemma derivative (h : Played D) (hc : Carrier q (tones D))
    (z : ℂ) (hz : 1/2 < z.re) :
    HasSum (fun i => atom q (tones D) i * Complex.exp (-z * time q i))
      (logDeriv (fun w => D.L (1+w)) z) := by
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hz
  let f i w := -(amp q (tones D) i * Complex.exp (-w * time q i))
  let g i w := atom q (tones D) i * Complex.exp (-w * time q i)
  have hs : Summable (fun i => g i z) :=
    .of_norm (by simpa [g, Complex.norm_exp] using summable_atom hc hz)
  have hd : HasDerivAt (fun w => ∑' i, f i w) (∑' i, g i z) z := by
    refine hasDerivAt_tsum_of_isPreconnected (summable_atom hc hσ)
      (isOpen_lt continuous_const Complex.continuous_re)
      (convex_halfSpace_re_gt σ).isPreconnected ?_ ?_ (y₀ := z) hσ' ?_ hσ'
    · intro i w _
      convert! (((hasDerivAt_id' w).neg.mul_const
        (time q i : ℂ)).cexp.const_mul (amp q (tones D) i)).neg using 1
      dsimp only [g, Pi.neg_apply]
      rw [atom_eq]
      ring
    · intro i w (hw : σ < w.re)
      dsimp only [g]
      rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero,Complex.neg_re]
      have := (hc.time_pos i).le
      gcongr
    · exact (h z hz).choose_spec.1.summable.neg
  have he : (fun w => D.L (1+w)) =ᶠ[𝓝 z] (fun w => Complex.exp (∑' i, f i w)) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds hz)] with w hw
    obtain ⟨u,hu,eu⟩ := h w hw
    rw [← eu,hu.neg.tsum_eq]
  rw [logDeriv_apply, (hd.cexp.congr_of_eventuallyEq he).deriv,
    show D.L (1+z) = _ from he.self_of_nhds, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  exact hs.hasSum

/-! ## Transform bounds and uniqueness -/

lemma marks_unique {m m' : ℂ → ℝ} (h : Marks D m) (h' : Marks D m') :
    m = m' := by
  obtain ⟨Q,hq,eq,u⟩ := h
  obtain ⟨R,hr,er,v⟩ := h'
  have hg : meromorphicOrderAt (Q-R) 1 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [Complex.continuous_re.continuousWithinAt.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)/2 < (1:ℂ).re))] with z hz
    exact sub_eq_zero.mpr ((eq hz).trans (er hz).symm)
  funext z
  have hz : meromorphicOrderAt (Q-R) z = ⊤ := by
    by_contra hf
    exact (hq.sub hr).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ _) (mem_univ _) hf hg
  apply Complex.ofReal_injective
  refine tendsto_nhds_unique_of_eventuallyEq (u z) (v z) ?_
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz] with w (hw : Q w - R w = 0)
  rw [sub_eq_zero.mp hw]

lemma lap_rapid {φ : ℝ → ℂ} (sm : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (B : ℝ) (n : ℕ) : ∃ C : ℝ,
    ∀ z : ℂ, |z.re| ≤ B → ‖lap φ z‖ ≤ C / (1 + ‖z‖)^n := by
  have h : P1.HasDecay (B+1) (fun _ : Unit => φ) :=
    .of_compact (Set.finite_range _) (fun _ => sm) (fun _ => hc)
  refine ⟨_, fun z hz => (le_div_iff₀' (by positivity)).mpr
    (le_trans ?_ (h.laplace_rapid (by linarith : B < B+1) hz n ()))⟩
  change _ ≤ _ * ‖lap φ z‖
  gcongr
  norm_num

variable {q : ι → ℕ} {t : ι → ℕ → ℂ} {m : ℂ → ℝ}

lemma pulse (h : Radio q t m) : Pulse q t m := by
  intro φ sm hc hs
  refine h.play φ sm.continuous hc hs ?_
  obtain ⟨C,hC⟩ := lap_rapid sm hc 1 6
  refine ⟨C,fun y => ?_⟩
  specialize hC (1+Complex.I*y) (by simp)
  rw [le_div_iff₀' (by positivity)] at hC ⊢
  apply le_trans _ hC
  gcongr
  simpa using Complex.abs_im_le_norm (1+Complex.I*y)

end Studio

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
