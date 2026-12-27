module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Shape
import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Lattice sums

The sinc weights and their squares sum to constants on each translate,
by Poisson summation (no Fourier contribution at nonzero integers).
Use the box-tail estimate with arbitrarily wide veil to see Fourier
vanishing.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment

open Filter MeasureTheory Asymptotics Topology
open scoped FourierTransform
open Real Fan Box

private lemma silence {J : ℝ → ℂ} (h : Click 1 J) {z : ℂ} (hz : z.re = 0)
    (hp : 1/2 ≤ ‖z‖) : forth J z = 0 := by
  let r (n : ℕ) := 128 * (n : ℝ)
  have rp : ∀ᶠ n in atTop, 0 < r n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold r; positivity
  have lim : Tendsto (fun n => forth (pulse 1 (r n) J) z) atTop (𝓝 (forth J z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖J x‖)
      (.of_forall (fun n => ((by fun_prop : Continuous (fun x : ℝ => Complex.exp (z*x))).mul
        h.cont).aestronglyMeasurable)) ?_ h.integrable.norm (ae_of_all _ fun x => ?_)
    · filter_upwards [rp] with n hn
      exact ae_of_all _ fun x => by
        simp [Complex.norm_exp,hz,pulse]
        exact mul_le_of_le_one_left (norm_nonneg _) (veil_le hn x)
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [rp, (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|))]
        with n hn hx
      rw [pulse,veil_one hn (show |x| ≤ _ by unfold r; linarith [abs_nonneg x]), one_mul]
  let c := 1/(16*‖z‖)
  have c0 : 0 ≤ c := by unfold c; positivity
  have c1 : c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have dec : Tendsto (fun n => 2 * (r n * c^n)) atTop (𝓝 0) := by
    simpa [r,mul_assoc] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 c0 c1).const_mul 128).const_mul 2
  refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto lim.norm dec ?_)
  filter_upwards [rp,eventually_ge_atTop 1] with n hn hn'
  have e : layers 1 (r n) = n := by
    rw [layers, one_mul, show r n /128 = (n:ℝ) by unfold r; ring,
      Nat.floor_natCast, max_eq_right hn']
  simpa [c,hz,e] using h.tail zero_lt_one hn (by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn'
    unfold r; linarith) z hp

private lemma vanish {J : ℝ → ℂ} (h : Click 1 J) {m : ℤ} (hm : m ≠ 0) :
    𝓕 J (m:ℝ) = 0 := by
  let r := -2*π*m
  rw [Real.fourier_eq', ← silence h (z := r*Complex.I) (by simp) (by
    have : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
    simp [r,abs_of_pos pi_pos]; nlinarith [two_le_pi])]
  unfold forth
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp [r]
    simp [mul_assoc,mul_comm,mul_left_comm])

public lemma phi_le (x : ℝ) : phi x ≤ 1 :=
  (le_abs_self _).trans (by rw [phi,abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _))

public lemma phi_decay {k : ℕ} (hk : k ≤ 24) {x : ℝ} (hx : x ≠ 0) :
    phi x ≤ (1000 / |x|) ^ k := by
  refine (le_abs_self _).trans ?_
  rw [phi,abs_pow]
  refine (pow_le_pow_of_le_one (abs_nonneg _) (abs_sinc_le_one _) hk).trans
    (pow_le_pow_left₀ (abs_nonneg _) ?_ k)
  simpa [abs_div] using sinc_abs_le (div_ne_zero hx (by norm_num : (1000:ℝ) ≠ 0))

private lemma lattice {j : ℝ → ℝ} (h : Click 1 (fun x => j x))
    (hn : ∀ x, 0 ≤ j x) (hp : ∀ x, j x ≤ phi x) (ho : j 0 = 1) (x : ℝ) :
    HasSum (fun m : ℤ => j (x-m)) (∫ t, j t) := by
  have hc := h.enhance.choose_spec.smooth.continuous
  have hi := integral_pos_of_integrable_nonneg_nonzero (f := j)
    (Complex.continuous_re.comp hc) h.integrable.re hn (by rw [ho]; norm_num)
  have hb : (fun x => (j x : ℂ)) =O[cocompact ℝ] (fun x => |x| ^ (-(2:ℝ))) := by
    refine isBigO_iff.mpr ⟨1000^2,?_⟩
    filter_upwards [isCompact_singleton (x := (0:ℝ)) |>.compl_mem_cocompact] with y hy
    rw [Complex.norm_real, norm_eq_abs, abs_of_nonneg (hn y), norm_eq_abs,
      abs_of_nonneg (by positivity), rpow_neg (abs_nonneg _), rpow_two, ← div_eq_mul_inv, ← div_pow]
    exact (hp y).trans (phi_decay (by decide) hy)
  have e : ∑' m : ℤ, j (x+m) = ∫ t, j t := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum,
      tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two hb
        (summable_of_ne_finset_zero (s := {0}) (fun m hm => vanish h (by simpa using hm))),
      tsum_eq_single 0 (fun m hm => by rw [vanish h hm]; simp)]
    simp [integral_complex_ofReal, Real.fourier_eq']
  have hs : Summable (fun m : ℤ => j (x+m)) := by
    by_contra nh
    rw [tsum_eq_zero_of_not_summable nh] at e
    exact hi.ne e
  rw [← e]
  simpa [Function.comp_def, sub_eq_add_neg] using (Equiv.neg ℤ).hasSum_iff.mpr hs.hasSum

private lemma click : Click 1 (fun x => phi x) := by
  convert tone_click zero_lt_one using 1
  ext x
  simp [tone,phi]

public lemma poisson (x : ℝ) : HasSum (fun m : ℤ => phi (x-m)) P :=
  lattice click phi_nonneg (fun _ => le_rfl) (by simp [phi]) x

public lemma sq_le_phi (x : ℝ) : phi x ^ 2 ≤ phi x :=
  by rw [sq]; exact mul_le_of_le_one_right (phi_nonneg x) (phi_le x)

public lemma poisson_sq (x : ℝ) : HasSum (fun m : ℤ => phi (x-m)^2) Q := by
  let j (x : ℝ) := phi x ^ 2
  refine lattice (j := j) ?_ (fun _ => sq_nonneg _) sq_le_phi (by simp [j,phi]) x
  have he : ∃ H, Enhance (1/8) 2 (fun x => j x) H := by
    have e : (fun x => (j x : ℂ)) = fun x => (sinc (1/1000 * (x-0)) : ℂ) ^ 48 := by
      funext x; simp [j,phi, ← pow_mul, div_eq_inv_mul]
    rw [e]
    exact ⟨_, ((enhance ..).iterate 48).mono (by norm_num) (by norm_num)⟩
  have hl (t : ℝ) : ‖(j t : ℂ)‖ ≤ ‖(phi t : ℂ)‖ := by
    simpa [j,abs_of_nonneg (phi_nonneg t)] using sq_le_phi t
  have hi := click.integrable.mono he.choose_spec.smooth.continuous.aestronglyMeasurable
    (ae_of_all _ hl)
  exact ⟨he, hi, (integral_mono hi.norm click.integrable.norm hl).trans click.integral⟩

public lemma Q_le_P : Q ≤ P :=
  hasSum_le (fun _ => sq_le_phi _) (poisson_sq 0) (poisson 0)

public lemma one_le_Q : 1 ≤ Q := by
  simpa [phi] using le_hasSum (poisson_sq 0) 0 (fun _ _ => sq_nonneg _)

public lemma one_le_P : 1 ≤ P := one_le_Q.trans Q_le_P

public lemma P_pos : 0 < P := zero_lt_one.trans_le one_le_P

/-! ### Counting a diagonal -/

open Finset

private def count (n : ℕ) (m : ℤ) := max ((n:ℝ) - |(m:ℝ)|) 0

private lemma diagonal (n : ℕ) (f : ℤ → ℝ) :
    HasSum (fun m => count n m * f m)
      (∑ i : Fin n, ∑ j : Fin n, f ((i.val : ℤ) - j.val)) := by
  let k (p : Fin n × Fin n) : ℤ := (p.1.val : ℤ) - p.2.val
  rw [← Fintype.sum_prod_type' _]
  refine (hasSum_sum (fun p _ => hasSum_ite_eq' (k p) (f (k p)))).congr_fun fun m => ?_
  rw [← sum_filter, sum_congr rfl (fun p hp => congrArg f (mem_filter.mp hp).2), sum_const,
    nsmul_eq_mul]
  have c : #{p | k p = m} = n - m.natAbs := by
    rw [← card_range (n - m.natAbs)]
    refine card_bij (fun p _ => min p.1.val p.2.val) ?_ ?_ ?_
    · rintro ⟨i,j⟩; simp [k]; omega
    · rintro ⟨i,j⟩ h ⟨i',j'⟩ h'
      simp [k] at h h' ⊢
      omega
    · intro b hb
      rw [mem_range] at hb
      refine ⟨(⟨b + m.toNat,by omega⟩, ⟨b + (-m).toNat,by omega⟩), ?_⟩
      simp [k]; omega
  rw [c]
  unfold count
  have : (m.natAbs : ℝ) = |(m:ℝ)| := by simp
  rw [← this]; congr 1
  exact_mod_cast (show max ((n:ℤ) - m.natAbs) 0 = ((n - m.natAbs:ℕ):ℤ) by omega)

public lemma tri_nonneg (x : ℝ) : 0 ≤ tri x := le_max_right _ _
public lemma tri_le (x : ℝ) : tri x ≤ 1 := max_le (sub_le_self _ (abs_nonneg _)) zero_le_one

private def square (R v : ℝ) := if |v| ≤ 1 / √R then phi (R*v)^2 else 0

namespace Scale
variable {R L : ℝ} (h : Scale R L)
include h

public lemma large : 1 ≤ R := by linarith [h.two]

public lemma rs : 1 ≤ √R := one_le_sqrt.mpr h.large

public lemma price_tail {v : ℝ} (hv : 1 / √R ≤ |v|) {k : ℕ} (hk : k ≤ 24) :
    phi (R*v) ≤ (1000 / √R)^k := by
  have hr := h.Rpos
  have he : √R ≤ |R*v| := by
    rw [abs_mul, abs_of_pos hr]
    calc
      _ = R * (1/√R) := by field_simp; rw [sq_sqrt hr.le]
      _ ≤ _ := by gcongr
  exact (phi_decay hk (abs_pos.mp ((sqrt_pos.mpr hr).trans_le he))).trans (by gcongr)

private lemma approx (x : ℝ) (m : ℤ) :
    |count (d R L) m * square R (x - m / R) -
      d R L * tri (x/L) * phi (R*x-m)^2| ≤
    (10^13 * d R L / √R) * phi (R*x-m) := by
  have hr := h.Rpos
  have hl := h.Lpos
  have hd : 0 < (d R L:ℝ) := h.dpos
  have e : R*(x-m/R) = R*x-m := by field_simp
  unfold square
  rw [e]
  have pp := phi_nonneg (R*x-m)
  have tp := tri_nonneg (x/L)
  have dt : |d R L - R*L| ≤ (1:ℝ) :=
    abs_le.mpr ⟨by unfold d; linarith [Nat.lt_floor_add_one (R*L)], by linarith [h.d_le]⟩
  split_ifs with hm
  · rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (phi (R*x-m)))]
    gcongr
    · refine (abs_sub_le _ (R*L*tri (x/L)) _).trans ?_
      calc
        _ ≤ (1+√R)+1 := by
          apply add_le_add
          · rw [show R*L*tri (x/L) = max (R*L - |R*x|) 0 by
                rw [tri, mul_max_of_nonneg _ _ (mul_pos hr hl).le, mul_zero, mul_sub, mul_one,
                  abs_div, abs_of_pos hl, abs_mul, abs_of_pos hr]
                field_simp]
            refine (abs_max_sub_max_le_max ..).trans (max_le ?_ (by simp; positivity))
            rw [sub_sub_sub_comm]
            refine (abs_sub ..).trans (add_le_add dt ((abs_abs_sub_abs_le ..).trans ?_))
            rw [abs_sub_comm, ← e, abs_mul, abs_of_pos hr]
            exact (mul_le_mul_of_nonneg_left hm hr.le).trans_eq (by
              field_simp; rw [sq_sqrt hr.le])
          · rw [← sub_mul,abs_mul,abs_of_nonneg tp,abs_sub_comm]
            exact (mul_le_of_le_one_right (abs_nonneg _) (tri_le _)).trans dt
        _ ≤ _ := by
          apply (le_div_iff₀ (by positivity)).mpr
          nlinarith [h.le_d, h.len, h.rs, sq_sqrt hr.le]
    · exact sq_le_phi _
  · rw [mul_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity),sq,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ pp
    have := h.price_tail (k := 1) (not_le.mp hm).le (by decide)
    rw [e,pow_one] at this
    rw [mul_comm _ (d R L : ℝ), mul_div_assoc]
    refine mul_le_mul (mul_le_of_le_one_right hd.le (tri_le _)) (this.trans ?_) pp hd.le
    gcongr; norm_num

end Scale

@[expose] public def gap (R L t : ℝ) (n : ℕ) (i j : Fin (d R L)) : ℝ :=
  log n - (t + u R L i - u R L j)

private def weight (R L t : ℝ) (n : ℕ) :=
  ∑ i : Fin (d R L), ∑ j : Fin (d R L), square R (gap R L t n i j)

namespace Scale
variable {R L : ℝ} (h : Scale R L)
include h

private lemma by_diag (t : ℝ) (n : ℕ) :
    |weight R L t n - d R L * (Q * tri ((log n - t)/L))| ≤ d R L * (fee / √R) := by
  let x := log n - t
  have hs := diagonal (d R L) (fun m => square R (x-m/R))
  simp_rw [show ∀ (i j : Fin (d R L)), x - (((i.val:ℤ)-j.val:ℤ):ℝ)/R = gap R L t n i j by
    intros; unfold x gap u; push_cast; ring] at hs
  have ht := hs.sub ((poisson_sq (R*x)).mul_left (d R L * tri (x/L)))
  have hu := (poisson (R*x)).mul_left (10^13 * d R L / √R)
  rw [show d R L * (fee / √R) = (10^13 * d R L / √R) * P by unfold fee; ring,
    mul_comm Q, ← mul_assoc]
  exact abs_le.mpr ⟨hasSum_le (fun m => (abs_le.mp (h.approx x m)).1) hu.neg ht,
    hasSum_le (fun m => (abs_le.mp (h.approx x m)).2) ht hu⟩

variable {F : ℝ → ℂ} {lo hi C : ℝ}

public lemma lower (hf : Envelope R lo hi C F) (t : ℝ) (n : ℕ) :
    d R L * lo ^ 2 * (Q * tri ((log n - t) / L) - fee / √R) ≤ hs (B R L t F n) := by
  rw [mul_comm _ (lo ^ 2), mul_assoc,mul_sub (d R L:ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_left (c := weight R L t n)
    (by linarith [(abs_le.mp (h.by_diag t n)).1]) (sq_nonneg lo)) ?_
  simp only [weight, hs, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let v := gap R L t n i j
  change _ * square R v ≤ ‖trim R F v‖ ^ 2
  unfold square trim
  split_ifs with hv
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hf.lo_nonneg (phi_nonneg _)) (hf.below v hv) _
  · simp

public lemma upper (hf : Envelope R lo hi C F) (t : ℝ) (n : ℕ) :
    hs (B R L t F n) ≤ d R L * hi ^ 2 * (Q * tri ((log n - t) / L) + fee / √R) := by
  rw [mul_comm _ (hi ^ 2), mul_assoc,mul_add (d R L:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b := weight R L t n)
    (by linarith [(abs_le.mp (h.by_diag t n)).2]) (sq_nonneg hi))
  simp only [weight, hs, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let v := gap R L t n i j
  change ‖trim R F v‖ ^ 2 ≤ _ * square R v
  unfold square trim
  split_ifs with hv
  · rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hf.above v hv) _
  · simp

end Scale

@[expose] public def wave (R L t : ℝ) (n : ℕ) (i j : Fin (d R L)) :=
  phi (R * gap R L t n i j)

namespace Scale
variable {R L : ℝ} (h : Scale R L)

private lemma partial_sum {f : Fin (d R L) → ℝ} (x : ℝ) {e : Fin (d R L) → ℤ}
    (he : Function.Injective e) (eq : ∀ i, f i = phi (x - e i)) : ∑ i, f i ≤ P := by
  rw [← (poisson x).tsum_eq, ← (hasSum_fintype f).tsum_eq]
  exact Summable.tsum_le_tsum_of_inj e he (fun _ _ => phi_nonneg _) (fun i => (eq i).le)
    (hasSum_fintype f).summable (poisson x).summable

include h

public lemma row (t : ℝ) (n) (i) : ∑ j, wave R L t n i j ≤ P := by
  refine partial_sum (R*(log n - t - u R L i)) (e := fun j => -(j.val:ℤ))
    (by intro x y; simp; omega) (fun j => ?_)
  unfold wave gap u
  push_cast
  congr 1
  have := h.Rpos
  field_simp; ring

public lemma col (t : ℝ) (n) (j) : ∑ i, wave R L t n i j ≤ P := by
  refine partial_sum (R*(log n - t + u R L j)) (e := fun i => i.val)
    (by intro x y; simp; omega) (fun i => ?_)
  unfold wave gap u
  push_cast
  congr 1
  have := h.Rpos
  field_simp; ring

end Scale

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment
