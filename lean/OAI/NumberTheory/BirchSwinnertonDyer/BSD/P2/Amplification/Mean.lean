module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Return
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Mult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Cesaro


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification

open Profile Filter
open scoped Topology

variable {F : Level} {P : Set Nat.Primes} {E : Profile → ℝ}
variable {p q r : Profile}

open P1 Common
open scoped Matrix.Norms.Frobenius

def av (f : ℝ → ℝ) (b : ℝ) : ℝ := (∫ t in b..2*b, f t) / b

structure HasAv (f : ℝ → ℝ) (c : ℝ) : Prop where
  cont : Continuous f
  tendsto : Tendsto (av f) atTop (𝓝 c)

namespace HasAv

variable {ι : Type*}

variable {f g : ℝ → ℝ} {c : ℝ}

lemma sum {f : ι → ℝ → ℝ} {m : ι → ℝ} (s : Finset ι) (h : ∀ i, HasAv (f i) (m i)) :
    HasAv (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, m i) := by
  refine ⟨continuous_finsetSum _ (fun i _ ↦ (h i).cont), ?_⟩
  apply (tendsto_finsetSum s (fun i _ ↦ (h i).tendsto)).congr'
  refine Eventually.of_forall fun b ↦ ?_
  unfold av
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (h i).cont.intervalIntegrable ..),
    Finset.sum_div]

lemma cmul (h : HasAv f c) (d : ℝ) : HasAv (fun t ↦ d * f t) (d * c) := by
  refine ⟨continuous_const.mul h.cont, (h.tendsto.const_mul d).congr' ?_⟩
  refine Eventually.of_forall fun b ↦ ?_
  simp [av, intervalIntegral.integral_const_mul, mul_div_assoc]

lemma zero : HasAv (fun _ ↦ 0) 0 := by
  refine ⟨continuous_const, ?_⟩
  unfold av
  simp

lemma frequently_lt (h : HasAv f c) {d} (hd : c < d) :
    ∃ᶠ t in atTop, f t < d := by
  intro hh
  obtain ⟨B,hB⟩ := eventually_atTop.mp hh
  obtain ⟨b,hb,ha,hab⟩ := ((eventually_gt_atTop 0).and
    ((h.tendsto.eventually_lt_const hd).and (eventually_ge_atTop B))).exists
  have hi := intervalIntegral.integral_mono_on (show b ≤ 2*b by linarith)
    intervalIntegrable_const (h.cont.intervalIntegrable _ _ (μ := MeasureTheory.volume))
    (fun t ht ↦ le_of_not_gt (hB t (hab.trans ht.1)))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith [(div_lt_iff₀ hb).mp ha]

lemma dist_av {ε b : ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t, dist (f t) (g t) ≤ ε) (hb : 0 < b) :
    dist (av f b) (av g b) ≤ ε := by
  simp only [dist_eq_norm_sub] at he ⊢
  rw [av, av, ← sub_div, ← intervalIntegral.integral_sub
    (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),
    norm_div, Real.norm_of_nonneg hb.le, div_le_iff₀ hb]
  simpa [two_mul, abs_of_pos hb] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := b) (b := 2*b) (fun t _ ↦ he t)

lemma tsum {f : ι → ℝ → ℝ} {m u : ι → ℝ} (h : ∀ i, HasAv (f i) (m i))
    (hm : Summable m) (hu : Summable u) (hfu : ∀ i t, ‖f i t‖ ≤ u i) :
    HasAv (fun t ↦ ∑' i, f i t) (∑' i, m i) := by
  have hc := continuous_tsum (fun i ↦ (h i).cont) hu hfu
  refine ⟨hc,Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨s,hs,hs'⟩ := ((Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_tsum hu hfu) _ h3).and
      (Metric.tendsto_nhds.mp hm.hasSum _ h3)).exists
  filter_upwards [eventually_gt_atTop 0, Metric.tendsto_nhds.mp (sum s h).tendsto _ h3]
    with b hb ht
  have ha := dist_av hc (sum s h).cont (fun t ↦ (hs t).le) hb
  refine (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add_of_le_of_lt ha ht) hs').trans_eq ?_)
  ring

open scoped ComplexConjugate
open Complex (I)

lemma exp_tendsto (w : ℝ) :
    Tendsto (fun b : ℝ ↦ b⁻¹ • ∫ t : ℝ in b..2*b, Complex.exp (I*w*t))
      atTop (𝓝 (if w = 0 then 1 else 0)) := by
  let g (t : ℝ) := Complex.exp (I*w*t)
  have hc : Continuous g := by unfold g; fun_prop
  have h := tendsto_avg_exp w
  have ht : Tendsto (fun b : ℝ ↦ 2*b) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hd := ((h.comp ht).const_smul (2:ℝ)).sub h
  rw [two_smul ℝ, add_sub_cancel_right] at hd
  apply hd.congr'
  refine Eventually.of_forall fun b ↦ ?_
  dsimp only [Function.comp_apply]
  rw [smul_smul, mul_inv, mul_inv_cancel_left₀ (by norm_num), ← smul_sub,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b (2*b)),
    add_sub_cancel_left]

lemma exp (w : ℝ) (c : ℂ) :
    HasAv (fun t ↦ (Complex.exp (I*w*t) * c).re) (if w = 0 then c.re else 0) := by
  refine ⟨by fun_prop, ?_⟩
  let L := Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip c)
  rw [show (if w = 0 then c.re else 0) = L (if w = 0 then 1 else 0) by
    split <;> simp [L]]
  apply ((L.continuous.tendsto _).comp (exp_tendsto w)).congr'
  refine Eventually.of_forall fun b ↦ ?_
  have hc : Continuous (fun t : ℝ ↦ Complex.exp (I*w*t)) := by fun_prop
  rw [Function.comp_apply, map_smul, ← L.intervalIntegral_comp_comm
    (hc.intervalIntegrable b (2*b)), smul_eq_mul, ← div_eq_inv_mul]
  rfl

variable [Fintype ι] {w : ι → ℝ}

lemma sq (hw : Function.Injective w) (z : ι → ℂ) :
    HasAv (fun t ↦ ‖∑ i, (Circle.exp (w i*t) : ℂ) * z i‖^2) (∑ i, ‖z i‖^2) := by
  classical
  have hs (x : ℂ) : ‖x‖^2 = (x * conj x).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  convert sum Finset.univ (fun i ↦ sum Finset.univ (fun j ↦
    exp (w i - w j) (z i * conj (z j)))) using 1
  · ext t
    rw [hs,map_sum,Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Circle.coe_exp,Circle.coe_exp,map_mul, ← Complex.exp_conj, mul_mul_mul_comm,
      ← Complex.exp_add]
    push_cast
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  · simp [sub_eq_zero, hw.eq_iff, hs]

lemma frobenius {m n : Type*} [Fintype m] [Fintype n] (hw : Function.Injective w)
    (z : ι → Matrix m n ℂ) :
    HasAv (fun t ↦ ‖∑ i, (Circle.exp (w i*t) : ℂ) • z i‖^2) (∑ i, ‖z i‖^2) := by
  have hs (x : Matrix m n ℂ) : ‖x‖^2 = ∑ i, ∑ j, ‖x i j‖^2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    norm_cast
  simp only [hs, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine sum _ (fun i ↦ ?_)
  rw [Finset.sum_comm]
  exact sum _ (fun j ↦ sq hw _)

end HasAv

variable {ι : Type*} [Fintype ι]

/-- No central transform when the multiplicity is nonzero. -/
def Centered (F : Level) (f : ι → Profile) : Prop :=
  ∀ r : Irr F.G, mult r 0 ≠ 0 → ∑ i, (f i).fourier F r 0 = 0

variable {f : ι → Profile} {a : ι → ℝ}

/-- Termwise averaging. At a central zero the transform itself is
zero; at all other ordinates only diagonal terms remain on average. -/
theorem av_wave (hz : Centered F f) (ha : Function.Injective a)
    (r : Irr F.G) (y : ℝ) :
    HasAv (fun t ↦ wave F f r y (fun i ↦ Circle.exp (y*a i*t)))
      (if y = 0 then 0 else ∑ i, (mult r y : ℝ) * ‖(f i).fourier F r y‖^2) := by
  unfold wave
  split
  next h =>
    subst y
    by_cases hm : mult r 0 = 0
    · simpa [hm] using HasAv.zero
    · simpa [hz r hm] using HasAv.zero
  next h =>
    rw [← Finset.mul_sum]
    have hy : Function.Injective (fun i ↦ y*a i) :=
      fun _ _ he ↦ ha (mul_left_cancel₀ h he)
    exact (HasAv.frobenius hy _).cmul _

/-- Mean spectral energy of a centered train is bounded by the
sum of the energies of its inputs. -/
theorem av_energy (hf : ∀ i, Good F (f i)) (hz : Centered F f) (ha : Function.Injective a) :
    ∃ c ≤ ∑ i, (f i).energy, HasAv (fun t ↦ (train f a t).energy) c := by
  let d (r : Irr F.G) (y : ℝ) (i : ι) := (mult r y : ℝ) * ‖(f i).fourier F r y‖^2
  let m (r : Irr F.G) (y : ℝ) := if y = 0 then 0 else ∑ i, d r y i
  have hd r i : Summable (fun y ↦ d r y i) := (hf i).bv.fourier_summable _ _
  have hds r : Summable (fun y ↦ ∑ i, d r y i) := summable_sum fun i _ ↦ hd r i
  have hm r y : 0 ≤ m r y ∧ m r y ≤ ∑ i, d r y i := by
    have : 0 ≤ ∑ i, d r y i := by unfold d; positivity
    unfold m; split <;> simp [this]
  have hms r : Summable (m r) :=
    (hds r).of_nonneg_of_le (fun y ↦ (hm r y).1) (fun y ↦ (hm r y).2)
  refine ⟨(∑ r, ∑' y, m r y) / 2, ?_, ?_⟩
  · simp only [fun i ↦ (hf i).level.energy_eq, ← Finset.sum_div]
    rw [Finset.sum_comm]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ ?_) (by norm_num)
    exact ((hms r).tsum_le_tsum (fun y ↦ (hm r y).2) (hds r)).trans_eq
      (Summable.tsum_finsetSum fun i _ ↦ hd r i)
  · simp only [energy_train hf, div_eq_inv_mul]
    refine HasAv.cmul (HasAv.sum _ fun r ↦ ?_) _
    obtain ⟨u,hu,h⟩ := wave_bound hf r
    exact HasAv.tsum (av_wave hz ha r) (hms r) hu (fun y _ ↦ h y _)

/-! ### Centering by color summation -/

open scoped Classical in
def key (F : Level) (g : F.G) : TimeAxis :=
  ⟨0, if g = 1 then 1 else (F.surjective_res g).choose⟩

theorem key_t (g : F.G) : (key F g).t = 0 := rfl

theorem key_g (g : F.G) : F.res (key F g).g = g := by
  unfold key
  dsimp only
  split
  next h => rw [map_one, h]
  exact (F.surjective_res g).choose_spec

/-- `F_g`, right color translation. -/
def color (F : Level) (p : Profile) (g : F.G) : Profile :=
  p.U (key F g)

theorem color_one (F : Level) (p : Profile) : color F p 1 = p := by
  rw [color,key,_root_.ite_eq_left rfl]
  exact U_one _

theorem good_color (hp : Good F p) (g : F.G) : Good F (color F p g) :=
  hp.U _

theorem centered_color (hp : Good F p) : Centered F (color F p) := by
  intro r hr
  have hne : r ≠ 1 := by rintro rfl; exact hr mult_one_zero
  have he : (∑ g, r.matrix g⁻¹) = 0 := by
    simpa [Irr.fourier_apply, Nat.card_eq_fintype_card] using finiteFourier_constant_zero hne 1
  simp [color,hp.level.fourier_U,key_g, ← Finset.sum_mul,he]

theorem centered_repeat (hp : Good F p) :
    Centered F (fun i : ι × F.G ↦ color F p i.2) := by
  intro r hr
  simp [Fintype.sum_prod_type, centered_color hp r hr]

/-- Linear energy budget simultaneously for a finite family of inputs.
Repeat each input, with all colors, `#κ` times at distinct slopes. -/
theorem Bounds.budget (h : Bounds F P E) (u : ι → Profile) (hu : ∀ i, Good F (u i)) :
    ∃ C > (0 : ℝ), ∀ (κ : Type) [Fintype κ] [Nonempty κ] (b : ι → κ × F.G → ℝ),
      (∀ i, Function.Injective (b i)) → ∃ᶠ t in atTop, ∀ i,
        E (train (fun j ↦ color F (u i) j.2) (b i) t) ≤ Fintype.card κ * C := by
  let B := ∑ i, ∑ g, (color F (u i) g).energy
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ energy_nonneg _
  obtain ⟨d,hd⟩ := (Set.finite_range (fun i ↦ ∑ g, fare F P E (color F (u i) g))).bddAbove
  refine ⟨(B+1) + (|d|+1), by positivity, fun κ _ _ b hb ↦ ?_⟩
  let n : ℝ := Fintype.card κ
  let v (i) (j : κ × F.G) := color F (u i) j.2
  let Y (i) := train (v i) (b i)
  have hn : 0 < n := by unfold n; positivity
  have hv (i j) : Good F (v i j) := good_color (hu _) _
  choose c hc ha using fun i ↦ av_energy (hv i) (centered_repeat (hu i)) (hb i)
  have hq : ∃ᶠ t in atTop, ∑ i, (Y i t).energy < n * (B+1) := by
    apply (HasAv.sum Finset.univ ha).frequently_lt
    refine (Finset.sum_le_sum fun i _ ↦ hc i).trans_lt ?_
    simp only [Fintype.sum_prod_type, v, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
    exact mul_lt_mul_of_pos_left (lt_add_one B) hn
  have he : ∀ᶠ t in atTop, ∀ i, D E (Y i t) < n * (|d|+1) := by
    refine eventually_all.mpr fun i ↦ h.D_train (hv i) (hb i) ?_
    simp only [Fintype.sum_prod_type, v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left
      ((hd ⟨i,rfl⟩).trans_lt ((le_abs_self d).trans_lt (lt_add_one _))) hn
  refine (hq.and_eventually he).mono fun t ht i ↦ ?_
  have hi : (Y i t).energy < n * (B+1) :=
    (Finset.single_le_sum (fun i _ ↦ (Y i t).energy_nonneg) (Finset.mem_univ i)).trans_lt ht.1
  rw [mul_add]
  exact (sub_lt_iff_lt_add'.mp (ht.2 i)).le.trans (by gcongr)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification
