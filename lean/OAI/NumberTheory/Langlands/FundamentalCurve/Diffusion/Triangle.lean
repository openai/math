module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Room
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Upper
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Lower
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Max
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Clash
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Frame.Path

/-!
# Triangle obstruction to diffusion

Sum the gains over a few phases to get a pointwise lower bound, with
strict saving near the center. Upper and lower estimates force vanishing
of all frame vectors.

This module completes the abstract implication from the inputs
`WaveBounds` and `Room`.
-/

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private theorem phases :
    ∃ P : Finset ℝ, ∀ x, ∃ b ∈ P, 1/2 ≤ Real.cos (x+b) := by
  refine ⟨{0,Real.pi,Real.pi/2,-(Real.pi/2)},fun x => ?_⟩
  by_contra! h
  have a := h 0 (by simp)
  have b := h Real.pi (by simp)
  have c := h (Real.pi/2) (by simp)
  have d := h (-(Real.pi/2)) (by simp)
  rw [add_zero] at a
  rw [Real.cos_add_pi] at b
  rw [Real.cos_add_pi_div_two] at c
  rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two] at d
  nlinarith [Real.sin_sq_add_cos_sq x]

variable {F : Frame G}

/-- At a detected spot, any uniform payment upper bound for oscillatory
clash gains must grow at least as fast as product of frequencies. -/
private theorem clash_cost (S : Spot F) {j} (ne : F.v j ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ a b L : ℝ, 0 ≤ a*b →
        (∀ α β, Pays (joint G) (-L) (fun z => -F.gain (S.clash ⟨a,α⟩ ⟨-b,β⟩) z)) →
        C*(a*b) ≤ M*L := by
  have ct : Continuous (fun z => S.coeff z j) := by
    have := F.left_con S.smoothθ j
    have := F.right_con S.smoothθ j
    unfold Spot.coeff
    fun_prop (disch := simp [scale_ne_zero])
  have pos : 0 < S.coeff (1,1) j := by
    simpa [Spot.coeff] using mul_self_pos.mpr (S.detects j ne)
  obtain ⟨η,hη,kη⟩ := exists_between pos
  have x := (continuous_fst (Y := TimeGroup G)).tendsto (1,1) |>.eventually S.center
  have c : Tendsto (fun z : TimeGroup G × TimeGroup G => z.2*z.1⁻¹) (𝓝 (1,1)) (𝓝 1) := by
    have e : Continuous (fun z : TimeGroup G × TimeGroup G => z.2*z.1⁻¹) := by fun_prop
    simpa using e.tendsto (1,1)
  obtain ⟨K,n,sub,k⟩ := LocallyCompactSpace.local_compact_nhds (1,1) _
    (x.and ((c.eventually S.center).and (ct.continuousAt.eventually (le_mem_nhds kη))))
  let c₀ := 0.38 * (η * (0.005 * 0.005))
  have m : 0 < (joint G).real K := ENNReal.toReal_pos
    ((joint G).measure_pos_of_mem_nhds n).ne' k.measure_ne_top
  obtain ⟨P,hP⟩ := phases
  let D := P ×ˢ P
  refine ⟨(joint G).real K * c₀,by unfold c₀; positivity,D.card,by positivity,?_⟩
  intro a b L ab pays
  let g (d : ℝ × ℝ) (z) := F.gain (S.clash ⟨a,d.1⟩ ⟨-b,d.2⟩) z
  have i : Integrable (K.indicator (fun _ => -(c₀*(a*b)))) (joint G) :=
    (integrable_indicator_iff k.measurableSet).mpr (integrableOn_const k.measure_ne_top)
  have p : Pays (joint G) (∑ _d ∈ D, -L) (fun z => ∑ d ∈ D, -g d z) :=
    Pays.sum D (fun d _ => pays d.1 d.2)
  have low z : ∑ d ∈ D, -g d z ≤ K.indicator (fun _ => -(c₀*(a*b))) z := by
    have freq : 0 ≤ a * - -b := by simpa
    have gn d : 0 ≤ g d z := S.gain_nonneg _ _ _ freq
    rw [Finset.sum_neg_distrib]
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, neg_le_neg_iff]
      obtain ⟨α,hα,bα⟩ := hP (a*S.θ z.1)
      obtain ⟨β,hβ,bβ⟩ := hP (-b*S.θ (z.2*z.1⁻¹))
      obtain ⟨sx,sr,kz⟩ := sub hz
      apply le_trans _ (Finset.single_le_sum (fun d _ => gn d)
        (show (α,β) ∈ D from Finset.mem_product.mpr ⟨hα,hβ⟩))
      have big := S.gain_big ⟨a,α⟩ ⟨-b,β⟩ z freq j hη kz ⟨sx,bα⟩ ⟨sr,bβ⟩
      rw [show - (⟨-b,β⟩ : Flicker).a = b from neg_neg _] at big
      exact big
    · rw [indicator_of_notMem hz, neg_nonpos]
      exact Finset.sum_nonneg (fun d _ => gn d)
  have h := p.bound i low
  rw [Finset.sum_const,nsmul_eq_mul,integral_indicator k.measurableSet,setIntegral_const,
    smul_eq_mul] at h
  linarith only [h]

variable {E : Profile G → ℝ≥0∞} {w : ℝ} {c : Profile G} {C : ℝ}

private theorem pay_clash (S : Spot F) (R : Room E w) (lo : R.Lower F c C)
    {A B err : ℝ}
    (cheap : ∀ φ ψ, Input A φ → Input B ψ → R.Cheap F c (initial φ ψ) err)
    (u v : Flicker)
    (iu : Input A (S.candidate u) ∧ Input A (S.blocker u) ∧ Input A S.bar)
    (iv : Input B (S.candidate v) ∧ Input B (S.blocker v) ∧ Input B S.bar) :
    Pays (joint G) (-(3*err + 3*C)) (fun z => -F.gain (S.clash u v) z) := by
  have p := cheap _ _ iu.1 iv.1
  have q := cheap _ _ iu.2.1 iv.2.2
  have r := cheap _ _ iu.2.2 iv.2.1
  have t := (p.sup (q.sup r lo) lo).gain lo
  rw [show -(3*err+3*C) = -(err+(err+err+C)+C) - C by ring]
  simp_rw [Frame.gain,neg_sub]
  exact t

private theorem incompatible (S : Spot F) (R : Room E w)
    (lo : R.Lower F c C) (hi : R.Upper F c) {j} (ne : F.v j ≠ 0) : False := by
  obtain ⟨P,p,M,m,b⟩ := clash_cost S ne
  obtain ⟨U,cost⟩ := hi
  obtain ⟨D,d,inputs⟩ := S.inputs
  let H := M * (3*(U*(2*D)^2) + 3*|C|)
  let k := max (H/P + 1) 1
  have pk : H < P*k := by
    rw [mul_comm, ← div_lt_iff₀ p]
    exact (lt_add_one _).trans_le (le_max_left ..)
  have k1 : 1 ≤ k := le_max_right ..
  have lim : Tendsto (fun a => 2*D*a) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
  obtain ⟨a,cheap,ha⟩ := ((lim.eventually (cost k k1)).and (eventually_ge_atTop 1)).exists
  have a0 : 0 < a := zero_lt_one.trans_le ha
  have ka := one_le_mul_of_one_le_of_one_le k1 ha
  have bnd (x) (h : 1 ≤ x) : D*(1+|x|) ≤ 2*D*x := by
    rw [abs_of_pos (zero_lt_one.trans_le h)]
    linarith [mul_le_mul_of_nonneg_left h d.le]
  have e : P * (a*(k*a)) ≤ M * (3*(U*(2*D*a)^2)+3*C) := by
    apply b _ _ _ (mul_nonneg a0.le (zero_le_one.trans ka))
    intro α β
    apply pay_clash S R lo cheap _ _ (inputs _ _ (bnd a ha))
    apply inputs
    change D*(1+|-(k*a)|) ≤ k*(2*D*a)
    rw [abs_neg]
    exact (bnd _ ka).trans_eq (by ring)
  apply not_le_of_gt (mul_lt_mul_of_pos_right pk (pow_pos a0 2))
  calc
    _ = P*(a*(k*a)) := by ring
    _ ≤ _ := e
    _ ≤ M * (3*(U*(2*D*a)^2)+3*(|C| * a^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ ha)))
        (by norm_num))) m
    _ = H * a^2 := by unfold H; ring

/-- Triangle obstruction in the abstract room. -/
public theorem vanishes (F : Frame G) (E : Profile G → ℝ≥0∞) : Vanishes F E := by
  intro wave rooms j
  by_contra ne
  obtain ⟨S⟩ := exists_spot F
  obtain ⟨c,cc,u⟩ := hasUpper wave
  obtain ⟨w,hi,lo,pos⟩ := (u.and ((hasLower wave c cc).and (eventually_gt_atTop 0))).exists
  obtain ⟨R⟩ := rooms w pos
  obtain ⟨_,low⟩ := lo R
  exact incompatible S R low (hi R) ne

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
