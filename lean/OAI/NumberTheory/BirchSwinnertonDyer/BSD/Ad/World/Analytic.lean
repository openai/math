module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dither
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.ThermalAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.W

/-!
Analytic tests and simultaneous dithering. This file uses the
thermal estimates.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.World.Sky
open _root_.Filter Filter CAT Topology
variable {S : World} {X : Type} [Finite X] [Nonempty X]


theorem test_decay :
    ∃ D : ℝ, 1 < D ∧
      ∀ {S : World} {X : Type} [Finite X] [Nonempty X] {x : S.Sky X},
        x.Lower 0 → ∀ a : ℝ, 1/4 ≤ a → D ≤ a * S.k →
        ∀ q : X → ℂ, (∀ i, ‖q i‖ ≤ Real.exp (-(a+1) * S.k)) →
        x.test q ≤ D * Real.exp (-a/D) := by
  obtain ⟨D,d,h⟩ := cost_tiny (C:=3) (by norm_num)
  refine ⟨D, d, ?_⟩
  intro S X _ _ x hx a ha hak q hq
  refine test_le_of fun P _ _ w hw => ?_
  let v b z := MatU.spin (expU (w b * z))
  let z i := (S.k : ℂ) * q i
  rw [phase, show S.tone (modulate q w) = fun i => MatU.block (fun b => v b (z i)) by
    funext i; simp [tone_modulate, v, z, mul_left_comm]]
  refine h hx ha hak ?_ (by simp [v]) ?_ ?_ (Or.inl (fun _ _ => MatU.det_spin _))
  · intro i
    simp [z]
    refine (mul_le_mul (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))
      (hq i) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (congrArg _ (by ring))
  · intro p i j z hz
    by_cases ij : i = j
    · simp [v, MatU.spin_expU, ij]
      fun_prop
    · simp [v, MatU.spin_expU, ij]
  · intro p i j z hz
    by_cases ij : i = j
    · simp [v, MatU.spin_expU, ij, Complex.norm_exp, -Complex.mul_re]
      refine (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (b:=_) (c:=3⁻¹) ?_)).trans ?_
      · simpa using mul_le_mul (hw p) hz.le (norm_nonneg _) zero_le_one
      · have := Real.add_one_le_exp (-(3:ℝ)⁻¹)
        rw [Real.exp_neg, ← one_div (Real.exp _), le_div_iff₀ (Real.exp_pos _)] at this
        linarith
    · simp [v, MatU.spin_expU, ij]

theorem test_tiny :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ k₀, ∀ {S : World}, k₀ ≤ S.k →
      ∀ {X : Type} [Finite X] [Nonempty X] {x : S.Sky X}, x.Lower 0 →
        ∀ {q : X → ℂ}, (∀ i, ‖q i‖ ≤ Real.exp (-2 * S.k)) →
        x.test q ≤ C := by
  obtain ⟨D,d,h⟩ := test_decay
  refine ⟨D, d.le, ⌈D⌉₊, ?_⟩
  intro S hk X _ _ x hx q hq
  refine (h hx 1 (by norm_num) (by simpa using Nat.ceil_le.mp hk) q ?_).trans ?_
  · norm_num
    simpa using hq
  · exact mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)))

theorem Lower.continuous_test {x : S.Sky X} (hx : x.Lower 0) : Continuous x.test := by
  obtain ⟨D,d,h⟩ := test_decay
  have tend : Tendsto (fun a => D * Real.exp (-a/D)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_div_const (by linarith : 0 < D))).const_mul D
  refine continuous_iff_continuousAt.mpr fun q => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨a,ha,hak,h'⟩ := ((eventually_ge_atTop (1/4)).and
    ((eventually_ge_atTop (D/S.k)).and (tend.eventually (gt_mem_nhds he)))).exists
  have aux (i : X) : ∀ᶠ q' in 𝓝 q, ‖q' i - q i‖ ≤ Real.exp (-(a+1)*S.k) :=
    ((continuous_apply i).sub continuous_const).norm.continuousAt.eventually
      (ge_mem_nhds (by simp [Real.exp_pos]))
  filter_upwards [eventually_all.mpr aux] with q' hq'
  rw [Real.dist_eq]
  exact ((x.abs_test_sub_le ..).trans (h hx a ha ((div_le_iff₀ S.k_pos).mp hak) _ hq')).trans_lt h'

theorem test_mean {b : ℂ → S.Sky X} (hb : ContinuousOn b W.edge)
    (hs : ∀ z ∈ W.edge, (b z).Lower 0)
    {q : ℂ → X → ℂ} (hq : ∀ a, DifferentiableOn ℂ (fun z => q z a) W.disk)
    {p : ℂ → ℝ} (hc : CircleIntegrable p 0 1)
    (hp : ∀ z ∈ W.edge, (b z).test (q z) ≤ p z) :
    (W.center b).test (q 0) ≤ Real.circleAverage p 0 1 :=
  test_mean_of_smooth hb (fun z hz _ _ _ => (hs z hz).smooth_special) hq hc hp

open Info

theorem dither {I G : Type} [Fintype I] [Finite G] [Nonempty G]
    {x : S.Sky X} (hx : x ∈ S.readHull X)
    {B : ℝ} (hB : 1 ≤ B) {q : X → ℂ} (hq : ∀ a, ‖q a‖ ≤ B)
    (ht : x.test q ≤ B)
    (w : G → I → ℂ) (hw : avg (fun g => ∑ i, ‖w g i‖^2) ≤ Fintype.card I)
    (hp : avg (fun a : I → X => avg (fun g => ‖∑ i, w g i * q (a i)‖^2)) ≤
      B^2 * Fintype.card I) :
    (multi (fun _ : I => x)).phase (fun a g => ∑ i, w g i * q (a i)) ≤
      100 * B * √(Fintype.card I) :=
  dither_of_smooth (fun _ _ _ _ => smooth_read S) hx hB hq ht w hw hp

end BSD.Ad.World.Sky

namespace BSD.Ad.World

open Sky
variable {S : World} {X : Type} [Finite X] [Nonempty X]

theorem lower_of_mem_readHull {x : S.Sky X} (hx : x ∈ S.readHull X) : x.Lower 0 :=
  readHull_min (stable_lower _) (fun _ f => read_lower f zero_le_one) hx

theorem len_nonneg_of_mem_readHull {x : S.Sky X} (hx : x ∈ S.readHull X) : 0 ≤ x.len := by
  let := Fintype.ofFinite X
  let := (Fintype.equivFin X).addCommGroup
  simpa using (lower_of_mem_readHull hx).le_len

end BSD.Ad.World

end OAI.NumberTheory.BirchSwinnertonDyer
