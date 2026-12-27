module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Schwarz
import OAI.NumberTheory.BirchSwinnertonDyer.Lip
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.LinearCombination

/-! VHS orbit estimate from the readings on neighboring two-column blooms. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
noncomputable section

open Filter Topology Set Metric Matrix RS VHS Twin
open scoped Matrix.Norms.Operator

universe u
variable {α : Type} [Fintype α] [DecidableEq α] {X : Type u} [MetricSpace X]

lemma disk_bound {D : Set ℂ} (hD : Convex ℝ D)
    {f : ℂ → X} {K : ℝ}
    (hc : ContinuousOn f D)
    (h : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ K * dist y x)
    {x y} (hx : x ∈ D) (hy : y ∈ D) :
    dist (f y) (f x) ≤ K * dist y x := by
  let L := AffineMap.lineMap (k := ℝ) x y
  have hl : Continuous L := by unfold L; fun_prop
  have hl' : MapsTo L (Icc 0 1) D :=
    fun _ ht => hD.lineMap_mem hx hy ht
  let s := {t : ℝ | dist (f (L t)) (f x) ≤ K * t * dist y x}
  have hs : IsClosed (s ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le ((continuous_id.dist
      (continuous_const (y := f x))).comp_continuousOn (hc.comp hl.continuousOn hl'))
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
  suffices Icc 0 1 ⊆ s by
    have : 1 ∈ s := this ⟨zero_le_one,le_rfl⟩
    simpa [s,L] using this
  refine hs.Icc_subset_of_forall_mem_nhdsWithin (by simp [s,L]) ?_
  rintro t ⟨ht,ht'⟩
  have he := (hl.tendsto t).eventually (h _ (hl' (Ico_subset_Icc_self ht')))
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨_,he,fun t' ht' => ?_⟩
  refine (dist_triangle _ (f (L t)) _).trans ?_
  refine (add_le_add ht'.1 ht).trans_eq ?_
  rw [dist_lineMap_lineMap,Real.dist_eq,abs_of_pos (sub_pos.mpr ht'.2),dist_comm x y]
  ring

namespace Scene

variable {w : α → ℤ} {B : Matrix α α ℂ} {V : ℂ → Fil α}
    {c : Charge X} {F : Matrix α α ℂ → X} {K : ℝ}
    {s : Seminorm ℝ (ℂ →L[ℝ] Matrix α α ℂ)}
    {f : ℂ → X} {z : ℂ}

lemma app
    (hc : Scene c F K) (hs : Reads c F s)
    {g : ℂ → Matrix α α ℂ} {R : Matrix α α ℂ}
    (hg : NormalAt w B V z g R)
    (hf : ∀ᶠ t in 𝓝 z, ∀ h, Ortho w B (V t) h → f t = F h)
    {d : ℝ} (hd : 0 < d) (hr : ‖R‖ ≤ d) :
    NiceAt f z ∧
    HasDensityAt (c.mass f) z (s (rise R)^2) ∧
    ∀ᶠ t in 𝓝 z, dist (f t) (f z) ≤
      (2 * (Fintype.card α : ℝ)^2 + 1)^2 * K * d * dist t z := by
  let a := g z
  let k : ℂ → Matrix α α ℂ := fun t => a⁻¹ * g t
  have ha : IsUnit a := hg.ortho.self_of_nhds.isUnit
  have he : k z = 1 := SqMat.inv_mul ha
  have hk : ContDiffAt ℝ 1 k z :=
    contDiffAt_const.mul hg.analytic.contDiffAt
  have hk' : HasFDerivAt k (rise R) z := by
    have hk'' : a⁻¹ • fderiv ℝ g z = rise R := by
      ext v : 1
      rw [_root_.smul_apply,hg.derivative,rise_apply]
      rw [smul_eq_mul, ← mul_assoc,SqMat.inv_mul ha, one_mul]
    rw [← hk'']
    exact hg.analytic.differentiableAt.hasFDerivAt.const_mul _
  obtain ⟨p,hi,hp,hpF⟩ := hc.shift a ha
  have hh : f =ᶠ[𝓝 z] p ∘ (F ∘ k) := by
    filter_upwards [hg.ortho, hf] with t ht hf
    simp only [hf _ ht, Function.comp_apply, k, hpF _ ((SqMat.inv ha).mul ht.isUnit),
      ← mul_assoc,SqMat.mul_inv ha,one_mul]
  refine ⟨?_,?_,?_⟩
  · have hfk := (hc.lipAt isUnit_one).comp_of_eq hk.lipAt he
    exact ((hi.lipschitzWith.lipAt.comp hfk).congr hh.symm).niceAt
  · have hx := hs.density k z hk he
    rw [hk'.fderiv, ← hp] at hx
    refine ⟨hx.1,hx.2.congr' ?_⟩
    obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (eventually_eventually_nhds.mpr hh)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with r hr
    rw [← c.congr measurableSet_closedBall (fun t ht => hh (closedBall_subset_ball hr ht))]
  · have ht := hk.continuousAt.tendsto
    rw [he] at ht
    have hK := hc.nonneg
    let D := 2 * (Fintype.card α : ℝ)^2 + 1
    filter_upwards [ht.eventually hc.bound,hh,hk'.isLittleO.bound hd] with t h₁ h₂ h₃
    rw [h₂,hh.self_of_nhds]
    simp only [Function.comp_apply,hi.dist_eq,he]
    apply h₁.trans
    change ‖k t - k z - rise R (t-z)‖ ≤ d * ‖t-z‖ at h₃
    rw [he] at h₃
    rw [dist_eq_norm]
    calc
      _ ≤ (D*K) * (D*d*‖t-z‖) := by
        have hz : 0 ≤ D := by unfold D; positivity
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hK)
          ?_ (by positivity) (by positivity)
        unfold D
        linear_combination norm_sub_norm_le (k t - 1) (rise R (t-z))
          + h₃ + rise_norm R (t-z) + (2 * (Fintype.card α : ℝ)^2 * ‖t-z‖) * hr
      _ = _ := by unfold D; ring

/-- Orbit plot bounds on a disk. The metric conclusion uses a closed half-disk. -/
public theorem disk (w : α → ℤ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type u} [MetricSpace X] {c : Charge X} {F : Matrix α α ℂ → X}
        {s : Seminorm ℝ (ℂ →L[ℝ] Matrix α α ℂ)} {K E : ℝ},
      Scene c F (32*K) → Reads c F s →
      0 ≤ E → (∀ i j, w i = w j - 1 → s (bloom i j 1) ≤ 2 * √E) →
      ∀ {B : Matrix α α ℂ} {V : ℂ → Fil α} {f : ℂ → X},
      ∀ {z : ℂ} {r : ℝ},
      (∀ t ∈ ball z r, ∀ h, Ortho w B (V t) h → f t = F h) →
      0 < r → (∀ t ∈ ball z r, GoodAt w B V t) →
      NiceAt f z ∧
      (∃ a ≤ (C / r)^2 * E, HasDensityAt (c.mass f) z a) ∧
      LipschitzOnWith (C*K/r).toNNReal f (closedBall z (r/2)) := by
  obtain ⟨D,hD,sch⟩ := schwarz w
  let n := (Fintype.card α : ℝ)
  let L := 2*n^2+1
  let C := L^2 * 64 * D
  have hc : 0 < C := by unfold C L; positivity
  refine ⟨C,hc,?_⟩
  intro X _ c F s K E hf hs hE he B V f z r hf' hr hv
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_right hf.nonneg (by norm_num)
  let d := D / (r/2)
  have hd : 0 < d := by unfold d; positivity
  have pt (x) (hx : x ∈ closedBall z (r/2)) : NiceAt f x ∧
      (∃ a ≤ (C / r)^2 * E, HasDensityAt (c.mass f) x a) ∧
      ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ C * K / r * dist y x := by
    have hg : ∀ t ∈ ball x (r/2), GoodAt w B V t := fun t ht =>
      hv t (mem_ball.mpr ((dist_triangle t x z).trans_lt
        ((add_lt_add_of_lt_of_le ht hx).trans_eq (add_halves _))))
    obtain ⟨g,R,hg',-,hR⟩ := sch (half_pos hr) hg
      (hg x (mem_ball_self (half_pos hr))).polar.frame
    have ha := hf.app hs hg'
      ((isOpen_ball.eventually_mem (closedBall_subset_ball (half_lt_self hr) hx)).mono
        (fun _ ht => hf' _ ht)) hd hR
    refine ⟨ha.1, ⟨_,?_,ha.2.1⟩, ?_⟩
    · rw [show (C/r)^2 * E = (C/r*√E)^2 by rw [mul_pow,Real.sq_sqrt hE]]
      apply pow_le_pow_left₀ (apply_nonneg _ _)
      calc
        _ ≤ n^2 * ‖R‖ * (2*√E) := hs.rise_bound R (by positivity)
          (fun i j hij => he i j (by by_contra h; exact hij (hg'.lower i j h)))
        _ ≤ (L^2 * 16) * d * (2*√E) := by
          have : n^2 ≤ L^2 * 16 := by
            have l : 1 ≤ L := by unfold L; nlinarith
            calc
              _ ≤ L := by unfold L; nlinarith
              _ ≤ L^2 * 16 := by nlinarith
          gcongr
        _ = _ := by unfold C d; ring
    · rw [show C*K/r = L^2 * (32*K) * d by unfold C d; ring]
      exact ha.2.2
  have h := pt z (mem_closedBall_self (half_pos hr).le)
  refine ⟨h.1,h.2.1,lipschitzOnWith_iff_dist_le_mul.mpr fun y hy x hx => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  exact disk_bound (convex_closedBall ..)
    (fun x hx => (pt x hx).1.lipAt.continuousAt.continuousWithinAt)
    (fun x hx => (pt x hx).2.2) hx hy

end Scene
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
