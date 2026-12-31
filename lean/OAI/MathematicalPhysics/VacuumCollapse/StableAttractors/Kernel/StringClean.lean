module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.StringData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

-- begin internal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEVariableIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.TransWave.MicroClassicalPropagate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Moll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Uniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Ear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

-- end internal

/-!
# Adjoint wave equation with incoming ray sources

See the definitions in `StringData`. Implements the
ray-source wavefront argument from [V] I used in both near and long
kernels.

* Translate packed functionals to `Weak` tensor-valued distributions,
  regularized by canonical mollification (so intrinsic and representative
  fronts agree); translate `Wave` operators to `TransWave`.
* `Transfer`: translate weak equations and use ellipticity/propagation
  along null segments wherever avoiding source fronts.
* With an incoming line distribution added to the smooth forcing:
  justify parameter dependence directly; establish the source wavefront
  bound (vertex or conormal) by nonstationary phase, locally uniformly,
  using `Micro`. Then for a propagated characteristic that strikes
  this source front away from the vertex, conormality forces continuation
  of that characteristic along the line itself, hence again giving a
  chord to the vertex. In `Strung.front` this leaves only the possibility
  of propagation until the given quiet endpoint, a contradiction.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel

set_option autoImplicit false

open Filter Topology MeasureTheory Weak Veil ER Ray Set
open scoped Accelerate FastAdditive

variable {P A κ : Type}

/-! ## Packed tensor regularization -/

-- begin internal

private abbrev single (i : IdS) : ℝ →L[ℝ] Ten ℝ :=
  ContinuousLinearMap.single ℝ (fun _ => ℝ) i

private theorem expand (f : Ten ℝ) : (∑ i, single i (f i)) = f := by
  ext j
  simp [single, Pi.single_apply]

private def components (T : A → P → TenF → ℝ) (a : A) (p : P) (φ : Pt → ℝ) : Ten ℝ :=
  fun i => T a p (fun x => single i (φ x))

-- end internal

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P κ]

section
variable {U : Set P} {D : Set Pt} {T : A → P → TenF → ℝ}

variable [FDReal P] [Fintype κ]

-- begin internal

private theorem componentAction (h : ParamAction U D T) : ParamAction U D (components T) where
  action a p hp := {
    add := by
      intro φ ψ hf hg
      ext i
      simp only [components, Pi.add_apply, map_add]
      exact (h.action a hp).add (hf.clm _) (hg.clm _)
    smul := by
      intro φ hf r
      ext i
      simp only [components, Pi.smul_apply, map_smul]
      exact (h.action a hp).smul (hf.clm _) _
    bd := by
      intro S hc hs
      obtain ⟨m, C, hC, H⟩ := (h.action a hp).bd hc hs
      refine ⟨m, C, hC, fun φ hf r hr _ => ?_⟩
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hr.nonneg)).2 fun i => H (hf.clm _) ?_ ()
      simpa only [single, ContinuousLinearMap.norm_single, one_mul] using hr.clm (single i)
  }
  uniform := by
    intro φ hf
    have h' := UniformOn.sum (t := Finset.univ) fun i _ =>
      (h.uniform (hf.clm (single i))).clm (single i)
    change UniformOn U (fun a p => ∑ i, single i (components T a p φ i)) at h'
    simpa only [expand] using h'

private theorem fronts (h : ParamAction U D T) (hu : IsOpen U) (hd : IsOpen D)
    {p : P} {x ξ : Pt} (hp : p ∈ U) (hx : x ∈ D) :
    PWF (packReg D T) p x ξ ↔ IPWF (packReg D T) p x ξ :=
  (componentAction h).pwf_moll hu hd hp hx

private abbrev proj (i : IdS) : Ten ℝ →L[ℝ] ℝ := ContinuousLinearMap.proj i

private theorem expand_dot {φ u : TenF} (hf : Test D φ) (hu : COn ⊤ u D) :
    (∫ x, u x ⬝ᵥ φ x) = ∑ i, proj i (probe u (fun x => proj i (φ x))) := by
  simp_rw [dotProduct_comm (u _) (φ _)]
  let v i x := proj i (φ x) • u x
  change (∫ x, ∑ i, proj i (v i x)) = ∑ i, proj i (∫ x, v i x)
  have ht i : Test D (v i) := (hf.clm (proj i)).smul_right hu
  rw [integral_finsetSum _ (fun i _ => ((ht i).clm _).integrable)]
  exact Finset.sum_congr rfl fun i _ => (proj i).integral_comp_comm (ht i).integrable

-- end internal

public theorem pw_packReg (h : ParamAction U D T) (hu : IsOpen U) (hd : IsOpen D) :
    PWOn (packReg D T) U D := /-impl-/
  (componentAction h).moll_pwOn hu hd

public theorem pair_packReg (h : ParamAction U D T) (hd : IsOpen D)
    (a : A) {p} (hp : p ∈ U) {φ} (hf : Test D φ) :
    pair (fun y => packReg D T a (p, y)) φ =
      fun i => T a p (fun x => Pi.single i (φ x)) := /-impl-/
  (componentAction h).pair_moll hd a hp hf

public theorem tends_packReg (h : ParamAction U D T) (hu : IsOpen U) (hd : IsOpen D)
    (a : A) {p} (hp : p ∈ U) {φ : TenF} (hf : Test D φ) :
    Tendsto (Weak.seq (∫ x, packReg D T a (p, x) ⬝ᵥ φ x)) atTop (𝓝 (T a p φ)) := /-impl-/ by
  have hv := (pw_packReg h hu hd).slice a hp
  let ψ i x := proj i (φ x)
  have ht i : Test D (ψ i) := hf.clm _
  have he : T a p φ = ∑ i, proj i (components T a p (ψ i)) := by
    refine Eq.trans ?_ ((h.action a hp).toTestLinear.sum (fun i _ => (ht i).clm (single i)))
    congr 1
    ext x : 1
    rw [Finset.sum_apply]
    exact (expand _).symm
  rw [he]
  have hc i := hv.pair_tendsto (ht i)
  simp_rw [fun i => pair_packReg h hd a hp (ht i)] at hc
  apply (tendsto_finsetSum _ (fun i _ => ((proj i).continuous.tendsto _).comp (hc i))).congr
  intro n
  let : Tick := ⟨n⟩
  exact (expand_dot hf hv.smooth).symm

omit [NormedSpace ℝ P] [Axes P κ] in
/-- Strong germ vanishing when tests vanish. -/
public theorem zero_packReg {p : P} {x : Pt} {N : Set Pt} (hx : N ∈ 𝓝 x)
    (h : ∀ᶠ p' in 𝓝 p, ∀ (a : A) φ, Test (N ∩ D) φ → T a p' φ = 0) :
    ∀ᶠ z : (P × Pt) × ℕ in 𝓝 (p, x) ×ˢ atTop, ∀ a,
      Weak.seq (packReg D T a z.1) z.2 = 0 := /-impl-/ by
  obtain ⟨r, hr, hN⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx
  rw [nhds_prod_eq]
  refine eventually_prod_iff.mpr ⟨_, (tendsto_fst.eventually h).and
    (tendsto_snd.eventually (Metric.ball_mem_nhds x (half_pos hr))), _,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hr)), ?_⟩
  rintro ⟨p', y⟩ ⟨hp, hy⟩ n hn a
  have hs : tsupport (mtest D n y) ⊆ Metric.closedBall x r := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    have hk := (kernel_test Pt n).mem (right_ne_zero_of_mul hz)
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at hk
    change dist y x < r / 2 at hy
    change 1 / (n+1 : ℝ) < r / 2 at hn
    exact Metric.mem_closedBall.mpr ((dist_triangle z y x).trans (by linarith only [hk, hn, hy]))
  have ht := test_mtest D n y
  have ht' : Test (N ∩ D) (mtest D n y) :=
    ⟨ht.smooth, ht.compact, subset_inter (hs.trans hN) ht.supp⟩
  ext i
  exact hp a _ (ht'.clm (single i))

-- begin internal

private theorem waveTest_test {φ} (hf : Test D φ) (η : Pt) (t : ℝ) :
    Test D (waveTest φ η t) := by
  refine hf.mul (fun x _ => ?_)
  simp_rw [← Axes.dotL_apply]
  exact ((Axes.dotL Pt η).contDiff.add contDiff_const).cos.contDiffAt

-- end internal

end

section
/-- Fourier-decay test at order `m`, using components. -/
@[expose]
public def Quick (T : A → P → TenF → ℝ) (V : Set P) (B Γ : Set Pt) (m : ℕ) : Prop :=
  ∀ (i : IdS) (φ : Pt → ℝ), Test B φ → ∃ C, ∀ q ∈ V, ∀ η ∈ Γ,
    ∀ k : ℝ, 1 ≤ k → ∀ t a,
      k ^ m * ‖T a q (fun x => Pi.single i (waveTest φ (k • η) t x))‖ ≤ C

variable [FDReal P] [Fintype κ]
variable {U : Set P} {D : Set Pt} {T : A → P → TenF → ℝ}

public theorem quick_iff (hu : IsOpen U) (hd : IsOpen D) (ht : ParamAction U D T)
    {p x ξ} (hp : p ∈ U) (hx : x ∈ D) (hn : ξ ≠ 0) :
    ¬ PWF (packReg D T) p x ξ ↔
      ∃ V ∈ 𝓝 p, ∃ B ∈ 𝓝 x, ∃ Γ ∈ 𝓝 ξ, ∀ m, Quick T V B Γ m := /-impl-/ by
  unfold Quick
  rw [fronts ht hu hd hp hx]
  have hU := hu.mem_nhds hp
  have hD := hd.mem_nhds hx
  constructor
  · intro h
    have ⟨V, hV, B, hB, Γ, hΓ, R⟩ := not_not.mp (fun hh => h ⟨hn, hh⟩)
    refine ⟨_, inter_mem hU hV, _, inter_mem hD hB, Γ, hΓ, fun m i φ hf => ?_⟩
    obtain ⟨C, hC⟩ := R [] m _ (hf.mono inter_subset_right)
    refine ⟨C, fun q hq η he k hk t a => ?_⟩
    rw [← congrFun (pair_packReg ht hd a hq.1
      (waveTest_test (hf.mono inter_subset_left) _ _)) i]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (pow_nonneg (zero_le_one.trans hk) _)).trans
      (hC q hq.2 η he k hk t a 0)
  · rintro ⟨V, hV, B, hB, Γ, hΓ, R⟩
    refine not_front_of_rapid (pw_packReg ht hu hd p hp x hx) (inter_mem hU hV)
      (inter_mem hD hB) hΓ fun m φ hf => ?_
    choose C hC using fun i => R m i _ (hf.mono inter_subset_right)
    obtain ⟨C', hC'⟩ := (finite_range C).bddAbove
    refine ⟨max C' 0, fun q hq η he k hk t a _ => ?_⟩
    change k ^ m * ‖pair _ _‖ ≤ _
    rw [pair_packReg ht hd a hq.1 (waveTest_test (hf.mono inter_subset_left) _ _)]
    have hk' : 0 < k ^ m := pow_pos (zero_lt_one.trans_le hk) _
    rw [← le_div_iff₀' hk', pi_norm_le_iff_of_nonneg (div_nonneg (le_max_right ..) hk'.le)]
    exact fun i => (le_div_iff₀' hk').mpr <| (hC i q hq.2 η he k hk t a).trans
      ((hC' (mem_range_self i)).trans (le_max_left ..))

/-- No wavefront where the tests vanish. -/
public theorem no_pwf_packReg (hu : IsOpen U) (hd : IsOpen D) (ht : ParamAction U D T)
    {p x} (hp : p ∈ U) (hx : x ∈ D) {N : Set Pt} (hn : N ∈ 𝓝 x)
    (hz : ∀ᶠ q in 𝓝 p, ∀ a φ, Test N φ → T a q φ = 0) (ξ : Pt) :
    ¬ PWF (packReg D T) p x ξ := /-impl-/ by
  intro hw
  refine (quick_iff hu hd ht hp hx hw.1).mpr ?_ hw
  refine ⟨_, hz, _, hn, _, univ_mem, fun m i φ hf => ⟨0, fun q hq η _ k _ t a => ?_⟩⟩
  rw [hq a, norm_zero, mul_zero]
  exact (waveTest_test hf _ _).clm (single i)

end

/-! ## The operator: translation from wave to transposed wave -/

section Operator

-- begin internal

open Wave
variable {x : Pt}

private def low (i : Option (Fin 4)) :
    Wave.Coeff IdS →L[ℝ] Ten ℝ →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun c := -ContinuousLinearMap.pi (fun j => dotCLM IdS (c.2 i j))
    map_add' := by
      intro c d
      ext v j
      change -((c.2 i j + d.2 i j) ⬝ᵥ v) = -(c.2 i j ⬝ᵥ v) + -(d.2 i j ⬝ᵥ v)
      rw [add_dotProduct, neg_add]
    map_smul' := by
      intro r c
      ext v j
      change -((r • c.2 i j) ⬝ᵥ v) = r • -(c.2 i j ⬝ᵥ v)
      rw [smul_dotProduct, smul_neg]
  }

private theorem low_eq (c : Wave.Coeff IdS) (v : Option (Fin 4) → Ten ℝ) :
    -(c.lower v) = ∑ i, low i c (v i) := by
  ext j
  rw [Finset.sum_apply]
  change -(∑ i, (c.low i j ⬝ᵥ v i)) = _
  exact (Finset.sum_neg_distrib ..).symm

private def high (i j : Fin 4) (c : Wave.Coeff IdS) := c.p.ell i j

private theorem expand_wave (L : Wave.LinearEq IdS) {φ} (h : CAt 2 φ x) :
    wave L φ x =
      (∑ i, ∑ j, high i j (L x) • pd i (pd j φ) x) +
        (∑ i, low (some i) (L x) (pd i φ x)) + low none (L x) (φ x) := by
  change pd 0 (pd 0 φ) x - ((L x).p.acc φ x + (L x).lower (jet φ (pd 0 φ) x)) = _
  rw [← sub_sub, WP.acc_eq_trace _ h, sub_eq_add_neg, low_eq,
    Fintype.sum_option, add_assoc, add_comm (low none _ _)]
  have hj i : jet φ (pd 0 φ) x (some i) = pd i φ x := by cases i using Fin.cases <;> rfl
  simp_rw [hj]
  rfl

private theorem high_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → Wave.Coeff IdS} {B} (hl : COn ⊤ L B) (i j) : COn ⊤ (fun x => high i j (L x)) B :=
  fun x hx => contDiffAt_pi.mp (contDiffAt_pi.mp
    ((WP.cAt_ell (L x).p).comp x (hl x hx).fst) i) j

private theorem low_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → Wave.Coeff IdS} {B} (hl : COn ⊤ L B) (i) :
    COn ⊤ (fun x => low i (L x)) B :=
  fun x hx => (hl x hx).clm _

private theorem high_eq {g : Mat 4} {c : Wave.Coeff IdS} (hg : Temporal g)
    (hp : c.p = wpOf g) (i j) :
    high i j c = (g.inv 0 0)⁻¹ * g.inv i j := by
  rw [high, hp, hg.ell_wpOf]
  rfl

private def tw (L : P → Wave.LinearEq IdS) : TransWave 3 P IdS where
  a i j z := high i j (L z.1 z.2)
  b i z := low (some i) (L z.1 z.2)
  c z := low none (L z.1 z.2)

-- end internal

public theorem package {D G L} (hg : ∀ x ∈ D, TemporalAt ⊤ G x) (hl : COn ⊤ L D)
    (hp : ∀ x ∈ D, (L x).p = Wave.wpOf (G x)) :
    Nonempty (Package D G L) := /-impl-/ by
  exact ⟨{
    a := fun i j x => high i j (L x)
    b := fun i x => low (some i) (L x)
    c := fun x => low none (L x)
    a_reg := high_reg hl
    b_reg := fun _ => low_reg hl _
    c_reg := low_reg hl _
    a_eq := by
      intro x hx i j
      rw [div_eq_inv_mul]
      exact high_eq (hg x hx).eventually_temporal.self_of_nhds (hp x hx) i j
    op := fun _ _ => expand_wave L
  }⟩

set_option linter.unusedVariables false in -- stable API
public theorem wave_test {D L} {φ : TenF} (hd : IsOpen D) (hl : COn ⊤ L D) (h : Test D φ) :
    Test D (wave L φ) := /-impl-/ by
  have h1 := Test.sum (s := Finset.univ) fun i _ => Test.sum (s := Finset.univ) fun j _ =>
    ((h.pd j).pd i).smul (high_reg hl i j)
  have h2 := Test.sum (s := Finset.univ) fun i _ => (h.pd i).apply (low_reg hl (some i))
  have h3 := h.apply (low_reg hl none)
  convert (h1.add h2).add h3 using 1
  funext x
  simp only [Pi.add_apply, Finset.sum_apply]
  exact expand_wave L (h.smooth.contDiffAt.of_le (by decide))

end Operator

/-! ## Propagation exposed in packed notation -/

-- begin internal

section
variable {U : Set P} {D : Set Pt} {T : A → P → TenF → ℝ}

variable [FDReal P] [Fintype κ]
variable {p : P} {x ξ : Pt}

private structure Transfer (B : Set Pt) (G : Pt → Mat 4) (F bad : Pt → Pt → Prop) : Prop where
  elliptic : ∀ {x ξ}, x ∈ B → ¬bad x ξ → F x ξ → (G x).inv.bil ξ ξ = 0
  propagate : ∀ {s t} {z : Phase 3}, Segment G s t z B →
    (∀ r ∈ uIcc s t,
      let w := flow G 0 s r z
      ¬bad (event r w) (cov (G (event r w)) 0 w.2)) →
    F (event s z) (cov (G (event s z)) 0 z.2) →
    let w := flow G 0 s t z
    F (event t w) (cov (G (event t w)) 0 w.2)

section Transfer
variable {B : Set Pt} {G : Pt → Mat 4}

private theorem transfer {L : P → Wave.LinearEq IdS}
    {S : A → 𝒲 (P × Pt → Ten ℝ)} {bad : Pt → Pt → Prop}
    (hu : IsOpen U) (hd : IsOpen D) (ht : ParamAction U D T) (hb : IsOpen B) (hs : B ⊆ D)
    (hl : COn ⊤ (Function.uncurry L) (U ×ˢ B))
    (hw : PWOn S U B)
    (he : ∀ q ∈ U, ∀ a φ, Test B φ →
      T a q (wave (L q) φ) = wlim (∫ x, S a (q, x) ⬝ᵥ φ x))
    (hp : p ∈ U) (hg : ∀ x ∈ B, TemporalAt ⊤ G x)
    (ha : ∀ x ∈ B, (L p x).p = Wave.wpOf (G x))
    (hf : ∀ x ∈ B, ∀ ξ, IPWF S p x ξ → bad x ξ) :
    Transfer B G (PWF (packReg D T) p) bad := by
  have eqn : (tw L).Eqn U B (packReg D T) S := by
    refine ⟨hu, hb, (pw_packReg ht hu hd).mono subset_rfl hs, hw, high_reg hl,
      fun _ => low_reg hl _, low_reg hl _, fun q hq a φ hφ => ?_⟩
    have op : (tw L).op q φ = wave (L q) φ :=
      funext fun _ => (expand_wave (L q) (hφ.smooth.contDiffAt.of_le (by decide))).symm
    have hlq : COn ⊤ (L q) B := fun x hx =>
      (hl (q, x) ⟨hq, hx⟩).comp x (contDiffAt_const.prodMk contDiffAt_id)
    rw [op, ← he q hq a φ hφ]
    exact wlim_eq (tends_packReg ht hu hd a hq ((wave_test hb hlq hφ).mono hs))
  let e x := ((G x).inv 0 0)⁻¹
  have er : COn 1 e B := by
    intro x hx
    have g := (hg x hx).of_le (show 1 ≤ _ by decide)
    exact (CAt.pi_iff.mp (CAt.pi_iff.mp (g.smooth.matInv g.metricAt.det) 0) 0).inv
      g.temporal.inv_zero_neg.ne
  have en x (hx : x ∈ B) : e x ≠ 0 :=
    inv_ne_zero (hg x hx).temporal.inv_zero_neg.ne
  have sym x (hx : x ∈ B) ξ : (tw L).symb p x ξ = e x * (G x).inv.bil ξ ξ := by
    simp only [tw, TransWave.symb, high_eq (hg x hx).temporal (ha x hx),
      Mat.bil, e, Finset.mul_sum, mul_assoc]
  have fr {x ξ} (hx : x ∈ B) := fronts (ξ := ξ) ht hu hd hp (hs hx)
  constructor
  · intro x ξ hx hb hw
    have h := eqn.elliptic hp hx (mt (hf _ hx _) hb) ((fr hx).mp hw)
    rw [sym x hx] at h
    exact (mul_eq_zero.mp h).resolve_left (en x hx)
  · intro s t z seg hb hw
    exact (fr seg.mem).mpr (eqn.propagate hp er en sym seg
      (fun r hr => mt (hf _ (seg.stays _ hr) _) (hb r hr))
      ((fr seg.start).mp hw))

end Transfer
end

-- end internal

/-! ## Homogeneous propagation in a clear subdomain -/

section
/-- Local clear region. -/
public structure Plain (U : Set P) (D B : Set Pt)
    (G : Pt → Mat 4) (T : A → P → TenF → ℝ)
    (L : Wave.LinearEq IdS) (f : A → P → TenF) : Prop where
  p_open : IsOpen U
  x_open : IsOpen D
  action : ParamAction U D T
  sub : B ⊆ D
  openB : IsOpen B
  metric : ∀ x ∈ B, TemporalAt ⊤ G x
  coeff : COn ⊤ L B
  prin : ∀ x ∈ B, (L x).p = Wave.wpOf (G x)
  rest : ∀ p ∈ U, ∀ x ∈ B, UniformAt (fun a => Function.uncurry (f a)) (p, x)
  eqn : ∀ p ∈ U, ∀ a φ, Test B φ → T a p (wave L φ) = ∫ x, f a p x ⬝ᵥ φ x

variable [FDReal P] [Fintype κ] {U : Set P} {D B : Set Pt} {G : Pt → Mat 4}
    {T : A → P → TenF → ℝ} {L : Wave.LinearEq IdS} {f : A → P → TenF}

-- begin internal

private theorem Plain.tr (h : Plain U D B G T L f) {p} (hp : p ∈ U) :
    Transfer B G (PWF (packReg D T) p) (fun _ _ => False) := by
  rcases h with ⟨hu, hd, ht, hs, hb, hg, hl, ha, hw, he⟩
  refine transfer (L := fun _ => L) (S := fun a => Function.uncurry (f a))
    hu hd ht hb hs (fun z hz => (hl _ hz.2).comp z contDiffAt_snd)
    (fun q hq x hx => (hw q hq x hx).pwAt) ?_ hp hg ha
    (fun x hx _ => (hw p hp x hx).not_front)
  intro q hq a φ hφ
  exact (he q hq a φ hφ).trans (wlim_eq tendsto_const_nhds).symm

-- end internal

public theorem Plain.elliptic (h : Plain U D B G T L f)
    {p x ξ} (hp : p ∈ U) (hx : x ∈ B) (hw : PWF (packReg D T) p x ξ) :
    (G x).inv.bil ξ ξ = 0 := /-impl-/
  (h.tr hp).elliptic hx id hw

public theorem Plain.propagate (h : Plain U D B G T L f)
    {p} (hp : p ∈ U) {s t : ℝ} {z : Phase 3} (seg : Segment G s t z B)
    (hw : PWF (packReg D T) p (event s z) (cov (G (event s z)) 0 z.2)) :
    let w := flow G 0 s t z
    PWF (packReg D T) p (event t w) (cov (G (event t w)) 0 w.2) := /-impl-/
  (h.tr hp).propagate seg (fun _ _ => id) hw

end

/-! ## The incoming line distribution -/

variable {U : Set P} {D : Set Pt}

variable [FDReal P] [Fintype κ]

-- begin internal

section
variable {p : P} {x ξ : Pt}

private def launch (G : Pt → Mat 4) (q : Port) :=
  Sky.phase G q.1 (ang q.2)

private def ride (G : Pt → Mat 4) (q : Port) (t : ℝ) :=
  flow G 0 q.time t (launch G q)

private theorem velocity (G : Pt → Mat 4) (q : Port) (t : ℝ) :
    q.l G t = vel (G (q.hit G t)) 0 (ride G q t).2 := by
  rw [Port.l, Port.q, Sky.q, Mat.mv_neg, neg_neg]
  rfl

section
variable (I : Set ℝ) (G : P → Pt → Mat 4) (q : P → Port)

private def track (p : P) (t : ℝ) := (q p).hit (G p) t
private def weight (p : P) (t : ℝ) := ear ((q p).l (G p) t)

private def sample (p : P) (φ : TenF) (t : ℝ) :=
  weight G q p t (φ (track G q p t))

private def line (_ : Unit) (p : P) (φ : TenF) :=
  ∫ t in I ∩ Iic (q p).time, sample G q p φ t

end

open StageRay

section Strung
variable {I : Set ℝ} {G : P → Pt → Mat 4} {q : P → Port} {S : P → TenF → ℝ}
    {L : P → Wave.LinearEq IdS} {f : P → TenF}
section
variable (h : RayLine I U D G q)

section
omit [FDReal P] [Fintype κ]
include h

private theorem time_reg (hp : p ∈ U) : CAt ⊤ (fun p => (q p).time) p :=
  c_head (h.port p hp).fst

private theorem temporal (hp : p ∈ U) (x) (hx : x ∈ D) :
    TemporalAt ⊤ (G p) x where
  smooth := (h.metric (p, x) ⟨hp, hx⟩).comp x (contDiffAt_const.prodMk contDiffAt_id)
  eventually_temporal := (h.x_open.eventually_mem hx).mono (h.temporal p hp)

private theorem launch_reg (hp : p ∈ U) : CAt ⊤ (fun p => launch (G p) (q p)) p := by
  have hp' := h.port p hp
  obtain ⟨hx, hn⟩ := h.vertex p hp
  have hm := CAt.thenPost (contDiffAt_id.prodMk hp'.fst) (h.metric _ ⟨hp, hx⟩)
  exact (c_tail hp'.fst).prodMk (CAt.thenPost (hm.prodMk
    (CAt.thenPost hp'.snd (contDiffAt_ang hn))) ((h.temporal p hp _ hx).skyMom_reg _))

end

include h
section
omit [Fintype κ]

private theorem line_reg (hp : p ∈ U) {t} (ht : t ∈ I ∩ Iic (q p).time) :
    CAt ⊤ (Function.uncurry (track G q)) (p, t) ∧
    CAt ⊤ (Function.uncurry (weight G q)) (p, t) := by
  have seg := h.ray p hp t ht.1 ht.2
  have reg := flow_reg_param (μ := fun _ => 0) le_top seg.flows
    (fun _ hu => h.metric _ ⟨hp, seg.stays _ hu⟩) (fun _ _ => contDiffAt_const)
  have hr : CAt ⊤ (fun z : P × ℝ => ride (G z.1) (q z.1) z.2) (p, t) :=
    CAt.thenPost (contDiffAt_fst.prodMk (((time_reg h hp).comp (p, t) contDiffAt_fst).prodMk
      (contDiffAt_snd.prodMk ((launch_reg h hp).comp (p, t) contDiffAt_fst)))) reg
  have hm : CAt ⊤ (fun z => (q z.1).hit (G z.1) z.2) (p, t) := c_cons contDiffAt_snd hr.fst
  refine ⟨hm, ?_⟩
  have hg : CAt ⊤ (fun z => G z.1 ((q z.1).hit (G z.1) z.2)) (p, t) :=
    CAt.thenPost (contDiffAt_fst.prodMk hm) (h.metric _ ⟨hp, seg.mem⟩)
  have hmet : Temporal (G p ((q p).hit (G p) t)) := h.temporal p hp _ seg.mem
  have hrad : 0 < radicand (G p ((q p).hit (G p) t)) 0 (ride (G p) (q p) t).2 :=
    seg.flows.good.rad
  have hv := CAt.thenPost (hg.prodMk ((CAt.const (0 : ℝ)).prodMk hr.snd))
    (vel_reg hmet hrad)
  have hw := hv.thenPost (ear_reg (vel_pos hmet hrad).ne')
  exact hw.congr (.of_forall fun _ => congrArg ear (velocity ..))

private theorem sample_reg (hp : p ∈ U) {t} (ht : t ∈ I ∩ Iic (q p).time)
    {φ : TenF} (hφ : Test D φ) :
    CAt ⊤ (fun z => sample G q z.1 φ z.2) (p, t) :=
  (line_reg h hp ht).2.clm_apply
    ((line_reg h hp ht).1.thenPost hφ.smooth.contDiffAt)

omit [FDReal P] in
private theorem low_time (hp : p ∈ U) {K} (hc : IsCompact K) (hs : K ⊆ D) :
    ∃ a ∈ I, a < (q p).time ∧ ∀ x ∈ K, a ≤ x 0 := by
  have hs' := insert_subset (h.vertex p hp).1 hs
  obtain ⟨x, hx, hm⟩ := hc.insert (q p).1 |>.exists_isMinOn (insert_nonempty ..)
    (continuous_apply 0).continuousOn
  obtain ⟨a, ha, hlt⟩ := Filter.nonempty_of_mem (f := 𝓝[<] (x 0)) (inter_mem
    (mem_nhdsWithin_of_mem_nhds (h.t_open.mem_nhds (h.time x (hs' hx))))
    self_mem_nhdsWithin)
  change a < x 0 at hlt
  exact ⟨a, ha, hlt.trans_le (hm (mem_insert _ _)), fun y hy =>
    hlt.le.trans (hm (mem_insert_of_mem _ hy))⟩

omit [FDReal P] in
private theorem span (hp : p ∈ U) {a} (ha : a ∈ I) (hlt : a < (q p).time) :
    Icc a (q p).time ⊆ I ∩ Iic (q p).time := by
  intro t ht
  have seg := h.ray p hp a ha hlt.le
  exact ⟨h.time _ (seg.stays t (mem_uIcc.mpr (.inr ht))), ht.2⟩

-- Truncate the line to integrate against any fixed test.

private theorem line_prefix (hp : p ∈ U) {a} (ha : a ∈ I) (hlt : a < (q p).time)
    {φ : TenF} (hφ : Test D φ) (htime : ∀ x ∈ tsupport φ, a ≤ x 0) :
    IntegrableOn (sample G q p φ) (I ∩ Iic (q p).time) ∧
      line I G q () p φ = ∫ t in Icc a (q p).time, sample G q p φ t := by
  have hs := span h hp ha hlt
  have hc : ContinuousOn (sample G q p φ) (Icc a (q p).time) := by
    intro t ht
    exact (CAt.thenPost (contDiffAt_const.prodMk contDiffAt_id)
      (sample_reg h hp (hs ht) hφ)).continuousAt.continuousWithinAt
  have he : ∀ t ∈ (I ∩ Iic (q p).time) \ Icc a (q p).time, sample G q p φ t = 0 := by
    rintro t ⟨⟨_, ht⟩, hn⟩
    have hz : φ (track G q p t) = 0 :=
      not_not.mp fun hne => hn ⟨htime _ (subset_tsupport _ hne), ht⟩
    rw [sample, hz, map_zero]
  have hm := h.t_open.measurableSet.inter (measurableSet_Iic (a := (q p).time))
  exact ⟨(hc.integrableOn_Icc).of_forall_sdiff_eq_zero hm he,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm hs he⟩

private theorem line_smooth {φ : TenF} (hφ : Test D φ) :
    COn ⊤ (fun p => line I G q () p φ) U := by
  intro p hp
  obtain ⟨a, ha, hlt, htime⟩ := low_time h hp hφ.compact hφ.supp
  have hc : ∀ t ∈ uIcc a (q p).time, CAt ⊤ (fun z => sample G q z.1 φ z.2) (p, t) := by
    rw [uIcc_of_le hlt.le]
    exact fun _ ht => sample_reg h hp (span h hp ha hlt ht) hφ
  refine CAt.congr (contDiffAt_intervalIntegral' contDiffAt_const (time_reg h hp) hc) ?_
  filter_upwards [h.p_open.mem_nhds hp,
    (time_reg h hp).continuousAt.eventually (lt_mem_nhds hlt)] with p hp hlt
  change _ = ∫ t in a..(q p).time, sample G q p φ t
  rw [(line_prefix h hp ha hlt hφ htime).2, intervalIntegral.integral_of_le hlt.le,
    integral_Icc_eq_integral_Ioc]

private theorem sample_integrable (hp : p ∈ U) {φ : TenF} (hφ : Test D φ) :
    IntegrableOn (sample G q p φ) (I ∩ Iic (q p).time) := by
  obtain ⟨a, ha, hlt, htime⟩ := low_time h hp hφ.compact hφ.supp
  exact (line_prefix h hp ha hlt hφ htime).1

private theorem line_bounded (hp : p ∈ U) {K} (hc : IsCompact K) (hs : K ⊆ D) :
    Equibounded K (fun _ : Unit => line I G q () p) := by
  obtain ⟨a, ha, hlt, htime⟩ := low_time h hp hc hs
  let J := Icc a (q p).time
  have hw : ContinuousOn (weight G q p) J := by
    intro t ht
    exact (CAt.thenPost (contDiffAt_const.prodMk contDiffAt_id)
      (line_reg h hp (span h hp ha hlt ht)).2).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine ⟨0, max 1 (C * volume.real J), lt_max_of_lt_left zero_lt_one, fun φ hφ r hr _ => ?_⟩
  change ‖line I G q () p φ‖ ≤ _
  rw [(line_prefix h hp ha hlt (hφ.mono hs) (fun _ hx => htime _ (hφ.supp hx))).2]
  have hb t (ht : t ∈ J) : ‖sample G q p φ t‖ ≤ C * r := calc
    _ ≤ ‖weight G q p t‖ * r := ((weight ..).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hr.le _) (norm_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC t ht) hr.nonneg
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hb).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hr.nonneg

end

private theorem line_action : ParamAction U D (line I G q) where
  uniform hφ := uniform_fixed (line_smooth h hφ)
  action _ p hp := {
    add := by
      intro φ ψ hφ hψ
      unfold line
      rw [← integral_add (sample_integrable h hp hφ) (sample_integrable h hp hψ)]
      simp only [sample, Pi.add_apply, map_add]
    smul := by
      intro φ _ r
      unfold line
      rw [← integral_smul]
      simp only [sample, Pi.smul_apply, map_smul]
    bd := line_bounded h hp
  }

/-! ## Wavefront of the incoming line

For locations, passage through the current event must happen arbitrarily nearby
(test vanishing otherwise), hence at the limit. For conormality, on a short
interior time interval the localized Fourier test against the line becomes
an oscillatory integral: use the rapid decay test on a smooth distribution
in one variable (here: constant 1) with a nonstationary phase. -/

private theorem line_location (hp : p ∈ U) (hx : x ∈ D)
    (hw : PWF (packReg D (line I G q)) p x ξ) :
    x 0 ≤ (q p).time ∧ track G q p (x 0) = x := by
  have hf : ∃ᶠ z in 𝓝 (p, x), z.2 0 ≤ (q z.1).time ∧ track G q z.1 (z.2 0) = z.2 := by
    intro hn
    obtain ⟨V, hV, B, hB, hs⟩ := mem_nhds_prod_iff.mp hn
    refine (quick_iff h.p_open h.x_open (line_action h) hp hx hw.1).mpr ?_ hw
    refine ⟨V, hV, B, hB, _, univ_mem, fun m i φ hφ => ⟨0, fun p hp η _ k _ r _ => ?_⟩⟩
    let ψ y := single i (waveTest φ (k • η) r y)
    have ht : Test B ψ := (waveTest_test hφ _ _).clm _
    have he : line I G q () p ψ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht' => ?_
      have hz : ψ (track G q p t) = 0 :=
        not_not.mp fun hn => hs (mk_mem_prod hp (ht.mem hn)) ⟨ht'.2, rfl⟩
      rw [sample, hz, map_zero]
    change k ^ m * ‖line I G q () p ψ‖ ≤ 0
    simp [he]
  have ha := continuous_fst.tendsto (p, x)
  have hb := continuous_snd.tendsto (p, x)
  have hc := ((continuous_apply 0).tendsto x).comp hb
  have hl := le_of_tendsto_of_tendsto_of_frequently hc
    ((time_reg h hp).continuousAt.tendsto.comp ha) (hf.mono fun _ hz => hz.1)
  have hd := (line_reg h hp ⟨h.time x hx, hl⟩).1.continuousAt.tendsto.comp
    (ha.prodMk_nhds hc)
  exact ⟨hl, tendsto_nhds_unique_of_frequently_eq hd hb (hf.mono fun _ hz => hz.2)⟩

omit h in
include κ in
private theorem nonstationary {ψ : P × ℝ → ℝ} {t : ℝ}
    (hs : ∀ᶠ z in 𝓝 (p, t), CAt ⊤ ψ z) (hn : deriv (fun u => ψ (p, u)) t ≠ 0) :
    ∃ M ∈ 𝓝 t, ∃ S ∈ 𝓝 p, ∀ n : ℕ, ∃ m C, ∀ φ : ℝ → ℝ, Test M φ → ∀ B, CBd m φ B →
      ∀ p ∈ S, ∀ k : ℝ, 1 ≤ k → ∀ r,
        k ^ n * ‖∫ u, φ u * Real.cos (k * ψ (p, u) + r)‖ ≤ C * B := by
  have hg (d : ℝ →L[ℝ] ℝ) : Axes.tr d 1 = d 1 := by
    simpa only [Axes.dot_real, one_mul, mul_one] using Axes.tr_dot d 1 1
  have hu : UniformAt (fun _ : Unit => fun _ : ℝ × ℝ => (1 : ℝ)) (0, t) :=
    ⟨_, univ_mem, uniform_fixed (fun _ _ => CAt.const _)⟩
  obtain ⟨V, hV, M, hM, S, hS, H⟩ := rapid_phase (r := .rep) hu.pwAt hs (hg _) hn hu.not_front
  refine ⟨M, hM, S, hS, fun n => ?_⟩
  obtain ⟨m, C, hC⟩ := H n
  refine ⟨m, C, fun φ hφ B hb p hp k hk r => ?_⟩
  have hk' : k ^ n ≤ (1 + |k|) ^ n := by gcongr; linarith only [le_abs_self k]
  refine (mul_le_mul_of_nonneg_right hk' (norm_nonneg _)).trans ?_
  simpa only [Coeff, Weak.seq, probe, smul_eq_mul, mul_one] using
    hC φ hφ B hb 0 (mem_of_mem_nhds hV) p hp () k r 0

private def phase (G : P → Pt → Mat 4) (q : P → Port) (z : (P × Pt) × ℝ) :=
  Axes.dot z.1.2 (track G q z.1.1 z.2)

omit h [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P κ] [FDReal P] [Fintype κ] in
private theorem sample_wave (p : P) (φ : Pt → ℝ) (i : IdS) (η : Pt) (k r t : ℝ) :
    sample G q p (fun x => single i (waveTest φ (k • η) r x)) t =
      sample G q p (fun x => single i (φ x)) t * Real.cos (k * phase G q ((p, η), t) + r) := by
  dsimp only [sample, phase, waveTest]
  rw [Axes.smul_dot, mul_comm (φ _), ← smul_eq_mul, map_smul, map_smul, smul_eq_mul, mul_comm]

omit [Fintype κ] in
private theorem sample_test {M : Set ℝ} {B : Set Pt} {K : Set P}
    (hs : K ⊆ U) (hb : B ⊆ D) (hm : ∀ x ∈ B, x 0 ∈ M)
    (hv : ∀ p ∈ K, ∀ x ∈ B, x 0 ≤ (q p).time)
    {φ : TenF} (hφ : Test B φ) :
    TestFamily K M (fun z => sample G q z.1 φ z.2) := by
  let C := (fun x : Pt => x 0) '' tsupport φ
  have hc : IsCompact C := hφ.compact.image (continuous_apply _)
  have hC : C ⊆ M := image_subset_iff.mpr fun x hx => hm x (hφ.supp hx)
  have hl p t (ht : t ∉ C) : sample G q p φ t = 0 := by
    have hz : φ (track G q p t) = 0 :=
      not_not.mp fun hn => ht ⟨_, subset_tsupport _ hn, rfl⟩
    rw [sample, hz, map_zero]
  refine ⟨?_, C, hc, hC, fun p _ t ht => not_not.mp fun hn => ht (hl p t hn)⟩
  rintro ⟨p, t⟩ ⟨hp, _⟩
  by_cases ht : t ∈ C
  · obtain ⟨x, hx, rfl⟩ := ht
    have hx := hφ.supp hx
    exact sample_reg h (hs hp) ⟨h.time x (hb hx), hv p hp x hx⟩ (hφ.mono hb)
  · exact (CAt.const 0).congr <|
      ((continuous_snd.tendsto (p, t)).eventually (hc.isClosed.isOpen_compl.eventually_mem ht)).mono
        (fun _ hz => hl _ _ hz)

omit [Fintype κ] in
private theorem phase_smooth (hp : p ∈ U) {t : ℝ} (ht : t ∈ I) (hlt : t < (q p).time) (ξ : Pt) :
    ∀ᶠ z in 𝓝 ((p, ξ), t), CAt ⊤ (phase G q) z := by
  have hpa : ContinuousAt (fun z => z.1.1) ((p, ξ), t) := continuousAt_fst.fst
  have hta : ContinuousAt (fun z => z.2) ((p, ξ), t) := continuousAt_snd
  filter_upwards [hpa.eventually (h.p_open.eventually_mem hp),
    hta.eventually (h.t_open.eventually_mem ht),
    hta.eventually_lt ((time_reg h hp).continuousAt.tendsto.comp hpa) hlt]
    with z hp ht hlt
  unfold phase
  simp_rw [← Axes.dotL_apply]
  exact (CAt.clm contDiffAt_fst.snd (Axes.dotL Pt)).clm_apply
    (CAt.thenPost (contDiffAt_fst.fst.prodMk contDiffAt_snd)
      (line_reg h hp ⟨ht, hlt.le⟩).1)

omit [FDReal P] [Fintype κ] in
private theorem phase_nonzero (hp : p ∈ U) {t} (ht : t ∈ I) (hle : t ≤ (q p).time)
    (hn : ξ ⬝ᵥ (q p).l (G p) t ≠ 0) :
    deriv (fun t => phase G q ((p, ξ), t)) t ≠ 0 := by
  let g := G p (track G q p t)
  let m := (ride (G p) (q p) t).2
  have hf := (h.ray p hp t ht hle).flows
  have hc : 0 < clock g 0 m := clock_pos hf.good.metric.temporal hf.good.rad
  have hd : HasDerivAt (track G q p) (clock g 0 m • vel g 0 m) t :=
    ray_deriv hf
  have he : ξ ⬝ᵥ vel g 0 m ≠ 0 := by rw [velocity] at hn; exact hn
  have hw := ((Axes.dotL Pt ξ).hasFDerivAt.comp_hasDerivAt t hd).deriv
  dsimp only [phase]
  simp_rw [← Axes.dotL_apply]
  rw [show (fun t => Axes.dotL Pt ξ (track G q p t)) = _ ∘ track G q p from rfl, hw,
    Axes.dotL_apply, Axes.dot_smul, Axes.dot_pi]
  exact mul_ne_zero hc.ne' he

private theorem line_conormal (hp : p ∈ U) (hx : x ∈ D) (ht : x 0 < (q p).time)
    (hw : PWF (packReg D (line I G q)) p x ξ) :
    ξ ⬝ᵥ (q p).l (G p) (x 0) = 0 := by
  by_contra hn
  have hI := h.time x hx
  obtain ⟨M, hM, R, hR, rapid⟩ := nonstationary (phase_smooth h hp hI ht ξ)
    (phase_nonzero h hp hI ht.le hn)
  obtain ⟨V, hV, Γ, hΓ, hR⟩ := mem_nhds_prod_iff.mp hR
  obtain ⟨r, hr, hrt⟩ := exists_between ht
  obtain ⟨K, hK, hs, hc⟩ := local_compact_nhds
    (inter_mem (inter_mem hV (h.p_open.mem_nhds hp))
      ((time_reg h hp).continuousAt (lt_mem_nhds hrt)))
  let B := D ∩ {x | x 0 ∈ M ∩ Iio r}
  have hB : B ∈ 𝓝 x := inter_mem (h.x_open.mem_nhds hx)
    ((continuous_apply _).continuousAt (inter_mem hM (gt_mem_nhds hr)))
  have hk : K ⊆ U := fun _ hp => (hs hp).1.2
  have hv p (hp : p ∈ K) x (hx : x ∈ B) : x 0 ≤ (q p).time :=
    (lt_trans hx.2.2 (hs hp).2).le
  refine (quick_iff h.p_open h.x_open (line_action h) hp hx hw.1).mpr ?_ hw
  refine ⟨K, hK, B, hB, Γ, hΓ, fun m i φ hφ => ?_⟩
  let ψ (x : Pt) := single i (φ x)
  have hψ : Test B ψ := hφ.clm _
  have ha := sample_test h hk inter_subset_left (fun _ hx => hx.2.1) hv hψ
  obtain ⟨m', C, H⟩ := rapid m
  obtain ⟨b, hb⟩ := ha.cb_bound hc subset_rfl m'
  refine ⟨C * b, fun p hp η he k hk s a => ?_⟩
  have hh := H _ (ha.test hp) b (hb p hp) (p, η) (hR (mk_mem_prod (hs hp).1.1 he)) k hk s
  change k ^ m * ‖line I G q a p (fun x => single i (waveTest φ (k • η) s x))‖ ≤ C * b
  unfold line
  simp_rw [sample_wave]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hh
  intro t ht
  have hz : ψ (track G q p t) = 0 := by
    by_contra hn
    have hx := hψ.mem hn
    exact ht ⟨h.time _ hx.1, hv p hp _ hx⟩
  rw [sample]
  change (weight _ _ _ _ (ψ _)) * _ = _
  rw [hz, map_zero, zero_mul]

end

variable (h : Strung I U D G q S L f)
include h

-- Propagate the solution WF, with only the line WF as an obstacle.

private theorem line_transfer (hp : p ∈ U) :
    Transfer D (G p) (PWF (packReg D (fun _ : Unit => S)) p)
      (PWF (packReg D (line I G q)) p) := by
  have hu := h.p_open
  have hd := h.x_open
  have ha := line_action h.toRayLine
  have hl := pw_packReg ha hu hd
  have hf {p : P} (hp : p ∈ U) {x} (hx : x ∈ D) :
      UniformAt (fun _ : Unit => Function.uncurry f) (p, x) :=
    ⟨_, (hu.prod hd).mem_nhds ⟨hp, hx⟩, uniform_fixed h.rest⟩
  refine transfer hu hd h.action hd subset_rfl h.coeff
    (fun p hp x hx => (hl p hp x hx).add (hf hp hx).pwAt)
    ?_ hp (temporal h.toRayLine hp) (h.prin p hp) ?_
  · intro p hp a φ hφ
    rw [h.eqn p hp φ hφ]
    simp_rw [rate_eq]
    symm
    apply wlim_eq
    apply ((tends_packReg ha hu hd a hp hφ).add_const (∫ x, f p x ⬝ᵥ φ x)).congr
    intro n
    let : Tick := ⟨n⟩
    have hi {v : TenF} (hv : COn ⊤ v D) : Integrable (fun x => v x ⬝ᵥ φ x) :=
      ((hφ.clm (dotCLM IdS).flip).apply_right hv).integrable
    have hi' : COn ⊤ (f p) D :=
      fun x hx => (h.rest (p, x) ⟨hp, hx⟩).comp x (contDiffAt_const.prodMk contDiffAt_id)
    change _ = ∫ x, (packReg D (line I G q) a (p, x) + f p x) ⬝ᵥ φ x
    simp_rw [add_dotProduct]
    exact (integral_add (hi (hl.slice a hp).smooth) (hi hi')).symm
  · intro x hx ξ hw
    exact (Front.of_add hw (hl p hp x hx) (hf hp hx).pwAt).resolve_right
      (hf hp hx).not_front |>.rep (hl p hp x hx)

/-! ## Geometric conclusion -/

omit h [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P κ] [FDReal P] [Fintype κ] in
private theorem arrive {p : P} (he : track G q p (x 0) = x)
    (ht : x 0 = (q p).time) : x = (q p).1 :=
  he.symm.trans (by rw [ht, track, Port.hit, Sky.hit, Sky.ride, flow_self, Sky.event_phase])

/-- A characteristic meeting the source WF must continue to the vertex. -/
private theorem destination (hp : p ∈ U) {t : ℝ} {w : Phase 3}
    (hg : Ray.Good (G p) 0 t w) (hm : event t w ∈ D)
    (hw : PWF (packReg D (line I G q)) p (event t w) (cov (G p (event t w)) 0 w.2)) :
    t ≤ (q p).time ∧ Segment (G p) t (q p).time w D ∧
      event (q p).time (flow (G p) 0 t (q p).time w) = (q p).1 := by
  obtain ⟨hle, he⟩ := line_location h.toRayLine hp hm hw
  change t ≤ (q p).time at hle
  refine ⟨hle, ?_⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨Segment.self hg hm, by rw [flow_self]; exact arrive he rfl⟩
  have hn := line_conormal h.toRayLine hp hm hlt hw
  let z := ride (G p) (q p) t
  have ez : event t z = event t w := he
  have seg := h.ray p hp t (h.time _ hm) hlt.le
  have hz : z.2 ≠ 0 := seg.flows.good.snd_ne
  have vel : (q p).l (G p) t = Ray.vel (G p (event t w)) 0 z.2 :=
    (velocity ..).trans (by rw [← ez]; rfl)
  obtain ⟨a, ha, ew⟩ :=
    phase_same_dir hg.metric.temporal hz hg.snd_ne ez (by rw [← vel]; exact hn)
  have back : Segment (G p) t (q p).time z D := seg.symm
  have hb : flow (G p) 0 t (q p).time z = launch (G p) (q p) := seg.flows.flow_symm
  rw [ew, back.flows.flow_dil ha, hb]
  exact ⟨back.to_dil ha, X.cons_tail (q p).1⟩

end Strung
end

-- end internal

public theorem RayLine.param {I G q} (h : RayLine I U D G q) :
    ParamAction U D (fun (_ : Unit) p φ =>
      ∫ t in I ∩ Iic (q p).time, rate (G p) φ (q p) t) := /-impl-/ by
  simp_rw [rate_eq]
  exact line_action h

/-- Wavefront weak restriction. The last hypothesis expresses availability
of propagation out to a quiet endpoint in each direction of interest. -/
public theorem Strung.front
    {I G q} {S : P → TenF → ℝ} {L f} (h : Strung I U D G q S L f)
    {p x ξ} (hp : p ∈ U) (hx : x ∈ D)
    (hw : PWF (packReg D (fun _ : Unit => S)) p x ξ)
    (he : ∀ z : Phase 3, event (x 0) z = x →
      (∃ r : ℝ, ξ = r • Ray.cov (G p x) 0 z.2) →
        z.2 ≠ 0 →
        ∃ t ≥ x 0, Segment (G p) (x 0) t z D ∧
          let z' := flow (G p) 0 (x 0) t z
          let y := event t z'
          ¬PWF (packReg D (fun _ : Unit => S)) p y (Ray.cov (G p y) 0 z'.2)) :
    ChordFront (G p) D (q p) x ξ := /-impl-/ by
  by_cases source : PWF (packReg D (line I G q)) p x ξ
  · obtain ⟨hle, he⟩ := line_location h.toRayLine hp hx source
    rcases hle.eq_or_lt with ht | ht
    · exact .inl (arrive he ht)
    · exact .inr (.inl ⟨ht, he, line_conormal h.toRayLine hp hx ht source⟩)
  have tr := line_transfer h hp
  obtain ⟨m, hm, a, ha, hξ⟩ := exists_cov_null (h.temporal p hp x hx) hw.1
    (tr.elliptic hx source hw)
  let z : Phase 3 := (X.tail x, m)
  have ez : event (x 0) z = x := X.cons_tail x
  obtain ⟨t, ht, seg, quiet⟩ := he z ez ⟨a, hξ⟩ hm
  have start : PWF (packReg D (fun _ : Unit => S)) p (event (x 0) z)
      (cov (G p (event (x 0) z)) 0 z.2) := by
    rw [ez]
    refine (front_smul_iff (pw_packReg h.action h.p_open h.x_open _ hp _ hx) ha).mp ?_
    rwa [hξ] at hw
  by_contra miss
  refine quiet (tr.propagate seg ?_ start)
  intro r hr
  dsimp only
  intro bad
  -- If propagation meets a source singularity, the same ray
  -- continues to the vertex.
  have first := seg.mono hr
  obtain ⟨hle, last, hend⟩ := destination h hp first.flows.good first.mem bad
  rw [first.flows.flow_trans last.flows] at hend
  apply miss
  rw [uIcc_of_le ht] at hr
  rcases (hr.1.trans hle).eq_or_lt with ht' | ht'
  · rw [← ht', flow_self, ez] at hend
    exact .inl hend
  · exact .inr (.inr ⟨ht', z, ez, first.trans last, hend, a, hξ⟩)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel
