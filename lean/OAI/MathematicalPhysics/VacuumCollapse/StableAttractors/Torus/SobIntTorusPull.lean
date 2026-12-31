module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusField
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntChain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntMult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import Mathlib.MeasureTheory.Function.Jacobian -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv -- internal
import Mathlib.Analysis.Calculus.Deriv.Abs

-- internal

/-!
# Smooth changes of variables on periodic fields, all orders

Pull back a periodic field by a smooth diffeomorphism between Euclidean
open sets, with a smooth compactly supported weight; refold (periodize)
the result. This is bounded in Hˢ for **any** real s. We prove this for
a compact family with the maps, inverses and weights jointly smooth
(`Change`). Specialize to
* a single change of variables (`roll_comp_bound`), or
* a compact family of positive dilations (`roll_dilate_bound`).

Work first on continuous periodic complex scalar fields, targeting a
uniform Fourier estimate `Op`. Strategy:
* integer orders: read as local Hⁿ, use chain and product rules,
  periodize back to Hⁿ on the torus (`op_nat`);
* interpolate directly on this continuous core (`op_nonneg`);
* dualize using that the transpose has the same form (`adj`, `adjoint`,
  `op_all`);
* pass to vector values via scalar projections (`op_vec`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

open Set
open scoped ContDiff

public section
noncomputable section
set_option autoImplicit false
open scoped Accelerate FastAdditive

variable {d : ℕ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : X d → X d} {U : Set (X d)} {φ : X d → ℝ}

-- begin internal

open MeasureTheory Filter
open scoped Topology ComplexConjugate Real

private lemma smooth_det (d : ℕ) :
    ContDiff ℝ ∞ (fun L : X d →L[ℝ] X d => L.det) := by
  change ContDiff ℝ ∞ (fun L : X d →L[ℝ] X d => LinearMap.det L.toLinearMap)
  simp_rw [← LinearMap.det_toMatrix', Matrix.det_apply', LinearMap.toMatrix'_apply]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_prod fun i _ => ?_
  let p : X d →L[ℝ] ℝ := ContinuousLinearMap.proj (σ i)
  let q := ContinuousLinearMap.apply ℝ (X d) (Pi.single i 1 : X d)
  exact (p.comp q).contDiff

-- A smooth family of diffeomorphisms U → V with compactly supported weight.

private structure Change (d : ℕ) where
  I : Set ℝ
  U : Set (X d)
  V : Set (X d)
  g : ℝ → X d → X d
  h : ℝ → X d → X d
  b : ℝ → X d → ℝ
  ci : IsCompact I
  ou : IsOpen U
  ov : IsOpen V
  cg : COn ⊤ (Function.uncurry g) (I ×ˢ U)
  ch : COn ⊤ (Function.uncurry h) (I ×ˢ V)
  mg : ∀ t ∈ I, MapsTo (g t) U V
  mh : ∀ t ∈ I, MapsTo (h t) V U
  hg : ∀ t ∈ I, LeftInvOn (h t) (g t) U
  gh : ∀ t ∈ I, LeftInvOn (g t) (h t) V
  cb : COn ⊤ (Function.uncurry b) (I ×ˢ U)
  k : Set (X d)
  ck : IsCompact k
  ku : k ⊆ U
  supp : ∀ t ∈ I, Function.support (b t) ⊆ k

variable {t : ℝ}

private lemma sliceC {g : ℝ → X d → E} {s : Set (X d)} {I : Set ℝ}
    (h : COn ⊤ (Function.uncurry g) (I ×ˢ s)) (ht : t ∈ I) :
    COn ⊤ (g t) s := fun x hx =>
  (h (t, x) ⟨ht, hx⟩).comp x (contDiffAt_const.prodMk contDiffAt_id)

private lemma det_left {g h : X d → X d} {x : X d}
    (cg : CAt ⊤ g x) (ch : CAt ⊤ h (g x)) (eq : h ∘ g =ᶠ[𝓝 x] id) :
    (fderiv ℝ g x).det ≠ 0 := by
  have e := congrArg ContinuousLinearMap.det (eq.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp x (ch.diff le_top) (cg.diff le_top), fderiv_id] at e
  change LinearMap.det ((fderiv ℝ h (g x)).toLinearMap.comp (fderiv ℝ g x).toLinearMap) =
    LinearMap.det LinearMap.id at e
  rw [LinearMap.det_comp, LinearMap.det_id] at e
  exact right_ne_zero_of_mul_eq_one e

private lemma det_g (a : Change d) (ht : t ∈ a.I) {x} (hx : x ∈ a.U) :
    (fderiv ℝ (a.g t) x).det ≠ 0 :=
  det_left (sliceC a.cg ht x hx) (sliceC a.ch ht _ (a.mg t ht hx))
    (mem_of_superset (a.ou.mem_nhds hx) (a.hg t ht))

private lemma jacC {g : ℝ → X d → X d} {p : ℝ × X d}
    (h : CAt ⊤ (Function.uncurry g) p) :
    CAt ⊤ (fun z : ℝ × X d => (fderiv ℝ (g z.1) z.2).det) p := by
  apply (smooth_det d).contDiffAt.comp p
  apply ContDiffAt.fderiv (n := ∞) (f := fun z : ℝ × X d => g z.1) (g := Prod.snd)
    _ contDiff_snd.contDiffAt (by simp)
  exact h.comp (p, p.2) ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt

private def adj (a : Change d) : Change d where
  I := a.I
  U := a.V
  V := a.U
  g := a.h
  h := a.g
  ci := a.ci
  ou := a.ov
  ov := a.ou
  cg := a.ch
  ch := a.cg
  mg := a.mh
  mh := a.mg
  hg := a.gh
  gh := a.hg
  b t := a.V.indicator fun y => |(fderiv ℝ (a.h t) y).det| * a.b t (a.h t y)
  cb := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have hm := a.mh t ht hy
    have ch := a.ch (t, y) ⟨ht, hy⟩
    have nz := det_left (sliceC a.ch ht y hy) (sliceC a.cg ht _ hm)
      (mem_of_superset (a.ov.mem_nhds hy) (a.gh t ht))
    have j := (jacC ch).abs nz
    have b := (a.cb (t, a.h t y) ⟨ht, hm⟩).comp (t, y) (contDiff_fst.contDiffAt.prodMk ch)
    refine (j.mul b).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually_mem (a.ov.mem_nhds hy)] with z hz
    exact indicator_of_mem hz (fun y => |(fderiv ℝ (a.h z.1) y).det| * a.b z.1 (a.h z.1 y))
  k := (Function.uncurry a.g) '' (a.I ×ˢ a.k)
  ck := (a.ci.prod a.ck).image_of_continuousOn
    (a.cg.continuousOn.mono (Set.prod_mono subset_rfl a.ku))
  ku := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact a.mg t ht (a.ku hx)
  supp := by
    intro t ht y hy
    classical
    rw [Function.mem_support, indicator_apply] at hy
    split_ifs at hy with hv
    · exact ⟨(t, a.h t y), ⟨ht, a.supp t ht (right_ne_zero_of_mul hy)⟩, a.gh t ht hv⟩
    · exact (hy rfl).elim

private def raw (a : Change d) (t : ℝ) (f : X d → E) :=
  fun x => a.b t x • f (a.g t x)

private lemma supp_raw (a : Change d) (ht : t ∈ a.I) (f : X d → E) :
    Function.support (raw a t f) ⊆ a.k :=
  fun _ hx => a.supp t ht (fun e => hx (by simp [raw, e]))

private lemma kc_raw (a : Change d) (ht : t ∈ a.I) (f : X d → E) :
    HasCompactSupport (raw a t f) :=
  .of_support_subset_isCompact a.ck (supp_raw a ht f)

private lemma c_raw (a : Change d) (ht : t ∈ a.I) {f : X d → E} (hc : Continuous f) :
    Continuous (raw a t f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ a.k
  · exact (sliceC a.cb ht x (a.ku hx)).continuousAt.smul
      (hc.continuousAt.comp (sliceC a.cg ht x (a.ku hx)).continuousAt)
  · refine continuousAt_const (y := (0 : E)) |>.congr_of_eventuallyEq ?_
    filter_upwards [a.ck.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact not_not.mp (fun he => hy (supp_raw a ht f he))

private lemma cr (a : Change d) (ht : t ∈ a.I) {f : X d → E} (hc : Continuous f) :
    Continuous (roll (raw a t f)) := continuous_roll (kc_raw a ht f) (c_raw a ht hc)

private lemma sum_raw (a : Change d) (ht : t ∈ a.I) (f : X d → E) (x) :
    Summable (fun k => raw a t f (x+step k)) :=
  summable_of_hasFiniteSupport (finite_roll (kc_raw a ht f) x)

-- Interpolate on the core of continuous periodic functions.

private def ccore (d : ℕ) : Submodule ℂ (D d) where
  carrier := {u | ∃ f, Per f ∧ Continuous f ∧ fc f = u}
  zero_mem' := ⟨0, fun _ _ => rfl, continuous_const, fc_zero⟩
  add_mem' := by
    rintro _ _ ⟨f, p, c, rfl⟩ ⟨g, q, b, rfl⟩
    exact ⟨f+g, p.add q, c.add b, fc_add (integrable_μ c) (integrable_μ b)⟩
  smul_mem' := by
    rintro z _ ⟨f, p, c, rfl⟩
    exact ⟨z • f, p.const_smul z, c.const_smul z, fc_smul z f⟩

private def Op (a : Change d) (s C : ℝ) :=
  ∀ t ∈ a.I, ∀ ⦃f : X d → ℂ⦄, Per f → Continuous f →
    ∀ ⦃r⦄, (tor d).Bd s (fc f) r → (tor d).Bd s (fc (roll (raw a t f))) (C*r)

private def mapD (a : Change d) (t : ℝ) (u : D d) := fc (roll (raw a t (reprD u)))

private lemma core (a : Change d) {s C : ℝ} (h : Op a s C) (ht : t ∈ a.I) :
    (tor d).CoreOp s (tor d) s (ccore d) (mapD a t) C where
  basis_mem i := by
    have su := ((tor d).fast_basis i (d/2+1)).tor_summable (by linarith)
    refine ⟨syn _, ?_, continuous_syn su, fc_syn su⟩
    exact per_syn _
  bd := by
    rintro _ r ⟨f, p, c, rfl⟩ b
    rw [mapD, reprD_fc p c]
    exact h t ht p c b
  add := by
    rintro _ _ ⟨f, p, c, rfl⟩ ⟨g, q, b, rfl⟩
    unfold mapD
    rw [← fc_add (integrable_μ c) (integrable_μ b), reprD_fc (p.add q) (c.add b), reprD_fc p c,
      reprD_fc q b, ← fc_add (integrable_μ (cr a ht c)) (integrable_μ (cr a ht b))]
    refine congrArg fc (funext fun x => Eq.trans (tsum_congr fun k => ?_)
      ((sum_raw a ht f x).tsum_add (sum_raw a ht g x)))
    exact smul_add ..
  smul := by
    rintro z _ ⟨f, p, c, rfl⟩
    unfold mapD
    rw [← fc_smul z f, reprD_fc (p.const_smul z) (c.const_smul z), reprD_fc p c, ← fc_smul]
    refine congrArg fc (funext fun x => Eq.trans (tsum_congr fun k => ?_)
      ((sum_raw a ht f x).tsum_const_smul z))
    exact smul_comm ..

set_option backward.isDefEq.respectTransparency.types false in
private lemma interp (a : Change d) {s r C D θ : ℝ}
    (h : Op a s C) (h' : Op a r D) (hθ : θ ∈ Icc 0 1) :
    Op a (HScale.mix θ s r) (HScale.geom θ C D) := by
  intro t ht f p c r b
  have := ((core a h ht).interp_solid (core a h' ht) hθ).bd ⟨f, p, c, rfl⟩ b
  rwa [mapD, reprD_fc p c] at this

private lemma family_bd {g : ℝ → X d → E} {I : Set ℝ} {K V : Set (X d)}
    (hv : COn ⊤ (Function.uncurry g) (I ×ˢ V)) (m : K ⊆ V)
    (hk : IsCompact (I ×ˢ K)) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t ∈ I, COn n (g t) (interior K) ∧
      ∀ w : List (Fin d), w.length ≤ n → ∀ x ∈ interior K, ‖pds w (g t) x‖ ≤ A := by
  have hc : COn ⊤ (Function.uncurry g) (I ×ˢ K) := fun z hz => hv z ⟨hz.1, m hz.2⟩
  let v (w : ↥(hWords d n)) : List (Unit ⊕ Fin d) := w.val.map Sum.inr
  obtain ⟨C, h⟩ := hk.exists_bound_of_continuousOn
    (continuousOn_pi.mpr fun w => (hc.pds (l := 0) (v w) le_top).continuousOn)
  refine ⟨max 1 C, le_max_left .., fun t ht =>
    ⟨fun x hx => (sliceC hc ht x (interior_subset hx)).lower le_top,
      fun w hw x hx => ?_⟩⟩
  have m : (t, x) ∈ I ×ˢ K := ⟨ht, interior_subset hx⟩
  change ‖pds w (fun z => Function.uncurry g (t, z)) x‖ ≤ _
  rw [pds_right w ((hc _ m).lower le_top)]
  exact (norm_le_pi_norm _ ⟨w, mem_hWords.mpr hw⟩).trans ((h _ m).trans (le_max_right ..))

private lemma family_pull (a : Change d) {K : Set (X d)} (hk : IsCompact K) (m : K ⊆ a.U) :
    ∃ J R, ∀ t ∈ a.I, HPull K (a.g t) (Metric.closedBall 0 R) J := by
  have sub := Set.prod_mono (Subset.refl a.I) m
  obtain ⟨R, hR⟩ := (((a.ci.prod hk).image_of_continuousOn
      (a.cg.continuousOn.mono sub)).isBounded).subset_closedBall 0
  let D (z : ℝ × X d) := (fderiv ℝ (a.g z.1) z.2).det
  have c : ContinuousOn (fun z => (D z)⁻¹) (a.I ×ˢ K) := fun z hz =>
    ((jacC (a.cg z (sub hz))).continuousAt.inv₀
      (det_g a hz.1 (m hz.2))).continuousWithinAt
  obtain ⟨J, hJ⟩ := (a.ci.prod hk).exists_bound_of_continuousOn c
  have im := interior_subset.trans m
  refine ⟨max 0 J, R, fun t ht => hPull_of_det
    (fun x hx => hR ⟨(t, x), ⟨ht, interior_subset hx⟩, rfl⟩)
    ((a.hg t ht).injOn.mono im)
    (fun x hx => (sliceC a.cg ht x (im hx)).lower le_top)
    (le_max_left ..) (fun x hx => ?_)⟩
  rw [← div_le_iff₀ (abs_pos.mpr (det_g a ht (im hx))), one_div, ← abs_inv]
  exact (hJ (t, x) ⟨ht, interior_subset hx⟩).trans (le_max_right ..)

private lemma op_nat (a : Change d) (n : ℕ) : ∃ C, 0 ≤ C ∧ Op a n C := by
  obtain ⟨K, hK, sub, m⟩ := exists_compact_between a.ck a.ou a.ku
  obtain ⟨J, R, pull⟩ := family_pull a hK m
  obtain ⟨A, ha, ba⟩ := family_bd a.cg m (a.ci.prod hK) n
  obtain ⟨B, hb, bb⟩ := family_bd a.cb m (a.ci.prod hK) n
  obtain ⟨C, hc, bc⟩ := roll_bd_fc n a.ck.isBounded
  have b0 := zero_le_one.trans hb
  have chain := mul_nonneg (mul_nonneg (chainCost_nonneg d d n)
    (pow_nonneg (zero_le_one.trans ha) n)) (Real.sqrt_nonneg J)
  have cut : 0 ≤ (1+2*d)^n * B := by positivity
  refine ⟨_, mul_nonneg hc (mul_nonneg cut (mul_nonneg chain (readCost_nonneg d n R))),
    fun t ht f p c r b => ?_⟩
  have hf := b.has.memH_reprD (s := Metric.closedBall 0 R) Metric.isBounded_closedBall
  have bf := b.hNorm_reprD (R := R) subset_rfl
  rw [reprD_fc p c] at hf bf
  obtain ⟨cg, ba⟩ := ba t ht
  obtain ⟨cb, bb⟩ := bb t ht
  have hg := hf.comp_smooth (pull t ht) cg (fun w _ => ba w)
  have hr : MemH n (raw a t f) K := hg.cutoff cb bb
  have hs := supp_raw a ht f
  have su : tsupport (raw a t f) ⊆ interior K :=
    (closure_minimal hs a.ck.isClosed).trans sub
  refine (bc (hr.of_tsupport su) hs).mono ?_
  rw [hr.norm_of_tsupport su, mul_assoc C, mul_assoc (_ * B), mul_assoc _ (readCost ..)]
  refine mul_le_mul_of_nonneg_left ((hg.norm_cutoff cb b0 bb).trans
    (mul_le_mul_of_nonneg_left ?_ cut)) hc
  exact (hf.norm_comp_smooth (pull t ht) cg ha (fun w _ => ba w)).trans
    (mul_le_mul_of_nonneg_left bf chain)

private lemma op_nonneg (a : Change d) {s : ℝ} (hs : 0 ≤ s) : ∃ C, 0 ≤ C ∧ Op a s C := by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  have h := (div_le_one (hs.trans_lt hn)).mpr hn.le
  obtain ⟨C, hC, u⟩ := op_nat a 0
  obtain ⟨D, hD, v⟩ := op_nat a n
  have := interp a u v ⟨by positivity, h⟩
  rw [HScale.mix, Nat.cast_zero, mul_zero, zero_add, div_mul_cancel₀ _ (hs.trans_lt hn).ne'] at this
  exact ⟨_, HScale.geom_nonneg _ hC hD, this⟩

private lemma pair_map (a : Change d) (ht : t ∈ a.I) {f g : X d → ℂ}
    (cf : Continuous f) (cg : Continuous g) (pg : Per g) :
    pair (fc (roll (raw a t f))) (fc g) =
      cvol d • ∫ x in a.U, g x * raw a t f x := by
  let w x := g x * raw a t f x
  have su : Function.support w ⊆ a.k :=
    fun _ hx => supp_raw a ht f (right_ne_zero_of_mul hx)
  have wk : HasCompactSupport w := .of_support_subset_isCompact a.ck su
  rw [pair_fc_fc (memLp_μ (cr a ht cf) 2) (memLp_μ cg 2),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := w) (fun x hx => not_not.mp (fun he => hx (a.ku (su he)))),
      ← integral_roll (f := fun x => g x * raw a t f x)
        ((cg.mul (c_raw a ht cf)).integrable_of_hasCompactSupport wk), pg.mul_roll]
  simp [mul_comm]

private lemma adjoint (a : Change d) (ht : t ∈ a.I) {f g : X d → ℂ}
    (cf : Continuous f) (cg : Continuous g) (pf : Per f) (pg : Per g) :
    pair (fc (roll (raw a t f))) (fc g) =
      pair (fc (roll (raw (adj a) t g))) (fc f) := by
  rw [pair_map a ht cf cg pg, pair_map (adj a) ht cg cf pf]
  have im : a.h t '' a.V = a.U :=
    Subset.antisymm (a.mh t ht).image_subset (fun x hx => ⟨_, a.mg t ht hx, a.hg t ht hx⟩)
  rw [← im, integral_image_eq_integral_abs_det_fderiv_smul volume a.ov.measurableSet
    (fun x hx => ((sliceC a.ch ht x hx).diff le_top).hasFDerivAt.hasFDerivWithinAt)
    (a.gh t ht).injOn]
  congr 1
  refine setIntegral_congr_fun a.ov.measurableSet (fun y hy => ?_)
  simp only [raw, adj, indicator_of_mem hy, a.gh t ht hy, Complex.real_smul, Complex.ofReal_mul]
  ring

private lemma op_all (a : Change d) (s : ℝ) : ∃ C, 0 ≤ C ∧ Op a s C := by
  rcases le_total 0 s with hs|hs
  · exact op_nonneg a hs
  obtain ⟨C, hC, h⟩ := op_nonneg (adj a) (neg_nonneg.mpr hs)
  refine ⟨C, hC, fun t ht f pf cf r b => bd_of_pair_finite fun v hv bv => ?_⟩
  have sv : Summable v := summable_of_hasFiniteSupport hv
  rw [← fc_syn sv, adjoint a ht cf (continuous_syn sv) pf (per_syn _)]
  have bd := h t ht (per_syn v) (continuous_syn sv) (r := 1) (by rw [fc_syn sv]; exact bv)
  rw [mul_one] at bd
  exact bd.tor_pair_le (by rwa [neg_neg])

private lemma op_vec (a : Change d) (s : ℝ) :
    ∃ C, 0 < C ∧ ∀ t ∈ a.I, ∀ ⦃f : X d → E⦄ ⦃r⦄, Bd s f r →
      Bd s (roll (raw a t f)) (C*r) := by
  obtain ⟨C, hC, h⟩ := op_all a s
  refine ⟨C+1, by positivity, fun t ht f r b =>
    bd_of_proj (per_roll _) (cr a ht b.has.cont) (fun L hL => ?_)⟩
  let M := Complex.ofRealCLM.comp L
  change (tor d).Bd s (fc (M ∘ roll (raw a t f))) _
  have eq : M ∘ roll (raw a t f) = roll (raw a t (M ∘ f)) := by
    funext x
    exact (M.map_tsum (sum_raw a ht f x)).trans (tsum_congr fun k => M.map_smul _ _)

  rw [eq]
  exact (h t ht (b.has.per.comp M) (M.continuous.comp b.has.cont)
    (b.proj_unit hL)).mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) b.nonneg)

-- end internal

/-- Pullback by a diffeomorphism in a chart with a compact cutoff,
then periodize. -/
lemma roll_comp_bound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (hU : IsOpen U) (hg : COn ⊤ g U) (hi : InjOn g U)
    (hd : ∀ x ∈ U, Function.Injective (fderiv ℝ g x))
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : X d → E⦄ ⦃r : ℝ⦄, Bd s f r →
      Bd s (roll fun x => φ x • f (g x)) (C * r) := /-impl-/ by
  let V := g '' U
  let h := Function.invFunOn g U
  have left : LeftInvOn h g U := hi.leftInvOn_invFunOn
  obtain ⟨openImage, inv⟩ := inverse_on hU hg le_top hd
  let a : Change d := {
    I := {0}
    U := U
    V := V
    g := fun _ => g
    h := fun _ => h
    b := fun _ => φ
    ci := isCompact_singleton
    ou := hU
    ov := openImage
    cg := fun z hz => (hg _ hz.2).comp z contDiff_snd.contDiffAt
    ch := fun z hz => (inv h left _ hz.2).comp z contDiff_snd.contDiffAt
    mg := fun _ _ => mapsTo_image ..
    mh := fun _ _ => left.mapsTo subset_rfl
    hg := fun _ _ => left
    gh := fun _ _ => left.rightInvOn_image
    cb := fun _ _ => (hc.comp contDiff_snd).contDiffAt
    k := tsupport φ
    ck := hk
    ku := hs
    supp := fun _ _ => subset_closure }
  obtain ⟨C, hC, H⟩ := op_vec (E := E) a s
  exact ⟨C, hC.le, H 0 rfl⟩

lemma roll_dilate_bound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) {I : Set ℝ} (hI : IsCompact I) (hpos : ∀ t ∈ I, 0 < t)
    {φ : ℝ × X d → ℝ} (hc : COn ⊤ φ (I ×ˢ univ))
    {K : Set (X d)} (hK : IsCompact K)
    (hs : ∀ t ∈ I, Function.support (fun x => φ (t, x)) ⊆ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ I, ∀ ⦃f : X d → E⦄ ⦃r : ℝ⦄, Bd s f r →
      Bd s (roll fun x => φ (t, x) • f (t • x)) (C * r) := /-impl-/ by
  let a : Change d := {
    I := I
    U := univ
    V := univ
    g := fun t x => t • x
    h := fun t y => t⁻¹ • y
    b := fun t x => φ (t, x)
    ci := hI
    ou := isOpen_univ
    ov := isOpen_univ
    cg := fun _ _ => (contDiff_fst.smul contDiff_snd).contDiffAt
    ch := fun _ hz => (contDiff_fst.contDiffAt.inv (hpos _ hz.1).ne').smul contDiff_snd.contDiffAt
    mg := fun _ _ _ _ => mem_univ _
    mh := fun _ _ _ _ => mem_univ _
    hg := fun t ht x _ => inv_smul_smul₀ (hpos t ht).ne' x
    gh := fun t ht x _ => smul_inv_smul₀ (hpos t ht).ne' x
    cb := hc
    k := K
    ck := hK
    ku := subset_univ _
    supp := hs }
  exact op_vec a s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
