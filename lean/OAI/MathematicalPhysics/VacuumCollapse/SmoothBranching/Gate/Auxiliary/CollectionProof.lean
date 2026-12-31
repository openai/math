module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.Collection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateAuxiliaryRamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Station geometry facts

Proofs of `CollectionAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary

set_option autoImplicit false

noncomputable section

open Cone.Extensions Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise NNReal

/-!
## Lipschitz causal paths

Escape was formulated using Lipschitz paths and derivative conditions.
To interface with station dynamics we convert to the `Lor` definition.
-/

section

open MeasureTheory

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {p : ℝ → V 4} {L : ℝ≥0}

lemma causalOn {g : Lor (flat 4)}
    (hp : LipschitzWith L p)
    (hd : ∀ t v, HasDerivAt p v t → g.causal (p t) v) :
    g.CausalOn p univ := by
  refine ⟨hp.continuous.continuousOn, ?_⟩
  intro f a b hab _ hf
  change V 4 → ℝ at f
  have cd : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f (p t) :=
    fun t ht => (cdAt_iff_contDiffAt (flat 4) line).mp (hf t ht).cdAt
  have ac : AbsolutelyContinuousOnInterval (f ∘ p) a b := by
    have loc : LocallyLipschitzOn (Icc a b) (f ∘ p) := by
      intro t ht
      obtain ⟨K, s, hs, hs'⟩ := (cd t ht).exists_lipschitzOnWith
      exact ⟨_, p ⁻¹' s, mem_nhdsWithin_of_mem_nhds (hp.continuous.continuousAt hs),
        hs'.comp hp.lipschitzOnWith (fun _ h => h)⟩
    rw [← uIcc_of_le hab] at loc
    obtain ⟨_, lip⟩ := loc.exists_lipschitzOnWith_of_compact isCompact_uIcc
    exact lip.absolutelyContinuousOnInterval
  change (f ∘ p) a ≤ (f ∘ p) b
  rw [← sub_nonneg, ← ac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hab
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hp.ae_differentiableAt_real] with t hd' ht
  have hf' := ((cd t ht).differentiableAt one_ne_zero).hasFDerivAt
  rw [(hf'.comp_hasDerivAt t hd'.hasDerivAt).deriv]
  have nonneg := (hf t ht).nonneg _ (hd t _ hd'.hasDerivAt)
  rw [jac_mulVec] at nonneg
  exact nonneg

lemma time_of_lipschitz
    (hp : LipschitzWith L p)
    (hd : ∀ t v, HasDerivAt p v t → v 0 = 1)
    (t : ℝ) : p t 0 = t + p 0 0 := by
  let proj : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have ac : AbsolutelyContinuousOnInterval (proj ∘ p) 0 t :=
    (proj.lipschitzWith.comp hp).lipschitzOnWith.absolutelyContinuousOnInterval
  change (proj ∘ p) t = t + (proj ∘ p) 0
  rw [← sub_eq_iff_eq_add, ← ac.integral_deriv_eq_sub]
  calc
    _ = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hp.ae_differentiableAt_real] with s hs _
      rw [(proj.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv]
      exact hd _ _ hs.hasDerivAt
    _ = t := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

end

lemma attractsTo {g : V 4 → Mat 4 4} {R : Region} {rays : Set ((ℝ → V 4) × ℝ)}
    {d : V 4 → ℝ}
    (hc : Collects g R.K rays)
    (hd : ∀ γ χ, (γ, χ) ∈ rays → ∀ x ∈ R.K, |d x| ≤ dist x (γ (x 0))) :
    AttractsTo R (fun x => (Cone.ofSlice (g x)).causal) d := by
  rintro p ⟨L, hp⟩ hK hv
  have cp : (Lor.ofSlice g).CausalOn p univ :=
    causalOn hp (fun _ _ h => (hv _ _ h).2)
  let q := p ∘ (fun t => t - p 0 0)
  have cq : (Lor.ofSlice g).CausalOn q univ :=
    cp.reparam (mapsTo_univ _ _) (continuousOn_id.sub continuousOn_const)
      (fun _ _ _ _ h => sub_le_sub_right h _)
  have tq (t) : q t 0 = t := by
    change p (t - p 0 0) 0 = t
    rw [time_of_lipschitz hp (fun _ _ h => (hv _ _ h).1), sub_add_cancel]
  obtain ⟨γ, χ, hγ, lim⟩ := hc q cq tq (fun _ => hK _)
  have lim' : Tendsto (fun t => d (q t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) lim
    simpa only [Real.norm_eq_abs, tq] using hd γ χ hγ (q t) (hK _)
  simpa only [q, id_eq, Function.comp_def, add_sub_cancel_right] using
    lim'.comp (tendsto_atTop_add_const_right _ (p 0 0) tendsto_id)

/-!
## Realization by a region

We embed the quotient into a Euclidean space, in which the given
periodic set is compact; then take a smooth defining function.
-/

lemma step_eq (P : ℝ) : (Pi.single 0 P : V 4) = tx P 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma circleMap {P : ℝ} (hP : 0 < P) :
    ∃ s : ℝ → ℂ, ContDiff ℝ ∞ s ∧ Function.Periodic s P ∧
      ∀ x y, s x = s y → ∃ n : ℤ, x = y + n • P := by
  let c := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  refine ⟨fun t => Complex.exp (↑(t / P) * c), ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun t => Complex.exp (Complex.ofRealCLM (t / P) * c))
    fun_prop
  · intro t
    dsimp only
    rw [add_div, div_self hP.ne', Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]
    exact Complex.exp_periodic _
  · intro x y he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    change _ = _ + (n : ℂ) * c at hn
    rw [← add_mul] at hn
    have e : x / P = y / P + n := by exact_mod_cast mul_right_cancel₀ hc hn
    refine ⟨n, ?_⟩
    rw [(div_eq_iff hP.ne').mp e, add_mul, div_mul_cancel₀ _ hP.ne', zsmul_eq_mul]

lemma exists_region {P : ℝ} {K : Set (V 4)} (hP : 0 < P) (hc : IsClosed K)
    (hp : Function.Periodic (fun x => x ∈ K) (tx P 0))
    (hb : ∃ C, ∀ x ∈ K, ‖sp x‖ ≤ C) :
    ∃ R : Region, R.period = P ∧ R.K = K := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨s, cs, ps, hs⟩ := circleMap hP
  let Q : V 4 → ℂ × V 3 := fun x => (s (x 0), sp x)
  have cQ : ContDiff ℝ ∞ Q :=
    (cs.comp (txCLE 3).symm.contDiff.fst).prodMk (txCLE 3).symm.contDiff.snd
  have pQ : Function.Periodic Q (tx P 0) := by
    intro x
    change (s (x 0 + P), sp x + sp (tx P 0)) = _
    rw [ps, sp_tx, add_zero]
  let K' := {x ∈ K | x 0 ∈ Icc 0 P}
  have hK : IsCompact K' := by
    have h : IsCompact (Icc 0 P) := isCompact_Icc
    refine ((h.prod (isCompact_closedBall (0 : V 3) C)).image
      (txCLE 3).continuous).of_isClosed_subset ?_ ?_
    · exact hc.inter (isClosed_Icc.preimage (continuous_apply 0))
    · exact fun x hx => ⟨(x 0, sp x), ⟨hx.2, mem_closedBall_zero_iff.mpr (hb _ hx.1)⟩, tx_sp x⟩
  have hQ (x) : Q x ∈ Q '' K' ↔ x ∈ K := by
    constructor
    · rintro ⟨y, hy, he⟩
      change (s (y 0), sp y) = (s (x 0), sp x) at he
      obtain ⟨h, h'⟩ := Prod.mk.inj he
      obtain ⟨n, hn⟩ := hs _ _ h
      have e : y = x + n • tx P 0 := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hn
        · rw [Pi.add_apply, Pi.smul_apply, tx_succ, Pi.zero_apply, smul_zero, add_zero]
          exact congrFun h' j
      exact (hp.zsmul n x).mp (e ▸ hy.1)
    · intro hx
      obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hP (x 0) 0
      refine ⟨_, ⟨(hp.zsmul n x).mpr hx, ?_⟩, pQ.zsmul n x⟩
      simpa using Ico_subset_Icc_self hn
  obtain ⟨f, hf, cf, hpos⟩ := (hK.image cQ.continuous).isClosed.isOpen_compl
    |>.exists_contDiff_support_eq (n := ⊤)
  have eq (x) : 0 ≤ -f (Q x) ↔ x ∈ K := by
    have h0 : 0 ≤ f (Q x) := (hpos (mem_range_self _)).1
    have : f (Q x) ≤ 0 ↔ f (Q x) = 0 := ⟨fun h => h.antisymm h0, le_of_eq⟩
    rw [Right.nonneg_neg_iff, this, ← not_ne_iff, ← Function.mem_support, hf, mem_compl_iff,
      not_not, hQ]
  refine ⟨⟨fun x => -f (Q x), ∅, P, hP, ?_, (cf.comp cQ).neg,
    C, fun x hx => hb x ((eq x).mp hx)⟩, rfl, Set.ext eq⟩
  rw [step_eq]
  exact pQ.comp (fun z => -f z)

/-!
## Temporal boundary signs persist uniformly
-/

lemma robust {G : RadGraph} {g : V 4 → Mat 4 4} {P : ℝ}
    (hP : 0 < P) (hp : Function.Periodic g (tx P 0))
    (hc : Continuous g) (hs : ∀ x, Sliced (g x))
    (hG : G.Reg 1 univ) (pG : Function.Periodic G.gap (tx P 0))
    (h : ∀ x, G.gap x = 0 → (Cone.ofSlice (g x)).temporal (grad G.gap x)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : V 4, |G.gap x| ≤ ε →
      ∀ m, Sliced m → dist m (g x) < ε →
        (Cone.ofSlice m).temporal (grad G.gap x) := by
  let q x d := Sliced (d + g x) → (Cone.ofSlice (d + g x)).temporal (grad G.gap x)
  have pq : Function.Periodic q (tx P 0) := by
    intro x
    funext d
    unfold q
    rw [hp, ← grad_translate, show (fun y => G.gap (y + tx P 0)) = G.gap from funext pG]
  have hq (x) (hx : G.gap x = 0) : ∀ᶠ z in 𝓝 (x, 0), q z.1 z.2 := by
    let S := {z : V 4 × Mat 4 4 | Sliced (z.2 + g z.1)}
    let l := 𝓝[S] (x, 0)
    have h1 : Tendsto Prod.fst l (𝓝 x) :=
      continuousAt_fst.continuousWithinAt
    have h2 : Tendsto Prod.snd l (𝓝 0) :=
      continuousAt_snd.continuousWithinAt
    have hm : Tendsto (fun z => z.2 + g z.1) l (𝓝 (g x)) := by
      simpa only [zero_add, Function.comp_def] using h2.add (hc.continuousAt.tendsto.comp h1)
    have hm' : ∀ᶠ z in l, Sliced (z.2 + g z.1) := self_mem_nhdsWithin
    have cd := hG.cd_gap_zero trivial hx
    have hp' : ContinuousAt (grad G.gap) x := by
      apply continuousAt_pi.mpr
      intro i
      exact (cd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    have cone := hm.cone_ofSlice (hs x) (hm'.mono (fun _ hm => hm.isSymm))
    exact eventually_nhdsWithin_iff.mp
      (cone.eventually_temporal (hp'.tendsto.comp h1) (h x hx))
  obtain ⟨ε, hε, h⟩ := hG.uniform_collar_prod hP pG pq hq
  refine ⟨ε, hε, ?_⟩
  intro x hx m hm hd
  have h' := h x hx (m - g x) (by rw [dist_zero_right, ← dist_eq_norm]; exact hd.le)
  unfold q at h'
  rw [sub_add_cancel] at h'
  exact h' hm

public theorem makeCollectionAPI : CollectionAPI where
  attractsTo := attractsTo
  exists_region := exists_region
  sphere_tolerance := by
    intro g P r hP hp hc hs hr h
    obtain ⟨ε, hε, h'⟩ := robust hP hp hc hs (RadGraph.reg_const hr)
      (RadGraph.periodic_gap_const P r)
      (fun x hx => by rw [RadGraph.grad_gap_const]; exact h x (sub_eq_zero.mp hx))
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [← RadGraph.grad_gap_const r]
    apply h'
    rw [RadGraph.gap_const, hx, sub_self, abs_zero]
    exact hε.le

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.Auxiliary.makeCollectionAPI

/-!
## Gate cutoffs

From attraction on an outflow subregion of the collar (with margins),
set up a plateau region supporting the gate argument.
-/

public theorem exists_gateChoice {Γ G : RadGraph}
    {g : V 4 → Mat 4 4} {P r b s v a : ℝ} {src : ℝ → V 4}
    (hP : 0 < P) (hr : 0 < r) (hb : r ≤ b) (hv : 0 < v)
    (hΓ : Γ.Reg 1 univ)
    (hlo : ∀ t z, rad z = 1 → r ≤ Γ.r (t, z))
    (hG : G.Reg ∞ univ) (pG : Function.Periodic G.gap (tx P 0))
    (hub : ∀ t z, rad z = 1 → G.r (t, z) ≤ s)
    (near : ∀ t z, rad z = 1 → G.r (t, z) ≤ Γ.r (t, z) + v / 2)
    (hp : Function.Periodic g (tx P 0)) (cg : Continuous g) (sg : ∀ x, Sliced (g x))
    (strict : ∀ x, G.gap x = 0 → (Cone.ofSlice (g x)).temporal (grad G.gap x))
    (hs : ∀ t, r ≤ rad (sp (src t)) ∧ G.gap (src t) ≤ 0)
    (ha : 0 < a)
    (hc : Collects g {x : V 4 | r - a ≤ rad (sp x) ∧ G.gap x ≤ a} {(src, 0)}) :
    ∃ R, GateChoice P g src {x : V 4 | r ≤ rad (sp x) ∧ Γ.gap x ≤ 0} v b R ∧
      ∀ x : V 4, r ≤ rad (sp x) → G.gap x ≤ 0 → R.rho x = 1 := by
  obtain ⟨ε, hε, ht⟩ :=
    robust hP hp cg sg (hG.of_le (by decide)) pG strict
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hr (lt_min hε (lt_min (half_pos hv) ha)))
  simp only [lt_min_iff] at hδ'
  obtain ⟨hdr, hde, hdv, hda⟩ := hδ'
  obtain ⟨u, hu⟩ := (RadGraph.reg_const (k := ∞) hr).exists_ramp (by decide) le_rfl
    (RadGraph.periodic_gap_const P r) (neg_lt_zero.mpr hδ)
    (fun _ _ _ => (neg_neg δ).trans_lt hdr)
  obtain ⟨w, hw⟩ := hG.exists_ramp (by decide) le_rfl pG hδ
    (fun _ _ h => neg_zero.trans_lt (hG.pos trivial h))
  let ρ := fun x => 2 * (u x - w x) - 1
  have inBand {x} (hx : 0 ≤ ρ x) :
      r - rad (sp x) < δ ∧ G.gap x < δ := by
    dsimp [ρ] at hx
    have hi : -δ < (RadGraph.const r).gap x := by
      by_contra! h
      linarith only [hx, hu.zero h, hw.nonneg x]
    rw [RadGraph.gap_const] at hi
    refine ⟨by linarith only [hi], ?_⟩
    by_contra! h
    linarith only [hx, hw.one h, hu.le_one x]
  let R : Region := {
    rho := ρ
    inflow := {x | rad (sp x) < r}
    period := P
    period_pos := hP
    periodic := by
      rw [step_eq]
      intro x
      dsimp [ρ]
      rw [hu.per, hw.per]
    smooth := (contDiff_const.mul (hu.cd.sub hw.cd)).sub contDiff_const
    bounded := by
      refine ⟨δ + s, fun x hx => (norm_le_rad _).trans ?_⟩
      exact (sub_le_iff_le_add.mp (inBand hx).2.le).trans
        (add_le_add le_rfl (hub _ _ (rad_angle _)))
  }
  have plateau (x) (hi : r ≤ rad (sp x)) (ho : G.gap x ≤ 0) : ρ x = 1 := by
    have hi' : 0 ≤ (RadGraph.const r).gap x := sub_nonneg.mpr hi
    dsimp [ρ]
    rw [hu.one hi', hw.zero ho]
    norm_num
  refine ⟨R, ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, plateau⟩
  · intro x hx
    obtain ⟨hi, ho⟩ := inBand hx
    have hnear : G.r (RadGraph.base x) ≤ Γ.r (RadGraph.base x) + v / 2 :=
      near _ _ (rad_angle _)
    apply hΓ.mem_thickening hr hlo hv (hi.trans (hdv.trans (half_lt_self hv)))
    rw [RadGraph.gap] at ho ⊢
    linarith only [ho, hnear, hdv]
  · intro x _ hx
    exact lt_of_lt_of_le hx hb
  · refine ⟨ε, hε, ?_⟩
    intro x _ hx m hm hm' z hz
    by_cases hz' : z = 0
    · rw [hz', map_zero]
    have hi : 0 ≤ (RadGraph.const r).gap x := sub_nonneg.mpr (le_of_not_gt hx)
    have ui : fderiv ℝ u x = 0 := hu.fderiv_zero (fun h => hi.not_gt h.2)
    have wo : 0 ≤ fderiv ℝ w x z := by
      by_cases h : G.gap x ∈ Ioo 0 δ
      · have hh : |G.gap x| ≤ ε :=
          (abs_of_pos h.1).trans_le (h.2.trans hde).le
        have hpos := ht x hh m hm hm' z hz hz'
        obtain ⟨c, hc, e⟩ := hw.deriv h
        rw [e, smul_apply, smul_eq_mul, fderiv_apply_eq_sum_pd]
        rw [dotProduct_comm] at hpos
        exact mul_nonneg hc hpos.le
      · rw [hw.fderiv_zero h]
        exact le_rfl
    have du := hu.cd.differentiable (by decide) x
    have dw := hw.cd.differentiable (by decide) x
    change fderiv ℝ (fun y => 2 * (u - w) y - 1) x z ≤ 0
    rw [fderiv_sub_const, fderiv_const_mul (du.sub dw), fderiv_sub du dw, ui,
      smul_apply, smul_eq_mul, zero_sub,
      neg_apply]
    linarith only [wo]
  · intro t
    change 0 ≤ ρ _
    rw [plateau _ (hs t).1 (hs t).2]
    exact zero_le_one
  · have hc' : Collects g R.K {(src, 0)} := by
      intro p cp tp hp
      apply hc p cp tp
      intro t
      obtain ⟨hi, ho⟩ := inBand (hp t)
      exact ⟨by linarith only [hi, hda], (ho.trans hda).le⟩
    apply attractsTo hc'
    intro γ χ hγ x _
    have : γ = src := congrArg Prod.fst (show (γ, χ) = _ from hγ)
    rw [this, abs_of_nonneg dist_nonneg]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary
