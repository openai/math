module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy.PhysicalCoords
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalExtractAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy.PhysicalTractor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VIODE

/-!
# Parallel transport in the radial gauge

Part of AP extraction from a Bondi chart. On each ray we transport
the coordinate-slot tractor fibre (metric `block g`) into a fixed
one (metric `tau`). Two gauges are useful:

* `carry` by parallel transport; the scale tractor then has the
  constant representative −E;
* `dress` by an additional factor G(−w), preserving the
  canonical tractor X so we have a true trivialization of the
  kind used in `Physical.Tractor`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-!
## Handling closed rays and local Bondi hypotheses
-/

section Ray

open Kerr BondiChart _root_.Set _root_.Filter
open scoped Topology

variable {p : Pt} {t : ℝ}

lemma atDepth_self (p : Pt) : atDepth p p.w = p := rfl

lemma cd_atDepth {k : ℕ∞ω} : ContDiff ℝ k (Function.uncurry atDepth) :=
  (contDiff_fst.fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd

lemma hd_atDepth (p : Pt) (t : ℝ) : HasDerivAt (atDepth p) dw t :=
  ((hasDerivAt_const t p.v).prodMk (hasDerivAt_id t)).prodMk (hasDerivAt_const t p.u)

lemma hd_event (hu : p.u ≠ 0) (hw : t < 2) :
    HasDerivAt (event ∘ atDepth p) (depthVec (event (atDepth p t))) t := by
  rw [← fderiv_event_dw (p := atDepth p t) hu hw]
  have d := (cd_event (p := atDepth p t) hu).differentiableAt one_ne_zero
  exact d.hasFDerivAt.comp_hasDerivAt t (hd_atDepth p t)

lemma depth_atDepth (hu : p.u ≠ 0) (hw : p.w < 2) (ht : t < 2) :
    depthVec (event (atDepth p t)) = depthVec (event p) := by
  rw [depthVec, depthVec, ang_event (p := atDepth p t) hu ht, ang_event hu hw]; rfl

variable {P : Pt → Prop}

lemma along_self (hp : Along P p) (hn : 0 ≤ p.w) : P p :=
  (hp p.w (right_mem_Icc.mpr hn)).self_of_nhds hn

lemma along_depth (hp : Along P p) (ht : t ≤ p.w) : Along P (atDepth p t) :=
  fun s hs => hp s ⟨hs.1, hs.2.trans ht⟩

lemma eventually_along (hp : Along P p) (hn : 0 ≤ p.w) : ∀ᶠ q in 𝓝 p, Along P q := by
  have h : ∀ᶠ q in 𝓝 p, ∀ t ∈ uIcc 0 q.w, ∀ᶠ r in 𝓝 (atDepth q t), 0 ≤ r.w → P r := by
    refine Evolution.eventually_uIcc tendsto_const_nhds continuousAt_fst.snd fun t ht => ?_
    rw [uIcc_of_le hn] at ht
    rw [← nhds_prod_eq]
    exact ((cd_atDepth (k := 1)).continuous.tendsto (p, t)).eventually
      (hp t ht).eventually_nhds
  exact h.mono fun _ hq t ht => hq t (Icc_subset_uIcc ht)

/-- The good-ray hypothesis, named for field notation. -/
def Ray (b : BondiChart) (p : Pt) : Prop := b.Good p

namespace Ray

variable {b : BondiChart} (h : Ray b p)
include h

lemma hu : p.u ≠ 0 := h.1
lemma nonneg : 0 ≤ p.w := h.2.1
lemma hw : p.w < 2 := h.2.2.1
lemma xeq : x (event p) = p.w := x_event h.hu h.hw
lemma good : b.GoodAt (event p) := along_self h.2.2.2 h.nonneg
lemma xlt : x (event p) < 2 := h.good.lt

lemma depth (ht : t ∈ Icc 0 p.w) : Ray b (atDepth p t) :=
  ⟨h.hu, ht.1, lt_of_le_of_lt ht.2 h.hw, along_depth h.2.2.2 ht.2⟩

lemma zero : Ray b (atDepth p 0) := h.depth (left_mem_Icc.mpr h.nonneg)

lemma eventually : ∀ᶠ q in 𝓝 p, 0 ≤ q.w → Ray b q := by
  filter_upwards [continuousAt_snd.eventually_ne h.hu,
    continuousAt_fst.snd.eventually_lt continuousAt_const h.hw,
    eventually_along h.2.2.2 h.nonneg]
  exact fun _ hu hw ha hn => ⟨hu, hn, hw, ha⟩

lemma in_ev (hw : 0 < p.w) : ∀ᶠ q in 𝓝 p, Ray b q ∧ 0 < q.w :=
  (h.eventually.and (continuousAt_const.eventually_lt continuousAt_fst.snd hw)).mono
    fun _ hq => ⟨hq.1 hq.2.le, hq.2⟩

end Ray

/-- A patch through a given spin frame, persisting along its radial line. -/
structure Through (f : V 3 → Q) (p : Pt) : Prop where
  patch : Patch f (event p)
  eq : sec f (event p) = p

variable {f : V 3 → Q}

lemma exists_through (hu : p.u ≠ 0) (hw : p.w < 2) : ∃ f, Through f p :=
  (exists_patch hu hw).imp fun _ h => ⟨h.1, h.2⟩

namespace Through

variable (h : Through f p)
include h

lemma hu : p.u ≠ 0 := h.eq ▸ h.patch.hu
lemma hw : p.w < 2 := h.eq ▸ h.patch.hw

lemma localize {R : V 4 → Prop}
    (hp : ∀ᶠ q in 𝓝 p, P q) (he : ∀ q, P q → Through f q → R (event q)) :
    ∀ᶠ z in 𝓝 (event p), R z := by
  have ht := h.patch.tendsto
  rw [h.eq] at ht
  filter_upwards [ht.eventually hp, h.patch.eventually] with z hz hf
  rw [← hf.ev]
  exact he _ hz ⟨by rwa [hf.ev], by rw [hf.ev]⟩

lemma depth (ht : t < 2) : Through f (atDepth p t) := by
  have hu' : (atDepth p t).u ≠ 0 := h.hu
  have ha : ang (event (atDepth p t)) = ang (event p) := by
    rw [ang_event hu' ht, ang_event h.hu h.hw]; rfl
  exact ⟨h.patch.change (x_event_lt hu' ht) ha,
    Prod.ext (Prod.ext rfl (x_event hu' ht))
      ((congrArg f ha).trans (congrArg Prod.snd h.eq))⟩

end Through

end Ray

/-!
## Initial tractor frame
-/

section Initial
open scoped SmoothBranching.VRing

open _root_.Matrix Kerr SmoothBranching.Cartan BondiChart

/-- Bare coframe, normalizing the AP fields at past null infinity. -/
def bare (p : Pt) : Mat 4 4 := Matrix.of fun i j =>
  let ξ : V 4 := Pi.single j 1
  pack (ξ 0, vrow p ξ 1, (vrow p ξ 3).re) i

lemma bare_mul (p : Pt) (ξ : V 4) :
    bare p *ᵥ ξ = pack (ξ 0, vrow p ξ 1, (vrow p ξ 3).re) := by
  have h : IsLinearMap ℝ (fun ξ : V 4 => (ξ 0, vrow p ξ 1, (vrow p ξ 3).re)) := by
    constructor
    · intro u v; rw [(vrow_linear _).map_add]; rfl
    · intro r u
      rw [(vrow_linear _).map_smul]
      exact Prod.ext rfl (Prod.ext rfl (Complex.reCLM.map_smul _ _))
  exact IsLinearMap.ext_single IsLinearMap.mulVec (packL.isLinear.comp h)
    (fun _ => mulVec_single_one ..) ξ

variable {p : Pt}

lemma cd_bare {k : ℕ∞ω} (hu : p.u ≠ 0) (hw : p.w < 2) : ContDiffAt ℝ k bare p := by
  apply contDiffAt_matrix.mpr
  intro i j
  let ξ : V 4 := Pi.single j 1
  have h := contDiffAt_pi.mp (cd_vrow (k := k) hu hw ξ)
  have h' : ContDiffAt ℝ k (fun p => (ξ 0, vrow p ξ 1, (vrow p ξ 3).re)) p :=
    contDiffAt_const.prodMk ((h 1).prodMk (Complex.reCLM.contDiff.comp_contDiffAt p (h 3)))
  exact contDiffAt_pi.mp (packL.contDiff.comp_contDiffAt p h') i

lemma spin6_mid (ρ : ℂ) (v : V 4) :
    spin6 ρ *ᵥ ofMiddle v = ofMiddle (spin4 ρ *ᵥ v) := spin6_tx ..

lemma spin6_X (ρ : ℂ) : spin6 ρ *ᵥ Cartan.X = Cartan.X := by rw [spin6_vec]; vring
lemma spin6_Y (ρ : ℂ) : spin6 ρ *ᵥ Y₀ = Y₀ := by rw [spin6_vec]; vring

lemma split_bare_turn (hu : p.u ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    split (bare (p.turn c)) = spin6 (rot c) * split (bare p) := by
  apply slot_ext
  · rw [← mulVec_mulVec, split_X, split_X, spin6_X]
  · rw [← mulVec_mulVec, split_Y, split_Y, spin6_Y]
  · intro i
    rw [← mulVec_mulVec, split_mid, split_mid, spin6_mid,
      bare_mul, bare_mul, spin4_pack, vrow_turn hu hc, vrow_turn hu hc]
    simp

lemma bare_polar (hu : p.u ≠ 0) (hw : p.w < 2) (ξ : V 4) :
    bare p *ᵥ ξ = pack (ξ 0, AP.dyad p.u (fderiv ℝ ang (event p) ξ),
      fderiv ℝ x (event p) ξ) := by
  rw [bare_mul, vrow_polar hu hw]; rfl

lemma dyad_real {u : Q} (hu : u ≠ 0) {a b : V 3} (ha : n u ⬝ᵥ a = 0) :
    2 * (AP.dyad u a * conj (AP.dyad u b)).re = a ⬝ᵥ b := by
  rw [← Complex.ofReal_inj, ← Complex.add_conj, map_mul, starRingEnd_self_apply,
    dyad_metric hu, ha, Complex.ofReal_zero, zero_mul, sub_zero]

variable {b : BondiChart}

lemma Ray.trivX_initial (h : Ray b p) (h0 : p.w = 0) :
    TrivX (b.h (event p)) (split (bare p)) := by
  refine trivX_split ?_ h.good.metric.det_ne
  apply bil_ext
  intro ξ η
  have ha : n p.u ⬝ᵥ fderiv ℝ ang (event p) ξ = 0 := by
    rw [← ang_event h.hu h.hw, ang_dot_fderiv h.xlt]
  rw [bil_pull, bare_polar h.hu h.hw, bare_polar h.hu h.hw, bil_pack,
    h.good.round (h.xeq.trans h0)]
  simp only [hip, dyad_real h.hu ha]
  rw [mul_comm _ (η 0)]

lemma split_bare_depth (hu : p.u ≠ 0) (hw : p.w < 2) :
    split (bare p) *ᵥ ofMiddle (depthVec (event p)) = R := by
  rw [split_mid, bare_mul, vrow_depthVec hu hw]
  rfl

lemma Ray.scale_initial (h : Ray b p) (h0 : p.w = 0) :
    split (bare p) *ᵥ scaleCoord b.h x (event p) = -E := by
  have hx0 := h.xeq.trans h0
  have dx : fderiv ℝ x (event p) (Pi.single 0 1) = 0 := pd_zero_x h.xlt
  have da : fderiv ℝ ang (event p) (Pi.single 0 1) = 0 := pd_zero_ang h.xlt
  have hg : Coord.gradUp b.h x (event p) = -Pi.single 0 1 := by
    apply ext_bil_right h.good.metric.det_ne
    intro u
    rw [bil_neg_right, h.good.round hx0 u (Pi.single 0 1), dx, da, dotProduct_zero,
      Pi.single_eq_same, mul_zero, zero_add, one_mul, add_zero, neg_neg]
    rw [Coord.gradUp, bil, mulVec_inv_mulVec₀ h.good.metric.det_ne, dotProduct_comm]
    exact covX_dot ..
  have hm : metricTrace (b.h (event p)) 0 = 0 := by simp [metricTrace]
  simp only [scaleCoord, h.good.hessian hx0, hx0, zero_smul, add_zero, hm, neg_zero,
    zero_div, zero_add, hg, linMid.map_neg]
  rw [mulVec_neg, split_mid, bare_polar h.hu h.hw, Pi.single_eq_same, dx, da,
    (dyad_linear _).map_zero, E]

end Initial

/-!
## Matrix parallel transport

`tends_fund`: convergence of fundamental matrices with parameters.
Also need covariance under change of parameter/time along a ray
(`fund_reparam`).
-/

section Fundamental

open _root_.Filter _root_.Set
open scoped Topology

variable {n : ℕ}

/-- Fundamental matrix with multiplication on right. -/
def fund (A : ℝ → Mat n n) : ℝ → Mat n n :=
  (odeC (fun y => y.2 * A y.1)).flow 0 1

variable {A : ℝ → Mat n n} {t : ℝ}

lemma fund_zero (A : ℝ → Mat n n) : fund A 0 = 1 := Evolution.flow_self ..

def matMul : Mat n n →L[ℝ] Mat n n →L[ℝ] Mat n n := matrixMulB

private lemma continuous_matMul (ha : ∀ u ∈ uIcc 0 t, ContDiffAt ℝ 1 A u) :
    ContinuousOn (fun u => matMul.flip (A u)) (uIcc 0 t) :=
  matMul.flip.continuous.comp_continuousOn fun u hu =>
    (ha u hu).continuousAt.continuousWithinAt

private lemma lives (ha : ∀ u ∈ uIcc 0 t, ContDiffAt ℝ 1 A u) :
    (odeC (fun y => y.2 * A y.1)).Lives 0 1 t := by
  obtain ⟨γ, e, h⟩ := exists_homogeneous_ode isPreconnected_uIcc
    (continuous_matMul ha) left_mem_uIcc 1
  refine ⟨γ, fun u hu => ⟨?_, h u hu⟩, e⟩
  exact contDiffAt_snd.matrix_mul ((ha u hu).comp (u, γ u) contDiffAt_fst)

lemma hd_fund (ha : ∀ u ∈ uIcc 0 t, ContDiffAt ℝ 1 A u) :
    HasDerivAt (fund A) (fund A t * A t) t :=
  Evolution.Good.hasDerivAt (odeC_good _) (lives ha)

lemma hd_mul_fund (X : Mat n n) (ha : ∀ u ∈ uIcc 0 t, ContDiffAt ℝ 1 A u) :
    HasDerivAt (fun u => X * fund A u) (X * fund A t * A t) t := by
  simpa only [zero_mul, zero_add, ← mul_assoc] using
    (hasDerivAt_const t X).matrix_mul (hd_fund ha)

lemma via_fund {F : ℝ → Mat n n} (ha : ∀ u ∈ uIcc 0 t, ContDiffAt ℝ 1 A u)
    (hF : ∀ u ∈ uIcc 0 t, HasDerivAt F (F u * A u) u) :
    F 0 * fund A t = F t := by
  refine unique_homogeneous_ode (γ := fun u => F 0 * fund A u) isPreconnected_uIcc
    (continuous_matMul ha) ?_ (fun u hu => (hF u hu).hasDerivWithinAt)
    left_mem_uIcc (by simp [fund_zero]) right_mem_uIcc
  exact fun u hu => (hd_mul_fund _ fun w hw => ha w
    (uIcc_subset_uIcc left_mem_uIcc hu hw)).hasDerivWithinAt

lemma fund_reparam {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0)
    (ha : ∀ u ∈ uIcc 0 t, ContDiffAt ℝ 1 A (f u)) :
    fund (fun u => deriv f u • A (f u)) t = fund A (f t) := by
  have e : fund A (f 0) = 1 := by rw [h0, fund_zero]
  rw [← one_mul (fund _ t), ← e]
  refine via_fund (F := fund A ∘ f) ?_ ?_
  · exact fun u hu => (hf.deriv' (n := 1)).contDiffAt.smul
      ((ha u hu).comp u ((hf.of_le (by decide)).contDiffAt))
  · intro u hu
    have h : ∀ w ∈ uIcc 0 (f u), ContDiffAt ℝ 1 A w := by
      intro w hw
      obtain ⟨r, hr, rfl⟩ := intermediate_value_uIcc hf.continuous.continuousOn
        (show w ∈ uIcc (f 0) (f u) by rwa [h0])
      exact ha r (uIcc_subset_uIcc left_mem_uIcc hu hr)
    rw [mul_smul_comm]
    exact (hd_fund h).scomp u (hf.differentiable (by decide) u).hasDerivAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {l : Filter ι} {k : ℕ∞ω}

@[elab_without_expected_type]
lemma tends_mm {fs gs : ι → E → Mat n n} {f g : E → Mat n n} {x : E}
    (hf : TendsCAt k l fs f x) (hg : TendsCAt k l gs g x) :
    TendsCAt k l (fun i y => fs i y * gs i y) (fun y => f y * g y) x :=
  (hf.prodMk hg).post (contDiffAt_fst.matrix_mul contDiffAt_snd)

variable [CompleteSpace E]

lemma tends_fund {Bs : ι → E × ℝ → Mat n n} {B : E × ℝ → Mat n n} {p : E}
    (hk : 1 ≤ k) (hk' : k ≠ ω) (h : ∀ u ∈ uIcc 0 t, TendsCAt k l Bs B (p, u)) :
    TendsCAt k l (fun i z => fund (fun u => Bs i (z.1, u)) z.2)
      (fun z => fund (fun u => B (z.1, u)) z.2) (p, t) := by
  let rhs (B : E × ℝ → Mat n n) (p : E) (y : ℝ × Mat n n) := y.2 * B (p, y.1)
  have hl : (odeC (rhs B p)).Lives 0 1 t :=
    lives (A := fun u => B (p, u)) fun u hu =>
      ((h u hu).contDiffAt.of_le hk).comp u (contDiffAt_const.prodMk contDiffAt_id)
  have hv u (hu : u ∈ uIcc 0 t) (m) :
      TendsCAt k l (fun i => Function.uncurry (rhs (Bs i)))
        (Function.uncurry (rhs B)) (p, u, m) :=
    tends_mm (tendsCAt_snd (p := (p, u, m))).snd
      (((tendsCAt_fst (p := (p, u, m))).prodMk tendsCAt_snd.fst).andThen (h u hu))
  have ht := tendsCAt_odeC_param (v := rhs B) (w := fun i => rhs (Bs i))
    hl hk hk' (fun u hu => hv u hu _)
  exact ((tendsCAt_fst (p := (p, t))).prodMk ((tendsCAt_fixed (c := 0)).prodMk
    ((tendsCAt_fixed (c := 1)).prodMk tendsCAt_snd))).andThen ht

end Fundamental

/-!
## Radial tractor transport
-/

section Carry

open _root_.Matrix SmoothBranching.Cartan BondiChart _root_.Set _root_.Filter

def coeff (b : BondiChart) (p : Pt) : Mat 6 6 :=
  evalOne (nominal b.h (event p)) (depthVec (event p))

def convey (A : Pt → Mat 6 6) (p : Pt) : Mat 6 6 :=
  split (bare (atDepth p 0)) * fund (A ∘ atDepth p) p.w

/-- Map to fixed tractor fibre, by parallel transport on rays. -/
def carry (b : BondiChart) : Pt → Mat 6 6 := convey (coeff b)

/-- Same, but incorporating a correction to preserve tractor X. -/
def dress (b : BondiChart) (p : Pt) : Mat 6 6 := G (-p.w) * carry b p

variable {p : Pt} {b : BondiChart}

lemma carry_self (b : BondiChart) (h0 : p.w = 0) :
    carry b p = split (bare p) := by
  have e : atDepth p 0 = p := by rw [← h0, atDepth_self]
  rw [carry, convey, e, h0, fund_zero, mul_one]

lemma dress_self (b : BondiChart) (h0 : p.w = 0) :
    dress b p = split (bare p) := by
  rw [dress, carry_self b h0, h0, neg_zero, G_zero, one_mul]

lemma carry_turn (b : BondiChart) (hu : p.u ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    carry b (p.turn c) = spin6 (rot c) * carry b p := by
  have eq : coeff b ∘ atDepth (p.turn c) = coeff b ∘ atDepth p := by
    ext1 t
    change coeff b ((atDepth p t).turn c) = coeff b (atDepth p t)
    rw [coeff, event_turn (p := atDepth p t) hc]
    rfl
  have e : split (bare (atDepth (p.turn c) 0)) =
      spin6 (rot c) * split (bare (atDepth p 0)) :=
    split_bare_turn (p := atDepth p 0) hu hc
  rw [carry, convey, eq, e, mul_assoc]
  rfl

lemma dress_turn (b : BondiChart) (hu : p.u ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    dress b (p.turn c) = spin6 (rot c) * dress b p := by
  rw [dress, dress, carry_turn b hu hc, ← mul_assoc (spin6 _), spin6_G, mul_assoc]
  rfl

variable {ι : Type*} {l : Filter ι} {k : ℕ∞ω}

lemma cd_atDepth_right (p : Pt) : ContDiff ℝ k (atDepth p) :=
  cd_atDepth.comp (contDiff_const.prodMk contDiff_id)

lemma tends_convey {As : ι → Pt → Mat 6 6} {A : Pt → Mat 6 6}
    (hk : 1 ≤ k) (hk' : k ≠ ω) (hu : p.u ≠ 0)
    (h : ∀ t ∈ uIcc 0 p.w, TendsCAt k l As A (atDepth p t)) :
    TendsCAt k l (fun i => convey (As i)) (convey A) p := by
  have hc : ContDiffAt ℝ k (fun p => split (bare (atDepth p 0))) p :=
    cd_split ((cd_bare (p := atDepth p 0) hu zero_lt_two).comp (f := fun p => atDepth p 0) p
      (cd_atDepth.comp (contDiff_id.prodMk contDiff_const)).contDiffAt)
  have hf := tends_fund (p := p) (t := p.w) hk hk' fun t ht =>
    (cd_atDepth.contDiffAt (x := (p, t))).tendsCAt.andThen (h t ht)
  exact tends_mm hc.tendsCAt
    (((tendsCAt_id (x := p)).prodMk tendsCAt_fst.snd).andThen hf)

lemma cd_carry (hk : 1 ≤ k) (hk' : k ≠ ω) (hu : p.u ≠ 0)
    (h : ∀ t ∈ uIcc 0 p.w, ContDiffAt ℝ k (coeff b) (atDepth p t)) :
    ContDiffAt ℝ k (carry b) p :=
  (tends_convey (l := pure ()) hk hk' hu (fun t ht => (h t ht).tendsCAt)).contDiffAt

lemma cd_coeff (hu : p.u ≠ 0) (hw : p.w < 2)
    (hc : ContDiffAt ℝ (k + 2) b.h (event p)) (hd : (b.h (event p)).det ≠ 0) :
    ContDiffAt ℝ k (coeff b) p :=
  (cd_evalOne (cd_nominal hc hd) (cd_depthVec (x_event_lt hu hw))).comp
    (f := event) p (cd_event hu)

namespace Ray

variable (h : Ray b p)
include h

lemma coeff_cd : ContDiffAt ℝ 4 (coeff b) p :=
  cd_coeff h.hu h.hw h.good.metric.contDiffAt h.good.metric.det_ne

lemma carry_cd : ContDiffAt ℝ 4 (carry b) p :=
  cd_carry (by decide) (by decide) h.hu (by
    rw [uIcc_of_le h.nonneg]; exact fun _ ht => (h.depth ht).coeff_cd)

lemma carry_diff : DifferentiableAt ℝ (carry b) p :=
  h.carry_cd.differentiableAt (by decide)

lemma dress_cd : ContDiffAt ℝ 4 (dress b) p :=
  (cd_G contDiffAt_fst.snd.neg).matrix_mul h.carry_cd

lemma hd_carry : HasDerivAt (carry b ∘ atDepth p) (carry b p * coeff b p) p.w := by
  exact hd_mul_fund (A := coeff b ∘ atDepth p) (split (bare (atDepth p 0))) (by
    rw [uIcc_of_le h.nonneg]
    exact fun t ht => ((h.depth ht).coeff_cd.of_le (by decide)).comp t
      (cd_atDepth_right p).contDiffAt)

lemma hd_carry_depth {t : ℝ} (ht : t ∈ Icc 0 p.w) :
    HasDerivAt (carry b ∘ atDepth p) (carry b (atDepth p t) * coeff b (atDepth p t)) t :=
  (h.depth ht).hd_carry

lemma fd_carry_dw : fderiv ℝ (carry b) p dw = carry b p * coeff b p :=
  (h.carry_diff.hasFDerivAt.comp_hasDerivAt p.w (hd_atDepth p p.w)).unique h.hd_carry

end Ray

end Carry

/-!
## Geometry of the transported frame on Bondi rays

* `carry` preserves the tractor pairings
* `carry` maps the radial direction to the fixed tractor R, X to X+wR
  (this is where we use affine gauge)
* hence `dress` also preserves X
* the scale tractor is parallel, hence carried into the constant tractor −E
-/

section Transport

open _root_.Filter _root_.Set _root_.Matrix SmoothBranching.Cartan BondiChart
open scoped Topology

lemma endpoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousAt f 0)
    (h : ∀ s ∈ Ioc 0 t, HasDerivAt f 0 s) :
    f t = f 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  have hf : ∃ᶠ s in 𝓝 0, s ∈ Ioc 0 t := by
    rw [← mem_closure_iff_frequently, closure_Ioc ht.ne]
    exact left_mem_Icc.mpr ht.le
  refine tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hc (hf.mono fun s hs => ?_)
  have hb := (convex_Ioc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (fun u hu => (h u hu).hasDerivWithinAt)
    (fun _ _ => norm_zero.le) hs (right_mem_Ioc.mpr ht)
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hb

namespace Ray

variable {b : BondiChart} {p : Pt} (h : Ray b p)
include h

lemma parallel {v : ℝ → V 6} (hc : ContinuousAt v 0)
    (hv : ∀ t ∈ Ioc 0 p.w, HasDerivAt v (-(coeff b (atDepth p t) *ᵥ v t)) t) :
    carry b p *ᵥ v p.w = split (bare (atDepth p 0)) *ᵥ v 0 := by
  rw [← carry_self b (p := atDepth p 0) rfl]
  have hc' : ContinuousAt (carry b ∘ atDepth p) 0 := h.zero.hd_carry.continuousAt
  refine endpoint h.nonneg (hc'.matrix_mulVec hc) fun t ht => ?_
  have d := (h.hd_carry_depth (Ioc_subset_Icc_self ht)).matrix_mulVec (hv t ht)
  rwa [mulVec_neg, ← mulVec_mulVec, Function.comp_apply, add_neg_cancel] at d

lemma coeff_depth : coeff b p *ᵥ ofMiddle (depthVec (event p)) = 0 := by
  have hn : bil (b.h (event p)) (depthVec (event p)) (depthVec (event p)) = 0 :=
    (h.good.cross _).trans neg_zero
  rw [coeff, eval_nominal_mid, hn, h.good.radial, zero_smul, zero_smul, sub_zero, sub_zero,
    h.good.affine, linMid.map_zero]

/-- In affine gauge we can write down all parallel tractors
in the span of X and the radial direction. -/
lemma affine (a c : ℝ) :
    carry b p *ᵥ (a • Cartan.X + (c - a * p.w) • ofMiddle (depthVec (event p))) =
      a • Cartan.X + c • R := by
  let r := ofMiddle (depthVec (event p))
  have er {t} (ht : t < 2) : r = ofMiddle (depthVec (event (atDepth p t))) := by
    rw [depth_atDepth h.hu h.hw ht]
  let v t := a • Cartan.X + (c - a * t) • r
  have d t : HasDerivAt v (-(a • r)) t := by
    simpa only [mul_one, neg_smul] using
      ((((hasDerivAt_id' t).const_mul a).const_sub c).smul_const r).const_add (a • Cartan.X)
  refine (h.parallel (d 0).continuousAt ?_).trans ?_
  · intro t ht
    have h' := h.depth (Ioc_subset_Icc_self ht)
    have : coeff b (atDepth p t) *ᵥ v t = a • r := by
      unfold v
      rw [er (t := t) h'.hw, mulVec_add, mulVec_smul, mulVec_smul,
        h'.coeff_depth, smul_zero, add_zero, coeff, eval_nominal_X]
    rw [this]; exact d t
  · unfold v
    rw [mul_zero, sub_zero, er zero_lt_two, mulVec_add, mulVec_smul, mulVec_smul,
      split_X, split_bare_depth h.zero.hu h.zero.hw]

lemma carry_R : carry b p *ᵥ ofMiddle (depthVec (event p)) = R := by
  simpa using h.affine 0 1

lemma carry_X : carry b p *ᵥ Cartan.X = Cartan.X + p.w • R := by
  simpa using h.affine 1 p.w

variable [CurvatureAPI]

lemma triv : Triv (b.h (event p)) (carry b p) := by
  let A := coeff b ∘ atDepth p
  let C := carry b ∘ atDepth p
  let L (t) := matMul (A t)ᵀ + matMul.flip (A t)
  let z := event ∘ atDepth p
  have ha : ContinuousOn A (Icc 0 p.w) := fun t ht =>
    ((h.depth ht).coeff_cd.continuousAt.comp (hd_atDepth p t).continuousAt).continuousWithinAt
  have hl : ContinuousOn L (Icc 0 p.w) :=
    (matMul.continuous.comp_continuousOn ha.matrix_transpose).add
      (matMul.flip.continuous.comp_continuousOn ha)
  let F t := SmoothBranching.pull tau (C t)
  let H t := block (b.h (z t))
  refine ⟨unique_homogeneous_ode (γ := F) (δ := H) isPreconnected_Icc hl ?_ ?_
    (left_mem_Icc.mpr h.nonneg) ?_ (right_mem_Icc.mpr h.nonneg), h.good.metric.det_ne⟩
  · intro t ht
    have c : HasDerivAt C (C t * A t) t := h.hd_carry_depth ht
    have d := (c.matrix_transpose.matrix_mul (hasDerivAt_const _ tau)).matrix_mul c
    rw [mul_zero, add_zero, transpose_mul] at d
    change HasDerivWithinAt F ((A t)ᵀ * F t + F t * A t) _ t
    simpa only [F, SmoothBranching.pull, Matrix.mul_assoc] using d.hasDerivWithinAt (s := Icc 0 p.w)
  · intro t ht
    have ht' := h.depth ht
    have hg := ht'.good.metric.of_le (show (1 : ℕ∞ω) ≤ 6 by decide)
    have d := ((cd_block hg.contDiffAt).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (hd_event h.hu (t := t) ht'.hw)
    rw [nominal_metric hg] at d
    exact d.hasDerivWithinAt
  · change SmoothBranching.pull tau (carry b (atDepth p 0)) = _
    rw [carry_self b rfl]
    exact (h.zero.trivX_initial rfl).pull

lemma trivX : TrivX (b.h (event p)) (dress b p) := by
  refine ⟨h.triv.post (G_ortho _), ?_⟩
  rw [dress, ← mulVec_mulVec, h.carry_X, ← G_X, mulVec_mulVec, G_neg_mul, one_mulVec]

omit [CurvatureAPI] in
lemma dress_sec_cd {f} (hf : Through f p) :
    ContDiffAt ℝ 4 (dress b ∘ sec f) (event p) :=
  ContDiffAt.comp _ (by rw [hf.eq]; exact h.dress_cd) hf.patch.cd

lemma trivX_sec (hw : 0 < p.w) {f} (hf : Through f p) :
    ∀ᶠ z in 𝓝 (event p), TrivX (b.h z) (dress b (sec f z)) :=
  hf.localize (h.in_ev hw) fun q hq hqf => by rw [hqf.eq]; exact hq.1.trivX

open Kerr (x contDiffAt_x)

omit [CurvatureAPI] in
lemma diff_scale : DifferentiableAt ℝ (scaleCoord b.h x) (event p) :=
  diff_scaleCoord (h.good.metric.of_le (by decide)) (contDiffAt_x h.xlt)

variable [GeometryAPI]

lemma parallel_scale (hw : 0 < p.w) (ξ : V 4) :
    evalOne (nominal b.h (event p)) ξ *ᵥ scaleCoord b.h x (event p) +
      fderiv ℝ (scaleCoord b.h x) (event p) ξ = 0 := by
  obtain ⟨f, hf⟩ := exists_through h.hu h.hw
  have he : event p ∈ einClosure b.h x 0 := by
    refine subset_closure (mem_interior_iff_mem_nhds.mpr ?_)
    refine hf.localize (h.in_ev hw) fun q hq _ => ?_
    have hx : 0 < x (event q) := by rw [hq.1.xeq]; exact hq.2
    refine ⟨hx.ne', ?_⟩
    rw [mul_zero, zero_smul]
    exact hq.1.good.ricci hx
  have hD := parallel_scaleCoord
    (framed_trivX (h.dress_sec_cd hf) (h.trivX_sec hw hf)) (contDiffAt_x h.xlt) he
  rw [add_comm, fderiv_apply_eq_sum_pd, evalOne, sum_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_mulVec, ← smul_add, ← Cartan.D, hD, Pi.zero_apply, smul_zero]

lemma carry_scale : carry b p *ᵥ scaleCoord b.h x (event p) = -E := by
  have hc : ContinuousAt (scaleCoord b.h x ∘ event ∘ atDepth p) 0 :=
    h.zero.diff_scale.continuousAt.comp (f := event ∘ atDepth p)
      (hd_event h.hu zero_lt_two).continuousAt
  refine (h.parallel hc ?_).trans (h.zero.scale_initial rfl)
  intro t ht
  have h' := h.depth (Ioc_subset_Icc_self ht)
  rw [coeff, Function.comp_apply, Function.comp_apply,
    neg_eq_of_add_eq_zero_right (h'.parallel_scale ht.1 _)]
  exact h'.diff_scale.hasFDerivAt.comp_hasDerivAt t (hd_event h.hu (t := t) h'.hw)

end Ray

end Transport

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy
