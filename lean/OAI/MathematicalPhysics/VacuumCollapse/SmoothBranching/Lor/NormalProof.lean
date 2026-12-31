module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Totally normal neighborhoods

Implementation for `GeoAPI`. First invert the exponential in both-point form
`ends : TM → M × M` near zero by the IFT. Locally, in a sufficiently small open `Ω`,
`(x,y) ↦ log x y` can be identified with that inverse:

* uniqueness of geodesic in `Ω` by continuation in time;
* existence if `Ω` also satisfies a convexity barrier, achieved here by small balls in local
  coordinates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.NormalProof

set_option autoImplicit false

open Set Filter
open scoped Topology Matrix ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {M : Mfd 4} {g : Lor M} {U Ω : Set M} {x : M}

@[expose] public def ends (g : Lor M) (U : Set M) (p : Tangent M) : M × M := (p.base, g.exp U p)

/-! ## Identifying log -/

public lemma normal_of_inverse (hg : g.Regular 2 U) (L : M × M → Tangent M)
    (hs : ∀ z ∈ U ×ˢ U, g.Lives U (L z) 1 ∧ ends g U (L z) = z)
    (hu : ∀ p, g.Lives U p 1 → L (ends g U p) = p)
    (hcd : ∀ z ∈ U ×ˢ U, CdAt (M ×ᵐ M) (M.TM hg.reg₂) 1 L z) :
    g.Normal U := by
  have H {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
      g.Lives U (g.log U x y) 1 ∧ g.exp U (g.log U x y) = y := by
    obtain ⟨h1, h2⟩ := hs (x, y) ⟨hx, hy⟩
    have hx' : (L (x, y)).base = x := congrArg Prod.fst h2
    have hL : (⟨x, (L (x, y)).vec⟩ : Tangent M) = L (x, y) := Tangent.ext hx'.symm rfl
    have hex : ∃ v, g.Lives U ⟨x, v⟩ 1 ∧ g.exp U ⟨x, v⟩ = y := by
      use (L (x, y)).vec
      rw [hL]
      exact ⟨h1, congrArg Prod.snd h2⟩
    exact Classical.epsilon_spec hex
  have eq : EqOn (Function.uncurry (g.log U)) L (U ×ˢ U) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨h1, h2⟩ := H hx hy
    have h := hu _ h1
    rw [ends, h2] at h
    exact h.symm
  refine ⟨hg, fun hx hy => (H hx hy).1, ?_, ?_, ?_⟩
  · exact fun hx hy => (H hx hy).2
  · intro p hp
    have hm : ends g U p ∈ U ×ˢ U := ⟨hp.base_mem, hp.pos_mem⟩
    exact (eq hm).trans (hu _ hp)
  · intro x y hx hy
    apply (hcd (x, y) ⟨hx, hy⟩).congr_of_eventuallyEq
    exact eventually_of_mem ((hg.isOpen.prod hg.isOpen).mem_nhds ⟨hx, hy⟩) fun _ hz => eq hz

section Inversion
variable [GeoCore]

/-- Uniqueness by continuation from zero velocity. -/
public lemma unique (hg : g.Regular 2 U) {O : Set (Tangent M)} (hO : IsOpen O)
    (h0 : ∀ x ∈ U, (⟨x, 0⟩ : Tangent M) ∈ O)
    (L : M × M → Tangent M)
    (hc : ContinuousOn L (U ×ˢ U)) (hm : MapsTo L (U ×ˢ U) O)
    (hl : ∀ p ∈ O, g.Lives U p 1 → L (ends g U p) = p)
    (p : Tangent M) (hp : g.Lives U p 1) : L (ends g U p) = p := by
  let I := g.life U p
  have : PreconnectedSpace I := Subtype.preconnectedSpace (g.life_ordConnected U p).isPreconnected
  let z (t : I) := (p.base, g.pos U p t)
  let a (t : I) := (t : ℝ) • p
  have hz (t : I) : z t ∈ U ×ˢ U := ⟨hp.base_mem, Lives.pos_mem t.property⟩
  have hcz : Continuous z := by
    apply continuous_const.prodMk
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (Lives.continuousAt_path t.property hg).comp continuous_subtype_val.continuousAt
  have hca : Continuous a := continuous_subtype_val.smul continuous_const
  have hl' (t : I) (ht : a t ∈ O) : L (z t) = a t := by
    have he : z t = ends g U (a t) := Prod.ext rfl (Lives.exp_smul t.property hg).symm
    rw [he]
    exact hl _ ht (Lives.smul_one t.property)
  have hcl : IsClopen (a ⁻¹' O) := by
    refine ⟨?_, hO.preimage hca⟩
    have he : a ⁻¹' O = {t | L (z t) = a t} := by
      ext t
      exact ⟨hl' t, fun (he : L (z t) = a t) => show a t ∈ O from he ▸ hm (hz t)⟩
    rw [he]
    exact isClosed_eq (hc.comp_continuous hcz hz) hca
  have hn : (a ⁻¹' O).Nonempty := by
    refine ⟨⟨0, hp.zero⟩, ?_⟩
    change (0 : ℝ) • p ∈ O
    have he : (0 : ℝ) • p = ⟨p.base, 0⟩ := Tangent.ext rfl (zero_smul ℝ p.vec)
    rw [he]
    exact h0 _ hp.base_mem
  have hm1 : (⟨1, hp⟩ : I) ∈ a ⁻¹' O := (hcl.eq_univ hn).symm ▸ mem_univ _
  exact (hl' _ hm1).trans (one_smul ℝ p)

lemma normal_of_chart (hg : g.Regular 2 U) (hx : x ∈ U)
    (e : OpenPartialHomeomorph (Tangent M) (M × M))
    (he : (⟨x, 0⟩ : Tangent M) ∈ e.source) (hends : EqOn (ends g U) e e.source)
    (hcd : CdAt (M ×ᵐ M) (M.TM hg.reg₂) 1 e.symm (x, x))
    (hzero : ContinuousAt (fun y => (⟨y, 0⟩ : Tangent M)) x)
    (hb : ∀ W ∈ 𝓝 x, ∃ Ω ⊆ U ∩ W, x ∈ Ω ∧ g.Regular 2 Ω ∧
      ∀ p, g.Lives U p 1 → p.base ∈ Ω → g.exp U p ∈ Ω → g.Lives Ω p 1) :
    ∃ Ω, g.Normal Ω ∧ x ∈ Ω ∧ Ω ⊆ U := by
  have hex : e ⟨x, 0⟩ = (x, x) := (hends he).symm.trans (Prod.ext rfl (hg.exp_zero hx))
  have ht : (x, x) ∈ e.target := hex ▸ e.map_source he
  have hl : g.Lives U (e.symm (x, x)) 1 := by
    rw [← hex, e.left_inv he]
    exact g.lives_zero_vec hx 1
  have hev : ∀ᶠ z in 𝓝 (x, x), (⟨z.1, 0⟩ : Tangent M) ∈ e.source ∧ z ∈ e.target ∧
      CdAt (M ×ᵐ M) (M.TM hg.reg₂) 1 e.symm z ∧ g.Lives U (e.symm z) 1 := by
    have hz : ContinuousAt (fun z : M × M => (⟨z.1, 0⟩ : Tangent M)) (x, x) :=
      hzero.comp (x := (x, x)) continuousAt_fst
    refine Eventually.and (hz.preimage_mem_nhds (e.open_source.mem_nhds he)) ?_
    refine Eventually.and (e.open_target.mem_nhds ht) ?_
    exact (hcd.eventually (Mfd.reg_one _) (Mfd.reg_one _) (by decide)).and
      (hcd.continuousAt.tendsto.eventually (hl.eventually_phase hg))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hev
  obtain ⟨Ω, hsub, hxΩ, hgΩ, hbΩ⟩ := hb (u ∩ v) (inter_mem hu hv)
  have hs : Ω ⊆ U := fun _ hy => (hsub hy).1
  have hΩ : Ω ×ˢ Ω ⊆ u ×ˢ v := fun _ hz => ⟨(hsub hz.1).2.1, (hsub hz.2).2.2⟩
  refine ⟨Ω, normal_of_inverse hgΩ e.symm ?_ ?_ (fun _ hz => (huv (hΩ hz)).2.2.1), hxΩ, hs⟩
  · intro z hz
    obtain ⟨_, hzt, _, hlU⟩ := huv (hΩ hz)
    have hzU := (hends (e.map_target hzt)).trans (e.right_inv hzt)
    have hm : ends g U (e.symm z) ∈ Ω ×ˢ Ω := by rwa [hzU]
    have hlΩ := hbΩ _ hlU hm.1 hm.2
    have heq : ends g Ω (e.symm z) = ends g U (e.symm z) := Prod.ext rfl (hlΩ.pos_mono hg hs).symm
    exact ⟨hlΩ, heq.trans hzU⟩
  · have htΩ : Ω ×ˢ Ω ⊆ e.target := fun _ hz => (huv (hΩ hz)).2.1
    have h0 : ∀ y ∈ Ω, (⟨y, 0⟩ : Tangent M) ∈ e.source :=
      fun y hy => (huv (hΩ (show (y, y) ∈ Ω ×ˢ Ω from ⟨hy, hy⟩))).1
    refine unique hgΩ e.open_source h0 e.symm (e.symm.continuousOn.mono htΩ)
      (fun _ hz => e.map_target (htΩ hz)) ?_
    intro p hp hlΩ
    have heq : ends g U p = ends g Ω p := Prod.ext rfl (hlΩ.pos_mono hg hs)
    rw [← heq, hends hp, e.left_inv hp]

end Inversion

/-! ## Convexity barrier -/

lemma eventually_nonneg {b : V 4} {Q : V 4 × V 4 → ℝ}
    (hq : ∀ y v r, Q (y, r • v) = r ^ 2 * Q (y, v))
    (hc : ∀ v, ContinuousAt Q (b, v))
    (hp : ∀ v, v ≠ 0 → 0 < Q (b, v)) :
    ∀ᶠ y in 𝓝 b, ∀ v, 0 ≤ Q (y, v) := by
  have hs : {b} ×ˢ Metric.sphere 0 1 ⊆ interior (Q ⁻¹' Ioi 0) := by
    rintro ⟨_, v⟩ ⟨rfl, hv⟩
    exact mem_interior_iff_mem_nhds.mpr
      ((hc v).preimage_mem_nhds (Ioi_mem_nhds (hp v (by rintro rfl; simp at hv))))
  obtain ⟨u, w, ho, _, hu, hw, huw⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) isOpen_interior hs
  filter_upwards [ho.mem_nhds (hu (mem_singleton b))] with y hy v
  by_cases hv : v = 0
  · subst v
    simpa using (hq y 0 0).ge
  have hsphere : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 := by
    simp [norm_smul, hv]
  have h : 0 < Q (y, ‖v‖⁻¹ • v) :=
    show (y, ‖v‖⁻¹ • v) ∈ Q ⁻¹' Ioi 0 from interior_subset (huw ⟨hy, hw hsphere⟩)
  rw [hq] at h
  exact (pos_of_mul_pos_right h (sq_nonneg _)).le

@[expose] public def L : V 4 ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv _ _).symm

@[expose] public def radial (b y : V 4) : ℝ := ‖L y - L b‖ ^ 2

lemma radial_cont (b : V 4) : Continuous (radial b) :=
  ((L.continuous.sub continuous_const).norm.pow 2)

/-- Half the second derivative of `radial b` along a curve whose acceleration is
`A position velocity`. -/
@[expose] public def halfSec (A : V 4 → V 4 → V 4) (b y v : V 4) : ℝ :=
  inner ℝ (L y - L b) (L (A y v)) + inner ℝ (L v) (L v)

lemma halfSec_nonneg {b : V 4} {A : V 4 → V 4 → V 4}
    (hq : ∀ y v r, A y (r • v) = (r ^ 2 : ℝ) • A y v)
    (hc : ∀ v, ContinuousAt (Function.uncurry A) (b, v)) :
    ∀ᶠ y in 𝓝 b, ∀ v, 0 ≤ halfSec A b y v := by
  apply eventually_nonneg (Q := Function.uncurry (halfSec A b))
  · intro y v r
    simp only [Function.uncurry, halfSec, hq, map_smul, real_inner_smul_right, real_inner_smul_left]
    ring
  · intro v
    have hy : ContinuousAt (fun z : V 4 × V 4 => L z.1) (b, v) :=
      (L.continuous.comp continuous_fst).continuousAt
    have hv : ContinuousAt (fun z : V 4 × V 4 => L z.2) (b, v) :=
      (L.continuous.comp continuous_snd).continuousAt
    exact ((hy.sub continuousAt_const).inner (L.continuous.continuousAt.comp (hc v))).add
      (hv.inner hv)
  · intro v hv
    simp only [Function.uncurry, halfSec, sub_self, inner_zero_left, zero_add]
    exact real_inner_self_pos.mpr (by simpa only [map_zero] using L.injective.ne hv)

public lemma radial_convex {I : Set ℝ} {b : V 4} {A : V 4 → V 4 → V 4} {p v : ℝ → V 4}
    (hI : Convex ℝ I)
    (hp : ∀ t ∈ I, HasDerivWithinAt p (v t) I t)
    (hv : ∀ t ∈ I, HasDerivWithinAt v (A (p t) (v t)) I t)
    (hn : ∀ t ∈ I, 0 ≤ halfSec A b (p t) (v t)) :
    ConvexOn ℝ I (fun t => radial b (p t)) := by
  have hd (t) (ht : t ∈ I) :
      HasDerivWithinAt (fun s => L (p s) - L b) (L (v t)) I t :=
    (L.hasFDerivAt.comp_hasDerivWithinAt t (hp t ht)).sub_const _
  apply convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun t => 2 * inner ℝ (L (p t) - L b) (L (v t)))
    (f'' := fun t => 2 * halfSec A b (p t) (v t)) hI
  · exact fun t ht => (hd t ht).norm_sq.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).norm_sq.mono interior_subset
  · intro t ht
    have ht' := interior_subset ht
    exact (((hd t ht').inner ℝ (L.hasFDerivAt.comp_hasDerivWithinAt t (hv t ht'))).const_mul
      2).mono interior_subset
  · exact fun t ht => mul_nonneg (by norm_num) (hn t (interior_subset ht))

variable [GeoCore]

lemma barrier_sets (hg : g.Regular 2 U) (hx : x ∈ U)
    (e : OpenPartialHomeomorph M (V 4)) (he : U ⊆ e.source)
    (hc : ∀ p, g.Lives U p 1 →
      ConvexOn ℝ (uIcc 0 1) (fun t => radial (e x) (e (g.pos U p t))))
    (W : Set M) (hW : W ∈ 𝓝 x) :
    ∃ Ω ⊆ U ∩ W, x ∈ Ω ∧ IsOpen Ω ∧
      ∀ p, g.Lives U p 1 → p.base ∈ Ω → g.exp U p ∈ Ω → g.Lives Ω p 1 := by
  let d := e.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hx' : x ∈ d.source := ⟨he hx, trivial⟩
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (d.image_mem_nhds hx'
    (inter_mem (hg.isOpen.mem_nhds hx) hW))
  let f (y) := radial (e x) (e y)
  refine ⟨U ∩ f ⁻¹' Iio (r ^ 2), ?_, ⟨hx, ?_⟩, ?_, ?_⟩
  · rintro y ⟨hy, hfy⟩
    have hball : d y ∈ Metric.ball (d x) r := by
      change ‖d y - d x‖ ^ 2 < r ^ 2 at hfy
      rwa [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le]
    obtain ⟨z, hz, heq⟩ := hb hball
    exact (d.injOn ⟨he hz.1, trivial⟩ ⟨he hy, trivial⟩ heq) ▸ hz
  · change radial _ _ < _
    simpa [radial] using pow_pos hr 2
  · exact ((radial_cont (e x)).comp_continuousOn (e.continuousOn.mono he)).isOpen_inter_preimage
      hg.isOpen isOpen_Iio
  · intro p hp h0 h1
    apply hp.restrict hg
    intro t ht
    refine ⟨(hp.of_mem ht).pos_mem, ?_⟩
    have hzero : radial (e x) (e (g.pos U p 0)) < r ^ 2 := by
      rw [pos_zero]
      exact h0.2
    exact ((((hc p hp).convex_lt (r ^ 2)).ordConnected.uIcc_subset
      ⟨left_mem_uIcc, hzero⟩ ⟨right_mem_uIcc, h1.2⟩) ht).2

/-! ## Inverting the exponential -/

/-- The differential of exp at zero. Vary horizontally along the zero section and vertically
using scaling. -/
public lemma jac_exp_zero (hg : g.Regular 2 U) (hx : x ∈ U) (a b : V 4) :
    jac (M.TM hg.reg₂) M (g.exp U) ⟨x, 0⟩ *ᵥ (vprod _ _ (a, b)) = a + b := by
  have hd := (g.lives_zero_vec hx 1).cdAt_exp_one hg
  rw [show (a, b) = (a, 0) + (0, b) from Prod.ext (add_zero _).symm (zero_add _).symm,
    map_add, Matrix.mulVec_add]
  congr 1
  · have hz : CdAt M (M.TM hg.reg₂) 1 (fun y => ⟨y, 0⟩) x := (M.reg_one x).tangentZero _
    have he : g.exp U ∘ (fun y => ⟨y, 0⟩) =ᶠ[𝓝 x] id :=
      eventually_of_mem (hg.isOpen.mem_nhds hx) fun _ hy => hg.exp_zero hy
    rw [← Tangent.jac_zero_mulVec hg.reg₂ x a, Matrix.mulVec_mulVec, ← jac_comp x hd hz,
      jac_congr he, jac_id, Matrix.one_mulVec]
  · let f (t : ℝ) := t • b
    have hf : HasVelAt (flat 4) f b 0 := by
      apply hasVelAt_flat_iff.mpr
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const b
    let c := Tangent.mk x ∘ f
    have hc : HasVelAt (M.TM hg.reg₂) c (vprod 4 4 (0, b)) 0 := by
      rw [← Tangent.jac_fiber_mulVec hg.reg₂ x (f 0) b]
      exact ((Tangent.cd_fiber hg.reg₂ x _).hasJacAt le_rfl).comp_hasVelAt _ hf
    have h0 : c 0 = ⟨x, 0⟩ := Tangent.ext rfl (zero_smul ℝ b)
    have hl : g.Lives U ⟨x, b⟩ 0 := hg.lives_zero hx
    rw [← h0] at hd ⊢
    refine ((hd.hasJacAt le_rfl).comp_hasVelAt _ hc).unique ?_
    have hv := hl.hasVelAt_pos hg
    rw [flow_zero] at hv
    refine hv.congr_of_eventuallyEq ?_
    filter_upwards [hl.eventually_time hg] with t ht
    exact ht.exp_smul hg

public lemma cdAt_log_of_regular (hN : g.Normal U)
    {k : ℕ∞ω} (hg : g.Regular (k + 1) U) (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    CdAt (M ×ᵐ M) (M.TM hg.reg₂) k (Function.uncurry (g.log U)) (x, y) := by
  let e := hN.expHomeomorph
  have ht : (x, y) ∈ e.target := ⟨hx, hy⟩
  have hl : g.Lives U (e.symm (x, y)) 1 := hN.lives_log hx hy
  have hb : CdAt (M.TM hg.reg₂) M k Tangent.base (e.symm (x, y)) :=
    ((hg.regAt hl.base_mem).of_le (le_self_add.trans le_self_add)).comp_tangentBase hg.reg₂
  have h : CdAt (M.TM hg.reg₂) (M ×ᵐ M) k e (e.symm (x, y)) :=
    hb.prodMk (hl.cdAt_exp hg hk hk')
  refine cdAt_symm (M := M.TM hg.reg₂) (N := M ×ᵐ M) e hk ht h ?_
  have hc : CdAt (M ×ᵐ M) (M.TM hg.reg₂) 1 e.symm (x, y) := hN.cdAt_log hx hy
  have he : e ∘ e.symm =ᶠ[𝓝 (x, y)] id :=
    eventually_of_mem (e.open_target.mem_nhds ht) fun _ hz => e.right_inv hz
  exact Matrix.det_ne_zero_of_right_inverse (jac_left_inv hc (h.of_le hk) he)

lemma exists_of_convex (hg : g.Regular 2 U) (hx : x ∈ U)
    (d : OpenPartialHomeomorph M (V 4)) (hd : U ⊆ d.source)
    (hc : ∀ p, g.Lives U p 1 →
      ConvexOn ℝ (uIcc 0 1) (fun t => radial (d x) (d (g.pos U p t)))) :
    ∃ Ω, g.Normal Ω ∧ x ∈ Ω ∧ Ω ⊆ U := by
  have hb := Tangent.cd_base hg.reg₂ M.reg_one ⟨x, 0⟩
  have hf := (g.lives_zero_vec hx 1).cdAt_exp_one hg
  have h : CdAt (M.TM hg.reg₂) (M ×ᵐ M) 1 (ends g U) ⟨x, 0⟩ := hb.prodMk hf
  have hj : (jac (M.TM hg.reg₂) (M ×ᵐ M) (ends g U) ⟨x, 0⟩).det ≠ 0 := by
    unfold ends
    rw [jac_prodMk hb hf]
    intro he
    obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    obtain ⟨⟨a, b⟩, rfl⟩ := (vprod 4 4).surjective v
    rw [vstack_mulVec, Tangent.jac_base_mulVec, ContinuousLinearEquiv.symm_apply_apply,
      jac_exp_zero hg hx, map_eq_zero_iff _ (vprod 4 4).injective] at he
    have ha : a = 0 := congrArg Prod.fst he
    have hab : a + b = 0 := congrArg Prod.snd he
    rw [ha, zero_add] at hab
    rw [ha, hab] at hv
    exact hv (map_zero _)
  obtain ⟨e, he, he', hcd⟩ := h.local_inverse le_rfl hj
  have hx' : ends g U ⟨x, 0⟩ = (x, x) := Prod.ext rfl (hg.exp_zero hx)
  rw [hx'] at hcd
  refine normal_of_chart hg hx e he he' hcd
    ((M.reg_one x).tangentZero hg.reg₂).continuousAt ?_
  intro W hW
  obtain ⟨Ω, hsub, hxΩ, hopen, hl⟩ := barrier_sets hg hx d hd hc W hW
  exact ⟨Ω, hsub, hxΩ, hg.mono hopen (hsub.trans inter_subset_left), hl⟩

/-! ## Coordinates for the geodesic equation -/

/-- Coordinate acceleration in fixed preferred chart at `a`. -/
@[expose] public def accel (g : Lor M) (a : M) (y v : V 4) : V 4 :=
  -Coord.christApply (M.inChart g.mat (M.chart a)) y v v

variable [ConnectAPI]

omit [GeoCore] in
lemma convex_of_geo
    (hreg : Reg M 2)
    {γ : ℝ → Tangent M} {I : Set ℝ}
    (hγ : g.GeoOn γ I) (hI : Convex ℝ I)
    (hg : ∀ t ∈ I, M.IsMetricAt 1 g.mat (γ t).base)
    (hs : ∀ t ∈ I, (γ t).base ∈ (M.chart x).source)
    (hn : ∀ t ∈ I, ∀ v, 0 ≤ halfSec (accel g x) (M.chart x x) (M.chart x (γ t).base) v) :
    ConvexOn ℝ I (fun t => radial (M.chart x x) (M.chart x (γ t).base)) := by
  let p (t) := M.chart x (γ t).base
  let v (t) := jac M (flat 4) (M.chart x) (γ t).base *ᵥ (γ t).vec
  have hd (t) (ht : t ∈ I) :
      HasDerivWithinAt p (v t) I t ∧ HasDerivWithinAt v (accel g x (p t) (v t)) I t := by
    have he := hγ t ht
    rw [ConnectAPI.hasCov_chart_iff _ (hreg.isChart x) _, ConnectAPI.hasCov_flat_iff,
      Matrix.mulVec_zero, zero_sub] at he
    · exact he.2
    · exact hg t ht
    · exact hs t ht
  exact radial_convex hI (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2)
    (fun t ht => hn t ht _)

public lemma exists_normal (hg : g.Regular 2 U) (hx : x ∈ U) {W : Set M} (hW : W ∈ 𝓝 x)
    (hmet : ∀ y ∈ U, M.IsMetricAt 1 g.mat y)
    (hq : ∀ y v r, accel g x y (r • v) = (r ^ 2 : ℝ) • accel g x y v)
    (hc : ∀ v, ContinuousAt (Function.uncurry (accel g x)) (M.chart x x, v)) :
    ∃ Ω : Set M, g.Normal Ω ∧ x ∈ Ω ∧ Ω ⊆ U ∩ W := by
  let e := M.chart x
  have he : x ∈ e.source := M.mem x
  obtain ⟨B, hB, ho, hxB⟩ := mem_nhds_iff.mp (inter_mem
    (inter_mem (hg.isOpen.mem_nhds hx) hW)
    (inter_mem (e.open_source.mem_nhds he)
      ((e.continuousAt he).preimage_mem_nhds (halfSec_nonneg hq hc))))
  have hb : g.Regular 2 B := hg.mono ho (fun _ hy => (hB hy).1.1)
  have hs : B ⊆ e.source := fun _ hy => (hB hy).2.1
  obtain ⟨Ω, hN, hxΩ, hΩ⟩ := exists_of_convex hb hxB e hs fun p hp =>
    convex_of_geo hg.reg₂ ((hb.geoOn_flow p).mono hp.uIcc_subset) (convex_uIcc ..)
      (fun _ ht => hmet _ (hB (hp.of_mem ht).pos_mem).1.1)
      (fun _ ht => hs (hp.of_mem ht).pos_mem)
      (fun _ ht => (hB (hp.of_mem ht).pos_mem).2.2)
  exact ⟨Ω, hN, hxΩ, fun _ hy => (hB (hΩ hy)).1⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.NormalProof
