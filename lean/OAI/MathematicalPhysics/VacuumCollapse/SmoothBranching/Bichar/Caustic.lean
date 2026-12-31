module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.DiscreteSubset

/-!
# Vertical crossings and caustics

Propagation and projection of isotropic pencils. See Hb1.1, Ce4.4,
and vertical transversality as in visible-paper B3.4.
We work directly with variations in six-dimensional phase space, rather
than a separate formalism for screen Jacobi fields.

* `Pencil.isolated`: Bad times are isolated. `Pencil.cross_test`:
  For a two-plane, at rank one there is a minor giving a simple crossing.
* `Plane.monotone_pair`: Monotonicity for a Lagrangian reference plane on
  an interval of regular projection. Resolve a variation's position in
  that plane; a scalar symplectic pairing is strictly decreasing when
  the variation is independent of the plane (mod radial), assuming
  it belongs to the taut kernel and the interval is nontrivial.
* `Plane.no_return`: Thus after a vertical crossing of the variation,
  its coordinates move away from zero, even on infinite intervals.
* `Plane.detection`: Detecting functionals by verticals.
* `Through.conformal_region`: Locality including the linearized propagation.
* Nonconjugacy (lens property): e.g. `Plane.lens`, `Lives.lens_sub`.
* `plane_menu`: Five-time menu for simultaneous regular projections.

As usual, in the geometric descriptions we have in mind rays living on
intervals of slice time, and phase points with nonzero momentum.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open SmoothBranching.Extensions

open _root_.Set _root_.Filter ContinuousLinearMap
open Function (Injective)
open scoped _root_.Matrix Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Met} {s t u : ℝ} {e : Phase}

/-! ## Symplectic derivative -/

lemma dtaut_radial (e v : Phase) : dtaut (radial e) v = taut e v := by
  simp [dtaut, radial, taut]

lemma dtaut_vertical {v : Phase} (hv : v.1 = 0) (w : Phase) :
    dtaut v w = v.2 ⬝ᵥ w.1 := by simp [dtaut, taut, hv]

open Module (finrank)

lemma inj_iff_surj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (A : E →L[ℝ] F)
    (hd : finrank ℝ E = finrank ℝ F) :
    Injective A ↔ Function.Surjective A :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) hd

lemma clm_dual_finrank [FiniteDimensional ℝ E] :
    finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
  rw [← LinearMap.toContinuousLinearMap.finrank_eq]
  exact Subspace.dual_finrank_eq

lemma bijective_dtaut : Function.Bijective dtautB := by
  have hi : Injective dtautB := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have he (w : Phase) : v.2 ⬝ᵥ w.1 - w.2 ⬝ᵥ v.1 = 0 :=
      congrArg (fun L : Phase →L[ℝ] ℝ => L w) hv
    exact Prod.ext (by simpa using he (0, v.1)) (by simpa using he (v.2, 0))
  exact ⟨hi, (inj_iff_surj _ clm_dual_finrank.symm).mp hi⟩

lemma Lives.back_phaseD (h : Lives g s e t) (v : Phase) :
    phaseD (ray g) t (ray g s e t) s (phaseD (ray g) s e t v) = v := by
  rw [← comp_apply, h.comp_phaseD (lives_refl h.start), phaseD_self, id_apply]

lemma Lives.bijective_phaseD (h : Lives g s e t) :
    Function.Bijective (phaseD (ray g) s e t) := by
  have hi := Function.LeftInverse.injective h.back_phaseD
  exact ⟨hi, (inj_iff_surj _ rfl).mp hi⟩

lemma Lives.phaseD_eq_radial (h : Lives g s e t) (v : Phase) (c : ℝ) :
    phaseD (ray g) s e t v = c • radial (ray g s e t) ↔ v = c • radial e := by
  rw [← h.phaseD_radial, ← map_smul, h.bijective_phaseD.1.eq_iff]

/-! ## Foot projection -/

/-- Position part of the linear ray propagation. -/
def footD (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Phase →L[ℝ] V 3 :=
  (fst ℝ _ _).comp (phaseD (ray g) s e t)

lemma footD_apply (g : Met) (s : ℝ) (e : Phase) (t : ℝ) (v : Phase) :
    footD g s e t v = (phaseD (ray g) s e t v).1 := rfl

lemma footD_self (g : Met) (s : ℝ) (e : Phase) :
    footD g s e s = fst ℝ _ _ := by rw [footD, phaseD_self, comp_id]

lemma Lives.footD_dot (h : Lives g s e t) (v : Phase) :
    (ray g s e t).2 ⬝ᵥ footD g s e t v = taut e v := h.taut_ray v

lemma Lives.footD_radial (h : Lives g s e t) :
    footD g s e t (radial e) = 0 := by
  rw [footD_apply, h.phaseD_radial]
  rfl

lemma Lives.footD_deriv (h : Lives g s e t) :
    HasDerivAt (footD g s e)
      ((fst ℝ _ _).comp
        ((fderiv ℝ (fun y => field g (t, y)) (ray g s e t)).comp (phaseD (ray g) s e t))) t :=
  (compL ℝ Phase Phase (V 3) (fst ℝ _ _)).hasFDerivAt.comp_hasDerivAt t h.deriv_phaseD_ray

lemma fld_fst_vert (h : (s, e) ∈ domain g) (q : V 3) :
    (fderiv ℝ (fun y => field g (s, y)) e (0, q)).1 =
      fderiv ℝ (vel (g (tx s e.1))) e.2 q := by
  have hd : DifferentiableAt ℝ (fun y => field g (s, y)) e :=
    ((cd1_field h).differentiableAt one_ne_zero).comp e
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hr := prod_right hd.fst q
  rw [hd.hasFDerivAt.fst.fderiv] at hr
  exact hr

lemma Lives.footD_cross (h : Lives g s e t) {v : Phase} (hv : footD g s e t v = 0)
    (hn : ∀ c : ℝ, v ≠ c • radial e) :
    (phaseD (ray g) s e t v).2 ⬝ᵥ _root_.deriv (footD g s e) t v < 0 := by
  let q := (phaseD (ray g) s e t v).2
  have hv' : phaseD (ray g) s e t v = (0, q) := Prod.ext hv rfl
  rw [h.footD_deriv.deriv, comp_apply, comp_apply, hv', coe_fst', fld_fst_vert h.finish]
  refine vert_twist h.finish.1.sliced h.finish.2 fun c hc => hn c ((h.phaseD_eq_radial ..).mp ?_)
  exact Prod.ext (by simpa [radial] using congrArg Prod.fst hv') hc

lemma Lives.pair_vertical (h : Lives g s e t) {v : Phase} (hv : footD g s e t v = 0)
    (w : Phase) :
    (phaseD (ray g) s e t v).2 ⬝ᵥ footD g s e t w = dtaut v w := by
  rw [footD_apply] at hv
  rw [← h.symplectic, dtaut_vertical hv, footD_apply]

lemma Lives.vertical_contact (h : Lives g s e t) {v : Phase} (hv : footD g s e t v = 0) :
    taut e v = 0 := by rw [← h.footD_dot, hv, dotProduct_zero]

/-- A fixed nonradial variation has nonzero position part at all nearby punctured times. -/
lemma Lives.eventually_nonvertical (h : Lives g s e t) {v : Phase}
    (hn : ∀ c : ℝ, v ≠ c • radial e) :
    ∀ᶠ u in 𝓝[≠] t, footD g s e u v ≠ 0 := by
  have hd := (apply ℝ (V 3) v).hasFDerivAt.comp_hasDerivAt t
    h.footD_deriv.differentiableAt.hasDerivAt
  by_cases hv : footD g s e t v = 0
  · have hneg := h.footD_cross hv hn
    have hne : _root_.deriv (footD g s e) t v ≠ 0 := fun he => by
      rw [he, dotProduct_zero] at hneg
      exact lt_irrefl _ hneg
    simpa [Function.comp, hv] using hd.eventually_ne hne
  exact (hd.continuousAt.eventually_ne hv).filter_mono nhdsWithin_le_nhds

/-! ## Isolated crossings -/

/-- Linear parametrization of an isotropic pencil of variations,
injective modulo radial. In particular allowed to have dimension three:
then `taut` won't vanish identically. -/
structure Pencil (e : Phase) (X : E →L[ℝ] Phase) : Prop where
  isotropic : ∀ v w, dtaut (X v) (X w) = 0
  transverse : ∀ v, ∀ c : ℝ, X v = c • radial e → v = 0

variable {X : E →L[ℝ] Phase}

lemma Pencil.injective (h : Pencil e X) : Injective X :=
  (injective_iff_map_eq_zero X).mpr fun v hv => h.transverse v 0 (by rwa [zero_smul])

lemma Pencil.of_noncontact (hi : Injective X) (h : ∀ v w, dtaut (X v) (X w) = 0)
    (he : ∃ w, taut e (X w) ≠ 0) : Pencil e X := by
  refine ⟨h, fun v c hv => hi ?_⟩
  obtain ⟨w, hn⟩ := he
  have hz := h v w
  rw [hv, dtaut_eq, map_smul, smul_apply, ← dtaut_eq, dtaut_radial] at hz
  rw [map_zero, hv, (smul_eq_zero.mp hz).resolve_right hn, zero_smul]

lemma Pencil.propagate (h : Pencil e X) (hl : Lives g s e t) :
    Pencil (ray g s e t) ((phaseD (ray g) s e t).comp X) where
  isotropic v w := (hl.symplectic ..).trans (h.isotropic v w)
  transverse v c hc := h.transverse v c ((hl.phaseD_eq_radial ..).mp hc)

/-- Position projection of the propagated columns. -/
def footJac (g : Met) (s : ℝ) (e : Phase) (X : E →L[ℝ] Phase) (t : ℝ) : E →L[ℝ] V 3 :=
  (footD g s e t).comp X

lemma footJac_apply (g : Met) (s : ℝ) (e : Phase) (X : E →L[ℝ] Phase) (t : ℝ) (v : E) :
    footJac g s e X t v = footD g s e t (X v) := rfl

/-- Regular projection at endpoint. -/
structure Unfocused (g : Met) (s : ℝ) (e : Phase) (X : E →L[ℝ] Phase) (t : ℝ) : Prop where
  lives : Lives g s e t
  inj : Injective (footJac g s e X t)

lemma Lives.footJac_deriv (hl : Lives g s e t) (X : E →L[ℝ] Phase) :
    HasDerivAt (footJac g s e X) ((_root_.deriv (footD g s e) t).comp X) t :=
  ((compL ℝ E Phase (V 3)).flip X).hasFDerivAt.comp_hasDerivAt t
    hl.footD_deriv.differentiableAt.hasDerivAt

/-- The projection turns strictly through vertical crossings:
derivative carries kernel injectively into cokernel. -/
lemma Pencil.cross (h : Pencil e X) (hl : Lives g s e t) (v : E) (hn : v ≠ 0)
    (hv : footJac g s e X t v = 0) :
    ∃ p : V 3, (∀ w, p ⬝ᵥ footJac g s e X t w = 0) ∧
      p ⬝ᵥ deriv (footJac g s e X) t v < 0 := by
  rw [footJac_apply] at hv
  rw [(hl.footJac_deriv X).deriv]
  refine ⟨_, ?_, hl.footD_cross hv fun c he => hn (h.transverse v c he)⟩
  exact fun w => (hl.pair_vertical hv (X w)).trans (h.isotropic v w)

section

variable [FiniteDimensional ℝ E]

lemma Unfocused.eventually_end (ht : Unfocused g s e X t) :
    ∀ᶠ u in 𝓝 t, Unfocused g s e X u := by
  filter_upwards [ht.lives.eventually_end, (ht.lives.footJac_deriv X).continuousAt
    (isOpen_injective.mem_nhds ht.inj)] with _ hl hi
  exact ⟨hl, hi⟩

/-- Times of singular projection are isolated. -/
lemma Pencil.isolated (h : Pencil e X) (hl : Lives g s e t) :
    ∀ᶠ u in 𝓝[≠] t, Unfocused g s e X u := by
  let A := footJac g s e X
  have hd : HasDerivAt A (deriv A t) t := (hl.footJac_deriv X).differentiableAt.hasDerivAt
  have he : ∀ᶠ u in 𝓝[≠] t, ∀ v ∈ Metric.sphere (0 : E) 1, A u v ≠ 0 := by
    refine (isCompact_sphere ..).eventually_all fun v hv => ?_
    have : ContinuousEval (E →L[ℝ] V 3) E (V 3) :=
      ⟨continuous_fst.clm_apply continuous_snd⟩
    by_cases hz : A t v = 0
    · -- Use a fixed cokernel component, divided by elapsed time.
      have hn : v ≠ 0 := by rintro rfl; simp at hv
      obtain ⟨p, hp, hlt⟩ := h.cross hl v hn hz
      have hf : Tendsto (fun y => p ⬝ᵥ slope A t y.1 y.2)
          (𝓝[≠] t ×ˢ 𝓝 v) (𝓝 (p ⬝ᵥ deriv A t v)) :=
        ((dotProductB p).continuous.tendsto _).comp
          ((hd.tendsto_slope.comp tendsto_fst).eval tendsto_snd)
      filter_upwards [hf.eventually (eventually_ne_nhds hlt.ne)] with y hy
      intro hz'
      apply hy
      rw [slope_def_module, smul_apply, sub_apply, dotProduct_smul, dotProduct_sub, hz',
        hp, dotProduct_zero, sub_self, smul_zero]
    · exact ((hd.continuousAt.continuousWithinAt.tendsto.comp tendsto_fst).eval
        tendsto_snd).eventually (eventually_ne_nhds hz)
  filter_upwards [he, hl.eventually_end.filter_mono nhdsWithin_le_nhds] with u hu hu'
  refine ⟨hu', (injective_iff_map_eq_zero (A u)).mpr fun v hv => ?_⟩
  by_contra hn
  apply hu (‖v‖⁻¹ • v)
  · simp [norm_smul, hn]
  · rw [map_smul, hv, smul_zero]

private lemma countable_of_isolated {S : Set ℝ}
    (h : ∀ t ∈ S, ∀ᶠ u in 𝓝[≠] t, u ∉ S) : S.Countable := by
  have hd : IsDiscrete S :=
    isDiscrete_iff_nhdsNE.mpr fun t ht => inf_principal_eq_bot.mpr (h t ht)
  exact (HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete hd

lemma Pencil.countable (h : Pencil e X) (g : Met) (s : ℝ) :
    {t | Lives g s e t ∧ ¬ Injective (footJac g s e X t)}.Countable :=
  countable_of_isolated fun _ ht => (h.isolated ht.1).mono fun _ hu hb => hb.2 hu.inj

/-! ### Testing rank strata -/

private lemma inj_of_minor (hd : finrank ℝ E = 2) (A : E →L[ℝ] V 3) (w v : E)
    (k ℓ : V 3 →L[ℝ] ℝ) (h : k (A w) * ℓ (A v) - ℓ (A w) * k (A v) ≠ 0) :
    Injective A := by
  let D := k (A w) * ℓ (A v) - ℓ (A w) * k (A v)
  have hj : Injective ((k.prod ℓ).comp A) := by
    refine (inj_iff_surj _ ?_).mpr ?_
    · rw [hd, Module.finrank_prod, Module.finrank_self]
    rintro ⟨a, b⟩
    refine ⟨D⁻¹ • ((a * ℓ (A v) - b * k (A v)) • w + (b * k (A w) - a * ℓ (A w)) • v), ?_⟩
    rw [comp_apply, prod_apply]
    ext <;> simp only [D, map_add, map_smul, smul_eq_mul]
    all_goals rw [← div_eq_inv_mul, div_eq_iff h]; ring
  exact fun _ _ he => hj (congrArg (k.prod ℓ) he)

/-- At a singular time for a two-dimensional pencil there is a smooth scalar
test of the position matrix with a simple zero there. The test vanishes on
all matrices of the same or lower rank. Cf. Ce4.4. -/
lemma Pencil.cross_test (h : Pencil e X) (hl : Lives g s e t)
    (hd : finrank ℝ E = 2) (hi : ¬ Injective (footJac g s e X t)) :
    ∃ f : (E →L[ℝ] V 3) → ℝ, ContDiff ℝ ∞ f ∧
      deriv (fun u => f (footJac g s e X u)) t ≠ 0 ∧
      ∀ B : E →L[ℝ] V 3, ¬ Injective B → (footJac g s e X t = 0 → B = 0) → f B = 0 := by
  let A := footJac g s e X
  have hdA : HasDerivAt A (deriv A t) t := (hl.footJac_deriv X).differentiableAt.hasDerivAt
  have he (v : E) (ℓ : V 3 →L[ℝ] ℝ) : ContDiff ℝ ∞ (fun B : E →L[ℝ] V 3 => ℓ (B v)) :=
    (ℓ.comp (apply ℝ _ v)).contDiff
  have hd' (v : E) (ℓ : V 3 →L[ℝ] ℝ) :
      HasDerivAt (fun u => ℓ (A u v)) (ℓ (deriv A t v)) t :=
    (ℓ.comp (apply ℝ _ v)).hasFDerivAt.comp_hasDerivAt _ hdA
  obtain ⟨v, hv, hn⟩ : ∃ v : E, A t v = 0 ∧ v ≠ 0 := by
    rw [injective_iff_map_eq_zero] at hi
    push Not at hi; exact hi
  obtain ⟨p, hp, hlt⟩ := h.cross hl v hn hv
  let ℓ := dotProductB p
  change ∀ w, ℓ (A t w) = 0 at hp
  change ℓ (deriv A t v) < 0 at hlt
  by_cases hz : A t = 0
  · refine ⟨_, he v ℓ, ?_, fun B _ hB => by simp [hB hz]⟩
    exact (hd' v ℓ).deriv.trans_ne hlt.ne
  · obtain ⟨w, hw⟩ : ∃ w, A t w ≠ 0 := by
      by_contra! he'
      exact hz (ContinuousLinearMap.ext he')
    let k := dotProductB (A t w)
    have hk : k (A t w) ≠ 0 := fun hb => hw (dotProduct_self_eq_zero.mp hb)
    refine ⟨_, ((he w k).mul (he v ℓ)).sub ((he w ℓ).mul (he v k)), ?_, fun B hB _ =>
      not_ne_iff.mp fun hne => hB (inj_of_minor hd B w v k ℓ hne)⟩
    refine (((hd' w k).mul (hd' v ℓ)).sub ((hd' w ℓ).mul (hd' v k))).deriv.trans_ne ?_
    simpa [hv, hp] using (mul_ne_zero hk hlt.ne)

end

/-! ### Exact pencils -/

lemma dtaut_of_exact {f : E → Phase} {W : E → ℝ} {a : E}
    (hf : ContDiffAt ℝ 1 f a) (hW : ContDiffAt ℝ 1 W a)
    (he : ∀ᶠ y in 𝓝 a, ∀ v, taut (f y) (fderiv ℝ f y v) = fderiv ℝ W y v) (v w : E) :
    dtaut (fderiv ℝ f a v) (fderiv ℝ f a w) = 0 := by
  -- Lift to the extra coordinate W, so a contact form pulls back to zero.
  let F (y : E) := (f y, W y)
  let B := tautB.bilinearComp (fst ℝ _ ℝ) (fst ℝ _ ℝ)
  have hd : ∀ᶠ y in 𝓝 a, fderiv ℝ F y = (fderiv ℝ f y).prod (fderiv ℝ W y) := by
    filter_upwards [hf.eventually (by simp), hW.eventually (by simp)] with y hy hw
    exact ((hy.differentiableAt one_ne_zero).hasFDerivAt.prodMk
      (hw.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hh : ∀ᶠ y in 𝓝 a, ∀ u, (B (F y) - snd ℝ Phase ℝ) (fderiv ℝ F y u) = 0 := by
    filter_upwards [hd, he] with y hy he' u
    rw [hy]
    exact sub_eq_zero.mpr (he' u)
  have hs := pullback_skew (f := F) (hasFDerivAt_const (0 : E →L[ℝ] ℝ) a)
    (B.hasFDerivAt.sub_const (snd ℝ Phase ℝ)) (hf.prodMk hW) hh v w
  rw [hd.self_of_nhds] at hs
  exact hs.trans (sub_self _)

lemma pencil_grad {W : V 3 → ℝ} {x : V 3} (h : ContDiffAt ℝ 2 W x) :
    Pencil (x, grad W x) (fderiv ℝ (fun y => (y, grad W y)) x) := by
  let f (y : V 3) : Phase := (y, grad W y)
  have hf : ContDiffAt ℝ 1 f x := contDiffAt_id.prodMk (h.grad le_rfl)
  have hu : ∀ᶠ y in 𝓝 x, ∀ v, (fderiv ℝ f y v).1 = v := by
    filter_upwards [hf.eventually (by simp)] with y hy v
    exact DFunLike.congr_fun ((hy.differentiableAt one_ne_zero).hasFDerivAt.fst.unique
      (hasFDerivAt_id y)) v
  refine ⟨dtaut_of_exact hf (h.of_le (by decide)) ?_, ?_⟩
  · filter_upwards [hu] with y hy v
    rw [taut, hy]
    exact grad_dot W y v
  · intro v c he
    change fderiv ℝ f x v = _ at he
    rw [← hu.self_of_nhds v, he]
    simp [radial]

/-! ## Lagrangian planes -/

/-- Parametrization of a Lagrangian two-plane in contact. More precisely,
represents such a plane upon quotienting the taut kernel by radial. -/
structure Plane (e : Phase) (X : E →L[ℝ] Phase) : Prop extends Pencil e X where
  dim : finrank ℝ E = 2
  contact : ∀ v, taut e (X v) = 0

lemma Plane.finite (h : Plane e X) : FiniteDimensional ℝ E :=
  FiniteDimensional.of_finrank_pos (by rw [h.dim]; decide)

lemma Plane.propagate (h : Plane e X) (hl : Lives g s e t) :
    Plane (ray g s e t) ((phaseD (ray g) s e t).comp X) where
  toPencil := h.toPencil.propagate hl
  dim := h.dim
  contact v := (hl.taut_ray _).trans (h.contact v)

lemma Plane.of_legendrian {f : E → Phase} {a : E} (hf : ContDiffAt ℝ 1 f a)
    (he : ∀ᶠ y in 𝓝 a, ∀ v, taut (f y) (fderiv ℝ f y v) = 0)
    (hi : ∀ v, ∀ c : ℝ, fderiv ℝ f a v = c • radial (f a) → v = 0)
    (hd : finrank ℝ E = 2) :
    Plane (f a) (fderiv ℝ f a) where
  isotropic := dtaut_of_legendrian hf he
  transverse := hi
  dim := hd
  contact := he.self_of_nhds

lemma Plane.footJac_dot (h : Plane e X) (hl : Lives g s e t) (v : E) :
    (ray g s e t).2 ⬝ᵥ footJac g s e X t v = 0 :=
  (hl.footD_dot _).trans (h.contact v)

/-- Two-dimensional space orthogonal to the spatial momentum. -/
def waveSide (p : V 3) : Submodule ℝ (V 3) := (dotProductB p).ker

lemma waveSide_dim {p : V 3} (hp : p ≠ 0) : finrank ℝ (waveSide p) = 2 := by
  let L := (dotProductB p).toLinearMap
  change finrank ℝ L.ker = 2
  have hr : L.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨(c / L p) • p, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀]
    exact fun he => hp (dotProduct_self_eq_zero.mp he)
  have he := L.finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_self] at he
  have hd : finrank ℝ (V 3) = 3 := by simp [V]
  exact Nat.add_left_cancel (he.trans hd)

lemma surj_side_iff (hd : finrank ℝ E = 2) {A : E →L[ℝ] V 3} {p : V 3} (hp : p ≠ 0)
    (he : ∀ v, p ⬝ᵥ A v = 0) :
    (∀ x, p ⬝ᵥ x = 0 → ∃ v, A v = x) ↔ Injective A := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  let B := A.codRestrict (waveSide p) he
  have h := inj_iff_surj B (hd.trans (waveSide_dim hp).symm)
  constructor
  · intro hs
    have hi := h.mpr fun x => (hs x x.2).imp fun _ => Subtype.ext
    exact fun _ _ he => hi (Subtype.ext he)
  · intro hi x hx
    obtain ⟨v, hv⟩ := h.mp (fun _ _ he => hi (congrArg Subtype.val he)) (⟨x, hx⟩ : waveSide p)
    exact ⟨v, congrArg Subtype.val hv⟩

lemma Plane.footJac_surj_iff (h : Plane e X) (hl : Lives g s e t) :
    (∀ y, (ray g s e t).2 ⬝ᵥ y = 0 → ∃ v, footJac g s e X t v = y) ↔
      Injective (footJac g s e X t) :=
  surj_side_iff h.dim hl.finish.2 (h.footJac_dot hl)

lemma smul_eq_zero_of_dot {p : V 3} {c : ℝ} (hc : p ⬝ᵥ (c • p) = 0) :
    c • p = 0 := by
  rw [dotProduct_smul, smul_eq_zero, dotProduct_self_eq_zero] at hc
  exact smul_eq_zero.mpr hc

def verticalPlane (p : V 3) : waveSide p →L[ℝ] Phase :=
  (inr ℝ _ _).comp (waveSide p).subtypeL

lemma plane_vertical (he : e.2 ≠ 0) : Plane e (verticalPlane e.2) where
  dim := waveSide_dim he
  contact v := dotProduct_zero _
  isotropic v w := by
    rw [dtaut_vertical rfl]
    exact dotProduct_zero _
  transverse v c hv := by
    have h : (v : V 3) = c • e.2 := congrArg Prod.snd hv
    refine Subtype.ext (h.trans (smul_eq_zero_of_dot ?_))
    rw [← h]
    exact v.2

/-! ### Linear algebra of planes -/

/-- A three-dimensional isotropic space in phase space is maximal isotropic. -/
lemma maximal_isotropic (hd : finrank ℝ E = 3) (hi : Injective X)
    (h : ∀ v w, dtaut (X v) (X w) = 0)
    {Y : Phase} (hy : ∀ v, dtaut Y (X v) = 0) :
    ∃ v, X v = Y := by
  -- Use symplectic quarter turn to exhibit a complementary space.
  let J : Phase →L[ℝ] Phase := (-snd ℝ _ _).prod (fst ℝ _ _)
  have hJ {Z : Phase} (hz : dtaut (J Z) Z = 0) : Z = 0 := by
    change Z.1 ⬝ᵥ Z.1 - Z.2 ⬝ᵥ (-Z.2) = 0 at hz
    rw [dotProduct_neg, sub_neg_eq_add,
      add_eq_zero_iff_of_nonneg (dotProduct_star_self_nonneg _) (dotProduct_star_self_nonneg _),
      dotProduct_self_eq_zero, dotProduct_self_eq_zero] at hz
    exact Prod.ext hz.1 hz.2
  let F := X.coprod (J.comp X)
  have hp {v w : E} (hvw : dtaut (F (v, w)) (X w) = 0) : w = 0 := by
    change dtaut (X v + J (X w)) (X w) = 0 at hvw
    rw [dtaut_eq, map_add, add_apply, ← dtaut_eq, ← dtaut_eq, h, zero_add] at hvw
    exact (map_eq_zero_iff _ hi).mp (hJ hvw)
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  have hf : Injective F := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, w⟩ he
    obtain rfl : w = 0 := hp (v := v) (by rw [he, dtaut_eq, map_zero, zero_apply])
    simp [F] at he
    exact Prod.ext ((map_eq_zero_iff _ hi).mp he) rfl
  obtain ⟨⟨v, w⟩, rfl⟩ :=
    (inj_iff_surj F (by simp [Phase, V, Module.finrank_prod, hd])).mp hf Y
  obtain rfl := hp (hy w)
  exact ⟨v, by simp [F]⟩

/-- The plane is its own symplectic orthogonal in contact. -/
lemma Plane.complete (h : Plane e X) (he : e.2 ≠ 0)
    {Y : Phase} (hY : taut e Y = 0) (hy : ∀ v, dtaut Y (X v) = 0) :
    ∃ v, ∃ c : ℝ, Y = X v + c • radial e := by
  have := h.finite
  let F := X.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (radial e))
  have hi : Injective F := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, c⟩ (heq : X v + c • radial e = 0)
    obtain rfl := h.transverse v (-c) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left heq)
    rw [map_zero, zero_add, smul_eq_zero] at heq
    exact Prod.ext rfl (heq.resolve_right (fun hz => he (congrArg Prod.snd hz)))
  have hz {Z : Phase} (hZ : taut e Z = 0) (hz : ∀ v, dtaut Z (X v) = 0) :
      ∀ u, dtaut Z (F u) = 0 := by
    rintro ⟨v, c⟩
    change dtaut Z (X v + c • radial e) = 0
    rw [dtaut_eq, map_add, map_smul, ← dtaut_eq, hz, ← dtaut_eq, dtaut_skew, dtaut_radial,
      hZ, neg_zero, smul_zero, zero_add]
  have hiso (u : E × ℝ) : ∀ w, dtaut (F u) (F w) = 0 := by
    apply hz
    · rw [← dtaut_radial]
      exact hz (Z := radial e) (dotProduct_zero _)
        (fun v => (dtaut_radial ..).trans (h.contact v)) u
    · intro v
      rw [dtaut_skew, hz (h.contact v) (h.isotropic v), neg_zero]
  obtain ⟨⟨v, c⟩, rfl⟩ := maximal_isotropic (by simp [Module.finrank_prod, h.dim])
    hi hiso (hz hY hy)
  exact ⟨v, c, rfl⟩

lemma eq_zero_of_tangent_radial {Y : Phase} {c : ℝ} (hy : e.2 ⬝ᵥ Y.2 = 0)
    (he : Y = c • radial e) : Y = 0 := by
  obtain rfl := he
  exact Prod.ext (by simp [radial]) (smul_eq_zero_of_dot hy)

lemma fderiv_normed_eq_zero (he : e.2 ≠ 0) (Y : Phase) :
    fderiv ℝ normed e Y = 0 ↔ ∃ c : ℝ, Y = c • radial e := by
  constructor
  · rw [fderiv_normed he, fderiv_dir he]
    intro h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [smul_eq_zero, or_iff_right (inv_ne_zero (rad_pos_iff.mpr he).ne'),
      sub_eq_zero] at h₂
    rw [dir, smul_smul] at h₂
    exact ⟨_, Prod.ext (by simp [h₁, radial]) h₂⟩
  · rintro ⟨_, rfl⟩
    rw [map_smul, fderiv_normed_radial he, smul_zero]

lemma Lives.p_phaseD_eq_zero (h : Lives g s e t) (Y : Phase) :
    phaseD (pRay g) s e t Y = 0 ↔ ∃ c : ℝ, Y = c • radial e := by
  rw [h.p_phaseD_eq, comp_apply, fderiv_normed_eq_zero h.finish.2]
  exact exists_congr (h.phaseD_eq_radial Y)

lemma Plane.propagate_p (h : Plane e X) (hl : Lives g s e t) :
    Plane (pRay g s e t) ((phaseD (pRay g) s e t).comp X) where
  isotropic v w := by
    rw [comp_apply, comp_apply, hl.dtaut_pRay (h.contact _) (h.contact _), h.isotropic, mul_zero]
  transverse v _ he := by
    rw [comp_apply] at he
    obtain ⟨_, hc⟩ := (hl.p_phaseD_eq_zero _).mp
      (eq_zero_of_tangent_radial (hl.p_phaseD_dot _) he)
    exact h.transverse _ _ hc
  dim := h.dim
  contact v := by rw [comp_apply, hl.taut_pRay, h.contact, mul_zero]

/-! ### Changing starting time -/

lemma Lives.footD_comp (h : Lives g s e t) (hu : Lives g s e u) (Y : Phase) :
    footD g t (ray g s e t) u (phaseD (ray g) s e t Y) = footD g s e u Y := by
  rw [footD_apply, ← comp_apply, h.comp_phaseD hu, footD_apply]

lemma Lives.footD_comp_p (h : Lives g s e t) (hu : Lives g s e u) (Y : Phase) :
    footD g t (pRay g s e t) u (phaseD (pRay g) s e t Y) = footD g s e u Y := by
  rw [footD_apply, ← (h.p_iff.mpr hu).p_phaseD_fst, ← comp_apply,
    h.p_comp_phaseD hu, hu.p_phaseD_fst, footD_apply]

lemma Lives.footJac_comp (h : Lives g s e t) (hu : Lives g s e u) (X : E →L[ℝ] Phase) :
    footJac g t (ray g s e t) ((phaseD (ray g) s e t).comp X) u =
      footJac g s e X u :=
  ContinuousLinearMap.ext fun v => h.footD_comp hu (X v)

lemma Lives.footJac_comp_p (h : Lives g s e t) (hu : Lives g s e u) (X : E →L[ℝ] Phase) :
    footJac g t (pRay g s e t) ((phaseD (pRay g) s e t).comp X) u =
      footJac g s e X u :=
  ContinuousLinearMap.ext fun v => h.footD_comp_p hu (X v)

/-! ### Resolution by the reference plane -/

/-- Complete the projected columns with the endpoint momentum. -/
def footBasis (g : Met) (s : ℝ) (e : Phase) (X : E →L[ℝ] Phase) (t : ℝ) :
    E × ℝ →L[ℝ] V 3 :=
  (footJac g s e X t).comp (fst ℝ _ _) + (snd ℝ _ _).smulRight (ray g s e t).2

/-- Coordinates of the final position variation, in the reference plane. -/
def footCoord (g : Met) (s : ℝ) (e : Phase) (X : E →L[ℝ] Phase) (t : ℝ) :
    Phase →L[ℝ] E :=
  (fst ℝ _ _).comp ((footBasis g s e X t).inverse.comp (footD g s e t))

namespace Plane

variable (h : Plane e X)
include h

lemma invertible (ht : Unfocused g s e X t) :
    (footBasis g s e X t).IsInvertible := by
  have := h.finite
  have hi : Injective (footBasis g s e X t) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, c⟩ (he : footJac g s e X t v + c • (ray g s e t).2 = 0)
    have he' := congrArg (dotProduct (ray g s e t).2) he
    rw [dotProduct_add, h.footJac_dot ht.lives, zero_add, dotProduct_zero] at he'
    obtain rfl := (smul_eq_zero.mp (smul_eq_zero_of_dot he')).resolve_right ht.lives.finish.2
    rw [zero_smul, add_zero] at he
    exact Prod.ext ((map_eq_zero_iff _ ht.inj).mp he) rfl
  have hs := (inj_iff_surj _ (by simp [Module.finrank_prod, h.dim, V])).mp hi
  exact ⟨(LinearEquiv.ofBijective (footBasis g s e X t).toLinearMap
    ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

lemma coord_eq (ht : Unfocused g s e X t) {Y : Phase} {v : E}
    (he : footD g s e t Y = footJac g s e X t v) :
    footCoord g s e X t Y = v := by
  have hb : footJac g s e X t v = footBasis g s e X t (v, 0) := by
    change _ = footJac g s e X t v + (0 : ℝ) • (ray g s e t).2
    rw [zero_smul, add_zero]
  rw [footCoord, comp_apply, comp_apply, he, hb, (h.invertible ht).inverse_apply_self]
  rfl

lemma resolve (ht : Unfocused g s e X t) {Y : Phase} (hY : taut e Y = 0) :
    footJac g s e X t (footCoord g s e X t Y) = footD g s e t Y := by
  obtain ⟨v, hv⟩ := (h.footJac_surj_iff ht.lives).mpr ht.inj _ ((ht.lives.footD_dot Y).trans hY)
  rw [h.coord_eq ht hv.symm, hv]

lemma residual (ht : Unfocused g s e X t) {Y : Phase} (hY : taut e Y = 0) :
    footD g s e t (Y - X (footCoord g s e X t Y)) = 0 := by
  rw [map_sub, ← footJac_apply, h.resolve ht hY, sub_self]

lemma coord_diff (ht : Unfocused g s e X t) :
    DifferentiableAt ℝ (footCoord g s e X) t := by
  have := h.finite
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hb : DifferentiableAt ℝ (footBasis g s e X) t :=
    ((ht.lives.footJac_deriv X).differentiableAt.clm_comp
      (differentiableAt_const (fst ℝ E ℝ))).add
      ((smulRightL ℝ _ (V 3) (snd ℝ E ℝ)).differentiableAt.comp t
        ht.lives.deriv.differentiableAt.snd)
  have hi := ((h.invertible ht).contDiffAt_map_inverse.differentiableAt one_ne_zero).comp t hb
  exact (differentiableAt_const (fst ℝ E ℝ)).clm_comp
    (hi.clm_comp ht.lives.footD_deriv.differentiableAt)

lemma coord_deriv (ht : Unfocused g s e X t) {Y : Phase} (hY : taut e Y = 0) :
    footJac g s e X t (deriv (fun u => footCoord g s e X u Y) t) =
      deriv (footD g s e) t (Y - X (footCoord g s e X t Y)) := by
  have := h.finite
  have hd := ((h.coord_diff ht).clm_apply (differentiableAt_const Y)).hasDerivAt
  have hv := ((ht.lives.footJac_deriv X).clm_apply hd).unique
    (((apply ℝ (V 3) Y).hasFDerivAt.comp_hasDerivAt t
      ht.lives.footD_deriv.differentiableAt.hasDerivAt).congr_of_eventuallyEq
        (ht.eventually_end.mono fun _ hu => h.resolve hu hY))
  rw [map_sub, eq_sub_iff_add_eq, add_comm]
  exact hv

/-! ### Monotonicity -/

lemma deriv_pair_neg (ht : Unfocused g s e X t) {Y : Phase} (hY : taut e Y = 0)
    (hn : ∀ v, ∀ c : ℝ, Y - X v ≠ c • radial e) :
    deriv (fun u => dtaut Y (X (footCoord g s e X u Y))) t < 0 := by
  -- The residual Z is vertical at this time.
  let a (u : ℝ) := footCoord g s e X u Y
  let Z := Y - X (a t)
  have hz : footD g s e t Z = 0 := h.residual ht hY
  -- Pair Y (equivalently Z) with the derivative of the coordinates.
  have hd : HasDerivAt a (deriv a t) t :=
    ((h.coord_diff ht).clm_apply (differentiableAt_const Y)).hasDerivAt
  have hp : dtaut Z (X (deriv a t)) = dtaut Y (X (deriv a t)) := by
    dsimp only [Z]
    rw [dtaut_eq, map_sub, sub_apply, ← dtaut_eq, ← dtaut_eq,
      h.isotropic, sub_zero]
  calc
    _ = dtaut Y (X (deriv a t)) :=
      (((dtautB Y).comp X).hasFDerivAt.comp_hasDerivAt t hd).deriv
    _ = (phaseD (ray g) s e t Z).2 ⬝ᵥ footJac g s e X t (deriv a t) :=
      ((ht.lives.pair_vertical hz (X (deriv a t))).trans hp).symm
    _ < 0 := by
      rw [h.coord_deriv ht hY]
      exact ht.lives.footD_cross hz (hn _)

lemma monotone_pair {I : Set ℝ} (hI : Convex ℝ I)
    (hl : ∀ u ∈ I, Unfocused g s e X u)
    {Y : Phase} (hY : taut e Y = 0) (hn : ∀ v, ∀ c : ℝ, Y - X v ≠ c • radial e) :
    StrictAntiOn (fun u => dtaut Y (X (footCoord g s e X u Y))) I :=
  strictAntiOn_of_deriv_neg hI
    (fun u hu => (differentiableAt_of_deriv_ne_zero
      (h.deriv_pair_neg (hl u hu) hY hn).ne).continuousAt.continuousWithinAt)
    (fun u hu => h.deriv_pair_neg (hl u (interior_subset hu)) hY hn)

lemma coord_vertical (ht : Unfocused g s e X t) {Y : Phase} (hv : footD g s e t Y = 0) :
    footCoord g s e X t Y = 0 := h.coord_eq ht (by rw [hv, map_zero])

lemma anti_vertical {I : Set ℝ} (hI : Convex ℝ I)
    (hl : ∀ u ∈ I, Unfocused g s e X u)
    (ht : t ∈ I) {Y : Phase} (hv : footD g s e t Y = 0)
    (hn : ∀ c : ℝ, Y ≠ c • radial e) :
    StrictAntiOn (fun u => dtaut Y (X (footCoord g s e X u Y))) I := by
  refine h.monotone_pair hI hl ((hl t ht).lives.vertical_contact hv) ?_
  intro v c he
  have hr := congrArg (footD g s e t) he
  rw [map_sub, hv, map_smul, (hl t ht).lives.footD_radial, smul_zero, sub_eq_zero] at hr
  obtain rfl := (map_eq_zero_iff _ (hl t ht).inj).mp hr.symm
  rw [map_zero, sub_zero] at he
  exact hn c he

/-- If a fixed variation is vertical at time `t` and not purely radial,
it cannot return vertically. In fact the plane coordinates cannot approach
zero without returning to time `t`. -/
lemma no_return {I : Set ℝ} (hI : Convex ℝ I) (hl : ∀ u ∈ I, Unfocused g s e X u)
    (ht : t ∈ I) {Y : Phase} (hv : footD g s e t Y = 0)
    (hn : ∀ c : ℝ, Y ≠ c • radial e)
    {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : ∀ᶠ i in l, u i ∈ I)
    (h0 : Tendsto (fun i => footCoord g s e X (u i) Y) l (𝓝 0)) :
    Tendsto u l (𝓝 t) := by
  let f (r : ℝ) := dtaut Y (X (footCoord g s e X r Y))
  have hm : StrictAntiOn f I := h.anti_vertical hI hl ht hv hn
  have hf : Tendsto (fun i => f (u i)) l (𝓝 (f t)) := by
    rw [← h.coord_vertical (hl t ht) hv] at h0
    exact (((dtautB Y).comp X).continuous.tendsto _).comp h0
  apply tendsto_order.2
  constructor
  · intro b hb
    by_cases hi : b ∈ I
    · filter_upwards [hu, hf.eventually (gt_mem_nhds (hm hi ht hb))] with i h₁ h₂
      exact lt_of_not_ge fun he => (hm.antitoneOn h₁ hi he).not_gt h₂
    · filter_upwards [hu] with i h₁
      exact lt_of_not_ge fun he => hi (hI.ordConnected.out h₁ ht ⟨he, hb.le⟩)
  · intro b hb
    by_cases hi : b ∈ I
    · filter_upwards [hu, hf.eventually (lt_mem_nhds (hm ht hi hb))] with i h₁ h₂
      exact lt_of_not_ge fun he => (hm.antitoneOn hi h₁ he).not_gt h₂
    · filter_upwards [hu] with i h₁
      exact lt_of_not_ge fun he => hi (hI.ordConnected.out ht h₁ ⟨hb.le, he⟩)

lemma twice_vertical {I : Set ℝ} (hI : Convex ℝ I) (hl : ∀ u ∈ I, Unfocused g s e X u)
    (ht : t ∈ I) (hu : u ∈ I) (hne : t ≠ u) {Y : Phase}
    (hv : footD g s e t Y = 0) (hv' : footD g s e u Y = 0) :
    ∃ c : ℝ, Y = c • radial e := by
  by_contra! hn
  have hs := h.no_return hI hl ht hv hn (u := fun _ => u) (l := pure ())
    (Eventually.of_forall fun _ => hu)
    (by simpa only [h.coord_vertical (hl u hu) hv'] using tendsto_const_nhds)
  exact hne (tendsto_nhds_unique hs tendsto_const_nhds)

end Plane

/-! ## Vertical detection -/

/-- Testing a functional by verticals. The restriction `ψ ∘ X` specifies a
vertical column by pairing with the projected `X` columns. For all but
countably many times we can find such a vertical column on which `ψ`,
back at the initial time, is nonzero. -/
lemma Plane.detection (h : Plane e X) (g : Met) (s : ℝ)
    (ψ : Phase →L[ℝ] ℝ) (hr : ψ (radial e) = 0)
    (hn : ∃ v, ψ (X v) ≠ 0) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ t ∉ S, Lives g s e t →
      Unfocused g s e X t ∧
      ∃ q, (∀ v, q ⬝ᵥ footJac g s e X t v = ψ (X v)) ∧
        ψ (phaseD (ray g) t (ray g s e t) s (0, q)) ≠ 0 := by
  obtain ⟨Y, rfl⟩ := bijective_dtaut.2 ψ
  have hy : taut e Y = 0 := by
    rw [← dtaut_radial, dtaut_skew, dtaut_eq, hr, neg_zero]
  have he (a v : E) : dtaut (Y - X a) (X v) = dtautB Y (X v) := by
    rw [dtaut_eq, map_sub, sub_apply, ← dtaut_eq (X a), h.isotropic, sub_zero]
  have ht (a : E) (c : ℝ) : Y - X a ≠ c • radial e := by
    obtain ⟨v, hv⟩ := hn
    intro hb
    apply hv
    rw [← he a, hb, dtaut_eq, map_smul, smul_apply, ← dtaut_eq,
      dtaut_radial, h.contact, smul_zero]
  let f (t : ℝ) := dtaut Y (X (footCoord g s e X t Y))
  have hc : {t | Unfocused g s e X t ∧ f t = 0}.Countable := by
    refine countable_of_isolated fun t ⟨hl, h0⟩ => ?_
    have hd : deriv f t ≠ 0 := (h.deriv_pair_neg hl hy ht).ne
    exact ((differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne hd).mono
      fun _ hu hb => hu (hb.2.trans h0.symm)
  have := h.finite
  refine ⟨_, (h.toPencil.countable g s).union hc, fun t ht' hl => ?_⟩
  have hu : Unfocused g s e X t := ⟨hl, by_contra fun hb => ht' (.inl ⟨hl, hb⟩)⟩
  have hf : f t ≠ 0 := fun hb => ht' (.inr ⟨hu, hb⟩)
  let Z := Y - X (footCoord g s e X t Y)
  have hz : footD g s e t Z = 0 := h.residual hu hy
  refine ⟨hu, (phaseD (ray g) s e t Z).2,
    fun v => (hl.pair_vertical hz (X v)).trans (he _ v), ?_⟩
  rw [← (Prod.ext hz rfl : phaseD (ray g) s e t Z = (0, _)), hl.back_phaseD]
  dsimp only [Z]
  rw [map_sub, ← dtaut_eq, dtaut_self, zero_sub]
  exact neg_ne_zero.mpr hf

/-! ## Locality of the derivative

Useful when viewing caustics for a metric prescribed only on some closed
region. Along ray segments through such a region the ray derivative too
depends only on the conformal class on the region, even when neighboring
rays leave. -/

/-- A region where knowledge of C¹ functions gives their derivative too.
Both `UniqueDiffOn` sets and closures of open sets suffice. -/
def JetRegion (K : Set E) : Prop :=
  K ⊆ closure {x | x ∈ K ∧ UniqueDiffWithinAt ℝ K x}

lemma JetRegion.of_unique {K : Set E} (hk : UniqueDiffOn ℝ K) : JetRegion K :=
  fun _ hx => subset_closure ⟨hx, hk _ hx⟩

lemma JetRegion.of_closure {K : Set E} (hk : K ⊆ closure (interior K)) : JetRegion K :=
  hk.trans (closure_mono fun _ hx => ⟨interior_subset hx,
    uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)⟩)

lemma JetRegion.eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (hk : JetRegion K) {x : E} (hx : x ∈ K)
    {f g : E → F} (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ K → f y = g y) :
    fderiv ℝ f x = fderiv ℝ g x := by
  apply tendsto_nhds_unique_of_frequently_eq (hf.continuousAt_fderiv (by simp))
    (hg.continuousAt_fderiv (by simp))
  have hu := mem_closure_iff_frequently.mp (hk hx)
  intro hn
  apply hu
  filter_upwards [hf.eventually (by simp), hg.eventually (by simp), he.eventually_nhds, hn]
    with y hf' hg' he' hn' hy
  exact hn' (hy.2.eq (hf'.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    ((hg'.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr he') (he'.self_of_nhds hy.1)))

variable {K : Set (V 4)} {g' : Met}

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

lemma JetRegion.field_eq (hk : JetRegion K) (hx : tx s e.1 ∈ K)
    (hg : (s, e) ∈ domain g) (hg' : (s, e) ∈ domain g')
    (hc : ∀ z ∈ K, ∃ r : ℝ, 0 < r ∧ g' z = r • g z) :
    field g' (s, e) = field g (s, e) := by
  have hd {g : Met} (h : (s, e) ∈ domain g) :
      ContDiffAt ℝ 1 (fun z => ham (g z) e.2) (tx s e.1) :=
    (cd_ham (n := 1) h.1.sliced h.2).comp (f := fun z => (g z, e.2)) (tx s e.1)
      ((h.1.cd.of_le (by decide)).prodMk contDiffAt_const)
  have he := hk.eq hx (hd hg') (hd hg) (Eventually.of_forall fun z hz => by
    obtain ⟨_, hr, h⟩ := hc z hz
    rw [h, ham_scale hr])
  obtain ⟨_, hr, h⟩ := hc _ hx
  simp only [field, force]
  unfold grad pd
  rw [he, h, vel_scale hr]

lemma JetRegion.phase_eq (hk : JetRegion K) (hx : tx s e.1 ∈ K)
    (hg : (s, e) ∈ domain g) (hg' : (s, e) ∈ domain g')
    (hc : ∀ z ∈ K, ∃ r : ℝ, 0 < r ∧ g' z = r • g z) :
    fderiv ℝ (fun v => field g' (s, v)) e = fderiv ℝ (fun v => field g (s, v)) e := by
  have hd {g : Met} (h : (s, e) ∈ domain g) :
      DifferentiableAt ℝ (fun v => field g (s, v)) e :=
    ((cd1_field h).differentiableAt one_ne_zero).comp e
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hp : (fun p => field g' (s, e.1, p)) =ᶠ[𝓝 e.2] fun p => field g (s, e.1, p) := by
    filter_upwards [eventually_ne_nhds hg.2] with p hn
    exact hk.field_eq hx ⟨hg.1, hn⟩ ⟨hg'.1, hn⟩ hc
  -- Keep momentum fixed; vary spacetime event, then restrict to spatial variation.
  let q (z : V 4) := (z 0, sp z, e.2)
  have hq : ContDiffAt ℝ 1 q (tx s e.1) :=
    (contDiffAt_apply ..).prodMk (contDiffAt_id.sp.prodMk contDiffAt_const)
  have hd' {g : Met} (h : (s, e) ∈ domain g) :
      ContDiffAt ℝ 1 (field g ∘ q) (tx s e.1) :=
    (cd1_field (by simpa [q])).comp _ hq
  have hb : fderiv ℝ (field g' ∘ q) (tx s e.1) =
      fderiv ℝ (field g ∘ q) (tx s e.1) := by
    apply hk.eq hx (hd' hg') (hd' hg)
    have ev {g : Met} (h : (s, e) ∈ domain g) : ∀ᶠ z in 𝓝 (tx s e.1), q z ∈ domain g :=
      hq.continuousAt ((isOpen_domain g).mem_nhds (by simpa [q]))
    filter_upwards [ev hg, ev hg'] with z h h' hz
    exact hk.field_eq (s := z 0) (e := (sp z, e.2)) (by simpa [tx_sp]) h h' hc
  have hm : fderiv ℝ (fun x => field g' (s, x, e.2)) e.1 =
      fderiv ℝ (fun x => field g (s, x, e.2)) e.1 := by
    have ha : DifferentiableAt ℝ (tx s) e.1 :=
      (differentiableAt_const s).tx differentiableAt_id
    have hf : fderiv ℝ ((field g' ∘ q) ∘ tx s) e.1 =
        fderiv ℝ ((field g ∘ q) ∘ tx s) e.1 := by
      rw [fderiv_comp _ ((hd' hg').differentiableAt one_ne_zero) ha,
        fderiv_comp _ ((hd' hg).differentiableAt one_ne_zero) ha, hb]
    simpa [Function.comp_def, q] using hf
  apply ContinuousLinearMap.ext
  rintro ⟨v, w⟩
  rw [prod_split (hd hg'), prod_split (hd hg), hm, hp.fderiv_eq]

lemma Lives.phaseD_deriv_apply (h : Lives g s e t) (v : Phase) :
    HasDerivAt (fun u => phaseD (ray g) s e u v)
      (fderiv ℝ (fun y => field g (t, y)) (ray g s e t) (phaseD (ray g) s e t v)) t :=
  (apply ℝ Phase v).hasFDerivAt.comp_hasDerivAt t h.deriv_phaseD_ray

lemma Lives.continuous_phase_var (h : Lives g s e t) :
    ContinuousAt (fun u => fderiv ℝ (fun y => field g (u, y)) (ray g s e u)) t :=
  (ContDiffAt.fderiv (f := fun u y => field g (u, y)) (m := 0) (cd1_field h.finish)
    ((h.cd1.comp t
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).of_le
      (by decide)) le_rfl).continuousAt

/-- Uniqueness in the variational equation. -/
lemma Lives.phaseD_unique (h : Lives g s e t) {F : ℝ → Phase} {v : Phase}
    (hs : F s = v)
    (hF : ∀ u ∈ uIcc s t, HasDerivWithinAt F
      (fderiv ℝ (fun y => field g (u, y)) (ray g s e u) (F u)) (uIcc s t) u) :
    F t = phaseD (ray g) s e t v :=
  unique_homogeneous_ode (δ := fun u => phaseD (ray g) s e u v)
    isPreconnected_uIcc
    (fun _ hu => (h.sub hu).continuous_phase_var.continuousWithinAt) hF
    (fun _ hu => ((h.sub hu).phaseD_deriv_apply v).hasDerivWithinAt) left_mem_uIcc
    (by simpa [phaseD_self]) right_mem_uIcc

lemma Through.conformal_region (h : Through g K s e t) (hk : JetRegion K)
    (hr : ∀ z ∈ K, Regular g' z)
    (hc : ∀ z ∈ K, ∃ r : ℝ, 0 < r ∧ g' z = r • g z) :
    Through g' K s e t ∧ ray g' s e t = ray g s e t ∧
      phaseD (ray g') s e t = phaseD (ray g) s e t := by
  have hd {u} (hu : u ∈ uIcc s t) : (u, ray g s e u) ∈ domain g' :=
    ⟨hr _ (h.mem u hu), (h.lives.sub hu).finish.2⟩
  have ha {u} (hu : u ∈ uIcc s t) :
      Through g' K s e u ∧ ray g' s e u = ray g s e u := by
    refine followsThrough ?_ (ray_self ..) (h.sub hu).mem
    intro r hr
    have hr' := uIcc_subset_uIcc_left hu hr
    have hl := h.lives.sub hr'
    refine ⟨hd hr', ?_⟩
    rw [hk.field_eq (h.mem r hr') hl.finish (hd hr') hc]
    exact hl.deriv.hasDerivWithinAt
  obtain ⟨hl, he⟩ := ha right_mem_uIcc
  refine ⟨hl, he, ContinuousLinearMap.ext fun v =>
    h.lives.phaseD_unique (F := fun u => phaseD (ray g') s e u v)
      (by simp [phaseD_self]) fun u hu => ?_⟩
  rw [← hk.phase_eq (h.mem u hu) (h.lives.sub hu).finish (hd hu) hc, ← (ha hu).2]
  exact ((hl.lives.sub hu).phaseD_deriv_apply v).hasDerivWithinAt

lemma Through.conformal_on (h : Through g K s e t)
    (hk : UniqueDiffOn ℝ K)
    (hr : ∀ z ∈ K, Regular g' z)
    (hc : ∀ z ∈ K, ∃ r : ℝ, 0 < r ∧ g' z = r • g z) :
    Through g' K s e t ∧ ray g' s e t = ray g s e t ∧
      phaseD (ray g') s e t = phaseD (ray g) s e t :=
  h.conformal_region (.of_unique hk) hr hc

lemma Through.conformal_closure (h : Through g K s e t)
    (hk : K ⊆ closure (interior K))
    (hr : ∀ z ∈ K, Regular g' z)
    (hc : ∀ z ∈ K, ∃ r : ℝ, 0 < r ∧ g' z = r • g z) :
    Through g' K s e t ∧ ray g' s e t = ray g s e t ∧
      phaseD (ray g') s e t = phaseD (ray g) s e t :=
  h.conformal_region (.of_closure hk) hr hc

/-! ## Nonconjugacy -/

open Geometry (Lens)

lemma split_side {p : V 3} (hp : p ≠ 0) (v : V 3) :
    ∃ (u : waveSide p) (c : ℝ), v = (u : V 3) + c • p := by
  let c := (p ⬝ᵥ v) / (p ⬝ᵥ p)
  have he : p ⬝ᵥ (v - c • p) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul,
      div_mul_cancel₀ _ (mt dotProduct_self_eq_zero.mp hp), sub_self]
  exact ⟨⟨_, he⟩, c, (sub_add_cancel v _).symm⟩

lemma Lives.footD_split (h : Lives g s e t) (v : V 3) :
    ∃ (u : waveSide e.2) (c : ℝ), v = (u : V 3) + c • e.2 ∧
      footD g s e t (0, v) = footJac g s e (verticalPlane e.2) t u := by
  obtain ⟨u, c, rfl⟩ := split_side h.start.2 v
  refine ⟨u, c, rfl, ?_⟩
  rw [footJac_apply, show ((0, u.val + c • e.2) : Phase) =
    verticalPlane e.2 u + c • radial e from Prod.ext (by simp [verticalPlane, radial]) rfl,
    map_add, map_smul, h.footD_radial, smul_zero, add_zero]

lemma lens_iff : Lens g s e t ↔ Injective (footJac g s e (verticalPlane e.2) t) := by
  rw [injective_iff_map_eq_zero]
  exact ⟨fun hl u hu => Subtype.ext (hl u u.2 hu),
    fun hi v hv h => congrArg Subtype.val (hi ⟨v, hv⟩ h)⟩

namespace Lives

lemma lens_unfocused_iff (h : Lives g s e t) :
    Lens g s e t ↔ Unfocused g s e (verticalPlane e.2) t :=
  lens_iff.trans ⟨fun hi => ⟨h, hi⟩, fun hu => hu.inj⟩

lemma lens_radial (h : Lives g s e t) :
    Lens g s e t ↔ ∀ v, footD g s e t (0, v) = 0 → ∃ c : ℝ, v = c • e.2 := by
  constructor
  · intro hl v hv
    obtain ⟨u, c, he, hj⟩ := h.footD_split v
    have hu : u.val = 0 := hl _ u.2 (hj.symm.trans hv)
    exact ⟨c, by rwa [hu, zero_add] at he⟩
  · intro hr v hv he
    obtain ⟨c, rfl⟩ := hr v he
    exact smul_eq_zero_of_dot hv

lemma lens_surj (h : Lives g s e t) :
    Lens g s e t ↔ ∀ y, (ray g s e t).2 ⬝ᵥ y = 0 → ∃ v, footD g s e t (0, v) = y := by
  rw [lens_iff, ← (plane_vertical h.start.2).footJac_surj_iff h]
  constructor
  · intro hl y hy
    obtain ⟨u, hu⟩ := hl _ hy
    exact ⟨u, hu⟩
  · intro hs y hy
    obtain ⟨v, hv⟩ := hs _ hy
    obtain ⟨u, _, _, hj⟩ := h.footD_split v
    exact ⟨u, hj.symm.trans hv⟩

lemma lens_ne' (h : Lives g s e t) (hl : Lens g s e t) : s ≠ t := by
  rintro rfl
  have : Nontrivial (waveSide e.2) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [waveSide_dim h.start.2]; decide)
  obtain ⟨v, hv⟩ := exists_ne (0 : waveSide e.2)
  exact hv (Subtype.ext (hl _ v.2 (by rw [phaseD_self]; rfl)))

lemma lens_punctured' (h : Lives g s e t) :
    ∀ᶠ u in 𝓝[≠] t, Lens g s e u :=
  ((plane_vertical h.start.2).isolated h).mono fun _ hu => lens_iff.mpr hu.inj

lemma footD_vert (h : Lives g s e t) :
    HasFDerivAt (fun p => (ray g s (e.1, p) t).1)
      ((footD g s e t).comp (inr ℝ _ _)) e.2 :=
  without_expected_type (phaseD_deriv h.cd1).fst.comp (f := fun p => (e.1, p)) e.2
    ((hasFDerivAt_const e.1 _).prodMk (hasFDerivAt_id _))

lemma lens_fderiv (h : Lives g s e t) :
    Lens g s e t ↔ ∀ v, e.2 ⬝ᵥ v = 0 →
      fderiv ℝ (fun p => (ray g s (e.1, p) t).1) e.2 v = 0 → v = 0 := by
  rw [h.footD_vert.fderiv]; rfl

lemma lens_from (h : Lives g s e t) (hu : Lives g s e u) :
    Lens g t (ray g s e t) u ↔
      ∀ v, footD g s e t v = 0 → footD g s e u v = 0 → ∃ c : ℝ, v = c • radial e := by
  rw [(h.changeStart hu).lens_radial]
  constructor
  · intro hl v hv hw
    rw [← h.footD_comp hu] at hw
    have he : phaseD (ray g) s e t v = (0, (phaseD (ray g) s e t v).2) := Prod.ext hv rfl
    rw [he] at hw
    obtain ⟨c, hc⟩ := hl _ hw
    refine ⟨c, (h.phaseD_eq_radial ..).mp (Prod.ext ?_ hc)⟩
    rw [he]; simp [radial]
  · intro hl w hw
    obtain ⟨v, hv⟩ := h.bijective_phaseD.2 (0, w)
    rw [← hv, h.footD_comp hu] at hw
    obtain ⟨c, hc⟩ := hl v (congrArg Prod.fst hv) hw
    exact ⟨c, congrArg Prod.snd (hv.symm.trans ((h.phaseD_eq_radial ..).mpr hc))⟩

lemma lens_rev' (h : Lives g s e t) :
    Lens g t (ray g s e t) s ↔ Lens g s e t := by
  have hs := lives_refl h.start
  have he := hs.lens_from h
  rw [ray_self] at he
  rw [he, h.lens_from hs]
  exact forall_congr' fun _ => forall_comm

end Lives

lemma Plane.lens (h : Plane e X) {I : Set ℝ} (hI : Convex ℝ I)
    (hl : ∀ u ∈ I, Unfocused g s e X u)
    (ht : t ∈ I) (hu : u ∈ I) (hne : t ≠ u) :
    Lens g t (ray g s e t) u :=
  ((hl t ht).lives.lens_from (hl u hu).lives).mpr
    fun _ => h.twice_vertical hI hl ht hu hne

/-- No conjugacy to initial slice throughout (save at launch)
implies no conjugacies between any two distinct instants. -/
lemma Lives.lens_sub (h : Lives g s e t)
    (hl : ∀ u ∈ uIcc s t, s ≠ u → Lens g s e u) {u v : ℝ}
    (hu : u ∈ uIcc s t) (hv : v ∈ uIcc s t) (hne : u ≠ v) :
    Lens g u (ray g s e u) v := by
  obtain rfl | hnu := eq_or_ne u s
  · rw [ray_self]; exact hl _ hv hne
  obtain rfl | hnv := eq_or_ne v s
  · exact (h.sub hu).lens_rev'.mpr (hl _ hu hne.symm)
  have hc : Convex ℝ (uIcc s t \ {s}) := by
    rcases le_total s t with hst|hst
    · rw [uIcc_of_le hst, Icc_sdiff_left]; exact convex_Ioc ..
    · rw [uIcc_of_ge hst, Icc_sdiff_right]; exact convex_Ico ..
  exact (plane_vertical h.start.2).lens hc
    (fun _ hx => (h.sub hx.1).lens_unfocused_iff.mp (hl _ hx.1 (Ne.symm hx.2)))
    ⟨hu, hnu⟩ ⟨hv, hnv⟩ hne

lemma Lives.lens_rescale' (h : Lives g s e t) {r : ℝ} (hr : 0 < r) :
    Lens g s (rescale r e) t ↔ Lens g s e t := by
  unfold Lens
  refine forall_congr' fun v => imp_congr ?_ (imp_congr ?_ Iff.rfl)
  · change (r • e.2) ⬝ᵥ v = 0 ↔ _
    rw [smul_dotProduct, smul_eq_zero_iff_right hr.ne']
  · have he : r • ((0, v) : Phase) = rescale r (0, v) := Prod.ext (smul_zero _) rfl
    rw [← smul_eq_zero_iff_right hr.ne', ← Prod.smul_fst, ← map_smul,
      he, h.phaseD_rescale hr]; rfl

lemma stable_pair {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ E]
    {ι : Type*} {l : Filter ι} {A : E →L[ℝ] F} {B : E →L[ℝ] G}
    {Ai : ι → E →L[ℝ] F} {Bi : ι → E →L[ℝ] G}
    (ha : Tendsto Ai l (𝓝 A)) (hb : Tendsto Bi l (𝓝 B))
    (h : ∀ v, A v = 0 → B v = 0 → v = 0) :
    ∀ᶠ i in l, ∀ v, Ai i v = 0 → Bi i v = 0 → v = 0 := by
  have hj : Injective (A.prod B) :=
    (injective_iff_map_eq_zero _).mpr fun v he =>
      h v (congrArg Prod.fst he) (congrArg Prod.snd he)
  let L := prodL (𝕜 := ℝ) (S := ℝ) (E := E) (F := F) (G := G)
  have ht : Tendsto (fun i => (Ai i).prod (Bi i)) l (𝓝 (A.prod B)) :=
    L.continuous.continuousAt.tendsto.comp (ha.prodMk_nhds hb)
  filter_upwards [ht.eventually (isOpen_injective.mem_nhds hj)] with i hi v hv he
  exact (injective_iff_map_eq_zero _).mp hi v (Prod.ext hv he)

/-- Openness of injectivity on the momentum-orthogonal side. -/
lemma stable_side {ι : Type*} {l : Filter ι} {p : V 3} {pi : ι → V 3}
    {A : V 3 →L[ℝ] V 3} {Ai : ι → V 3 →L[ℝ] V 3}
    (h : ∀ v, p ⬝ᵥ v = 0 → A v = 0 → v = 0) (hp : Tendsto pi l (𝓝 p))
    (ha : Tendsto Ai l (𝓝 A)) :
    ∀ᶠ i in l, ∀ v, pi i ⬝ᵥ v = 0 → Ai i v = 0 → v = 0 :=
  stable_pair ((dotProductB (n := Fin 3)).continuous.continuousAt.tendsto.comp hp) ha h

lemma Lives.continuous_footD (h : Lives g s e t) :
    ContinuousAt (inputs (footD g)) (s, e, t) :=
  continuousAt_const.clm_comp (continuous_phaseD h.cd1)

lemma Lives.eventually_lens' (h : Lives g s e t) (hl : Lens g s e t) :
    ∀ᶠ y in 𝓝 (s, e, t), Lens g y.1 y.2.1 y.2.2 :=
  stable_side (A := (footD g s e t).comp (inr ℝ _ _)) hl
    continuousAt_snd.fst.snd.tendsto (h.continuous_footD.clm_comp continuousAt_const).tendsto

/-! ## At most two crossings and finite menus -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Y : F →L[ℝ] Phase} {I : Set ℝ}

private lemma no_indefinite [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2)
    (A : E →L[ℝ] F →L[ℝ] ℝ) (B : E →L[ℝ] F) {v w z : E}
    (hneg : A v (B v) < 0) (hn : w ≠ 0)
    (hb : B w = 0) (ha : A w (B v) = 0) (hpos : 0 < A z (B z)) :
    False := by
  have hv : B v ≠ 0 := fun h => hneg.ne (by rw [h, map_zero])
  let L := (fst ℝ ℝ ℝ).smulRight v + (snd ℝ ℝ ℝ).smulRight w
  have hi : Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,b⟩ (he : a • v + b • w = 0)
    have hz := congrArg B he
    rw [map_add, map_smul, map_smul, hb, smul_zero, add_zero, map_zero] at hz
    obtain rfl := (smul_eq_zero.mp hz).resolve_right hv
    rw [zero_smul, zero_add] at he
    exact Prod.ext rfl ((smul_eq_zero.mp he).resolve_right hn)
  obtain ⟨⟨a,b⟩, rfl⟩ := (inj_iff_surj L (by simp [Module.finrank_prod, hd])).mp hi z
  apply hpos.not_ge
  change A (a • v + b • w) (B (a • v + b • w)) ≤ 0
  rw [map_add B, map_smul B, map_smul B, hb, smul_zero, add_zero, map_smul,
    map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, ha, smul_zero,
    add_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg a) hneg.le

/-- On an interval of regular projection for a reference plane X,
any other plane Y has at most two focal times. -/
lemma Plane.not_three (h : Plane e X) (hI : Convex ℝ I)
    (hl : ∀ u ∈ I, Unfocused g s e X u)
    (hy : Plane e Y) {r : ℝ}
    (hr : r ∈ I) (ht : t ∈ I) (hu : u ∈ I) (hrt : r < t) (htu : t < u)
    (h₁ : ¬ Injective (footJac g s e Y r)) (h₂ : ¬ Injective (footJac g s e Y t))
    (h₃ : ¬ Injective (footJac g s e Y u)) : False := by
  have := hy.finite
  have fail {a} (ha : ¬ Injective (footJac g s e Y a)) :
      ∃ v, footD g s e a (Y v) = 0 ∧ v ≠ 0 :=
    by rw [injective_iff_map_eq_zero] at ha; push Not at ha; exact ha
  obtain ⟨v,hv,vn⟩ := fail h₁
  obtain ⟨w,hw,wn⟩ := fail h₂
  obtain ⟨z,hz,zn⟩ := fail h₃
  -- At the middle time the quadratic pairing would have both signs
  -- (from v and z), and yet also a kernel (from w).
  let Ph (a : ℝ) (x : F) := dtaut (Y x) (X (footCoord g s e X a (Y x)))
  have mono {a x} (ha : a ∈ I) (hx : footD g s e a (Y x) = 0) (hn : x ≠ 0) :
      StrictAntiOn (fun b => Ph b x) I ∧ Ph a x = 0 :=
    ⟨h.anti_vertical hI hl ha hx (fun c he => hn (hy.transverse x c he)), by
      unfold Ph; rw [h.coord_vertical (hl a ha) hx, map_zero, dtaut_eq, map_zero]⟩
  have hneg : Ph t v < 0 := by
    obtain ⟨hm, he⟩ := mono hr hv vn
    exact (hm hr ht hrt).trans_eq he
  have hpos : 0 < Ph t z := by
    obtain ⟨hm, he⟩ := mono hu hz zn
    exact he.symm.trans_lt (hm ht hu htu)
  have lt := (hl t ht).lives
  refine no_indefinite hy.dim (dtautB.comp Y)
    (X.comp ((footCoord g s e X t).comp Y))
    (v := v) (z := z) hneg wn ?_ ?_ hpos
  · rw [comp_apply, comp_apply, h.coord_vertical (hl t ht) hw, map_zero]
  · change dtaut (Y w) (X (footCoord g s e X t (Y v))) = 0
    rw [← lt.pair_vertical hw, ← footJac_apply, h.resolve (hl t ht) (hy.contact v),
      lt.pair_vertical hw, hy.isotropic]

lemma Plane.at_most_two (h : Plane e X) (hI : Convex ℝ I)
    (hl : ∀ u ∈ I, Unfocused g s e X u)
    (hy : Plane e Y) {M : Finset ℝ} (hm : ∀ t ∈ M, t ∈ I)
    (hn : ∀ t ∈ M, ¬ Injective (footJac g s e Y t)) : M.card ≤ 2 := by
  by_contra! hc
  have hmem := M.orderEmbOfFin_mem rfl
  have hlt := (M.orderEmbOfFin rfl).strictMono
  have h0 := hmem ⟨0, by omega⟩
  have h1 := hmem ⟨1, by omega⟩
  have h2 := hmem ⟨2, hc⟩
  exact h.not_three hI hl hy (hm _ h0) (hm _ h1) (hm _ h2)
    (hlt (by change 0 < 1; decide)) (hlt (by change 1 < 2; decide))
    (hn _ h0) (hn _ h1) (hn _ h2)

lemma Plane.pair_menu (h : Plane e X) (hI : Convex ℝ I)
    (hl : ∀ u ∈ I, Unfocused g s e X u)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Z : G →L[ℝ] Phase}
    (hy : Plane e Y) (hz : Plane e Z)
    {M : Finset ℝ} (hm : ∀ t ∈ M, t ∈ I) (hc : 4 < M.card) :
    ∃ t ∈ M, Injective (footJac g s e Y t) ∧ Injective (footJac g s e Z t) := by
  classical
  by_contra! hn
  rw [← Finset.card_filter_add_card_filter_not (fun t => Injective (footJac g s e Y t))] at hc
  exact hc.not_ge (Nat.add_le_add
    (h.at_most_two hI hl hz (fun t ht => hm _ (Finset.mem_filter.mp ht).1)
      (fun t ht => hn _ (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2))
    (h.at_most_two hI hl hy (fun t ht => hm _ (Finset.mem_filter.mp ht).1)
      (fun t ht => (Finset.mem_filter.mp ht).2)))

/-- Pure position variations in directions orthogonal to momentum. -/
def horizontalPlane (p : V 3) : waveSide p →L[ℝ] Phase :=
  (inl ℝ _ _).comp (waveSide p).subtypeL

lemma plane_horizontal (he : e.2 ≠ 0) : Plane e (horizontalPlane e.2) where
  dim := waveSide_dim he
  contact v := v.2
  isotropic v w := by
    change (0 : V 3) ⬝ᵥ (w : V 3) - (0 : V 3) ⬝ᵥ (v : V 3) = 0
    simp
  transverse v c hv := by
    have h : (v : V 3) = c • 0 := congrArg Prod.fst hv
    exact Subtype.ext (h.trans (smul_zero _))

lemma horizontal_short (h : Lives g s e s) :
    ∀ᶠ y in 𝓝 (s, e, s),
      Unfocused g y.1 y.2.1 (horizontalPlane y.2.1.2) y.2.2 := by
  have hc : ContinuousAt (fun y => (footD g y.1 y.2.1 y.2.2).comp (inl ℝ _ _)) (s, e, s) :=
    h.continuous_footD.clm_comp continuousAt_const
  have hi : Injective ((footD g s e s).comp (inl ℝ _ _)) := by
    rw [footD_self]; exact Function.injective_id
  filter_upwards [h.eventually, hc.eventually (isOpen_injective.eventually_mem hi)]
    with y hl hi
  exact ⟨hl, fun _ _ he => Subtype.ext (hi he)⟩

lemma horizontal_short_compact {K : Set Phase} (hk : IsCompact K)
    (hl : ∀ e ∈ K, Lives g s e s) :
    ∃ I ∈ 𝓝 s, Convex ℝ I ∧
      ∀ t ∈ I, ∀ e ∈ K, Unfocused g s e (horizontalPlane e.2) t := by
  have ht : ∀ᶠ t in 𝓝 s, ∀ e ∈ K, Unfocused g s e (horizontalPlane e.2) t := by
    refine hk.eventually_all fun e he => ?_
    exact (tendsto_const_nhds.prodMk_nhds (tendsto_snd.prodMk_nhds tendsto_fst)).eventually
      (horizontal_short (hl e he))
  obtain ⟨ε, he, hm⟩ := Metric.mem_nhds_iff.mp ht
  exact ⟨_, Metric.ball_mem_nhds s he, convex_ball .., fun _ ht => hm ht⟩

/-- A five-time menu of regular slices for pairs of Lagrangian planes. -/
lemma plane_menu (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set Phase} (hk : IsCompact K) (hl : ∀ e ∈ K, Lives g s e s)
    {T : Set ℝ} (ht : ∃ᶠ t in 𝓝[≠] s, t ∈ T) :
    ∃ M : Finset ℝ, (M : Set ℝ) ⊆ T ∧ M.card = 5 ∧
      ∀ e ∈ K, ∀ (X : E →L[ℝ] Phase) (Y : F →L[ℝ] Phase), Plane e X → Plane e Y →
        ∃ t ∈ M, Lives g s e t ∧ Injective (footJac g s e X t) ∧
          Injective (footJac g s e Y t) := by
  obtain ⟨I, hi, hI, hu⟩ := horizontal_short_compact hk hl
  have hinf : (T ∩ I).Infinite := by
    intro hf
    have he : ∀ᶠ t in 𝓝 s, t ∉ (T ∩ I) \ {s} :=
      hf.sdiff.isClosed.isOpen_compl.eventually_mem (by simp)
    apply ht
    filter_upwards [mem_nhdsWithin_of_mem_nhds hi, he.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t hi he hn ht
    exact he ⟨⟨ht, hi⟩, hn⟩
  obtain ⟨M, hm, hc⟩ := hinf.exists_subset_card_eq 5
  refine ⟨M, hm.trans inter_subset_left, hc, fun e he X Y hx hy => ?_⟩
  obtain ⟨t, ht, hp⟩ := (plane_horizontal (hl e he).start.2).pair_menu hI
    (fun t ht => hu t ht e he) hx hy (M := M) (fun t ht => (hm ht).2) (by omega)
  exact ⟨t, ht, (hu t (hm ht).2 e he).lives, hp⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
