module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Ambient isotopies: extension and periodization
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Atlas

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter
open scoped ContDiff Matrix Topology

/-!
## Isotopy extension by open-closed induction

A sufficiently small multiple of a compactly supported displacement is
compactly isotopic to zero. Apply to consecutive increments along the
segment of germs with invertible derivatives; local constancy and
connectedness make quantitative bounds unnecessary.
-/

section

abbrev X := V 3

/-- Compactly supported ambient isotopy (all real times). -/
structure Iso where
  f : ℝ → X ≃ X
  init : ∀ x, f 0 x = x
  cd : ContDiff ℝ ∞ (fun z : ℝ × X => f z.1 z.2)
  cd_inv : ContDiff ℝ ∞ (fun z : ℝ × X => (f z.1).symm z.2)
  compact : ∃ K : Set X, IsCompact K ∧ ∀ t x, x ∉ K → f t x = x

namespace Iso

def refl : Iso where
  f _ := .refl _
  init _ := rfl
  cd := contDiff_snd
  cd_inv := contDiff_snd
  compact := ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩

def symm (i : Iso) : Iso where
  f t := (i.f t).symm
  init x := (i.f _).symm_apply_eq.mpr (i.init x).symm
  cd := i.cd_inv
  cd_inv := i.cd
  compact := i.compact.imp fun _ h =>
    ⟨h.1, fun t x hx => (i.f _).symm_apply_eq.mpr (h.2 t x hx).symm⟩

@[simp] theorem symm_symm (i : Iso) : i.symm.symm = i := rfl

def trans (i j : Iso) : Iso where
  f t := (i.f t).trans (j.f t)
  init x := by rw [Equiv.trans_apply, i.init, j.init]
  cd := j.cd.comp (contDiff_fst.prodMk i.cd)
  cd_inv := i.cd_inv.comp (contDiff_fst.prodMk j.cd_inv)
  compact := by
    obtain ⟨K, kc, hk⟩ := i.compact
    obtain ⟨L, lc, hl⟩ := j.compact
    refine ⟨_, kc.union lc, fun t x hx => ?_⟩
    rw [Equiv.trans_apply, hk _ _ (fun h => hx (.inl h)), hl _ _ (fun h => hx (.inr h))]

theorem continuous (i : Iso) (t : ℝ) : Continuous (i.f t) :=
  i.cd.continuous.comp (continuous_const.prodMk continuous_id)

end Iso

open scoped NNReal in
private theorem diffeo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Nontrivial E] {G : E → E} (cd : ContDiff ℝ ∞ G) (kc : HasCompactSupport G) :
    ∀ᶠ a : ℝ in 𝓝 0, ∃ e : E ≃ E,
      (∀ x, e x = x + a • G x) ∧ ContDiff ℝ ∞ e.symm := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport kc cd (by simp)
  filter_upwards [show ∀ᶠ a : ℝ in 𝓝 0, ‖a‖₊ * C < 1 from
    (continuous_nnnorm.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simp)] with a ha
  let g := fun x => a • G x
  have cg : ContDiff ℝ ∞ g := contDiff_const.smul cd
  have lip : LipschitzWith (‖a‖₊ * C) g := (lipschitzWith_smul a).comp hC
  let e := ContinuousLinearEquiv.refl ℝ E
  have appr : ApproximatesLinearOn (id + g) (e : E →L[ℝ] E) univ (‖a‖₊ * C) := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
    change LipschitzOnWith _ (id + g - id) _
    rw [add_sub_cancel_left]
    exact lip.lipschitzOnWith
  let h := appr.toHomeomorph _ (Or.inr <| by
    change _ < ‖(1 : E →L[ℝ] E)‖₊⁻¹
    simpa using ha)
  have small (x : E) : ‖-fderiv ℝ g x‖ < 1 := by
    rw [norm_neg]
    exact lt_of_le_of_lt (norm_fderiv_le_of_lipschitz ℝ lip) ha
  let d x := ContinuousLinearEquiv.ofUnit <| Units.oneSub _ (small x)
  refine ⟨h.toEquiv, fun _ => rfl,
    h.contDiff_symm (f₀' := d) (fun x => ?_) (contDiff_id.add cg)⟩
  change HasFDerivAt (id + g) (1 - -fderiv ℝ g x) x
  rw [sub_neg_eq_add]
  exact (hasFDerivAt_id x).add ((cg.differentiable (by simp)) x).hasFDerivAt

open Metric

private theorem extend_small {H : X → X} {c : X} {r : ℝ} (hr : 0 < r)
    (cd : ∀ x ∈ closedBall c r, ContDiffAt ℝ ∞ H x) :
    ∀ᶠ a : ℝ in 𝓝 0, ∃ i : Iso,
      ∀ x ∈ closedBall c (r/2), i.f 1 x = x + a • H x := by
  let b : ContDiffBump ((1 : ℝ), c) := ⟨r/2, r, by linarith, by linarith⟩
  let G : ℝ × X → ℝ × X := fun z => (0, b z • z.1 • H z.2)
  have off (z) (hz : z ∉ closedBall (1,c) r) : G z = 0 := by
    simp [G, b.zero_of_le_dist (le_of_not_ge hz)]
  have cg : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z ∈ closedBall (1,c) r
    · rw [mem_closedBall, Prod.dist_eq, max_le_iff] at h
      exact contDiffAt_const.prodMk (b.contDiff.contDiffAt.smul
        (contDiffAt_fst.smul ((cd _ h.2).comp _ contDiffAt_snd)))
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((isClosed_closedBall.isOpen_compl.eventually_mem h).mono off)
  filter_upwards [diffeo cg (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) (fun z hz => by_contra fun h => hz (off z h)))] with a he
  obtain ⟨e, ee, ec⟩ := he
  have fst (z) : (e z).1 = z.1 := by simp [ee, G]
  let f (t : ℝ) : X ≃ X := {
    toFun x := (e (t,x)).2
    invFun x := (e.symm (t,x)).2
    left_inv x := by
      dsimp only
      rw [show (t, (e (t,x)).2) = e (t,x) from Prod.ext (fst (t,x)).symm rfl,
        Equiv.symm_apply_apply]
    right_inv x := by
      have h := fst (e.symm (t,x))
      rw [Equiv.apply_symm_apply] at h
      dsimp only
      rw [show (t, (e.symm (t,x)).2) = e.symm (t,x) from Prod.ext h rfl,
        Equiv.apply_symm_apply]
  }
  refine ⟨⟨f, fun x => ?_, ?_, ec.snd, _, isCompact_closedBall c r, fun t x h => ?_⟩,
    fun x h => ?_⟩
  · simp [f, ee, G]
  · have ce : ContDiff ℝ ∞ e := by
      rw [funext ee]
      exact contDiff_id.add (cg.const_smul a)
    exact ce.snd
  · change (e (t,x)).2 = _
    rw [ee, off, smul_zero, add_zero]
    rw [mem_closedBall, Prod.dist_eq, max_le_iff]
    exact fun h' => h h'.2
  · have : (1,x) ∈ closedBall ((1 : ℝ),c) (r/2) := by
      rw [mem_closedBall, Prod.dist_eq, max_le_iff]
      exact ⟨by simp; linarith, h⟩
    change (e (1,x)).2 = _
    simp [ee, G, b.one_of_mem_closedBall this]

/-- A map extends to an ambient isotopy; agreement on a germ or a set. -/
def Extends (l : Filter X) (f : X → X) : Prop := ∃ i : Iso, ⇑(i.f 1) =ᶠ[l] f

theorem Extends.refl {l} : Extends l id := ⟨Iso.refl, EventuallyEq.rfl⟩

theorem Extends.comp {l l' : Filter X} {g f} (hg : Extends l' g) (hf : Extends l f)
    (tend : Tendsto f l l') : Extends l (g ∘ f) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨i.trans j, ?_⟩
  filter_upwards [hi, tend.eventually hj] with x h k
  exact (congrArg (j.f 1) h).trans k

private theorem step_segment {l : Filter X} (f g : X → X) (init : Extends l f)
    (step : ∀ t : ℝ, ∃ (H : X → X) (c : X) (r : ℝ), 0 < r ∧
      (∀ x ∈ closedBall c r, ContDiffAt ℝ ∞ H x) ∧
      (∀ᶠ x in l, (f + t • g) x ∈ closedBall c (r/2) ∧ H ((f + t • g) x) = g x)) :
    Extends l (f + g) := by
  suffices lc : IsLocallyConstant (fun t : ℝ => Extends l (f + t • g)) by
    simpa using (lc.apply_eq_of_preconnectedSpace 0 1).mp (by simpa)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  obtain ⟨H, c, r, hr, cd, ok⟩ := step t
  have sub : Tendsto (· - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuousAt_id (x := t)).tendsto.sub (tendsto_const_nhds (x := t))
  filter_upwards [sub.eventually (extend_small hr cd)] with s h
  obtain ⟨i, hi⟩ := h
  have eq : ∀ᶠ x in l, i.f 1 ((f + t • g) x) = (f + s • g) x := by
    filter_upwards [ok] with x hx
    rw [hi _ hx.1, hx.2, sub_smul]
    simp only [Pi.add_apply, Pi.smul_apply]
    abel
  apply propext
  constructor <;> rintro ⟨j, hj⟩
  · refine ⟨j.trans i.symm, ?_⟩
    filter_upwards [eq, hj] with x h k
    exact (i.f 1).symm_apply_eq.mpr (k.trans h.symm)
  · refine ⟨j.trans i, ?_⟩
    filter_upwards [eq, hj] with x h k
    exact (congrArg (i.f 1) k).trans h

/-- Ambient isotopy effecting a translation on a compact set. -/
theorem extend_translate {K : Set X} (kc : IsCompact K) (v : X) :
    ∃ i : Iso, ∀ x ∈ K, i.f 1 x = x + v := by
  change Extends (𝓟 K) (id + fun _ => v)
  apply step_segment _ _ Extends.refl
  intro t
  obtain ⟨R, hR, bound⟩ := (kc.image (continuous_id.add (continuous_const (y := t • v))))
    |>.isBounded.subset_closedBall_lt 0 0
  refine ⟨fun _ => v, 0, R*2, by linarith, fun _ _ => contDiffAt_const, ?_⟩
  rw [eventually_principal, mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact fun x hx => ⟨bound ⟨_, hx, rfl⟩, rfl⟩

theorem extend_segment {x : X} (f g : X → X)
    (cf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (cg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)
    (init : Extends (𝓝 x) f)
    (der : ∀ t : ℝ, ∃ d : X ≃L[ℝ] X, HasFDerivAt (f + t • g) (d : X →L[ℝ] X) x) :
    Extends (𝓝 x) (f + g) := by
  apply step_segment _ _ init
  intro t
  obtain ⟨d, hd⟩ := der t
  let F := f + t • g
  have cF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y := by
    filter_upwards [cf, cg] with y hf hg
    exact hf.add (hg.const_smul t)
  have c := cF.self_of_nhds
  let e := c.toOpenPartialHomeomorph F hd (by simp)
  have hx : x ∈ e.source := c.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hx' : F x ∈ e.target := e.map_source hx
  have tend : Tendsto e.symm (𝓝 (F x)) (𝓝 x) := by
    simpa only [show e.symm (F x) = x from e.left_inv hx]
      using (e.continuousAt_symm hx').tendsto
  have inv := (c.continuousAt_fderiv (by simp)).eventually
    (ContinuousLinearEquiv.isOpen.eventually_mem ⟨d, hd.fderiv.symm⟩)
  have cd : ∀ᶠ z in 𝓝 (F x), ContDiffAt ℝ ∞ (g ∘ e.symm) z := by
    filter_upwards [e.open_target.eventually_mem hx', tend.eventually cg,
      tend.eventually cF, tend.eventually inv] with z hz hg hF hinv
    obtain ⟨d', hd'⟩ := hinv
    refine hg.comp _ (e.contDiffAt_symm (f₀' := d') hz ?_ hF)
    rw [hd']
    exact (hF.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp cd
  refine ⟨g ∘ e.symm, F x, r, hr, fun _ hy => sub hy, ?_⟩
  filter_upwards [e.open_source.eventually_mem hx, c.continuousAt.eventually
    (closedBall_mem_nhds _ (half_pos hr))] with y hy h
  exact ⟨h, congrArg g (e.left_inv hy)⟩

end

/-!
## Isotopy extension for germs with derivative of determinant one

Decompose the linear part into shears; they and the nonlinear
remainder admit straight-line interpolation.
-/

section

open Matrix SpecialLinearGroup
local notation "shear" => SpecialLinearGroup.transvection

private theorem diag {i j : Fin 3} (h : i ≠ j) (a : ℝ) (ha : a ≠ 0) :
    diag2n h a ha = shear h (a-1) * shear h.symm 1 * shear h (a⁻¹-1) * shear h.symm (-a) := by
  apply Subtype.ext
  apply ext_of_mulVec_single
  intro b
  generalize (Pi.single b 1 : X) = x
  funext k
  simp only [diag2n_coe, SpecialLinearGroup.coe_mul, transvection_coe, ← mulVec_mulVec,
    mulVec_diagonal, add_mulVec, one_mulVec, single_mulVec, Pi.add_apply, Function.update_apply,
    Pi.zero_apply]
  by_cases hi : k = i
  · subst k
    simp [h, h.symm]
    field_simp
    ring
  by_cases hj : k = j
  · subst k
    simp [h, h.symm]
    field_simp
    ring
  simp [hi, hj]

private def lin (A : SpecialLinearGroup (Fin 3) ℝ) : X ≃L[ℝ] X :=
  (SpecialLinearGroup.toLin' A).toContinuousLinearEquiv

private theorem linear (A : SpecialLinearGroup (Fin 3) ℝ) :
    ∀ x : X, Extends (𝓝 x) (lin A) := by
  let P (B : SpecialLinearGroup (Fin 3) ℝ) := ∀ x : X, Extends (𝓝 x) (lin B)
  have mul B C (b : P B) (c : P C) : P (B * C) := by
    intro x
    have : ⇑(lin (B*C)) = (lin B) ∘ (lin C) := by
      unfold lin
      rw [map_mul]
      rfl
    rw [this]
    exact (b _).comp (c x) (lin C).continuous.continuousAt
  have ok i j (h : i ≠ j) (a : ℝ) : P (shear h a) := by
    let G := matCL 3 3 (single i j a)
    have eq (t : ℝ) : id + t • ⇑G = ⇑(lin (shear h (t • a))) := by
      funext x
      change x + t • (single i j a *ᵥ x) = (1 + single i j (t • a)) *ᵥ x
      rw [add_mulVec, one_mulVec, ← Matrix.smul_single, smul_mulVec]
    intro x
    rw [← show id + ⇑G = ⇑(lin (shear h a)) by simpa using eq 1]
    refine extend_segment _ _ (Eventually.of_forall fun _ => contDiffAt_id)
      (Eventually.of_forall fun _ => G.contDiff.contDiffAt) Extends.refl
      fun t => ⟨lin (shear h (t • a)), ?_⟩
    rw [eq]
    exact (lin _).hasFDerivAt
  refine diagonal_transvection_induction' P A ?_ ok mul
  intro i j h a ha
  rw [diag h a ha]
  refine mul _ _ (mul _ _ (mul _ _ ?_ ?_) ?_) ?_ <;> exact ok _ _ _ _

theorem extend_germ {f : X → X} {x : X} (cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (det : (jacmat f x).det = 1) : Extends (𝓝 x) f := by
  let d := lin ⟨_,det⟩
  have df : HasFDerivAt f (d : X →L[ℝ] X) x := by
    change HasFDerivAt f (matCL 3 3 (jacmat f x)) x
    rw [show matCL 3 3 (jacmat f x) = fderiv ℝ f x from (matCL 3 3).apply_symm_apply _]
    exact (cd.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  rw [← add_sub_cancel ⇑d f]
  refine extend_segment _ _ (Eventually.of_forall fun _ => d.contDiff.contDiffAt)
    (cd.mono fun _ h => h.sub d.contDiff.contDiffAt) (linear _ _) (fun t => ⟨d, ?_⟩)
  simpa using d.hasFDerivAt.add ((df.sub d.hasFDerivAt).const_smul t)

end

/-!
## Periodizing a small ambient isotopy
-/

section

open Metric
namespace Iso

def scale (i : Iso) {a : ℝ} (ha : 0 < a) : Iso where
  f t := {
    toFun x := a • i.f t (a⁻¹ • x)
    invFun x := a • (i.f t).symm (a⁻¹ • x)
    left_inv x := by simp [ha.ne']
    right_inv x := by simp [ha.ne'] }
  init x := by simp [i.init, ha.ne']
  cd := (i.cd.comp (contDiff_fst.prodMk (contDiff_snd.const_smul a⁻¹))).const_smul a
  cd_inv := (i.cd_inv.comp (contDiff_fst.prodMk (contDiff_snd.const_smul a⁻¹))).const_smul a
  compact := by
    obtain ⟨K, kc, h⟩ := i.compact
    refine ⟨_, kc.image (continuous_const_smul a), fun t x hx => ?_⟩
    change a • i.f t (a⁻¹ • x) = x
    have e := smul_inv_smul₀ ha.ne' x
    rw [h t _ (fun h => hx ⟨_, h, e⟩), e]

theorem scale_symm (i : Iso) {a : ℝ} (ha : 0 < a) :
    i.symm.scale ha = (i.scale ha).symm := rfl

def Small (i : Iso) : Prop :=
  ∀ t x, 1/10 ≤ ‖x‖ → i.f t x = x

private theorem maps {i : Iso} (hi : i.Small) (t : ℝ) {x : X} (hx : ‖x‖ < 2/5) :
    ‖i.f t x‖ < 2/5 := by
  by_contra! h
  rw [(i.f t).injective (hi t _ (le_trans (by norm_num) h))] at h
  exact hx.not_ge h

theorem shrink {K : Set X} (kc : IsCompact K) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ x ∈ K, ‖a • x‖ < 1/10 := by
  obtain ⟨R, _, h⟩ := kc.isBounded.subset_closedBall_lt 0 0
  filter_upwards [show ∀ᶠ a : ℝ in 𝓝 0, ‖a‖ * R < 1/10 from
    (continuous_norm.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by norm_num)] with a ha x hx
  rw [norm_smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (h hx))
    (norm_nonneg _)) ha

theorem scale_small (i : Iso) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ ha : 0 < a, (i.scale ha).Small := by
  obtain ⟨K, kc, h⟩ := i.compact
  filter_upwards [shrink kc] with a hmem ha t x hx
  change a • i.f t (a⁻¹ • x) = x
  have e := smul_inv_smul₀ ha.ne' x
  rw [h, e]
  intro hh
  exact hx.not_gt (by simpa only [e] using hmem _ hh)

def grid : (Fin 3 → ℤ) →+ X where
  toFun k j := k j
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def Near (x : X) := ∃ k, dist x (grid k) < 2/5

open Classical in
def periodic (i : Iso) (t : ℝ) (x : X) : X :=
  if h : Near x then i.f t (x - grid h.choose) + grid h.choose else x

private theorem far (i : Iso) (t : ℝ) {x : X} (h : ¬Near x) : i.periodic t x = x :=
  dite_eq_right h

private theorem close (i : Iso) (t : ℝ) {x : X} {k} (hx : dist x (grid k) < 2/5) :
    i.periodic t x = i.f t (x - grid k) + grid k := by
  have h : Near x := ⟨_,hx⟩
  have bound : dist (grid k) (grid h.choose) < 1 :=
    lt_of_le_of_lt (dist_triangle _ x _) (by rw [dist_comm _ x]; linarith [h.choose_spec])
  have eq : k = h.choose := by
    funext j
    have sm : dist (k j : ℝ) (h.choose j : ℝ) < 1 :=
      lt_of_le_of_lt (dist_le_pi_dist (grid k) (grid h.choose) j) bound
    rw [Real.dist_eq] at sm
    have : |k j - h.choose j| < 1 := by exact_mod_cast sm
    rw [abs_lt] at this
    omega
  rw [periodic, dite_eq_left h, eq]

theorem periodic_eq (i : Iso) (t : ℝ) {x : X} (hx : ‖x‖ < 2/5) :
    i.periodic t x = i.f t x := by
  simpa using i.close t (x := x) (k := 0) (by simpa)

theorem periodic_cube {i : Iso} (hi : i.Small) (t : ℝ) :
    MapsTo (i.periodic t) (ball 0 (2/5)) (ball 0 (2/5)) := by
  intro x hx
  rw [mem_ball_zero_iff] at *
  rw [periodic_eq _ _ hx]
  exact maps hi t hx

theorem periodic_inv {i : Iso} (hi : i.Small) (t : ℝ) (x : X) :
    i.symm.periodic t (i.periodic t x) = x := by
  by_cases h : Near x
  · obtain ⟨k,hk⟩ := h
    rw [i.close t hk, i.symm.close t (k := k), add_sub_cancel_right]
    · simp [symm]
    · rw [dist_eq_norm, add_sub_cancel_right]
      exact maps hi t hk
  · rw [i.far t h, i.symm.far t h]

theorem periodic_id {i : Iso} {t : ℝ} (id : ∀ x, i.f t x = x) (x : X) :
    i.periodic t x = x := by
  simp [periodic, id]

theorem periodic_grid (i : Iso) (t : ℝ) (x : X) (k : Fin 3 → ℤ) :
    i.periodic t (x + grid k) = i.periodic t x + grid k := by
  by_cases h : Near x
  · obtain ⟨l,hl⟩ := h
    have shifted : dist (x + grid k) (grid (l+k)) < 2/5 := by simpa
    rw [i.close _ hl, i.close _ shifted, map_add, add_sub_add_right_eq_sub, add_assoc]
  · rw [i.far t h, i.far]
    rintro ⟨l,hl⟩
    apply h
    refine ⟨l-k, ?_⟩
    rwa [map_sub, ← dist_add_right _ _ (grid k), sub_add_cancel]

theorem periodic_cd {i : Iso} (hi : i.Small) :
    ContDiff ℝ ∞ (fun z : ℝ × X => i.periodic z.1 z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : Near z.2
  · obtain ⟨k,hk⟩ := h
    have cd : ContDiff ℝ ∞ (fun y : ℝ × X => i.f y.1 (y.2 - grid k) + grid k) :=
      (i.cd.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add contDiff_const
    apply cd.contDiffAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      (isOpen_ball.eventually_mem hk)] with y hy
    exact i.close _ hy
  · apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      (ball_mem_nhds z.2 (by norm_num : (0:ℝ) < 1/10))] with y hy
    change dist y.2 z.2 < 1/10 at hy
    by_cases h' : Near y.2
    · obtain ⟨k,hk⟩ := h'
      rw [i.close _ hk, hi, sub_add_cancel]
      rw [← dist_eq_norm]
      have d : ¬dist z.2 (grid k) < 2/5 := fun H => h ⟨_,H⟩
      rw [dist_comm] at hy
      linarith [dist_triangle z.2 y.2 (grid k)]
    · exact i.far _ h'

end Iso

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Atlas
