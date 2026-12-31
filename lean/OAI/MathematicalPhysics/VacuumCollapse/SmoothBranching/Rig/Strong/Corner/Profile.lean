module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.StrongAct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNSeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Limiting jump profile (Nd1–2)

Stretch the axial coordinate. Pulling back the longitudinal transition to
this chart, the half-phase difference is the sum of

* the imposed sky tilt,
* amplitude times the stretched impulse, and
* a gradient error which, after all stretching losses, is still infinitesimal.

We also have to render the result in actual incoming cut coordinates (a
nonlinear chart). We prove convergence through five derivatives there,
including global escape control of the gradient.

See `jump_model`: for any corner in the relevant ultrafilter regime, the
delay `G` converges (compact C⁵ and also gradient at infinity) to an explicit
`ramp` with tilt 1 (ordinary) or 2 (aperture).

We also develop the calculus of this limiting profile, including the
preconditioning step at an aperture (fold): see `target`, `kernel`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Code _root_.Set _root_.Filter Ultra
open Hb hiding Phase
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Profile calculus -/

section
variable {E : Type} [NormedAddCommGroup E] {x : Hy E} {x₀ : E}

lemma limit_of_bound [ProperSpace E] (hx : ‖x‖ ≲ 1) : ∃ x₀, Near (𝓝 x₀) x := by
  obtain ⟨C, h⟩ := bound_one_iff.mp hx
  exact exists_near_of_norm_le (h.mono fun q => (le_abs_self _).trans q)

lemma bound_of_limit (hx : Near (𝓝 x₀) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, _, h⟩ := hx.bounded
  ugrow [h]

lemma diff_small (hx : Near (𝓝 x₀) x) : ‖x - x₀‖ ≺ 1 := by
  simpa only [dist_eq_norm_sub] using near_nhds_iff.mp hx

lemma at_zero : Near (𝓝 0) x ↔ ‖x‖ ≺ 1 := by simp only [near_nhds_iff, dist_zero_right]

end

section

variable {E F D : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
 [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Convergence on compacta through order five, plus gradient convergence at infinity. -/
structure Model (f : Hy (E → F)) (f₀ : E → F) (L : E →L[ℝ] F) : Prop where
  localJet {x : Hy E} {x₀ : E} : Near (𝓝 x₀) x → NearJet 5 f f₀ x x₀
  diff : Ev (Differentiable ℝ f)
  tail {x : Hy E} : 1 ≺ ‖x‖ → Near (𝓝 L) (fderiv ℝ f x)

namespace Model

variable {f g : Hy (E → F)} {f₀ g₀ : E → F} {L S : E →L[ℝ] F}

lemma congr (h : Model f f₀ L) (he : Ev (f = g)) (he₀ : f₀ = g₀)
    (hL : L = S) : Model g g₀ S := by
  subst g₀ S
  refine ⟨fun hx => (h.localJet hx).congr ?_ .rfl, ?_, fun hx => (h.tail hx).congr ?_⟩
  · exact he.mono fun e => e ▸ EventuallyEq.rfl
  · filter_upwards [he, h.diff] with _ e u; exact e ▸ u
  · exact he.mono fun e => by rw [e]

lemma linear {l : Hy (E →L[ℝ] F)} (hl : Near (𝓝 L) l) : Model (fun x => l x) L L where
  localJet hx := (NearJet.const hl hx).clm_apply (.id hx)
  diff := Ev.of_forall (by intro; exact l.differentiable)
  tail _ := hl.congr (Ev.of_forall l.fderiv.symm)

lemma add (h : Model f f₀ L) (k : Model g g₀ S) :
    Model (fun x => f x + g x) (fun x => f₀ x + g₀ x) (L + S) where
  localJet hx := (h.localJet hx).add (k.localJet hx)
  diff := (h.diff.and k.diff).mono fun p => p.1.add p.2
  tail hx := by
    apply ((h.tail hx).add (k.tail hx)).congr
    exact (h.diff.and k.diff).mono fun p => (fderiv_fun_add (p.1 _) (p.2 _)).symm

lemma near_comp {a : Hy (F →L[ℝ] D)} {b : Hy (E →L[ℝ] F)} {A : F →L[ℝ] D}
    (ha : Near (𝓝 A) a) (hb : Near (𝓝 L) b) :
    Near (𝓝 (A.comp L)) (a.comp b) :=
  (ha.prodMk hb).map_nhds (continuous_fst.continuousAt.clm_comp continuous_snd.continuousAt)

lemma post {a : Hy (F →L[ℝ] D)} {A : F →L[ℝ] D}
    (h : Model f f₀ L) (ha : Near (𝓝 A) a) :
    Model (fun x => a (f x)) (fun x => A (f₀ x)) (A.comp L) where
  localJet hx := (NearJet.const ha hx).clm_apply (h.localJet hx)
  diff := h.diff.mono fun hd => a.differentiable.comp hd
  tail hx := (near_comp ha (h.tail hx)).congr (h.diff.mono fun hd =>
    (a.hasFDerivAt.comp _ (hd _).hasFDerivAt).fderiv.symm)

local notation "Id" => ContinuousLinearMap.id ℝ E

variable [FiniteDimensional ℝ E]

lemma tail_or_near (x : Hy E) : 1 ≺ ‖x‖ ∨ ∃ x₀, Near (𝓝 x₀) x := by
  by_cases hx : ‖x‖ ≲ 1
  · exact Or.inr (limit_of_bound hx)
  exact Or.inl hx

variable {φ : Hy (E → E)}

private lemma near_id (h : Model φ id Id) (x : Hy E) : Near (𝓝 Id) (fderiv ℝ φ x) := by
  rcases tail_or_near x with h' | ⟨_, hx⟩
  · exact h.tail h'
  · simpa only [fderiv_id] using (h.localJet hx).near_fderiv (by decide)

/-- Every point has a nearby preimage; quantitative only to use at limited points. -/
private lemma onto (h : Model φ id Id) (y : Hy E) :
    ∃ x : Hy E, Ev (φ x = y) ∧ dist y x ≲ ‖φ y - y‖ := by
  have hb : Ev (∀ z, ‖Id - fderiv ℝ φ z‖ ≤ 1 / 2) := by
    refine ev_forall.mpr fun z => ?_
    have := diff_small (h.near_id z)
    simp only [norm_sub_rev Id]
    ugrow [this]
  have he : Ev (∃ x, φ x = y ∧ dist y x ≤ ‖φ y - y‖ / (1 - 1 / 2)) := by
    filter_upwards [hb, h.diff] with _ b d
    let k : NNReal := ⟨1/2, by norm_num⟩
    have c : ContractingWith k (fun z => z - φ z + y) := by
      refine ⟨show (1:ℝ) / 2 < 1 by norm_num,
        lipschitzWith_of_nnnorm_fderiv_le ((differentiable_id.sub d).add_const _) (fun z => ?_)⟩
      rw [fderiv_add_const]
      change ‖fderiv ℝ (id - φ) z‖₊ ≤ k
      rw [fderiv_sub differentiableAt_id (d _), fderiv_id]
      exact b z
    refine ⟨c.fixedPoint _, ?_, ?_⟩
    · exact add_left_cancel ((sub_add_cancel _ _).trans c.fixedPoint_isFixedPt.eq.symm)
    · have h := c.dist_fixedPoint_le y
      simp only [dist_eq_norm_sub, show y - (y - φ y + y) = φ y - y by abel] at h ⊢
      exact h
  obtain ⟨x, hx⟩ := ev_exists.mp he
  exact ⟨x, hx.left, by vgrow [hx.right]⟩

lemma pull (h : Model φ id Id) (k : Model (f ∘ φ) f₀ L) (d : Ev (Differentiable ℝ f)) :
    Model f f₀ L := by
  have hi : (Id).IsInvertible := ⟨ContinuousLinearEquiv.refl .., rfl⟩
  refine ⟨?_, d, ?_⟩
  · intro y y₀ hy
    obtain ⟨x, he, hb⟩ := h.onto y
    have hx : Near (𝓝 y₀) x := by
      apply hy.trans_dist
      apply near_zero_iff.mpr
      apply hb.trans_strict
      exact at_zero.mp (by simpa only [id_eq, sub_self] using (h.localJet hy).near.sub hy)
    exact ((h.localJet hx).pull (by decide) (by rwa [fderiv_id])
      (k.localJet hx)).congr_point he rfl
  · intro y hy
    obtain ⟨x, he, -⟩ := h.onto y
    rcases tail_or_near x with hx | ⟨_, hx⟩; swap
    · exact (hy.not_bound (bound_of_limit ((h.localJet hx).near.congr he))).elim
    have hb := (h.tail hx).map_nhds (hi.contDiffAt_map_inverse (n := 1)).continuousAt
    rw [ContinuousLinearMap.inverse_id] at hb
    apply (near_comp (k.tail hx) hb).congr
    have hu : Ev (fderiv ℝ φ x).IsInvertible :=
      (h.tail hx).open ContinuousLinearEquiv.isOpen hi
    filter_upwards [he, hu, d, h.diff] with _ e u d' dφ
    rw [fderiv_comp _ (d' _) (dφ _), e]
    ext v
    simp only [ContinuousLinearMap.comp_apply, u.self_apply_inverse]

end Model

/-- Axial chart error with control at orders 1 through 5. -/
private structure Error (f : D → F) (onSet : Set D) (c : ℝ) : Prop where
  cd : ContDiff ℝ 5 f
  zero : f 0 = 0
  bound : ∀ x ∈ onSet, jnorm 4 (fderiv ℝ f) x ≤ c

namespace Error

private lemma rescale (a : ℝ) {c} {f : D → F}
    (Z : E →L[ℝ] D) (h : Error f (range Z) c) :
    Error (fun x => a • f (Z x)) univ ((‖a‖ * ‖Z‖) * ((1 + ‖Z‖)^4 * c)) := by
  refine ⟨(h.cd.comp Z.contDiff).const_smul _, by rw [map_zero, h.zero, smul_zero], ?_⟩
  let P : (D →L[ℝ] F) →L[ℝ] E →L[ℝ] F := a • Z.precomp F
  have e : fderiv ℝ (fun x => a • f (Z x)) = fun x => P (fderiv ℝ f (Z x)) :=
    funext fun x => (((h.cd.differentiable (by decide) _).hasFDerivAt.comp x
      Z.hasFDerivAt).const_smul a).fderiv
  have p : ‖P‖ ≤ ‖a‖ * ‖Z‖ := by
    refine P.opNorm_le_bound (by positivity) fun l => ?_
    rw [mul_assoc, mul_comm ‖Z‖]
    exact (norm_smul_le a (l.comp Z)).trans
      (mul_le_mul_of_nonneg_left (l.opNorm_comp_le Z) (norm_nonneg _))
  have d : ContDiff ℝ 4 (fderiv ℝ f) := h.cd.fderiv_right (by decide)
  intro x _
  rw [e]
  apply (jnorm_clm_comp_of_le P (d.comp Z.contDiff).contDiffAt p).trans
  refine mul_le_mul_of_nonneg_left ((jnorm_comp_clm Z d.contDiffAt).trans ?_) (by positivity)
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) (h.bound _ (mem_range_self _))
    (jnorm_nonneg ..) (by positivity)
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left zero_le_one)

variable {f : E → F} {c : ℝ}

private lemma deriv (h : Error f univ c) (x : E) : ‖fderiv ℝ f x‖ ≤ c :=
  (norm_le_jnorm ..).trans (h.bound x (mem_univ x))

private lemma all (h : Error f univ c) (x : E) : jnorm 5 f x ≤ max (c * ‖x‖) c := by
  rw [jnorm_succ' (k := 4)]
  refine max_le_max ?_ (h.bound _ (mem_univ _))
  simpa only [h.zero, sub_zero] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => h.cd.differentiable (by decide) y) (fun y _ => h.deriv y)
    (mem_univ 0) (mem_univ x)

private lemma model {f : Hy (E → F)} {c : Hy ℝ} (h : Ev (Error f univ c)) (hc : c ≺ 1) :
    Model f (fun _ => 0) 0 := by
  refine ⟨?_, h.mono fun s => s.cd.differentiable (by decide), ?_⟩
  · intro x _ hx
    refine NearJet.of_jnorm hx (h.mono fun s => s.cd.contDiffAt) (near_zero_iff.mpr ?_)
    have : Ev (0 ≤ jnorm 5 f x) := Ev.of_forall (jnorm_nonneg ..)
    ugrow [this, ev_or.mp (h.mono fun s => le_max_iff.mp (s.all x)), hc, bound_of_limit hx]
  · intro x _
    apply at_zero.mpr
    ugrow [hc, h.mono fun s => s.deriv x]

end Error
end

/-! ## Stretched profile contribution -/

def pack : Pos ≃L[ℝ] V 3 := txCLE 2

variable (R : Profile.Long)

/-- Ideal profile in stretched coordinates. -/
def shape : Pos → ℝ := R.F ∘ pack

lemma cd_shape : ContDiff ℝ ∞ (shape R) := R.cd.comp pack.contDiff

private def stretched (L : ℝ) : Pos → ℝ := (R.p L).stretched L ∘ pack

private lemma tends (x : Pos) : TendsCAt ∞ atTop (stretched R) (shape R) x :=
  pack.contDiff.contDiffAt.tendsCAt.andThen (R.tends _)

section
open Ultra.NearJet.Extensions
variable [Profile.PotentialTheory]

private lemma model_stretched {L : Hy ℝ} (hL : Near atTop L) :
    Model (stretched R L) (shape R) 0 := by
  have hd : Ev (Differentiable ℝ ((R.p L).stretched L)) :=
    (hL.ev R.good).mono fun hp => (hp.cd_stretched _).differentiable (by decide)
  refine ⟨fun hx => (((tends R _).reindex hL).of_le (by decide)).nearJet hx,
    hd.mono fun h => h.comp pack.differentiable, ?_⟩
  intro x hx
  have hxx : Near (cocompact Pos) x := by
    rw [← Metric.cobounded_eq_cocompact]
    apply tendsto_norm_atTop_iff_cobounded.mp
    exact near_atTop.mpr (fun _ => by ugrow [hx])
  have hy := hxx.map pack.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  have hh := (hL.prod_filter hy).map (R.decay 0)
  simp only [jnorm_zero] at hh
  have hb := Model.near_comp (at_zero.mpr (near_zero_iff.mp hh)) (Near.const pack.toContinuousLinearMap)
  exact hb.congr (hd.mono fun h =>
    ((h _).hasFDerivAt.comp _ pack.hasFDerivAt).fderiv.symm)

lemma model_shape : Model (shape R) (shape R) 0 := by
  refine ⟨fun hx => ((cd_shape R).of_le (by decide)).contDiffAt.nearJet hx,
    Ev.of_forall ((cd_shape R).differentiable (by decide)), ?_⟩
  intro x hx
  have h : Ev (∃ L, ‖x‖ ≤ L ∧
      dist (fderiv ℝ (stretched R L) x) (fderiv ℝ (shape R) x) < (‖x‖ + 1)⁻¹) := by
    apply Ev.of_forall; intro
    have ht := ((tends R x).fderiv_right (m := 0) (by decide)).tendsto_apply tendsto_const_nhds
    exact ((eventually_ge_atTop _).and (ht.eventually (Metric.ball_mem_nhds _ (by positivity)))).exists
  obtain ⟨L, he⟩ := ev_exists.mp h
  have hL : Near atTop L := near_atTop.mpr (fun _ => by ugrow [hx, he.left])
  apply ((model_stretched R hL).tail hx).trans_dist
  exact near_zero_iff.mpr (by vgrow [hx, he.right])

end

def slope (d : ℝ) : Pos →L[ℝ] ℝ :=
  (-d) • ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (V 2)))

def ramp (a d : ℝ) : Pos → ℝ := fun p => a • shape R p + slope d p

lemma cd_ramp (a d : ℝ) : ContDiff ℝ ∞ (ramp R a d) :=
  ((cd_shape R).const_smul _).add (slope d).contDiff

lemma model_with_slope {f : Hy (Pos → ℝ)} (hf : Model f (shape R) 0)
    {a : Hy ℝ} {b d : ℝ} (ha : Near (𝓝 b) a)
    {l : Hy (Pos →L[ℝ] ℝ)} (hl : Near (𝓝 (slope d)) l) :
    Model (fun p => a • f p + l p) (ramp R b d) (slope d) := by
  have h := (hf.post (ha.smul (Near.const (ContinuousLinearMap.id ℝ ℝ)))).add (.linear hl)
  rw [ContinuousLinearMap.comp_zero, zero_add] at h
  exact h

lemma model_ramp [Profile.PotentialTheory] {a : Hy ℝ} {b : ℝ} (ha : Near (𝓝 b) a) (d : ℝ) :
    Model (ramp R a d) (ramp R b d) (slope d) :=
  model_with_slope R (model_shape R) ha (Near.const _)

/-! ## Axial chart on the pulse seam -/

section Chart

private def scale (L : ℝ) : Pos →L[ℝ] Pos :=
  L • ((ContinuousLinearMap.inl ..).comp (ContinuousLinearMap.fst ..)) +
    (ContinuousLinearMap.inr ..).comp (ContinuousLinearMap.snd ..)

private lemma scale_apply (L) (p : Pos) : scale L p = (L * p.1, p.2) := by
  change ((_, _):Pos) = _
  congr 1
  · exact add_zero _
  · change L • (0 : V 2) + p.2 = p.2
    rw [smul_zero, zero_add]

private def lift (v : Vertex) (L : ℝ) : Pos →L[ℝ] V 3 :=
  (matCL 3 3 v.axialMat⁻¹).comp (pack.toContinuousLinearMap.comp (scale L))

/-- Scaled axial coordinates → coordinates in the vertex frame on the seam. -/
private def chart (v : Vertex) (L : ℝ) : Pos →L[ℝ] V 4 :=
  v.L⁻¹ • (matCL 4 4 v.E⁻¹).comp
    ((txCLE 3).toContinuousLinearMap.comp ((ContinuousLinearMap.inr ..).comp (lift v L)))

variable (v : Vertex) (L : ℝ)

private lemma chart_into (p : Pos) : chart v L p = v.into (tx 0 (lift v L p)) := rfl

private lemma chart_axial (h : v.axialMat.det ≠ 0) (p : Pos) :
    axial (chart v L p) = tx (L * p.1) p.2 := by
  rw [chart_into, ← v.axialMat_mulVec]
  calc
    _ = pack (scale L p) := mulVec_inv_mulVec₀ h _
    _ = _ := by rw [scale_apply]; rfl

private lemma chart_u (h : v.axialMat.det ≠ 0) (p : Pos) :
    Profile.U axis (chart v L p) = L * p.1 := by
  rw [Profile.U_axis]; exact congrFun (chart_axial v L h p) 0

private lemma chart_x (h : v.axialMat.det ≠ 0) (p : Pos) :
    sp (sp (chart v L p)) = p.2 :=
  congrArg sp (chart_axial v L h p)

private lemma chart_seam (h : v.E.det ≠ 0) (p : Pos) : v.E 0 ⬝ᵥ chart v L p = 0 := by
  rw [chart_into, Vertex.into, dotProduct_smul]
  have he : v.E 0 ⬝ᵥ (v.E⁻¹ *ᵥ tx 0 (lift v L p)) = 0 :=
    congrFun (mulVec_inv_mulVec₀ h _) 0
  rw [he, smul_zero]

end Chart

lemma limit_ne_zero {x : Hy ℝ} {y : ℝ} (hx : Near (𝓝 y) x) (hb : x ≐ 1) : y ≠ 0 := by
  rintro rfl
  ugrow [near_zero_iff.mp hx, hb]

private lemma bound_inv {n : ℕ} {E : Hy (Mat n n)} {E₀ : Mat n n}
    (h : Near (𝓝 E₀) E) (hb : E₀.det ≠ 0) :
    ‖matCL _ _ E⁻¹‖ ≲ 1 :=
  bound_of_limit (Near.map_nhds (h.tendsto.matrix_inv hb) (matCL _ _).continuous.continuousAt)

private lemma bound_chart (v : Hy Vertex) (L : Hy ℝ)
    (h : ‖v.E‖ ≲ 1) (hd : v.E.det ≐ 1) (ha : v.axialMat.det ≐ 1)
    (hu : v.L - 1 ≺ 1) (hL : 1 ≺ L) : ‖chart v L‖ ≲ L := by
  obtain ⟨E, hE⟩ := limit_of_bound h
  have hd₀ := limit_ne_zero hE.tendsto.matrix_det hd
  let v₀ : Vertex := ⟨0, E, 1⟩
  have hv : Near (𝓝 v₀) ⟨0, v.E, v.L⟩ := by
    have hl : Near (𝓝 1) v.L := by
      exact near_nhds_iff.mpr (by vgrow [hu])
    exact Vertex.tendsto_mk tendsto_const_nhds hE hl
  have ha' : Near (𝓝 v₀.axialMat) v.axialMat :=
    by
      have h₀ : v₀.L ≠ 0 := one_ne_zero
      have hg : v₀.E.det ≠ 0 := hd₀
      have := Vertex.tendsto_axialMat hv hg h₀
      exact this
  have ha₀ := limit_ne_zero ha'.tendsto.matrix_det ha
  have hs : ‖scale L‖ ≲ L := by unfold scale; vgrow [hL]
  have hb : ‖lift v L‖ ≲ L := by unfold lift; vgrow [bound_inv ha' ha₀, hs]
  unfold chart
  vgrow [hu, bound_inv hE hd₀, hb]

/-! ## Linear tilt

Rewrite the change of direction term in the axial chart.
Its longitudinal part is magnified by the stretch factor,
but also gains an extra power of the bend (unit vectors near axis). -/

private def tilt (Z : Pos →L[ℝ] V 4) (n : V 3) : Pos →L[ℝ] ℝ :=
  -(dotProductB (sp n)).comp (ContinuousLinearMap.snd ..) -
    n 0 • ((ContinuousLinearMap.proj 1).comp Z)

private lemma dot_split {n} (x y : V (n + 1)) :
    x ⬝ᵥ y = x 0 * y 0 + sp x ⬝ᵥ sp y :=
  Fin.sum_univ_succ _

private lemma tilt_apply {v : Vertex} (h : v.axialMat.det ≠ 0)
    (L c : ℝ) (n m : V 3) (p : Pos) :
    tilt (chart v L) (c • (n - m)) p =
      c * (Profile.U n (chart v L p) - Profile.U m (chart v L p)) := by
  change -(_ ⬝ᵥ p.2) - _ * sp (chart v L p) 0 = _
  rw [← chart_x _ _ h, sub_eq_add_neg, add_comm, ← neg_add, ← dot_split,
    smul_dotProduct, smul_eq_mul, sub_dotProduct, Profile.U, Profile.U]
  rw [dot_split (tx 1 (-n)), dot_split (tx 1 (-m)), sp_tx, sp_tx, tx_zero, tx_zero,
    neg_dotProduct, neg_dotProduct]
  ring

private lemma axial_square {b : Hy ℝ} {n : Hy (V 3)} (h : Ev (rad n = 1))
    (hn : ‖n - axis‖ ≲ b) : n 0 - 1 ≲ b ^ 2 := by
  have he : Ev (dotProductB (n-axis) (n-axis) = -(2 * (n 0 - 1))) := by
    refine h.mono fun h₀ => ?_
    change (n - axis) ⬝ᵥ (n - axis) = _
    rw [axis, sub_dotProduct, dotProduct_sub, rad_eq_one.mp h₀, dotProduct_single,
      single_dotProduct, Pi.sub_apply, Pi.single_eq_same]
    ring
  vgrow [hn, he]

private lemma tilt_near (d : ℝ) {n : Hy (V 3)} {Z : Hy (Pos →L[ℝ] V 4)}
    (hn : Near (𝓝 (Pi.single 1 d)) n) (h : n 0 * ‖Z‖ ≺ 1) :
    Near (𝓝 (slope d)) (tilt Z n) := by
  have hs := hn.map_nhds continuous_sp.continuousAt
  have he : (Pi.single 1 d : V 3) = tx 0 (Pi.single 0 d) := (tx_single_succ d (0 : Fin 2)).symm
  rw [he, sp_tx] at hs
  have hd := Model.near_comp (hs.map_nhds (dotProductB (n := Fin 2)).continuous.continuousAt)
    (Near.const (ContinuousLinearMap.snd ℝ ℝ (V 2)))
  have ht : Near (𝓝 0) (n 0 • ((ContinuousLinearMap.proj 1).comp Z)) := by
    apply at_zero.mpr
    vgrow [h]
  have hu := hd.neg.sub ht
  rw [sub_zero, show -_ = slope d from ?_] at hu
  · exact hu
  · apply ContinuousLinearMap.ext; intro p
    change -(Pi.single 0 d ⬝ᵥ p.2) = -d * p.2 0
    rw [single_dotProduct, neg_mul]

/-! ## Real decomposition -/

/-- Incoming actual cut coordinates as a function of stretched axial coordinates.
The correction to identity is purely longitudinal; inside that correction,
`tilt` is the linear term and `r` is the remainder of the half-phase. -/
private def phase (L : ℝ) (m : V 3) (Z : Pos →L[ℝ] V 4) (r : V 4 → ℝ) (p : Pos) : Pos :=
  p + (tilt Z (L⁻¹ • (m - axis)) p + L⁻¹ • r (Z p), 0)

/-- Expression for the delay in axial coordinates, and control of both errors. -/
private def Shot (L b a : ℝ) (n m : V 3) (Z : Pos →L[ℝ] V 4) (G : Pos → ℝ) : Prop :=
  ∃ r s : V 4 → ℝ, Error r (range Z) (b ^ (0.4 : ℝ)) ∧
    Error s (range Z) (b ^ (1.05 : ℝ)) ∧
    G ∘ phase L m Z r =
      fun p => (a • stretched R L p + tilt Z (b⁻¹ • (n - m)) p) + b⁻¹ • s (Z p)

private lemma cd_U (n : V 3) : ContDiff ℝ 5 (Profile.U n) :=
  (dotProductB (tx 1 (-n))).contDiff

private lemma phase_apply {v : Vertex} (h : v.axialMat.det ≠ 0) {L} (hL : L ≠ 0) (m)
    (K : V 4 → ℝ) (p) :
    phase L m (chart v L) (K - Profile.U m) p = (K (chart v L p) / L, p.2) := by
  unfold phase
  rw [tilt_apply h, Pi.sub_apply, chart_u _ _ h, smul_eq_mul]
  refine Prod.ext ?_ (add_zero _)
  simp only [Prod.fst_add]
  field_simp
  ring

variable [Profile.PotentialTheory]

private lemma decompose {L b a A : ℝ} {n m : V 3} {v : Vertex} {G : Pos → ℝ} {H : HalfPhase}
    (hL : L ≠ 0) (hb : b ≠ 0) (hn : rad n = 1) (hm : rad m = 1)
    (cn : ‖n - axis‖ ≤ b ^ (0.9 : ℝ)) (cm : ‖m - axis‖ ≤ b ^ (0.9 : ℝ))
    (dv : v.E.det ≠ 0) (hv : v.axialMat.det ≠ 0)
    (hp : (R.p L).Good) (ha : A^2 = b * a) (h : EndPhase 6 b A (R.p L) (v.E 0) H)
    (eqn : ∀ p, G (H .past m (chart v L p) / L, p.2) =
      (H .future n (chart v L p) - H .past m (chart v L p)) / b) :
    Shot R L b a n m (chart v L) G := by
  let f i q := H i q - Profile.U q
  have cd i q (hq : rad q = 1) : ContDiff ℝ 5 (f i q) :=
    ((h.cd i q hq).of_le (by decide)).sub (cd_U q)
  have z i q (hq : rad q = 1) : f i q 0 = 0 := by
    simp only [f, Pi.sub_apply, Profile.U, h.zero i q hq, dotProduct_zero, sub_zero]
  refine ⟨f .past m,
    f .future n - f .past m - A^2 • (R.p L).phi axis, ⟨cd _ _ hm, z _ _ hm, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact jnorm_fderiv_le.trans ((jnorm_mono (by decide)).trans
      (h.small _ _ hm _ (chart_seam _ _ dv p)))
  · exact ((cd _ _ hn).sub (cd _ _ hm)).sub
      (((hp.cd_phi rad_axis).of_le (show 5 ≤ _ by decide)).const_smul (A^2))
  · rw [Pi.sub_apply, Pi.sub_apply, z _ _ hn, z _ _ hm, Pi.smul_apply,
      (hp.potential_phi rad_axis).origin, smul_zero, sub_zero, sub_zero]
  · rintro _ ⟨p, rfl⟩
    exact (jnorm_mono (by decide)).trans (h.corner _ _ hn hm cn cm _ (chart_seam _ _ dv p))
  · funext p
    have hf : (R.p L).phi axis (chart v L p) = stretched R L p := by
      rw [hp.phi_stretched hL, chart_u _ _ hv, chart_x _ _ hv, mul_div_cancel_left₀ _ hL]
      rfl
    unfold f
    rw [Function.comp_apply, phase_apply hv hL, eqn, tilt_apply hv]
    simp only [Pi.sub_apply, Pi.smul_apply, hf, smul_eq_mul, ha]
    field_simp
    ring

/-! ## The limit -/

omit [Profile.PotentialTheory] in
private lemma phase_limit {τ : Hy Tune} (h : Tempo τ) {m : Hy (V 3)} (hm : ‖m - axis‖ ≲ τ.b)
    {Z : Hy (Pos →L[ℝ] V 4)} (hZ : ‖Z‖ ≲ τ.L)
    {r : Hy (V 4 → ℝ)} (hr : Ev (Error r (range Z) (τ.b ^ (0.4 : ℝ)))) :
    Model (phase τ.L m Z r) id (ContinuousLinearMap.id ℝ Pos) := by
  have ht : Near (𝓝 (slope 0)) (tilt Z (τ.L⁻¹ • (m - axis))) := by
    apply tilt_near
    · rw [Pi.single_zero, at_zero]
      vgrow [hm, h.L_large, h.b_small]
    · vgrow [hm, hZ, h.L_large, h.b_small]
  rw [slope, neg_zero, zero_smul] at ht
  have hr' := Error.model (hr.mono fun k => k.rescale τ.L⁻¹ Z)
    (by ugrow [hZ, h.L_large, h.L_bound, h.bend, h.b_pos])
  have hi := Model.linear (Near.const (ContinuousLinearMap.id ℝ Pos))
  refine (hi.add (((Model.linear ht).add hr').post
    (Near.const (ContinuousLinearMap.inl ℝ ℝ (V 2))))).congr (.of_forall rfl) ?_ ?_
  · funext x; simp
  · simp

omit [Profile.PotentialTheory] in
private lemma near_length {τ : Hy Tune} (h : Tempo τ) : Near atTop τ.L :=
  near_atTop.mpr fun _ => by ugrow [h.L_pos, h.L_large]

private lemma shot_limit {τ : Hy Tune} (h : Tempo τ) {n m : Hy (V 3)}
    (hn : ‖n - axis‖ ≲ τ.b) (hm : ‖m - axis‖ ≲ τ.b)
    (hn' : Ev (rad n = 1)) (hm' : Ev (rad m = 1))
    {Z : Hy (Pos →L[ℝ] V 4)} (hZ : ‖Z‖ ≲ τ.L)
    {d a₀ : ℝ} (hd : Near (𝓝 (Pi.single 1 d)) (τ.b⁻¹ • (n - m)))
    {a : Hy ℝ} (ha : Near (𝓝 a₀) a)
    {G : Hy (Pos → ℝ)} (dG : Ev (Differentiable ℝ G))
    (k : Ev (Shot R τ.L τ.b a n m Z G)) :
    Model G (ramp R a₀ d) (slope d) := by
  have ht := tilt_near (Z := Z) d hd (by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    have he : Ev (n 0 - m 0 = (n 0 - 1) - (m 0 - 1)) :=
      Ev.of_forall (by intro; abel)
    ugrow [he, hZ, axial_square hn' hn, axial_square hm' hm, h.L_bound, h.bend])
  obtain ⟨r, k⟩ := ev_exists.mp k
  obtain ⟨s, k⟩ := ev_exists.mp k
  refine (phase_limit h hm hZ k.left).pull ?_ dG
  have hs := Error.model (k.right.left.mono fun t => t.rescale τ.b⁻¹ Z)
    (by ugrow [hZ, h.L_bound, h.bend, h.b_pos])
  exact ((model_with_slope R (model_stretched R (near_length h)) ha ht).add hs).congr
    (k.right.right.mono Eq.symm) (by simp) (add_zero _)

private abbrev north (a : Act) (t : Tick) := a.p.n (a.s.outgoing t) .future
private abbrev south (a : Act) (t : Tick) := a.p.n (a.s.incoming t) .past

private lemma freeze {a : Act} {t : Tick}
    (h : a.Basic) (hs : a.Sounds (R.p a.s.L)) (ht : a.s.Corner t)
    (hn : rad (north a t) = 1) (hm : rad (south a t) = 1)
    (cn : ‖north a t - axis‖ ≤ a.s.b ^ (0.9 : ℝ))
    (cm : ‖south a t - axis‖ ≤ a.s.b ^ (0.9 : ℝ))
    (dv : (a.p.v t).E.det ≠ 0) (hp : (R.p a.s.L).Good) :
    Shot R a.s.L a.s.b (a.X.amp t) (north a t) (south a t)
      (chart (a.p.v t) a.s.L) (a.X.G t) := by
  have hL := h.tune.L_pos.ne'
  have hv := h.player.axial_det ht
  obtain ⟨_, _, ha, he, hi, lo⟩ := hs.corner ht
  refine decompose R hL h.tune.b_pos.ne' hn hm cn cm dv hv hp ha he ?_
  intro p
  unfold north south
  rw [chart_into, ← lo]
  let y := lift (a.p.v t) a.s.L p
  have hx : (a.p.coord a.s (a.s.incoming t) .past y).2 = p.2 := by
    rw [h.player.coord_T (h.lo_leg ht), Tick.tip, h.lo_T ht, h.player.transverse ht]
    exact chart_x _ _ hv p
  rw [← hx, Prod.mk.eta]
  have hj : a.X.T t _ = _ := congrArg Prod.fst (h.jump_phase ht y)
  rw [hi] at hj
  rw [Strings.G, delay, hj, lo]
  rw [← sub_div]
  exact div_div_div_cancel_right₀ hL _ _

/-- Limiting jump at an arbitrary corner. The tilt is `d` (either 1 or 2). -/
lemma jump_model {a : Hy Act} (h : Ev a.Basic) (hs : Ev (a.Sounds (R.p a.s.L)))
    (τ : Tempo a.s) {M : ℝ} (st : Player.Style a.p a.s M a.g)
    {t : Hy Tick} (ht : Ev (a.s.Corner t))
    {u d : ℝ} (hu : Near (𝓝 u) (a.X.amp t)) (hd : Ev (a.s.bend t = Pi.single 1 d)) :
    Model (a.X.G t) (ramp R u d) (slope d) := by
  have f := st.frame ht
  have hZ := bound_chart _ a.s.L f.frame f.det f.axial f.unit τ.L_large
  have l := (h.and ht).mono fun k => k.1.lo_leg k.2
  have r := (h.and ht).mono fun k => k.1.hi_leg k.2
  have lc := (h.and ht).mono fun k => k.1.score.incoming_corner k.2
  have rc := (h.and ht).mono fun k => k.1.score.outgoing_corner k.2
  have hn := (st.tip r .future).n rc
  have hm := (st.tip l .past).n lc
  have un : Ev (rad (north a t) = 1) := by
    filter_upwards [h, r, rc] with _ j g c
    exact j.player.unit g c
  have um : Ev (rad (south a t) = 1) := by
    filter_upwards [h, l, lc] with _ j g c
    exact j.player.unit g c
  refine shot_limit R τ hn hm un um hZ ?_ hu ?_ ?_
  · have e := (at_zero.mpr (st.bend ht)).add
      ((Near.const (Pi.single (1 : Fin 3) d)).congr (hd.mono Eq.symm))
    simp only [sub_add_cancel, zero_add] at e
    exact e
  · exact h.mono fun j p => (cd_delay (j.cd_jump t p) _).differentiableAt (by decide)
  · have close {n : Hy (V 3)} (hb : ‖n - axis‖ ≲ a.s.b) :
        Ev (‖n - axis‖ ≤ a.s.b ^ (0.9 : ℝ)) := by ugrow [hb, τ.b_small, τ.b_pos]
    have dv : Ev ((a.p.v t).E.det ≠ 0) := by ugrow [f.det]
    filter_upwards [h, hs, ht, un, um, close hn, close hm, dv, (near_length τ).ev R.good]
      using fun _ => freeze R

/-! ## Calculus of longitudinal/transverse probes -/

omit [Profile.PotentialTheory]

section
variable {E F D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
 [NormedAddCommGroup D] [NormedSpace ℝ D]

def second (f : E → ℝ) := fderiv ℝ (fderiv ℝ f)

lemma project {f : E → F} {x} (h : DifferentiableAt ℝ f x) (L : F →L[ℝ] D) (u) :
    fderiv ℝ (fun y => L (f y)) x u = L (fderiv ℝ f x u) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp x h.hasFDerivAt).fderiv _

lemma second_dir {f : E → ℝ} {p} (h : ContDiffAt ℝ 2 f p) (v u) :
    fderiv ℝ (fun x => fderiv ℝ f x u) p v = second f p v u :=
  project ((h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    (ContinuousLinearMap.apply ℝ ℝ u) v

lemma second_symm {f : E → ℝ} {p} (h : ContDiffAt ℝ 2 f p) (v u) :
    second f p v u = second f p u v :=
  h.isSymmSndFDerivAt (by simp) v u
end

lemma dw_d {f : Pos → ℝ} {p} (h : ContDiffAt ℝ 2 f p) (v) :
    fderiv ℝ (dw f) p v = second f p v (1,0) :=
  second_dir h v _

/-- Probe the transverse gradient by a tilt vector. -/
def probe (f : Pos → ℝ) (v : V 2) (p : Pos) : ℝ := v ⬝ᵥ dx f p

section
variable {f : Pos → ℝ} {p : Pos} (h : ContDiffAt ℝ 2 f p)
include h

lemma diff_dx : DifferentiableAt ℝ (dx f) p :=
  (cd_dx h (m := 1) (by decide)).differentiableAt (by decide)

lemma probe_d (v : V 2) (w : Pos) :
    fderiv ℝ (probe f v) p w = v ⬝ᵥ fderiv ℝ (dx f) p w :=
  project (diff_dx h) (dotProductB v) w

lemma dx_dot_d (w v) : v ⬝ᵥ fderiv ℝ (dx f) p w = second f p w (0,v) := by
  have e : probe f v = fun x => fderiv ℝ f x (0,v) :=
    funext fun _ => (dotProduct_comm ..).trans (dx_dot ..)
  rw [← probe_d h, e, second_dir h]

lemma twist_symm (u v) : u ⬝ᵥ twist f p v = v ⬝ᵥ twist f p u := by
  change u ⬝ᵥ fderiv ℝ _ _ (0,v) = v ⬝ᵥ fderiv ℝ _ _ (0,u)
  rw [dx_dot_d h, second_symm h, ← dx_dot_d h]

lemma dx_probe (v : V 2) : dx (probe f v) p = twist f p v := by
  funext i
  rw [dx, probe_d h]
  exact (twist_symm h v _).trans (single_one_dotProduct ..)
end

/-! ## The ideal ramp -/

def beta : ℝ := 2 / R.μ

lemma beta_pos : 0 < beta R := div_pos (by norm_num) R.μ_pos

lemma ramp_d (a d p v) :
    fderiv ℝ (ramp R a d) p v = a * fderiv ℝ R.F (pack p) (pack v) - d * v.2 0 := by
  have h := (R.cd.differentiable (by decide) _).hasFDerivAt.comp p pack.hasFDerivAt
  have e := DFunLike.congr_fun
    ((h.const_smul a).add (slope d).hasFDerivAt).fderiv v
  exact e.trans (show (_ : ℝ) + -d * v.2 0 = _ by rw [neg_mul, ← sub_eq_add_neg]; rfl)

lemma dw_ramp (a d p) : dw (ramp R a d) p = a * pd 0 R.F (pack p) := by
  rw [dw, ramp_d, show d * ((1,0) : Pos).2 0 = 0 from mul_zero d, sub_zero,
    show pack (1,0) = Pi.single 0 1 from tx_single_zero 1]
  rfl

lemma dx_ramp (a d p i) : dx (ramp R a d) p i =
    a * pd i.succ R.F (pack p) - d * (Pi.single i 1 : V 2) 0 := by
  rw [dx, ramp_d,
    show pack (0, Pi.single i 1) = Pi.single i.succ 1 from tx_single_succ 1 i]
  rfl

lemma ramp_center (a d x) : dw (ramp R a d) (0,x) = 0 := by
  rw [dw_ramp, show pack (0,x) = tx 0 x from rfl, R.center, mul_zero]

lemma ramp_sign {a} (ha : 0 < a) (d) (p : Pos) (hp : p.1 ≠ 0) :
    p.1 * dw (ramp R a d) p < 0 := by
  rw [dw_ramp, mul_left_comm]
  exact mul_neg_of_pos_of_neg ha (R.sign (pack p) hp)

lemma cd₂ (a d p) : ContDiffAt ℝ 2 (ramp R a d) p :=
  ((cd_ramp R a d).of_le (by decide)).contDiffAt

/-- The mixed column at every centered point vanishes. -/
lemma ramp_column (a d x) : fderiv ℝ (dx (ramp R a d)) (0,x) (1,0) = 0 := by
  have h := cd₂ R a d (0,x)
  funext i
  let v : V 2 := Pi.single i 1
  have h' := ((cd_dw h (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt
  let j := ContinuousLinearMap.inr ℝ ℝ (V 2)
  have hd : fderiv ℝ (dw (ramp R a d)) (0,x) (0,v) = 0 :=
    DFunLike.congr_fun ((h'.comp x j.hasFDerivAt).unique
      ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq (.of_forall (ramp_center R a d)))) v
  rw [dw_d h, second_symm h, ← dx_dot_d h, single_one_dotProduct] at hd
  exact hd

section
variable {f : V 3 → ℝ} {g : Pos → ℝ} {a b : ℝ}

private lemma from_plane (hf : ContDiff ℝ ∞ f)
    (hg : ∀ x, g x = a * f (pack x) + b) (p v) :
    fderiv ℝ g p v = a * fderiv ℝ f (pack p) (pack v) := by
  have h := ((hf.differentiable (by decide) _).hasFDerivAt.comp p pack.hasFDerivAt)
  exact DFunLike.congr_fun ((((h.const_smul a).add_const b).congr_of_eventuallyEq
    (.of_forall hg)).fderiv) v

private lemma second_plane {p} (hf : ContDiff ℝ ∞ f) (h : ContDiffAt ℝ 2 g p)
    (hg : ∀ x, g x = a * f (pack x) + b) (v u) :
    second g p v u = a * second f (pack p) (pack v) (pack u) := by
  have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ f x (pack u)) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  rw [← second_dir h, ← second_dir ((hf.of_le (by decide)).contDiffAt)]
  apply from_plane (b := 0) hd
  intro x
  rw [add_zero, from_plane hf hg]
end

abbrev ordinary : Pos → ℝ := ramp R (beta R) 1
def seat : Pos := (0, R.best)

private lemma ordinary_planar (p) :
    ordinary R p = Profile.ordinary R.F R.μ (pack p) :=
  show beta R * R.F (pack p) + -1 * p.2 0 = _ by rw [neg_one_mul]; rfl

private lemma ordinary_one (p) : ordinary R p = 1 * Profile.ordinary R.F R.μ (pack p) + 0 := by
  rw [ordinary_planar, add_zero, one_mul]

private lemma cd_flat : ContDiff ℝ ∞ (Profile.ordinary R.F R.μ) :=
  (contDiff_const.mul R.cd).sub (contDiff_apply ..)

lemma seat_d : fderiv ℝ (ordinary R) (seat R) = 0 := by
  apply ContinuousLinearMap.ext; intro v
  rw [from_plane (cd_flat R) (ordinary_one R),
    show pack (seat R) = tx 0 R.best from rfl, R.best_critical, one_mul]
  rfl

lemma seat_dx : dx (ordinary R) (seat R) = 0 := by
  funext i
  rw [dx, seat_d]; rfl

lemma seat_second (v) (hv : v ≠ 0) :
    second (ordinary R) (seat R) v v < 0 := by
  rw [second_plane (cd_flat R) (cd₂ R _ _ _) (ordinary_one R), one_mul]
  exact R.best_hess _ (by simpa only [map_zero] using pack.injective.ne hv)

lemma seat_gt {p} (hne : p ≠ seat R) (hz : dx (ordinary R) p = 0) :
    ordinary R p < ordinary R (seat R) := by
  rw [ordinary_planar, ordinary_planar]
  refine R.best_strict _ (pack.injective.ne hne) fun x => ?_
  have h := dx_dot (ordinary R) p x
  rw [hz, zero_dotProduct, from_plane (cd_flat R) (ordinary_one R), one_mul] at h
  exact h.symm

/-! ## Fold

For the aperture test the transverse gradient of the ramp has components

`a * low − 2`, `a * high`.

The former is designed at its unique peak. -/

def fold : Pos := (0, R.fold)
def low := pd 1 R.F ∘ pack
def high := pd 2 R.F ∘ pack

lemma dx_zero (a d p) : dx (ramp R a d) p 0 = a * low R p - d := by
  rw [dx_ramp, Pi.single_eq_same, mul_one]; rfl

lemma dx_one (a d p) : dx (ramp R a d) p 1 = a * high R p := by
  rw [dx_ramp, Pi.single_eq_of_ne (by decide), mul_zero, sub_zero]; rfl

lemma low_fold : low R (fold R) = R.μ := R.bend_peak
lemma high_fold : high R (fold R) = 0 := R.fold_perp

lemma low_strict {p} (hne : p ≠ fold R) : low R p < R.μ :=
  R.bend_strict _ (pack.injective.ne hne)

private lemma cd_pd (i) : ContDiff ℝ ∞ (pd i R.F) := R.cd.pd i (by simp)
lemma cd_low : ContDiff ℝ ∞ (low R) := (cd_pd R _).comp pack.contDiff
lemma cd_high : ContDiff ℝ ∞ (high R) := (cd_pd R _).comp pack.contDiff

private lemma low_one (p) : low R p = 1 * pd 1 R.F (pack p) + 0 := by rw [one_mul, add_zero]; rfl

lemma d_low (v) : fderiv ℝ (low R) (fold R) v = 0 := by
  rw [from_plane (cd_pd R _) (low_one R),
    show pack (fold R) = tx 0 R.fold from rfl, R.bend_critical, one_mul]
  rfl

lemma low_second (v) (hv : v ≠ 0) : second (low R) (fold R) v v < 0 := by
  rw [second_plane (cd_pd R _) ((cd_low R).of_le (by decide)).contDiffAt (low_one R), one_mul]
  exact R.bend_hess _ (by simpa only [map_zero] using pack.injective.ne hv)

lemma d_high : fderiv ℝ (high R) (fold R) (0, Pi.single 1 1) < 0 := by
  have id (p) : high R p = 1 * pd 2 R.F (pack p) + 0 := by rw [one_mul, add_zero]; rfl
  rw [from_plane (cd_pd R _) id, one_mul,
    show pack (0, Pi.single 1 1) = Pi.single 2 1 from tx_single_succ _ (1 : Fin 2)]
  exact R.fold_hess

abbrev aperture := ramp R (beta R) 2

lemma aperture_dx : dx (aperture R) (fold R) = 0 := by
  funext i
  fin_cases i
  · change dx _ _ 0 = (0:ℝ)
    rw [dx_zero, low_fold, beta, div_mul_cancel₀ _ R.μ_pos.ne', sub_self]
  · change dx _ _ 1 = (0:ℝ)
    rw [dx_one, high_fold, mul_zero]

lemma aperture_unique {p} (hp : dx (aperture R) p = 0) : p = fold R := by
  by_contra h
  have e := congrFun hp 0
  have e' := congrFun (aperture_dx R) 0
  rw [dx_zero] at e e'
  rw [low_fold] at e'
  exact (sub_lt_sub_right (mul_lt_mul_of_pos_left (low_strict R h) (beta_pos R)) 2).ne
    (e.trans e'.symm)

def arrow (z : ℝ) : V 2 := ![-1, z]

lemma arrow_dot (z) (x : V 2) : arrow z ⬝ᵥ x = -x 0 + z * x 1 := by
  rw [dotProduct, Fin.sum_univ_two, show arrow z 0 = -1 from rfl, neg_one_mul]; rfl

lemma probe_second (v) (hv : v ≠ 0) : 0 < second (probe (aperture R) (arrow 0)) (fold R) v v := by
  have e (p) : probe (aperture R) (arrow 0) p = -beta R * pd 1 R.F (pack p) + 2 := by
    rw [probe, arrow_dot, zero_mul, add_zero, dx_zero, neg_mul, sub_eq_add_neg, neg_add, neg_neg]
    rfl
  have hd : ContDiffAt ℝ 2 (probe (aperture R) (arrow 0)) (fold R) :=
    (dotProductB (arrow 0)).contDiff.contDiffAt.comp _ (cd_dx (cd_ramp R _ _).contDiffAt (by decide))
  rw [second_plane (cd_pd R _) hd e]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (beta_pos R))
    (R.bend_hess _ (by simpa only [map_zero] using pack.injective.ne hv))

/-- No transverse kernel off the fold direction. -/
lemma fold_kernel (x) (hz : twist (aperture R) (fold R) x = 0)
    (ho : arrow 0 ⬝ᵥ x = 0) : x = 0 := by
  rw [arrow_dot, zero_mul, add_zero, neg_eq_zero] at ho
  have e : x = x 1 • Pi.single 1 1 := by funext i; fin_cases i <;> simp [ho]
  rw [e, map_smul] at hz
  rcases smul_eq_zero.mp hz with h|h
  · rw [e, h, zero_smul]
  exfalso
  let q : Pos := (0, Pi.single 1 1)
  have hd : fderiv ℝ (fun p => dx (aperture R) p 1) (fold R) q = 0 :=
    (project (diff_dx (cd₂ R _ _ _)) (ContinuousLinearMap.proj 1) q).trans (congrFun h 1)
  have de := DFunLike.congr_fun
    ((((cd_high R).differentiable (by decide) (fold R)).hasFDerivAt.const_smul
      (beta R)).congr_of_eventuallyEq (.of_forall (dx_one R (beta R) 2))).fderiv q
  exact (mul_neg_of_pos_of_neg (beta_pos R) (d_high R)).ne (de.symm.trans hd)

/-! ## Aperture equation and KKT derivative

The inputs are two transverse coordinates, one longitudinal coordinate,
an amplitude and a tilt. Besides stationarity (getting both transverse
derivatives to vanish), we ask that the derivative probed along the tilt
have a *critical point*. Here we work at the ideal limit where all these
targets are zero.
-/

abbrev Residual := V 2 × ℝ × V 2

def response (f : Pos → ℝ) (p : Pos) (v : V 2) : Residual :=
  (dx f p, dw (probe f v) p, dx (probe f v) p)

def pos (p : Pad) : Pos := (p.2.1, p.1)

def target (p : Pad) : Residual :=
  response (ramp R p.2.2.1 2) (pos p) (arrow p.2.2.2)

def center : Pad := (R.fold, 0, beta R, 0)

/-- Last three residuals, paired with a test vector. -/
def level (p : Pad) (w : Pos) : ℝ :=
  fderiv ℝ (probe (ramp R p.2.2.1 2) (arrow p.2.2.2)) (pos p) w

private lemma level_eval (p : Pad) (w : Pos) :
    level R p w = p.2.2.1 * (p.2.2.2 * fderiv ℝ (high R) (pos p) w -
      fderiv ℝ (low R) (pos p) w) := by
  let a := p.2.2.1
  let z := p.2.2.2
  have e : probe (ramp R a 2) (arrow z) =
      fun x => a • (z • high R x - low R x) + 2 := by
    funext x
    rw [probe, arrow_dot, dx_zero, dx_one, smul_eq_mul, smul_eq_mul]
    ring
  unfold level
  rw [e]
  have l := ((cd_low R).differentiable (by decide) (pos p)).hasFDerivAt
  have h := ((cd_high R).differentiable (by decide) (pos p)).hasFDerivAt
  exact DFunLike.congr_fun ((((h.const_smul z).sub l).const_smul a).add_const 2).fderiv w

lemma target_center : target R (center R) = 0 := by
  have h (w) : level R (center R) w = 0 := by
    rw [level_eval]
    change beta R * (0 * _ - fderiv ℝ _ (fold R) w) = 0
    rw [zero_mul, d_low, sub_zero, mul_zero]
  exact Prod.ext (aperture_dx R)
    (Prod.ext (h (1,0)) (funext fun i => h (0, Pi.single i 1)))

private lemma pos_tan (v : Pad) : HasTan (center R) v pos (pos v) :=
  (HasTan.id _ v).snd.fst.prod (HasTan.id _ v).fst

private lemma bend_tan (f : Pos → ℝ) (hf : ContDiff ℝ ∞ f) (v : Pad) :
    HasTan (center R) v (fun p => p.2.2.1 * f (pos p))
      (v.2.2.1 * f (fold R) + beta R * fderiv ℝ f (fold R) (pos v)) :=
  (HasTan.id _ v).snd.snd.fst.mul ((pos_tan R v).comp
    (.of_diff (hf.differentiable (by decide) _)))

private lemma low_tan (v : Pad) :
    HasTan (center R) v (fun p => (target R p).1 0) (v.2.2.1 * R.μ) := by
  have he : (fun p => (target R p).1 0) = _ := funext fun p => dx_zero R p.2.2.1 2 (pos p)
  rw [he]
  have h := (bend_tan R _ (cd_low R) v).sub (HasTan.const _ _ 2)
  rw [low_fold, d_low, mul_zero, add_zero, sub_zero] at h
  exact h

private lemma high_tan (v : Pad) :
    HasTan (center R) v (fun p => (target R p).1 1)
      (beta R * fderiv ℝ (high R) (fold R) (pos v)) := by
  have he : (fun p => (target R p).1 1) = _ := funext fun p => dx_one R p.2.2.1 2 (pos p)
  rw [he]
  simpa only [high_fold, mul_zero, zero_add] using bend_tan R _ (cd_high R) v

private lemma level_tan (v : Pad) (w : Pos) :
    HasTan (center R) v (fun p => level R p w)
      (beta R * (v.2.2.2 * fderiv ℝ (high R) (fold R) w - second (low R) (fold R) (pos v) w)) := by
  rw [funext fun p => level_eval R p w]
  have aux (f : Pos → ℝ) (h : ContDiff ℝ ∞ f) :
      HasTan (center R) v (fun p => fderiv ℝ f (pos p) w) (second f (fold R) (pos v) w) :=
    ((pos_tan R v).comp (.of_diff
      ((h.fderiv_right (m := 1) (by decide)).differentiable (by decide) _))).clm
        (ContinuousLinearMap.apply ℝ ℝ w)
  have ht := (HasTan.id (center R) v).snd.snd
  have h := ht.fst.mul ((ht.snd.mul (aux _ (cd_high R))).sub (aux _ (cd_low R)))
  simp only [show (center R).2.2.2 = 0 from rfl, show pos (center R) = fold R from rfl,
    d_low, zero_mul, sub_zero, mul_zero, zero_add, add_zero] at h
  exact h

lemma diff_target : DifferentiableAt ℝ (target R) (center R) := by
  have h : DifferentiableAt ℝ (fun p => (target R p).1) (center R) :=
    differentiableAt_pi.mpr (Fin.forall_fin_two.mpr ⟨(low_tan R 0).diff, (high_tan R 0).diff⟩)
  have hx : DifferentiableAt ℝ (fun p => (target R p).2.2) (center R) :=
    differentiableAt_pi.mpr fun i => (level_tan R 0 (0, Pi.single i 1)).diff
  exact h.prodMk ((level_tan R 0 (1,0)).diff.prodMk hx)

private lemma level_kernel {v} (h : HasTan (center R) v (target R) 0) (w : Pos) :
    fderiv ℝ (fun p => level R p w) (center R) v = 0 := by
  have he (p) : level R p w = w.1 * (target R p).2.1 + w.2 ⬝ᵥ (target R p).2.2 := by
    rw [dotProduct_comm]; exact dx_formula ..
  rw [funext he]
  have hd := ((HasTan.const _ _ w.1).mul h.snd.fst).add (h.snd.snd.clm (dotProductB w.2))
  refine hd.eq.trans ?_
  change 0 * _ + w.1 * 0 + dotProductB w.2 0 = 0
  rw [map_zero, zero_mul, mul_zero, add_zero, add_zero]

def jac := fderiv ℝ (target R) (center R)

lemma kernel (v) (hz : jac R v = 0) : v = 0 := by
  have h : HasTan (center R) v (target R) 0 := ⟨diff_target R, hz⟩
  have ht i : fderiv ℝ (fun p => (target R p).1 i) (center R) v = 0 :=
    (h.fst.clm (ContinuousLinearMap.proj i)).eq
  have t₁ := (low_tan R v).eq.symm.trans (ht 0)
  have t₂ := (high_tan R v).eq.symm.trans (ht 1)
  have ha := (mul_eq_zero.mp t₁).resolve_right R.μ_pos.ne'
  have hb := (mul_eq_zero.mp t₂).resolve_left (beta_pos R).ne'
  -- Pair the last three rows with the infinitesimal position offset itself;
  -- the anomalous multiplier (tilt) term vanishes by the second row.
  have test w :=
    sub_eq_zero.mp ((mul_eq_zero.mp
      ((level_tan R v w).eq.symm.trans (level_kernel R h w))).resolve_left (beta_pos R).ne')
  have hx : pos v = 0 := by
    by_contra hx
    have e := test (pos v)
    rw [hb, mul_zero] at e
    exact (low_second R _ hx).ne e.symm
  have e := test (0, Pi.single 1 1)
  rw [hx, map_zero, zero_apply] at e
  have last := (mul_eq_zero.mp e).resolve_right (d_high R).ne
  have hx' := congrArg Prod.fst hx
  exact Prod.ext (congrArg Prod.snd hx) (Prod.ext hx' (Prod.ext ha last))

private lemma invertible {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : E →L[ℝ] F} (h : ∀ v, L v = 0 → v = 0) (e : Module.finrank ℝ E = Module.finrank ℝ F) :
    L.IsInvertible := by
  have he : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr h
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp
    (LinearMap.ker_eq_bot.mp he)
  exact ⟨ContinuousLinearEquiv.ofBijective L he (LinearMap.range_eq_top.mpr hb), rfl⟩

lemma jac_inv : (jac R).IsInvertible :=
  invertible (kernel R) (by simp [Pad, Residual, V, Module.finrank_prod])

/-- Ordinary preconditioner is obtained just by inverting the twist. -/
lemma seat_inv : (twist (ordinary R) (seat R)).IsInvertible := by
  refine invertible (fun v hv => ?_) rfl
  by_contra h
  have := seat_second R (0,v) (mt (congrArg Prod.snd) h)
  have e : v ⬝ᵥ twist (ordinary R) (seat R) v = _ := dx_dot_d (cd₂ R _ _ _) (0,v) v
  rw [hv, dotProduct_zero] at e
  exact this.ne e.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Corner
