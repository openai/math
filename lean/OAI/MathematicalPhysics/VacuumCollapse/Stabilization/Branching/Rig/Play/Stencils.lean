module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Play.RigNPolygonPlayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNSeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMFlightResize
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Play

open scoped Names

open_stabilization_methods

/-!
# Chamber leg cuts

First step of `Rig.Play.API`: specify chamber coordinates for all tips
and check the cut/corner laws, global invertibility and continuous
dependence. See Nb (strong array), Nd (coordinates and edge laws).

The chamber pulse seam coincides with the one on the physical
time-slice in the test for placed optics, after the simple spatial
rescaling between these slices (checked when we set up a physical
leg). Here we set up the cuts directly in chamber coordinates: shared
vertices use the same two transverse coordinates, while longitudinal
coordinates use an appropriate half phase. We require no smoothness in
the pulse direction parameter.

Accumulates also tools for the change of coordinates, on centered
echo windows.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open _root_.Set _root_.Filter SmoothBranching.Bichar SmoothBranching.Ultra
open SmoothBranching.Cyl (Fabric met gi)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Inputs -/

structure Env where
  s : Tune
  p : Drum
  m : Wick
  d : Kit
  index : Tick → Lift
  P : Profile
  β : Tick → ℝ
  shim : Tick → ℝ
  B : ℝ
  H : Optic.Phases
  G : Fabric

structure Farm where
  K : Set Param
  s : Tune
  p : Param → Drum
  m : Param → Wick
  d : Param → Kit
  index : Tick → Lift
  P : Profile
  β : Param → Tick → ℝ
  shim : Param → Tick → ℝ
  B : ℝ
  H : Param → Optic.Phases
  G : Param → Fabric

def Farm.run (F : Farm) (x : Param) : Env :=
  ⟨F.s, F.p x, F.m x, F.d x, F.index, F.P, F.β x, F.shim x, F.B, F.H x, F.G x⟩

structure Background (s : Tune) (g : Fabric) : Prop where
  phys : ∀ z ∈ Cyl.X, Regular (met g) z
  safe : ∀ z ∈ Player.arena, Regular (gi g) z
  cd : ∀ z ∈ Player.arena, ContDiffAt ℝ 12 (gi g) z
  echo : Bichar.shift s.P (gi g) = gi g

lemma MetricFamily.bg {K : Set Param} {s : Tune} {g : Param → Fabric}
    (h : MetricFamily K s g) {x} (hx : x ∈ K) : Background s (g x) where
  phys := h.phys hx
  safe := h.safe hx
  cd z hz := (h.metric x hx z hz).contDiffAt
  echo := h.echo hx

structure Stage (a : Env) : Prop
    extends Ready a.p a.m a.s a.d a.index a.P a.β a.shim where
  model : Background a.s a.d.g
  actual : Background a.s a.G
  power : ∃ J ≥ 8, ∃ ph F, Optic.Power J ph a.B a.s.b a.s.r a.d a.G F a.H
  phases {l} : l ∈ a.d.slots →
    EndPhase 8 a.s.b (a.d.strongAmp a.s.b l) (a.d.profile l) ((a.d.v l).E 0) (a.H l)
  good : a.s.Good
  arena {t} : a.s.Corner t → a.p.z t ∈ Player.arena
  front {t} : a.s.Corner t → InFront (a.p.z t)
  small : a.s.b ≤ 1/2
  early : a.s.a ≤ 1/10

structure Test (a : Hy Env) (M : ℝ) : Prop extends Style a.p a.m a.s M a.d where
  stage : Ev (Stage a)
  tune : Tune.Style a.s
  M_min : 2 ≤ M
  pos : Ev (0 < a.B)
  huge : 1 ≺[Budget.level 1] a.B
  close : ∀ z : Hy (V 4), Ev (z ∈ Player.arena) → dist (gi a.G z) (gi a.d.g z) ≺ 1

namespace Test

variable {a : Hy Env} {M : ℝ} (h : Test a M)
include h

lemma base : Ev (0 < a.s.b) := h.stage.mono fun hh => hh.good.b_pos
lemma width : Ev (0 < a.s.r) := h.stage.mono fun hh => hh.good.r_pos
lemma L_pos : Ev (0 < a.s.L) := h.stage.mono fun hh => hh.good.L_pos
lemma early : Ev (0 < a.s.a) := h.stage.mono fun hh => hh.good.a_pos

lemma L : a.s.L ≐[Budget.level 1] 1 := by
  have hL : Std 1 a.s.L := h.tune.a.map (fun r => 1 / r ^ 30)
  ugrow [hL.level_bound, (hL.map Inv.inv).level_bound, h.L_pos]

end Test

/-! ## Some linear maps -/

/-- Flat coordinates on the chamber pulse seam. -/
def seam (v : Vertex) : V 3 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => v.into (tx 0 y)
      map_add' := fun y z => by rw [← Vertex.into_add, ← tx_add, add_zero]
      map_smul' := fun r y => by rw [RingHom.id_apply, ← Vertex.into_smul, ← tx_smul, mul_zero] }

lemma seam_plane {v : Vertex} (hd : v.E.det ≠ 0) (y : V 3) :
    v.E 0 ⬝ᵥ seam v y = 0 := by
  change (v.E *ᵥ (v.L⁻¹ • (v.E⁻¹ *ᵥ tx 0 y))) 0 = 0
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, mat_mul_inv hd,
    Matrix.one_mulVec, Pi.smul_apply, tx_zero, smul_zero]

section
variable {E F : Type*} [NormedAddCommGroup E]

lemma shadow [ProperSpace E] {x : Hy E} (hx : ‖x‖ ≲ 1) : ∃ y, Near (𝓝 y) x := by
  obtain ⟨_, h⟩ := bound_one_iff.mp hx
  exact exists_near_of_norm_le (h.mono fun h => (le_abs_self _).trans h)

lemma limited {x : Hy E} {y : E} (hx : Near (𝓝 y) x) : ‖x‖ ≲ 1 := by
  obtain ⟨_, _, h⟩ := hx.bounded
  ugrow [h]

variable [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma tendsto_clm {X : Type*} {l : Filter X} {f : X → E →L[ℝ] F} {g : E →L[ℝ] F}
    (h : ∀ y, Tendsto (fun i => f i y) l (𝓝 (g y))) : Tendsto f l (𝓝 g) := by
  let b := Module.finBasis ℝ E
  let e : (Fin _ → F) ≃L[ℝ] (E →L[ℝ] F) :=
    ((b.constr ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  apply e.symm.toHomeomorph.isInducing.tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr fun i => h (b i)
end

lemma tendsto_seam {X : Type*} {l : Filter X} {w : X → Vertex} {v : Vertex}
    (h : Tendsto w l (𝓝 v)) (hd : v.E.det ≠ 0) (hp : v.L ≠ 0) :
    Tendsto (fun i => seam (w i)) l (𝓝 (seam v)) :=
  tendsto_clm fun _ => Vertex.tendsto_into h tendsto_const_nhds hd hp

lemma unit_limit {x : Hy ℝ} {y : ℝ} (h : Near (𝓝 y) x) (hx : x ≐ 1) : y ≠ 0 := by
  rintro rfl
  exact near_zero_iff.mp h hx.2

lemma frame_shadow {p : Hy Drum} {t : Hy Tick} (h : Drum.FrameStyle p t) :
    ∃ E : Mat 4 4, E.det ≠ 0 ∧ Near (𝓝 E) (p.v t).E ∧ Near (𝓝 1) (p.v t).L := by
  obtain ⟨E, hE⟩ := shadow h.frame
  refine ⟨E, unit_limit hE.tendsto.matrix_det h.det, hE, ?_⟩
  apply near_nhds_iff.mpr
  simp only [Real.dist_eq]
  ugrow [h.unit]

lemma seam_limit {p : Hy Drum} {t : Hy Tick} (h : Drum.FrameStyle p t) :
    ‖seam (p.v t)‖ ≲ 1 := by
  obtain ⟨E, hd, hE, hL⟩ := frame_shadow h
  let v : Hy Vertex := { p.v t with x := 0 }
  have hv : Near (𝓝 ⟨0, E, 1⟩) v := Vertex.tendsto_mk tendsto_const_nhds hE hL
  exact limited (tendsto_seam (w := @v) hv hd one_ne_zero)

/-! ## Cuts -/

namespace Env

variable (a : Env)

def pulse (t : Tick) : HalfPhase := a.H (a.index (a.s.place t)).1

open Classical in
/-- Longitudinal coordinate in width units before dividing by `L`. -/
def u (t : Tick) (k : Half) : V 3 → ℝ :=
  if a.s.Corner (t.tip k)
  then a.pulse (t.tip k) k (a.p.n t k) ∘ seam (a.p.v (t.tip k))
  else dotProductB (a.p.U t k)

def offset (i : Tick) (x : V 3) : V 3 :=
  a.s.r⁻¹ • (x - sp (a.p.z i))

def coord (t : Tick) (k : Half) (x : V 3) : Cut.Pos :=
  let y := a.offset (t.tip k) x
  (a.u t k y / a.s.L, a.p.T (t.tip k) y)

def cut (t : Tick) (k : Half) : Cut := ⟨a.coord t k, Function.invFun (a.coord t k)⟩

end Env

lemma post_tip {s : Score} {t : Tick} (h : s.Leg t) (k : Half) : s.Post (t.tip k) := by
  cases k
  · exact h.finish
  · exact h.start

lemma tip_shift (s : Score) (z : ℤ) (t : Tick) (k : Half) :
    (s.shift z t).tip k = s.shift z (t.tip k) := by
  cases k <;> simp

namespace Stage

variable {a : Env} (h : Stage a) {t i : Tick} {k : Half}
include h

lemma stamp_shift (ht : a.s.Post t) (z : ℤ) :
    a.p.stamp (a.s.shift z t) = a.p.stamp t + z * a.s.P := by
  rw [Drum.stamp, Drum.z, h.drum.echo_v ht]
  exact congrArg (a.p.stamp t + ·) (tx_zero _ _)

lemma sp_shift (ht : a.s.Post t) (z : ℤ) :
    sp (a.p.z (a.s.shift z t)) = sp (a.p.z t) := by
  rw [Drum.z, h.drum.echo_v ht]
  change sp (_ + _) = _
  rw [sp_add, sp_tx, add_zero]

lemma pulse_shift (ht : a.s.Corner t) (z : ℤ) :
    a.pulse (a.s.shift z t) = a.pulse t := by
  rw [Env.pulse, Score.place_shift, h.shift (h.good.score.place_spot ht)]
  rfl

lemma u_shift (ht : a.s.Leg t) (z : ℤ) (k : Half) :
    a.u (a.s.shift z t) k = a.u t k := by
  have he : a.s.Corner ((a.s.shift z t).tip k) ↔ a.s.Corner (t.tip k) := by
    rw [tip_shift, Score.corner_shift]
  unfold Env.u
  by_cases hc : a.s.Corner (t.tip k)
  · rw [ite_eq_left (he.mpr hc), ite_eq_left hc, tip_shift, h.pulse_shift hc,
      h.drum.echo_n ht, h.drum.echo_v hc.post]
    rfl
  · rw [ite_eq_right (he.not.mpr hc), ite_eq_right hc, h.drum.echo_U ht]

lemma cut_echo (ht : a.s.Leg t) (z : ℤ) :
    a.cut (a.s.shift z t) = a.cut t := by
  funext k
  have e : a.coord (a.s.shift z t) k = a.coord t k := by
    funext x
    simp only [Env.coord, Env.offset, tip_shift, h.sp_shift (post_tip ht k),
      h.u_shift ht, h.drum.echo_T (post_tip ht k)]
  rw [Env.cut, e]
  rfl

lemma placed (ht : a.s.Corner t) :
    a.d.vertex (a.index (a.s.place t)) = (a.p.v t).phys := by
  rw [h.vertex (h.good.score.place_spot ht), h.drum.place_v ht.post]

lemma big (ht : a.s.Corner t) : a.d.big (a.index (a.s.place t)) :=
  h.labels.mapsTo (h.good.score.place_spot ht)

lemma pulse (ht : a.s.Corner t) :
    EndPhase 8 a.s.b (a.d.strongAmp a.s.b (a.index (a.s.place t)).1)
      a.P ((a.p.v t).E 0) (a.pulse t) := by
  rw [← h.profile (h.good.score.place_spot ht), ← (a.p.v t).phys_row (h.front ht),
    ← h.placed ht]
  exact h.phases (h.big ht).1

lemma cut_at (t : Tick) (k : Half) (y : V 3) :
    (a.cut t k).coord (sp (a.p.z (t.tip k)) + a.s.r • y) =
      (a.u t k y / a.s.L, a.p.T (t.tip k) y) := by
  simp only [Env.cut, Env.coord, Env.offset, add_sub_cancel_left,
    inv_smul_smul₀ h.good.r_pos.ne']

lemma center (ht : a.s.Leg t) (k : Half) :
    (a.cut t k).coord (sp (a.p.z (t.tip k))) = 0 := by
  have hz : a.u t k 0 = 0 := by
    unfold Env.u
    split
    · next hc => rw [Function.comp_apply, map_zero, (h.pulse hc).zero _ _ (h.drum.unit ht hc)]
    · rw [map_zero]
  change _ = (0, 0)
  simpa only [smul_zero, add_zero, map_zero, hz, zero_div] using h.cut_at t k 0

lemma gate (hn : ¬ a.s.Corner (t.tip k)) (y : V 3) :
    (a.cut t k).coord (sp (a.p.z (t.tip k)) + a.s.r • y) =
      ((a.p.U t k ⬝ᵥ y) / a.s.L, a.p.T (t.tip k) y) := by
  rw [h.cut_at, Env.u, ite_eq_right hn, dotProductB_apply]

lemma error (ht : a.s.Leg t) (k : Half) (y : V 3) :
    |a.s.L * ((a.cut t k).coord (sp (a.p.z (t.tip k)) + a.s.r • y)).1 - a.p.U t k ⬝ᵥ y| ≤
      a.s.b ^ (0.3 : ℝ) := by
  have hb := h.good.b_pos
  rw [h.cut_at, mul_div_cancel₀ _ h.good.L_pos.ne', Env.u]
  split
  · next hc =>
      have h1 := (h.pulse hc).small k _ (h.drum.unit ht hc) _
        (seam_plane (h.positions.seat hc).det_ne y)
      rw [h.drum.pitch ht hc]
      exact (norm_le_jnorm ..).trans (h1.trans
        (Real.rpow_le_rpow_of_exponent_ge hb (h.small.trans (by norm_num)) (by norm_num)))
  · rw [dotProductB_apply, sub_self, abs_zero]
    positivity

lemma hit (hc : a.s.Corner (t.tip k)) (hi : a.s.Corner i)
    (he : a.s.place (t.tip k) = a.s.place i) (y : V 3) :
    ((a.cut t k).coord (sp (a.p.z (t.tip k)) + a.s.r • y)).1 =
      a.pulse i k (a.p.n t k) ((a.p.v i).into (tx 0 y)) / a.s.L := by
  have hv : a.p.v (t.tip k) = a.p.v i := by
    rw [← h.drum.place_v hc.post, he, h.drum.place_v hi.post]
  rw [h.cut_at, Env.u, ite_eq_left hc, Function.comp_apply, hv, Env.pulse, he]
  rfl

lemma pulse_data (hi : a.s.Corner i) :
    ∃ A : ℝ, A^2 = a.s.b * a.β i ∧
      EndPhase 6 a.s.b A a.P ((a.p.v i).E 0) (a.pulse i) := by
  have p := h.pulse hi
  refine ⟨_, ?_, {
    cd := fun _ _ hh => (p.cd _ _ hh).of_le (by decide)
    zero := p.zero
    small := fun _ _ hn _ hz => (jnorm_mono (by decide)).trans (p.small _ _ hn _ hz)
    corner := fun _ _ a b c d _ e => (jnorm_mono (by decide)).trans (p.corner _ _ a b c d _ e)
  }⟩
  rw [Kit.strongAmp, mul_pow, Real.sq_sqrt h.good.b_pos.le, h.amp hi]

lemma residual (ht : a.s.Leg t) (hc : a.s.Corner (t.tip k)) (y z : V 3) :
    |(a.u t k y - a.u t k z) - a.p.U t k ⬝ᵥ (y - z)| ≤
      (a.s.b ^ (0.4 : ℝ) * ‖seam (a.p.v (t.tip k))‖) * ‖y - z‖ := by
  let i := t.tip k
  let n := a.p.n t k
  let S := seam (a.p.v i)
  let f := a.pulse i k n - Profile.U n
  have hd : Differentiable ℝ f :=
    ((h.pulse hc).cd k _ (h.drum.unit ht hc)).differentiable (by decide) |>.sub
      (dotProductB (tx 1 (-n))).differentiable
  rw [Env.u, ite_eq_left hc, dotProduct_sub, h.drum.pitch ht hc, h.drum.pitch ht hc, sub_sub_sub_comm]
  change ‖(f ∘ S) y - (f ∘ S) z‖ ≤ _
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => (hd _).comp _ S.differentiableAt) (fun x _ => ?_) (mem_univ _) (mem_univ _)
  rw [fderiv_comp _ (hd _) S.differentiableAt, S.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (fderiv_le_jnorm (by decide)).trans
    ((h.pulse hc).small k _ (h.drum.unit ht hc) _ (seam_plane (h.positions.seat hc).det_ne x))

lemma cd_coord (ht : a.s.Leg t) (k : Half) : ContDiff ℝ 8 (a.coord t k) := by
  have hu : ContDiff ℝ 8 (a.u t k) := by
    unfold Env.u
    split
    · next hc =>
        exact (((h.pulse hc).cd k _ (h.drum.unit ht hc)).of_le (by decide)).comp
          (seam _).contDiff
    · exact (dotProductB (a.p.U t k)).contDiff
  have ho : ContDiff ℝ 8 (a.offset (t.tip k)) := by
    unfold Env.offset
    fun_prop
  exact ((hu.comp ho).div_const _).prodMk ((a.p.T _).contDiff.comp ho)

end Stage

/-! ## Global inversion -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma invertible (hr : Module.finrank ℝ E = Module.finrank ℝ F)
    (L : E →L[ℝ] F) (h : ∀ y, L y = 0 → y = 0) : L.IsInvertible := by
  have hi := (injective_iff_map_eq_zero L).mpr h
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi⟩).toContinuousLinearEquiv,
    rfl⟩

lemma global_inverse (hr : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : E → F} (hd : ContDiff ℝ 1 f) {K} (h : AntilipschitzWith K f) :
    Function.Bijective f ∧ ∀ x, (fderiv ℝ f x).IsInvertible := by
  have hi (x : E) : (fderiv ℝ f x).IsInvertible := by
    refine invertible hr _ fun y hy => ?_
    have he : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x)
    have hf : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • y) := by
      simpa using (hd.differentiable (by decide) x).hasFDerivAt
    have ht := (hf.comp_hasDerivAt _ he).tendsto_slope_zero.norm.const_mul (K:ℝ)
    rw [hy, norm_zero, mul_zero] at ht
    refine norm_le_zero_iff.mp (ge_of_tendsto ht ?_)
    filter_upwards [self_mem_nhdsWithin] with t hne
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, norm_smul]
    rw [mul_left_comm, ← dist_eq_norm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.le_mul_dist _ _) (norm_nonneg t⁻¹))
    rw [dist_eq_norm, add_sub_cancel_left, ← norm_smul, inv_smul_smul₀ hne]
  have ho : IsOpenMap f := by
    refine isOpenMap_iff_nhds_le.mpr fun x => ?_
    obtain ⟨L, hL⟩ := hi x
    have hh := hd.contDiffAt (x := x) |>.hasStrictFDerivAt (by decide)
    rw [← hL] at hh
    exact hh.map_nhds_eq_of_equiv.ge
  have hp : IsProperMap f := by
    refine isProperMap_iff_tendsto_cocompact.mpr ⟨hd.continuous, ?_⟩
    simpa only [Metric.cobounded_eq_cocompact] using h.tendsto_cobounded
  have hr : IsClopen (range f) := ⟨hp.isClosedMap.isClosed_range, ho.isOpen_range⟩
  exact ⟨⟨h.injective, range_eq_univ.mp (hr.eq_univ (range_nonempty _))⟩, hi⟩
end

structure Global (a : Env) (t : Tick) (k : Half) : Prop where
  bij : Function.Bijective (a.coord t k)
  iso (x) : (fderiv ℝ (a.coord t k) x).IsInvertible
  cd : ContDiff ℝ 8 (a.coord t k)

namespace Test

variable {a : Hy Env} {M : ℝ} (h : Test a M) {t : Hy Tick}
include h

lemma residual (ht : Ev (a.s.Leg t)) (k : Hy Half) (y z : Hy (V 3)) :
    (a.u t k y - a.u t k z) - a.p.U t k ⬝ᵥ (y-z) ≺₀ ‖y-z‖ := by
  by_cases hc : Ev (a.s.Corner (t.tip k))
  · have hb := seam_limit (h.drum.frame hc)
    have he : Ev (|(a.u t k y - a.u t k z) - a.p.U t k ⬝ᵥ (y-z)| ≤
        (a.s.b ^ (0.4 : ℝ) * ‖seam (a.p.v (t.tip k))‖) * ‖y-z‖) := by
      filter_upwards [h.stage, ht, hc] with i hi ht hc using hi.residual ht hc y z
    vgrow [he, h.tune.bend, h.base, hb]
  · have he : Ev ((a.u t k y - a.u t k z) - a.p.U t k ⬝ᵥ (y-z) = 0) := by
      filter_upwards [ev_not.mpr hc] with i hn
      rw [Env.u, ite_eq_right hn, ← map_sub, dotProductB_apply, sub_self]
    ugrow [he]

lemma lower (ht : Ev (a.s.Leg t)) (k : Hy Half) (x x' : Hy (V 3)) :
    Ev (dist x x' ≤ a.B * dist (a.coord t k x) (a.coord t k x')) := by
  let y : Hy (V 3) := a.offset (t.tip k) x
  let z : Hy (V 3) := a.offset (t.tip k) x'
  have hlen : dist x x' ≲ ‖y-z‖ := by
    have he : Ev (x-x' = a.s.r • (y-z)) := by
      filter_upwards [h.stage] with i hi
      dsimp only [y, z, Env.offset]
      rw [← smul_sub, smul_inv_smul₀ hi.good.r_pos.ne', sub_sub_sub_cancel_right]
    vgrow [he, h.tune.width, h.tune.bend]
  have hl : ‖y-z‖ ≲[Budget.level 1]
      ‖((a.u t k y - a.u t k z) / a.s.L, a.p.T (t.tip k) (y-z))‖ := by
    have hi := (h.drum.tip ht k).lower (y-z)
    unfold Drum.lin at hi
    vgrow [hi, h.residual ht k y z, h.L]
  have hl' : ‖y-z‖ ≲[Budget.level 1] dist (a.coord t k x) (a.coord t k x') := by
    simp only [map_sub, sub_div] at hl
    simp only [dist_eq_norm]
    exact hl
  vgrow [hlen, hl', h.pos, h.huge]

lemma global_ok (ht : Ev (a.s.Leg t)) (k : Hy Half) : Ev (Global a t k) := by
  have hl : Ev (∀ x y, dist x y ≤ a.B * dist (a.coord t k x) (a.coord t k y)) :=
    ev_forall.mpr fun x => ev_forall.mpr fun y => h.lower ht k x y
  filter_upwards [h.stage, ht, h.pos, hl] with i hi ht hb hl
  have hd := hi.cd_coord ht k
  have ha : AntilipschitzWith ⟨a.B, hb.le⟩ (a.coord t k) :=
    antilipschitzWith_iff_le_mul_dist.mpr hl
  obtain ⟨h₁, h₂⟩ := global_inverse (by simp [V, Cut.Pos]) (hd.of_le (by decide)) ha
  exact ⟨h₁, h₂, hd⟩

end Test

namespace Global

variable {a : Env} {t : Tick} {k : Half} (h : Global a t k)
include h

lemma left : Function.LeftInverse (a.cut t k).space (a.coord t k) :=
  Function.leftInverse_invFun h.bij.1

lemma right : Function.RightInverse (a.cut t k).space (a.coord t k) :=
  Function.rightInverse_invFun h.bij.2

lemma cd_space (x) : ContDiffAt ℝ 8 (a.cut t k).space x := by
  obtain ⟨y, rfl⟩ := h.bij.2 x
  have ht : TendsCAt 8 (pure ()) (fun _ => (a.cut t k).space) (a.cut t k).space
      (a.coord t k y) :=
    h.cd.contDiffAt.tendsCAt.inverse (by decide) (h.iso y)
      (.of_forall fun _ => h.left _) (.of_forall h.left)
  exact ht.contDiffAt

lemma cut : (a.cut t k).Global := by
  have he (x) : (a.cut t k).Here x :=
    ⟨.of_forall h.left, .of_forall h.right, h.cd.contDiffAt.of_le (by decide),
      (h.cd_space _).of_le (by decide)⟩
  exact ⟨he, fun _ => ⟨he _, h.right _⟩⟩
end Global

/-! ## Continuous dependence of the cuts -/

structure Charts (F : Farm) : Prop where
  model : ModelFamily F.K F.p F.m F.s F.d F.index F.P F.β F.shim
  place : PlacementFamily F.K F.s F.d F.B F.H F.G
  stage {x} : x ∈ F.K → Stage (F.run x)
  charts {x t} : x ∈ F.K → F.s.Leg t → ∀ k, Global (F.run x) t k

namespace Charts

variable {F : Farm} (h : Charts F) {x : Param} (hx : x ∈ F.K)
  {t : Tick} (ht : F.s.Leg t) (k : Half)
include h hx ht

set_option backward.isDefEq.respectTransparency.types false in
lemma u (y) : TendsCAt 8 (𝓝[F.K] x)
    (fun z => (F.run z).u t k) ((F.run x).u t k) y := by
  simp only [Env.u, Env.pulse, Farm.run]
  by_cases hc : F.s.Corner (t.tip k)
  · simp only [ite_eq_left hc]
    have hs := (h.model.ready hx).positions.seat hc
    have hm := tendsto_seam (h.model.drum.v hc.post x hx) hs.det_ne hs.pos.ne'
    have hn : Tendsto (fun z => (F.p z).n t k) (𝓝[F.K] x)
        (𝓝[{v | rad v = 1}] ((F.p x).n t k)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨h.model.drum.n ht k x hx, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz using (h.model.ready hz).drum.unit ht hc
    exact ((tendsCAt_const hm).clm_apply tendsCAt_id).andThen <|
      (h.place.tends hx ((h.stage hx).big hc).1 ((h.model.ready hx).drum.unit ht hc) k _).reindex
        (tendsto_id.prodMk hn)
  · simp only [ite_eq_right hc]
    have hU : Tendsto (fun z => dotProductB ((F.p z).U t k)) (𝓝[F.K] x)
        (𝓝 (dotProductB ((F.p x).U t k))) :=
      (dotProductB.continuous.tendsto _).comp (h.model.drum.U ht k x hx)
    exact (tendsCAt_const hU).clm_apply tendsCAt_id

lemma coord (y) : TendsCAt 8 (𝓝[F.K] x)
    (fun z => ((F.run z).cut t k).coord) ((F.run x).cut t k).coord y := by
  have hz := (continuous_sp.tendsto _).comp
    (Vertex.tendsto_x (h.model.drum.v (post_tip ht k) x hx))
  have ho : TendsCAt 8 (𝓝[F.K] x)
      (fun z => (F.run z).offset (t.tip k)) ((F.run x).offset (t.tip k)) y :=
    (tendsCAt_const (tendsto_const_nhds (x := F.s.r⁻¹))).smul (tendsCAt_id.sub (tendsCAt_const hz))
  exact ((ho.andThen (h.u hx ht k _)).post (contDiffAt_id.div_const F.s.L)).prodMk
    ((tendsCAt_const (h.model.drum.T (post_tip ht k) x hx)).clm_apply ho)

lemma space (y) : TendsCAt 8 (𝓝[F.K] x)
    (fun z => ((F.run z).cut t k).space) ((F.run x).cut t k).space y := by
  have c := h.charts hx ht k
  obtain ⟨v, rfl⟩ := c.bij.2 y
  refine (h.coord hx ht k v).inverse (by decide) (c.iso v) ?_ (.of_forall c.left)
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with z hz
    using (h.charts hz ht k).left _

end Charts

/-!
## Part II. Transfer to physical coordinates.

Set up once for all a dial converting between physical and chamber
time on a centered echo strip (in fact exact, independent of strip
width). Operations:
* clock and event placement,
* conjugacy of ray and phaseD,
* change of coordinates on a cut,
* window margin and co-Lipschitz bounds,
* transfer through a slab.
-/

structure Dial where
  add : ℝ

namespace Dial

variable (d : Dial)

def tick (u : ℝ) := u + d.add

def c (u : ℝ) := Real.exp (-d.tick u)

def now (u : ℝ) := -d.c u

def event (u : ℝ) (x : V 3) := tx (d.now u) (d.c u • x)

def res (u : ℝ) := Cyl.resizeL (d.tick u)
def proj (u : ℝ) := Cyl.pResize (d.tick u)

lemma pos (u : ℝ) : 0 < d.c u := Real.exp_pos _

lemma res_apply (u : ℝ) (e : Phase) :
    d.res u e = (d.c u • e.1, (d.c u)⁻¹ • e.2) := by
  rw [res, Cyl.resizeL_apply, Cyl.resize, c, Real.exp_neg, inv_inv]

lemma proj_apply (u : ℝ) (e : Phase) :
    d.proj u e = (d.c u • e.1, e.2) := rfl

lemma proj_inj (u : ℝ) : Function.Injective (d.proj u) :=
  (Function.LeftInverse.injective (Cyl.pResize_neg_cancel (d.tick u)))

lemma normed_res (u : ℝ) (e : Phase) :
    normed (d.res u e) = d.proj u (normed e) :=
  Cyl.normed_resize ..

lemma mono : StrictMono d.now :=
  Cyl.qTime_strictMono.comp (fun _ _ h => add_lt_add_left h _)

lemma anti : Antitone d.c := fun _ _ h => neg_le_neg_iff.mp (d.mono.monotone h)

lemma hasDerivAt (u : ℝ) : HasDerivAt d.now (d.c u) u := by
  have h := ((hasDerivAt_id' u).add_const d.add).neg.exp.neg
  simp only [mul_neg, mul_one, neg_neg] at h
  exact h

variable {u v w : ℝ}

lemma covers : uIcc (d.now u) (d.now v) ⊆ d.now '' uIcc u v :=
  intermediate_value_uIcc (fun x _ => (d.hasDerivAt x).continuousAt.continuousWithinAt)

end Dial

/-! ## Ray conjugacy -/

lemma pit_arena : pit ⊆ Player.arena :=
  fun _ hz => lt_of_le_of_lt hz (by norm_num : (0.113:ℝ) < 0.116)

lemma inner_arena : Player.inner ⊆ Player.arena :=
  fun _ hz => lt_trans hz (by norm_num : (0.114:ℝ) < 0.116)

lemma arena_inside : Player.arena ⊆ Cyl.inside :=
  fun _ hz => Cyl.inside_117 (le_trans (le_of_lt hz) (by norm_num))

lemma arena_open : IsOpen Player.arena :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

lemma inner_open : IsOpen Player.inner :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

lemma arena_shift (u : ℝ) (z : V 4) :
    z ∈ Player.arena ↔ z + tx u 0 ∈ Player.arena := by
  simp [Player.arena, sp_add]

def world := Cyl.ofI '' Player.arena

lemma Dial.event_mem (d : Dial) (u : ℝ) {x : V 3} (h : rad x < 0.116) :
    d.event u x ∈ world := by
  have ht : tx (d.tick u) x ∈ Player.arena := by simpa [Player.arena]
  refine ⟨_, ht, ?_⟩
  rw [Cyl.inside_place (arena_inside ht), tx_zero, sp_tx]
  rfl

structure Sync (d : Dial) (g : Fabric) : Prop where
  echo : shift d.add (gi g) = gi g
  phys : Cyl.Live g

namespace Sync

variable {d : Dial} {g : Fabric} (h : Sync d g) {u v : ℝ} {e : Phase}
include h

lemma rotate :
    Through (gi g) Player.arena (d.tick u) e (d.tick v) ↔
      Through (gi g) Player.arena u e v := by
  rw [Dial.tick, Dial.tick, ← through_shift _ (arena_shift _), h.echo]

lemma rotate_ray (u : ℝ) (e : Phase) (v : ℝ) :
    ray (gi g) (d.tick u) e (d.tick v) = ray (gi g) u e v := by
  rw [Dial.tick, Dial.tick, ← ray_shift, h.echo]

lemma rotate_proj (u : ℝ) (e : Phase) (v : ℝ) :
    pRay (gi g) (d.tick u) e (d.tick v) = pRay (gi g) u e v := by
  rw [pRay, h.rotate_ray]; rfl

variable [ChangeAPI]

lemma through :
    Through (met g) world (d.now u) (d.res u e) (d.now v) ↔
      Through (gi g) Player.arena u e v :=
  (Cyl.through_resize h.phys arena_inside).trans h.rotate

lemma ray_eq (ht : Through (gi g) Player.arena u e v) :
    ray (met g) (d.now u) (d.res u e) (d.now v) = d.res v (ray (gi g) u e v) := by
  rw [← h.rotate_ray u e v]
  exact Cyl.ray_resize h.phys arena_inside (h.rotate.mpr ht)

lemma proj_eq (ht : Through (gi g) Player.arena u e v) :
    pRay (met g) (d.now u) (d.res u e) (d.now v) = d.proj v (pRay (gi g) u e v) := by
  rw [pRay, h.ray_eq ht, Dial.normed_res, pRay]

lemma event_eq (ht : Through (gi g) Player.arena u e v) :
    tx (d.now v) (ray (met g) (d.now u) (d.res u e) (d.now v)).1 =
      d.event v (ray (gi g) u e v).1 := by
  rw [h.ray_eq ht, Dial.res_apply]
  rfl

lemma rayD (ht : Through (gi g) Player.arena u e v) (y : Phase) :
    phaseD (ray (met g)) (d.now u) (d.res u e) (d.now v) (d.res u y) =
      d.res v (phaseD (ray (gi g)) u e v y) := by
  have e' : phaseD (ray (gi g)) (d.tick u) e (d.tick v) =
      phaseD (ray (gi g)) u e v := by simp only [phaseD, h.rotate_ray]
  rw [← e']
  exact Cyl.phaseD_ray_resize h.phys arena_inside (h.rotate.mpr ht) y

lemma projD (ht : Through (gi g) Player.arena u e v) (y : Phase) :
    phaseD (pRay (met g)) (d.now u) (d.res u e) (d.now v) (d.res u y) =
      d.proj v (phaseD (pRay (gi g)) u e v y) := by
  have e' : phaseD (pRay (gi g)) (d.tick u) e (d.tick v) =
      phaseD (pRay (gi g)) u e v := by simp only [phaseD, h.rotate_proj]
  rw [← e']
  exact Cyl.phaseD_pRay_resize h.phys arena_inside (h.rotate.mpr ht) y

end Sync

def Env.dial (a : Env) (n : ℤ) : Dial := ⟨n * a.s.P⟩

lemma Background.sync {a : Env} {g : Fabric} (h : Background a.s g) (n : ℤ) :
    Sync (a.dial n) g := by
  refine ⟨?_, h.phys⟩
  have hp : Function.Periodic (fun u => shift u (gi g)) a.s.P :=
    fun u => by dsimp only; rw [← shift_shift, h.echo]
  simpa only [Env.dial, zero_add, shift_zero] using hp.int_mul n 0

/-! ## Cut conjugacy -/

namespace Dial

variable (d : Dial) (u : ℝ) (p : Cut)

def grow : Cut where
  coord x := p.coord ((d.c u)⁻¹ • x)
  space y := d.c u • p.space y

lemma grow_coord (x : V 3) :
    (d.grow u p).coord (d.c u • x) = p.coord x :=
  congrArg p.coord (inv_smul_smul₀ (d.pos u).ne' _)

variable {p} (hp : p.Global)
include hp

lemma grow_global : (d.grow u p).Global := by
  let q := d.grow u p
  have left (x) : q.space (q.coord x) = x := by
    rw [show q.space (q.coord x) =
      d.c u • p.space (p.coord ((d.c u)⁻¹ • x)) from rfl, (hp.here _).eq,
      smul_inv_smul₀ (d.pos u).ne']
  have right (y) : q.coord (q.space y) = y :=
    (d.grow_coord _ _ _).trans (hp.there y).eq
  have here (x) : q.Here x := by
    have hd : ContDiffAt ℝ 2 (fun x => (d.c u)⁻¹ • x) x := by fun_prop
    exact ⟨.of_forall left, .of_forall right,
      (hp.here _).coord.comp x hd,
      (show ContDiffAt ℝ 2 (fun _ => d.c u) _ from contDiffAt_const).smul
        (hp.there (q.coord x)).space⟩
  exact ⟨here, fun y => ⟨here _, right y⟩⟩

lemma grow_ofChart (e : Hb.Phase) : (d.grow u p).ofChart e = d.res u (p.ofChart e) := by
  let L : V 3 →L[ℝ] V 3 := (d.c u)⁻¹ • .id ℝ _
  let y := (d.grow u p).space e.1
  have hy : L y = p.space e.1 := inv_smul_smul₀ (d.pos u).ne' _
  have hd : HasFDerivAt (d.grow u p).coord ((fderiv ℝ p.coord (L y)).comp L) y :=
    ((hp.here (L y)).coord.differentiableAt (by decide)).hasFDerivAt.comp _ L.hasFDerivAt
  have hdx (x) : fderiv ℝ (d.grow u p).coord y x =
      (d.c u)⁻¹ • fderiv ℝ p.coord (p.space e.1) x := by
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, hy]
    exact map_smul (fderiv ℝ p.coord (p.space e.1)) (d.c u)⁻¹ x
  dsimp only [y] at hdx
  rw [d.res_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [Cut.ofChart, Pi.smul_apply, hdx, Prod.smul_fst, Prod.smul_snd, dotProduct_smul,
    smul_sub]

lemma moment_grow (e : Phase) (v : Cut.Pos) :
    (d.res u e).2 ⬝ᵥ
      fderiv ℝ (d.grow u p).space ((d.grow u p).coord (d.res u e).1) v =
    e.2 ⬝ᵥ fderiv ℝ p.space (p.coord e.1) v := by
  have hd (y) : HasFDerivAt (d.grow u p).space (d.c u • fderiv ℝ p.space y) y :=
    ((hp.there y).space.differentiableAt (by decide)).hasFDerivAt.const_smul (d.c u)
  rw [d.res_apply, d.grow_coord, (hd _).fderiv, smul_apply,
    smul_dotProduct, dotProduct_smul, inv_smul_smul₀ (d.pos u).ne']

lemma grow_omega (e : Phase) : (d.grow u p).omega (d.res u e) = p.omega e :=
  d.moment_grow u hp e _

lemma grow_chart (e : Phase) : (d.grow u p).chart (d.res u e) = p.chart e := by
  simp only [Cut.chart, d.grow_omega _ hp, d.moment_grow _ hp]
  rw [d.res_apply, d.grow_coord]

end Dial

/-! ## Centered windows -/

local notation "Λ" => Budget.level 1

lemma exp_level {x : Hy ℝ} (hx : x ≲[Λ] 1) : Real.exp x ≲[Λ] 1 := by
  obtain ⟨C, hC, _, he⟩ := Budget.bound_level_iff.mp hx
  have hu : Ev (Real.exp x ≤ Real.exp C) := by
    filter_upwards [he] with i hh
    simpa only [abs_one, mul_one] using Real.exp_le_exp.mpr ((le_abs_self _).trans hh)
  have hp : Ev (0 < Real.exp x) := .of_forall (Real.exp_pos _)
  ugrow [hp, hu, (hC.map Real.exp).level_bound]

lemma exp_mild {x : Hy ℝ} (hx : x ≲[Λ] 1) : Real.exp x ≐[Λ] 1 := by
  have he : Ev (Real.exp (-x) = (Real.exp x)⁻¹) := .of_forall (Real.exp_neg _)
  have hp : Ev (0 < Real.exp x) := .of_forall (Real.exp_pos _)
  ugrow [exp_level hx, exp_level (x := -x) (by ugrow [hx]), he, hp]

def Mild (d : Hy Dial) (u : Hy ℝ) : Prop := d.c u ≐[Λ] 1

namespace Mild

variable {d : Hy Dial} {u v : Hy ℝ}

lemma mag (h : Mild d u) : d.c u ≐[Λ] 1 := h

lemma pos (d : Hy Dial) (u : Hy ℝ) : Ev (0 < d.c u) := .of_forall (d.pos u)

lemma of_tick (h : d.tick u ≲[Λ] 1) : Mild d u :=
  exp_mild (x := -d.tick u) (by ugrow [h])

lemma add (h : Mild d u) (hl : v - u ≲ 1) : Mild d v := by
  have he : Ev (d.c v = Real.exp (-(v-u)) * d.c u) := by
    refine .of_forall ?_
    unfold Dial.c Dial.tick
    intro
    rw [← Real.exp_add]
    congr 1
    ring
  unfold Mild
  ugrow [he, h.mag, exp_mild (x := -(v-u)) (by ugrow [hl])]

lemma interval (hu : Mild d u) (hv : Mild d v) {w : Hy ℝ}
    (hw : Ev (w ∈ uIcc u v)) : Mild d w := by
  have h : Ev ((d.c v ≤ d.c w ∧ d.c w ≤ d.c u) ∨ (d.c u ≤ d.c w ∧ d.c w ≤ d.c v)) :=
    hw.mono fun hh => by
      rcases mem_uIcc.mp hh with h | h
      · exact Or.inl ⟨d.anti h.2, d.anti h.1⟩
      exact Or.inr ⟨d.anti h.2, d.anti h.1⟩
  unfold Mild
  ugrow [h, hu.mag, hv.mag, pos d u, pos d v]

private lemma mean (d : Dial) (u v : ℝ) :
    ∃ w ∈ uIcc u v, d.now v - d.now u = d.c w * (v-u) := by
  wlog h : u ≤ v generalizing u v
  · obtain ⟨w, hw, he⟩ := this v u (le_of_not_ge h)
    rw [uIcc_comm]
    exact ⟨w, hw, by rw [← neg_sub u v, mul_neg, ← he, neg_sub]⟩
  rcases h.eq_or_lt with rfl | h
  · exact ⟨_, left_mem_uIcc, by simp⟩
  obtain ⟨w, hw, he⟩ := exists_hasDerivAt_eq_slope d.now d.c h
    (fun x _ => (d.hasDerivAt x).continuousAt.continuousWithinAt)
    (fun x _ => d.hasDerivAt x)
  rw [uIcc_of_le h.le]
  exact ⟨w, ⟨hw.1.le, hw.2.le⟩, (eq_div_iff (sub_pos.mpr h).ne').mp he |>.symm⟩

lemma span (hu : Mild d u) (hv : Mild d v) : d.now v - d.now u ≐[Λ] v-u := by
  obtain ⟨w, hw⟩ := ev_exists.mp
    (show Ev (∃ w ∈ uIcc u v, d.now v - d.now u = d.c w * (v-u)) from .of_forall (mean d u v))
  obtain ⟨hw, he⟩ := ev_and.mp hw
  ugrow [he, (hu.interval hv hw).mag]

/-- Recover chamber clearance on any echo from a close pass. -/
lemma separation (h : Mild d u) {x y : Hy (V 3)} (hy : ‖y‖ ≲ 1)
    (he : dist (d.event u x) (d.event v y) ≺[Λ] 1) :
    dist (tx u x) (tx v y) ≲[Λ] dist (d.event u x) (d.event v y) := by
  simp only [Dial.event, dist_tx, Real.dist_eq] at he ⊢
  let δ : Hy ℝ := max |d.now u - d.now v| (dist (d.c u • x) (d.c v • y))
  have h₁ : Ev (|d.now u - d.now v| ≤ δ) := .of_forall (le_max_left ..)
  have h₂ : Ev (dist (d.c u • x) (d.c v • y) ≤ δ) := .of_forall (le_max_right ..)
  have h₃ : d.c v - d.c u ≲ δ := by
    have hcv : Ev (d.c v - d.c u = d.now u - d.now v) :=
      .of_forall (by intro; unfold Dial.now; ring)
    ugrow [h₁, hcv]
  have hv : Mild d v := by
    unfold Mild
    change δ ≺[Λ] 1 at he
    ugrow [h₃, h.mag, he]
  have hxy : dist x y ≲[Λ] δ := by
    have hx : Ev (d.c u • (x-y) = (d.c u • x - d.c v • y) + (d.c v - d.c u) • y) :=
      .of_forall (by intro; rw [sub_smul, smul_sub]; abel)
    vgrow [hx, h₂, h₃, hy, h.mag]
  have hm : Ev (max |u-v| (dist x y) = |u-v| ∨ max |u-v| (dist x y) = dist x y) :=
    .of_forall (max_choice ..)
  change _ ≲[Λ] δ
  ugrow [hm, hxy, hv.span h, h₁]

lemma res_norm (h : Mild d u) (e : Hy Phase) : ‖d.res u e‖ ≐[Λ] ‖e‖ := by
  simp only [Dial.res_apply]
  vgrow [h.mag]

lemma res_dist (h : Mild d u) (e f : Hy Phase) : dist (d.res u e) (d.res u f) ≐[Λ] dist e f := by
  simp only [dist_eq_norm, ← map_sub]
  exact h.res_norm _

lemma proj_dist (h : Mild d u) (e f : Hy Phase) :
    dist (d.proj u e) (d.proj u f) ≐[Λ] dist e f := by
  simp only [dist_eq_norm, ← map_sub]
  simp only [Dial.proj_apply]
  vgrow [h.mag]

lemma scale_dist (h : Mild d u) (x y : Hy (V 3)) :
    dist (d.c u • x) (d.c u • y) ≐[Λ] dist x y := by
  simp only [dist_eq_norm, ← smul_sub]
  vgrow [h.mag]

/-- If the physical position is very near the image of a bounded chamber
position, recover strict chamber radius bound after inversion. -/
lemma return_ball (h : Mild d u) {x y : Hy (V 3)} {r R : ℝ} (hlt : r < R)
    (hx : Ev (rad x ≤ r)) (he : dist y (d.c u • x) ≺[Λ] 1) :
    Ev (rad ((d.c u)⁻¹ • y) < R) := by
  let z : Hy (V 3) := (d.c u)⁻¹ • y
  have hz : Ev (z-x = (d.c u)⁻¹ • (y - d.c u • x)) :=
    .of_forall (by intro; rw [smul_sub, inv_smul_smul₀ (d.pos u).ne'])
  have hh : ‖z-x‖ ≺ 1 := by vgrow [h.mag, hz, he]
  have hr : Ev (rad z - rad x < R-r) := by
    have h₁ : Ev (rad z - rad x ≤ Real.sqrt 3 * ‖z-x‖) := by
      refine .of_forall ?_
      intro
      exact (rad_sub_rad_le _ _).trans (by simpa using rad_le (z-x))
    ugrow [hh, h₁, sub_pos.mpr hlt]
  filter_upwards [hx, hr] with i hx hr
  change rad z < R
  linarith only [hx, hr]

lemma return_world (h : Mild d u) {x y : Hy (V 3)} {r : ℝ} (hlt : r < 0.116)
    (hx : Ev (rad x ≤ r)) (he : dist y (d.c u • x) ≺[Λ] 1) :
    Ev (tx (d.now u) y ∈ world) := by
  filter_upwards [h.return_ball hlt hx he] with i hi
  simpa only [Dial.event, smul_inv_smul₀ (d.pos u).ne'] using d.event_mem u hi

end Mild

namespace Test

variable {a : Hy Env} {M : ℝ} (h : Test a M)
include h

lemma margin {z : Hy ℝ} (hz : Ev (0 < z)) (hl : z ≐[Λ] 1) :
    Ev (z ∈ Icc a.B⁻¹ a.B) := by
  change Ev (_ ≤ _ ∧ _ ≤ _)
  ugrow [h.pos, h.huge, hz, hl]

omit h in
lemma event_rad (d : Dial) (u : ℝ) {x : V 3} (hx : rad x < 0.116) :
    rad (d.event u x) ∈ Icc (d.c u) (2 * d.c u) := by
  have hp := d.pos u
  have he : ‖d.event u x‖ = d.c u := by
    rw [Dial.event, norm_tx, Dial.now, norm_neg, norm_smul,
      Real.norm_of_nonneg hp.le, max_eq_left]
    exact mul_le_of_le_one_right hp.le ((norm_le_rad x).trans (by linarith))
  constructor
  · exact he ▸ norm_le_rad _
  · exact (rad_le _).trans (by
      have : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [he]
      norm_num [this])

lemma window {d : Hy Dial} {u : Hy ℝ} (hm : Mild d u)
    {x : Hy (V 3)} (hx : Ev (rad x < 0.116)) :
    Ev (d.event u x ∈ Optic.window a.d a.B) := by
  have he : Ev (d.c u ≤ rad (d.event u x) ∧ rad (d.event u x) ≤ 2 * d.c u) :=
    hx.mono (event_rad d u)
  have hp : Ev (0 < rad (d.event u x)) := by ugrow [he, Mild.pos d u]
  have hl : rad (d.event u x) ≐[Λ] 1 := by ugrow [he, hp, hm.mag, Mild.pos d u]
  have hb : Ev (a.B⁻¹ ≤ 1/2) := by ugrow [h.huge]
  filter_upwards [h.margin hp hl, h.stage, hb, he, hp] with i hi ha hb he hp
  refine ⟨⟨rad_pos_iff.mp hp, le_trans ?_ (show -(1/2) ≤ a.d.cap - a.B⁻¹ by
    linarith only [hb, ha.cap])⟩, hi⟩
  have ht : d.event u x 0 = -d.c u := tx_zero ..
  rw [ht, div_le_iff₀ hp]
  linarith only [he.2]

lemma through_window [ChangeAPI] {g : Hy Fabric} {d : Hy Dial} (hs : Ev (Sync d g))
    {u v : Hy ℝ} (hu : Mild d u) (hv : Mild d v)
    {e : Hy Phase} (ht : Ev (Through (gi g) Player.arena u e v)) :
    Ev (Through (met g) (Optic.window a.d a.B) (d.now u) (d.res u e) (d.now v)) := by
  have hw : Ev (∀ w ∈ uIcc u v, d.event w (ray (gi g) u e w).1 ∈ Optic.window a.d a.B) := by
    refine ev_forall.mpr fun w => ev_imp.mpr fun hw => h.window (hu.interval hv hw) ?_
    filter_upwards [ht, hw] with i ht hw
    simpa [Player.arena] using ht.mem w hw
  filter_upwards [ht, hs, hw] with i ht hs hw
  refine ⟨(hs.through.mpr ht).lives, fun z hz => ?_⟩
  obtain ⟨w, hj, rfl⟩ := d.covers hz
  rw [hs.event_eq (ht.sub hj)]
  exact hw w hj

end Test

/-! ## Spot dictionary and echo centering -/

def Env.label (a : Env) (n : ℤ) (i : Tick) : Lift := a.index (a.s.shift n i)

def Env.spot (a : Env) (n : ℤ) (i : Tick) : V 4 :=
  (a.dial n).event (a.p.stamp i) (sp (a.p.z i))

def Env.center (a : Env) (u : ℝ) : ℤ := -⌊u / a.s.P⌋

lemma Test.centered {a : Hy Env} {M : ℝ} (h : Test a M) (u : Hy ℝ) :
    Mild (a.dial (a.center u)) u := by
  have ht : Ev (0 ≤ (a.dial (a.center u)).tick u ∧
      (a.dial (a.center u)).tick u < a.s.P) := by
    filter_upwards [h.stage] with i hi
    simp only [Env.center, Env.dial, Dial.tick, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
    exact ⟨Int.sub_floor_div_mul_nonneg u hi.good.P_pos, Int.sub_floor_div_mul_lt u hi.good.P_pos⟩
  exact Mild.of_tick (by ugrow [ht, h.tune.P.level_bound])

namespace Stage

variable {a : Env} (h : Stage a) {i t : Tick}
include h

lemma center_add (u : ℝ) (m : ℤ) :
    a.center (u + m * a.s.P) = a.center u - m := by
  rw [Env.center, Env.center, add_div, mul_div_cancel_right₀ _ h.good.P_pos.ne',
    Int.floor_add_intCast]
  ring

lemma cover (n : ℤ) (l : Lift) (hl : a.d.big l) :
    ∃ i, a.s.Spot i ∧ a.label n i = l := by
  obtain ⟨i, hi, rfl⟩ := h.labels.surjOn hl
  exact ⟨a.s.shift (-n) i, (Score.spot_shift ..).mpr hi, by simp [Env.label]⟩

lemma label_vertex (hi : a.s.Spot i) (n : ℤ) :
    a.d.vertex (a.label n i) = (a.p.v (a.s.shift n i)).phys :=
  h.vertex ((Score.spot_shift ..).mpr hi)

lemma spot_x (hi : a.s.Spot i) (n : ℤ) :
    (a.d.vertex (a.label n i)).x = a.spot n i := by
  rw [h.label_vertex hi]
  change Cyl.ofI (a.p.z _) = _
  rw [Cyl.inside_place (arena_inside (h.arena ((Score.corner_shift ..).mpr hi.corner))),
    ← Drum.stamp, h.stamp_shift hi.corner.post, h.sp_shift hi.corner.post]
  rfl

lemma tip_x (hi : a.s.Corner i) (n : ℤ) :
    (a.d.vertex (a.label n (a.s.place i))).x = a.spot n i := by
  rw [h.spot_x (h.good.score.place_spot hi)]
  simp only [Env.spot, Drum.stamp, Drum.z, h.drum.place_v hi.post]

lemma tip_vertex (hi : a.s.Corner i) (n : ℤ) :
    a.d.vertex (a.label n (a.s.place i)) = (a.p.v (a.s.shift n i)).phys := by
  rw [Env.label, ← Score.place_shift]
  exact h.placed ((Score.corner_shift ..).mpr hi)

lemma tip_plane (hi : a.s.Corner i) (n : ℤ) (y : V 3) :
    (a.d.vertex (a.label n (a.s.place i))).plane y =
      seam (a.p.v i) (((a.dial n).c (a.p.stamp i))⁻¹ • y) := by
  rw [h.tip_vertex hi, map_smul, Dial.c, Real.exp_neg, inv_inv]
  change (a.p.v _).phys.into (tx 0 y) = _
  rw [Vertex.phys_into_vertical _ (h.front ((Score.corner_shift ..).mpr hi))]
  change Real.exp (a.p.stamp _) • _ = _
  rw [h.stamp_shift hi.post, h.drum.echo_v hi.post]
  rfl

omit h in
lemma pitch_dot (v : Vertex) (N y : V 3) :
    v.pitch N ⬝ᵥ y = Profile.U N (v.plane y) := by
  rw [Vertex.pitch, smul_dotProduct]
  change _ = tx 1 (-N) ⬝ᵥ v.into (tx 0 y)
  rw [Vertex.into_phase, dot_tx, mul_zero, zero_add]
  rfl

omit h in
lemma eq_of_dot {x y : V 3} (he : ∀ z, x ⬝ᵥ z = y ⬝ᵥ z) : x = y := by
  funext j
  simpa only [dotProduct_single_one] using he (Pi.single j 1)

lemma tip_pitch (ht : a.s.Leg t) {k} (hc : a.s.Corner (t.tip k)) (n : ℤ) :
    (a.d.vertex (a.label n (a.s.place (t.tip k)))).pitch (a.p.n t k) =
      ((a.dial n).c (a.p.stamp (t.tip k)))⁻¹ • a.p.U t k := by
  refine eq_of_dot fun y => ?_
  rw [pitch_dot, h.tip_plane hc, smul_dotProduct, ← dotProduct_smul, h.drum.pitch ht hc]
  rfl

lemma tip_pulse (hc : a.s.Corner i) (n : ℤ) :
    a.H (a.label n (a.s.place i)).1 = a.pulse i := by
  rw [Env.label, h.shift (h.good.score.place_spot hc)]
  rfl

end Stage

lemma Test.spot_gap {a : Hy Env} {M : ℝ} (h : Test a M)
    {n : Hy ℤ} {i : Hy Tick} (hi : Ev (a.s.Spot i))
    {u : Hy ℝ} (hu : Mild (a.dial n) u)
    {x : Hy (V 3)} {r : Hy ℝ}
    (hr : r ≺[Λ] 1)
    (hfar : r ≺[Λ] dist (tx u x) (a.p.z i)) :
    Ev (r ≤ ‖(a.dial n).event u x - (a.d.vertex (a.label n i)).x‖) := by
  by_contra he
  have hd : Ev (dist ((a.dial n).event u x) (a.spot n i) < r) := by
    filter_upwards [ev_not.mpr he, hi, h.stage] with j hj hi ha
    rwa [dist_eq_norm, ← ha.spot_x hi, ← not_le]
  have hb : ‖sp (a.p.z i)‖ ≲ 1 := by
    have ha : Ev (‖sp (a.p.z i)‖ < 0.116) := by
      filter_upwards [hi, h.stage] with j hi ha
      exact lt_of_le_of_lt (norm_le_rad _) (ha.arena hi.corner)
    vgrow [ha]
  unfold Env.spot at hd
  have hl := hu.separation (v := a.p.stamp i) (x := x) hb (by vgrow [hd, hr])
  simp only [Drum.stamp, tx_sp] at hl
  apply hfar
  apply hl.trans
  simp only [Drum.stamp] at hd
  vgrow [hd]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Play
