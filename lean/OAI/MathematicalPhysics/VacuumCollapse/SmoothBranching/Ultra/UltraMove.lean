module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.ZoomAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# ODE flow jets on a loss budget

A leg is a flow trajectory with bounded duration and bounded forward
linearized propagators (bounds in a given budget). If vector field jets
are also bounded along it, full jets of flow (including both time
variables) are bounded, modulo the possibly large constant term.
These pointwise estimates also allow higher-derivative losses on a zoom scale.

If vector field jets are bounded throughout the infinitesimal tube at this
budget, the conclusion persists throughout infinitesimal perturbations
of the initial data or endpoint time.

This avoids exponential losses: use path-space implicit function estimates
and variation of constants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace ZoomAt

open Filter Topology ContinuousLinearMap
open scoped FastInstances FastInstances.Normed

variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem zoom_graph {R : X × E → F} {g : X → E} {x : X}
    {r : ℝ} (h : 1 ≤ r) (hc : ContinuousAt g x)
    (hr : ∀ᶠ z in 𝓝 x, R (z, g z) = 0) :
    ContinuousAt (zoom r g x) 0 ∧
      ∀ᶠ z in 𝓝 0, zoom r R (x, g x) (z, zoom r g x z) = 0 := by
  have ht : Tendsto (fun y => x + r⁻¹ • y) (𝓝 0) (𝓝 x) := by
    simpa only [smul_zero, add_zero] using
      ((show Continuous (fun y => x + r⁻¹ • y) from
        continuous_const.add (continuous_const.smul continuous_id')).tendsto 0)
  constructor
  · unfold ContinuousAt zoom
    rw [smul_zero, add_zero]
    exact tendsto_const_nhds.smul ((hc.tendsto.comp ht).sub tendsto_const_nhds)
  · filter_upwards [ht.eventually hr] with z hz
    rw [zoom, zoom, Prod.smul_mk, Prod.mk_add_mk, inv_smul_smul₀ (by positivity : r ≠ 0),
      add_sub_cancel, hz, hr.self_of_nhds, sub_self, smul_zero]

variable [CompleteSpace X] [CompleteSpace E] [CompleteSpace F]

/-- Implicit-function estimate on a zoom scale. -/
theorem implicit_hyper
    {b : Budget} {R : Hy (X × E → F)} {g : Hy (X → E)} {x : Hy X} {k : Hy ℕ} {S : Hy ℝ}
    (h : ZoomAt b k S R (x, g x)) (hk : Ev (1 ≤ k))
    (hd : UnitOn b (fderiv ℝ R (x, g x) ∘L .inr ℝ X E))
    (hc : Ev (ContinuousAt g x)) (hr : Ev (∀ᶠ z in 𝓝 x, R (z, g z) = 0))
    (hp : b.PowClosed k) :
    ZoomAt b k S (fun z => g z - g x) x := by
  let r : Hy ℝ := max 1 S
  have h1 : Ev (1 ≤ r) := .of_forall (le_max_left ..)
  refine iff_max.mp ((iff_zoom h1).mpr ⟨?_, ?_⟩)
  · simp only [sub_self, norm_zero]
    exact .zero
  have hj : JetAt b k 1 (zoom r R (x, g x)) (0, zoom r g x 0) := by
    simp only [zoom_zero]
    exact (iff_max.mpr h).zoom_jet h1
  have hg := ((h1.and hc).and hr).mono fun hi => zoom_graph hi.1.1 hi.1.2 hi.2
  refine (hj.implicit_hyper hk (hd.congr ?_) hg.left hg.right hp).congr ?_
  · filter_upwards [h1] with i hi
    rw [fderiv_zoom (by positivity : r ≠ 0), zoom_zero, Prod.mk_zero_zero,
      smul_zero, add_zero]
  · exact .of_forall (Eventually.of_forall fun z => by simp [zoom])

end ZoomAt
end

namespace Move

open Set Filter Topology ContinuousLinearMap
open scoped FastInstances FastInstances.Normed unitInterval

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Leg (b : Budget) (D : Hy (Set (ℝ × E))) (v : Hy (ℝ × E → E))
    (s : Hy ℝ) (x : Hy E) (t : Hy ℝ) : Prop where
  good : Ev (ode D v).Good
  lives : Ev ((ode D v).Lives s x t)
  duration : t - s ≲[b] 1
  transport (u w : Hy ℝ) (hu : Ev (u ∈ uIcc s t)) (hw : Ev (w ∈ uIcc u t)) :
    ‖(ode D v).stateDeriv u ((ode D v).flow s x u) w‖ ≲[b] 1

open Est

/-! ### Jets of path-space operators -/

section

variable {K F : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_nemCLM :
    ‖nemCLM (K := K) (E := E) (F := F)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun d => ?_
  rw [one_mul]
  refine opNorm_le_bound _ (norm_nonneg _) fun γ =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun u => ?_
  exact (d u).le_of_opNorm_le_of_le (d.norm_coe_le_norm u) (γ.norm_coe_le_norm u)

theorem jnorm_nem {f : E → F} {γ : C(K, E)} {k : ℕ} {A : ℝ}
    (ha : 0 ≤ A) (hc : ∀ t, ContDiffAt ℝ k f (γ t))
    (hb : ∀ t, jnorm k f (γ t) ≤ A) :
    jnorm k (nem f) γ ≤ A := by
  induction k generalizing F with
  | zero =>
    rw [jnorm_zero]
    refine (ContinuousMap.norm_le _ ha).mpr fun u => ?_
    rw [nem_apply_of_continuousAt (fun t => (hc t).continuousAt)]
    exact (norm_le_jnorm ..).trans (hb u)
  | succ k ih =>
    rw [jnorm_succ']
    refine max_le ((ContinuousMap.norm_le _ ha).mpr fun u => ?_) ?_
    · rw [nem_apply_of_continuousAt (fun t => (hc t).continuousAt)]
      exact (norm_le_jnorm ..).trans (hb u)
    · have he : fderiv ℝ (nem f) =ᶠ[𝓝 γ] nemCLM ∘ nem (fderiv ℝ f) := by
        have hc' : ∀ t, ContDiffAt ℝ 1 f (γ t) := fun t =>
          (hc t).of_le (by exact_mod_cast Nat.succ_pos k)
        filter_upwards [eventually_all_path₀ (fun t => (hc' t).eventually (by simp))]
          with δ hd using (hasFDerivAt_nem hd).fderiv
      rw [jnorm_congr he]
      have hc' : ∀ u, ContDiffAt ℝ k (fderiv ℝ f) (γ u) :=
        fun u => (hc u).fderiv_right (Nat.cast_succ k).ge
      refine (jnorm_clm_comp _ (contDiffAt_nem hc' (by simp))).trans ?_
      exact (mul_le_of_le_one_left (jnorm_nonneg ..) norm_nemCLM).trans
        (ih hc' (fun u => jnorm_fderiv_le.trans (hb u)))

theorem jet_nem [Nonempty K] {f : Hy (E → F)} {γ : Hy C(K, E)}
    {b : Budget} {k : Hy ℕ} {a : Hy ℝ}
    (h : ∀ u : Hy K, JetAt b k a f (γ u)) :
    JetAt b k a (nem f) γ := by
  obtain ⟨c, hc, hp, hb⟩ := jetAt_uniform b (fun _ => True)
    (fun _ => k) (fun _ => a) (fun _ => f) (fun u => γ u) fun u _ => h u
  refine .of_bound (hc.mul_left (.abs .rfl)) ?_
  filter_upwards [hp, hb] with i hp hb
  have hd := fun t => (hb t trivial).1
  exact ⟨contDiffAt_nem hd (by simp),
    jnorm_nem (mul_nonneg hp.le (abs_nonneg _)) hd (fun t => (hb t trivial).2)⟩

theorem zoom_nem [Nonempty K] {f : Hy (E → F)} {γ : Hy C(K, E)}
    {b : Budget} {k : Hy ℕ} {R : Hy ℝ}
    (h : ∀ u : Hy K, ZoomAt b k R f (γ u)) :
    ZoomAt b k R (nem f) γ :=
  ⟨fun hj => jet_nem fun u => (h u).jet hj⟩

end

local notation "Data" => ℝ × E × ℝ
local notation "Path" => C(I, E)
local notation "Pair" => Data × Path

private def spanL : Pair →L[ℝ] ℝ :=
  ((snd ℝ E ℝ ∘L snd ℝ ℝ (E × ℝ)) - fst ℝ ℝ (E × ℝ)) ∘L fst ℝ Data Path

private def offset : Pair →L[ℝ] Path :=
  snd ℝ Data Path -
    pathConstL I ∘L fst ℝ E ℝ ∘L snd ℝ ℝ (E × ℝ) ∘L fst ℝ Data Path

variable [CompleteSpace E]

private def increment (v : ℝ × E → E) (z : Pair) : Path :=
  pathPrimitive (spanL z • nem v (pathTrack z))

private theorem residual_eq (v : ℝ × E → E) (z : Pair) :
    pathResidual v z = offset z - increment v z := by
  rw [pathResidual, sub_right_comm]
  rfl

private structure Track (b : Budget) (k : Hy ℕ) (R : Hy ℝ) (D : Hy (Set (ℝ × E)))
    (v : Hy (ℝ × E → E)) (z : Hy Pair) : Prop where
  pow : b.PowClosed k
  span : ‖spanL z‖ ≲[b] 1
  nodes (u : Hy I) : Ev (pathTrack z u ∈ D) ∧ ZoomAt b k R v (pathTrack z u)

variable {b : Budget} {R : Hy ℝ}

section

variable {D : Hy (Set (ℝ × E))} {v : Hy (ℝ × E → E)} {k : Hy ℕ} {z : Hy ((ℝ × E × ℝ) × C(I, E))}

private theorem Track.jet_i (h : Track b k R D v z) :
    ZoomAt b k R (increment v) z := by
  have ht : ZoomAt b k R (fun y => pathTrack y - pathTrack z) z := by
    apply ZoomAt.of_jet
    apply JetAt.affine_of_val (.const _)
    simp only [sub_self, norm_zero]
    exact .zero
  have hs : ZoomAt b k R (fun y => spanL y) z := .of_clm (.const _) h.span
  have hn := (zoom_nem (fun u => (h.nodes u).2)).comp_centered
    (f := fun y => pathTrack y) ht h.pow
  exact (hs.smul hn h.pow).map pathPrimitive

private theorem Track.jet (h : Track b k R D v z) (ho : ‖offset z‖ ≲[b] 1) :
    ZoomAt b k R (pathResidual v) z :=
  ((ZoomAt.of_clm (.const _) ho).sub h.jet_i).congr
    (.of_forall (Eventually.of_forall (residual_eq _)))

private theorem Track.offset_bd (h : Track b k R D v z) (hr : Ev (pathResidual v z = 0)) :
    ‖offset z‖ ≲[b] 1 := by
  refine .trans (.of_ev_eq ?_) h.jet_i.val
  filter_upwards [hr] with i hi
  rw [residual_eq, sub_eq_zero] at hi
  rw [hi]

end

/-! ### Returning from path-space jets to endpoint jets -/

private theorem residual_germ {D : Set (ℝ × E)} {v : ℝ × E → E}
    (hg : (ode D v).Good) {z : Pair} (hr : pathResidual v z = 0)
    (hn : ∀ u, pathTrack z u ∈ D ∧ ContDiffAt ℝ 1 v (pathTrack z u)) :
    z.1 ∈ (ode D v).flowSet ∧
    z.2 = (ode D v).flowPath z.1 ∧
    ContinuousAt (ode D v).flowPath z.1 ∧
    ∀ᶠ p in 𝓝 z.1, pathResidual v (p, (ode D v).flowPath p) = 0 := by
  obtain ⟨⟨s, x, t⟩, γ⟩ := z
  obtain ⟨hl, rfl⟩ := hg.flowPath_eq_of_residual hr
    (fun u => ⟨(hn u).1, (hn u).2.continuousAt⟩)
  have hv : ∀ u ∈ uIcc s t, ContDiffAt ℝ 1 v (u, (ode D v).flow s x u) := by
    intro u hu
    rw [← range_pathTime] at hu
    obtain ⟨r, rfl⟩ := hu
    rw [← hg.flowPath_apply hl]
    exact (hn r).2
  exact ⟨hl, rfl, (hg.contDiffAt_flowPath hl le_rfl (by simp) hv).continuousAt,
    hg.eventually_pathResidual_flowPath hl hv⟩

section
variable {D : Hy (Set (ℝ × E))} {v : Hy (ℝ × E → E)} {k : Hy ℕ}

private theorem Track.endpoint {z : Hy Pair} (h : Track b k R D v z) (hk : Ev (1 ≤ k))
    (hg : Ev (ode D v).Good) (hr : Ev (pathResidual v z = 0))
    (hi : UnitOn b (fderiv ℝ (pathResidual v) z ∘L .inr ℝ Data Path))
    {x : Hy E} (hb : ‖z.2 1 - x‖ ≲[b] 1) :
    Ev (z.1 ∈ (ode D v).flowSet) ∧ Ev ((ode D v).flowMap z.1 = z.2 1) ∧
    ZoomAt b k R (fun p => (ode D v).flowMap p - x) z.1 := by
  have hn : Ev (∀ u, pathTrack z u ∈ D ∧ ContDiffAt ℝ 1 v (pathTrack z u)) := by
    refine ev_forall.mpr fun u => (h.nodes u).1.and ?_
    filter_upwards [(h.nodes u).2.cd, hk] with i hi hk
    exact hi.of_le (by exact_mod_cast hk)
  have all := ((hg.and hr).and hn).mono fun ht => residual_germ ht.1.1 ht.1.2 ht.2
  have hl := all.left
  have he := all.right.left
  refine ⟨hl, ?_, ?_⟩
  · filter_upwards [hg, hl, he] with i hg hl he
    rw [he]
    exact (hg.flowPath_one hl).symm
  have hp : Ev (z = (z.1, (ode D v).flowPath z.1)) := he.mono fun hi => Prod.ext rfl hi
  have hj := ((h.jet (h.offset_bd hr)).congr_point hp).implicit_hyper
    (g := (ode D v).flowPath) hk
    (hi.congr (hp.mono fun eq => by rw [← eq]))
    all.right.right.left all.right.right.right h.pow
  apply ((hj.map (ContinuousMap.evalCLM ℝ 1)).add (.const hb)).congr
  filter_upwards [hg, hl, he] with i hg hl he
  filter_upwards [hg.isOpen_flowSet.mem_nhds hl] with p hp
  change _ = (ode D v).flowPath p 1 - (ode D v).flowPath z.1 1 + (z.2 1 - x)
  rw [he, sub_add_sub_cancel]
  exact congrArg (· - x) (hg.flowPath_one hp).symm

end

/-! ### Variation estimate

To bound the inverse Volterra operator, avoid differentiating a general
continuous-path input. If `Y - ∫ A Y = f`, set `Z = ∫ A Y`, so
`Z' = A Z + A f`. To bound `Z(u)`, move to the frame given by fundamental
matrix `W` initialized at time `u`; apply MVT on `[0,u]` to `W⁻¹ Z`, whose
derivative is simply `W⁻¹ A f`, requiring only the forward propagator bound.
-/

private theorem frame_deriv {r : ℝ} (hr : r ∈ I) {A : E →L[ℝ] E} {c : E}
    {Z : ℝ → E} (hz : HasDerivWithinAt Z (A (Z r) + c) I r)
    {W : ℝ → E →L[ℝ] E} (hw : HasDerivWithinAt W (A ∘L W r) I r)
    (hi : ∀ y ∈ I, (W y).IsInvertible) :
    HasDerivWithinAt (fun y => (W y).inverse (Z y)) ((W r).inverse c) I r := by
  let T (y : ℝ) := (W y).inverse (Z y)
  have ht : DifferentiableWithinAt ℝ T I r :=
    (((hi r hr).contDiffAt_map_inverse.differentiableAt_one).comp_differentiableWithinAt r
      hw.differentiableWithinAt).clm_apply hz.differentiableWithinAt
  have he (y : ℝ) (hy : y ∈ I) : W y (T y) = Z y := (hi y hy).self_apply_inverse _
  have eq := (uniqueDiffOn_Icc zero_lt_one r hr).eq_deriv _
    (hw.clm_apply ht.hasDerivWithinAt) (hz.congr_of_mem he hr)
  rw [comp_apply, he r hr, add_right_inj] at eq
  rw [← eq, (hi r hr).inverse_apply_self]
  exact ht.hasDerivWithinAt

private def Propagation (A : I → E →L[ℝ] E) (H : ℝ) : Prop :=
  ∀ u : I, ∃ W : ℝ → E →L[ℝ] E,
    W u = .id ℝ E ∧
    (∀ r : I, HasDerivWithinAt W (A r ∘L W r) I r) ∧
    (∀ r : I, (W r).IsInvertible) ∧
    (∀ r : I, r ≤ u → ‖(W r).inverse‖ ≤ H)

private theorem variation {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    {A : I → E →L[ℝ] E} (hb : ∀ r, ‖A r‖ ≤ K) (hp : Propagation A H)
    (f Z : Path) (hz : PathDeriv Z (fun r => A r (Z r) + A r (f r))) (h0 : Z 0 = 0) :
    ‖Z‖ ≤ H * (K * ‖f‖) := by
  have hnn := mul_nonneg hH (mul_nonneg hK (norm_nonneg f))
  refine (Z.norm_le hnn).mpr fun u => ?_
  obtain ⟨W, he, hw, hi, hu⟩ := hp u
  let T r := (W r).inverse (Z (pathProj r))
  let T' r := (W r).inverse (A (pathProj r) (f (pathProj r)))
  have hd (r : ℝ) (hr : r ∈ I) : HasDerivWithinAt T (T' r) I r := by
    refine frame_deriv hr (hz.hasDerivWithinAt r hr) ?_ (fun y hy => hi ⟨y, hy⟩)
    rw [show pathProj r = _ from pathProj_coe ⟨r, hr⟩]
    exact hw ⟨r, hr⟩
  have hsub : Icc 0 (u : ℝ) ⊆ I := Icc_subset_Icc_right u.2.2
  have hd' (r : ℝ) (hr : r ∈ Icc 0 (u : ℝ)) : ‖T' r‖ ≤ H * (K * ‖f‖) :=
    ((W r).inverse.le_of_opNorm_le (hu ⟨r, hsub hr⟩ hr.2) _).trans
      (mul_le_mul_of_nonneg_left (((A _).le_of_opNorm_le (hb _) _).trans
        (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hK)) hH)
  have hm := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hd r (hsub hr)).mono hsub) hd'
    (left_mem_Icc.mpr u.2.1) (right_mem_Icc.mpr u.2.1)
  unfold T at hm
  rw [he, inverse_id, pathProj_coe, show pathProj 0 = 0 from pathProj_coe 0,
    h0, map_zero, sub_zero, sub_zero, Real.norm_of_nonneg u.2.1] at hm
  exact hm.trans (mul_le_of_le_one_right hnn u.2.2)

private theorem volterra_inverse {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    {A : I → E →L[ℝ] E} (hb : ∀ r, ‖A r‖ ≤ K) (hp : Propagation A H)
    {L : Path →L[ℝ] Path} (hi : (pathVolterra L).IsInvertible)
    (hL : ∀ Y r, L Y r = A r (Y r)) :
    ‖(pathVolterra L).inverse‖ ≤ H * K + 1 := by
  refine opNorm_le_bound _ (by positivity) fun f => ?_
  let Y := (pathVolterra L).inverse f
  let Z := pathPrimitive (L Y)
  have he : Y = Z + f := (sub_eq_iff_eq_add'.mp (hi.self_apply_inverse f))
  have hd : PathDeriv Z (fun r => A r (Z r) + A r (f r)) := by
    intro r
    have h := pathDeriv_pathPrimitive (L Y) r
    rw [hL] at h
    dsimp only
    rw [← map_add, ← ContinuousMap.add_apply, ← he]
    exact h
  have h := variation hH hK hb hp f Z hd (pathPrimitive_zero _)
  change ‖Y‖ ≤ _
  rw [he, add_mul, one_mul, mul_assoc]
  exact (norm_add_le ..).trans (add_le_add_left h _)

/-! ### Transport along the trajectory -/

private theorem time_forward (s t : ℝ) {r u : I} (h : r ≤ u) :
    pathTime s t u ∈ uIcc (pathTime s t r) t := by
  have hu := pathTime_mem s t u
  change (r : ℝ) ≤ u at h
  rcases le_total s t with g | g
  · rw [uIcc_of_le g] at hu
    exact mem_uIcc_of_le
      (add_le_add_right (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr g)) s) hu.2
  · rw [uIcc_of_ge g] at hu
    exact mem_uIcc_of_ge hu.1
      (add_le_add_right (mul_le_mul_of_nonpos_right h (sub_nonpos.mpr g)) s)

section

variable {D : Set (ℝ × E)} {v : ℝ × E → E} {s t : ℝ} {x : E}

local notation "P" => ode D v
local notation "A" => (fun r => odeDx v (r, Evolution.flow P s x r))
local notation "U" => (fun r => Evolution.stateDeriv P r (Evolution.flow P s x r))

variable (h : (ode D v).Good) (hl : (ode D v).Lives s x t)
  (hv : ∀ r ∈ uIcc s t, ContDiffAt ℝ 1 v (r, (ode D v).flow s x r))
include h hl hv

private theorem transport_aux {r u : ℝ} (hr : r ∈ uIcc s t) (hu : u ∈ uIcc s t) :
    HasDerivAt (U r) (A u ∘L U r u) u ∧
    (U r u).IsInvertible ∧ (U r u).inverse = U u r := by
  have h₁ := h.uIcc_life hl hr
  have h₂ := h.uIcc_life hl hu
  have h₃ := (h.lives_flow h₁).mpr h₂
  have hv' : ∀ y ∈ uIcc r u, ContDiffAt ℝ 1 v (y, (P).flow r ((P).flow s x r) y) := by
    intro y hy
    have hy' := uIcc_subset_uIcc hr hu hy
    rw [h.flow_flow h₁ (h.uIcc_life hl hy')]
    exact hv y hy'
  have hi := h.stateDeriv_isInvertible h₃ hv'
  have hd := h.hasDerivAt_stateDeriv h₃ hv'
  have hb := h.stateDeriv_back h₃ hv'
  rw [h.flow_flow h₁ h₂] at hd hb
  refine ⟨hd, hi, ?_⟩
  ext y
  have he := congrArg (fun L : E →L[ℝ] E => L ((U r u).inverse y)) hb
  rw [comp_apply, hi.self_apply_inverse] at he
  exact he.symm

/-- Standard alternative under an exponential budget. -/
private theorem via_gronwall {r u : ℝ} (hr : r ∈ uIcc s t) (hu : u ∈ uIcc s t) {K : ℝ}
    (hb : ∀ y ∈ uIcc s t, ‖A y‖ ≤ K) :
    ‖U r u‖ ≤ gronwallBound 1 K 0 |u - r| := by
  refine norm_le_gronwall
    (fun y hy => (transport_aux h hl hv hr (uIcc_subset_uIcc hr hu hy)).1.hasDerivWithinAt)
    ?_ ?_
  · rw [Evolution.stateDeriv_self]
    exact norm_id_le
  · intro y hy
    rw [add_zero]
    exact (opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_right (hb y (uIcc_subset_uIcc hr hu hy)) (norm_nonneg _))

private theorem propagation {H : ℝ}
    (hb : ∀ r ∈ uIcc s t, ∀ u ∈ uIcc r t, ‖U r u‖ ≤ H) :
    Propagation (fun r => (t - s) • A (pathTime s t r)) H := by
  intro u
  let g (y : ℝ) := s + y * (t - s)
  have hm (r : I) : g r ∈ uIcc s t := pathTime_mem _ _ r
  refine ⟨U (g u) ∘ g, Evolution.stateDeriv_self .., ?_, ?_, ?_⟩
  · intro r
    have hg : HasDerivAt g (t - s) r := by
      simpa only [one_mul] using (((hasDerivAt_id' (r : ℝ)).mul_const (t - s)).const_add s)
    exact ((transport_aux h hl hv (hm u) (hm r)).1.scomp _ hg).hasDerivWithinAt
  · intro r
    exact (transport_aux h hl hv (hm u) (hm r)).2.1
  · intro r hr
    change ‖(U (g u) (g r)).inverse‖ ≤ H
    rw [(transport_aux h hl hv (hm u) (hm r)).2.2]
    exact hb _ (hm r) _ (time_forward s t hr)

private theorem inverse_est {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (ha : ∀ r ∈ uIcc s t, ‖A r‖ ≤ K)
    (hb : ∀ r ∈ uIcc s t, ∀ u ∈ uIcc r t, ‖U r u‖ ≤ H)
    (hd : DifferentiableAt ℝ (pathResidual v) ((s, x, t), (P).flowPath (s, x, t))) :
    let L := fderiv ℝ (pathResidual v) ((s, x, t), (P).flowPath (s, x, t)) ∘L
      inr ℝ Data Path
    L.IsInvertible ∧ ‖L.inverse‖ ≤ H * (‖t - s‖ * K) + 1 := by
  dsimp only
  rw [← fderiv_slice2 hd]
  have hi := isInvertible_pathResidual (h.along_pathTrack hl hv)
  refine ⟨hi, ?_⟩
  obtain ⟨M, he, hM⟩ := pathResidual_fderiv (h.along_pathTrack hl hv)
  rw [he] at hi ⊢
  refine volterra_inverse hH (by positivity) ?_ (propagation h hl hv hb) hi ?_
  · intro r
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (ha _ (pathTime_mem ..)) (norm_nonneg _)
  · intro Y r
    rw [hM, pathTrack_apply, h.flowPath_apply hl]
    rfl
end

/-! ### Building estimates on the leg -/

variable {D : Hy (Set (ℝ × E))} {v : Hy (ℝ × E → E)}
variable {s t : Hy ℝ} {x : Hy E}

local notation "P" => ode D v
local notation "basePoint" => (s, x, t)
local notation "γ₀" => Evolution.flowPath P basePoint
local notation "node(" r ")" => (r, Evolution.flow P s x r)

omit [CompleteSpace E] in
private theorem graph_bound
    (hj : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) → JetAt b 1 1 v node(r)) :
    ∃ K : Hy ℝ, K ≲[b] 1 ∧ Ev (0 ≤ K) ∧
      Ev (∀ r ∈ uIcc s t, ContDiffAt ℝ 1 v node(r)) ∧
      Ev (∀ r ∈ uIcc s t, ‖odeDx v node(r)‖ ≤ K) := by
  obtain ⟨C, hc, hp, hb⟩ := jetAt_uniform b (· ∈ uIcc s t)
    (fun _ => 1) (fun _ => 1) (fun _ => v) (fun r => node(r)) hj
  simp only [abs_one, mul_one, Nat.cast_one] at hb
  refine ⟨C * ‖inr ℝ ℝ E‖, hc.mul_left (.const _), hp.mono (by intros; positivity),
    hb.mono (fun hi r hr => (hi r hr).1), hb.mono (fun hi r hr => ?_)⟩
  rw [odeDx, fderiv_slice2 (hi r hr).1.differentiableAt_one]
  exact (opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_right
    ((fderiv_le_jnorm le_rfl).trans (hi r hr).2) (norm_nonneg _))

/-- Gronwall criterion for forward transport. -/
theorem Leg.of_exp (hg : Ev (P).Good) (hl : Ev ((P).Lives s x t)) (hd : t - s ≲[b] 1)
    (hv : Ev (∀ r ∈ uIcc s t, ContDiffAt ℝ 1 v node(r)))
    (he : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) →
      Real.exp (‖odeDx v node(r)‖ * |t - s|) ≲[b] 1) :
    Leg b D v s x t := by
  refine ⟨hg, hl, hd, fun r u hr hu => ?_⟩
  have hm : Ev (∃ z ∈ uIcc s t, IsMaxOn (fun y => ‖odeDx v node(y)‖) (uIcc s t) z) := by
    filter_upwards [hg, hl, hv] with i hg hl hv
    refine isCompact_uIcc.exists_isMaxOn ⟨s, left_mem_uIcc⟩ (fun y hy => ?_)
    exact ((continuousAt_odeDx (hv y hy)).comp (f := fun y => node(y)) (continuousAt_id.prodMk
      (hg.continuousAt_flow (hg.uIcc_life hl hy)))).norm.continuousWithinAt
  obtain ⟨z, hz⟩ := ev_exists.mp hm
  refine major ?_ (he z hz.left)
  filter_upwards [hg, hl, hr, hu, hv, hz.right] with i hg hl hr hu hv hz
  have hu' := uIcc_subset_uIcc_right hr hu
  refine (via_gronwall hg hl hv hr hu' (fun y hy => hz hy)).trans ?_
  rw [gronwallBound_ε0, one_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hr hu')) (norm_nonneg _))

/-- At the base budget the forward transport bound follows by Gronwall. -/
theorem Leg.of_base (hg : Ev (P).Good) (hl : Ev ((P).Lives s x t)) (hd : t - s ≲ 1)
    (hj : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) → JetAt Budget.base 1 1 v node(r)) :
    Leg Budget.base D v s x t := by
  obtain ⟨K, hb, hk, hv, ha⟩ := graph_bound hj
  refine .of_exp hg hl (Budget.base.of_bound hd) hv (fun r hr => ?_)
  obtain ⟨B, hB⟩ := bound_one_iff.mp (Budget.bound_base.mp hb)
  obtain ⟨T, hT⟩ := bound_one_iff.mp hd
  refine .trans (.of_le (.of_forall (Real.exp_pos _).le) ?_) (.const (Real.exp (B * T)))
  filter_upwards [hr, hk, ha, hB, hT] with i hr hk ha hB hT
  have hkb := (le_abs_self _).trans hB
  exact Real.exp_le_exp.mpr (mul_le_mul ((ha r hr).trans hkb) hT (abs_nonneg _) (hk.trans hkb))

omit [CompleteSpace E] in
private theorem Leg.track_eq (h : Leg b D v s x t) (u : Hy I) :
    Ev (pathTrack (basePoint, γ₀) u = node(pathTime s t u)) := by
  filter_upwards [h.good, h.lives] with i hg hl
  rw [pathTrack_apply, hg.flowPath_apply hl]

omit [CompleteSpace E] in
private theorem Leg.bound_U (h : Leg b D v s x t) :
    ∃ H : Hy ℝ, H ≲[b] 1 ∧ Ev (0 ≤ H) ∧
      Ev (∀ r ∈ uIcc s t, ∀ u ∈ uIcc r t, ‖(P).stateDeriv r ((P).flow s x r) u‖ ≤ H) := by
  obtain ⟨H, hh, hp, hb⟩ := b.uniform
    (fun p : ℝ × ℝ => p.1 ∈ uIcc s t ∧ p.2 ∈ uIcc p.1 t)
    (fun p => ‖(P).stateDeriv p.1 ((P).flow s x p.1) p.2‖) (fun _ => 1)
    fun _ ht => h.transport _ _ ht.left ht.right
  simp only [abs_one, mul_one] at hb
  exact ⟨H, b.bound_one.mpr hh, hp.mono (fun hi => hi.le),
    hb.mono fun hi r hr u hu => (le_abs_self _).trans (hi (r, u) ⟨hr, hu⟩)⟩

private theorem Leg.seed (h : Leg b D v s x t) {k : Hy ℕ} (hk : Ev (1 ≤ k)) (hp : b.PowClosed k)
    (hj : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → ZoomAt b k R v node(u)) :
    Track b k R D v (basePoint, γ₀) ∧
    Ev (pathResidual v (basePoint, γ₀) = 0) ∧
    ‖γ₀ 1 - x‖ ≲[b] 1 ∧
    UnitOn b (fderiv ℝ (pathResidual v) (basePoint, γ₀) ∘L .inr ℝ Data Path) := by
  obtain ⟨K, hK, hKp, hv, ha⟩ := graph_bound (fun u hu => (hj u hu).jet_one hk)
  have hd : ‖t - s‖ ≲[b] 1 := h.duration.abs
  have ht : Track b k R D v (basePoint, γ₀) := by
    refine ⟨hp, hd, fun u => ⟨?_, (hj _ (.of_forall (pathTime_mem ..))).congr_point
      ((h.track_eq u).mono Eq.symm)⟩⟩
    filter_upwards [h.good, h.lives] with i hg hl
    exact hg.flowPath_mem hl u
  have hr : Ev (pathResidual v (basePoint, γ₀) = 0) := by
    filter_upwards [h.good, h.lives, hv] with i hg hl hv
    exact hg.pathResidual_flowPath hl (fun y hy => (hv y hy).continuousAt)
  have ho := ht.offset_bd hr
  refine ⟨ht, hr, major (.of_forall ((offset (basePoint, γ₀)).norm_coe_le_norm 1)) ho, ?_⟩
  obtain ⟨H, hH, hHp, hb⟩ := h.bound_U
  let L : Hy (Path →L[ℝ] Path) :=
    fderiv ℝ (pathResidual v) (basePoint, γ₀) ∘L .inr ℝ Data Path
  have he : Ev (L.IsInvertible ∧ ‖L.inverse‖ ≤ H * (‖t - s‖ * K) + 1) := by
    filter_upwards [h.good, h.lives, hv, hHp, hKp, ha, hb, (ht.jet ho).cd, hk]
      with i hg hl hv hH hK ha hb hc hk
    exact inverse_est hg hl hv hH hK ha hb
      (hc.differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hk))
  exact ⟨he.left, major he.right ((hH.mul_left (hd.mul_left hK)).add .rfl)⟩

/-- Joint endpoint jet estimate on a zoom scale. -/
theorem Leg.zoom (h : Leg b D v s x t) {k : Hy ℕ} (hk : Ev (1 ≤ k)) (hp : b.PowClosed k)
    (hj : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) →
      ZoomAt b k R v (u, (ode D v).flow s x u)) :
    ZoomAt b k R (fun p => (ode D v).flowMap p - x) (s, x, t) := by
  obtain ⟨ht, hr, hb, hi⟩ := h.seed hk hp hj
  exact (ht.endpoint hk h.good hr hi hb).2.2

/-- Joint endpoint jet estimate. -/
theorem Leg.jet_hyper (h : Leg b D v s x t) {k : Hy ℕ} (hk : Ev (1 ≤ k)) (hp : b.PowClosed k)
    (hj : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) →
      JetAt b k 1 v (u, (ode D v).flow s x u)) :
    JetAt b k 1 (fun p => (ode D v).flowMap p - x) (s, x, t) :=
  ZoomAt.one_iff.mp (h.zoom hk hp fun u hu => .of_jet (hj u hu))

/-! ### Stability under perturbation -/

section

variable {F : Type} [NormedAddCommGroup F]

private theorem small_self (y : Hy F) : ‖y - y‖ ≺[b] 1 := by
  simp only [sub_self, norm_zero]
  exact fun h => ev_const.mp (h.nz (ev_const.mpr one_ne_zero)) rfl

omit [CompleteSpace E] in
private theorem clm_shift [NormedSpace ℝ F] (L : E →L[ℝ] F) {z z' : Hy E}
    (hd : ‖z' - z‖ ≲[b] 1) (h : ‖L z‖ ≲[b] 1) : ‖L z'‖ ≲[b] 1 := by
  have h' := app (L := L) (.const _) hd
  refine major (.of_forall ?_) (h'.add h)
  intro
  rw [map_sub]
  exact norm_le_norm_sub_add _ _

end

/-- At a perturbed point: life, endpoint stability and joint jet bound. -/
theorem Leg.perturb_hyper (h : Leg b D v s x t) {k : Hy ℕ} (hk : Ev (2 ≤ k)) (hp : b.PowClosed k)
    (hj : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → ∀ y : Hy (ℝ × E),
      ‖y - (u, (ode D v).flow s x u)‖ ≺[b] 1 → Ev (y ∈ D) ∧ JetAt b k 1 v y)
    {q : Hy (ℝ × E × ℝ)} (hq : ‖q - (s, x, t)‖ ≺[b] 1) :
    Ev (q ∈ (ode D v).flowSet) ∧
    ‖(ode D v).flowMap q - (ode D v).flow s x t‖ ≲[b] ‖q - (s, x, t)‖ ∧
    JetAt b k 1 (fun p => (ode D v).flowMap p - x) q := by
  have hk' : Ev (1 ≤ k) := hk.mono fun h => h.trans' (by decide)
  obtain ⟨ht, hr, hb, hi⟩ := h.seed (R := 1) hk' hp
    (fun u hu => .of_jet (hj u hu _ (small_self _)).2)
  have halo (z : Hy Pair) (hz : ‖z - (basePoint, γ₀)‖ ≺[b] 1) : Track b k 1 D v z := by
    refine ⟨hp, clm_shift _ hz.bound ht.span,
      fun u => And.imp_right ZoomAt.of_jet
        (hj (pathTime s t u) (.of_forall (pathTime_mem ..)) _ ?_)⟩
    refine strict_cut (major ?_ (app (L := pathTrack) (.const _) .rfl)) hz
    filter_upwards [h.track_eq u] with i hi
    rw [← hi, map_sub]
    exact ContinuousMap.norm_coe_le_norm (pathTrack z - pathTrack (basePoint, γ₀)) u
  have jet (z : Hy Pair) (hz : ‖z - (basePoint, γ₀)‖ ≺[b] 1) :
      JetAt b 2 1 (pathResidual v) z :=
    ZoomAt.one_iff.mp (((halo z hz).jet (clm_shift _ hz.bound (ht.offset_bd hr))).of_le hk)
  obtain ⟨γ, hr', hc, hi'⟩ := hi.move_root jet hr hq
  have ht' := halo (q, γ) (strict_cut (pair .rfl hc) hq)
  have hc' : ‖γ 1 - γ₀ 1‖ ≲[b] ‖q - basePoint‖ :=
    major (.of_forall ((γ - γ₀).norm_coe_le_norm 1)) hc
  have hb' : ‖γ 1 - x‖ ≲[b] 1 :=
    major (.of_forall (norm_sub_le_norm_sub_add_norm_sub _ _ _))
      ((hc'.trans hq.bound).add hb)
  obtain ⟨hl, he, hj'⟩ := ht'.endpoint hk' h.good hr' hi' hb'
  refine ⟨hl, .trans (.of_ev_eq ?_) hc', ZoomAt.one_iff.mp hj'⟩
  filter_upwards [h.good, h.lives, he] with i hg hl he
  rw [← hg.flowPath_one hl, he]

/-! ### All standard orders -/

theorem Leg.jet (h : Leg b D v s x t) {k : ℕ} (hk : 1 ≤ k)
    (hj : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) →
      JetAt b k 1 v (u, (ode D v).flow s x u)) :
    JetAt b k 1 (fun p => (ode D v).flowMap p - x) (s, x, t) :=
  h.jet_hyper (ev_const.mpr hk) (.const _) hj

theorem Leg.perturb (h : Leg b D v s x t) {k : ℕ} (hk : 2 ≤ k)
    (hj : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → ∀ y : Hy (ℝ × E),
      ‖y - (u, (ode D v).flow s x u)‖ ≺[b] 1 → Ev (y ∈ D) ∧ JetAt b k 1 v y)
    {q : Hy (ℝ × E × ℝ)} (hq : ‖q - (s, x, t)‖ ≺[b] 1) :
    Ev (q ∈ (ode D v).flowSet) ∧
    ‖(ode D v).flowMap q - (ode D v).flow s x t‖ ≲[b] ‖q - (s, x, t)‖ ∧
    JetAt b k 1 (fun p => (ode D v).flowMap p - x) q :=
  h.perturb_hyper (ev_const.mpr hk) (.const _) hj hq

theorem Leg.jet_all (h : Leg b D v s x t)
    (hj : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) →
      AllJetAt b 1 v (u, (ode D v).flow s x u)) :
    AllJetAt b 1 (fun p => (ode D v).flowMap p - x) (s, x, t) := by
  intro k
  exact (h.jet (le_max_left 1 k) (fun u hu => hj u hu _)).of_le
    (ev_const.mpr (le_max_right ..))

theorem Leg.perturb_all (h : Leg b D v s x t)
    (hj : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → ∀ y : Hy (ℝ × E),
      ‖y - (u, (ode D v).flow s x u)‖ ≺[b] 1 → Ev (y ∈ D) ∧ AllJetAt b 1 v y)
    {q : Hy (ℝ × E × ℝ)} (hq : ‖q - (s, x, t)‖ ≺[b] 1) :
    Ev (q ∈ (ode D v).flowSet) ∧
    ‖(ode D v).flowMap q - (ode D v).flow s x t‖ ≲[b] ‖q - (s, x, t)‖ ∧
    AllJetAt b 1 (fun p => (ode D v).flowMap p - x) q := by
  have aux (k : ℕ) := h.perturb (le_max_left 2 k)
    (fun u hu y hy => ⟨(hj u hu y hy).1, (hj u hu y hy).2 _⟩) hq
  exact ⟨(aux 0).1, (aux 0).2.1,
    fun k => (aux k).2.2.of_le (ev_const.mpr (le_max_right ..))⟩

end Move

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
