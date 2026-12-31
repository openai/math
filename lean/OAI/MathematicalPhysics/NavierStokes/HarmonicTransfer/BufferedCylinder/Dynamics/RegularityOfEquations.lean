module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.Trace
public import OAI.Analysis.AsymptoticField.ConormalBounds.Extras

import OAI.Analysis.AsymptoticField.Stress.Direction


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Dynamics
open Analysis.AsymptoticField Set Voxel Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

/-!
## Regularity of induced velocity

Key step: on probes and analytic plots we have an analytic source
chart. With pairwise distances preserved, annular kernels are analytic
along the motion as well.
-/

section

variable [Params] [FarApart]

namespace Trace
variable {T : Tube} {g : 𝓡 → Frame} {A : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (h : Trace T g A)
include h

lemma det_disc {x} (hx : x ∈ T.space) :
    Disc (fun z => |(jacobianWithin univ (chart g A z) x).det|) := by
  have m := h.chart_motion
  simp only [← csqrt_sq_eq_abs]
  apply Disc.csqrt ((m.jac_disc hx).det.pow 2)
  · exact sq_pos_of_ne_zero (norm_pos_iff.mp ((m.unit d₀ hx).symm ▸ zero_lt_one))
  · intro z hz
    rw [norm_pow, norm_pow, m.unit hz hx, m.unit d₀ hx]

lemma chartChange (z) (hz : ‖z‖ < 1) : IsChange T.space (chart g A z) where
  op := T.openRep_space
  reg := h.chart_motion.reg hz
  inj := (h.change_S z hz).inj.comp (h.bij hz).injOn (h.bij hz).mapsTo
  det := fun _ hx => norm_pos_iff.mp ((h.chart_motion.unit hz hx).symm ▸ zero_lt_one)

lemma kernel : NearlyInternal.KernelChart T.space (chart g A) (fun z => (g z).raw.ω) where
  change := h.chartChange
  cover z hz := by
    obtain ⟨_, q⟩ := h.good hz
    have sub := (g z).tube.support_subset
    have k := (g z).tube.kSet_support.image (q.reg_S.ni.mono sub)
    refine (h.chartChange z hz).cover k ?_ (q.src.trans (image_mono inter_subset_left))
    rw [chart, image_comp, (h.bij hz).image_eq, ← h.space hz]
    exact image_mono sub
  reg z hz := by obtain ⟨_, q⟩ := h.good hz; exact q.regular_ω
  pull _ hx := (h.raw hx).fst
  det _ hx := h.det_disc hx

/-- Evaluation point fixed outside the charted core. -/
lemma far [NearlyInternal.ColKernelTheory] {y} (hy : 1 < ‖y‖) :
    Disc (fun z => (g z).raw.b y) := by
  refine h.kernel.disc_cBs (x := fun _ => y) ?_ []
  exact fun _ hx _ => ⟨(Disc.const y).sub (h.S hx), fun z hz => by
    trop [h.norm_chart hz hx, h.norm_chart d₀ hx, hy]⟩

end Trace

namespace Live
variable {T : Tube} {g : 𝓡 → Frame} {A : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (h : Live T g A)
include h

lemma kernel_pair {x} (hx : x ∈ T.space) :
    NearlyInternal.KernelPair T.space (chart g A) (fun z => (g z).raw.ω) (fun z => chart g A z x) :=
  fun _ hy _ => ⟨(h.S hx).sub (h.S hy), fun _ hz => (h.chart_eq hz hx hy).le⟩

variable [NearlyInternal.ColKernelTheory] {c : 𝓡}

/-- Pull both the source and evaluation point through the same chart for
analyticity of velocity on the moving core. -/
lemma induced : Along T.space A (fun z => V (g z)) :=
  fun _ hx => h.kernel.disc_cBs (h.kernel_pair hx) []

lemma pot (p : 0 < c) : Along T.space A (fun z => pullPot c (g z)) :=
  fun _ hx => (h.J hx).transpose.mulVec (h.kernel.disc_vHi
    (h.kernel_pair hx) (.const c) (fun _ _ => p) (fun _ _ => le_rfl) [])

end Live

variable [NearlyInternal.ColKernelTheory]

lemma sound_V : Sound V (dn 2) where
  bound h _ _ := h.crude _
  plot p := p.live.induced
  ni p := by
    have n := NearlyInternal.niOn_cBs p.raw.fst (by
      refine ⟨1, ?_⟩
      intro i hi
      obtain ⟨_, q⟩ := p.good hi
      exact q.src_zero)
    exact n.comp (NearlyInternalOn.id.fst.prod p.S) fun _ hx => ⟨hx.1, trivial⟩

lemma sound_U : Sound Frame.U (dn 3) := (sound_inv.mulVec sound_V).mono (by trop [])

/-- Axis restriction. -/
def axisU (f : Frame) (x : AsymptoticVector3) := f.U (foot x)

/-- Horizontal recentering rate as 3-vector. -/
def centerV (f : Frame) (x : AsymptoticVector3) := inj2 (f.drift x)

lemma sound_axis : Sound axisU (dn 3) := sound_U.axis

lemma sound_drift : Sound Frame.drift (dn 3) := sound_axis.project hor norm_hor_le

lemma sound_center : Sound centerV (dn 3) :=
  sound_drift.project inj2 (fun v => (norm_inj2 v).le)

lemma sound_u : Sound Frame.u (dn 3) :=
  (sound_U.sub sound_center).mono (max_le le_rfl le_rfl)

namespace FG
variable {f : Frame} {s} (h : FG f s) {x : AsymptoticVector3}
include h

/-- Re-centering velocity is flat horizontally. -/
lemma plane_center : Plane f.tube (joint f centerV) where
  reg := (sound_center.strong h).reg
  tame := sound_center.tame h
  flat _ _ _ := rfl

lemma reg_u : RegularOn f.u f.tube.space := (sound_u.strong h).slice

lemma div_center (hx : x ∈ f.tube.space) : cdiv univ (centerV f) x = 0 := by
  have e (i : Fin 3) (n : i ≠ 2) : dirDerivWithin univ (asymptoticUnitVec i) (centerV f) x = 0 := by
    have d := h.plane_center.dirDerivWithin_factor h.phase hx (asymptoticUnitVec i)
      (asymptoticUnitVec 2) (by simp [asymptoticUnitVec])
    rw [show asymptoticUnitVec i 2 = 0 by simp [asymptoticUnitVec, n.symm], zero_smul] at d
    exact d
  have d : dirDerivWithin univ (asymptoticUnitVec 2) (centerV f) x 2 = 0 := by
    rw [← ((sound_center.strong h).here hx).cdr.dirDerivWithin_apply]
    exact dirDerivWithin_const ..
  rw [cdiv, Fin.sum_univ_three, d, e 0 (by decide), e 1 (by decide)]
  simp

lemma div_u (hx : x ∈ f.tube.space) : cdiv univ f.u x = 0 := by
  change cdiv univ (fun y => f.U y - centerV f y) x = _
  rw [((sound_U.strong h).here hx).cdiv_sub ((sound_center.strong h).here hx),
    h.div_U hx, h.div_center hx, sub_zero]

variable {c : 𝓡}

private lemma hi_joint (p : 0 < c) :
    RegularOn (joint f (fun g x => potential c g (g.S x))) f.tube.dom := by
  have o := f.tube.isOpen_dom
  refine RegularOn.pi fun i => ?_
  let q := joint f (fun g => g.raw.ω)
  let F (z : Pair × AsymptoticVector3) := q (z.1.1, z.2) i
  have r : RegularOn F (f.tube.dom ×ˢ univ) :=
    (h.rf.raw.fst.apply i).comp (RegularOn.id.fst.fst.prod RegularOn.id.snd)
      fun _ hz => ⟨hz.1.1, trivial⟩
  have b : UniformSupportOn F f.tube.dom :=
    ⟨1, fun z hz y hy => congrFun ((h.vary hz.1).src_zero y hy) i⟩
  have a := NearlyInternal.cNewton_op.regularOn_open o r b
  have l := NearlyInternal.regularOn_cds_cLo (StarLocal.of_isOpen o) o.uniqueDiffOn
    (RegularOn.const c) (fun _ _ => p) r b h.rf.S []
  exact (a.comp (RegularOn.id.prod h.rf.S) (fun _ hz => ⟨hz, trivial⟩)).sub l

lemma strong_pot (p : 0 < c) : Strong f (pullPot c) where
  phase := h.phase
  reg := h.rf.J.transpose.mulVec (h.hi_joint p)
  tame := by
    rintro P ⟨δ, x⟩ ⟨hδ, hx⟩
    exact (h.live P hδ).pot p hx

/-- Regularity of the high velocity piece by differentiating its potential. -/
lemma strong_hi (p : 0 < c) : Strong f (Uhi c) := by
  let G := joint f (fun g => ccurl univ (pullPot c g))
  have e : EqOn (joint f (Uhi c)) G f.tube.dom :=
    fun _ hx => ((h.vary hx.1).curl_pullPot p hx.2).symm
  have k := h.strong_pot p
  have r : RegularOn G f.tube.dom := RegularOn.pi fun i => by
    simp only [joint, ccurl_apply]
    exact ((k.reg.sliceCds_right_open f.tube.isOpen_dom [asymptoticUnitVec (i+1)]).apply (i+2)).sub
      ((k.reg.sliceCds_right_open f.tube.isOpen_dom [asymptoticUnitVec (i+2)]).apply (i+1))
  have t : f.tube.Tame G := fun P x hx => Disc.pi fun i => by
    simp only [joint, ccurl_apply]
    exact ((tame_dirDerivWithin h.r k.reg k.tame (asymptoticUnitVec (i+1)) P x hx).apply (i+2)).sub
      ((tame_dirDerivWithin h.r k.reg k.tame (asymptoticUnitVec (i+2)) P x hx).apply (i+1))
  exact ⟨h.phase, r.congr e,
    fun P x hx => (t P x hx).congr fun _ hz => (e (act_mem h.r P hz hx)).symm⟩

end FG

end

/-!
## Tension term

Product-form trick for regularity, avoiding a chosen analytic extension
of the direction of a vector at zeros.
-/

section

abbrev un (f : Frame) := Raw.dir ∘ f.payload.W

/-- Weighted unit direction. -/
def bud (f : Frame) (x : AsymptoticVector3) := f.a x • un f x

/-- On a disc where `a` is nontrivial, W-size saturation holds somewhere,
hence also at the center. Thus normalizing W is analytic. -/
private lemma bud_disc {a : 𝓡 → 𝓡} {v : 𝓡 → AsymptoticVector3} (da : Disc a) (dv : Disc v) {B : ℝ}
    (b : 0 < B)
    (hv : ∀ z, ‖z‖ < 1 → ‖v z‖ ≤ B ∧ (a z ≠ 0 → ‖v z‖ = B)) :
    Disc (fun z => a z • Raw.dir (v z)) := by
  by_cases e : ∀ z, ‖z‖ < 1 → a z = 0
  · exact (Disc.const 0).congr fun z hz => by rw [e z hz, zero_smul]
  push Not at e
  obtain ⟨z, hz, n⟩ := e
  have l := (dv.bdisc (fun y hy => (hv y hy).1)).norm_sub_le hz d₀
  have eq : ‖v 0‖ = B := by trop [l, hz, b, (hv z hz).2 n]
  exact da.smul (Raw.dir_disc dv (norm_pos_iff.mp (eq.symm ▸ b))
    fun y hy => (hv y hy).1.trans_eq eq.symm)

variable [Params] [FarApart] {f : Frame} {s : Straight} {x : AsymptoticVector3}

namespace FG
variable (h : FG f s)
include h

lemma guard_size (hx : x ∈ f.tube.space) :
    ‖f.payload.W x‖ ≤ floorR x / f.width x ∧
    (f.a x ≠ 0 → ‖f.payload.W x‖ = floorR x / f.width x) := by
  by_cases m : x ∈ f.tube.marked
  · have e : floorR x = f.tube.radius x := by
      rw [floorR, m.2.2]
      exact max_eq_left (le_trans (by trop []) (h.r.ell_lb hx.1))
    rw [e]
    exact ⟨h.payload_W hx, fun n => h.payload_W_eq hx (h.guard hx n)⟩
  obtain ⟨_, k, n⟩ := h.null hx m
  refine ⟨?_, fun ne => (ne n).elim⟩
  change ‖f.J x *ᵥ f.m x‖ ≤ _
  rw [k, Matrix.mulVec_zero, norm_zero]
  exact div_nonneg (le_max_of_le_left (norm_nonneg _)) (h.width_pos hx).le

lemma guard_nonzero (hx : x ∈ f.tube.space) (n : f.a x ≠ 0) : f.payload.W x ≠ 0 := by
  apply norm_pos_iff.mp
  rw [h.payload_W_eq hx (h.guard hx n)]
  exact div_pos (h.r.radius_pos hx) (h.width_pos hx)

lemma at_un (hx : x ∈ f.tube.space) (n : f.a x ≠ 0) : RegularAt (un f) x :=
  (Raw.reg_dir (h.guard_nonzero hx n)).comp
    (h.reg_payload.snd.fst.regAt (f.tube.isOpen_space.mem_nhds hx))

lemma force_eq (hx : x ∈ f.tube.space) :
    f.force x = (f.J x)ᵀ *ᵥ f.raw.force (f.S x) := by
  rw [Frame.force, Raw.force, h.raw_a hx, h.raw_W hx]
  by_cases n : f.a x = 0
  · simp [n]
  let g := Raw.dir ∘ f.raw.W
  have ne : f.raw.W (f.S x) ≠ 0 := by rw [h.raw_W hx]; exact h.guard_nonzero hx n
  have r : RegularAt g (f.S x) := (Raw.reg_dir ne).comp (h.regular_W.regAt univ_mem)
  have ev : (fun y => Raw.dir (f.payload.W y)) =ᶠ[𝓝 x] (fun y => g (f.S y)) :=
    Eventually.mono (f.tube.isOpen_space.mem_nhds hx) fun _ hy =>
      congrArg Raw.dir (h.raw_W hy).symm
  rw [dirDerivWithin_congr_near ev, r.cdr.dirDerivWithin_after (h.at_S hx).cdr,
    ← jacobianWithin_mulVec _ _ _ (f.m x)]
  rfl

/-- Pull the multiplier inside the derivative to maintain regularity through zeros. -/
lemma force_expr (hx : x ∈ f.tube.space) :
    f.force x = (f.J x)ᵀ *ᵥ
      (f.a x • dirDerivWithin univ (f.m x)
        (bud f) x - dirDerivWithin univ (f.m x) f.a x • bud f x) := by
  rw [Frame.force, bud]
  by_cases n : f.a x = 0
  · simp [n]
  have e := (h.field_a.here hx).cdr.dirDerivWithin_smul (h.at_un hx n).cdr (f.m x)
  rw [show bud f = fun y => f.a y • un f y from rfl, e,
    smul_add, smul_comm (dirDerivWithin univ (f.m x) f.a x) (f.a x)]
  rw [add_sub_cancel_left, smul_smul, pow_two]
  rfl

end FG

lemma sound_bud : Sound bud (dn 1e-22) where
  bound h _ hx := (norm_smul ..).trans_le ((mul_le_of_le_one_right
    (norm_nonneg _) (Raw.norm_dir_le_one _)).trans (h.a_le hx))
  plot {T g A} p x hx := by
    have h := p.live
    obtain ⟨_, q₀⟩ := h.good d₀
    refine bud_disc (v := fun z => (g z).payload.W (A z x)) (h.a hx)
      (h.payload hx).snd.fst (div_pos (show 0 < floorR x by trop [])
        (q₀.width_pos (h.here d₀ hx))) ?_
    intro z hz
    obtain ⟨_, q⟩ := h.good hz
    rw [← h.width hz hx, ← h.floor hz hx]
    exact q.guard_size (h.here hz hx)
  ni {I _ _ _ g _} p := by
    let a := each g Frame.a
    let v (x : I × AsymptoticVector3) := (g x.1).payload.W x.2
    change NearlyInternalOn (fun x => a x • (clen (v x))⁻¹ • v x) _
    rw [show (fun x => a x • (clen (v x))⁻¹ • v x) =
        (fun x => (clen (v x))⁻¹ • a x • v x) from funext fun _ => smul_comm ..]
    have nv := p.payload.snd.fst
    refine NearlyInternalOn.inv_smul_masked (p.a.smul nv) nv.clen
      (show 0 < dscale (-500) from cpowN_pos _) ?_
    intro x hx ne
    refine ⟨clen_nonneg _, ?_⟩
    obtain ⟨_, q⟩ := p.good hx.1
    have hy := p.mem hx.1 hx.2
    have n : a x ≠ 0 := left_ne_zero_of_smul ne
    change _ < ‖clen ((g x.1).payload.W x.2)‖
    rw [norm_clen, q.payload_W_eq hy (q.guard hy n)]
    trop [q.stats hy, levels q.r hy]

lemma sound_force : Sound Frame.force (dn 303) :=
  ((sound_J.transpose.mulVec ((sound_a.smul (sound_bud.diff sound_m)).sub
    ((sound_a.diff sound_m).smul sound_bud))).congr (fun h _ => h.force_expr)).mono
    (by trop [])

end

/-!
## Regularity of dynamics
-/

section

def tension (f : Frame) (x : AsymptoticVector3) := f.stage.stress • f.force x
def flux (f : Frame) (x : AsymptoticVector3) := f.u x ⨯₃ f.w x + tension f x
def weave (f : Frame) (x : AsymptoticVector3) := f.u x ⨯₃ f.m x

variable [Params] [FarApart]

lemma sound_tension : Sound tension (dn (-90000)) :=
  (Sound.stress.smul sound_force).mono (by trop [])

variable [NearlyInternal.ColKernelTheory]

lemma sound_flux : Sound flux (dn 4) :=
  ((sound_u.cross sound_w).add sound_tension).mono (by trop [])

lemma sound_weave : Sound weave (dn 4) :=
  (sound_u.cross sound_m).mono (by trop [])

lemma sound_rhs : Sound Frame.rhs (dn 305) :=
  ((sound_drift.prod (sound_label.diff sound_u).neg).prod
    (sound_flux.curl.prod (sound_weave.curl.prod (sound_a.diff sound_u).neg))).mono
    (by trop [])

lemma plot_rhs_aux {T₀ : Tube} {T : 𝓡 → Tube} {s : 𝓡 → Straight} {X σ}
    (e : ∀ z, ‖z‖ < 1 → (T z).R = T₀.R)
    (h : ∀ z, ‖z‖ < 1 → State.Good (T z) (s z) (X z))
    (g : ∀ z, ‖z‖ < 1 → (σ z).Good (T z))
    (p : Sig.Plot T₀.dom X) (q : Stage.Plot T₀ σ) :
    Sig.Plot T₀.dom (fun z => rhs (T z) (σ z) (X z)) := by
  rintro ⟨δ, x⟩ ⟨hd, hx⟩
  let G : 𝓡 → Frame := fun z => ⟨T z, σ z, X z, δ⟩
  have t : Frame.Plot T₀ G := {
    radius := fun hz => e _ hz
    good := fun hz => ⟨_, h _ hz, g _ hz, hd⟩
    state := fun {y} hy => p (δ, y) ⟨hd, hy⟩
    pos := fun {y} hy => q.pos (x := (δ, y)) ⟨hd, hy⟩ }
  have k : Live T₀ G (fun _ => id) := {
    toTrace := trace_plot t
    iso := fun _ _ _ => rfl
    floor := fun _ _ => rfl
    pair := fun hz => q.pair hz hd }
  exact sound_rhs.plot (.fixed k q.stress) hx

lemma ni_rhs_aux {T s} {I : Type} {I₀ : ℕ → Type} [Model I I₀] {k : Set I}
    {X : I → State} {σ}
    (h : ∀ i ∈ k, State.Good T s (X i)) (g : ∀ i ∈ k, (σ i).Good T)
    (n : NearlyInternalOn (fun x => X x.1 x.2) (k ×ˢ T.dom)) (a : Stage.Family T σ k) :
    NearlyInternalOn (fun x => rhs T (σ x.1) (X x.1) x.2) (k ×ˢ T.dom) := by
  let G : I × 𝓡 → Frame := fun i => ⟨T, σ i.1, X i.1, i.2⟩
  let L := (k ×ˢ phases) ×ˢ T.space
  let b : (I × 𝓡) × AsymptoticVector3 → I × Pair := fun x => (x.1.1, x.1.2, x.2)
  have nb : NearlyInternalOn b L := NearlyInternalOn.id.fst.fst.prod
    (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd)
  have m : MapsTo b L (k ×ˢ T.dom) := fun _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩
  have q : Fleet T G (k ×ˢ phases) := {
    radius := fun _ => rfl
    good := fun hi => ⟨s, h _ hi.1, g _ hi.1, hi.2⟩
    state := n.comp nb m
    pos := a.pos.comp nb m
    stress := a.stress.comp NearlyInternalOn.id.fst fun _ hi => hi.1 }
  -- Keep the field operation abstract over reassociation to avoid
  -- an expensive definitional equality check for concrete `rhs`.
  have bridge {Q : Frame → AsymptoticVector3 → Voxel} {B} (w : Sound Q B) :
      NearlyInternalOn (fun x => Q ⟨T, σ x.1, X x.1, x.2.1⟩ x.2.2) (k ×ˢ T.dom) :=
    (w.ni q).comp
      ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst).prod NearlyInternalOn.id.snd.snd)
      fun _ hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
  exact bridge sound_rhs

section
omit [FarApart] [NearlyInternal.ColKernelTheory]

variable {T : Tube} {s : Straight} {X : State}

lemma admissible_smul (h : Admissible T s X) (c : 𝓡) : Admissible T s (c • X) where
  reg := (RegularOn.const c).smul h.reg
  tame P x hx := (Disc.const c).smul (h.tame P x hx)
  axis hd hx hy e := by
    simp only [Pi.smul_apply, ContinuousLinearMap.map_smul, h.axis hd hx hy e]
  support hx n := by rw [Pi.smul_apply, Prod.smul_snd, h.support hx n, smul_zero]
  guard hx n := h.guard hx fun e => n (by
    rw [Pi.smul_apply, ContinuousLinearMap.map_smul, e, smul_zero])
  div_vort hd hx := by simp only [Pi.smul_apply, ContinuousLinearMap.map_smul,
    cdiv_smul_post, h.div_vort hd hx, smul_zero]
  div_tangent hd hx := by simp only [Pi.smul_apply, ContinuousLinearMap.map_smul,
    cdiv_smul_post, h.div_tangent hd hx, smul_zero]

end

namespace FG
variable {f : Frame} {s} (h : FG f s) {x : AsymptoticVector3}
include h

section
omit [NearlyInternal.ColKernelTheory] [FarApart]

lemma flux_zero (hx : x ∈ f.tube.space) (n : x ∉ f.tube.marked) : flux f x = 0 := by
  obtain ⟨a, _, b⟩ := h.null hx n
  simp [flux, a, tension, Frame.force, b]

lemma rhs_support (hx : x ∈ f.tube.space) (n : x ∉ f.tube.marked) :
    (f.rhs x).2 = 0 := by
  have ev := Eventually.and (f.tube.isOpen_space.mem_nhds hx)
    (h.r.isClosed_marked.isOpen_compl.mem_nhds n)
  have a : flux f =ᶠ[𝓝 x] fun _ => 0 := ev.mono fun _ hy => h.flux_zero hy.1 hy.2
  have b : weave f =ᶠ[𝓝 x] fun _ => 0 := ev.mono fun y hy => by
    simp [weave, (h.null hy.1 hy.2).2.1]
  have c : f.a =ᶠ[𝓝 x] fun _ => 0 := ev.mono fun _ hy => (h.null hy.1 hy.2).2.2
  change (ccurl univ (flux f) x, ccurl univ (weave f) x, -dirDerivWithin univ _ f.a x) = _
  rw [ccurl_congr a, ccurl_congr b, dirDerivWithin_congr_near c]
  simp [dirDerivWithin_const]

lemma rhs_guard (hx : x ∈ f.tube.space) (n : weight (f.rhs x) ≠ 0) : s.g x = 1 := by
  by_contra e
  have r := (h.straight.g.reg.regAt (x := x) univ_mem).diff.continuousAt
  have ev : f.a =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [f.tube.isOpen_space.mem_nhds hx,
      r.eventually (eventually_ne_nhds e)] with y hy ey
    exact not_ne_iff.mp (mt (h.guard hy) ey)
  apply n
  change -dirDerivWithin univ (f.u x) f.a x = 0
  rw [dirDerivWithin_congr_near ev, dirDerivWithin_const, neg_zero]

end

/-- Preservation of the linear constraints. -/
lemma rhs_admissible : Admissible f.tube s (joint f Frame.rhs) where
  reg := (sound_rhs.strong h).reg
  tame := sound_rhs.tame h
  axis {δ x y} _ _ _ e := by
    change (rephase f δ).drift x = (rephase f δ).drift y
    rw [Frame.drift, Frame.drift, e]
  support hx := (h.vary hx.1).rhs_support hx.2
  guard hx := (h.vary hx.1).rhs_guard hx.2
  div_vort hd hx := ((sound_flux.strong (h.vary hd)).here hx).cdiv_ccurl
  div_tangent hd hx := ((sound_weave.strong (h.vary hd)).here hx).cdiv_ccurl

end FG

end

end HarmonicTransfer.BufferedCylinder.Dynamics

end

end OAI.MathematicalPhysics.NavierStokes
