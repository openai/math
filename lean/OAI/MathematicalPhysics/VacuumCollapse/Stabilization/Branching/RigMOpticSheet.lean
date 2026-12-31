module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticCarton
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.OpticTests
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Transferring the two phases

At a vertex we use a local frame model for the metric and a phase obtained
from the flat pulse in that frame. We transfer its eikonal error estimate
through boosts. This is used to compare momenta along rays.

`Sheet` packages the frame chart. In the strong application it is affine.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Rig.Optic
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar SmoothBranching.Rig.Zoom Branching.Ultra SmoothBranching.Ultra _root_.Filter _root_.Set Topology SmoothBranching.EAlg _root_.Matrix
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Eikonal equation as Hamilton-Jacobi -/

def symp (G : Mat 4 4) (w : V 4) : ℝ := w 0 + ham G (sp w)

def divisor (G : Mat 4 4) (w : V 4) : ℝ :=
  (G⁻¹ *ᵥ (w + wav G (sp w))) 0

def waveSet : Set (Mat 4 4 × V 4) := {x | Sliced x.1 ∧ Wav x.1 x.2}

section
variable {G : Mat 4 4} {w : V 4}

lemma split_bil (hg : Sliced G) (hw : sp w ≠ 0) :
    bil G⁻¹ w w = symp G w * divisor G w := by
  have h : w - wav G (sp w) = Pi.single 0 (symp G w) := by
    nth_rw 1 [← tx_sp w]
    rw [wav, ←tx_sub, sub_self, sub_neg_eq_add, tx_single_zero]
    rfl
  calc
    _ = bil G⁻¹ (w - wav G (sp w)) (w + wav G (sp w)) := by
      rw [bil_sub_left, bil_add_right, bil_add_right,
          (wav_spec hg hw).null, hg.isSymm.inv.bil_comm (wav G _)]
      abel
    _ = _ := by rw [h,bil,single_dotProduct]; rfl

lemma divisor_neg (hg : Sliced G) (hw : Wav G w) : divisor G w < 0 := by
  rw [divisor, ←hw.eq hg, mulVec_add, Pi.add_apply]
  exact add_neg hw.neg hw.neg

lemma divisor_cd (hg : Sliced G) (hw : Wav G w) :
    ContDiffAt ℝ ∞ (Function.uncurry divisor) (G,w) := by
  unfold Function.uncurry divisor
  exact contDiffAt_pi.mp ((contDiffAt_fst.matrix_inv hg.det_ne).matrix_mulVec
    (contDiffAt_snd.add (WaveFrame.cd_wave contDiffAt_fst contDiffAt_snd.sp hg (hw.sp_ne hg)))) 0

lemma symp_near {x} (hx : x ∈ waveSet) :
    ∀ᶠ t in 𝓝 x, t.1.IsSymm →
      symp t.1 t.2 = bil t.1⁻¹ t.2 t.2 * (divisor t.1 t.2)⁻¹ := by
  obtain ⟨G,w⟩ := x
  obtain ⟨hg,hw⟩ : Sliced G ∧ Wav G w := hx
  filter_upwards [continuousAt_fst.eventually hg.eventually_symm,
    continuousAt_snd.sp.eventually_ne (hw.sp_ne hg),
    (divisor_cd hg hw).continuousAt.eventually_ne (divisor_neg hg hw).ne]
    with t mg mw md hs
  change divisor _ _ ≠ 0 at md
  rw [split_bil (mg hs) mw, mul_inv_cancel_right₀ md]

end

variable {β : Budget} {z : Hy (V 4)} {R ε : Hy ℝ}

/-- Factoring the residual. -/
lemma symp_jet {g : Hy Met} {w : Hy (V 4 → V 4)} (hb : mac ≤ β)
    (hg : AllJetAt β 1 g z) (hw : AllJetAt β 1 w z)
    (hs : Ev (∀ᶠ y in 𝓝 z, (g y).IsSymm))
    (hh : Halo 2 waveSet (g z, w z))
    (hq : AllJetAt β ε (fun y => bil (g y)⁻¹ (w y) (w y)) z) :
    AllJetAt β ε (fun y => symp (g y) (w y)) z := by
  have f := hh.allJetAt (f := fun t => (divisor t.1 t.2)⁻¹) (by
    rintro ⟨_,_⟩ h
    exact (divisor_cd h.1 h.2).inv (divisor_neg h.1 h.2).ne)
  have j := hg.prodMk hw
  refine (((hq.mul ((f.mono_budget hb).after j.osc))).mono (by ugrow [])).congr ?_
  have e := hh.ev (fun _ h => eventually_eventually_nhds.mpr (symp_near h))
  filter_upwards [hs,e,(j 0).cd] with i s e cd
  exact ((cd.continuousAt.eventually e).and s).mono fun _ p => p.1 p.2

/-! ## Reading sky directions in a frame -/

def baseG (F : Mat 4 4) : Mat 4 4 := pull (eta 4) F

structure Upright (F : Mat 4 4) : Prop where
  sliced : Sliced (baseG F)
  future : 0 < F⁻¹ 0 0

def seed (n : V 3) : V 4 := tx 1 (-n)

def readout (F : Mat 4 4) (c : ℝ) (n : V 3) : V 4 :=
  c • (Fᵀ *ᵥ seed n)

lemma baseG_symm (F : Mat 4 4) : (baseG F).IsSymm := (sliced_eta _).isSymm.pull _

lemma continuous_baseG : Continuous baseG := by unfold baseG pull; fun_prop

namespace Upright

variable {F : Mat 4 4} (h : Upright F)
include h

lemma det : F.det ≠ 0 := (pull_det_ne_iff.mp h.sliced.det_ne).2

lemma near : ∀ᶠ y in 𝓝 F, Upright y := by
  filter_upwards [continuous_baseG.continuousAt.eventually h.sliced.eventually_symm,
      ((tendsto_id.matrix_inv h.det).matrix_elem 0 0).eventually (lt_mem_nhds h.future)]
    with y p q using ⟨p (baseG_symm _), q⟩

lemma frame : WaveFrame (baseG F) (eta 4) F := by
  have b : Ortho (baseG F) F⁻¹ := ⟨h.sliced, pull_pull_inv _ h.det, h.future.le⟩
  simpa [mat_inv_inv h.det] using b.waveFrame.inverse

lemma wave {c : ℝ} (hc : 0 < c) {n : V 3} (hn : rad n = 1) :
    Wav (baseG F) (readout F c n) := by
  refine (h.frame.comap (l := seed n) ?_).smul hc
  have ne : -n ≠ 0 := rad_pos_iff.mp (by rw [rad_neg,hn]; exact zero_lt_one)
  simpa [seed, WaveFrame.wav_eta, rad_neg, hn] using wav_spec (sliced_eta _) ne

lemma decode {p y : V 3} (hy : y = WaveFrame.push (baseG F) F p) :
    sp (readout F (rad y) (-dir y)) = p := by
  calc
    _ = WaveFrame.back (eta 4) F y := by
      rw [readout, ←mulVec_smul, seed, neg_neg, ←tx_smul, rad_smul_dir,
          mul_one, WaveFrame.back, WaveFrame.wav_eta]
    _ = _ := hy.symm ▸ h.frame.back_push p

end Upright

def UprightAt (F : Hy (Mat 4 4)) : Prop := Halo 2 {F | Upright F} F

lemma BasisOK.upright {G E : Hy (Mat 4 4)} (h : BasisOK G E) : UprightAt E⁻¹ := by
  unfold UprightAt
  refine (h.halo.map (f := fun x => x.2⁻¹) (t := {f | Upright f}) ?_ ?_ : Halo 2 _ _)
  · intro x a
    exact continuousAt_snd.matrix_inv (Ortho.det a)
  rintro ⟨g,e⟩ (h : Ortho g e)
  exact ⟨by unfold baseG; rw [h.pull_back]; exact h.sliced,
         by rw [mat_inv_inv h.det]; exact h.future⟩

/-- A positive macro unit. -/
def Plus (a : Hy ℝ) : Prop := Halo 2 (Ioi 0) a

namespace Plus

variable {a c : Hy ℝ}

lemma halo (h : Plus a) : Halo 2 (Ioi 0) a := h

lemma pos (h : Plus a) : Ev (0 < a) := h.halo.mem isOpen_Ioi

lemma ne (h : Plus a) : Ev (a ≠ 0) := h.pos.mono ne_of_gt

lemma size (h : Plus a) : a ≐[mac] 1 := by
  obtain ⟨_,ha,m⟩ := h.halo.extract_st
  exact ha.order_one (m.mono fun h => (mem_Ioi.mp h).ne')

lemma make (hp : Ev (0 < a)) (hs : a ≐[mac] 1) : Plus a := by
  obtain ⟨_,h⟩ := NearStd.of_bounded (k := 2) (x := a) (by ugrow [hs])
  refine h.halo_st ?_
  have w := (NearStd.const 0).le_st h (hp.mono le_of_lt)
  exact filter_all _ => lt_of_le_of_ne ¡w (¡(h.ne_real_st hs)).symm

lemma one : Plus 1 := Halo.const (mem_Ioi.mpr zero_lt_one)

lemma mul (h : Plus a) (g : Plus c) : Plus (a * c) :=
  make (by ugrow [h.pos,g.pos]) (by ugrow [h.size,g.size])

lemma div (h : Plus a) (g : Plus c) : Plus (a / c) :=
  make (by ugrow [h.pos,g.pos]) (by ugrow [h.size,g.size])

lemma inv (h : Plus a) : Plus a⁻¹ := make (by ugrow [h.pos]) (by ugrow [h.size])

lemma of_range {B : Hy ℝ} (hb : Width B) (ha : Ev (a ∈ Icc B⁻¹ B)) : Plus a :=
  make (hb.range ha).1 (hb.range ha).2

end Plus

variable {a c : Hy ℝ} {n : Hy (V 3)}

lemma sphere_halo (hn : Ev (rad n = 1)) : Halo 2 {y | rad y = 1} n :=
  (Solid.of_sphere hn).halo.of_closed (isClosed_eq continuous_rad continuous_const) hn

namespace UprightAt

variable {F : Hy (Mat 4 4)} (h : UprightAt F)
include h

lemma halo : Halo 2 {F | Upright F} F := h

lemma actual : Ev (Upright F) := h.halo.ev fun _ => Upright.near

lemma sound : Sound (baseG F) :=
  ⟨h.halo.map (fun _ _ => continuous_baseG.continuousAt) (fun _ => Upright.sliced),
    .of_forall (baseG_symm _)⟩

attribute [local fun_prop] continuous_baseG Continuous.tx

lemma wave (hc : Plus c) (hn : Ev (rad n = 1)) :
    Halo 2 waveSet (baseG F, readout F c n) := by
  have i := h.halo.prod (hc.halo.prod (sphere_halo hn))
  refine (i.map (f := fun x => (baseG x.1, readout x.1 x.2.1 x.2.2))
    (t := waveSet) ?_ ?_ : Halo 2 _ _)
  · intro _ _
    unfold readout seed
    apply Continuous.continuousAt
    fun_prop
  · intro x a
    exact ⟨Upright.sliced a.1, Upright.wave a.1 a.2.1 a.2.2⟩

lemma represents {p : Hy (V 3)} (hp : Solid p) :
    ∃ (c : Hy ℝ) (n : Hy (V 3)), Plus c ∧ Ev (rad n = 1) ∧ Ev (sp (readout F c n) = p) := by
  let y : Hy (V 3) := WaveFrame.push (baseG F) F p
  have hy : Solid y := by
    refine Halo.unit_st ?_
    refine ((h.halo.prod hp.halo).map (f := fun x => WaveFrame.push (baseG x.1) x.1 x.2)
      (t := {y | y ≠ 0}) ?_ ?_ : Halo 2 _ _)
    · intro x a
      refine (WaveFrame.cd_push (x := x) (n := 1) (g := fun t => baseG t.1) ?_
        contDiffAt_fst contDiffAt_snd (Upright.sliced a.1) (Upright.det a.1) a.2).continuousAt
      unfold baseG pull
      exact (contDiffAt_fst.matrix_transpose.matrix_mul contDiffAt_const).matrix_mul contDiffAt_fst
    · exact fun _ a => (Upright.frame a.1).push_ne a.2
  exact ⟨rad y, -dir y, .make hy.rpos hy.radius,
    hy.nz.mono (fun a => (rad_neg _).trans (rad_dir a)),
    h.actual.mono fun a => a.decode rfl⟩

end UprightAt

lemma solid_wave {G : Hy (Mat 4 4)} {w : Hy (V 4)} (h : Halo 2 waveSet (G,w)) :
    Solid (sp w) :=
  Halo.unit_st (h.map (f := fun x : Mat 4 4 × V 4 => sp x.2) (fun _ _ => continuousAt_snd.sp)
    (fun _ a => a.2.sp_ne a.1) : Halo 2 {y : V 3 | y ≠ 0} _)

lemma readout_pitch (v : Vertex) (a : ℝ) (n : V 3) :
    sp (readout v.E⁻¹ (a / v.L) n) = a • v.pitch n := by
  rw [readout, Vertex.pitch, sp_smul, smul_smul, div_eq_mul_inv]; rfl

namespace Foundation

variable {d : Hy Kit} (h : Foundation d) {i : Hy Lift}
  (hi : Ev (d.has i)) (hx : Solid (d.vertex i).x)
include h hi hx

lemma lengthPlus : Plus (d.vertex i).L :=
  Plus.make ((h.vg hi).mono Vertex.Good.pos) (by ugrow [h.length _ hi,hx.radius])

lemma pitchSolid (hn : Ev (rad n = 1)) (ha : Plus a) :
    Solid (a • (d.vertex i).pitch n) :=
  (solid_wave ((h.basis hi).upright.wave (ha.div (h.lengthPlus hi hx)) hn)).congr
    (.of_forall (readout_pitch ..))

end Foundation

/-! ## Frame model -/

/-- Local chart to frame coordinates measured in macroscopic units.
The length normalization is incorporated in the chart. -/
structure Sheet where
  Z : V 4 → V 4
  L : ℝ

namespace Sheet

section

variable (s : Sheet)

def F (z : V 4) : Mat 4 4 := s.L • jacmat s.Z z

def arg (r : ℝ) (z : V 4) : V 4 := r⁻¹ • s.Z z

def flat : Met := fun z => baseG (s.F z)

def variant (r : ℝ) (k : Cyl.Fabric) : Met :=
  fun z => pull (mat (k (s.arg r z))) (s.F z)

def full (r : ℝ) (k : Cyl.Fabric) : Met := s.flat + s.variant r k

def wave (r a : ℝ) (H : V 4 → ℝ) (z : V 4) : ℝ :=
  a * r * H (s.arg r z)

def plane (a : ℝ) (n : V 3) (z : V 4) : ℝ :=
  a * (seed n ⬝ᵥ s.Z z)

def carrier (a : ℝ) (n : V 3) (z : V 4) : V 4 :=
  readout (s.F z) (a / s.L) n

lemma full_eq (r : ℝ) (k : Cyl.Fabric) (z : V 4) :
    s.full r k z = pull (Phase.metric k (s.arg r z)) (s.F z) := by
  rw [Phase.metric,map_add,Pulse.mat_mink, add_pull]
  rfl

lemma full_symm (r : ℝ) (k : Cyl.Fabric) (z : V 4) : (s.full r k z).IsSymm := by
  rw [full_eq]; exact (isSymm_mat _).pull _

variable {s} {r a : ℝ} {n : V 3} {z : V 4} {H : V 4 → ℝ} (hL : s.L ≠ 0)
include hL

lemma transpose_dot (p v : V 4) (a : ℝ) :
    ((a / s.L) • ((s.F z)ᵀ *ᵥ p)) ⬝ᵥ v = a * (p ⬝ᵥ fderiv ℝ s.Z z v) := by
  rw [smul_dotProduct, mulVec_transpose, ←dotProduct_mulVec, F, smul_mulVec, jacmat_mulVec,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ←mul_assoc, div_mul_cancel₀ _ hL]

lemma plane_grad (hz : DifferentiableAt ℝ s.Z z) :
    grad (s.plane a n) z = s.carrier a n z := by
  have e (v) : grad (s.plane a n) z ⬝ᵥ v = s.carrier a n z ⬝ᵥ v := by
    rw [grad_dot, carrier, readout, transpose_dot hL]
    exact DFunLike.congr_fun
      ((((dotProductB (seed n)).hasFDerivAt.comp _ hz.hasFDerivAt).const_smul a).fderiv) v
  funext i
  simpa using e (Pi.single i 1)

lemma wave_grad (hr : r ≠ 0) (hz : DifferentiableAt ℝ s.Z z)
    (hH : DifferentiableAt ℝ H (s.arg r z)) :
    grad (s.wave r a H) z = (a / s.L) • ((s.F z)ᵀ *ᵥ grad H (s.arg r z)) := by
  have d : HasFDerivAt (s.arg r) (r⁻¹ • fderiv ℝ s.Z z) z := hz.hasFDerivAt.const_smul r⁻¹
  have e (v) : grad (s.wave r a H) z ⬝ᵥ v =
      ((a / s.L) • ((s.F z)ᵀ *ᵥ grad H (s.arg r z))) ⬝ᵥ v := by
    rw [grad_dot, transpose_dot hL, grad_dot]
    refine (DFunLike.congr_fun (((hH.hasFDerivAt.comp z d).const_smul (a * r)).fderiv) v).trans ?_
    rw [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      _root_.smul_apply, map_smul, smul_smul, mul_inv_cancel_right₀ hr,
      smul_eq_mul]
  funext i
  simpa using e (Pi.single i 1)

lemma wave_q (hr : r ≠ 0) (hz : DifferentiableAt ℝ s.Z z)
    (hH : DifferentiableAt ℝ H (s.arg r z)) (hF : (s.F z).det ≠ 0)
    (k : Cyl.Fabric) :
    bil (s.full r k z)⁻¹ (grad (s.wave r a H) z) (grad (s.wave r a H) z) =
      (a / s.L)^2 * Phase.eik k H (s.arg r z) := by
  rw [wave_grad hL hr hz hH, full_eq, bil_smul_smul, ← bil_pull, inv_pull,
    pull, transpose_transpose, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF),
    one_mul, mul_assoc, ← transpose_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF),
    transpose_one, mul_one, Phase.eik]

end

/-- A regular local frame chart. `R` here may be any unit or small
scale on which we control boosts of the coframe. -/
structure Staff (β : Budget) (R : Hy ℝ) (s : Hy Sheet) (z : Hy (V 4)) : Prop where
  hb : mac ≤ β
  ne : Ev (R ≠ 0)
  length : Plus s.L
  cd (k : ℕ) : Ev (ContDiffAt ℝ k s.Z z)
  upright : UprightAt (s.F z)
  jet : BJet β 1 R s.F z

variable {s : Hy Sheet}

namespace Staff

variable (h : Staff β R s z)
include h

lemma restrict {R' : Hy ℝ} (hne : Ev (R' ≠ 0)) (hr : R' ≲[β] R) :
    Staff β R' s z :=
  ⟨h.hb,hne,h.length,h.cd,h.upright,h.jet.restrict h.ne hr⟩

lemma diff : Ev (∀ᶠ y in 𝓝 z, DifferentiableAt ℝ s.Z y) :=
  (h.cd 1).mono (around_diff (k := 0))

lemma upright_near : Ev (∀ᶠ y in 𝓝 z, Upright (s.F y)) :=
  filter_all _ =>
    (¡(h.jet.regular h.ne 0)).continuousAt.eventually (¡(h.upright.actual)).near

lemma dJet : BJet β 1 R (fderiv ℝ s.Z) z := by
  have j := h.jet.const_smul (h.length.inv.size.1.mono h.hb)
  refine ((j.map mulVecB).mono (by ugrow [])).congr ?_
  filter_upwards [h.length.ne] with i m
  refine Eventually.of_forall fun y => ?_
  simp only [probe,F]
  rw [inv_smul_smul₀ m]
  exact ContinuousLinearMap.ext fun v => (jacmat_mulVec ..).symm

lemma argOsc : AllOsc β 1 (probe R (s.arg R) z) 0 :=
  ((h.dJet.oscillate_of_fder h.cd).const_smul (c := R⁻¹) .rfl).mono (by ugrow [])

@[elab_without_expected_type]
lemma read {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {f : Hy (V 4 → T)}
    (j : AllJetAt β ε f (s.arg R z)) :
    BJet β ε R (fun y => f (s.arg R y)) z :=
  (j.congr_point (.of_forall (probe_zero ..).symm)).after h.argOsc

@[elab_without_expected_type]
lemma transform (ha : Plus a) {p : Hy (V 4 → V 4)} (hp : BJet β ε R p z) :
    BJet β ε R (fun y => (a / s.L) • ((s.F y)ᵀ *ᵥ p y)) z :=
  (((h.jet.map transposeL).bilinear mulVecB hp).const_smul ((ha.div h.length).size.1.mono h.hb)).mono
    (by ugrow [])

@[elab_without_expected_type]
lemma tensor {T : Hy Met} (j : BJet β ε R T z) :
    BJet β ε R (fun y => pull (T y) (s.F y)) z :=
  (((h.jet.map transposeL).bilinear matrixMulB j).bilinear matrixMulB h.jet).mono (by ugrow [])

lemma flatJet : BJet β 1 R s.flat z :=
  h.tensor (T := fun _ => eta 4) (.const (by ugrow []))

lemma sound : Sound (s.flat z) := h.upright.sound

lemma variantJet {k : Hy Cyl.Fabric} (j : AllJetAt β ε k (s.arg R z)) :
    BJet β ε R (s.variant R k) z :=
  h.tensor (T := fun y => mat (k (s.arg R y))) ((h.read j).map mat)

lemma planeCd (a : Hy ℝ) (n : Hy (V 3)) (k : ℕ) :
    Ev (ContDiffAt ℝ k (s.plane a n) z) :=
  (h.cd k).mono fun h =>
    contDiffAt_const.mul ((dotProductB (seed n)).contDiff.comp_contDiffAt z h)

lemma planeGrad (a : Hy ℝ) (n : Hy (V 3)) :
    Ev (grad (s.plane a n) =ᶠ[𝓝 z] s.carrier a n) :=
  filter_all _ => ¡(h.diff) |>.mono fun _ p => plane_grad ¡(h.length.ne) p

lemma span {p : Hy (V 3)} (hp : Solid p) :
    ∃ (a : Hy ℝ) (n : Hy (V 3)), Plus a ∧ Ev (rad n = 1) ∧ Ev (sp (s.carrier a n z) = p) := by
  obtain ⟨c,n,hc,hn,he⟩ := h.upright.represents hp
  refine ⟨_,n,hc.mul h.length,hn,?_⟩
  filter_upwards [he,h.length.ne] with i he m
  rwa [carrier,mul_div_cancel_right₀ _ m]

variable (ha : Plus a) (hn : Ev (rad n = 1))
include ha hn

lemma waveHalo : Halo 2 waveSet (s.flat z, s.carrier a n z) :=
  h.upright.wave (ha.div h.length) hn

lemma solid : Solid (sp (s.carrier a n z)) := solid_wave (h.waveHalo ha hn)

lemma plane_zero :
    Ev ((fun y => symp (s.flat y) (s.carrier a n y)) =ᶠ[𝓝 z] 0) := by
  filter_upwards [h.upright_near,(ha.div h.length).pos,hn] with i u c hn
  filter_upwards [u] with y u
  exact eq_neg_iff_add_eq_zero.mp (congrFun ((u.wave c hn).eq u.sliced) 0)

lemma plane_eq : Ev (defect s.flat (s.plane a n) =ᶠ[𝓝 z] 0) := by
  filter_upwards [h.plane_zero ha hn, h.planeGrad a n] with i p e
  filter_upwards [p,e] with y p e
  rw [defect,e]
  exact p

lemma carrierJet : BJet β 1 R (s.carrier a n) z := by
  have hs : ‖seed n‖ ≲[β] 1 := by
    have g := (sphere_halo hn).map (f := seed)
      (fun _ _ => continuousAt_const.tx continuousAt_id.neg) (mapsTo_univ _ _)
    exact g.bound.mono h.hb
  exact h.transform ha (p := fun _ => seed n) (.const hs)

end Staff

/-- Localization of phase assumptions to a frame point. `r` here is
the pulse width. -/
structure Note (β : Budget) (A r : Hy ℝ) (s : Hy Sheet)
    (a : Hy ℝ) (n : Hy (V 3)) (k : Hy Cyl.Fabric) (H : Hy (V 4 → ℝ))
    (z : Hy (V 4)) : Prop extends Staff β r s z where
  tiny : A ≺[β] 1
  valid : Plus a
  unit : Ev (rad n = 1)
  tensor : AllJetAt β A k (s.arg r z)
  bend : AllJetAt β A (fun y => grad H y - seed n) (s.arg r z)
  smooth (j : ℕ) : Ev (ContDiffAt ℝ j H (s.arg r z))

namespace Note

variable {r A : Hy ℝ} {k : Hy Cyl.Fabric} {H : Hy (V 4 → ℝ)}
  (h : Note β A r s a n k H z)
include h

lemma argCd (j : ℕ) : Ev (ContDiffAt ℝ j (s.arg r) z) :=
  (h.cd j).mono fun hz => (contDiffAt_const (c := r⁻¹)).smul hz

lemma waveCd (j : ℕ) : Ev (ContDiffAt ℝ j (s.wave r a H) z) :=
  filter_all _ => contDiffAt_const.mul ((¡(h.smooth j)).comp z ¡(h.argCd j))

lemma diffH : Ev (∀ᶠ y in 𝓝 z, DifferentiableAt ℝ H (s.arg r y)) := by
  filter_upwards [h.argCd 1,h.smooth 1] with i hz hp
  exact hz.continuousAt.eventually (around_diff (k := 0) hp)

lemma waveGrad : Ev (grad (s.wave r a H) =ᶠ[𝓝 z] fun y =>
    (a / s.L) • ((s.F y)ᵀ *ᵥ grad H (s.arg r y))) := by
  filter_upwards [h.diff,h.diffH,h.ne,h.length.ne] with i d p hr m
  filter_upwards [d,p] with y d p using wave_grad m hr d p

lemma variantJet : BJet β A r (s.variant r k) z :=
  h.toStaff.variantJet h.tensor

lemma fullJet : BJet β 1 r (s.full r k) z :=
  h.flatJet.add (h.variantJet.mono (by ugrow [h.tiny]))

lemma crJet : BJet β 1 r (s.carrier a n) z := h.carrierJet h.valid h.unit

lemma bendJet : BJet β A r (fun y => grad (s.wave r a H) y - s.carrier a n y) z := by
  refine (h.transform h.valid (h.read h.bend)).congr_f ?_
  filter_upwards [h.waveGrad] with i d
  filter_upwards [d] with y d
  rw [d,carrier,readout,mulVec_sub,smul_sub]

lemma gradJet : BJet β 1 r (grad (s.wave r a H)) z :=
  h.crJet.change_by (h.bendJet.mono (by ugrow [h.tiny]))

lemma halo : Halo 2 waveSet (s.full r k z, grad (s.wave r a H) z) := by
  refine (h.waveHalo h.valid h.unit).perturb_norm (.vpair ?_ ?_)
  · simp only [full,Pi.add_apply,add_sub_cancel_left]
    ugrow [h.variantJet.value,h.tiny,h.hb]
  · change ‖grad (s.wave r a H) z - s.carrier a n z‖ ≺[mac] 1
    ugrow [h.bendJet.value,h.tiny,h.hb]

lemma sound_full : Sound (s.full r k z) :=
  ⟨h.halo.map (f := Prod.fst) (fun _ _ => continuousAt_fst) (fun _ a => a.1),
    .of_forall (full_symm ..)⟩

lemma waveSolid : Solid (sp (grad (s.wave r a H) z)) := solid_wave h.halo

/-- Transfer the eikonal error to the Hamilton-Jacobi equation in physical
coordinates. -/
lemma transfer (j : AllJetAt β ε (Phase.eik k H) (s.arg r z)) :
    BJet β ε r (defect (s.full r k) (s.wave r a H)) z := by
  refine symp_jet h.hb h.fullJet h.gradJet ?_ ?_ ?_
  · exact .of_forall (.of_forall (fun _ => full_symm ..))
  · simp only [smul_zero,add_zero]; exact h.halo
  · have hb : (a / s.L)^2 ≲[β] 1 := by ugrow [h.hb,(h.valid.div h.length).size]
    refine (((h.read j).const_smul hb).mono (by ugrow [])).congr ?_
    filter_upwards [h.diff,h.diffH,h.ne,h.length.ne,h.upright_near] with i d p hr m u
    filter_upwards [probe_nhds.eventually ((d.and p).and u)]
      with y e using wave_q m hr e.1.1 e.1.2 e.2.det k

end Note
end Sheet

/-- Perturbing the metric in the residual. -/
@[elab_without_expected_type]
lemma defect_perturb {g G : Hy Met} {S : Hy (V 4 → ℝ)}
    (halo : Halo 2 waveSet (g z, grad S z)) (hb : mac ≤ β)
    (jg : BJet β 1 R g z) (jw : BJet β 1 R (grad S) z)
    (j : BJet β ε R (G - g) z) (he : ε ≺[β] 1) :
    BJet β ε R (defect G S - defect g S) z := by
  have h : Halo 2 waveSet (probe R g z 0,probe R (grad S) z 0) := by simpa only [probe_zero]
  refine h.diff_jet (f := fun y => (probe R G z y, probe R (grad S) z y))
    (g := fun y => (probe R g z y, probe R (grad S) z y)) (x := 0)
    hb (Function.uncurry symp) ?_ (jg.prodMk jw) (j.sub_pair .sub_self) he
  rintro ⟨g,w⟩ h
  have hq := cd_ham (n := ∞) h.1 (h.2.sp_ne h.1)
  exact (contDiffAt_pi.mp contDiffAt_snd 0).add (hq.comp (g,w) (contDiffAt_fst.prodMk contDiffAt_snd.sp))

/-! ## Tracking the momentum along a ray -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.Halo.stage_lip {E F : Type}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} {x y : Hy E}
    (hx : Halo 2 s x) (hy : Halo 2 s y)
    (f : E → F) (hf : ∀ a ∈ s, ContDiffAt ℝ ∞ f a) :
    ‖f x - f y‖ ≲[mac] ‖x - y‖ := by
  by_cases h : ‖x-y‖ ≺[mac] 1
  · simpa only [one_mul] using lip_bridge fun _ hu =>
      (hy.perturb_norm (on_segment hu h)).allJetAt hf
  · vgrow [h,(hx.allJetAt hf).val,(hy.allJetAt hf).val]

variable {p q : Hy (V 3)} {g : Hy Met}

lemma Sound.tang_lip {G H : Hy (Mat 4 4)} (h : Sound G) (k : Sound H)
    (hp : Solid p) (hq : Solid q) :
    ‖tang G p - tang H q‖ ≲[mac] ‖(G,p) - (H,q)‖ :=
  (h.halo.prod hp.halo).stage_lip (k.halo.prod hq.halo)
    (Function.uncurry tang) (fun _ i => cd_tang i.1 i.2)

def hrow : (V 4 →L[ℝ] ℝ) →L[ℝ] V 3 :=
  spCLM 3 ∘L ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1))

def spat (S : V 4 → ℝ) (z : V 4) : V 3 := sp (grad S z)

lemma spat_eq (S : V 4 → ℝ) (z : V 4) : spat S z = hrow (fderiv ℝ S z) := rfl

def dHam (G : Mat 4 4) (p : V 3) : (Mat 4 4 × V 3) →L[ℝ] ℝ :=
  fderiv ℝ (Function.uncurry ham) (G,p)

lemma force_eq {g : Met} {z} {p} (hg : Regular g z) (hp : p ≠ 0) :
    force g z p = - hrow ((dHam (g z) p) ∘L ((fderiv ℝ g z).prod 0)) := by
  have h := (((cd_ham (n := 1) hg.sliced hp).differentiableAt (by simp)).hasFDerivAt.comp z
    ((hg.cd.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const p z))).fderiv
  exact congrArg (fun u => - hrow u) h

lemma Lit.force_lip (hg : Lit g z) (hp : Solid p) (hq : Solid q) :
    ‖force g z p - force g z q‖ ≲[mac] ‖p - q‖ * ‖fderiv ℝ g z‖ := by
  have lip := (hg.sound.halo.prod hp.halo).stage_lip (hg.sound.halo.prod hq.halo)
    (fun x => dHam x.1 x.2) (by
      rintro ⟨_,_⟩ h
      exact (cd_ham h.1 h.2).fderiv_right le_rfl)
  have d : ‖(g z,p) - (g z,q)‖ ≲[mac] ‖p-q‖ := .vpair (by simp; ugrow []) .rfl
  have e : Ev (force g z p - force g z q =
      -hrow ((dHam (g z) p - dHam (g z) q) ∘L ((fderiv ℝ g z).prod 0))) := by
    filter_upwards [hg.reg,hp.nz,hq.nz] with i m p q
    rw [force_eq m p, force_eq m q, ContinuousLinearMap.sub_comp, map_sub]
    abel
  have w : Ev (‖(fderiv ℝ g z).prod (0 : _ →L[ℝ] V 3)‖ ≤ ‖fderiv ℝ g z‖) :=
    .of_forall (by
      intro
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => ?_)
      rw [Prod.norm_def]
      exact max_le (ContinuousLinearMap.le_opNorm _ _) (by simp; positivity))
  vgrow [e,lip,d,w]

open SmoothBranching.Billing

/-- Local bounds for tracking. `w` controls costs charged as
coefficients, `f` as sources. -/
structure Score (α β : Budget) (g : Hy Met) (S : Hy (V 4 → ℝ)) (z : Hy (V 4))
    (w f : Hy ℝ) : Prop where
  cd : Ev (ContDiffAt ℝ 2 S z)
  solid : Solid (spat S z)
  bend : ‖fderiv ℝ (spat S) z‖ ≲[α] w
  background : ‖fderiv ℝ g z‖ ≲[α] w
  resid : ‖fderiv ℝ (defect g S) z‖ ≲[β] f

variable {α : Budget} {S : Hy (V 4 → ℝ)} {w f : Hy ℝ}

lemma Score.local_estimate (h : Score α β g S z w f) (hg : Lit g z)
    (hp : Solid p) (hb : mac ≤ α) :
    let e : Hy (V 3) := force g z p - fderiv ℝ (spat S) z (tang (g z) p)
    ‖e‖ ≲[α] w * ‖p - spat S z‖ ∨ ‖e‖ ≲[β] f := by
  have l : ‖tang (g z) p - tang (g z) (spat S z)‖ ≲[mac] ‖p - spat S z‖ :=
    (hg.sound.tang_lip hg.sound hp h.solid).trans (.vpair (by simp; ugrow []) .rfl)
  intro e
  have a : Ev (e =
      (force g z p - force g z (spat S z)) -
      fderiv ℝ (spat S) z (tang (g z) p - tang (g z) (spat S z)) -
      hrow (fderiv ℝ (defect g S) z)) := by
    filter_upwards [hg.reg,h.cd,h.solid.nz] with i m cd n
    rw [← spat_eq, map_sub]
    have r : fderiv ℝ (spat S) z (tang (g z) (spat S z)) =
        force g z (spat S z) + spat (defect g S) z := force_defect m cd n
    rw [r]; unfold e; abel
  vgrow [a,hg.force_lip hp h.solid,l,hb,h.bend,h.background,h.resid]

lemma spat_cd {S : V 4 → ℝ} {z : V 4} (h : ContDiffAt ℝ 2 S z) :
    ContDiffAt ℝ 1 (spat S) z := (h.grad le_rfl).sp

private lemma tracks_runs {g : Met} {S : V 4 → ℝ} {e : Phase} {s a b : ℝ}
    (h : ∀ t ∈ uIcc a b, Lives g s e t ∧ ContDiffAt ℝ 2 S (event g s e t) ∧
      ContDiffAt ℝ 1 (ray g s e) t) :
    let m t := (ray g s e t).2 - spat S (event g s e t)
    let d t := let z := event g s e t
               let p := (ray g s e t).2
               force g z p - fderiv ℝ (spat S) z (tang (g z) p)
    Runs a b ‖m a‖ (fun t => ‖m t‖) (fun t => ‖d t‖) := by
  intro m d
  have hd : ∀ t ∈ uIcc a b, HasDerivAt m (d t) t := by
    intro t ht
    obtain ⟨l,c,_⟩ := h t ht
    have p : HasDerivAt (fun y => (ray g s e y).2) (field g (t,ray g s e t)).2 t := l.deriv.snd
    exact p.sub (((spat_cd c).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t l.base_deriv)
  refine Down.runs_norm hd ?_
  refine ContinuousOn.congr (f := deriv m) ?_ (fun t ht => (hd t ht).deriv.symm)
  intro t ht
  obtain ⟨_,c,k⟩ := h t ht
  have j : ContDiffAt ℝ 1 m t := k.snd.sub ((spat_cd c).comp t (contDiffAt_id.tx k.fst))
  exact (j.derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt

/-- Compare momentum to a given wave using the Hamilton-Jacobi residual. -/
lemma tracking {s cap a b t : Hy ℝ} {e : Hy Phase} {w f : Hy (ℝ → ℝ)}
    (hg : Arena cap g) (hm : mac ≤ α)
    (tr : ∀ u : Hy ℝ, Stop a b u → Trip cap g s e u)
    (hw : Coeff α β a b w) (hf : Bill β ε a b f)
    (h : ∀ u : Hy ℝ, Stop a b u → Score α β g S (event g s e u) (w u) (f u))
    (hi : ‖(ray g s e a).2 - spat S (event g s e a)‖ ≲[β] ε)
    (ht : Stop a b t) :
    ‖(ray g s e t).2 - spat S (event g s e t)‖ ≲[β] ε := by
  have k : Ev (∀ u ∈ uIcc a b, Lives g s e u ∧ ContDiffAt ℝ 2 S (event g s e u) ∧
      ContDiffAt ℝ 1 (ray g s e) u) := by
    refine around fun u hu => ?_
    filter_upwards [(tr u hu).lives,(h u hu).cd,(tr u hu).toTrail.cd hg 1]
      with i l c j
    exact ⟨l,c,j.comp u (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))⟩
  exact gronwall_bound (k.mono tracks_runs) hi hw hf
    (fun u hu => (h u hu).local_estimate (hg (tr u hu).finish) (tr u hu).terminal.solid hm) ht

end Rig.Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
