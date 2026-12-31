module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.WaveFrame
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Matching the plane launch direction

Each ray starts at a point of the quadratic normal coordinates.
Its initial wav covector pulls back to one with prescribed spatial direction.
Thus it realizes the desired initial phase on a screen.
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section
open SmoothBranching.Ultra.Extensions
open scoped Vec

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar

namespace Desk

variable (D : Desk)

/-- Backward-raising wave covector in physical coordinates, spatial
magnitude normalized to the bearing length *in normal coordinates*. -/
def key (z : V 4) (w : V 3) :=
  ((D.J D.N z)⁻¹)ᵀ *ᵥ wav (D.H D.N z) (-w)

/-- Physical initial spatial momentum (unit relative to radius). -/
def note (z : V 4) (w : V 3) :=
  (rad (D.N z))⁻¹ • dir (sp (D.key z w))

def pitch (z : V 4) (w : V 3) :=
  wav (D.g (D.N z)) (D.note z w) ⬝ᵥ fderiv ℝ D.N z e₀

def hear (z : V 4) (p : V 3) :=
  -(sp ((D.J D.N z)ᵀ *ᵥ wav (D.g (D.N z)) p))

end Desk

namespace Desk

variable (D : Desk)

/-- Normalization applied to set our momentum. -/
def factor (z : V 4) (w : V 3) :=
  (rad (D.N z))⁻¹ * (rad (sp (D.key z w)))⁻¹

structure View (z : V 4) : Prop where
  frame : WaveFrame (D.H D.N z) (D.g (D.N z)) (D.J D.N z)
  axis : (Cone.ofSlice (D.H D.N z)).time e₀
  loc : D.N z ∈ X
  length : 0 < D.v.L

lemma note_eq (z w) : D.note z w = D.factor z w • sp (D.key z w) := by
  rw [note,factor,dir,smul_smul]

namespace View

variable {D} {z : V 4} (h : D.View z)
include h

lemma time : (Cone.ofSlice (D.g (D.N z))).time (fderiv ℝ D.N z e₀) := by
  have a := (h.frame.time_iff _).mpr h.axis
  rw [J_apply] at a
  exact (h.frame.target.good.time_smul_iff (inv_pos.mpr h.length)).mp a

variable {w : V 3} (nw : w ≠ 0)
include nw

lemma sp_ne : sp (D.key z w) ≠ 0 := h.frame.push_ne (neg_ne_zero.mpr nw)

lemma pos : 0 < D.factor z w :=
  mul_pos (inv_pos.mpr (rad_pos_iff.mpr h.loc)) (inv_pos.mpr (rad_pos_iff.mpr (h.sp_ne nw)))

lemma note_ne : D.note z w ≠ 0 := by
  rw [note_eq]; exact smul_ne_zero (h.pos nw).ne' (h.sp_ne nw)

lemma unit : rad (D.note z w) * rad (D.N z) = 1 := by
  have p := rad_pos_iff.mpr h.loc
  rw [note,rad_smul,rad_dir (h.sp_ne nw),mul_one,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']

lemma wav_note :
    wav (D.g (D.N z)) (D.note z w) = D.factor z w • D.key z w := by
  rw [note_eq,wav_smul _ _ (h.pos nw).le]
  exact congrArg _ (h.frame.wav_push (-w))

lemma hear : D.hear z (D.note z w) = D.factor z w • w := by
  rw [Desk.hear,h.wav_note nw,key,mulVec_smul,mulVec_mulVec,← transpose_mul,
    mat_inv_mul h.frame.det_ne,transpose_one,one_mulVec,sp_smul,sp_wav,smul_neg,neg_neg]

lemma pair (v : V 4) :
    wav (D.g (D.N z)) (D.note z w) ⬝ᵥ fderiv ℝ D.N z v =
      D.factor z w * (D.v.L * (wav (D.H D.N z) (-w) ⬝ᵥ v)) := by
  rw [h.wav_note nw,smul_dotProduct,key,
    ← smul_inv_smul₀ h.length.ne' (fderiv ℝ D.N z v),
    ← J_apply,dotProduct_smul,transpose_mulVec_dot, inv_mulVec_mulVec₀ h.frame.det_ne]
  rfl

lemma pitch_eq : D.pitch z w =
    D.factor z w * (D.v.L * wav (D.H D.N z) (-w) 0) := by
  rw [pitch,h.pair nw,e₀,dot_tx,dotProduct_zero,mul_one,add_zero]

lemma pitch_pos : 0 < D.pitch z w :=
  wav_pos h.frame.target (h.note_ne nw) h.time

lemma screen (v : V 4) (e : w ⬝ᵥ sp v = 0) :
    wav (D.g (D.N z)) (D.note z w) ⬝ᵥ fderiv ℝ D.N z v =
      D.pitch z w * v 0 := by
  rw [h.pitch_eq nw,h.pair nw,← tx_sp v,dot_tx,sp_wav,neg_dotProduct,e]
  simp [mul_assoc]

end View
end Desk

lemma letter_aux (f : Mat 4 4 → V 3 → V 4)
    (diff : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ (fun x => f x.1 x.2) (eta 4,w))
    (val : ∀ w, f (eta 4) w = tx (rad w) w)
    {β : Budget} {g : Hy (V 4 → Mat 4 4)}
    {z : Hy (V 4)} {w : Hy (V 3)} (gz : ‖z‖ ≺[β] 1) (ow : Ev (rad w = 1))
    (hj : AllJetAt β 1 g z) (flat : Near (𝓝 (eta 4)) (g z)) :
    AllJetAt β 1 (fun x : V 4 × V 3 => f (g x.1) (-x.2)) (z,w) ∧
    f (g z) (-w) 0 ≐[β] 1 := by
  have s : Ev (-w ∈ {p | rad p = 1}) := ow.mono fun h => (rad_neg _).trans h
  obtain ⟨p,op,m⟩ := (isCompact_rad_eq 1).exists_near s
  have j : ContDiffAt ℝ ∞ (fun x => f x.1 x.2) (eta 4,p) :=
    diff p (rad_one_ne op)
  have k := flat.prodMk m
  constructor
  · have v : AllJetAt β 1 (fun x : V 4 × V 3 => (g x.1,-x.2)) (z,w) := by rijet [hj,ow,gz]
    exact v.comp_left (g:=fun y => f y.1 y.2) (.of_near j k)
  · have u : Near (𝓝 (f (eta 4) p 0)) (f (g z) (-w) 0) :=
      (k.map_nhds j.continuousAt).apply _
    have op : rad p = 1 := op
    rw [val,op] at u
    change Near (𝓝 (1 : ℝ)) _ at u
    have e := u.ev (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ)<2))
    rigrow [e.left,e.right]

namespace Station
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.Grow

variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [Flight.TrailTheory]
variable {d : Hy Kit} {i : Hy Lift} (h : Station d i)
include h

lemma Ev_Frame : Ev (WaveFrame (eta 4) (h.D.g h.D.v.x) h.D.v.E) := by
  filter_upwards [h.vgood,h.bank.model.sliced h.vx] with _ g s using
    WaveFrame.of_eta s zero_lt_one (g.pull.trans (one_smul ℝ _).symm) g.future

variable [CurvatureAPI] {z : Hy (V 4)} (gz : ‖z‖ ≺[low] 1)
include gz

lemma rising {u : Hy (V 4)} (one : Ev (u 0 = 1))
    (cu : Ev ((Cone.ofSlice (eta 4)).causal u)) :
    Ev (0 < (fderiv ℝ h.D.N z u) 0) ∧ (fderiv ℝ h.D.N z u) 0 ≐[low] h.D.v.L := by
  have b : ‖u‖ ≐[low] 1 := by
    rigrow [one,component u 0,cu.mono Cone.minkowski_speed]
  have p : Ev (bil (h.D.g h.D.v.x) (h.D.v.E *ᵥ u) (h.D.v.E *ᵥ u) ≤ 0 ∧ 0 ≤ (h.D.v.E *ᵥ u) 0) :=
    (h.Ev_Frame.and cu).mono fun p =>
      p.1.target.causal_iff.mp ((p.1.causal_iff _).mpr p.2)
  have e : Ev (h.D.v.L⁻¹ * (fderiv ℝ h.D.N z u) 0 - (h.D.v.E *ᵥ u) 0 =
      ((h.D.J h.D.N z - h.D.v.E) *ᵥ u) 0) :=
    .of_forall (by intro; rw [sub_mulVec,Desk.J_apply]; rfl)
  rigrow [b,h.sound.apply u,p.right,h.bank.model.speed h.vx p.left,spare_low,h.vp,e,h.JN_near gz,
    component ((h.D.J h.D.N z - h.D.v.E) *ᵥ u) 0]

lemma flat : Near (𝓝 (eta 4)) (h.D.H h.D.N z) := by
  rw [← nearAt_zero_iff, nearAt_nhds_iff (.const _), Budget.level_zero]
  rigrow [h.HN_near gz]

lemma view : Ev (h.D.View z) := by
  have s := h.bank.model.sliced (h.N_local gz).right
  have pl : Ev (bil (h.D.H h.D.N z) e₀ e₀ < 0) :=
    (h.flat gz).ev (continuousAt_id.bil continuousAt_const continuousAt_const
      |>.eventually_lt_const (by simp [bil_eta,e₀]))
  have ce : (Cone.ofSlice (eta 4)).causal e₀ :=
    (sliced_eta _).causal_iff.mpr (by simp [bil_eta,e₀])
  have q := h.rising gz (u:=e₀) (.of_forall rfl) (.of_forall ce)
  filter_upwards [s,(h.N_local gz).right,pl,q.1,h.vp,
    (h.flat gz).ev (sliced_eta _).eventually_symm]
    with _ s l pl r p k
  have t : (Cone.ofSlice (h.D.H h.D.N z)).time e₀ := ⟨pl,zero_lt_one⟩
  refine ⟨⟨k (s.isSymm.pull _),s,⟨1,zero_lt_one,(one_smul ℝ _).symm⟩,e₀,t,?_⟩,t,l,p⟩
  rw [Desk.J_apply]
  exact mul_pos (inv_pos.mpr p) r

variable {w : Hy (V 3)} (ow : Ev (rad w = 1))
include ow

lemma letter :
    AllJetAt low 1 (fun x : V 4 × V 3 => wav (h.D.H h.D.N x.1) (-x.2)) (z,w) ∧
    wav (h.D.H h.D.N z) (-w) 0 ≐[low] 1 :=
  letter_aux wav (fun _ n => cd_wav (sliced_eta _) n) WaveFrame.wav_eta
    gz ow (h.HN_jet gz) (h.flat gz)

lemma key_jet : AllJetAt low 1 (fun x : V 4 × V 3 => h.D.key x.1 x.2) (z,w) := by
  unfold Desk.key
  have j : AllJetAt low 1 (fun x : V 4 × V 3 => h.D.J h.D.N x.1) (z,w) := by
    rijet [h.JN_jet gz,ow,gz]
  rijet [inverse_jet j (h.JN_sound gz),(h.letter gz ow).1,ow,gz]

lemma key_size : rad (sp (h.D.key z w)) ≐[low] 1 := by
  have ne := ow.mono rad_one_ne
  have ns : Ev (sp (h.D.key z w) ≠ 0) :=
    ((h.view gz).and ne).mono fun p => p.1.sp_ne p.2
  have k := h.air.wav_norm (h.N_local gz).right ns
  have e : Ev (wav (h.D.g (h.D.N z)) (sp (h.D.key z w)) = h.D.key z w) :=
    (h.view gz).mono fun p => p.frame.wav_push (-w)
  have b : ‖h.D.key z w‖ ≐[low] ‖wav (h.D.H h.D.N z) (-w)‖ :=
    (h.JN_sound gz).inv.trans.apply _
  rigrow [k,e,b,(h.key_jet gz ow).val,(h.letter gz ow).2,
    component (wav (h.D.H h.D.N z) (-w)) 0]

lemma pitch :
    Ev (0 < h.D.pitch z w) ∧ h.D.pitch z w ≐[low] 1 := by
  have k := (h.view gz).and (ow.mono rad_one_ne)
  refine ⟨k.mono (fun p => p.1.pitch_pos p.2),?_⟩
  have e := k.mono fun p => p.1.pitch_eq p.2
  unfold Desk.factor at e
  rigrow [e,h.key_size gz ow,(h.letter gz ow).2,h.length,(h.N_local gz).rad_eq]

lemma note_jet :
    AllJetAt low h.D.v.L⁻¹ (fun x : V 4 × V 3 => h.D.note x.1 x.2) (z,w) := by
  have j : AllJetAt low 1 (fun x : V 4 × V 3 => sp (h.D.key x.1 x.2)) (z,w) := by
    rijet [h.key_jet gz ow]
  have b := h.key_size gz ow
  have n := jet_rad (h.N_jet (by ugrow [gz])) (x_pos (h.N_local gz).right)
    (by rigrow [h.length,(h.N_local gz).rad_eq])
  unfold Desk.note
  have r : AllJetAt low (rad (h.D.N z)) (fun x : V 4 × V 3 => rad (h.D.N x.1)) (z,w) :=
    .comp_left (f:=Prod.fst) (g:=fun z => rad (h.D.N z)) (by rijet [gz,ow]) n
  rijet [r,jet_dir j (by rigrow [b]) b.2,(h.N_local gz).rad_eq,h.length]

end Station
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
