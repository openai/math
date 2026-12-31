module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.Tame

import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Dynamics
open Analysis.AsymptoticField Set Voxel Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

/-!
## Estimates on a good instantaneous state
-/

section

variable [Params] {T : Tube} {s : Straight}

lemma nice_zero {b} (h : Nice T b) {x} (hx : x ∉ T.marked) : b x = 0 :=
  not_ne_iff.mp fun n => hx (h.support n)

omit [Params] in
lemma plot_initial_aux {s : 𝓡 → Straight} (p : Straight.Plot s) :
    Sig.Plot T.dom (fun z => (s z).initial) :=
  fun x _ => (Disc.const (0, 0)).prodMk
    (((p.b x.2).smul (.const _)).prodMk (((p.g x.2).smul (.const _)).prodMk (p.a x.2)))

/-- Initial data vanish off support, even outside the tube. -/
lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Straight.Good.initial_off
    (g : s.Good T) (δ : 𝓡) {x}
    (hx : x ∉ T.marked) : (s.initial (δ, x)).2 = 0 := by
  rw [null_iff, vort_ini, tangent_ini, weight_ini, nice_zero g.b hx,
    nice_zero g.g hx, nice_zero g.a hx]
  simp

lemma initial_aux (r : T.Ready) (g : s.Good T) : Admissible T s s.initial where
  reg := by
    have y := (RegularOn.id (S := T.dom)).snd
    have p := y.clm O2.spin
    have b := g.b.reg.after y
    have m := g.g.reg.after y
    exact (RegularOn.const (0, 0)).prod
      ((b.smul p).prod ((m.smul p).prod (g.a.reg.after y)))
  tame P x hx := by
    have p := (Disc.const O2.spin).clm_apply (move_disc r P hx.2)
    exact (Disc.const (0, 0)).prodMk
      (((g.b.tame P x hx).smul p).prodMk
        (((g.g.tame P x hx).smul p).prodMk (g.a.tame P x hx)))
  axis _ _ _ _ := rfl
  support _ hx := g.initial_off _ hx
  guard _ := g.one _
  div_vort _ _ := O2.cdiv_smul_spin g.b.sym _
  div_tangent _ _ := O2.cdiv_smul_spin g.g.sym _

variable {X X' : State}

private lemma div_sum_zero (h : Admissible T s X) (h' : Admissible T s X')
    {δ x} (hδ : δ ∈ phases) (hx : x ∈ T.space) (L : Voxel →L[𝓡] AsymptoticVector3)
    (b : cdiv univ (fun y => L (X (δ, y))) x = 0)
    (b' : cdiv univ (fun y => L (X' (δ, y))) x = 0) :
    cdiv univ (fun y => L ((X + X') (δ, y))) x = 0 := by
  have n := T.isOpen_space.mem_nhds hx
  have a := ((reg_slice h.reg hδ).regAt n).clm L
  have a' := ((reg_slice h'.reg hδ).regAt n).clm L
  simp only [Pi.add_apply, ContinuousLinearMap.map_add]
  rw [a.cdiv_add a', b, b', add_zero]

lemma admissible_add (h : Admissible T s X) (h' : Admissible T s X') :
    Admissible T s (X + X') where
  reg := h.reg.add h'.reg
  tame := fun P p hp => (h.tame P p hp).add (h'.tame P p hp)
  axis hδ hx hy e := by
    simp only [Pi.add_apply, ContinuousLinearMap.map_add,
      h.axis hδ hx hy e, h'.axis hδ hx hy e]
  support hp he := by
    rw [Pi.add_apply, Prod.snd_add, h.support hp he, h'.support hp he, add_zero]
  guard hp ne := by
    by_contra e
    have a := not_ne_iff.mp (mt (h.guard hp) e)
    have b := not_ne_iff.mp (mt (h'.guard hp) e)
    exact ne (by rw [Pi.add_apply, ContinuousLinearMap.map_add, a, b, add_zero])
  div_vort hδ hx := div_sum_zero h h' hδ hx _ (h.div_vort hδ hx) (h'.div_vort hδ hx)
  div_tangent hδ hx := div_sum_zero h h' hδ hx _
    (h.div_tangent hδ hx) (h'.div_tangent hδ hx)

/-- Thin-vector bounds on total fields `w`, `m`. -/
structure Strip (T : Tube) (x v : AsymptoticVector3) (A : ℝ) : Prop where
  size : ‖v‖ ≤ T.radius x * A
  vert : ‖v 2‖ ≤ T.radius x * dn (-0.04) / T.depthCost x
  normal : ‖normal T x v‖ ≤ dn (-0.4)

lemma spin_piece {x : AsymptoticVector3} (r : T.Ready) (hx : x ∈ T.space)
    {b} (n : Nice T b) {A} (h : ‖b x‖ ≤ A) :
    ‖b x • O2.spin x‖ ≤ T.radius x * A := by
  by_cases e : b x = 0
  · rw [e, zero_smul, norm_zero]
    exact mul_nonneg (r.radius_pos hx).le ((norm_nonneg _).trans h)
  rw [norm_smul, O2.norm_spin, (n.support e).2.2, mul_comm]
  exact mul_le_mul_of_nonneg_left h (r.radius_pos hx).le

lemma strip_add {x v : AsymptoticVector3} (r : T.Ready) (hx : x ∈ T.space)
    (k : Narrow T x v) {b} (n : Nice T b)
    {A} (h : ‖b x‖ ≤ A) (a : dn (-0.04) ≤ A) :
    Strip T x (v + b x • O2.spin x) A where
  size := um_add
    (k.size.trans (mul_le_mul_of_nonneg_left a (r.radius_pos hx).le))
    (spin_piece r hx n h)
  vert := by simpa using k.vert
  normal := by rw [normal_add, normal_smul, normal_spin, smul_zero, add_zero]; exact k.normal

/-- Short name for dot notation. -/
abbrev SG := State.Good

namespace SG
variable (h : SG T s X)
include h

lemma adm : Admissible T s X := by
  rw [← sub_add_cancel X s.initial]
  exact admissible_add h.box.toAdmissible (initial_aux h.ready h.straight)

omit h [Params] in
lemma split {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (s : Straight) (L : Voxel →L[𝓡] Y) (p : Pair) :
    L (X p) = L ((X - s.initial) p) + L (s.initial p) := by
  rw [← ContinuousLinearMap.map_add, Pi.sub_apply, sub_add_cancel]

variable {p : Pair}

lemma shift_le (hp : p ∈ T.dom) : ‖shift (X p)‖ ≤ dn (-1.2) := by
  rw [split s, shift_ini, add_zero]
  exact h.box.shift hp

lemma disp_le (hp : p ∈ T.dom) : ‖disp (X p)‖ ≤ dn (-0.04) := by
  rw [split s, disp_ini, add_zero]
  exact h.box.disp hp

variable [FarApart]

lemma strip_w (hp : p ∈ T.dom) : Strip T p.2 (vort (X p)) (dn 1e-22) := by
  rw [split s, vort_ini]
  exact strip_add h.ready hp.2 (h.box.vort hp) h.straight.b
    (h.straight.b.bound _) (by trop [])

lemma strip_m (hp : p ∈ T.dom) : Strip T p.2 (tangent (X p)) 1 := by
  rw [split s, tangent_ini]
  exact strip_add h.ready hp.2 (h.box.tangent hp) h.straight.g (h.straight.guard _) (by trop [])

lemma tangent_le (hp : p ∈ T.dom) : ‖tangent (X p)‖ ≤ T.radius p.2 :=
  (h.strip_m hp).size.trans_eq (mul_one _)

lemma tangent_eq (hp : p ∈ T.dom) (e : ‖s.g p.2‖ = 1) :
    ‖tangent (X p)‖ = T.radius p.2 := by
  rw [split s, tangent_ini]
  have he : ‖s.g p.2 • O2.spin p.2‖ = T.radius p.2 := by
    rw [norm_smul, e, one_mul, O2.norm_spin]
    exact (h.straight.g.support (norm_pos_iff.mp (one_pos.trans_eq e.symm))).2.2
  apply um_eq he
  rw [add_sub_cancel_right]
  exact (h.box.tangent hp).size.trans_lt
    (mul_lt_of_lt_one_right (h.ready.radius_pos hp.2) (by trop []))

lemma weight_le (hp : p ∈ T.dom) : ‖weight (X p)‖ ≤ dn 1e-22 := by
  rw [split s, weight_ini]
  exact um_add ((h.box.weight hp).trans (by trop [])) (h.straight.a.bound _)

lemma bound (hp : p ∈ T.dom) : ‖X p‖ ≤ dn 1e-22 :=
  voxel_le ((h.shift_le hp).trans (by trop []))
    ((h.disp_le hp).trans (by trop []))
    ((h.strip_w hp).size.trans (mul_le_of_le_one_left (Real.exp_pos _).le
      (h.ready.ell_le hp.2.1)))
    ((h.tangent_le hp).trans ((h.ready.ell_le hp.2.1).trans (by trop [])))
    (h.weight_le hp)

lemma jet (hp : p ∈ T.dom) :
    JetBound (Metric.closedBall 0 (dn (-300))) X p (dn 1e-22) :=
  (tame_map h.adm.tame (fun _ => h.bound)).cjet region h.adm.reg.ni hp

end SG

/-! ### Plane-constant fields -/

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {g : Pair → Y} {δ : 𝓡} {x : AsymptoticVector3}

omit [Params] in
lemma plane_dirDerivWithin {g : AsymptoticVector3 → Y} (h : RegularOn g T.space)
    (e : ∀ x ∈ T.space, g (foot x) = g x) (hx : x ∈ T.space) (v : AsymptoticVector3) :
    dirDerivWithin univ v g x = dirDerivWithin univ (foot v) g (foot x) := by
  have ev : (g ∘ foot) =ᶠ[𝓝 x] g :=
    Eventually.mono (T.isOpen_space.mem_nhds hx) e
  rw [← dirDerivWithin_congr_near ev]
  have hfoot : foot x ∈ T.space := Tube.axis_mem hx
  exact (h.regAt (T.isOpen_space.mem_nhds hfoot)).cdr.cds_comp_clm foot [v]

/-- Fields constant on horizontal slices; here we get particularly
clean estimates via the tilt direction (no cost for horizontal
correction). Used for recentering. -/
structure Plane (T : Tube) (g : Pair → Y) : Prop where
  reg : RegularOn g T.dom
  tame : T.Tame g
  flat {δ : 𝓡} : δ ∈ phases → ∀ x ∈ T.space, g (δ, foot x) = g (δ, x)

lemma Plane.dirDerivWithin_factor (h : Plane T g) (hδ : δ ∈ phases) (hx : x ∈ T.space)
    (v w : AsymptoticVector3) (hw : w 2 = 1) :
    dirDerivWithin univ v (fun y => g (δ, y)) x =
      v 2 • dirDerivWithin univ w (fun y => g (δ, y)) x := by
  have a := plane_dirDerivWithin (reg_slice h.reg hδ) (h.flat hδ) hx
  rw [← dirDerivWithin_smul_dir, a v, a (_ • w), foot_apply, foot_apply (_ • w),
    Pi.smul_apply, hw, smul_eq_mul, mul_one]

variable [FarApart] [ModelVectorSpace Y Y₀]

lemma Plane.diff (h : Plane T g) (r : T.Ready) (v) :
    Plane T (fun p => dirDerivWithin univ v (fun y => g (p.1, y)) p.2) where
  reg := h.reg.sliceCds_right_open T.isOpen_dom [v]
  tame := tame_dirDerivWithin r h.reg h.tame v
  flat hδ x hx := by
    have fx : foot x ∈ T.space := Tube.axis_mem hx
    have e : foot (foot x) = foot x := by simp [foot_apply]
    dsimp only
    rw [plane_dirDerivWithin (reg_slice h.reg hδ) (h.flat hδ) fx v,
      plane_dirDerivWithin (reg_slice h.reg hδ) (h.flat hδ) hx v, e]

lemma Plane.dirDerivWithin_le (h : Plane T g) (r : T.Ready)
    {B} (hδ : δ ∈ phases) (hx : x ∈ T.space)
    (b : ∀ δ' ∈ phases, ∀ y, Peer T x y → ‖g (δ', y)‖ ≤ B) (v) :
    ‖dirDerivWithin univ v (fun y => g (δ, y)) x‖ ≤ ‖v 2‖ * (T.depth x * dn 1e-8 * B) := by
  rw [h.dirDerivWithin_factor hδ hx _ _ (tilt_vert r hx), norm_smul]
  exact mul_le_mul_of_nonneg_left (sharp r h.reg h.tame hδ hx b).tilt (norm_nonneg _)

lemma Plane.jet (h : Plane T g) (r : T.Ready)
    {B} (hδ : δ ∈ phases) (hx : x ∈ T.space)
    (b : ∀ δ' ∈ phases, ∀ y ∈ T.space, T.depth y = T.depth x → ‖g (δ', y)‖ ≤ B) :
    JetBound {v | ‖v 2‖ ≤ (T.depth x * dn 1e-8)⁻¹} (fun y => g (δ, y)) x B := by
  have nonneg := (norm_nonneg _).trans (b δ hδ x hx rfl)
  refine ⟨(reg_slice h.reg hδ).regAt (T.isOpen_space.mem_nhds hx), fun vs hv => ?_⟩
  induction vs using List.reverseRecOn generalizing g with
  | nil => exact b δ hδ x hx rfl
  | append_singleton vs v ih =>
    rw [cds_append, cds_singleton]
    refine ih (h.diff r v) ?_ (fun u hu => hv u (List.mem_append_left _ hu))
    intro δ' hδ' y hy e
    apply (h.dirDerivWithin_le r hδ' hy (B := B)
      (fun c hc z k => b c hc z k.mem (k.depth.trans e)) v).trans
    have hv' : ‖v 2‖ ≤ _ := hv v (by simp)
    rw [e]
    trop [hv', nonneg, r.charge_lb hx.1]

end

namespace SG
variable (h : SG T s X)
include h

lemma plane : Plane T (fun p => shift (X p)) where
  reg := h.adm.reg.clm _
  tame := fun P p hp => (Disc.const _).clm_apply (h.adm.tame P p hp)
  flat hδ _ hx := h.adm.axis hδ (Tube.axis_mem hx) hx rfl

variable [FarApart] {δ : 𝓡} {x : AsymptoticVector3}

lemma dirDerivWithin_shift (hδ : δ ∈ phases) (hx : x ∈ T.space) (v : AsymptoticVector3) :
    ‖dirDerivWithin univ v (fun y => shift (X (δ, y))) x‖ ≤ ‖v 2‖ * dn (-0.16) := by
  apply (h.plane.dirDerivWithin_le h.ready hδ hx (B := dn (-1.2))
    (fun _ hc _ k => h.shift_le ⟨hc, k.mem⟩) v).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  trop [levels h.ready hx]

end SG

/-! ### Working in good frames -/

/-- Short name for dot notation. -/
abbrev FG := Frame.Good

abbrev rephase (f : Frame) (δ : 𝓡) : Frame := { f with phase := δ }

/-- Restore joint phase and space dependence by rephasing. -/
abbrev joint {Y : Type} (f : Frame) (Q : Frame → AsymptoticVector3 → Y) (p : Pair) :=
  Q (rephase f p.1) p.2

variable {f : Frame}

/-- Regular and tame, for two-slot fields. -/
structure Strong {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] (f : Frame) (Q : Frame → AsymptoticVector3 → Y) : Prop where
  phase : f.phase ∈ phases
  reg : RegularOn (joint f Q) f.tube.dom
  tame : f.tube.Tame (joint f Q)

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

namespace Strong
variable {Q : Frame → AsymptoticVector3 → Y}

lemma slice (h : Strong f Q) : RegularOn (Q f) f.tube.space := reg_slice h.reg h.phase

lemma here (h : Strong f Q) {x} (hx : x ∈ f.tube.space) : RegularAt (Q f) x :=
  h.slice.regAt (f.tube.isOpen_space.mem_nhds hx)

end Strong

namespace FG
variable (h : FG f s) {x : AsymptoticVector3}
include h

lemma st : SG f.tube s f.state := h.state
lemma r : f.tube.Ready := h.state.ready
lemma straight : s.Good f.tube := h.state.straight
lemma adm : Admissible f.tube s f.state := h.st.adm

lemma vary {δ : 𝓡} (hδ : δ ∈ phases) : FG (rephase f δ) s :=
  ⟨h.st, h.stage, hδ⟩

lemma pair (hx : x ∈ f.tube.space) : (f.phase, x) ∈ f.tube.dom := ⟨h.phase, hx⟩

private lemma field [ModelVectorSpace Y Y₀] (L : Voxel →L[𝓡] Y) :
    Strong f (fun g x => L (g.state (g.phase, x))) where
  phase := h.phase
  reg := h.adm.reg.clm L
  tame P p hp := by
    have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    exact (Disc.const L).clm_apply (h.adm.tame P p hp)

lemma field_w : Strong f Frame.w := h.field vort
lemma field_m : Strong f Frame.m := h.field tangent
lemma field_a : Strong f Frame.a := h.field weight

lemma field_C : Strong f Frame.C :=
  ⟨h.phase, h.st.plane.reg, h.st.plane.tame⟩

lemma field_label : Strong f Frame.label where
  phase := h.phase
  reg := RegularOn.id.snd.add (h.field disp).reg
  tame P p hp := (move_disc h.r P hp.2).add ((h.field disp).tame P p hp)

lemma w_div (hx : x ∈ f.tube.space) : cdiv univ f.w x = 0 := h.adm.div_vort h.phase hx
lemma m_div (hx : x ∈ f.tube.space) : cdiv univ f.m x = 0 := h.adm.div_tangent h.phase hx

lemma null (hx : x ∈ f.tube.space) (e : x ∉ f.tube.marked) :
    f.w x = 0 ∧ f.m x = 0 ∧ f.a x = 0 :=
  (null_iff _).mp (h.adm.support (h.pair hx) e)

lemma guard (hx : x ∈ f.tube.space) : f.a x ≠ 0 → s.g x = 1 := h.adm.guard (h.pair hx)

lemma C_le (hx : x ∈ f.tube.space) : ‖f.C x‖ ≤ dn (-1.2) := h.st.shift_le (h.pair hx)

variable [FarApart]

lemma a_le (hx : x ∈ f.tube.space) : ‖f.a x‖ ≤ dn 1e-22 := h.st.weight_le (h.pair hx)

lemma label_le (hx : x ∈ f.tube.space) : ‖f.label x‖ ≤ 1 :=
  um_add (Tube.norm_le_one hx) ((h.st.disp_le (h.pair hx)).trans (by trop []))

lemma strip_w (hx : x ∈ f.tube.space) : Strip f.tube x (f.w x) (dn 1e-22) :=
  h.st.strip_w (h.pair hx)
lemma strip_m (hx : x ∈ f.tube.space) : Strip f.tube x (f.m x) 1 :=
  h.st.strip_m (h.pair hx)

lemma m_eq (hx : x ∈ f.tube.space) (e : s.g x = 1) : ‖f.m x‖ = f.tube.radius x :=
  h.st.tangent_eq (h.pair hx) ((congrArg norm e).trans norm_one)

end FG

end

/-!
## Geometry of the recentered chart
-/

section

/-- Underlying stage map, before recentering. -/
abbrev Ymap (g : Frame) (y : AsymptoticVector3) := g.stage.Y (g.phase, y)
abbrev K (g : Frame) := jacobianWithin univ (Ymap g)
abbrev stretch (g : Frame) (x : AsymptoticVector3) := g.stage.stretch (g.phase, x)

namespace FG
variable [Params] {f : Frame} {s : Straight} (h : FG f s)
variable {x y : AsymptoticVector3}
include h

lemma C_flat (hx : x ∈ f.tube.space) (hy : y ∈ f.tube.space) (e : x 2 = y 2) :
    f.C x = f.C y := h.adm.axis h.phase hx hy e

lemma reg_shift : RegularOn f.shiftX f.tube.space :=
  RegularOn.id.add (h.field_C.slice.clm inj2)

lemma at_shift (hx : x ∈ f.tube.space) : RegularAt f.shiftX x :=
  h.reg_shift.regAt (f.tube.isOpen_space.mem_nhds hx)

lemma reg_Y : RegularOn (Ymap f) f.tube.space := reg_slice h.stage.reg h.phase

lemma at_Y (hx : x ∈ f.tube.space) : RegularAt (Ymap f) x :=
  h.reg_Y.regAt (f.tube.isOpen_space.mem_nhds hx)

lemma shift_dirDerivWithin (hx : x ∈ f.tube.space) (v : AsymptoticVector3) :
    dirDerivWithin univ v f.shiftX x =
      v + v 2 • inj2 (dirDerivWithin univ (asymptoticUnitVec 2) f.C x) := by
  have E : dirDerivWithin univ v f.C x = v 2 • dirDerivWithin univ (asymptoticUnitVec 2) f.C x :=
    h.st.plane.dirDerivWithin_factor h.phase hx v _ (by simp [asymptoticUnitVec])
  calc
    _ = v + inj2 (dirDerivWithin univ v f.C x) :=
      (HasRegularDerivAlongAt.id.add (((h.field_C.here hx).cdat v).clm inj2)).eqn
    _ = _ := by rw [E, ContinuousLinearMap.map_smul]

lemma shift_det (hx : x ∈ f.tube.space) : (jacobianWithin univ f.shiftX x).det = 1 := by
  simp [Matrix.det_fin_three, jacobianWithin_apply, h.shift_dirDerivWithin hx, asymptoticUnitVec]

lemma stretch_lb (hx : x ∈ f.tube.space) : 1 ≤ stretch f x := h.stage.stretch_lb (h.pair hx)
lemma stretch_le (hx : x ∈ f.tube.space) : stretch f x ≤ f.tube.depth x :=
  h.stage.stretch_le (h.pair hx)
lemma width_lb (hx : x ∈ f.tube.space) : 1 ≤ f.width x :=
  (Real.sqrt_one.ge.trans (Real.sqrt_le_sqrt (h.stretch_lb hx)))
lemma width_pos (hx : x ∈ f.tube.space) : 0 < f.width x :=
  zero_lt_one.trans_le (h.width_lb hx)
lemma width_sq (hx : x ∈ f.tube.space) : f.width x ^ 2 = stretch f x :=
  Real.sq_sqrt (zero_le_one.trans (h.stretch_lb hx))

lemma stats (hx : x ∈ f.tube.space) :
    1 ≤ f.width x ∧ 1 ≤ stretch f x ∧ stretch f x ≤ f.tube.depth x ∧
    f.width x ^ 2 = stretch f x :=
  ⟨h.width_lb hx, h.stretch_lb hx, h.stretch_le hx, h.width_sq hx⟩

lemma cost_le_stretch (hx : x ∈ f.tube.space) (i : Fin 3) :
    (if i = 2 then stretch f x else (f.width x)⁻¹) ≤ stretch f x := by
  split
  · exact le_rfl
  exact (inv_le_one_of_one_le₀ (h.width_lb hx)).trans (h.stretch_lb hx)

lemma K_norm (hx : x ∈ f.tube.space) : ‖K f x‖ = stretch f x := by
  have b := norm_mulVec_le (K f x) (asymptoticUnitVec 2)
  rw [norm_asymptoticUnitVec, mul_one, jacobianWithin_mulVec] at b
  refine le_antisymm (norm_matrix_le_iff_asymptoticUnitVec.mpr fun i => ?_) b
  rw [jacobianWithin_mulVec]
  exact (h.stage.column_jet i (h.pair hx)).norm.trans (h.cost_le_stretch hx i)

variable [FarApart]

lemma C_lt (hx : x ∈ f.tube.space) : ‖f.C x‖ < 1 :=
  (h.C_le hx).trans_lt (by trop [])

lemma C_lip (hx : x ∈ f.tube.space) (hy : y ∈ f.tube.space) :
    ‖f.C x - f.C y‖ ≤ dn (-0.1) * ‖x 2 - y 2‖ := by
  rw [← h.C_flat (Tube.axis_mem hx) hx rfl, ← h.C_flat (Tube.axis_mem hy) hy rfl]
  have m : ∀ t ∈ Icc (0 : 𝓡) 1, mk3 0 (y 2) + t • (mk3 0 (x 2) - mk3 0 (y 2)) ∈ f.tube.space := by
    intro t ht
    rw [← mk3_sub, ← mk3_smul, ← mk3_add, sub_self, smul_zero, add_zero]
    have c : Convex 𝓡 axial := axial_ordConnected.convex
    exact f.tube.space_axis (c.add_smul_sub_mem hy.1 hx.1 ht)
  refine h.field_C.slice.step_to f.tube.isOpen_space m fun t ht =>
    (h.st.dirDerivWithin_shift h.phase (m t ht) _).trans ?_
  rw [Pi.sub_apply, mk3_two, mk3_two]
  trop []

lemma shift_mem (hx : x ∈ f.tube.space) : f.shiftX x ∈ f.tube.space :=
  Tube.space_add_hor hx (h.C_lt hx)

lemma shift_iso (hx : x ∈ f.tube.space) (hy : y ∈ f.tube.space) :
    ‖f.shiftX x - f.shiftX y‖ = ‖x - y‖ := by
  rw [Frame.shiftX, Frame.shiftX, add_sub_add_comm, ← map_sub]
  have : ‖x 2 - y 2‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) 2
  trop [h.C_lip hx hy, this]

lemma shift_ortho (hx : x ∈ f.tube.space) : Ortho (jacobianWithin univ f.shiftX x) :=
  iso_ortho (h.at_shift hx) (Eventually.mono (f.tube.isOpen_space.mem_nhds hx)
    fun _ hy => h.shift_iso hy hx)

lemma bij_shiftX : BijOn f.shiftX f.tube.space f.tube.space := by
  refine ⟨fun _ => h.shift_mem, fun x hx y hy e => ?_, ?_⟩
  · simpa [e, sub_eq_zero] using (h.shift_iso hx hy).symm
  intro y hy
  have hx := Tube.space_add_hor hy (v := -f.C y) (by rw [norm_neg]; exact h.C_lt hy)
  refine ⟨_, hx, ?_⟩
  rw [Frame.shiftX, h.C_flat hx hy (by simp), map_neg, neg_add_cancel_right]

lemma reg_S : RegularOn f.S f.tube.space :=
  h.reg_Y.comp h.reg_shift h.bij_shiftX.1

lemma at_S (hx : x ∈ f.tube.space) : RegularAt f.S x :=
  h.reg_S.regAt (f.tube.isOpen_space.mem_nhds hx)

lemma S_pair (hx : x ∈ f.tube.space) (hy : y ∈ f.tube.space) :
    ‖f.S x - f.S y‖ = ‖Ymap f x - Ymap f y‖ :=
  h.stage.translate h.phase hx hy (h.C_lt hx) (h.C_lt hy) (h.C_lip hx hy)

lemma sep (hx : x ∈ f.tube.space) (hy : y ∈ f.tube.space) :
    ‖x - y‖ ≤ f.tube.depth x ^ 2 * ‖f.S x - f.S y‖ := by
  rw [h.S_pair hx hy]
  exact h.stage.sep h.phase hx hy

lemma inj_S : InjOn f.S f.tube.space := by
  intro x hx y hy e
  simpa [e, sub_eq_zero] using h.sep hx hy

lemma norm_S (hx : x ∈ f.tube.space) : ‖f.S x‖ ≤ 1 :=
  (h.stage.jet (h.pair (h.shift_mem hx))).norm

lemma J_expr (hx : x ∈ f.tube.space) :
    f.J x = K f (f.shiftX x) * jacobianWithin univ f.shiftX x :=
  jacobianWithin_comp (h.at_Y (h.shift_mem hx)).diff (h.at_shift hx).diff

lemma det (hx : x ∈ f.tube.space) : (f.J x).det = 1 := by
  rw [h.J_expr hx, Matrix.det_mul, h.shift_det hx, mul_one]
  exact h.stage.det h.phase (h.shift_mem hx)

lemma unit (hx : x ∈ f.tube.space) : IsUnit (f.J x).det := by rw [h.det hx]; exact isUnit_one

lemma J_norm (hx : x ∈ f.tube.space) : ‖f.J x‖ = stretch f x :=
  (pair_jac (h.at_S hx) (h.at_Y hx) (Eventually.mono (f.tube.isOpen_space.mem_nhds hx)
    fun _ hy => h.S_pair hy hx)).trans (h.K_norm hx)

lemma norm_J (hx : x ∈ f.tube.space) : ‖f.J x‖ ≤ dn 1.03 :=
  (h.J_norm hx).trans_le ((h.stretch_le hx).trans (h.r.charge_le hx.1))

/-- No stretch change under recentering. Compare the two Jacobians
(K before recentering vs J after): at the same point, norm unchanged
since it is detected by pair distances (`J_norm`); on corresponding
points, also unchanged since the shift is isometric. -/
lemma shift_stretch (hx : x ∈ f.tube.space) : stretch f (f.shiftX x) = stretch f x := by
  rw [← h.K_norm (h.shift_mem hx), ← h.J_norm hx, h.J_expr hx, (h.shift_ortho hx).mul_right]

lemma shift_width (hx : x ∈ f.tube.space) : f.width (f.shiftX x) = f.width x :=
  congrArg Real.sqrt (h.shift_stretch hx)

end FG

end

end HarmonicTransfer.BufferedCylinder.Dynamics

end

end OAI.MathematicalPhysics.NavierStokes
