module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MarkGeometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Run -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.BracketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Twist

-- internal

/-!
# Low slot dynamics and recovery of the mark

By covariance of the characteristic drive, the equations for a ray and
its two distinguished angular tangents (modulo radial) correspond exactly
to the value and two angular derivatives of the contact vector field,
plus a radial equation on the ray. Thus a differentiable frame tracking
a mark automatically solves the lowest slot equations.

Conversely a periodic frame solution gives the ray and distinguished tangents.
Lift the latter to full slow vectors by solving scalar radial equations.
Exact Floquet rates at frame level are essential there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

open scoped Accelerate FastAdditive
set_option autoImplicit false
noncomputable section

open Extensions

open Cyl _root_.Filter Topology

variable {c : Config}

-- begin internal

namespace FrameAux
open scoped Est

/-! ### The chart into phase space (fixed dilation factor `s`) -/

abbrev Ph := Ray.Phase 3

def dir (i : Fin 2) : Stage := axis Stage (.inl i.succ)
def chart (s : ℝ) (p : Frame c × Stage) : Ph :=
  dilMap s (p.1.1.cot (lift p.2))
def base (s : ℝ) (z : Frame c) := chart s (z, pole)
def vec (s : ℝ) (z : Frame c) (i : Fin 2) := dilMap s (z.1.rayTangent i)

section chart
variable {z : Frame c} (hz : z.1.Valid) (s : ℝ)
include hz

lemma neg {s : ℝ} (hs : 0 < s) : (base s z).2 0 < 0 := mul_neg_of_pos_of_neg hs hz.ray_neg
lemma ne {s : ℝ} (hs : 0 < s) : (base s z).2 ≠ 0 := fun e => (neg hz hs).ne (congrFun e 0)
lemma vertical (i) : (vec s z i).2 0 = 0 :=
  show s * (z.1.rayTangent i).2 0 = 0 from by rw [tangent_vert hz, mul_zero]

lemma raw_reg (u) : CAt ⊤ (fun p => p.1.1.cot (lift p.2)) (z, u) :=
  CAt.thenPost (by unfold lift; est : CAt ⊤ (fun p => (p.1.1, lift p.2)) (z, u))
    (hz.smooth_cot _)

lemma chart_reg (u) : CAt ⊤ (chart s) (z, u) :=
  CAt.thenPost (raw_reg hz u) (dilMap s).contDiff.contDiffAt

lemma dvec (i) : fderiv ℝ (chart s) (z, pole) (0, dir i) = vec s z i := by
  have a := Run.line pole (dir i)
  have b : Run 0 (fun t => lift (pole + t • dir i)) (lift pole) (axis Ph (.inl i.succ)) := by
    apply (Run.line _ _).cong
    filter_upwards with t
    apply Prod.ext <;> simp [lift, dir]
  have h : CAt ⊤ z.1.cot (lift pole) := (hz.smooth_cot _).right
  exact (((Run.const z).pair a).map ((chart_reg hz s pole).diff le_top)).der.unique
    ((b.map (h.diff le_top)).clm _).der

/-- Independence of the stage tangent and the radial direction. -/
lemma transverse {s : ℝ} (hs : 0 < s) (v : Stage) (r : ℝ) :
    fderiv ℝ (chart s) (z, pole) (0, v) + r • radialMap (chart s (z, pole)) = 0 ↔ v = 0 ∧ r = 0 := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rw [zero_smul, add_zero]; exact map_zero _⟩
  have diff := (chart_reg hz s pole).diff le_top
  obtain ⟨x, θ⟩ := v
  let J := jac z.1.fwd focus
  have hJ : J.det ≠ 0 := (hz.fwd_det focus).ne'
  have hx : x = 0 := by
    -- First component isolates the chart position derivative.
    have a := (((Run.const z).pair (Run.line pole (x, θ))).map diff).der.fst_val
    refine Mat.det_ne_iff.mp hJ ?_
    unfold J
    rw [jac_mv, jac_mv, map_zero,
      ← a.unique (((hz.fwd_reg focus).diff le_top).along_line x)]
    simpa [radialMap_eq] using congrArg Prod.fst h
  subst x
  let B := J.inv.tp
  -- Now differentiate a pure momentum variation at fixed focus.
  have c := Run.line 0 θ
  have a := (((Run.const z).pair ((Run.const focus).pair c)).map diff).der.snd_val
  have b := (B.clm.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const _ 1).xcons c.der).neg).const_smul s
  rw [Mat.clm_apply] at b
  have d : -X.cons 0 θ + r • (-X.cons 1 0) = 0 := by
    have e : B.det ≠ 0 := by simpa [B, Mat.det_tp, Mat.det_inv] using hJ
    refine Mat.det_ne_iff.mp e (smul_right_injective _ hs.ne' ?_)
    dsimp only
    rw [Mat.mv_add, Mat.mv_smul, smul_add, smul_comm s r, ← a.unique b,
      Mat.mv_zero, smul_zero]
    exact congrArg Prod.snd h
  have hr : r = 0 := by simpa using congrFun d 0
  have : θ = 0 := by simpa [hr] using congrArg X.tail d
  exact ⟨by rw [this]; rfl, hr⟩

lemma vec_reg (i) :
    CAt ⊤ (fun p => vec p.1 p.2 i) (s, z) := by
  have h := CAt.thenPost (by est : CAt ⊤ (fun p => p.2.1) (s, z))
    (((hz.smooth_cot (lift pole)).pd_snd (.inl i.succ) le_top).left)
  exact h.fst.prodMk (contDiffAt_fst.smul h.snd)

lemma base_reg :
    CAt ⊤ (fun p => base p.1 p.2) (s, z) :=
  let h := CAt.thenPost (by est : CAt ⊤ (fun p => (p.2, pole)) (s, z)) (raw_reg hz pole)
  h.fst.prodMk (contDiffAt_fst.smul h.snd)

end chart

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {t} {f : ℝ → E} {x dx}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Run.smul {a : ℝ → ℝ} {r dr} (h : Run t a r dr) (g : Run t f x dx) :
    Run t (fun u => a u • f u) (r • x) (r • dx + dr • x) := by
  rw [← h.eq, ← g.eq]
  exact Run.here (h.der.fun_smul g.der)

/-- Exchange time and transverse differentiation of a chart. `f` is the path
in time; `g` the transverse variation, along which velocity `w` varies. -/
lemma exchange {C : E → F} (hC : CAt 2 C x)
    (hf : Run t f x dx) {s} {g : ℝ → E} {v} (hg : Run s g x v)
    {w : ℝ → E} {dw} (hw : Run s w dx dw)
    {b} (hb : HasDerivAt (fun r => fderiv ℝ C (g r) (w r)) b s) :
    HasDerivAt (fun r => fderiv ℝ C (f r) v) (b - fderiv ℝ C x dw) t := by
  have d := (hC.fderiv_c le_rfl).diff1
  have h := (hg.map d).der.clm_apply hw.der
  rw [hb.unique h, hw.eq, hg.eq, add_sub_cancel_right,
    hC.isSymmSndFDerivAt (by simp) v dx]
  exact ((hf.map d).clm (.apply ℝ F v)).der

lemma der_iff (h : HasDerivAt f dx t) (v : E) : HasDerivAt f v t ↔ v = dx :=
  ⟨fun k => k.unique h, fun e => e.symm ▸ h⟩

lemma slow_smul {A : E →L[ℝ] E} {b : ℝ} (h : HasDerivAt f (A (f t) - b • f t) t) (s : ℝ) :
    HasDerivAt (fun u => s • f u) (A (s • f t) - b • s • f t) t := by
  rw [map_smul, smul_comm b, ← smul_sub]
  exact h.const_smul s

end

lemma drift_reg {h : Stage → ℝ} (hh : CAt 2 h pole) : CAt 1 (drift h) pole := by
  have hp (i) := hh.pd i (l := 1) le_rfl
  unfold drift
  dsimp only
  est

/-! ### Covariance, evaluated on a moving frame -/

def defect (h : Stage → ℝ) (κ : ℝ) (u : Stage) := κ - pd (.inl 0) h u
structure Centered (h : Stage → ℝ) (κ : ℝ) : Prop where
  zero : drift h pole = 0
  rate : defect h κ pole = 0

variable {z : ℝ → Frame c} {g : GField}
section motion
variable {t s : ℝ} {w : Frame c}
  (hz : (z t).1.Valid) (hg : TemporalAt 2 g ((z t).1.event t))
  (hs : 0 < s)

local notation "H" => Frame.h (z t) w g t

include hz hg hs
lemma covariance (κ : ℝ) :
    ∀ᶠ u in 𝓝 pole,
      drive g κ t (chart s (z t, u)) =
        fderiv ℝ (chart s) (z t, u) (w, drift H u) +
          defect H κ u • radialMap (chart s (z t, u)) := by
  have hc : CAt ⊤ (fun u : Stage => X.cons t ((z t).1.fwd u.1)) pole := by
    est [hz.fwd_reg]
  filter_upwards [hc.continuousAt.eventually (hg.eventually (by simp))] with u hu
  have c := Frame.drive_cot hz w κ u (hu.of_le (by norm_num))
  unfold chart
  rw [fderiv_clm _ ((raw_reg hz u).diff le_top)]
  rw [dilMap_eq, drive_dil _ _ _ _ hs, c, ← dilMap_eq, map_add]
  refine congrArg₂ (·+·) rfl ?_
  apply Prod.ext
  · simp [radialMap_eq, dilMap_eq, Ray.dil]
  · exact smul_comm s (defect H κ u) ((z t).1.cot (lift u)).2

variable {κ : ℝ} (dz : HasDerivAt z w t)
include dz
lemma centered_iff :
    Centered H κ ↔ HasDerivAt (fun u => base s (z u)) (drive g κ t (base s (z t))) t := by
  have ha := (((Run.here dz).pair (Run.const pole)).map ((chart_reg hz s pole).diff le_top)).der
  unfold base
  rw [der_iff ha,
    (covariance (w := w) hz hg hs κ).self_of_nhds,
    show (w, drift H pole) = (w, 0) + (0, drift H pole) by simp,
    map_add, add_assoc, add_eq_left, transverse hz hs]
  exact ⟨fun h => ⟨h.zero, h.rate⟩, fun h => ⟨h.1, h.2⟩⟩

lemma vec_motion (ct : Centered H κ) (i) :
    let q := base s (z t)
    let A := fderiv ℝ (drive g κ t) q
    let f := pd (.inl i.succ) (defect H κ) pole
    let d := pd (.inl i.succ) (drift H) pole
    HasDerivAt (fun u => vec s (z u) i)
      (A (vec s (z t) i) - f • radialMap q - fderiv ℝ (chart s) (z t, pole) (0, d)) t := by
  intro q A f d
  have reg := chart_reg hz s pole
  have hh := Frame.h_reg hz w hg
  have hf : CAt 1 (defect H κ) pole := contDiffAt_const.sub (hh.pd _ le_rfl)

  -- Differentiate covariance in the stage direction
  have a := Run.line pole (dir i)
  have b := (Run.const (z t)).pair a
  have u := b.map (reg.diff le_top)
  rw [dvec hz] at u
  have l := u.map (drive_diff hg (ne hz hs) κ)
  have r := ((a.map hf.diff1).smul (u.clm radialMap)).der
  rw [ct.rate, zero_smul, zero_add] at r
  have v := (Run.const w).pair (a.map (drift_reg hh).diff1)
  rw [ct.zero] at v
  have e := exchange (reg.lower le_top) ((Run.here dz).pair (Run.const pole)) b v
    ((l.der.sub r).congr_of_eventuallyEq (by
      filter_upwards [a.tend.eventually (covariance (w := w) hz hg hs κ)] with _ h
      exact (sub_eq_iff_eq_add.mpr h).symm))
  refine e.congr_of_eventuallyEq ?_
  filter_upwards [dz.continuousAt.fst.eventually hz.eventually] with v hv
  exact (dvec hv s i).symm

/-- Equation for a full slow vector decomposed into its stage-tangent and
radial parts. -/
lemma slow_iff (ct : Centered H κ) (i) (b : ℝ) {r : ℝ → ℝ} {dr} (hr : HasDerivAt r dr t) :
    let f := pd (.inl i.succ) (defect H κ) pole
    let d := pd (.inl i.succ) (drift H) pole
    let X (u) := vec s (z u) i + r u • radialMap (base s (z u))
    let A := fderiv ℝ (drive g κ t) (base s (z t))
    HasDerivAt X (A (X t) - b • X t) t ↔ d = b • dir i ∧ dr = -b * r t + f := by
  intro f d X A
  let q := base s (z t)
  let R := radialMap q
  let D := fderiv ℝ (chart s) (z t, pole)
  let V := vec s (z t) i
  have ha := (centered_iff hz hg hs dz).mp ct
  have rad : A R = radialMap (drive g κ t q) :=
    fderiv_drive_radial hg (ne hz hs) _
  have rr := (Run.here ha).clm radialMap
  rw [← rad] at rr
  have hd : HasDerivAt X (A V - f • R - D (0, d) + (r t • A R + dr • R)) t :=
    (vec_motion hz hg hs dz ct i).add ((Run.here hr).smul rr).der

  have e : D (0, dir i) = V := dvec hz s i
  have err : A (X t) - b • X t - (A V - f • R - D (0, d) + (r t • A R + dr • R)) =
      D (0, d - b • dir i) + (-b * r t + f - dr) • R := by
    rw [show X t = V + r t • R from rfl,
      show (0, d - b • dir i) = ((0, d) : Frame c × Stage) - b • (0, dir i) by simp,
      map_sub, map_smul, e, map_add, map_smul]
    module
  rw [der_iff hd, ← sub_eq_zero, err]
  exact (transverse hz hs _ _).trans (and_congr sub_eq_zero (sub_eq_zero.trans eq_comm))

/-- Read off the radial coupling using the vertical momentum component.
This avoids any derivative loss in the recovery and continuity argument. -/
lemma coupling (ct : Centered H κ) (i) (b : ℝ)
    (dd : pd (.inl i.succ) (drift H) pole = b • dir i) :
    let V := vec s (z t) i
    let q := base s (z t)
    let A := fderiv ℝ (drive g κ t) q
    (A V - b • V).2 0 / q.2 0 = pd (.inl i.succ) (defect H κ) pole := by
  intro V q A
  let f := pd (.inl i.succ) (defect H κ) pole
  have e := vec_motion hz hg hs dz ct i
  dsimp only at e
  rw [dd, show ((0, b • dir i) : Frame c × Stage) = b • (0, dir i) by simp,
    map_smul, dvec hz, sub_right_comm] at e
  have zero : (A V - b • V).2 0 - f * q.2 0 = 0 := by
    refine (hasDerivAt_pi.mp e.snd_val 0).unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq ?_)
    filter_upwards [dz.continuousAt.fst.eventually hz.eventually] with u hu
    exact vertical hu s i
  exact (div_eq_iff (neg hz hs).ne).mpr (sub_eq_zero.mp zero)

end motion

/-! ### Reading off low slots -/

section low
open scoped PD
variable {h : Stage → ℝ} {v : Rates}
  (hh : CAt 2 h pole) (ct : Centered h v.κ)
  (dd : ∀ i : Fin 2, pd (.inl i.succ) (drift h) pole = v.b i • dir i)

lemma slice (x : X 2) :
    drift h (angleSlice x) =
      (X.cons (h (angleSlice x)) (fun i => pd (.inr i) h (angleSlice x)),
        fun i => - pd (.inl i.succ) h (angleSlice x)) := by
  simp [drift, angleSlice]

include hh
lemma slice_pd (j : Fin 2) :
    pd j (h ∘ angleSlice) =ᶠ[𝓝 0] (fun x => - (drift h (angleSlice x)).2 j) := by
  rw [← angleSlice_zero] at hh
  filter_upwards [(angleSlice_reg 0).continuousAt.eventually
    (hh.eventually (by simp))] with x hx
  rw [slice, Function.comp_def,
    pd_chain _ (CAt.diff hx (by norm_num)) ((angleSlice_reg x).diff le_top), pd_angleSlice]
  exact (neg_neg _).symm

lemma dslice : CAt 1 (drift h ∘ angleSlice) 0 :=
  CAt.thenPost ((angleSlice_reg 0).lower le_top) (by rw [angleSlice_zero]; exact drift_reg hh)

include dd
lemma dslice_pd (i : Fin 2) :
    pd i (drift h ∘ angleSlice) 0 = v.b i • dir i := by
  rw [Function.comp_def, pd_chain i (by rw [angleSlice_zero]; exact (drift_reg hh).diff1)
    ((angleSlice_reg 0).diff le_top), pd_angleSlice, angleSlice_zero]
  exact dd i

include ct
lemma low_pure (w : List (Fin 2)) (hw : w.length ≤ 2) :
    pds w (h ∘ angleSlice) 0 = 0 := by
  match w with
  | [] =>
    have e : (drift h (angleSlice 0)).1 0 = 0 := by rw [angleSlice_zero, ct.zero]; rfl
    rw [slice] at e
    simp only [X.cons_zero] at e
    exact e
  | [i] =>
    change pd i (h ∘ angleSlice) _ = _
    simpa [ct.zero] using (slice_pd hh i).self_of_nhds
  | [i, j] =>
    change pd i (pd j (h ∘ angleSlice)) _ = _
    rw [pd_congr _ (slice_pd hh j)]
    let D := drift h ∘ angleSlice
    have hd : CAt 1 D 0 := dslice hh
    change pd i (fun x => -(D x).2 j) 0 = _
    pdiff
    simp [D, dslice_pd hh dd, dir]
  | _::_::_::_ => simp at hw

lemma low_ang (i : Fin 2) (w : List (Fin 2)) (hw : w.length ≤ 1) :
    pds w (pd (.inr i) h ∘ angleSlice) 0 = if w = [i] then v.b i else 0 := by
  let D := drift h ∘ angleSlice
  have hd : CAt 1 D 0 := dslice hh
  rw [show pd (.inr i) h ∘ angleSlice = fun x => (D x).1 i.succ by
    funext x; simp [D, slice]]
  match w with
  | [] => simp [D, ct.zero]
  | [j] =>
    change pd j (fun x => (D x).1 i.succ) 0 = _
    pdiff
    by_cases e : i = j
    · subst i; simp [D, dslice_pd hh dd, dir]
    · simp [D, dslice_pd hh dd, dir, e, Ne.symm e]
  | _::_::_ => simp at hw

lemma low_read (k : Key c) (hk : Row.height (some k) < 6) :
    read c h k = (target c v).1 k := by
  cases k with
  | vert =>
    rw [target_vert]
    exact (sub_eq_zero.mp ct.rate).symm
  | pure a =>
    rw [target_pure]
    change 2 * a.deg < _ at hk
    exact low_pure hh ct dd a.list (by rw [a.length_list]; omega)
  | angular i a =>
    rw [target_angular]
    change 2 * a.deg + 3 < _ at hk
    exact low_ang hh ct dd i a.list (by rw [a.length_list]; omega)

end low

end FrameAux

open FrameAux

-- end internal

variable {g : GField} {L : ℝ} {m : Mark} {z : ℝ → Frame c} {v : Rates}

/-- A differentiable frame tracking a mark solves the equations in all low slots. -/
public theorem Tracks.error (trk : Tracks m z) (hm : IsMark g L m)
    (dom : FrameDomain c g L) (vz : ∀ t, (z t).Valid)
    (dz : Differentiable ℝ z) (t : ℝ) (r : Row c) (hr : r.height < 6) :
    r.get ((z t).error (deriv z t) g m.v t) = 0 := /-impl-/ by
  change ∀ t, (z t).1.Valid at vz
  let s := (z 0).1.slope
  let h := (z t).h (deriv z t) g t
  have hs : 0 < s := (vz 0).pos
  have hz := vz t
  have hg := (dom.good _ (hz.event_mem t)).of_le (j := 2) le_add_self
  have dw := (dz t).hasDerivAt
  have he : m.z = fun u => base s (z u) := funext trk.ray

  -- Apply the correspondence: the slow vector decomposes with radial coefficient
  -- found by reading off the vertical momentum component (zero on `vec`).
  have ct : Centered h m.v.κ :=
    (centered_iff hz hg hs dw).mpr (by simpa only [he] using hm.deriv_z t)
  have dd (i : Fin 2) : pd (.inl i.succ) (drift h) pole = m.v.b i • dir i := by
    let a := (z 0).1.axes i i
    let X u := a • m.slow i u
    have dX : HasDerivAt X
        (fderiv ℝ (drive g m.v.κ t) (m.z t) (X t) - m.v.b i • X t) t :=
      slow_smul (hm.deriv_slow i t) a
    let rad u := (X u).2 0 / (m.z u).2 0
    have dr := (hasDerivAt_pi.mp dX.snd_val 0).div
      (hasDerivAt_pi.mp (hm.deriv_z t).snd_val 0) (hm.neg t).ne
    have ex : X = fun u => vec s (z u) i + rad u • radialMap (base s (z u)) := by
      funext u
      obtain ⟨r, e⟩ := trk.slow i u
      change X u = vec s (z u) i + _ at e
      have er : rad u = r := by
        apply (div_eq_iff (hm.neg u).ne).mpr
        rw [e]
        simp [vertical (vz u)]
      rw [er, e, he]
      simp [radialMap_eq]
    rw [ex, he] at dX
    exact ((slow_iff hz hg hs dw ct i _ (r := rad) dr).mp dX).1

  cases r with
  | none =>
    have hd := hm.deriv_angle t
    rw [funext trk.angle, trk.ray t, spin_dil g t hz.ray_neg.ne hs] at hd
    change spin g t (z t).1.ray - (deriv z t).2 - m.v.ω = 0
    rw [(dw.snd_val.sub_const (z 0).2).unique hd]
    ring
  | some k =>
    change read c h k - (target c m.v).1 k = 0
    exact sub_eq_zero.mpr (low_read (Frame.h_reg hz _ hg) ct dd k hr)

/-! ### Recovering a mark -/

-- begin internal

namespace FrameAux.Recover

variable (z : ℝ → Frame c)
def scale := (z 0).1.slope
def axisSize (i : Fin 2) := (z 0).1.axes i i
def angle (t : ℝ) := (z t).2 - (z 0).2
def seed (t : ℝ) : Squad :=
  (base (scale z) (z t), vec (scale z) (z t), angle z t)

/-- Read off the radial correction force from the metric and tangents. -/
def force (g : GField) (v : Rates) (i : Fin 2) (t : ℝ) :=
  ((Squad.field g v t (seed z t)).2.1 i).2 0 / (seed z t).1.2 0

def tangent (i : Fin 2) (r : ℝ → ℝ) (t : ℝ) :=
  (seed z t).2.1 i + r t • radialMap (seed z t).1

def mark (v : Rates) (r : Fin 2 → ℝ → ℝ) : Mark :=
  ⟨v, fun t => ((seed z t).1, fun i => (axisSize z i)⁻¹ • tangent z i (r i) t, angle z t)⟩

variable {z : ℝ → Frame c} {v : Rates}
structure OK (z : ℝ → Frame c) (g : GField) (L : ℝ) (v : Rates) : Prop extends Framed g L v z where
  dom : MarkDomain g L
  one : 1 ≤ c.N
  high : ∀ t, TemporalAt ((c.N : ℕ∞) + 2) g ((z t).1.event t)
  tight : ∀ t, TightFrame (z t)

namespace OK
variable (h : OK z g L v)
include h

lemma hz (t) : (z t).1.Valid := h.valid t
lemma hs : 0 < scale z := (h.hz 0).pos
lemma size (i) : 0 < axisSize z i := (h.hz 0).axes_pos i

lemma negative (t) : (seed z t).1.2 0 < 0 := neg (h.hz t) h.hs
lemma mem (t) : (z t).1.event t ∈ tube 0.3 := (h.hz t).event_mem t

lemma hg (t) : TemporalAt 2 g ((z t).1.event t) :=
  (h.dom.good _ (h.mem t)).of_le (by norm_num)

lemma seed_periodic : Function.Periodic (seed z) L := by
  intro t
  simp [seed, angle, h.periodic t]

lemma force_periodic (i) : Function.Periodic (force z g v i) L := by
  intro t
  rw [force, h.seed_periodic t, h.dom.periodic.field v t]
  rfl

lemma seed_cont (t) : ContinuousAt (seed z) t := by
  have cz := (h.deriv t).continuousAt
  refine ContinuousAt.prodMk ?_ ((continuousAt_pi.mpr fun i => ?_).prodMk
    (cz.snd.sub continuousAt_const))
  · exact (base_reg (h.hz t) (scale z)).continuousAt.comp
      (f := fun u => (scale z, z u)) (continuousAt_const.prodMk cz)
  · exact (vec_reg (h.hz t) (scale z) i).continuousAt.comp
      (f := fun u => (scale z, z u)) (continuousAt_const.prodMk cz)

lemma force_cont (i) : Continuous (force z g v i) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hc := Squad.field_cAt (k := 0) (by simpa using! (h.hg t).smooth)
    (h.hg t).temporal (a := seed z t) (h.negative t).ne v
  have cs := h.seed_cont t
  have cf := hc.continuousAt.comp (f := fun u => (u, v, seed z u))
    (continuousAt_id.prodMk (continuousAt_const.prodMk cs))
  exact (continuousAt_pi.mp (continuousAt_pi.mp cf.snd.fst i).snd 0).div
    (continuousAt_pi.mp cs.fst.snd 0) (h.negative t).ne

lemma bpos (i) : 0 < v.b i := by
  fin_cases i
  · exact h.ordered.pos
  · exact h.ordered.pos.trans h.ordered.lt

end OK

structure Sol (z : ℝ → Frame c) (g : GField) (L : ℝ) (v : Rates)
    (r : Fin 2 → ℝ → ℝ) : Prop where
  ode : ∀ i, Twist.solves (-v.b i) (force z g v i) (r i)
  per : ∀ i, Function.Periodic (r i) L

namespace OK
variable (h : OK z g L v)
include h

lemma exists_sol : ∃ r, Sol z g L v r := by
  choose r hr hp using fun i => Twist.periodic_real (h.force_cont i) (h.force_periodic i)
    h.dom.pos.ne' (neg_ne_zero.mpr (h.bpos i).ne')
  exact ⟨r, hr, hp⟩

lemma tracks (r) : Tracks (mark z v r) z where
  ray _ := rfl
  angle _ := rfl
  slow i t := by
    refine ⟨r i t, ?_⟩
    change axisSize z i • (axisSize z i)⁻¹ • tangent z i (r i) t = _
    rw [smul_inv_smul₀ (h.size i).ne', tangent, radialMap_eq]
    rw [Prod.smul_mk, smul_zero]
    rfl

variable {r : Fin 2 → ℝ → ℝ} (sol : Sol z g L v r)
include sol
lemma motion (t) : HasDerivAt (mark z v r).a
    (Squad.field g v t ((mark z v r).a t)) t := by
  have hz := h.hz t
  have hg := h.hg t
  have dz := h.deriv t
  let H := (z t).h (frameVel g v t (z t)) g t
  have al := Frame.aligned hz v (h.high t)
  have ct : Centered H v.κ := ⟨al.drift_zero, sub_eq_zero.mpr al.vert.symm⟩

  have hd : HasDerivAt (angle z) (spin g t (seed z t).1 - v.ω) t := by
    change HasDerivAt _ (spin _ _ (Ray.dil _ (z t).1.ray) - _) _
    rw [spin_dil g t hz.ray_neg.ne h.hs]
    exact dz.snd_val.sub_const _

  let A := fderiv ℝ (drive g v.κ t) (seed z t).1
  let X u (i : Fin 2) := (axisSize z i)⁻¹ • tangent z i (r i) u
  have dX : HasDerivAt X (fun i => A (X t i) - v.b i • X t i) t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    have dd := al.drift_slow h.one i
    have tv := (slow_iff hz hg h.hs dz ct i (v.b i) (sol.ode i t)).mpr
      ⟨dd, congrArg (_ + ·) (coupling hz hg h.hs dz ct i _ dd)⟩
    exact slow_smul tv (axisSize z i)⁻¹
  have center := (centered_iff hz hg h.hs dz).mp ct
  have shape := dX.prodMk hd
  exact (center.prodMk shape :)

lemma isMark : IsMark g L (mark z v r) where
  periodic t := by
    dsimp [mark, tangent]
    rw [h.seed_periodic t]
    simp [angle, h.periodic t, show ∀ i, r i (t + L) = _ from fun i => sol.per i t]
  deriv := h.motion sol
  norm_z := by
    change (z 0).1.slope * (z 0).1.ray.2 0 = _
    rw [(h.hz 0).ray_vert, mul_neg, mul_inv_cancel₀ (h.hz 0).pos.ne']
  norm_slow i := by
    apply mul_left_cancel₀ (h.hz 0 |>.axes_pos i).ne'
    rw [(h.tracks r).slow_axes h.valid, mul_one]
  norm_angle := sub_self _
  focused t := (h.tight t).near
  neg := h.negative
  slope i j e t := by
    apply lt_of_mul_lt_mul_left _ (h.hz 0 |>.axes_pos i).le
    have ab (x : ℝ) : (z 0).1.axes i i * |x| = |(z 0).1.axes i i * x| := by
      rw [abs_mul, abs_of_pos ((h.hz 0).axes_pos i)]
    rw [ab, mul_left_comm _ 0.1,
      (h.tracks r).slow_axes h.valid, (h.tracks r).slow_axes h.valid]
    exact (h.tight t).axes i j e
  ordered := h.ordered

end OK
end FrameAux.Recover

open FrameAux.Recover

-- end internal

/-- Recover a mark from a periodic frame with appropriate margins. This version
only needs higher regularity of the metric at central events. -/
public theorem Framed.recover_low (fr : Framed g L v z) (dom : MarkDomain g L)
    (one : 1 ≤ c.N) (high : ∀ t, TemporalAt ((c.N : ℕ∞) + 2) g ((z t).1.event t))
    (tight : ∀ t, TightFrame (z t)) :
    ∃ m : Mark, IsMark g L m ∧ Tracks m z ∧ m.v = v := /-impl-/ by
  have h : OK z g L v := ⟨fr, dom, one, high, tight⟩
  obtain ⟨r, sol⟩ := h.exists_sol
  exact ⟨_, h.isMark sol, h.tracks r, rfl⟩

/-- Recover a mark from a periodic frame with appropriate margins. -/
public theorem Framed.recover (fr : Framed g L v z) (dom : FrameDomain c g L)
    (tight : ∀ t, TightFrame (z t)) :
    ∃ m : Mark, IsMark g L m ∧ Tracks m z ∧ m.v = v := /-impl-/
  fr.recover_low dom.markDomain dom.one
    (fun t => dom.good _ ((show (z t).1.Valid from fr.valid t).event_mem t)) tight

/-! ### Continuity of the reconstruction at fixed period -/

-- begin internal

namespace FrameAux.Recover

lemma per_all {E : Type} {f : ℝ → E} (hp : Function.Periodic f L) (hl : 0 < L)
    (P : E → Prop) (h : ∀ t ∈ Set.Icc 0 L, P (f t)) (t) : P (f t) := by
  have e := hp.image_Icc hl 0
  rw [zero_add] at e
  obtain ⟨u, hu, eq⟩ := e.symm ▸ (Set.mem_range_self t)
  exact eq ▸ h u hu

section scalar

lemma extremum {x u : ℝ → ℝ} (hp : Function.Periodic x L) (hl : 0 < L)
    (hd : ∀ t, HasDerivAt x (u t) t) :
    ∃ t ∈ Set.Icc 0 L, u t = 0 ∧ x 0 ≤ x t := by
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hl.le)
    ((continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn)
  have m := per_all hp hl (· ≤ x t) (fun _ hs => h hs)
  have hm : IsLocalMax x t := Eventually.of_forall m
  exact ⟨t, ht, hm.hasDerivAt_eq_zero (hd t), m 0⟩

lemma extremum_abs {x u : ℝ → ℝ} (hp : Function.Periodic x L) (hl : 0 < L)
    (hd : ∀ t, HasDerivAt x (u t) t) :
    ∃ t ∈ Set.Icc 0 L, u t = 0 ∧ |x 0| ≤ |x t| := by
  rcases le_total 0 (x 0) with h | h
  · obtain ⟨t, ht, e, d⟩ := extremum hp hl hd
    exact ⟨t, ht, e, by rw [abs_of_nonneg h]; exact d.trans (le_abs_self _)⟩
  · obtain ⟨t, ht, e, d⟩ := extremum (x := -x)
      (fun t => congrArg Neg.neg (hp t)) hl (fun s => (hd s).neg)
    exact ⟨t, ht, by simpa using e, by rw [abs_of_nonpos h]; exact d.trans (neg_le_abs _)⟩

/-- Compare at an extremum of the difference, chosen with the sign at time zero:
there `a' * x' + f' = a * x + f`, implying convergence of `x'`. -/
lemma scalar_cv {x f : ℝ → ℝ} {x' f' : ℋ (ℝ → ℝ)} {a : ℝ} {a' : ℋ ℝ}
    (hp : Function.Periodic x L) (hp' : Ev (Function.Periodic x' L)) (hl : 0 < L)
    (hx : Twist.solves a f x) (hx' : Ev (Twist.solves a' f' x'))
    (ha : Cv a' a) (hne : a ≠ 0)
    (hc : Continuous f)
    (hf : ∀ (t : ℋ ℝ) s, Cv t s → Cv (f' t) (f s)) :
    Cv (x' 0) (x 0) := by
  obtain ⟨t, en⟩ := Ev.exists_iff.mp ((hp'.and hx').mono fun h =>
    extremum_abs (h.1.sub hp) hl (fun u => (h.2 u).sub (hx u)))
  obtain ⟨s, -, ht⟩ := exists_cv_mem isCompact_Icc (en.mono fun h => h.1)
  have cx := ht.post (hx s).continuousAt
  have cx' : Cv (x' t) (x s) := by
    have k : Cv ((a * x t + f t - f' t) / a') (x s) := by
      rw [show x s = (a * x s + f s - f s) / a by field_simp; ring]
      exact ((((cv_const.mul cx).add (ht.post hc.continuousAt)).sub (hf t s ht)).div ha hne)
    refine k.congr_ev ((en.and (ha.ev (eventually_ne_nhds hne))).mono ?_)
    rintro _ ⟨⟨_, e, _⟩, d⟩
    simp only [smul_eq_mul] at e
    apply (div_eq_iff d).mpr
    linarith only [e]
  have k := (cx'.sub cx).abs
  rw [sub_self, abs_zero] at k
  rw [Cv, tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (en.mono fun h => h.2.2) k

end scalar

section continuity

def packed (z : ℝ → Frame c) (g : GField) (t : ℝ) :=
  tape 2 g ((z t).1.event t)

lemma OK.field (h : OK z g L v) (t) :
    Squad.field g v t (seed z t) =
      Squad.fieldTape (packed z g t) v (seed z t) :=
  Squad.field_eq_tape (a := seed z t) (t := t)
    (HamOK.temporal (h.hg t).temporal (ne (h.hz t) h.hs))
    (h.hg t).smooth _

variable {g' : ℋ GField} {z' : ℋ (ℝ → Frame c)} {v' : ℋ Rates}
  (h : OK z g L v) (h' : Ev (OK z' g' L v'))
  (gg : MarkCv 3 g' g) (zz : ∀ (u : ℋ ℝ) t, Cv u t → Cv (z' u) (z t))
  (vv : Cv v' v)

include h zz

lemma seed_cv (u : ℋ ℝ) (t : ℝ) (ct : Cv u t) : Cv (seed z' u) (seed z t) := by
  have cs : Cv (scale z') (scale z) := (zz 0 0 cv_const).fst_nhds.apply_nhds Key.vert
  have cb := cs.prodMk_nhds (zz u t ct)
  exact (Cv.post cb (base_reg (h.hz t) (scale z)).continuousAt).prodMk_nhds
    ((tendsto_pi_nhds.mpr fun i =>
      Cv.post cb (vec_reg (h.hz t) (scale z) i).continuousAt).prodMk_nhds
      ((zz u t ct).snd_nhds.sub (zz 0 0 cv_const).snd_nhds))

include h' gg vv

lemma force_cv (i : Fin 2) (u : ℋ ℝ) (t : ℝ) (ct : Cv u t) :
    Cv (force z' g' v' i u) (force z g v i t) := by
  have cs := seed_cv h zz u t ct
  have ce : Cv ((z' u).1.event u) ((z t).1.event t) :=
    ct.xcons cs.fst_nhds.fst_nhds
  have cp : Cv (packed z' g' u) (packed z g t) := by
    refine tendsto_pi_nhds.mpr fun w => ?_
    exact (gg _ _ ce (h'.mono fun hw => hw.mem _)).cv w.val
      ((Nat.cast_le (α := ℕ∞)).mpr (w.property.trans (by decide : 2 ≤ 3)))
  have ht : Temporal (packed z g t).value := (h.hg t).temporal
  have cf : Cv (Squad.field g' v' u (seed z' u)) (Squad.field g v t (seed z t)) := by
    rw [h.field]
    exact (Cv.post (cp.prodMk_nhds (vv.prodMk_nhds cs))
      (Squad.fieldTape_cAt ht (h.negative t).ne v).continuousAt).congr_ev
        (h'.mono fun hw => (hw.field _).symm)
  exact ((cf.snd_nhds.fst_nhds.apply_nhds i).snd_nhds.apply_nhds 0).div
    (cs.fst_nhds.snd_nhds.apply_nhds 0) (h.negative t).ne

lemma init_cv {r : Fin 2 → ℝ → ℝ} {r' : ℋ (Fin 2 → ℝ → ℝ)}
    (sol : Sol z g L v r) (sol' : Ev (Sol z' g' L v' r')) :
    Cv (mark z' v' r').init (mark z v r).init := by
  have cs := seed_cv h zz 0 0 cv_const
  refine vv.prodMk_nhds (cs.fst_nhds.prodMk_nhds ((tendsto_pi_nhds.mpr fun i => ?_).prodMk_nhds
    cs.snd_nhds.snd_nhds))
  have cb : Cv (-v'.b i) (-v.b i) := (vv.apply_nhds i.castSucc.succ).neg
  have cr : Cv (r' i 0) (r i 0) :=
    scalar_cv (sol.per i) (sol'.mono fun s => s.per i) h.dom.pos
      (sol.ode i) (sol'.mono fun s => s.ode i) cb (neg_ne_zero.mpr (h.bpos i).ne')
      (h.force_cont i) (force_cv h h' gg zz vv i)
  have cp := Cv.post (zz 0 0 cv_const).fst_nhds (Pose.smooth_axes _).continuousAt
  have ca : Cv (axisSize z' i) (axisSize z i) := (cp.apply_nhds i).apply_nhds i
  exact (ca.inv₀ (h.size i).ne').smul ((cs.snd_nhds.fst_nhds.apply_nhds i).add
    (cr.smul (Cv.post cs.fst_nhds radialMap.continuous.continuousAt)))

end continuity

lemma ok (fr : Framed g L v z) (dom : FrameDomain c g L)
    (tg : ∀ t, TightFrame (z t)) : OK z g L v :=
  ⟨fr, dom.markDomain, dom.one, fun t => dom.good _ (Pose.Valid.event_mem (fr.valid t) t), tg⟩

end FrameAux.Recover

-- end internal

/-- At a frame solution tracking a mark, recovery is continuous under perturbation
of frame solution and data, at fixed period. -/
public theorem recover_near (trk : Tracks m z) (hm : IsMark g L m)
    (dom : FrameDomain c g L) (fr : Framed g L m.v z)
    {g' : ℋ GField} {v' : ℋ Rates} {z' : ℋ (ℝ → Frame c)}
    (dom' : Ev (FrameDomain c g' L)) (fr' : Ev (Framed g' L v' z'))
    (gg : MarkCv 3 g' g) (vv : Cv v' m.v)
    (zz : ∀ (t' : ℋ ℝ) t, Cv t' t → Cv (z' t') (z t)) :
    ∃ m' : ℋ Mark, MarkNear L g' m' g m ∧ Ev (Tracks m' z' ∧ m'.v = v') := /-impl-/ by
  have h := ok fr dom (trk.tightFrame hm fr.valid)
  have te : Ev (∀ t ∈ Set.Icc 0 L, TightFrame (z' t)) := by
    refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_
    obtain ⟨t, -, ct⟩ := exists_cv_mem isCompact_Icc hu
    exact (zz u t ct).ev (isOpen_tightFrame.mem_nhds (h.tight t))
  have h' : Ev (OK z' g' L v') := ((fr'.and dom').and te).mono fun ⟨⟨f, d⟩, t⟩ =>
    ok f d (per_all f.periodic d.pos TightFrame t)

  obtain ⟨r, sol⟩ := h.exists_sol
  have eq := trk.unique hm h.dom (h.tracks r) (h.isMark sol)
  obtain ⟨r', sol'⟩ := Ev.exists_iff.mp (h'.mono fun u => u.exists_sol)
  refine ⟨mark z' v' r',
    ⟨h.dom, h'.mono (fun u => u.dom), gg, hm, (h'.and sol').mono (fun u => u.1.isMark u.2), ?_⟩,
    h'.mono fun u => ⟨u.tracks _, rfl⟩⟩
  rw [eq]
  exact init_cv h h' gg zz vv sol sol'

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
