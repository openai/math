module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Prefix
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Charge
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Eval
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Three.Harmonic
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open scoped FastCore
open Topology Filter Asymptotics Two Final Cal

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

namespace SlotHarm

open Harmonic

/-! ## Extension and extreme: pointwise geometry -/

lemma axial_comm (θ : ℝ) (z : ℂ) (v : ℝ) :
    azimuth D.d θ * axial D.d (z, v) = axial D.d (z, v) * azimuth D.d θ := by
  rw [← axial_exp D.two_le, ← axial_mul D.two_le, ← axial_mul D.two_le, mul_comm (_, _)]

lemma horiz_frame_independent (w : Spinor D.d) (θ : ℝ) (z : ℂ) (v : ℝ) :
    horiz (Spinor.yaw θ w) z v = horiz w z v := by
  let a := axial D.d (z, v)
  change (Spinor.yaw θ w).frame * (a * vadj (Spinor.yaw θ w).frame) =
    w.frame * (a * vadj w.frame)
  rw [Spinor.frame_yaw D.hd, vadj_mul_V, mul_assoc, ← mul_assoc (azimuth ..),
    show azimuth _ _ * a = _ from axial_comm θ z v, mul_assoc a,
    ← mul_assoc (azimuth ..), (isRot_azimuth D.hd θ).isOrth.mul_vadj, one_mul]

lemma horiz_diag {w : Spinor D.d} (hw : w ≠ 0) (t : ℝ) :
    horiz w t t = t • 1 := by
  have e := horiz_scale w t 1 1
  rw [horiz_one hw, Complex.real_smul, mul_one, mul_one] at e
  exact e

/-- Slot at a fixed sample: prefix key (for the given initial offset),
time sample (in ordinary time), and normalization weights. -/
structure Tile (D : Dim) where
  s : NBScale D
  key : Alpha → Key D.d
  r : Realization D
  t : ℝ
  γ : ℝ
  N : ℝ

namespace Tile

variable (T : Tile D)

def loc (x : Alpha) : Loc D.d :=
  (T.s.raw x, (T.key x).1)

/-- Weighted multiplier, including the phase from the prefix yaw. -/
def amp (m : ℕ) (x : Alpha) : ℂ :=
  T.N * T.r.h m (T.loc x) * phase m (T.key x).2.2

/-- Probe field without factor γ. -/
def axes (a : Charge.Shape) (p : D.NB) : D.Field :=
  (a.2, horiz p.spin a.1 a.2, (1 - T.t) * a.2)

def std (p : D.NB) : D.Field :=
  field T.s p T.t

def param (f : D.Field) (p : D.NB) : D.Inputs :=
  pre T.s p f

def probe (f : D.Field) (p : D.NB) : D.Args :=
  CF.probe T.s p f (T.key p.alpha)

def arg (a : Charge.Shape) (p : D.NB) :=
  T.probe (T.γ • T.axes a p) p

/-- Tidal-shape extension. -/
def F (x : Charge.Shape × D.NB) : ℂ :=
  ((T.s.sc x.2)⁻¹ * T.N : ℝ) * (T.r.G (T.arg x.1 x.2) : ℂ)

/-- Degenerate axes. -/
lemma axes_zero (p : D.NB) : T.axes 0 p = 0 :=
  Prod.ext rfl (Prod.ext (horiz_zero _) (mul_zero _))

-- Convenience for rewriting without expensive class searches.
lemma scale_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (t : ℝ) :
    t • (0 : X) = 0 := smul_zero _

lemma field_zero (p : D.NB) : (T.arg 0 p).1.1 = 0 := by
  change T.γ • T.axes 0 p = 0
  rw [axes_zero, scale_zero]

variable {T} {p : D.NB}

/-- Diagonal specialization gives precisely the slot probe. -/
lemma arg_diag (h : T.s.Good p) (hγ : T.γ ≠ 0) :
    let t := T.s.lam p / T.γ
    T.γ • T.axes (↑t, t) p = T.std p := by
  intro t
  have e : T.γ * t = T.s.lam p := mul_div_cancel₀ _ hγ
  refine Prod.ext e (Prod.ext ?_ ?_)
  · change T.γ • horiz p.spin t t = (_ : ℝ) • 1
    rw [horiz_diag h.spin, smul_smul, e]
  · change T.γ * ((1 - T.t) * t) = _
    rw [mul_left_comm, e]
    rfl

/-! ### Variables of the probe under yaw -/

lemma param_good (h : T.s.Good p) (f) :
    (T.param f p).Good T.s.idx (T.s.base p) :=
  h.cf.good_inputs _ _ h.spin

lemma cf_param (h : T.s.Good p) (f) :
    (T.param f p).cf T.s.idx (T.s.base p) = T.s.cf p :=
  h.cf.cf_inputs _ _ h.spin

lemma cf_param_yaw (h : T.s.Good p) (f) (θ : ℝ) :
    (T.param f p).cf T.s.idx (D.yaw θ (T.s.base p)) = T.s.cf (Dim.NB.yaw θ p) := by
  rw [Dim.Inputs.cf_yaw, cf_param h f]
  rfl

lemma base_yaw (h : T.s.Good p) (θ : ℝ) :
    T.s.base (Dim.NB.yaw θ p) = D.yaw θ (T.s.base p) := by
  have e := ((param_good h 0).yaw θ).base_cf
  rw [cf_param_yaw h] at e
  exact e

lemma param_yaw (h : T.s.Good p) (f) (θ : ℝ) :
    T.param f (Dim.NB.yaw θ p) = T.param f p := by
  have e := ((param_good h f).yaw θ).inputs_cf
  rw [cf_param_yaw h] at e
  exact e

lemma sc_yaw (T : Tile D) (p : D.NB) (θ : ℝ) :
    T.s.sc (Dim.NB.yaw θ p) = T.s.sc p := by
  have e : T.s.c (Dim.NB.yaw θ p) = T.s.c p :=
    congrArg (_ / ·) (Spinor.I_yaw D.hd θ p.spin)
  exact congrArg (_ / ·) e

section Vanish

variable {cost : ℝ} {b d : Crossing D} {m : Move D.d}

lemma deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} {a : Charge.Shape → X}
    (hd : DifferentiableAt ℝ a 0) (dg : HasFDerivAt (𝕜 := ℝ) g 0 (a 0)) (c : ℂ) :
    fderiv ℝ (fun z => c * (g (a z) : ℂ)) 0 = 0 := by
  have df : HasFDerivAt (𝕜 := ℝ) (g ∘ a) 0 0 := dg.comp _ hd.hasFDerivAt
  have dc := (c • Complex.ofRealCLM).hasFDerivAt.comp _ df
  rw [ContinuousLinearMap.comp_zero] at dc
  exact dc.fderiv

/-- The tidal Hamiltonian vanishes at least quadratically in the shape. -/
lemma vanish (ha : Slot.At T.s.idx cost b d m T.r (T.arg 0 p))
    (hd : DifferentiableAt ℝ (fun a => T.arg a p) 0) :
    T.F (0, p) = 0 ∧ fderiv ℝ (fun a => T.F (a, p)) 0 = 0 := by
  have h : (T.arg 0 p).1.U = 0 := congrArg (fun x => x.2.1) (T.field_zero p)
  constructor
  · rw [F, ha.zero h, Complex.ofReal_zero, mul_zero]
  have dg := ha.analytic_G.differentiableAt.hasFDerivAt
  rw [ha.d_zero h] at dg
  exact deriv hd dg (↑((T.s.sc p)⁻¹ * T.N : ℝ) : ℂ)

end Vanish

/-! ### Extreme coefficient -/

section EmptyField
variable (h : T.s.Good p)
include h

omit h in
lemma probe_box (f : D.Field) (hf : f.1 = 0) :
    (T.probe f p).2 =
      (D.yaw (T.key p.alpha).2.2 (T.s.base p),
       (pairsPC _).symm (T.key p.alpha).1) :=
  Prod.ext (Dim.Inputs.advance_lam_zero _ _ _ hf _ _) rfl

lemma after_yaw :
    (T.param 0 p).cf T.s.idx (T.probe 0 p).2.1 =
      T.s.cf (Dim.NB.yaw (T.key p.alpha).2.2 p) := by
  rw [probe_box _ rfl]
  exact cf_param_yaw h _ _

lemma after_loc :
    (T.probe 0 p).loc T.s.idx = T.loc p.alpha := by
  refine Prod.ext (congrArg Prod.fst (after_yaw h) :) ?_
  exact (pairsPC _).apply_symm_apply _

lemma after_sc :
    (T.probe 0 p).1.sc T.s.idx (T.probe 0 p).2.1.1 = T.s.sc p := by
  rw [probe_box _ rfl]
  exact congrArg (_ / ·) (h.cf.c_inputs _ 0 h.spin)

lemma after_moment (m : ℕ) :
    ((T.probe 0 p).1.cf T.s.idx (T.probe 0 p).2.1).scene.moment m =
      phase m (T.key p.alpha).2.2 * p.moment m := by
  rw [show (T.probe 0 p).1 = T.param 0 p from rfl, after_yaw h,
    phase, mul_comm Complex.I]
  exact p.moment_yaw _ _

omit h

lemma probe_empty (U : V D.d →L[ℝ] V D.d) :
    T.probe (0, U, 0) p = Slot.setU (T.probe 0 p) U := rfl

lemma arg_horizontal (z : ℂ) :
    T.arg (z, 0) p = Slot.flat (T.probe 0 p) (T.γ * z) := by
  have e : T.γ • T.axes (z, 0) p = (0, horiz p.spin (T.γ * z) 0, 0) := by
    have e := horiz_scale p.spin T.γ z 0
    rw [Complex.real_smul, mul_zero] at e
    refine Prod.ext (mul_zero _) (Prod.ext e.symm ?_)
    change T.γ * ((1 - T.t) * 0) = 0
    rw [mul_zero, mul_zero]
  rw [arg, e, probe_empty, Slot.flat]
  apply congrArg (Slot.setU (T.probe 0 p))
  rw [probe_box _ rfl]
  exact (horiz_frame_independent ..).symm

end EmptyField

lemma collapse {s : ℂ} (hs : s ≠ 0) (n g h e p : ℂ) :
    s⁻¹ * n * g * (s * h * (e * p)) = g * (n * h * e) * p := by
  rw [mul_assoc (s⁻¹ * n), mul_assoc s, mul_left_comm g, mul_assoc, mul_left_comm n s,
    inv_mul_cancel_left₀ hs]
  ac_rfl

/-- Positive-extreme multipolar identity after pullback to the prefix input. -/
lemma extreme {cost : ℝ} {b d : Crossing D} {mov : Move D.d}
    (ha : Slot.At T.s.idx cost b d mov T.r (T.arg 0 p)) (h : T.s.Good p)
    {m : ℕ} (hm : 2 ≤ m) :
    dz^[m] (fun z => T.F ((z, 0), p)) 0 / m.factorial =
      (T.γ : ℂ) ^ m * T.amp m p.alpha * p.moment m := by
  let c : ℂ := ↑((T.s.sc p)⁻¹ * T.N : ℝ)
  have e (z) :
      T.F ((z, 0), p) = c * T.r.sample (T.probe 0 p) (T.γ * z) := by
    rw [F, arg_horizontal]
    rfl
  rw [arg, axes_zero, scale_zero] at ha
  have hf := T.r.analytic_sample rfl ha.analytic_G
  rw [funext e, dz_iterate_scale _ _ _ (by rw [mul_zero]; exact hf),
    mul_zero, mul_div_assoc, ha.extreme hm rfl, after_loc h, after_sc h, after_moment h]
  rw [show c = (T.s.sc p : ℂ)⁻¹ * T.N by rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]]
  exact collapse (Complex.ofReal_ne_zero.mpr h.sc_pos.ne') ..

/-! ### Symmetries -/

/-- Slot equivariance applied at a pair of arguments. -/
def Equivar (r : Realization D) (A B : D.Args) : Prop :=
  ∀ g : D.Symmetry, B = g.vargs A → r.G B = g.action * r.G A

def Fits (T : Tile D) (f : D.Field) (p : D.NB) : Prop :=
  (T.param f p).AdvanceOK T.s.idx (T.s.base p) (clock T.s p (T.key p.alpha))

lemma probe_symm {p' : D.NB} {f f'}
    (ok : T.Fits f p) (g : D.Symmetry) (ha : p'.alpha = p.alpha)
    (hb : T.s.base p' = g.base (T.s.base p))
    (he : T.param f' p' = g.inputs (T.param f p)) :
    T.probe f' p' = g.vargs (T.probe f p) := by
  have ec : clock T.s p' = clock T.s p := by
    funext w
    have ej : T.s.j p' = T.s.j p := congrArg (fun a => (T.s.raw a).1) ha
    rw [clock, clock, ej]
  have he' : pre T.s p' f' = g.inputs (pre T.s p f) := he
  rw [probe, CF.probe, he', ha, hb, ec]
  exact Prod.ext rfl (Prod.ext (Dim.Inputs.AdvanceOK.advance_symmetry ok g _) rfl)

def ratio (c : ℝ) (a : D.Inputs) : D.Inputs :=
  ((a.lam, a.U, c * a.lam), a.2)

lemma std_symm (h : T.s.Good p) {g : D.Symmetry}
    (ok : T.Fits (T.std p) p) (hg : g.Diag) :
    T.probe (T.std (g.nb p)) (g.nb p) = g.vargs (T.probe (T.std p) p) :=
  probe_symm ok g rfl (h.base_nb hg) (congrArg (ratio (1 - T.t)) (h.inputs_nb hg) :)

lemma stick_internal {g : D.Symmetry}
    (hr : g.extR = 1) (ha : g.action = 1) (x : D.Stick) :
    g.stick x = x := by
  rw [Dim.Symmetry.stick, ContinuousLinearMap.comp_apply,
    Dim.Symmetry.length, Dim.Symmetry.speed, ha, hr, one_pow, inv_one,
    Y.act_one, Y.scale_same, one_smul]

lemma to_internal {g : D.Symmetry} (ha : g.action = 1) (f) :
    T.param (g.fieldMap f) p = g.inputs (T.param f p) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (T.param f p).e = g.energy * (T.param f p).e
  rw [Dim.Symmetry.energy, Dim.Symmetry.length, ha, one_pow, inv_one, one_mul]

/-- Yaw is equivalent to rotating the shape. -/
lemma yaw (h : T.s.Good p) (θ : ℝ) (a : Charge.Shape)
    (ok : T.Fits (T.γ • T.axes (Charge.spin θ a) p) p)
    (eqv : Equivar T.r (T.arg (Charge.spin θ a) p) (T.arg a (Dim.NB.yaw θ p))) :
    T.F (a, Dim.NB.yaw θ p) = T.F (Charge.spin θ a, p) := by
  obtain ⟨g, hr, hf, hw, hu⟩ := horiz_yaw h.spin θ
  have ha : g.action = 1 := by rw [Dim.Symmetry.action, hf, one_pow]
  have hb : T.s.base (Dim.NB.yaw θ p) = g.base (T.s.base p) := by
    rw [base_yaw h]
    exact Prod.ext (stick_internal hr ha _).symm hw.symm
  have he : g.fieldMap (T.axes (Charge.spin θ a) p) = T.axes a (Dim.NB.yaw θ p) :=
    Prod.ext rfl (Prod.ext (hu ..) rfl)
  have harg : T.arg a (Dim.NB.yaw θ p) = g.vargs (T.arg (Charge.spin θ a) p) := by
    refine probe_symm (p' := Dim.NB.yaw θ p) ok g rfl hb ?_
    rw [param_yaw h, ← he, ← map_smul, to_internal ha]
  rw [F, F, eqv g harg, ha, one_mul, sc_yaw]

end Tile

/-! ## Installing the extension -/

variable (I : Rig E k)

/-- Tile for a Hamiltonian sample of this slot. -/
def tile (t : ℚ) (z : D.Z) (i : I.Step) : Tile D where
  s := I.nb i.1.1
  key x := I.key i.1.1 (I.before i) x z
  r := I.realized i.1.1 (I.tag i)
  t := t
  γ := Charge.γ I.Ms i
  N := I.count i

def test {X : Type} (x : X) : Test I I.Step X :=
  ⟨I.steps, x, fun i => i.1.1, I.steps_row⟩

theorem large :
    Tendsto (fun i => scaleL i.1.1.1) I.steps atTop :=
  I.large.comp I.steps_row

section DriveField
/-! ### Estimates on the enlarged domain -/

lemma enlarged :
    LocEst I.steps (BCH.slow D.phaseDom) (I.Ms.w (-9)) (I.slot.enlarge I.Ms) := by
  intro x hx
  have := I.strong
  let T := test I x
  have h := est_id (l := I.steps) x
  have b : T.Based (fun _ x => x.2.1) := ⟨h.snd.fst, .of_tendsto tendsto_const_nhds hx.2.1⟩
  have z : T.Focus _ (fun i x => zoom I.Ms i • x.2.2) :=
    ⟨b.alpha, ((est_index (zoom I.Ms)).smul h.snd.snd).mono (by rates T.large)⟩
  have t : T.Est (T.w 0.001) (fun i x => x.1 / τ I.Ms i) := by
    simp only [div_eq_mul_inv]
    exact (h.fst.mul (est_index _)).mono (by rates T.large)
  exact b.body t (z.stays I.carries)

lemma normal :
    LocEst I.steps (BCH.slow D.phaseDom) (I.Ms.w (-9)) I.slot.h :=
  Drive.each_h (enlarged I)

open ContinuousLinearMap
open scoped FastCLM

lemma field_est {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {l : Filter ι} {x : ℝ × X} {u v}
    {f : ι → ℝ × X → ℝ} {P : ι → X → Symp.Bivec X}
    (hf : AEst l (fun _ => x) 1 f u)
    (hp : AEst l (fun _ => x.2) 1 P v) :
    AEst l (fun _ => x) 1
      (fun i y => Symp.Sharp.ham (P i) (fun z => f i (y.1, z)) y.2) (v * u) := by
  have df : AEst l (fun _ => x) 1 (fun i => fderiv ℝ (f i)) u := by
    simpa only [Pi.one_apply, div_one] using hf.fderiv
  refine ((hp.comp (est_id x).snd).clm_apply (df.clm (precomp ℝ (inr ..)))).congr ?_
  filter_upwards [hf.analyticAt] with ⟨i, t, z⟩ ha
  have e := ha.differentiableAt.hasFDerivAt.comp z
    ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  exact congrArg (P i z) e.fderiv

/-- The drive's vector field is small, using just the overall cost
of the normalized phase Poisson tensor. -/
lemma field_small :
    LocEst I.steps (BCH.slow D.phaseDom) (I.Ms.w (-0.0008)) (I.slot.rawField I.Ms) := by
  intro x hx
  have h := I.Ms.valid.tensor_rep.phase D.d I.Ms.s_rep
  have w := h.gest_iff.mp I.Ms.est_phase _ hx.2
  have := I.strong
  exact (field_est (normal I x hx) w).mono (by rates (large I))

end DriveField

section Extension

/-! ### Local estimates in the extended tidal shapes -/

abbrev Env (D : Dim) := Charge.Shape × D.NB

variable (t : ℚ) (z : D.Z)
local notation "T" => tile I t z

def fieldShape (i : I.Step) (x : Env D) : D.Field :=
  (T i).γ • (T i).axes x.1 x.2

def arg (i : I.Step) (x : Env D) : D.Args :=
  (T i).arg x.1 x.2

def Fit (i : I.Step) (x : Env D) : Prop :=
  (T i).Fits (fieldShape I t z i x) x.2

variable {x : Env D} (h : x.2 ∈ D.nbDom)
local notation "U" => test I x
include h

lemma based : (U).Based (fun _ x => x.2) :=
  ⟨(est_id x).snd, .of_tendsto tendsto_const_nhds h⟩

lemma axes_est : (U).Est 1 (fun i y => (T i).axes y.1 y.2) := by
  let axes (y : Env D) : D.Field :=
    (y.1.2, horiz y.2.spin y.1.1 y.1.2, (1 - t) * y.1.2)
  have az : AnalyticAt ℝ (fun y : Env D => y.1.2) x :=
    analyticAt_snd.comp analyticAt_fst
  have aj : AnalyticAt ℝ (fun y : Env D => (y.2.spin, y.1)) x :=
    (analyticAt_snd.comp analyticAt_snd).prod analyticAt_fst
  have ax := (analyticAt_horiz _ (show (x.2.spin, x.1).1 ≠ 0 from
    Dim.NB.Mem.spin h)).comp_of_eq aj rfl
  have aa : AnalyticAt ℝ axes x :=
    az.prod (ax.prod (analyticAt_const.mul az))
  exact AEst.fixed aa tendsto_const_nhds

lemma fieldShape_est : (U).Est ((U).w (-0.005)) (fieldShape I t z) := by
  have := I.strong
  exact ((est_index (Charge.γ I.Ms)).smul (axes_est I t z h)).mono (by rates (large I))

lemma focus : (U).Focus (fun _ x => x.2.alpha) (fun _ _ => z) := by
  have := I.strong
  exact ⟨(based I h).alpha,
    (AEst.fixed analyticAt_const tendsto_const_nhds).mono (by rates (large I))⟩

lemma query : (U).Query true I.tag (arg I t z) :=
  (based I h).probe_query (fieldShape_est I t z h) ((focus I z h).stays I.carries)

lemma fit : ∀ᶠ a in (U).tube, Fit I t z a.1 a.2 := by
  have := I.strong
  have kv := (focus I z h).slim (I.carries.mono fun _ h => h.1)
  have af := (based I h).advance (fieldShape_est I t z h) (kv.mono (by rates (large I)))
  exact af

omit h in
lemma tube_eq : (U).tube = I.steps ×ˢ 𝓝 x := near_const _

lemma extension_bound : (U).Est (I.Ms.w 1) (fun i => (T i).F) := by
  have n : (U).Est _ (fun i _ => I.count i) :=
    AEst.const (.of_forall fun _ => zero_lt_one) I.count_big
  have v := I.Ms.valid
  have c := (v.scInv_rep.gest_iff.mp v.gest_scInv _ h).comp (est_id x).snd
  have g := (query I t z h).G_est
  have := I.strong
  have b := ((c.mul n).clm Complex.ofRealCLM).mul (g.clm Complex.ofRealCLM)
  exact b.mono (by rates (large I))

omit h

-- To use vanishing in the field variables we need differentiability
-- of the argument through which we evaluate the slot drive. We have
-- analytic control of the environment; the remaining input coordinates
-- don't depend on the field at all.
lemma slice {V W X Y Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : V → W → X × Y × Z) (p : W)
    (ha : AnalyticAt ℝ (fun x : V × W =>
      ((f x.1 x.2).1, (f x.1 x.2).2.1)) (0, p))
    (he : ∀ a, (f a p).2.2 = (f 0 p).2.2) :
    DifferentiableAt ℝ (fun a => f a p) 0 := by
  have ax := (ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
  exact ax.fst.prodMk (ax.snd.prodMk
    ((funext he) ▸ (differentiableAt_const (f 0 p).2.2)))

def Empty (S : Tile D) (p : D.NB) : Prop :=
  (S.F (0, p) = 0 ∧ fderiv ℝ (fun a => S.F (a, p)) 0 = 0) ∧
  ∀ m : ℕ, 2 ≤ m →
    dz^[m] (fun z => S.F ((z, 0), p)) 0 / m.factorial =
      (S.γ : ℂ) ^ m * S.amp m p.alpha * p.moment m

lemma empty :
    ∀ᶠ a in (ADom.local I.steps D.nbDom).filter, Empty (T a.1) a.2 := by
  refine ADom.eventually_local.mpr fun p hp => ?_
  have x0 : ((0, p) : Env D).2 ∈ D.nbDom := hp
  have q := query I t z x0
  have hall := q.admits.point.and ((based I x0).good.and q.env.analyticAt)
  rw [tube_eq] at hall
  filter_upwards [(tendsto_fst.prodMk
    (tendsto_const_nhds.prodMk_nhds tendsto_snd)).eventually hall]
    with a ⟨ha, hg, hd⟩
  exact ⟨Tile.vanish ha (slice _ _ hd (fun _ => rfl)), fun _ hm => Tile.extreme ha hg hm⟩

/-! ### Internal yaw -/

def Pair (i : I.Step) (u v : Env D) : Prop :=
  (T i).s.Good u.2 ∧ Fit I t z i u ∧
    Tile.Equivar (T i).r (arg I t z i u) (arg I t z i v)

/-- Equivariance applies along any two local evaluations (at compatible
steps), even if based at different centers in the normalized domain. -/
lemma pair {ι : Type} {l : Filter ι} {i : ι → I.Step} (hi : Tendsto i l I.steps)
    {x y : Env D} (hx : x.2 ∈ D.nbDom) (hy : y.2 ∈ D.nbDom)
    {u v : ι → Env D} (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    ∀ᶠ a in l, Pair I t z (i a) (u a) (v a) := by
  have hx' : Tendsto (fun a => (i a, u a)) l (test I x).tube :=
    (tube_eq I).symm ▸ hi.prodMk hu
  have hy' : Tendsto (fun a => (i a, v a)) l (test I y).tube :=
    (tube_eq I).symm ▸ hi.prodMk hv
  have a := (query I t z hx).admits.reindex hx'
  have b := (query I t z hy).admits.reindex hy'
  filter_upwards [hx'.eventually (based I hx).good, hx'.eventually (fit I t z hx),
    a.equivariant b] with k hg hf he
  -- Expose the shared head before comparing argument expressions.
  dsimp only [Function.comp_apply, Function.uncurry_apply_pair] at he
  exact ⟨hg, hf, fun g e => (he g e.symm).2⟩

lemma yawTendsto (p : D.NB) :
    Tendsto (fun z : ℝ × Charge.Shape =>
      ((Charge.spin z.1 z.2, p), (z.2, Dim.NB.yaw z.1 p)))
    (𝓝 (0, 0)) (𝓝 ((0, p), (0, p))) := by
  have hu := p.deriv_yaw.continuousAt.tendsto
  rw [Dim.NB.yaw_zero] at hu
  have hc : Continuous (fun z : ℝ × Charge.Shape => Charge.spin z.1 z.2) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).cexp.mul
      continuous_snd.fst).prodMk continuous_snd.snd
  have ht := hc.tendsto (0, 0)
  rw [show Charge.spin 0 0 = 0 from Prod.ext (mul_zero _) rfl] at ht
  exact (ht.prodMk_nhds tendsto_const_nhds).prodMk_nhds
    (continuous_snd.continuousAt.tendsto.prodMk_nhds (hu.comp continuous_fst.continuousAt))

lemma thick_pull {ι X Y W : Type} [TopologicalSpace X] [PseudoMetricSpace Y]
    [TopologicalSpace W]
    {l : Filter ι} {x : X} {f : X → Y} {g : X → W → Y} {w : W}
    (hf : ContinuousAt f x) (hg : ∀ x, Tendsto (g x) (𝓝 w) (𝓝 (f x)))
    {P : ι × Y → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝 (f x), P z) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ∀ᶠ b in 𝓝 w, P (z.1, g z.2 b) := by
  rw [← near_const] at h
  have ht := eventually_near_nhds h
  rw [near_const] at ht
  exact ((tendsto_fst.prodMk (hf.tendsto.comp tendsto_snd)).eventually ht).mono
    fun _ h => (hg _).eventually h

lemma yaw :
    ∀ᶠ r in (ADom.local I.steps D.nbDom).filter,
      ∀ᶠ θ in 𝓝 0, ∀ᶠ a in 𝓝 0,
        (T r.1).F (a, Dim.NB.yaw θ r.2) =
        (T r.1).F (Charge.spin θ a, r.2) := by
  refine ADom.eventually_local.mpr fun p hp => ?_
  have x0 : ((0, p) : Env D).2 ∈ D.nbDom := hp
  let b : Env D := (0, p)
  have hv : Tendsto Prod.snd (I.steps ×ˢ 𝓝 (b, b)) (𝓝 (b, b)) := tendsto_snd
  have hall := pair I t z tendsto_fst x0 x0 hv.fst_nhds hv.snd_nhds
  have c := (continuousAt_const (y := (0 : Charge.Shape))).prodMk (continuousAt_id (x := p))
  have ht := thick_pull (c.prodMk c) yawTendsto hall
  exact ht.mono fun _ h => h.curry_nhds.mono fun θ h => h.mono fun a ha =>
    Tile.yaw ha.1 θ a ha.2.1 ha.2.2

/-! ### Diagonal and homogeneity -/

def diag (i : I.Step) (p : D.NB) : Env D :=
  (Charge.diag I.Ms i p, p)

lemma diag_limit {ι : Type} {l : Filter ι} {i : ι → I.Step} {p : ι → D.NB} {b}
    (hi : Tendsto i l I.steps) (hp : Tendsto p l (𝓝 b)) :
    Tendsto (fun a => diag I (i a) (p a)) l (𝓝 (0, b)) := by
  have := I.strong
  have hd : Tendsto (fun i => (I.Ms.nb i).dq / Charge.γ I.Ms i) I.steps (𝓝 0) := by
    rates (large I)
  have hq : Tendsto (fun a => (I.Ms.nb (i a)).lam (p a) / Charge.γ I.Ms (i a)) l (𝓝 0) := by
    simp only [NBScale.lam, mul_div_right_comm _ (Dim.NB.q _)]
    exact zero_mul b.q ▸ (hd.comp hi).mul hp.fst_nhds.fst_nhds
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hq
  rw [Complex.ofReal_zero] at hc
  exact (hc.prodMk_nhds hq).prodMk_nhds hp

lemma axes_diag {i} {p} (h : (T i).s.Good p) :
    fieldShape I t z i (diag I i p) = (T i).std p :=
  Tile.arg_diag h (I.Ms.scale.w_pos _ i).ne'

lemma sample_rep :
    (I.slot.sample I.Ms t z).Rep (fun i p =>
      (T i).s.lam p * (T i).r.G (arg I t z i (diag I i p))) := by
  refine (Drive.sample_rep I.Ms (normal I) t z).congr ?_
  filter_upwards [I.Ms.valid.good] with ⟨i, p⟩ h
  have e : arg I t z i (diag I i p) = (T i).probe ((T i).std p) p :=
    congrArg (fun f => (T i).probe f p) (axes_diag I t z h)
  rw [e]
  change I.body _ _ _ ((t : ℝ) * τ I.Ms i / τ I.Ms i) _ = _
  rw [mul_div_cancel_right₀ _ (τ_pos I.Ms i).ne']
  rfl

lemma symm_diag {i} {p q}
    (h : Pair I t z i (diag I i p) (diag I i q))
    {g : D.Symmetry} (hg : g.Diag) (he : q = g.nb p) :
    arg I t z i (diag I i q) = g.vargs (arg I t z i (diag I i p)) := by
  subst q
  have hp : (T i).s.Good p := h.1
  have ep := axes_diag I t z hp
  change (T i).probe (fieldShape _ _ _ _ _) _ =
    g.vargs ((T i).probe (fieldShape _ _ _ _ _) _)
  rw [ep, axes_diag I t z (hp.nb g)]
  exact Tile.std_symm hp (ep ▸ h.2.1) hg

lemma invariant : NB.Invariant 2 (I.slot.sample I.Ms t z) := by
  refine (NB.invariant_iff (sample_rep I t z)).mpr
    (ADom.eventually_local.mpr fun p hp => ?_)
  have hs : Tendsto Prod.snd (I.steps ×ˢ 𝓝 p) (𝓝 p) := tendsto_snd
  have hl := diag_limit I tendsto_fst hs.fst_nhds
  have hr := diag_limit I tendsto_fst hs.snd_nhds
  have ha := pair I t z tendsto_fst hp.1 hp.2 hl hr
  filter_upwards [ha] with ⟨i, p, q⟩ h g hg he
  have e := h.2.2 g (symm_diag I t z h hg he)
  have k : (T i).s.lam q = (T i).s.lam p := (congrArg (T i).s.lam he :)
  rw [k, e, mul_left_comm]
  rfl

lemma diag_arith (s n a f : ℝ) :
    (↑(s * (n * (a * f))) : ℂ) = a * (↑(s * n) * (f : ℂ)) := by
  rw [← mul_assoc, mul_left_comm (s * n), Complex.ofReal_mul, Complex.ofReal_mul (s * n)]

/-- The slot sample has a tidal-shape extension with our explicit amplitude. -/
lemma extension :
    Charge.Extends I.Ms (AGerm.const I.count * I.slot.sample I.Ms t z)
      (fun i => (T i).F) (fun m i => (T i).amp m) where
  invariant := (I.Ms.valid.invariant_scInv.mul
    ((NB.Invariant.const I.count).mul (invariant I t z)) :)
  diagonal :=
    (I.Ms.valid.scInv_rep.mul ((AGerm.const_rep I.count).mul (sample_rep I t z))).ofReal.congr
      (.of_forall fun _ => diag_arith ..)
  bound _ hx := extension_bound I t z hx.2
  vanishes := (empty I t z).mono fun _ h => h.1
  yaw := yaw I t z
  extreme hm := (empty I t z).mono fun _ h => h.2 _ hm.1

end Extension

/-!
## Checking amplitude estimates

Without the length-plus-one weight, at given m the amplitude multiplier
at any offset is the slot's harmonic coefficient at a certain location,
times a phase. We find the analogous datum at a **reference** point.
For the long slot the point uses a matched location and common yaw
(from the tick book), close to but not required to coincide with
the readout at centered input. By construction the reference datum
is then exactly our calibration moment (`Rig.moment`) and we count
this slot; the moment magnitudes dominate all other contributions.
Moreover, we stay very close to the reference point even with enlarged offsets.
We have analytic estimates with tiny cost, so the variations are negligible
even paying for the trail length. Lastly, this control on the enlarged range
gives the enhanced saving we need for differences across ordinary offsets.
-/

/-- Extra separation, to absorb the losses depending on maximum harmonic order. -/
structure Clear (D : Dim) (k : Knobs) : Prop where
  long : k.lo 30500 * (D.maxMoment + 1 : ℝ) < 0.00001 * k.A
  other : k.lo 40000 * (D.maxMoment + 1 : ℝ) < k.ρ / 4

lemma eventually_clear (D : Dim) : ∀ᶠ k in hierarchy, Clear D k := by
  have h : ∀ᶠ k in hierarchy, k.lo 30500 * (D.maxMoment + 1 : ℝ) < 0.00001 * k.A := by
    knobs
  have g : ∀ᶠ k in hierarchy, k.lo 40000 * (D.maxMoment + 1 : ℝ) < k.ρ / 4 := by
    knobs
  exact (h.and g).mono fun _ h => ⟨h.1, h.2⟩

lemma phase_analytic (m : ℕ) (y : ℝ) : AnalyticAt ℝ (phase m) y := by
  have a : AnalyticAt ℝ (fun y : ℝ => Complex.I * y) y :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt y)
  exact (analyticAt_cexp.restrictScalars.comp a).pow m

lemma phase_period (m : ℕ) : Function.Periodic (phase m) (2 * Real.pi) := by
  intro y
  rw [phase, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_add,
    Complex.exp_add, mul_comm Complex.I (2 * _), Complex.exp_two_pi_mul_I, mul_one]
  rfl

/-! ### Harmonic coefficient times phase, in keyed coordinates -/

abbrev Place (D : Dim) := Param × Key D.d

def point (p : Place D) : Loc D.d := (p.1, p.2.1)

abbrev wt (q : ℝ) (i : I.Step) := scaleL i.1.1.1 ^ q
local notation "w" => wt I

def seat (i : I.Step) : Place D :=
  ((I.nb i.1.1).center, I.seat i.1.1 (I.before i))

def anchor (i : I.Step) : Place D :=
  if I.tag i = Lab.special E then
    ((I.nb i.1.1).center, (I.book i.1.1).longRead)
  else seat I i

abbrev factor (m : ℕ) (i : I.Step) := (I.realized i.1.1 (I.tag i)).h m

def coef (m : ℕ) (i : I.Step) (p : Place D) : ℂ :=
  factor I m i (point p) * phase m p.2.2.2

abbrev gap := w (-0.0005 * k.A)

lemma close : (fun i => seat I i - anchor I i) =O[I.steps] gap I := by
  refine big_of_bound ?_
  filter_upwards [I.long_close] with i hi
  rw [← dist_eq_norm_sub, anchor]
  have h : 0 ≤ gap I i := (Real.rpow_pos_of_pos (scaleL.pos _) _).le
  split
  · rename_i e
    rw [seat, Prod.dist_eq]
    exact max_le ((dist_self _).le.trans h) (hi e)
  · exact (dist_self _).le.trans h

abbrev radius := I.Ms.w (-0.00001)
abbrev bound := I.Ms.w 0.00001

variable (h : Clear D k) {m : ℕ} (hm : D.Required m)
include hm

lemma harmonic : ∀ᶠ i in I.steps,
    let u := Lab.cost k (I.tag i)
    ABound (w (-u) i) (factor I m i) (point (seat I i)) (w (u * (m + 1)) i) := by
  have hall := (I.n_top.comp I.steps_row).eventually
    (eventually_all.mpr fun t => (I.installed.slot true t).harmonic m hm.1)
  filter_upwards [hall, I.carries] with i hh hc
  exact hh (I.tag i) _
    (Metric.self_subset_thickening (Real.rpow_pos_of_pos (scaleL.pos _) _) _ hc.2)

include h

lemma factor_est :
    AEst I.steps (fun i => point (seat I i)) (radius I) (factor I m) (bound I) := by
  have := I.strong
  have smaller (t : Lab.Tag E) : ∀ᶠ i in I.steps, radius I i ≤ w (-Lab.cost k t) i := by
    rw [cost_eq]; split <;> rates (large I)
  have bigger (t : Lab.Tag E) : ∀ᶠ i in I.steps, w (Lab.cost k t * (m + 1)) i ≤ bound I i := by
    rw [cost_eq]; split <;> rates (large I) [h.long, h.other,
      (Nat.cast_le (α := ℝ)).mpr hm.2]
  refine .of_bound (by rates (large I)) one_pos (isBigO_refl ..) ?_
  filter_upwards [harmonic I hm, eventually_all.mpr smaller, eventually_all.mpr bigger]
    with i hf hs hb
  rw [one_mul]
  exact (hf.shrink (hs _)).mono (hb _)

lemma coef_est :
    AEst I.steps (anchor I) (radius I) (coef I m) (bound I) := by
  have := I.strong
  have hh := factor_est I h hm
  have id := AMov.id (x := seat I) hh.pos
  have yaw : AMov I.steps (seat I) (radius I) (fun _ p => p.2.2.2) 1 :=
    id.snd.snd.snd.mono (by rates (large I))
  have est := (hh.comp_mov (f := fun _ => point) (id.fst.prodMk id.snd.fst)).mul
    (yaw.comp_periodic Real.two_pi_pos (phase_period m) (phase_analytic m))
  simp only [Pi.one_apply, mul_one] at est
  have back := (close I).neg_left
  simp only [neg_sub] at back
  exact est.move (back.trans_isLittleO (by rates (large I)))

abbrev anchored (m : ℕ) (i : I.Step) : ℂ := I.count i • coef I m i (anchor I i)
abbrev target (m : ℕ) (i : I.Step) : ℂ := I.extreme i • I.Ms.moment m i
abbrev loss := w (k.ρ / 2)

/-- At the anchor, comparison with the calibration moment is exact
on the long slot; on the others we just pay for the whole amplitude. -/
lemma residue : (fun i => anchored I m i - target I m i) =O[I.steps] loss I := by
  have := I.strong
  have e : ∀ᶠ i in I.steps, w (k.lo 40000 * (m + 1)) i ≤ w (k.ρ / 4) i := by
    rates (large I) [h.other, (Nat.cast_le (α := ℝ)).mpr hm.2]
  refine IsBigO.trans (big_of_bound ?_)
    ((I.count_big.norm_left.mul (isBigO_refl (w (k.ρ / 4)) _)).trans (by rates (large I)))
  filter_upwards [I.special, harmonic I hm, e] with i hi hc he
  rw [anchored, anchor, target, Rig.extreme]
  split
  · rename_i eq
    rw [ite_eq_left (hi.mp eq), coef, factor, eq]
    change ‖I.count i • I.Ms.moment m i - _‖ ≤ _
    rw [sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos (scaleL.pos _) _).le
  · rename_i ne
    rw [ite_eq_right (mt hi.mpr ne), zero_smul, sub_zero, norm_smul, coef, norm_mul,
      norm_phase, mul_one]
    have hh := hc.norm_le (Real.rpow_pos_of_pos (scaleL.pos _) _)
    rw [cost_eq, ite_eq_right ne] at hh
    exact mul_le_mul_of_nonneg_left (hh.trans he) (norm_nonneg _)

omit h hm

/-! ### Bounds and variation on enlarged offsets -/

abbrev Wide (D : Dim) := Alpha × D.Z

def here (i : I.Step) (y : Wide D) : Place D :=
  ((I.nb i.1.1).raw y.1, I.key i.1.1 (I.before i) y.1 (zoom I.Ms i • y.2))

/-- Weighted amplitude at zoomed offset. -/
def wide (m : ℕ) (i : I.Step) (y : Wide D) : ℂ :=
  I.count i • coef I m i (here I i y)

lemma shift (x : Wide D) :
    AEst I.steps (fun _ => x) 1 (fun i y => here I i y - anchor I i) (gap I) := by
  have := I.strong
  let T := test I x
  have id := est_id (l := T.l) x
  have f : T.Focus (fun _ y => y.1) (fun i y => zoom I.Ms i • y.2) :=
    ⟨id.fst, ((est_index (zoom I.Ms)).smul id.snd).mono (by rates T.large)⟩
  have k := f.slim (I.carries.mono fun _ h => h.1)
  have a : T.Est (gap I) (fun i y => here I i y - seat I i) :=
    ((T.raw_delta f.alpha).mono (by rates T.large)).prodMk
      (k.delta.mono (by rates T.large))
  exact AErr.trans a (AEst.const a.pos (close I))

include h hm

lemma wide_delta (x : Wide D) :
    AEst I.steps (fun _ => x) 1 (fun i y => wide I m i y - anchored I m i) 1 := by
  have := I.strong
  have s := shift I x
  have d := (coef_est I h hm).mov.comp_sub (a := here I) (b := fun i _ => anchor I i)
    (AMov.const s.pos _) s (by rates (large I))
  simp only [wide, anchored, ← smul_sub]
  exact ((AEst.const s.pos I.count_big).smul d).mono (by rates (large I))

lemma wide_target (x : Wide D) :
    AEst I.steps (fun _ => x) 1 (fun i y => wide I m i y - target I m i) (loss I) := by
  have := I.strong
  have d := wide_delta I h hm x
  exact AErr.trans (d.mono (by rates (large I))) (AEst.const d.pos (residue I h hm))

lemma wide_est (x : Wide D) :
    AEst I.steps (fun _ => x) 1 (wide I m) (I.Ms.w 0.0001) := by
  have := I.strong
  have d := wide_delta I h hm x
  have a : anchored I m =O[I.steps] I.Ms.w 0.0001 :=
    (I.count_big.smul (coef_est I h hm).isBigO).trans (by rates (large I))
  exact (AEst.const d.pos a).sub_in (d.mono (by rates (large I)))

omit h hm

/-! ### Return to ordinary offsets -/

def amp (t : ℚ) (z : D.Z) (m : ℕ) (i : I.Step) := (tile I t z i).amp m

lemma amp_eq (t : ℚ) (z y : D.Z) (m : ℕ) (i : I.Step) (x : Alpha)
    (e : zoom I.Ms i • y = z) :
    wide I m i (x, y) = amp I t z m i x := by
  subst z
  rw [amp, Tile.amp, mul_assoc]
  rfl

def back (x : Alpha) : Wide D := (x, 0)

lemma back_est (x : Alpha) :
    AEst I.steps (fun _ => x) 1 (fun _ => back (D := D)) 1 :=
  .fixed (analyticAt_id.prod analyticAt_const) tendsto_const_nhds

include h hm

/-- Offset variation: a fixed offset z corresponds to a small displacement
in the wide variables; use the wide estimate and analytic estimate on composition differences. -/
lemma diff (t : ℚ) (z : D.Z) :
    LocEst I.steps Set.univ (I.Ms.w (-0.039)) (amp I t z m - amp I t 0 m) := by
  intro x _
  have := I.strong
  let q := (zoom I.Ms)⁻¹
  have b := back_est I x
  have d : AEst I.steps (fun _ => x) 1 (fun i a => (a, q i • z) - back a) q := by
    simp only [back, Prod.mk_sub_mk, sub_self, sub_zero]
    exact (AEst.zero b.pos).prodMk
      (((est_index q).smul (.fixed analyticAt_const tendsto_const_nhds)).mono
        (by rates (large I)))
  have est := (wide_est I h hm (back x)).mov.comp_sub
    (a := fun i a => (a, q i • z)) b.mov d (by rates (large I))
  refine (est.mono (by rates (large I))).congr (.of_forall fun y => ?_)
  symm
  refine congrArg₂ (· - ·) (amp_eq I t z _ _ _ _ ?_) (amp_eq I t 0 _ _ _ _ (smul_zero _))
  exact smul_inv_smul₀ (I.Ms.scale.w_pos _ _).ne' _

omit hm

omit h in
lemma at_zero (t : ℚ) (m : ℕ) :
    amp I t 0 m = fun i x => wide I m i (back x) :=
  funext fun _ => funext fun _ => (amp_eq I t 0 _ _ _ _ (smul_zero _)).symm

lemma family (t : ℚ) :
    Charge.Family I.Ms I.extreme
      (fun z => AGerm.const I.count * I.slot.sample I.Ms t z)
      (fun z i => (tile I t z i).F) (amp I t) where
  sample := extension I t
  amp hm := by
    rw [at_zero]
    exact fun x _ => (wide_est I h hm (back x)).comp (back_est I x)
  diff hm := diff I h hm t
  moment {m} hm x := by
    have := I.strong
    have l : loss I =o[I.steps] I.Ms.moment m :=
      IsLittleO.trans_isBigO (by rates (large I)) ((I.moment_lower hm).comp_tendsto I.steps_row)
    rw [at_zero]
    have est := (wide_target I h hm (back x)).comp (back_est I x)
    exact ⟨est.mono l.norm_right.isBigO, est.isBigO.trans_isLittleO l⟩

end SlotHarm

open SlotHarm

/-- Calibration qualities of the drives from slot Hamiltonians. -/
public theorem slot_good (E : CB.Engine A) :
    ∀ᶠ k in hierarchy, ∀ I : Rig E k, I.SlotGood := by
  filter_upwards [eventually_clear D] with k hk I
  have := I.strong
  exact ⟨fun x hx => (enlarged I x hx).mono (by rates (large I)),
    field_small I, fun a => (family I hk a).quality⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF
