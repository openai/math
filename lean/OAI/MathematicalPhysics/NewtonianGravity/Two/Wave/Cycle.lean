module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Wave.ReturnMap
public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.NC.Det
import OAI.MathematicalPhysics.NewtonianGravity.NC.Derivative
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.VF.Flow

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Wave

open Set Filter NC Symp ReturnMap
open scoped Topology Real FastNormed FastBox FastBoxCLM FastCoord

/-- Field arguments. -/
abbrev Args (P E : Type) := (Small × ℝ × P) × E

/-- Initial data. -/
abbrev Data (P E : Type) := Small × P × E

def period := (2 : ℝ) * π

def band := Icc 0 period

lemma nc_period : NCConst period := by
  unfold period
  nc

lemma period_pos : 0 < period := Real.two_pi_pos
lemma band_zero : 0 ∈ band := left_mem_Icc.mpr period_pos.le
lemma band_end : period ∈ band := right_mem_Icc.mpr period_pos.le
lemma band_compact : IsCompact band := isCompact_Icc

/-- A cycle. H is the Hamiltonian *without* the s² multiplier. -/
structure Cycle (P E : Type) [FastBox E] where
  form : Bil E
  symp : IsSymp form
  H : Args P E → ℝ

namespace Cycle

variable {P E : Type} [FastBox E]
variable (C : Cycle P E)

def field (x : Args P E) : E :=
  ham (fun _ => C.form) (fun y => C.H (x.1, y)) x.2

def scaledField (x : Args P E) : E :=
  x.1.1.1 ^ 2 • C.field x

/-- Arguments to X in terms of initial data and current displacement coefficient. -/
def arguments (a : Data P E) (w : ℝ × E) : Args P E :=
  ((a.1, w.1, a.2.1), a.2.2 + a.1.1 ^ 2 • w.2)

def vec (a : Data P E) (w : ℝ × E) : ℝ × E :=
  (1, C.field (arguments a w))

variable [FastBox P] [Coord P] [Coord E]

/-- Regular locus. For an NC-constant form it suffices to check H; see
`good_of_nc`. -/
structure Good (x : Args P E) : Prop where
  H : NCAt C.H x
  field : NCAt C.field x

lemma Good.eventually {C : Cycle P E} {x : Args P E} (h : C.Good x) :
    ∀ᶠ y in 𝓝 x, C.Good y :=
  (h.H.eventually.and h.field.eventually).mono fun _ hy => ⟨hy.1, hy.2⟩

def dom (a : Data P E) : Set (ℝ × E) :=
  {w | C.Good (arguments a w)}

private lemma arguments_nc (x : Data P E × ℝ × E) :
    NCAt (fun z => arguments z.1 z.2) x :=
  let h := NCAt.id (x := x)
  (h.fst.fst.pair (h.snd.fst.pair h.fst.snd.fst)).pair
    (h.fst.snd.snd.add ((h.fst.fst.fst.pow 2).smul h.snd.snd))

lemma isOpen_dom : IsOpen {x : Data P E × ℝ × E | x.2 ∈ C.dom x.1} :=
  isOpen_iff_mem_nhds.mpr fun x hx =>
    (arguments_nc x).continuousAt.eventually (Good.eventually hx)

lemma vec_nc {x : Data P E × ℝ × E} (hx : x.2 ∈ C.dom x.1) :
    NCAt (fun z => C.vec z.1 z.2) x :=
  NCAt.one.pair ((Good.field hx).comp (x := x) (f := fun z => arguments z.1 z.2) (arguments_nc x))

/-- Rescaled ODE. -/
def vf (a : Data P E) : VF (ℝ × E) where
  dom := C.dom a
  vec := C.vec a
  isOpen := C.isOpen_dom.preimage (continuous_const.prodMk continuous_id)
  contDiff w hw :=
    ((C.vec_nc (x := (a, w)) hw).analyticAt.contDiffAt.comp w
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

/-- Valid time for the rescaled ODE. -/
def Time (a : Data P E) (t : ℝ) : Prop := t ∈ (C.vf a).times 0

def delta (a : Data P E) (t : ℝ) : E := ((C.vf a).flow t 0).2

/-- The path y(t). -/
def path (a : Data P E) (t : ℝ) : E :=
  a.2.2 + a.1.1 ^ 2 • C.delta a t

def atPath (a : Data P E) (t : ℝ) : Args P E :=
  ((a.1, t, a.2.1), C.path a t)

/-- Return displacement coefficient (for use with `ReturnMap`). -/
def coeff (a : Data P E) : P × E := (0, C.delta a period)

/-- A regular reference state at zero parameters, with
time-independent leading field at that state. -/
structure Base (z : P × E) : Prop where
  good (t) : t ∈ band → C.Good ((0, t, z.1), z.2)
  const (t) : t ∈ band → C.field ((0, t, z.1), z.2) = C.field ((0, 0, z.1), z.2)

lemma delta_zero (a : Data P E) : C.delta a 0 = 0 := by
  rw [delta, VF.flow_zero, Prod.snd_zero]

lemma path_zero (a : Data P E) : C.path a 0 = a.2.2 := by
  rw [path, delta_zero, smul_zero, add_zero]

lemma path_zero_param (z : P × E) (t : ℝ) : C.path (0, z) t = z.2 := by
  change z.2 + (0 : ℝ) ^ 2 • _ = _
  rw [sq, zero_mul, zero_smul, add_zero]

lemma step_eq (n : ℕ) (z : P × E) :
    step C.coeff n z = (z.1, C.path (small n, z) period) :=
  Prod.ext ((congrArg (z.1 + ·) (smul_zero _)).trans (add_zero _)) rfl

/-! ## The rescaled ODE -/

variable {C} {a : Data P E} {t : ℝ} {z : P × E}

lemma Time.mono (ht : C.Time a t) {u : ℝ} (hu : u ∈ uIcc 0 t) :
    C.Time a u :=
  (C.vf a).uIcc_subset_times ht hu

lemma Time.band (ht : C.Time a period) {u : ℝ} (hu : u ∈ band) :
    C.Time a u :=
  ht.mono (by rw [uIcc_of_le period_pos.le]; exact hu)

private lemma flow_fst (ht : C.Time a t) : ((C.vf a).flow t 0).1 = t := by
  let X := C.vf a
  let f := fun u => (X.flow u 0).1
  have hd {u} (hu : u ∈ X.times 0) : HasDerivAt f 1 u :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt u (X.hasDerivAt_flow hu)
  have h0 : f 0 = 0 := congrArg Prod.fst (X.flow_zero 0)
  exact (X.isOpen_times 0).eqOn_of_deriv_eq (X.ordConnected_times 0).isPreconnected
    (fun _ hu => (hd hu).differentiableAt.differentiableWithinAt)
    differentiableOn_id
    (fun u hu => (hd hu).deriv.trans (hasDerivAt_id u).deriv.symm)
    (ht.mono left_mem_uIcc) h0 ht

private lemma arg_eq (ht : C.Time a t) :
    arguments a ((C.vf a).flow t 0) = C.atPath a t :=
  Prod.ext (congrArg (fun u => (a.1, u, a.2.1)) (flow_fst ht)) rfl

lemma Time.good (ht : C.Time a t) : C.Good (C.atPath a t) := by
  rw [← arg_eq ht]
  exact (C.vf a).flow_mem ht

lemma Time.delta_deriv (ht : C.Time a t) :
    HasDerivAt (C.delta a) (C.field (C.atPath a t)) t := by
  rw [← arg_eq ht]
  exact (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t
    ((C.vf a).hasDerivAt_flow ht)

lemma Time.deriv (ht : C.Time a t) :
    HasDerivAt (C.path a) (C.scaledField (C.atPath a t)) t :=
  (ht.delta_deriv.const_smul _).const_add _

private lemma solve (f : ℝ → E) (h0 : f 0 = 0)
    (hf : ∀ u ∈ band, C.Good (arguments a (u, f u)) ∧
      HasDerivAt f (C.field (arguments a (u, f u))) u) :
    C.Time a period ∧ C.delta a period = f period := by
  have hs : (C.vf a).SolvesOn (fun u => (u, f u)) (uIcc 0 period) := by
    rw [uIcc_of_le period_pos.le]
    exact ⟨fun u hu => (hf u hu).1, fun u hu =>
      ((hasDerivAt_id' u).prodMk (hf u hu).2).hasDerivWithinAt⟩
  have h : ((0 : ℝ), f 0) = 0 := Prod.ext rfl h0
  obtain ⟨ht, he⟩ := hs.flow_end h
  exact ⟨ht, congrArg Prod.snd he⟩

private lemma delta_regular (ht : C.Time a t) :
    (∀ᶠ x in 𝓝 (a, t), C.Time x.1 x.2) ∧
      NCAt (fun x => C.delta x.1 x.2) (a, t) := by
  have hm r hr := (C.vf a).flow_mem (ht.mono (u := r) hr)
  obtain ⟨ho, ha⟩ := VF.ncAt_flow_param C.vf ht
    (fun r hr => C.isOpen_dom.mem_nhds (hm r hr)) (fun r hr => C.vec_nc (hm r hr))
  have hi : NCAt (fun x => (x.1, x.2, (0 : ℝ × E))) (a, t) :=
    NCAt.id.fst.pair (NCAt.id.snd.pair NCAt.zero)
  exact ⟨hi.continuousAt.eventually ho,
    (ha.comp (x := (a, t)) (f := fun x => (x.1, x.2, 0)) hi).snd⟩

lemma Time.eventually (ht : C.Time a t) :
    ∀ᶠ x in 𝓝 (a, t), C.Time x.1 x.2 := (delta_regular ht).1

lemma Time.atPath_nc (ht : C.Time a t) :
    NCAt (fun x => C.atPath x.1 x.2) (a, t) :=
  (arguments_nc _).comp (NCAt.id.fst.pair (NCAt.id.snd.pair (delta_regular ht).2))

/-! ## Leading solution -/

omit [FastBox P] [Coord P] [Coord E] in
private lemma arg_zero (z : P × E) (w : ℝ × E) :
    arguments (0, z) w = ((0, w.1, z.1), z.2) :=
  Prod.ext rfl (by
    change z.2 + (0 : ℝ) ^ 2 • w.2 = z.2
    rw [sq, zero_mul, zero_smul, add_zero])

lemma Base.leading (hz : C.Base z) :
    C.Time (0, z) period ∧ C.delta (0, z) period = period • C.field ((0, 0, z.1), z.2) := by
  let v := C.field ((0, 0, z.1), z.2)
  refine solve (fun u => u • v) (zero_smul _ _) (fun u hu => ?_)
  rw [arg_zero, hz.const u hu]
  refine ⟨hz.good u hu, ?_⟩
  simpa only [one_smul] using (hasDerivAt_id' u).smul_const v

lemma Base.time (hz : C.Base z) (ht : t ∈ band) : C.Time (0, z) t :=
  hz.leading.1.band ht

lemma Base.eventually_time (hz : C.Base z) :
    ∀ᶠ a' in 𝓝 (0, z), C.Time a' period :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hz.leading.1.eventually

lemma Base.late_time (hz : C.Base z) :
    ∀ᶠ p in late z, C.Time (small p.1, p.2) period :=
  (late_small z).eventually hz.eventually_time

/-- Path stays near the initial state. -/
lemma Base.limit_atPath (hz : C.Base z) (ht : t ∈ band) :
    Tendsto (fun x => C.atPath x.1 x.2) (𝓝 ((0, z), t)) (𝓝 ((0, t, z.1), z.2)) := by
  rw [← C.path_zero_param z t]
  exact (hz.time ht).atPath_nc.continuousAt

/-! ## Symmetries -/

lemma Good.diff_fiber {x : Args P E} (h : C.Good x) :
    DifferentiableAt ℝ (fun y => C.H (x.1, y)) x.2 :=
  h.H.analyticAt.differentiableAt.comp x.2
    ((differentiableAt_const _).prodMk differentiableAt_id)

variable {D : Type} [TopologicalSpace D] {d : D} {g : D × E → E} {L : E →L[ℝ] E}

/-- Affine symplectic symmetry; continuous family, one linear part.
We use this for translations and reflections. -/
structure Symmetry (C : Cycle P E) (g : D × E → E) (L : E →L[ℝ] E) : Prop where
  continuous : Continuous g
  affine (d : D) (u v : E) : g (d, u + v) = g (d, u) + L v
  preserves : Preserves C.form C.form L
  invariant (d : D) (b y) : C.H (b, g (d, y)) = C.H (b, y)

def liftFamily (g : D × E → E) (p : D × P × E) : P × E :=
  (p.2.1, g (p.1, p.2.2))

omit [Coord P] [Coord E] in
lemma Symmetry.continuous_lift (hg : C.Symmetry g L) : Continuous (liftFamily (P := P) g) :=
  continuous_snd.fst.prodMk (hg.continuous.comp (continuous_fst.prodMk continuous_snd.snd))

namespace Symmetry

variable (hg : C.Symmetry g L)
include hg

private lemma map_field {b y} (h : C.Good (b, g (d, y))) :
    L (C.field (b, y)) = C.field (b, g (d, y)) := by
  let f (v : E) := g (d, v)
  have hd : HasFDerivAt f L y := by
    have he : f = fun v => g (d, 0) + L v := by
      funext v
      rw [← hg.affine, zero_add]
    rw [he]
    exact L.hasFDerivAt.const_add _
  have hp : Preserves C.form C.form (fderiv ℝ f y) := by rw [hd.fderiv]; exact hg.preserves
  have he : (fun y => C.H (b, y)) ∘ f = (fun y => C.H (b, y)) :=
    funext (hg.invariant d b)
  have hh := hp.map_ham_const C.symp hd.differentiableAt h.diff_fiber
  rw [hd.fderiv, he] at hh
  exact hh

-- Transport the displacement coefficient simply by L.
private lemma map_path (ha : C.Time a period)
    (hm : ∀ u ∈ band, C.Good ((C.atPath a u).1, g (d, (C.atPath a u).2))) :
    C.path (a.1, liftFamily g (d, a.2)) period = g (d, C.path a period) := by
  let b := (a.1, liftFamily g (d, a.2))
  have he : C.delta b period = L (C.delta a period) := by
    refine (solve (fun u => L (C.delta a u)) (by rw [delta_zero, map_zero]) ?_).2
    intro u hu
    have he : arguments b (u, L (C.delta a u)) =
        ((C.atPath a u).1, g (d, (C.atPath a u).2)) := by
      simp only [atPath, path, hg.affine, map_smul]
      rfl
    rw [he]
    refine ⟨hm u hu, ?_⟩
    rw [← hg.map_field (hm u hu)]
    exact L.hasFDerivAt.comp_hasDerivAt u (ha.band hu).delta_deriv
  rw [path, path, he, hg.affine, map_smul]
  rfl

-- By band compactness, the transformed path stays in the regular domain.
private lemma maps_good (hz : C.Base z)
    (hz' : C.Base (liftFamily g (d, z))) :
    ∀ᶠ p in 𝓝 (d, (0, z)), ∀ u ∈ band,
      C.Good ((C.atPath p.2 u).1, g (p.1, (C.atPath p.2 u).2)) := by
  refine band_compact.eventually_forall_of_forall_eventually fun u hu => ?_
  have h := (hz.limit_atPath hu).comp
    ((continuous_fst.snd.prodMk continuous_snd).tendsto ((d, (0, z)), u))
  exact (h.fst_nhds.prodMk_nhds ((hg.continuous.tendsto _).comp
    ((continuous_fst.fst.tendsto _).prodMk_nhds h.snd_nhds))).eventually (hz'.good u hu).eventually

lemma step (hz : C.Base z) (hz' : C.Base (liftFamily g (d, z))) :
    ∀ᶠ p in late (d, z),
      step C.coeff p.1 (liftFamily g p.2) = liftFamily g (p.2.1, step C.coeff p.1 p.2.2) := by
  have hs := late_nhds (d, z)
  have ht := (tendsto_small.comp (late_top (d, z))).prodMk_nhds hs.snd_nhds
  filter_upwards [ht.eventually hz.eventually_time,
    (hs.fst_nhds.prodMk_nhds ht).eventually (hg.maps_good hz hz')] with p hp hp'
  rw [step_eq, step_eq]
  exact Prod.ext rfl (hg.map_path hp hp')

end Symmetry

/-! ## Invisibly translated direction -/

omit [FastBox P] [Coord P] [Coord E] in
private lemma field_shift {e y : E} {b : Small × ℝ × P}
    (he : ∀ y, C.H (b, y + e) = C.H (b, y)) :
    C.field (b, y + e) = C.field (b, y) := by
  change C.form.inverse (fderiv ℝ (fun y => C.H (b, y)) (y + e)) = _
  rw [← fderiv_comp_add_right, show (fun y => C.H (b, y + e)) = _ from funext he]
  rfl

omit [Coord E] in
private lemma direction_zero {F : Type} [FastBox F] {f : E → F} {f' : E →L[ℝ] F} {y : E}
    (e : E) (hd : HasFDerivAt f f' y)
    (he : ∀ᶠ z in 𝓝 y, ∀ t : ℝ, z = y + t • e → f z = f y) :
    f' e = 0 := by
  have h : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add y
  have he0 : y = y + (0 : ℝ) • e := by rw [zero_smul, add_zero]
  have ht := h.continuousAt.tendsto
  rw [← he0] at ht
  refine (hd.comp_hasDerivAt_of_eq 0 h he0).unique ?_
  exact (hasDerivAt_const _ (f y)).congr_of_eventuallyEq
    ((ht.eventually he).mono fun _ h => h _ rfl)

/-- A translation symmetry of just the leading Hamiltonian gives a
direction invisible to the leading displacement. -/
lemma invisible {e : E} (hz : ∀ᶠ z' in 𝓝 z, C.Base z')
    (he : ∀ t : ℝ, ∀ y, C.H ((0, 0, z.1), y + t • e) = C.H ((0, 0, z.1), y))
    (hd : DifferentiableAt ℝ C.coeff (0, z)) :
    fderiv ℝ C.coeff (0, z) (0, 0, e) = 0 := by
  refine direction_zero e ((hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right ..)).comp
    z.2 (hasFDerivAt_prodMk_right z.1 z.2)) ?_
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz] with y hy
  rintro t rfl
  refine Prod.ext rfl ?_
  refine hy.leading.2.trans (Eq.trans ?_ hz.self_of_nhds.leading.2.symm)
  exact congrArg (period • ·) (field_shift (he t))

/-! ## Translation moment -/

lemma Good.hasFDerivAt {x : Args P E} (h : C.Good x) :
    HasFDerivAt (fun y => x.1.1.1 ^ 2 • C.H (x.1, y))
      (C.form (C.scaledField x)) x.2 := by
  rw [scaledField, map_smul, Cycle.field, C.symp.apply_ham_const]
  exact h.diff_fiber.hasFDerivAt.const_smul (x.1.1.1 ^ 2)

/-- Conservation along the whole path; will be used to track energy,
using the clock translation symmetry. -/
lemma Time.shift_moment (ht : C.Time a t) (e : E)
    (he : ∀ b y, ∀ u : ℝ, C.H (b, y + u • e) = C.H (b, y)) :
    C.form e (C.path a t) = C.form e a.2.2 := by
  have h (s : ℝ) (hs : C.Time a s) :
      HasDerivAt (fun u => C.form e (C.path a u)) 0 s := by
    refine ((C.form e).hasFDerivAt.comp_hasDerivAt s hs.deriv).congr_deriv ?_
    rw [C.symp.skew, neg_eq_zero]
    refine direction_zero e hs.good.hasFDerivAt (.of_forall ?_)
    rintro _ t rfl
    rw [he]
  have hc := ((C.vf a).isOpen_times 0).is_const_of_deriv_eq_zero
    ((C.vf a).ordConnected_times 0).isPreconnected
    (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (h s hs).deriv) ht (ht.mono left_mem_uIcc)
  rwa [path_zero] at hc

/-! ## Form preservation -/

/-- Moving with phase-time is canonical (on parameter fibers). -/
lemma Time.preserves (ht : C.Time a t) :
    Preserves C.form C.form
      (fderiv ℝ (fun y => C.path (a.1, a.2.1, y) t) a.2.2) := by
  let f (u : ℝ) (y : E) := C.path (a.1, a.2.1, y) u
  let H (u : ℝ) (y : E) := a.1.1 ^ 2 • C.H ((a.1, u, a.2.1), y)
  refine preserves_of_hamilton (Ω := fun _ => C.form) (f := f) (a := 0) (b := t) (H := H)
    (fun _ _ => isClosedAt_const C.symp.skew _) ?_ ?_ (.of_forall fun _ => path_zero ..)
  · intro u hu
    have hi : ContDiffAt ℝ ⊤ (fun x => ((a.1, a.2.1, x.2), x.1)) (u, a.2.2) :=
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id.snd)).prodMk
        contDiffAt_id.fst
    exact ((ht.mono hu).atPath_nc.analyticAt.contDiffAt.comp (u, a.2.2) hi).snd.of_le le_top
  · intro u hu
    have hi : Tendsto (fun y => ((a.1, a.2.1, y), u)) (𝓝 a.2.2) (𝓝 (a, u)) :=
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).prodMk_nhds
        tendsto_const_nhds
    filter_upwards [hi.eventually (ht.mono hu).eventually] with y hy
    have hv : vel f u y = _ := hy.deriv.deriv
    rw [hv]
    exact hy.good.hasFDerivAt

lemma Base.preserves (hz : C.Base z) :
    ∀ᶠ p in late z, Preserves C.form C.form (vertical (step C.coeff p.1) p.2) := by
  refine hz.late_time.mono fun p hp => ?_
  have he : fiber (step C.coeff p.1) p.2.1 =
      (fun y => C.path (small p.1, p.2.1, y) period) := by
    funext y
    rw [fiber, step_eq]
  rw [vertical, he]
  exact hp.preserves

/-! ## NC evaluation -/

lemma good_of_nc {x : Args P E} (hh : NCAt C.H x) (hf : NCConst C.form) :
    C.Good x := by
  have hi : NCAt (fun _ => ContinuousLinearMap.inr ℝ (Small × ℝ × P) E) x := by nc
  have hd : NCAt (fun y => fderiv ℝ (fun z => C.H (y.1, z)) y.2) x :=
    (hh.fderiv.clm_comp hi).congr (hh.eventually.mono fun y hy =>
      (fderiv_slice_right (x := y.1) (y := y.2) hy.analyticAt.differentiableAt).symm)
  exact ⟨hh, (NCAt.const hf.inverse).clm_apply hd⟩

lemma Base.nc_coeff (hz : C.Base z) : NCAt C.coeff (0, z) :=
  NCAt.zero.pair ((delta_regular (hz.time band_end)).2.comp (f := fun a => (a, period))
    (NCAt.id.pair (NCAt.const nc_period)))

/-! ## Symmetries transported to limiting data -/

namespace Base
variable (hz : C.Base z) (S : Solution C.coeff)
include hz

private lemma equiv (hg : C.Symmetry g L) (he : g (d, z.2) = z.2) :
    ∀ᶠ p in late (d, z),
      S.B p.1 (liftFamily g p.2) = liftFamily g (p.2.1, S.B p.1 p.2.2) := by
  have h : liftFamily g (d, z) = z := Prod.ext rfl he
  have hz' := h.symm ▸ hz
  exact S.equivariant_family hz.nc_coeff hz'.nc_coeff
    (.of_forall fun _ => hg.continuous_lift.continuousAt) (hg.step hz hz')

lemma equiv_translate (g : ℝ × E → E) (v : ℝ → E) (hv : Continuous v)
    (h0 : v 0 = 0) (hg : g = fun p => p.2 + v p.1)
    (he : ∀ a t, C.H (a.1, g (t, a.2)) = C.H a) :
    ∀ᶠ p in late ((0 : ℝ), z),
      S.B p.1 (liftFamily g p.2) = liftFamily g (p.2.1, S.B p.1 p.2.2) := by
  subst g
  refine hz.equiv S ⟨continuous_snd.add (hv.comp continuous_fst),
    fun _ _ _ => add_right_comm .., preserves_id _, fun t b y => he (b, y) t⟩ ?_
  rw [h0, add_zero]

/-- For a fixed linear symmetry we also record that fixed points can be
detected equally well on the cycle. -/
lemma equiv_linear (L : E →L[ℝ] E) (f : P × E → P × E)
    (hf : f = fun w => (w.1, L w.2)) (h : f z = z)
    (hp : Preserves C.form C.form L)
    (he : ∀ b y, C.H (b, L y) = C.H (b, y)) :
    ∀ᶠ p in late z,
      S.B p.1 (f p.2) = f (S.B p.1 p.2) ∧
      (f (S.B p.1 p.2) = S.B p.1 p.2 → f p.2 = p.2) := by
  let g (p : Unit × E) := L p.2
  have hg : C.Symmetry g L :=
    ⟨L.continuous.comp continuous_snd, fun _ => map_add L, hp, fun _ => he⟩
  have ht0 := (tendsto_const_nhds (x := ())).prodMk_nhds (late_nhds z)
  have ht : Tendsto (fun p => f p.2) (late z) (𝓝 z) := by
    conv_rhs => rw [← h]
    subst f
    exact (hg.continuous_lift.tendsto _).comp ht0
  have hl := (S.valid _ hz.nc_coeff).laws
  subst f
  have hfix : g ((), z.2) = z.2 := congrArg Prod.snd h
  filter_upwards [(late_map ht0).eventually (hz.equiv S hg hfix),
    hl, (late_map ht).eventually hl] with p he h1 h2
  exact ⟨he, fun h0 => h2.AB.symm.trans ((congrArg _ (he.trans h0)).trans h1.AB)⟩

end Base

end Cycle
end OAI.MathematicalPhysics.NewtonianGravity.Two.Wave
