module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf.Active
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Calculus of leaf potentials

A local frame means that the time-wing coordinates parametrize an
immersed front in contact space, with fixed-time fixed-label directions
annihilating the contact form. (`Frame`, `Exposure`.) We use this and
positive variation across labels to prove

* patch selection for regular and singular leaf projections;
* local inversion and Legendre formulas;
* relations between singularities and potential Hessians.

This is the leaf calculus used in Ce3–4. The geometric check of
the frame hypotheses for slot rays is separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf

open SmoothBranching.Extensions

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Hb _root_.Filter _root_.Set
open Bichar hiding Phase
open scoped Topology _root_.ContDiff FastInstances Matrix.Norms.Elementwise FastInstances.Normed

open Function

private lemma bij {A : X →L[ℝ] Y} (h : Injective A) : Bijective A :=
  ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) (by simp [X, Y, U, Wing, Side])).mp h⟩

/-- Spatial coordinates of the cut. -/
def axes (f : Face) : V 3 ≃L[ℝ] Cut.Pos := Cut.front f.1 f.2

/-- Tangent with time and label fixed. -/
def Vertical (v : X) : Prop := v.1 = 0 ∧ v.2.1 = 0

namespace Patch

variable (p : Patch) (d : Book) (x : X)

def pos (x : X) : V 3 := (p.ray d x).1

def key (x : X) : ℝ := if p.central then x.2.1 else d.label (p.addr x)

lemma coords_def : p.coords d x = (x.1, p.key d x, p.mode.uv (p.point d x)) := rfl

lemma point_pos : (p.point d x).1 = axes p.face (p.pos d x) := by
  change axes p.face (_ - 0) = _
  rw [sub_zero]
  rfl

/-- Variation in cut coordinates. -/
def DP : X →L[ℝ] Phase := fderiv ℝ (p.point d) x

def DX (v : X) : V 2 := (p.DP d x v).1.2
def DH (v : X) : V 2 := (p.DP d x v).2

/-- Raw frame. Mode independent and before requiring patch resolution. -/
structure Frame : Prop where
  cd_point : ContDiffAt ℝ 2 (p.point d) x
  cd_key : ContDiffAt ℝ 2 (p.key d) x
  scale : ∃ a > 0, ∀ v, fderiv ℝ (p.key d) x v = a * v.2.1
  contact : ∃ c > 0, ∀ v, v.1 = 0 → pair (p.point d x) (p.DP d x v) = c * v.2.1
  immersion : ∀ v, v.1 = 0 → p.DP d x v = 0 → v = 0

/-- A frame near the given point. -/
def Exposure : Prop := ∀ᶠ y in 𝓝 x, p.Frame d y

namespace Frame

variable {p d x} (h : p.Frame d x)
include h

private lemma diff : DifferentiableAt ℝ (p.point d) x :=
  h.cd_point.differentiableAt (by decide)

lemma cd_pos : ContDiffAt ℝ 2 (p.pos d) x := by
  have : p.pos d = (axes p.face).symm ∘ (fun x => (p.point d x).1) := by
    funext y
    simp only [comp_apply, point_pos, ContinuousLinearEquiv.symm_apply_apply]
  rw [this]
  exact (axes p.face).symm.contDiff.contDiffAt.comp x h.cd_point.fst

private lemma d_pos : HasFDerivAt (p.pos d) (fderiv ℝ (p.pos d) x) x :=
  (h.cd_pos.differentiableAt (by decide)).hasFDerivAt

lemma dp_pos (v) :
    (p.DP d x v).1 = axes p.face (fderiv ℝ (p.pos d) x v) :=
  DFunLike.congr_fun (h.diff.hasFDerivAt.fst.unique
    (((axes p.face).hasFDerivAt.comp x h.d_pos).congr_of_eventuallyEq
      (.of_forall (point_pos p d)))) v

lemma cd_coords : ContDiffAt ℝ 2 (p.coords d) x :=
  contDiffAt_fst.prodMk (h.cd_key.prodMk (p.mode.cd_uv.contDiffAt.comp x h.cd_point))

lemma dcoords (v) :
    fderiv ℝ (p.coords d) x v = (v.1, fderiv ℝ (p.key d) x v,
      p.mode.uv (p.DP d x v)) := by
  have du := ((p.mode.cd_uv (k := 2)).differentiable (by decide) _).hasFDerivAt.comp
    x h.diff.hasFDerivAt
  have dk := (h.cd_key.differentiableAt (by decide)).hasFDerivAt
  rw [← p.mode.d_uv (p.point d x)]
  exact DFunLike.congr_fun ((hasFDerivAt_id x).fst.prodMk (dk.prodMk du)).fderiv v

lemma dcoords_vertical (v) (u) :
    fderiv ℝ (p.coords d) x v = (0, 0, u) ↔
      Vertical v ∧ p.mode.uv (p.DP d x v) = u := by
  obtain ⟨a, ha, hk⟩ := h.scale
  rw [h.dcoords, hk]
  simp only [Prod.mk.injEq, mul_eq_zero, ha.ne', false_or, ← and_assoc, Vertical]

lemma annihilates {v} (hv : Vertical v) :
    pair (p.point d x) (p.DP d x v) = 0 := by
  obtain ⟨_, _, hk⟩ := h.contact
  rw [hk v hv.1, hv.2, mul_zero]

lemma pos_zero {v : X} (t : v.1 = 0) :
    fderiv ℝ (p.pos d) x v = 0 ↔ Vertical v ∧ p.DX d x v = 0 := by
  rw [← (axes p.face).map_eq_zero_iff, ← h.dp_pos]
  constructor
  · intro e
    obtain ⟨c, hc, hk⟩ := h.contact
    have eq := (hk v t).symm
    simp only [pair, e, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero] at eq
    exact ⟨⟨t, (mul_eq_zero.mp eq).resolve_left hc.ne'⟩, congrArg Prod.snd e⟩
  · rintro ⟨hv, e⟩
    change (p.DP d x v).1.2 = 0 at e
    have eq := h.annihilates hv
    rw [pair, e, dotProduct_zero, sub_zero] at eq
    exact Prod.ext eq e

lemma zero (v) (hv : Vertical v) (hx : p.DX d x v = 0)
    (hh : p.DH d x v = 0) : v = 0 :=
  h.immersion v hv.1 (Prod.ext (by
    rw [h.dp_pos, (h.pos_zero hv.1).mpr ⟨hv, hx⟩, map_zero]
    rfl) hh)

private lemma inserted (w : Wing) :
    fderiv ℝ (fun v => (d.dir ⟨p.center.i, x.1, v⟩).1) x.2 w =
      fderiv ℝ (p.pos d) x (0, w) :=
  let e : HasFDerivAt (fun v => (x.1, v)) (ContinuousLinearMap.inr ℝ ℝ Wing) x.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  DFunLike.congr_fun (h.d_pos.comp x.2 (f := fun v => (x.1, v)) e).fderiv w

/-- Spatial projection at fixed observation time. -/
public lemma regular_iff_image :
    d.Regular (p.addr x) ↔
      ∀ v, v.1 = 0 → fderiv ℝ (p.pos d) x v = 0 → v = 0 := by
  let A := fderiv ℝ (fun v => (d.dir ⟨p.center.i, x.1, v⟩).1) x.2
  constructor
  · intro hr
    rintro ⟨t, v⟩ rfl e
    refine Prod.ext rfl (hr.injective ?_)
    change A v = A 0
    rw [map_zero, h.inserted]
    exact e
  · intro hi
    have ha : Injective A := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      exact congrArg Prod.snd (hi (0, w) rfl ((h.inserted w).symm.trans hw))
    exact ⟨ha, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by simp [Wing, Side, V])).mp ha⟩

lemma regular :
    d.Regular (p.addr x) ↔ ∀ v, Vertical v → p.DX d x v = 0 → v = 0 := by
  rw [h.regular_iff_image]
  exact ⟨fun hh v hv hx => hh v hv.1 ((h.pos_zero hv.1).mpr ⟨hv, hx⟩),
    fun hh v hv hx => (h.pos_zero hv).mp hx |>.elim (hh v)⟩

lemma blind :
    d.Blind (p.addr x) ↔ ∀ v, Vertical v → p.DX d x v = 0 := by
  let A := fderiv ℝ (fun w => (d.dir ⟨p.center.i, x.1, x.2.1, w⟩).1) x.2.2
  change A = 0 ↔ _
  have hA (w) : A w = fderiv ℝ (p.pos d) x (0, 0, w) :=
    let e := (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2.2).prodMk
      ((hasFDerivAt_const x.2.1 x.2.2).prodMk (hasFDerivAt_id _))
    DFunLike.congr_fun (h.d_pos.comp x.2.2 (f := fun v => (x.1, x.2.1, v)) e).fderiv w
  constructor
  · rintro ha ⟨t, a, v⟩ ⟨rfl, rfl⟩
    have e : fderiv ℝ (p.pos d) x (0, 0, v) = 0 := by rw [← hA, ha]; rfl
    exact ((h.pos_zero rfl).mp e).2
  · intro hx
    refine DFunLike.ext _ _ fun w => (hA w).trans ?_
    have hv : Vertical (0, 0, w) := ⟨rfl, rfl⟩
    exact (h.pos_zero rfl).mpr ⟨hv, hx _ hv⟩

lemma jac :
    Bijective (fderiv ℝ (p.coords d) x) ↔
      ∀ v, Vertical v → p.mode.uv (p.DP d x v) = 0 → v = 0 := by
  constructor
  · intro ha v hv hx
    apply ha.injective
    rw [map_zero]
    exact (h.dcoords_vertical v 0).mpr ⟨hv, hx⟩
  · intro hz
    have ha : Injective (fderiv ℝ (p.coords d) x) := by
      rw [injective_iff_map_eq_zero]
      exact fun v hv => (h.dcoords_vertical v 0).mp hv |>.elim (hz v)
    exact bij ha

end Frame

variable {p d x}

lemma Exposure.frame (h : p.Exposure d x) : p.Frame d x :=
  Filter.Eventually.self_of_nhds h

lemma Exposure.isotropic (h : p.Exposure d x) {v w}
    (hv : Vertical v) (hw : Vertical w) :
    p.DH d x v ⬝ᵥ p.DX d x w = p.DH d x w ⬝ᵥ p.DX d x v := by
  have form {w} (hw : Vertical w) (v) :
      p.DH d x v ⬝ᵥ p.DX d x w =
        pair (p.point d x) (fderiv ℝ (fderiv ℝ (p.point d)) x v w) := by
    have dd := (h.frame.cd_point.fderiv_right (m := 1) le_rfl).differentiableAt
      (by decide)
    have H := (ContinuousLinearMap.apply ℝ Phase w).hasFDerivAt.comp x dd.hasFDerivAt
    have L := H.fst.fst
    have R := (dotProductB.hasFDerivAt.comp x
      h.frame.diff.hasFDerivAt.snd).clm_apply H.fst.snd
    rw [pair, eq_sub_iff_add_eq, add_comm]
    refine DFunLike.congr_fun (R.unique (L.congr_of_eventuallyEq ?_)) v
    filter_upwards [h] with y hy
    exact (sub_eq_zero.mp (hy.annihilates hw)).symm
  rw [form hw, form hv, h.frame.cd_point.isSymmSndFDerivAt (by simp) v w]

/-! ## Selection -/

lemma pair_axes (i : Fin 2) (x y : V 2) :
    x ⬝ᵥ y = x i * y i + x i.rev * y i.rev := by
  rw [dotProduct, Fin.sum_univ_two]
  fin_cases i
  · rfl
  · exact add_comm ..

lemma zero_axes (x : V 2) {i : Fin 2} (h : x i = 0) (g : x i.rev = 0) :
    x = 0 := by
  funext j
  fin_cases i <;> fin_cases j
  · exact h
  · exact g
  · exact g
  · exact h

private lemma zero_pair (x : V 2) :
    (x 0, x 1) = (0 : U) ↔ x = 0 :=
  ⟨fun h => zero_axes x (i := 0) (congrArg Prod.fst h) (congrArg Prod.snd h),
    fun h => by rw [h]; rfl⟩

namespace Frame

variable (h : p.Frame d p.center.x) (hf : p.Faces d)
include h hf

lemma fits :
    p.Fits d ↔ ∀ v, Vertical v → p.mode.uv (p.DP d p.center.x v) = 0 → v = 0 := by
  rw [← h.jac]
  exact ⟨fun hp => hp.jac, Fits.mk hf⟩

lemma graph (hg : p.mode = .graph) : p.Fits d ↔ d.Regular p.center := by
  rw [h.fits hf, hg]
  refine Iff.trans ?_ h.regular.symm
  simp only [Mode.uv, zero_pair]
  rfl

lemma dual (hd : p.mode = .dual) (hb : d.Blind p.center) : p.Fits d := by
  rw [h.fits hf, hd]
  intro v hv hy
  exact h.zero v hv (h.blind.mp hb v hv) ((zero_pair _).mp hy)

end Frame

namespace Exposure

variable (h : p.Exposure d p.center.x)
include h

private lemma fits_mode (hf : p.Faces d) (m : Mode) :
    Fits {p with mode := m} d ↔
      ∀ v, Vertical v → m.uv (p.DP d p.center.x v) = 0 → v = 0 := by
  have : Frame {p with mode := m} d p.center.x :=
    ⟨h.frame.cd_point, h.frame.cd_key, h.frame.scale,
      h.frame.contact, h.frame.immersion⟩
  exact this.fits ⟨hf.good, hf.peeled, hf.valid⟩

private lemma mixed_axis (hf : p.Faces d) (i : Fin 2)
    (z : X) (hz : Vertical z) (hzx : p.DX d p.center.x z i ≠ 0) :
    ∃ b, Fits {p with mode := .mixed i b} d := by
  /- Choose a curl giving good coordinates. -/
  simp only [h.fits_mode hf]
  let j := i.rev
  let R := p.DX d p.center.x
  let S := p.DH d p.center.x
  have lag {v w} (hv : Vertical v) (hw : Vertical w) :
      S v i * R w i + S v j * R w j = S w i * R v i + S w j * R v j :=
    (pair_axes i (S v) (R w)).symm.trans ((h.isotropic hv hw).trans (pair_axes ..))
  have uniq {v} (hv : Vertical v) (hx : R v = 0) (hy : S v j = 0) : v = 0 := by
    have e := lag hv hz
    rw [hy, hx, zero_mul, add_zero] at e
    have : S v i = 0 :=
      (mul_eq_zero.mp (show S v i * R z i = 0 by simpa using e)).resolve_right hzx
    exact h.frame.zero v hv hx (zero_axes _ this hy)
  by_contra! bad
  obtain ⟨v, hv, hx, hne⟩ := bad false
  obtain ⟨w, hw, hy, hme⟩ := bad true
  have vx : R v i = 0 := congrArg Prod.fst hx
  have wx : R w i = 0 := congrArg Prod.fst hy
  have vy : S v j = 0 := by
    have : S v j + 0 * R v j = 0 := congrArg Prod.snd hx
    rwa [zero_mul, add_zero] at this
  have wy : S w j + 1 * R w j = 0 := congrArg Prod.snd hy
  have e := lag hw hv
  rw [vx, wx, vy, zero_mul, mul_zero, mul_zero, zero_add, zero_add] at e
  rcases mul_eq_zero.mp e with hy|hx
  · rw [hy, one_mul, zero_add] at wy
    exact hme (uniq hw (zero_axes _ wx wy) hy)
  · exact hne (uniq hv (zero_axes _ vx hx) vy)

lemma mixed (hf : p.Faces d) (hb : ¬d.Blind p.center) :
    ∃ i b, Fits {p with mode := .mixed i b} d := by
  obtain ⟨z, hz, hx⟩ : ∃ z, Vertical z ∧ p.DX d p.center.x z ≠ 0 := by
    by_contra! bad; exact hb (h.frame.blind.mpr bad)
  obtain ⟨i, hi⟩ : ∃ i, p.DX d p.center.x z i ≠ 0 := by
    by_contra! bad; exact hx (funext bad)
  exact ⟨i, h.mixed_axis hf i z hz hi⟩

lemma mixed_regular (hf : p.Faces d) (hr : d.Regular p.center) (i) :
    ∃ b, Fits {p with mode := .mixed i b} d := by
  let q := {p with mode := .graph}
  have hq : q.Frame d q.center.x :=
    ⟨h.frame.cd_point, h.frame.cd_key, h.frame.scale,
      h.frame.contact, h.frame.immersion⟩
  have fit := (hq.graph ⟨hf.good, hf.peeled, hf.valid⟩ rfl).mpr hr
  obtain ⟨v, hv⟩ := fit.jac.surjective (0, 0, 1, 1)
  obtain ⟨va, vx⟩ := (hq.dcoords_vertical ..).mp hv
  apply h.mixed_axis hf i v va
  have : p.DX d p.center.x v i = 1 := by
    fin_cases i
    · exact congrArg Prod.fst vx
    · exact congrArg Prod.snd vx
  exact this.symm ▸ one_ne_zero

end Exposure

/-! ## Differential calculus on a resolved patch -/

variable (p d x)

/-- Vertical lift. -/
def tip (u : U) : X := fderiv ℝ (p.lift d) (p.coords d x) (0, 0, u)

structure Lined : Prop where
  exposure : p.Exposure d x
  cd : ContDiffAt ℝ 2 (p.lift d) (p.coords d x)
  lift_coords : ∀ᶠ z in 𝓝 x, p.lift d (p.coords d z) = z
  coords_lift : ∀ᶠ y in 𝓝 (p.coords d x), p.coords d (p.lift d y) = y

namespace Lined

variable {p d x} (h : p.Lined d x)
include h

lemma frame : p.Frame d x := h.exposure.frame

lemma here : p.lift d (p.coords d x) = x := h.lift_coords.self_of_nhds

lemma tends : Tendsto (p.lift d) (𝓝 (p.coords d x)) (𝓝 x) := by
  have ha := h.cd.continuousAt.tendsto
  rwa [h.here] at ha

lemma eventually : ∀ᶠ z in 𝓝 x, p.Lined d z := by
  have t := h.frame.cd_coords.continuousAt
  have ef : ∀ᶠ z in 𝓝 x, p.Exposure d z :=
    Filter.Eventually.eventually_nhds h.exposure
  filter_upwards [ef, t.eventually (h.cd.eventually (by decide)),
    h.lift_coords.eventually_nhds, t.eventually h.coords_lift.eventually_nhds] with z a b c d
  exact ⟨a, b, c, d⟩

lemma inverse_eventually : ∀ᶠ y in 𝓝 (p.coords d x), p.Lined d (p.lift d y) :=
  h.tends.eventually h.eventually

private lemma lift_has :
    HasFDerivAt (p.lift d) (fderiv ℝ (p.lift d) (p.coords d x)) (p.coords d x) :=
  (h.cd.differentiableAt (by decide)).hasFDerivAt

lemma left (v) :
    fderiv ℝ (p.lift d) (p.coords d x) (fderiv ℝ (p.coords d) x v) = v :=
  DFunLike.congr_fun ((h.lift_has.comp x
    (h.frame.cd_coords.differentiableAt (by decide)).hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq h.lift_coords)) v

private lemma post {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} {L : X →L[ℝ] F} (hf : HasFDerivAt f L x) :
    HasFDerivAt (f ∘ p.lift d)
      (L.comp (fderiv ℝ (p.lift d) (p.coords d x))) (p.coords d x) :=
  (show HasFDerivAt f L (p.lift d (p.coords d x)) from h.here.symm ▸ hf).comp _ h.lift_has

lemma right (v) :
    fderiv ℝ (p.coords d) x (fderiv ℝ (p.lift d) (p.coords d x) v) = v :=
  DFunLike.congr_fun ((h.post
    (h.frame.cd_coords.differentiableAt (by decide)).hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq h.coords_lift)) v

lemma vertical (u) : Vertical (p.tip d x u) :=
  ((h.frame.dcoords_vertical _ u).mp (h.right _)).1

lemma uv (u) : p.mode.uv (p.DP d x (p.tip d x u)) = u :=
  ((h.frame.dcoords_vertical _ u).mp (h.right _)).2

lemma reaches {v} (hv : Vertical v) : p.tip d x (p.mode.uv (p.DP d x v)) = v := by
  rw [tip, ← (h.frame.dcoords_vertical ..).mpr ⟨hv, rfl⟩, h.left]

lemma value : p.G d (p.coords d x) = p.mode.height (p.point d x) := by
  rw [G, h.here]

private lemma dG :
    HasFDerivAt (p.G d)
      (((fderiv ℝ p.mode.height (p.point d x)).comp (p.DP d x)).comp
        (fderiv ℝ (p.lift d) (p.coords d x))) (p.coords d x) :=
  h.post ((((p.mode.cd_height (k := 1)).differentiable
    (by decide) _).hasFDerivAt).comp x h.frame.diff.hasFDerivAt)

lemma across : 0 < fderiv ℝ (p.G d) (p.coords d x) (0, 1, 0) := by
  let v := fderiv ℝ (p.lift d) (p.coords d x) (0, 1, 0)
  have e : fderiv ℝ (p.coords d) x v = (0, 1, 0) := h.right _
  obtain ⟨a, ha, eq⟩ := h.frame.scale
  rw [h.frame.dcoords, eq] at e
  obtain ⟨t, ea, eu⟩ : v.1 = 0 ∧ a*v.2.1 = 1 ∧ p.mode.uv (p.DP d x v) = 0 := by
    simpa only [Prod.mk.injEq] using e
  obtain ⟨c, hc, hp⟩ := h.frame.contact
  rw [h.dG.fderiv]
  change 0 < fderiv ℝ p.mode.height (p.point d x) (p.DP d x v)
  rw [Mode.d_height, hp v t, eu]
  have hv : 0 < v.2.1 :=
    pos_of_mul_pos_right (by rw [ea]; exact one_pos) ha.le
  simpa using mul_pos hc hv

omit h in
lemma du_of {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Y → F} {L : Y →L[ℝ] F} {y : Y} (hf : HasFDerivAt f L y) (u) :
    du f y u = L (0, 0, u) := by
  rcases y with ⟨t, ℓ, b⟩
  exact DFunLike.congr_fun (hf.comp (f := fun z => (t, ℓ, z)) b
    ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk
      (hasFDerivAt_id _)))).fderiv u

lemma gradient (u) :
    du (p.G d) (p.coords d x) u =
      let N := p.mode.normal (p.point d x)
      N.1 * u.1 + N.2 * u.2 := by
  rw [du_of h.dG]
  change fderiv ℝ p.mode.height (p.point d x) (p.DP d x (p.tip d x u)) = _
  rw [Mode.d_height, h.frame.annihilates (h.vertical u), zero_add, h.uv]

open ContinuousLinearMap in
private def dot : U →L[ℝ] U →L[ℝ] ℝ :=
  (fst ℝ ℝ ℝ).smulRight (fst ..) + (snd ℝ ℝ ℝ).smulRight (snd ..)

private lemma gradient_germ :
    du (p.G d) =ᶠ[𝓝 (p.coords d x)] (dot ∘ p.mode.normal ∘ p.point d) ∘ p.lift d := by
  filter_upwards [h.inverse_eventually, h.coords_lift] with y hy he
  refine DFunLike.ext _ _ fun u => ?_
  nth_rw 1 [← he]
  exact hy.gradient u

lemma second (u v) :
    du (du (p.G d)) (p.coords d x) u v =
      let N := p.mode.normal (p.DP d x (p.tip d x u))
      N.1 * v.1 + N.2 * v.2 := by
  have hn := (((p.mode.cd_normal (k := 1)).differentiable
    (by decide) _).hasFDerivAt).comp x h.frame.diff.hasFDerivAt
  rw [du_of ((h.post (dot.hasFDerivAt.comp x hn)).congr_of_eventuallyEq h.gradient_germ)]
  change dot (fderiv ℝ p.mode.normal (p.point d x) (p.DP d x (p.tip d x u))) v = _
  rw [Mode.d_normal]
  rfl

lemma dual (hd : p.mode = .dual) (hb : d.Blind (p.addr x)) :
    du (du (p.G d)) (p.coords d x) = 0 := by
  refine DFunLike.ext _ _ fun u => DFunLike.ext _ _ fun v => ?_
  rw [h.second, hd]
  change -p.DX d x (p.tip d x u) 0 * _ + -p.DX d x (p.tip d x u) 1 * _ = 0
  rw [(h.frame.blind.mp hb) _ (h.vertical u)]
  simp

lemma dual_motion (hd : p.mode = .dual) :
    let v := p.tip d x (0, 1)
    p.alarm d (p.coords d x) = -p.DX d x v 1 ∧
    p.DH d x v 0 = 0 ∧ p.DH d x v 1 = 1 := by
  have e := h.uv (0, 1)
  rw [hd] at e
  refine ⟨?_, Prod.ext_iff.mp e⟩
  change du (du (p.G d)) (p.coords d x) (0, 1) (0, 1) = _
  rw [h.second, hd]
  simp only [mul_zero, mul_one, zero_add]
  rfl

lemma mixed_motion {i b} (hm : p.mode = .mixed i b) :
    let v := p.tip d x (0, 1)
    p.alarm d (p.coords d x) = -p.DX d x v i.rev ∧
    p.DX d x v i = 0 ∧
    p.DH d x v i.rev + curl b * p.DX d x v i.rev = 1 := by
  have e := h.uv (0, 1)
  rw [hm] at e
  refine ⟨?_, Prod.ext_iff.mp e⟩
  change du (du (p.G d)) (p.coords d x) (0, 1) (0, 1) = _
  rw [h.second, hm]
  simp only [mul_zero, mul_one, zero_add]
  rfl

lemma tip_ne : p.tip d x (0, 1) ≠ 0 := by
  have e : fderiv ℝ (p.coords d) x (p.tip d x (0, 1)) = (0, 0, 0, 1) := h.right _
  intro he
  rw [he, map_zero] at e
  exact zero_ne_one (congrArg (fun y : Y => y.2.2.2) e)

lemma mixed {i b} (hm : p.mode = .mixed i b) :
    d.Regular (p.addr x) ↔ p.alarm d (p.coords d x) ≠ 0 := by
  let w := p.tip d x (0, 1)
  let j := i.rev
  obtain ⟨eq, hx, _⟩ := h.mixed_motion hm
  rw [eq, neg_ne_zero, h.frame.regular]
  constructor
  · intro hr hy
    exact h.tip_ne (hr w (h.vertical _) (zero_axes _ hx hy))
  · intro ha v hv hx
    let s := p.DH d x v j
    have eu : p.mode.uv (p.DP d x v) = (0, s) := by
      rw [hm]
      change (p.DX d x v i, s + curl b * p.DX d x v j) = _
      rw [hx]
      simp
    have e : v = s • w := by
      calc
        _ = p.tip d x (0, s) := eu ▸ (h.reaches hv).symm
        _ = _ := by simp [tip, w, ← map_smul]
    have hz : s * p.DX d x w j = 0 := by
      rw [e, DX, map_smul] at hx
      exact congrFun hx j
    rw [e, (mul_eq_zero.mp hz).resolve_right ha, zero_smul]

end Lined

lemma Lined.cd_tip {p : Patch} {d : Book} {x : X}
    (h : p.Lined d x) (u) :
    ContDiffAt ℝ 1 (fun z => p.tip d z u) x :=
  ((h.cd.fderiv_right (m := 1) le_rfl).comp x
    (h.frame.cd_coords.of_le (by decide))).clm_apply contDiffAt_const

end Patch

/-! ## Inversion with parameters and moving center -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Inversion

private def nearest (f : E → X → Y) (x : X) (u : E) (y : Y) : X :=
  Classical.epsilon fun z => f u z = y ∧ ∀ w, f u w = y → dist z x ≤ dist w x

private structure Runs (f : E → X → Y) (e : E) (x : X) (m : ℕ) : Prop where
  one : 1 ≤ m
  cd : ContDiffAt ℝ m (Function.uncurry f) (e, x)
  inv : ContDiffAt ℝ m (Function.uncurry (nearest f x)) (e, f e x)
  left : ∀ᶠ z in 𝓝 (e, x), nearest f x z.1 (f z.1 z.2) = z.2
  right : ∀ᶠ z in 𝓝 (e, f e x), f z.1 (nearest f x z.1 z.2) = z.2
  moves : ∀ᶠ z in 𝓝 ((e, f e x), x), nearest f z.2 z.1.1 z.1.2 = nearest f x z.1.1 z.1.2

variable {f : E → X → Y} {e : E} {x : X} {m : ℕ}

private lemma forward (h : ContDiffAt ℝ m (Function.uncurry f) (e, x)) :
    Tendsto (fun z => (z.1, f z.1 z.2)) (𝓝 (e, x)) (𝓝 (e, f e x)) :=
  continuousAt_fst.prodMk h.continuousAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma unique_nearest (w v : X) {y} (hw : f e w = y)
    (un : ∀ z, dist z v ≤ dist w v → f e z = y → z = w) :
    nearest f v e y = w := by
  have ex : ∃ i, f e i = y ∧ ∀ z, f e z = y → dist i v ≤ dist z v := by
    refine ⟨w, hw, fun z hz => ?_⟩
    rcases le_total (dist w v) (dist z v) with h|h
    · exact h
    · exact (un z h hz) ▸ le_rfl
  have h := Classical.epsilon_spec ex
  exact un _ (h.2 _ hw) h.1

omit [NormedSpace ℝ E] in
private lemma exact_near {g : E × Y → X}
    (hg : Tendsto g (𝓝 (e, f e x)) (𝓝 x))
    (rt : ∀ᶠ z in 𝓝 (e, f e x), f z.1 (g z) = z.2)
    (un : ∀ᶠ z in 𝓝 ((e, f e x), x), f z.1.1 z.2 = z.1.2 → z.2 = g z.1) :
    ∀ᶠ z in 𝓝 ((e, f e x), x), nearest f z.2 z.1.1 z.1.2 = g z.1 := by
  let a := (e, f e x)
  obtain ⟨r, hr, hu⟩ := Metric.eventually_nhds_iff.mp un
  have t1 : Tendsto Prod.fst (𝓝 (a, x)) (𝓝 a) := continuousAt_fst
  have t2 : Tendsto Prod.snd (𝓝 (a, x)) (𝓝 x) := continuousAt_snd
  have t : Tendsto (fun z => dist (g z.1) z.2 + dist z.2 x) (𝓝 (a, x)) (𝓝 0) := by
    simpa using ((hg.comp t1).dist t2).add (t2.dist (tendsto_const_nhds (x := x)))
  filter_upwards [t1.eventually rt, t1.eventually (Metric.ball_mem_nhds a hr),
    t.eventually (gt_mem_nhds hr)] with z rt' dz ez
  refine unique_nearest _ _ rt' (fun v hv => hu (y := (z.1, v)) ?_)
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨dz, (dist_triangle v z.2 x).trans_lt ((add_le_add_left hv _).trans_lt ez)⟩

private lemma runs [CompleteSpace E] (hm : 1 ≤ m)
    (h : ContDiffAt ℝ m (Function.uncurry f) (e, x))
    (hj : Bijective (fderiv ℝ (f e) x)) : Runs f e x m := by
  let a := (e, f e x)
  let H (z : (E × Y) × X) := f z.1.1 z.2 - z.1.2
  have cd : ContDiffAt ℝ m H (a, x) :=
    (h.comp (a, x) (f := fun z => (z.1.1, z.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have d : (fderiv ℝ (fun v => H (a, v)) x).IsInvertible := by
    change (fderiv ℝ (fun v => f e v - a.2) x).IsInvertible
    rw [fderiv_sub_const]
    exact ⟨(LinearEquiv.ofBijective (fderiv ℝ (f e) x).toLinearMap hj)
      |>.toContinuousLinearEquiv, rfl⟩
  obtain ⟨_, g, cg, gx, _, rt, _, un⟩ :=
    (cd.tendsCAt (l := pure ())).exists_implicit (by exact_mod_cast hm) (sub_self _) d
  simp only [H, sub_eq_zero] at rt un
  have t := cg.contDiffAt.continuousAt.tendsto
  rw [gx] at t
  have near := exact_near t rt un
  have eq : Function.uncurry (nearest f x) =ᶠ[𝓝 a] g :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually near
  refine ⟨hm, h, cg.contDiffAt.congr_of_eventuallyEq eq, ?_, ?_, ?_⟩
  · filter_upwards [(forward h).eventually eq,
      ((forward h).prodMk_nhds continuousAt_snd).eventually un] with z e1 e2
    exact e1.trans (e2 rfl).symm
  · filter_upwards [eq, rt] with z e1 e2
    exact (congrArg _ e1).trans e2
  · filter_upwards [near, (continuous_fst.tendsto (a, x)).eventually eq] with z e1 e2
    exact e1.trans e2.symm

private lemma Runs.moves_near (h : Runs f e x m) :
    ∀ᶠ z in 𝓝 (e, x), Bijective (fderiv ℝ (f z.1) z.2) ∧
      nearest f x z.1 =ᶠ[𝓝 (f z.1 z.2)] nearest f z.2 z.1 := by
  have nz : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.succ_le_iff.mp h.one |>.ne'
  filter_upwards [h.cd.eventually (by simp), (forward h.cd).eventually (h.inv.eventually (by simp)),
    h.left.eventually_nhds, ((forward h.cd).prodMk_nhds continuousAt_snd).eventually
      h.moves.eventually_nhds] with z hf hg he hm
  constructor
  · have d : DifferentiableAt ℝ (f z.1) z.2 :=
      (hf.differentiableAt nz).comp z.2 (f := fun v => (z.1, v))
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have k : DifferentiableAt ℝ (nearest f x z.1) (f z.1 z.2) :=
      (hg.differentiableAt nz).comp _ (f := fun v => (z.1, v))
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have t : Tendsto (fun v => (z.1, v)) (𝓝 z.2) (𝓝 z) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have eq := (k.hasFDerivAt.comp z.2 d.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (t.eventually he))
    have li : LeftInverse (fderiv ℝ (nearest f x z.1) (f z.1 z.2))
        (fderiv ℝ (f z.1) z.2) :=
      fun v => DFunLike.congr_fun eq v
    exact bij li.injective
  · have t : Tendsto (fun y => ((z.1, y), z.2)) (𝓝 (f z.1 z.2)) (𝓝 ((z.1, f z.1 z.2), z.2)) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
    exact EventuallyEq.symm (t.eventually hm)

end Inversion

namespace Album

/-- Regularity hypotheses on a family. -/
structure Charts (α : Album E) (m : ℕ) (e : E) : Prop where
  two : 2 ≤ m
  near {p : Patch} : p.Faces (α.read e) →
    ∀ᶠ z in 𝓝 (e, p.center.x), (p.move z.2).Faces (α.read z.1)
  dir {a : Address} : (α.read e).Good a →
    ContDiffAt ℝ m (fun z => (α.read z.1).dir ⟨a.i, z.2⟩) (e, a.x)
  label {a : Address} : (α.read e).Peeled a →
    ContDiffAt ℝ m (fun z => (α.read z.1).label ⟨a.i, z.2⟩) (e, a.x)
  visible {a : Address} : (α.read e).Peeled a →
    ((α.read e).Regular a ↔ (α.read e).Visible a)

structure Atlas (α : Album E) (m : ℕ) (e : E) : Prop extends α.Charts m e where
  frame {p : Patch} : p.Faces (α.read e) → p.Frame (α.read e) p.center.x
attribute [local irreducible] Book.dir Book.label

namespace Charts

variable {α : Album E} {m : ℕ} {e : E} {p : Patch} (h : α.Charts m e)
include h

lemma cd_point (hf : p.Faces (α.read e)) :
    ContDiffAt ℝ m (fun z => p.point (α.read z.1) z.2) (e, p.center.x) := by
  have hc : ContDiffAt ℝ m p.cut.chart (p.ray (α.read e) p.center.x) :=
    front_cd_chart hf.valid
  have hr : ContDiffAt ℝ m (fun z => p.ray (α.read z.1) z.2) (e, p.center.x) :=
    h.dir hf.good
  exact hc.comp (e, p.center.x) (f := fun z => p.ray (α.read z.1) z.2) hr

lemma cd_key (hf : p.Faces (α.read e)) :
    ContDiffAt ℝ m (fun z => p.key (α.read z.1) z.2) (e, p.center.x) := by
  unfold Patch.key
  cases c : p.central
  · exact h.label (hf.peeled c)
  · exact contDiffAt_snd.snd.fst

lemma cd_coords (hf : p.Faces (α.read e)) :
    ContDiffAt ℝ m (fun z => p.coords (α.read z.1) z.2) (e, p.center.x) :=
  contDiffAt_snd.fst.prodMk ((h.cd_key hf).prodMk
    (p.mode.cd_uv.contDiffAt.comp (e, p.center.x) (h.cd_point hf)))

lemma persists [CompleteSpace E] (hf : p.Fits (α.read e)) : p.Persists α m e := by
  let f (v) := p.coords (α.read v)
  have cd := h.cd_coords hf.toFaces
  have g := Inversion.runs (f := f) (le_trans (by decide) h.two) cd hf.jac
  have ci : ContDiffAt ℝ m (fun z => p.lift (α.read z.1) z.2)
      (e, p.seed (α.read e)) := g.inv
  have val : p.lift (α.read e) (p.seed (α.read e)) = p.center.x :=
    g.left.self_of_nhds
  have cp := h.cd_point hf.toFaces
  refine ⟨cp, cd, ci, ?_, g.left, g.right, ?_⟩
  · nth_rw 1 [← val] at cp
    have c := cp.comp (e, p.seed (α.read e))
      (f := fun z => (z.1, p.lift (α.read z.1) z.2)) (contDiffAt_fst.prodMk ci)
    exact p.mode.cd_height.contDiffAt.comp _ c
  · filter_upwards [g.moves_near, h.near hf.toFaces] with z he hz
    refine ⟨⟨hz, he.1⟩, ?_⟩
    exact he.2.fun_comp (p.mode.height ∘ p.point (α.read z.1))

end Charts

namespace Atlas

variable {α : Album E} {m : ℕ} {e : E} {p : Patch} (h : α.Atlas m e)
include h

lemma exposure (hf : p.Faces (α.read e)) : p.Exposure (α.read e) p.center.x := by
  have t : Tendsto (Prod.mk e) (𝓝 p.center.x) (𝓝 (e, p.center.x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [t.eventually (h.near hf)] with z hz
  obtain ⟨c, k, s, a, i⟩ := h.frame hz
  exact ⟨c, k, s, a, i⟩

variable [CompleteSpace E]

lemma lined (hf : p.Fits (α.read e)) : p.Lined (α.read e) p.center.x := by
  let x := p.center.x
  let y := p.seed (α.read e)
  have tx : Tendsto (Prod.mk e) (𝓝 x) (𝓝 (e, x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have ty : Tendsto (Prod.mk e) (𝓝 y) (𝓝 (e, y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have g := h.toCharts.persists hf
  refine ⟨h.exposure hf.toFaces, ?_, tx.eventually g.lift_coords, ty.eventually g.coords_lift⟩
  have : ContDiffAt ℝ m (p.lift (α.read e)) y :=
    g.cd_lift.comp y (contDiffAt_const.prodMk contDiffAt_id)
  exact this.of_le (by exact_mod_cast h.two)

lemma opens (hp : p.Fits (α.read e)) : p.Opens (α.read e) m := by
  have g := h.toCharts.persists hp
  have l := h.lined hp
  let d := α.read e
  have c : ContDiffAt ℝ m (p.G d) (p.seed d) :=
    g.cd_G.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  refine
    { cd_point := g.cd_point.comp _ (contDiffAt_const.prodMk contDiffAt_id)
      cd_coords := g.cd_coords.comp _ (contDiffAt_const.prodMk contDiffAt_id)
      cd_lift := g.cd_lift.comp _ (contDiffAt_const.prodMk contDiffAt_id)
      cd_G := c
      cd_leaf := c.comp (p.root d)
        (f := fun u => (p.t, p.label d, u))
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
      lift_coords := l.lift_coords
      coords_lift := l.coords_lift
      move := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually g.move
      value := l.value
      gradient := l.gradient
      across := l.across
      dual := l.dual
      mixed := ?_ }
  rintro ⟨i, b, hm⟩
  exact l.mixed hm

lemma laws : (α.read e).Laws m where
  cd hf := (h.dir hf).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  cd_label hf := (h.label hf).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  regular_iff := h.visible
  graph hf := (h.frame hf).graph hf
  dual hf := (h.frame hf).dual hf
  mixed hf := (h.exposure hf).mixed hf
  mixed_regular hf := (h.exposure hf).mixed_regular hf
  opens hp := h.opens hp

end Atlas
end Album

end
end

/-! ## Material derivative at singular points

Compute the crossing sign by differentiating the particle velocity in a
singular variation. Its spatial component vanishes, leaving only a momentum
derivative paired with the resulting spatial variation per unit time.
-/

noncomputable section

open Hb _root_.Filter _root_.Set
open Bichar hiding Phase
open scoped Topology _root_.ContDiff FastInstances Matrix.Norms.Elementwise

open scoped FastInstances.Normed

namespace Patch

variable (p : Patch) (d : Book) (x : X)

private def M := (p.cut.ofChart (p.point d x)).2
private def S := tx x.1 (p.pos d x)

private def alongTime : X := (1, 0)
private def varyTime (t : ℝ) : X := (t, x.2)

private lemma vary_deriv :
    HasDerivAt (varyTime x) alongTime x.1 :=
  (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)

private lemma momentum (ξ : V 3) :
    M p d x ⬝ᵥ ξ = (axes p.face ξ).1 - (p.point d x).2 ⬝ᵥ (axes p.face ξ).2 := by
  rw [M, Cut.ofChart_dot, cut, front, Cut.d_affine_coord]
  rfl

private lemma unit : M p d x ⬝ᵥ (axes p.face).symm (1, 0) = 1 := by
  rw [momentum, ContinuousLinearEquiv.apply_symm_apply]
  simp

private lemma mom_nonzero : M p d x ≠ 0 := by
  intro h
  have := unit p d x
  rw [h, zero_dotProduct] at this
  exact zero_ne_one this

variable {p d x}

private lemma regular (hf : (p.move x).Faces d) : Regular d.g (S p d x) :=
  hf.good.lives.finish.1

private lemma velocity (hf : (p.move x).Faces d) :
    HasDerivAt (p.pos d ∘ varyTime x) (Bichar.vel (d.g (S p d x)) (M p d x)) x.1 := by
  let a := p.addr x
  let q := Bichar.ray d.g (a.i * d.P) (a.start d.c d.s) x.1
  have h : p.cut.Valid (p.ray d x) := hf.valid
  have hm : M p d x = (p.cut.omega (p.ray d x))⁻¹ • dir q.2 :=
    congrArg Prod.snd h.ofChart
  rw [hm, vel_smul _ _ (inv_pos.mpr h.pos), vel_dir]
  exact hf.good.lives.deriv.fst

private def πv (p : Patch) (d : Book) (x v : X) :=
  fderiv ℝ (M p d) x v

namespace Frame

variable (h : p.Frame d x)
include h

private lemma d_mom : HasFDerivAt (M p d) (fderiv ℝ (M p d) x) x :=
  (((front_cd_ofChart p.face).contDiffAt.comp x h.cd_point).snd.differentiableAt
    (by decide)).hasFDerivAt

private lemma mom_dot (v : X) (ξ : V 3) :
    p.πv d x v ⬝ᵥ ξ = -(p.DH d x v ⬝ᵥ (axes p.face ξ).2) := by
  have P := ((dotProductB.flip ξ).hasFDerivAt.comp x h.d_mom)
  have Q := (((dotProductB.flip (axes p.face ξ).2).hasFDerivAt.comp x
    h.diff.hasFDerivAt.snd).const_sub (axes p.face ξ).1)
  exact DFunLike.congr_fun (P.unique (Q.congr_of_eventuallyEq
    (.of_forall (fun y => momentum _ _ y ξ)))) v

private lemma mom_dx (x' v w : X) (h' : p.Frame d x') :
    p.πv d x v ⬝ᵥ (fderiv ℝ (p.pos d) x' w) =
      -(p.DH d x v ⬝ᵥ p.DX d x' w) := by
  rw [DX, h'.dp_pos]
  exact h.mom_dot ..

private lemma mom_ne {v} (hx : p.DH d x v ≠ 0) (a : ℝ) :
    p.πv d x v ≠ a • M p d x := by
  intro e
  have hz := h.mom_dot v ((axes p.face).symm (1, 0))
  rw [e, smul_dotProduct, unit, ContinuousLinearEquiv.apply_symm_apply] at hz
  simp only [smul_eq_mul, mul_one, dotProduct_zero, neg_zero] at hz
  apply hx
  funext i
  have hh := h.mom_dot v ((axes p.face).symm (0, Pi.single i 1))
  rw [e, hz, zero_smul, zero_dotProduct, ContinuousLinearEquiv.apply_symm_apply] at hh
  simpa using hh.symm

private lemma time (hf : (p.move x).Faces d) :
    fderiv ℝ (p.pos d) x alongTime = Bichar.vel (d.g (S p d x)) (M p d x) :=
  (h.d_pos.comp_hasDerivAt x.1 (f := varyTime x) (vary_deriv x)).unique (velocity hf)

end Frame

attribute [local irreducible] pos M

namespace Exposure

private lemma swing (h : p.Exposure d x)
    (hf : ∀ᶠ y in 𝓝 x, (p.move y).Faces d)
    {v} (hv : Vertical v) (hx : p.DX d x v = 0) :
    fderiv ℝ (fderiv ℝ (p.pos d)) x alongTime v =
      fderiv ℝ (Bichar.vel (d.g (S p d x))) (M p d x) (p.πv d x v) := by
  obtain ⟨c, hc, dc⟩ := exists_curve x v
  subst x
  have hp := h.frame
  rw [hp.cd_pos.isSymmSndFDerivAt (by simp) alongTime v]
  have D := ((hp.cd_pos.fderiv_right (m := 1) le_rfl).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt 0 dc
  have L := (ContinuousLinearMap.apply ℝ (V 3) alongTime).hasFDerivAt.comp_hasDerivAt 0 D
  have r := regular hf.self_of_nhds
  let G := d.g (S p d (c 0))
  let P := M p d (c 0)
  have s : HasDerivAt (fun t => S p d (c t)) 0 0 := by
    have dt : HasDerivAt (fun t => (c t).1) v.1 0 := dc.fst
    have s := dt.tx (hp.d_pos.comp_hasDerivAt 0 dc)
    rw [(hp.pos_zero hv.1).mpr ⟨hv, hx⟩, hv.1] at s
    simp at s
    exact s
  have dg := (r.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
    (f := fun t => S p d (c t)) s
  rw [map_zero] at dg
  have dp := hp.d_mom.comp_hasDerivAt 0 dc
  have dh := ((cd_vel (n := 1) r.sliced (mom_nonzero p d (c 0))).differentiableAt
    (by decide)).hasFDerivAt
  have Q := dh.comp P (f := fun b => (G, b))
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have R := dh.comp_hasDerivAt 0 (f := fun t => (d.g (S p d (c t)), M p d (c t)))
    (dg.prodMk dp)
  change _ = fderiv ℝ (Bichar.vel G) P _
  refine (L.unique (R.congr_of_eventuallyEq ?_)).trans (DFunLike.congr_fun Q.fderiv _).symm
  filter_upwards [dc.continuousAt.eventually h, dc.continuousAt.eventually hf] with t hp hf
  exact hp.time hf

private lemma motion (h : p.Exposure d x)
    (hf : ∀ᶠ y in 𝓝 x, (p.move y).Faces d)
    (v : ℝ → X) (hv : ∀ᶠ r in 𝓝 x.1, Vertical (v r))
    (dv : DifferentiableAt ℝ v x.1)
    (hne : v x.1 ≠ 0) (hx : p.DX d x (v x.1) = 0) :
    deriv (fun t => -(p.DH d x (v x.1) ⬝ᵥ p.DX d (varyTime x t) (v t))) x.1 < 0 := by
  have dv1 : HasDerivAt (fun t => (v t).1) (deriv v x.1).1 x.1 :=
    dv.hasDerivAt.fst
  have dv2 : HasDerivAt (fun t => (v t).2.1) (deriv v x.1).2.1 x.1 :=
    dv.hasDerivAt.snd.fst
  have vd : Vertical (deriv v x.1) :=
    ⟨dv1.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (hv.mono fun _ g => g.1)),
     dv2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (hv.mono fun _ g => g.2))⟩
  have hp := h.frame
  have v0 := hv.self_of_nhds
  let w := p.πv d x (v x.1)
  have az : w ⬝ᵥ fderiv ℝ (p.pos d) x (deriv v x.1) = 0 := by
    rw [hp.mom_dx x _ _ hp, h.isotropic v0 vd, hx, dotProduct_zero, neg_zero]
  have dt := vary_deriv x
  have t : Tendsto (varyTime x) (𝓝 x.1) (𝓝 x) := dt.continuousAt
  have D := (((hp.cd_pos.fderiv_right (m := 1) le_rfl).differentiableAt (by decide))
    |>.hasFDerivAt).comp_hasDerivAt _ (f := varyTime x) dt
  have dd := (dotProductB w).hasFDerivAt.comp_hasDerivAt _
    (D.clm_apply dv.hasDerivAt)
  rw [(dd.congr_of_eventuallyEq (t.eventually h |>.mono
    (fun r hr => (hp.mom_dx _ (v x.1) (v r) hr).symm))).deriv]
  change w ⬝ᵥ (_ + fderiv ℝ (p.pos d) x (deriv v x.1)) < 0
  rw [dotProduct_add, az, add_zero, h.swing hf v0 hx]
  have q : p.DH d x (v x.1) ≠ 0 := fun hn => hne (hp.zero _ v0 hx hn)
  exact vert_twist (regular hf.self_of_nhds).sliced (mom_nonzero p d x) (hp.mom_ne q)

end Exposure

public lemma Lined.crosses (h : p.Lined d p.center.x)
    (hf : ∀ᶠ y in 𝓝 p.center.x, (p.move y).Faces d)
    (fc : p.Fault d) : p.Crosses d := by
  let x := p.center.x
  let v (t : ℝ) := p.tip d (varyTime x t) (0, 1)
  have t : Tendsto (varyTime x) (𝓝 x.1) (𝓝 x) := (vary_deriv x).continuousAt
  have l := t.eventually h.eventually
  have vv : ∀ᶠ r in 𝓝 x.1, Vertical (v r) := l.mono fun _ g => g.vertical _
  have dv : DifferentiableAt ℝ v x.1 :=
    ((h.cd_tip (0, 1)).differentiableAt (by decide)).comp _ (f := varyTime x)
      (vary_deriv x).differentiableAt
  let c := p.DH d x (v x.1)
  let dx (r) := p.DX d (varyTime x r) (v r)
  suffices e : dx x.1 = 0 ∧
      (fun r => p.alarm d (p.coords d (varyTime x r))) =ᶠ[𝓝 x.1]
        (fun r => -(c ⬝ᵥ dx r)) by
    change deriv (fun r => p.alarm d (p.coords d (varyTime x r))) x.1 ≠ 0
    rw [e.2.deriv_eq]
    exact (h.exposure.motion hf v vv dv h.tip_ne e.1).ne
  rcases fc with ⟨hd, hb⟩|⟨⟨i, b, hm⟩, hb⟩
  · refine ⟨h.frame.blind.mp hb _ (h.vertical _), ?_⟩
    have C : c 0 = 0 ∧ c 1 = 1 := (h.dual_motion hd).2
    filter_upwards [l] with r hr
    rw [dotProduct, Fin.sum_univ_two, C.1, C.2, zero_mul, zero_add, one_mul]
    exact (hr.dual_motion hd).1
  · have hz := not_not.mp ((h.mixed hm).not.mp hb)
    rw [(h.mixed_motion hm).1, neg_eq_zero] at hz
    refine ⟨zero_axes _ (h.mixed_motion hm).2.1 hz, ?_⟩
    have C := (h.mixed_motion hm).2.2
    rw [hz, mul_zero, add_zero] at C
    change c i.rev = 1 at C
    filter_upwards [l] with r hr
    have z : dx r i = 0 := (hr.mixed_motion hm).2.1
    rw [pair_axes i, C, z, mul_zero, zero_add, one_mul]
    exact (hr.mixed_motion hm).1

end Patch

namespace Album

public lemma Atlas.crosses {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α : Album E} {m : ℕ} {e : E} (h : α.Atlas m e)
    {p : Patch} (hp : p.Fits (α.read e)) (hf : p.Fault (α.read e)) :
    p.Crosses (α.read e) :=
  (h.lined hp).crosses
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (h.near hp.toFaces)) hf

end Album

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf
