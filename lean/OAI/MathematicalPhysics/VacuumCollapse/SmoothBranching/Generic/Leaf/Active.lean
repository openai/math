module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Activity of leaf potentials

These are the insertion-test facts of Cd–Ce about the potential in a patch:

* The potential is **exactly** quiet along an unperturbed ray. Here one only
  needs the metric to be unchanged on a bridge neighborhood and along the ray
  (to germs). We do not require agreement on a whole cell construction window.
* It responds to an active slab along that ray. If the single coefficients of
  the ray map across the slab are tiny, the mixed response is the transferred
  action. The statement includes jets in leaf coordinates, as needed for testing
  incidence jets in Ce.
* The caustic time along a marked ray is locally detectable, using one entry
  of the potential Hessian as a detector. This gives a discrete-time contribution
  to the exceptional-incidence count.

These are in particular applicable at fold or worse points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Hb Filter Set
open Bichar hiding Phase
open scoped Topology ContDiff FastInstances Matrix.Norms.Elementwise

namespace Book

/-- V contains a neighborhood of the bridge. -/
def Protection (d : Book) (V : Set (SmoothBranching.V 4)) : Prop :=
  Through d.g (interior V) 0 (d.c.dir 0) d.P

/-- Pinning and agreement of the perturbed book around the bridge. -/
structure Hushed (d d' : Book) (V : Set (SmoothBranching.V 4)) : Prop where
  pinned : d'.Pinned
  same : d'.c.dir 0 = d.c.dir 0
  agree : EqOn d'.g d.g V

end Book
namespace Patch

variable (p : Patch) (d : Book)

abbrev t : ℝ := p.center.x.1
abbrev label : ℝ := (p.seed d).2.1

/-- The same address except at another time. -/
def also (r : ℝ) : Address := ⟨p.center.i, r, p.center.x.2⟩

/-- A patch of peeled or central rays. -/
structure Home : Prop extends p.Fits d where
  zero : p.central = true → p.center.x.2.1 = 0

/-- Times toward the bridge. -/
def Before (r : ℝ) : Prop := 0 ≤ signed d.s (r - p.t)

/-- Center ray at that time, spacetime event. -/
def event (r : ℝ) : V 4 :=
  tx r (Bichar.ray d.g p.t (d.dir p.center) r).1

/-- Agreement as germs along that half ray. -/
def Quiet (d' : Book) : Prop :=
  ∀ r, p.Before d r → d'.g =ᶠ[𝓝 (p.event d r)] d.g

/-- A slab on that ray, in input-to-output order (needn't be time order). -/
structure Slab (a b : ℝ) : Prop where
  before : p.Before d b
  order : 0 ≤ signed d.s (a - b)

/-- Agreement except during the open slab. -/
def Active (a b : ℝ) (d' : Book) : Prop :=
  ∀ r, p.Before d r → r ∉ uIoo a b → d'.g =ᶠ[𝓝 (p.event d r)] d.g

/-- Exact germ of the potential the same as at the reference book.
For the central leaf, only claiming a comparison at label 0. -/
def Silent (d' : Book) : Prop :=
  ∀ᶠ y in 𝓝 (p.seed d), (p.central = true → y.2.1 = 0) → p.G d' y = p.G d y

/-- Evaluate on the fixed slice of time and label but using a perturbed book. -/
def page (d' : Book) (u : U) : ℝ :=
  p.G d' (p.t, p.label d, u)

/-- Center leaf's rays at terminal time with cut-normalized frequencies. -/
def terminus (u : U) : Bichar.Phase :=
  p.cut.ofChart (p.point d (p.lift d (p.t, p.label d, u)))

/-- Their continuation. -/
def orbit (r : ℝ) (u : U) : Bichar.Phase :=
  Bichar.ray d.g p.t (p.terminus d u) r

/-- Properties of this parametrization of rays in a leaf. Any time
of a regular projection can be used to test leaf variations on a screen. -/
structure Along (m : ℕ) : Prop where
  normed : normed (p.terminus d (p.root d)) = d.dir p.center
  lives {r} : p.Before d r → Lives d.g p.t (p.terminus d (p.root d)) r
  cd {r} : p.Before d r → ContDiffAt ℝ m (p.orbit d r) (p.root d)
  contact {r} : p.Before d r → ∀ v, taut (p.orbit d r (p.root d))
    (fderiv ℝ (p.orbit d r) (p.root d) v) = 0
  immersive {r} : p.Before d r → d.Regular (p.also r) →
    Function.Injective fun v => (fderiv ℝ (p.orbit d r) (p.root d) v).1

/-- Type of exceptional incidence to detect: blind in a dual patch,
or singular in a mixed patch. -/
def Fault : Prop :=
  (p.mode = .dual ∧ d.Blind p.center) ∨
  ((∃ i b, p.mode = .mixed i b) ∧ ¬d.Regular p.center)

/-- The potential Hessian detector. Evaluate along the ray, at changing
time; one choice of entry works for both kinds of singularity we detect. -/
def alarm (y : Y) : ℝ :=
  let f (u : U) := p.G d (y.1, y.2.1, u)
  fderiv ℝ (fderiv ℝ f) y.2.2 (0, 1) (0, 1)

/-- Crossing form test. -/
def Crosses : Prop :=
  deriv (fun r => p.alarm d (p.coords d (p.also r).x)) p.t ≠ 0

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (α : Album E) (n : ℕ) (e : E)
variable (L : E → ℝ) (W : E → ℝ → Bichar.Phase)

/-- Label and ray of a mark, through a particular incidence at the center. -/
structure Marker : Prop where
  label : L e = p.label (α.read e)
  track : ∀ᶠ r in 𝓝 p.t, W e r = (α.read e).dir (p.also r)
  cd_label : ContDiffAt ℝ n L e
  cd_ray : ContDiffAt ℝ n (fun z => W z.1 z.2) (e, p.t)

/-- Smooth implicit time, detecting faults among nearby marked incidences.
Local in the potential germ and fixed-time marking data there. -/
structure Detector (τ : E → ℝ) : Prop where
  here : τ e = p.t
  cd : ContDiffAt ℝ n τ e
  detects : ∀ᶠ z in 𝓝 (e, p.center.x), let d := α.read z.1; let q := p.move z.2
    L z.1 = q.label d → W z.1 q.t = d.dir q.center → q.Fault d → τ z.1 = q.t
  same : ∀ᶠ v in 𝓝 e, L v = L e → W v p.t = W e p.t →
    p.Silent (α.read e) (α.read v) → τ v = p.t

end

variable {p d}

lemma Home.label_zero (hp : p.Home d) (e : p.central = true) : p.label d = 0 := by
  simp [label, seed, coords, e, hp.zero e]

lemma Home.page_eq (hp : p.Home d) {d'} (h : p.Silent d d') :
    p.page d d' =ᶠ[𝓝 (p.root d)] p.leaf d := by
  have t : Tendsto (fun u => (p.t, p.label d, u)) (𝓝 (p.root d)) (𝓝 (p.seed d)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [t.eventually h] with u hu
  exact hu hp.label_zero

lemma Opens.alarm_zero {m} (hp : p.Opens d m) (hf : p.Fault d) :
    p.alarm d (p.seed d) = 0 := by
  change p.hess d _ _ = 0
  rcases hf with ⟨h, h'⟩|⟨h, h'⟩
  · rw [hp.dual h h']; rfl
  · exact not_not.mp ((hp.mixed h).not.mp h')

end Patch

/-- The activity tests not involving mixed coefficients. -/
class Activity : Prop where
  along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Patch} {α : Album E} {m : ℕ} {e : E} :
    α.Live m e → p.Home (α.read e) → (α.read e).Pinned → p.Along (α.read e) m
  quiet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Patch} {α : Album E} {m : ℕ} {e : E} {V} :
    α.Live m e → p.Home (α.read e) → (α.read e).Pinned → (α.read e).Protection V →
    ∀ᶠ v in 𝓝 e, (α.read e).Hushed (α.read v) V →
      p.Quiet (α.read e) (α.read v) → p.Silent (α.read e) (α.read v)
  crosses {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Patch} {α : Album E} {m : ℕ} {e : E} :
    α.Live m e → 3 ≤ m → p.Fits (α.read e) → p.Fault (α.read e) →
      p.Crosses (α.read e)

namespace Album.Live

export Activity (along quiet crosses)

end Album.Live

end
end

noncomputable section

open Hb Filter Set
open Bichar hiding Phase
open scoped Topology ContDiff FastInstances Matrix.Norms.Elementwise

/-! ## Smooth derived quantities -/

variable {k : ℕ∞ω}

public lemma front_global (f : Face) : (front f).Global :=
  Cut.affine_global _ _

private lemma front_tends (f : Face) (x) :
    Cut.Tends k (pure ()) (fun _ _ => front f) (fun _ => front f) (0 : ℝ) x :=
  Cut.tends_fixed (Cut.affine_coord .. |>.contDiffAt) (Cut.affine_space .. |>.contDiffAt)

public lemma front_cd_chart {f : Face} {x} (h : (front f).Valid x) :
    ContDiffAt ℝ k (front f).chart x :=
  ((front_tends (k := k + 1) f _).chart h.pos.ne').contDiffAt.comp x
    (contDiffAt_const.prodMk contDiffAt_id)

public lemma front_cd_omega (f : Face) : ContDiff ℝ k (front f).omega :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (front_tends (k := k + 1) f _).omega.contDiffAt.comp x
      (contDiffAt_const.prodMk contDiffAt_id)

public lemma front_cd_ofChart (f : Face) : ContDiff ℝ k (front f).ofChart :=
  contDiff_iff_contDiffAt.mpr fun x =>
    ((front_tends (k := k + 1) f _).ofChart ((front_global f).there x.1)).contDiffAt.comp x
      (contDiffAt_const.prodMk contDiffAt_id)

namespace Mode

open ContinuousLinearMap

private def z : Phase →L[ℝ] ℝ := (fst ..).comp (fst ..)
private def x (i : Fin 2) : Phase →L[ℝ] ℝ := ((.proj i : V 2 →L[ℝ] ℝ).comp (snd ..)).comp (fst ..)
private def y (i : Fin 2) : Phase →L[ℝ] ℝ := (.proj i : V 2 →L[ℝ] ℝ).comp (snd ..)

private def u : Mode → Phase →L[ℝ] U
  | .graph => (x 0).prod (x 1)
  | .dual => (y 0).prod (y 1)
  | .mixed i b => (x i).prod (y i.rev + curl b • x i.rev)

private def n : Mode → Phase →L[ℝ] U
  | .graph => (y 0).prod (y 1)
  | .dual => (-x 0).prod (-x 1)
  | .mixed i _ => (y i).prod (-x i.rev)

variable (m : Mode) (a v : Phase)

private lemma eq_u : m.uv = u m := by cases m <;> rfl

private lemma eq_n : m.normal = n m := by cases m <;> rfl

public lemma cd_uv : ContDiff ℝ k m.uv := by rw [eq_u]; exact (u m).contDiff

public lemma cd_normal : ContDiff ℝ k m.normal := by rw [eq_n]; exact (n m).contDiff

public lemma d_uv : fderiv ℝ m.uv a v = m.uv v := by rw [eq_u, (u m).fderiv]

public lemma d_normal : fderiv ℝ m.normal a v = m.normal v := by rw [eq_n, (n m).fderiv]

public lemma cd_height : ContDiff ℝ k m.height := by
  cases m with
  | graph => exact z.contDiff
  | dual =>
    exact z.contDiff.sub (((y 0).contDiff.mul (x 0).contDiff).add
      ((y 1).contDiff.mul (x 1).contDiff))
  | mixed i b =>
    let j := i.rev
    exact (z.contDiff.sub ((y j + curl b • x j).contDiff.mul (x j).contDiff)).add
      ((contDiff_const.mul ((x j).contDiff.pow 2)).div_const 2)

private lemma pair_eq (i : Fin 2) :
    pair a v = z v - (y i a * x i v + y i.rev a * x i.rev v) := by
  rw [pair, dotProduct, Fin.sum_univ_two]
  fin_cases i
  · rfl
  · rw [add_comm]; rfl

public lemma d_height :
    fderiv ℝ m.height a v = pair a v +
      ((m.normal a).1 * (m.uv v).1 + (m.normal a).2 * (m.uv v).2) := by
  have dz : HasFDerivAt z z a := z.hasFDerivAt
  cases m with
  | graph =>
    rw [pair_eq a v 0]
    change fderiv ℝ z a v = _ + (y 0 a * x 0 v + y 1 a * x 1 v)
    rw [z.fderiv]
    exact (sub_add_cancel _ _).symm
  | dual =>
    rw [pair_eq a v 0]
    have d (i) := ((y i).hasFDerivAt (x := a)).mul (x i).hasFDerivAt
    refine (DFunLike.congr_fun (dz.sub ((d 0).add (d 1))).fderiv v).trans ?_
    change z v - (y 0 a * x 0 v + x 0 a * y 0 v + (y 1 a * x 1 v + x 1 a * y 1 v)) =
      z v - (y 0 a * x 0 v + y 1 a * x 1 v) + (-x 0 a * y 0 v + -x 1 a * y 1 v)
    ring
  | mixed i b =>
    rw [pair_eq a v i]
    let j := i.rev
    let c := curl b
    have dx : HasFDerivAt (x j) (x j) a := (x j).hasFDerivAt
    have d := (dz.sub ((y j + c • x j).hasFDerivAt.mul dx)).add
      (((dx.pow 2).const_mul c).mul_const 2⁻¹)
    have e : (mixed i b).height = fun w =>
        z w - ((y j + c • x j) w * x j w) + c * x j w ^ 2 * 2⁻¹ := by
      funext w
      rw [height, div_eq_mul_inv]
      rfl
    rw [e]
    refine (DFunLike.congr_fun d.fderiv v).trans ?_
    change z v - ((y j a + c * x j a) * x j v + x j a * (y j v + c * x j v)) +
        2⁻¹ * (c * (((2 : ℕ) • (x j a)^1) * x j v)) =
      _ + (y i a * x i v + -x j a * (y j v + c * x j v))
    simp only [j, nsmul_eq_mul, Nat.cast_ofNat]
    ring

end Mode

/-! ## Detector -/

namespace Patch
open SmoothBranching.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiation in leaf coordinates only. -/
@[expose] public def du {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Y → F) (y : Y) : U →L[ℝ] F :=
  fderiv ℝ (fun u => f (y.1, y.2.1, u)) y.2.2

public lemma cd_du {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → Y → F} {z : E × Y} {l : ℕ∞ω}
    (hf : ContDiffAt ℝ l (fun v => f v.1 v.2) z) (h : k + 1 ≤ l) :
    ContDiffAt ℝ k (fun v => du (f v.1) v.2) z := by
  let g (v : E × Y) (u : U) := f v.1 (v.2.1, v.2.2.1, u)
  let r (v : E × Y) := v.2.2.2
  have : ContDiffAt ℝ l (Function.uncurry g) (z, r z) :=
    hf.comp (z, r z) (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk
      (contDiffAt_fst.snd.snd.fst.prodMk contDiffAt_snd)))
  exact this.fderiv (g := r) contDiffAt_snd.snd.snd h

public lemma du_germ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Y → F} {y : Y} (h : f =ᶠ[𝓝 y] g) :
    du f =ᶠ[𝓝 y] du g := by
  filter_upwards [h.eventually_nhds] with y hy
  have t : Tendsto (fun u => (y.1, y.2.1, u)) (𝓝 y.2.2) (𝓝 y) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  change f =ᶠ[𝓝 y] g at hy
  exact (hy.comp_tendsto t).fderiv_eq

variable {p : Patch} {α : Album E} {m n : ℕ} {e : E}

public lemma Persists.cd_alarm (h : p.Persists α m e) (hm : n+2 ≤ m) :
    ContDiffAt ℝ n (fun z => p.alarm (α.read z.1) z.2) (e, p.seed (α.read e)) := by
  have d := cd_du (f := fun v => p.G (α.read v)) h.cd_G (k := n+1) (by exact_mod_cast hm)
  have d' := cd_du (f := fun v => du (p.G (α.read v))) d (k := n) le_rfl
  exact (d'.clm_apply contDiffAt_const).clm_apply contDiffAt_const

private lemma derivative {g : ℝ → ℝ} {x : ℝ} (h : deriv g x ≠ 0) :
    (fderiv ℝ g x).IsInvertible := by
  let L := (fderiv ℝ g x).toLinearMap
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    change fderiv ℝ g x v = 0 at hv
    rw [← toSpanSingleton_deriv] at hv
    exact (mul_eq_zero.mp hv).resolve_right h
  exact ⟨(LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩)
    |>.toContinuousLinearEquiv, rfl⟩

variable [Basic] [Activity] [CompleteSpace E]

/-- Use a detector to locate the fault time on a marked incidence. -/
public theorem Marker.exists_detector {L : E → ℝ} {W : E → ℝ → Bichar.Phase}
    (h : p.Marker α n e L W) (hn : 1 ≤ n) (hm : n+2 ≤ m)
    (hα : α.Live m e) (hp : p.Home (α.read e)) (hf : p.Fault (α.read e)) :
    ∃ τ, p.Detector α n e L W τ := by
  let B (v : E × ℝ) : Y := (v.2, L v.1, p.mode.uv (p.cut.chart (W v.1 v.2)))
  have eq : ∀ᶠ t in 𝓝 p.t, B (e, t) = p.coords (α.read e) (p.also t).x := by
    filter_upwards [h.track] with t ht
    dsimp only [B]
    rw [ht, h.label]
    rfl
  have eb : B (e, p.t) = p.seed (α.read e) := eq.self_of_nhds
  have vf : p.cut.Valid (W e p.t) := h.track.self_of_nhds.symm ▸ hp.valid
  have cd : ContDiffAt ℝ n B (e, p.t) :=
    contDiffAt_snd.prodMk ((h.cd_label.comp _ contDiffAt_fst).prodMk
      (p.mode.cd_uv.contDiffAt.comp _ ((front_cd_chart vf).comp (e, p.t) (f := fun v => W v.1 v.2) h.cd_ray)))
  let F (v : E × ℝ) := p.alarm (α.read v.1) (B v)
  have pe := hα.persists hp.toFits
  have fc : ContDiffAt ℝ n F (e, p.t) := by
    have ca := pe.cd_alarm hm
    rw [← eb] at ca
    exact ca.comp (e, p.t) (f := fun v => (v.1, B v)) (contDiffAt_fst.prodMk cd)
  have za := (hα.laws.opens hp.toFits).alarm_zero hf
  have zero : F (e, p.t) = 0 := by dsimp only [F]; rwa [eb]
  have cross : deriv (fun t => F (e, t)) p.t ≠ 0 := by
    change deriv (p.alarm (α.read e) ∘ fun t => B (e, t)) p.t ≠ 0
    rw [EventuallyEq.deriv_eq (EventuallyEq.fun_comp eq (p.alarm (α.read e)))]
    exact hα.crosses (by omega) hp.toFits hf
  obtain ⟨_, τ, hτ, vτ, _, _, _, un⟩ :=
    (fc.tendsCAt (l := pure ())).exists_implicit (by exact_mod_cast hn) zero
      (derivative cross)
  refine ⟨τ, vτ, hτ.contDiffAt, ?_, ?_⟩
  · have t : Tendsto (fun z => (z.1, z.2.1)) (𝓝 (e, p.center.x)) (𝓝 (e, p.t)) :=
      continuousAt_fst.prodMk continuousAt_snd.fst
    filter_upwards [continuousAt_fst.eventually hα.eventually, pe.move, t.eventually un]
      with z hv hz hu
    intro d q hl hw hf'
    have eq' : B (z.1, z.2.1) = q.seed d := by
      change B (z.1, q.t) = _
      dsimp only [B]
      rw [hl, hw]
      rfl
    apply Eq.symm
    apply hu
    change p.alarm d _ = 0
    rw [eq']
    rw [← (hv.laws.opens hz.1).alarm_zero hf']
    exact DFunLike.congr_fun (DFunLike.congr_fun
      (du_germ (du_germ hz.2)).self_of_nhds _) _
  · have t : Tendsto (fun v => (v, p.t)) (𝓝 e) (𝓝 (e, p.t)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [t.eventually un] with v hu
    intro hl hw hs
    have eq' : B (v, p.t) = p.seed (α.read e) := by
      rw [← eb]
      dsimp only [B]
      rw [hl, hw]
    apply Eq.symm
    apply hu
    dsimp only [F]
    rw [eq', ← za]
    exact DFunLike.congr_fun (DFunLike.congr_fun (hp.page_eq hs).fderiv.fderiv_eq _) _

end Patch

end

section

open Filter Set
open scoped Topology ContDiff FastInstances Matrix.Norms.Elementwise

namespace Patch

open Bichar hiding Along

variable {p : Patch} {d : Book} {a b : ℝ} {m : ℕ}

public lemma before_refl (p : Patch) (d : Book) : p.Before d p.t := by
  unfold Before Hb.signed
  cases d.s <;> simp

public lemma Before.trans (ha : p.Before d a) (h : 0 ≤ Hb.signed d.s (b - a)) : p.Before d b := by
  unfold Before at *
  cases hs : d.s <;> simp [hs, Hb.signed] at * <;> exact le_trans ‹_› ‹_›

public lemma Slab.input (h : p.Slab d a b) : p.Before d a := h.before.trans h.order

public lemma Before.between (ha : p.Before d a) (hb : p.Before d b)
    {r} (hr : r ∈ uIcc a b) : p.Before d r := by
  unfold Before at *
  cases hs : d.s <;> simp [hs, Hb.signed] at ha hb ⊢
  · exact le_trans (le_min ha hb) hr.1
  · exact le_trans hr.2 (max_le ha hb)

public lemma orbit_self (p : Patch) (d : Book) : p.orbit d p.t = p.terminus d :=
  funext fun _ => ray_self ..

namespace Along

variable (h : p.Along d m)
include h

public lemma cd_terminus : ContDiffAt ℝ m (p.terminus d) (p.root d) :=
  orbit_self p d ▸ h.cd (before_refl ..)

public lemma eventually_lives (ha : p.Before d a) :
    ∀ᶠ u in 𝓝 (p.root d), Lives d.g p.t (p.terminus d u) a :=
  (tendsto_const_nhds.prodMk_nhds (h.cd_terminus.continuousAt.prodMk_nhds tendsto_const_nhds)).eventually
    (h.lives ha).eventually

public lemma sails (ha : p.Before d a) (hb : p.Before d b) :
    Lives d.g a (p.orbit d a (p.root d)) b :=
  (h.lives ha).changeStart (h.lives hb)

public lemma move (ha : p.Before d a) (hb : p.Before d b) :
    ∀ᶠ u in 𝓝 (p.root d), Bichar.ray d.g a (p.orbit d a u) b = p.orbit d b u := by
  filter_upwards [h.eventually_lives ha, h.eventually_lives hb] with u hua hub using hua.comp hub

public lemma phase_move (hm : m ≠ 0) (ha : p.Before d a) (hb : p.Before d b) (v : U) :
    phaseD (Bichar.ray d.g) a (p.orbit d a (p.root d)) b
      (fderiv ℝ (p.orbit d a) (p.root d) v) =
    fderiv ℝ (p.orbit d b) (p.root d) v := by
  have hd := (h.cd ha).differentiableAt (by exact_mod_cast hm)
  have hc := (phaseD_deriv (h.sails ha hb).cd1).comp _ (f := p.orbit d a) hd.hasFDerivAt
  rw [(hc.congr_of_eventuallyEq (EventuallyEq.symm (h.move ha hb))).fderiv]
  rfl

end Along
end Patch

namespace Album.Joined
open Bichar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {α : Album E} {m : ℕ} {e : E} (h : α.Joined m e)
include h

private lemma family {z} (hs : Sliced (α.g e z)) :
    FamilyAt (m+1) α.g (e, z) := by
  refine ⟨h.cd z, ?_⟩
  filter_upwards [(h.cd z).continuousAt.eventually hs.eventually_symm,
    continuousAt_fst.eventually h.symm] with v hv hv'
  exact hv (hv' _)

public lemma plot {z} (hs : Sliced (α.g e z)) :
    PlotAt (m+1) (pure ()) (fun _ => α.g) α.g (e, z) :=
  (h.family hs).plot (by have := h.two; exact_mod_cast (show 2 ≤ m+1 by omega))

variable [CompleteSpace E] {a b : ℝ} {z : Phase}

public lemma cd_ray (hl : Lives (α.g e) a z b) :
    ContDiffAt ℝ m (fun y => inputs (ray (α.g y.1)) y.2) (e, a, z, b) :=
  hl.cd_param (by exact_mod_cast one_le_two.trans h.two) (by simp)
    fun _ hr => h.family (hl.sub hr).finish.1.sliced

public lemma eventually_lives (hl : Lives (α.g e) a z b) :
    ∀ᶠ y in 𝓝 (e, a, z, b), Lives (α.g y.1) y.2.1 y.2.2.1 y.2.2.2 :=
  (hl.tends_param (k := m) (by exact_mod_cast one_le_two.trans h.two) (by simp)
    fun _ hr => h.plot (hl.sub hr).finish.1.sliced).2.2

end Album.Joined
end

@[expose] public section

noncomputable section

open Filter Bichar
open scoped Topology ContDiff FastInstances Matrix.Norms.Elementwise

def Book.sail (d : Book) (a b : ℝ) (z : Phase) : Phase := ray d.g a z b

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Factorization through the change in the ray across the slab.
Smooth in parameters and leaf coordinates. -/
structure Patch.Factor (p : Patch) (α : Album E) (m : ℕ) (e : E) (V : Set (SmoothBranching.V 4))
    (a b : ℝ) (L : E → U → Phase →L[ℝ] ℝ) : Prop where
  cd : ContDiffAt ℝ (m-1 : ℕ) (fun y => L y.1 y.2) (e, p.root (α.read e))
  base : ∀ᶠ u in 𝓝 (p.root (α.read e)), ∀ z, L e u z = taut (p.orbit (α.read e) b u) z
  eq : ∀ᶠ v in 𝓝 e, let d := α.read e; let d' := α.read v
    d.Hushed d' V → p.Active d a b d' → ∀ᶠ u in 𝓝 (p.root d),
      p.page d d' u - p.leaf d u = L v u (d'.sail a b (p.orbit d a u) - p.orbit d b u)

class Response : Prop where
  factor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Patch} {α : Album E} {m : ℕ} {e : E} {V a b} :
    α.Live m e → p.Home (α.read e) → (α.read e).Pinned → (α.read e).Protection V →
      p.Slab (α.read e) a b → ∃ L, p.Factor α m e V a b L

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf
