module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report.Early
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Secant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.REnergyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.NewsGYMDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RRays

/-!
# Linearization conventions

We apply linearized uniqueness not just for tangent variations coming
from regular families of solutions, but to smooth secant limits. This
file is bookkeeping for such arguments (including where we differentiate
ODEs).

Recall that `Stage` describes continuous families of paths: `I` indexes
paths, `Ix` points on paths, `o` zero on the reference path. For a field
varying along the stage, `Varies` means smooth convergence with the path
coordinate included as a variable.

Here `Chords` designates a net of chords (from zero to some nonzero
small time, on paths tending to the reference path). Thus if fields `f`
and `g` vary regularly and agree for chord endpoints, their derivatives
along the reference path agree. This is how we differentiate tensorial
identities that may not hold anywhere between the endpoints or along the
reference path.

Two complementary ways to use this:

* `dot`: field along the reference, differentiated, also the secant limit;
  for smooth variations this is a smooth limit so we can also calculate
  `pd (dot f)` etc by taking limits.
* `Has`: pointwise secant limit (and regular zeroth order limit).
  Very convenient because all we need here are the values at endpoints;
  often arrived at by multiple routes. `Still` is the case of no first
  order change.

`ends` lets us say 'for all endpoints' modulo the filter; it also
includes the reference `o`. The stage index filter itself will also
include the reference path; this is convenient so that e.g. uniform
through-a-neighborhood existence assertions don't need special cases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Coord Cartan NP Stage
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Stage

class Chords (S : Stage) where
  net : Filter S.I
  step : S.I → ℝ
  valid : SecantStep net step
  nontrivial : net.NeBot
  net_le : net ≤ S.l
  pure_le : pure S.base ≤ S.l

variable (S : Stage) [Chords S]

abbrev k := Chords.net (S := S)
abbrev step := Chords.step (S := S)
lemma valid : SecantStep S.k S.step := Chords.valid

instance : NeBot S.k := Chords.nontrivial

def left (i : S.I) : S.Ix := ⟨i, 0⟩
def right (i : S.I) : S.Ix := ⟨i, S.step i⟩

def ends : Filter S.Ix :=
  pure S.o ⊔ (S.k.map S.left ⊔ S.k.map S.right)

lemma ends_iff {P : S.Ix → Prop} : (∀ᶠ i in S.ends, P i) ↔ P S.o ∧
    (∀ᶠ i in S.k, P (S.left i)) ∧ (∀ᶠ i in S.k, P (S.right i)) := Iff.rfl

lemma left_ends : Tendsto S.left S.k S.ends :=
  le_sup_of_le_right le_sup_left
lemma right_ends : Tendsto S.right S.k S.ends :=
  le_sup_of_le_right le_sup_right
lemma here {P : S.Ix → Prop} (h : ∀ᶠ i in S.ends, P i) : P S.o := ((S.ends_iff).mp h).1

lemma lim_i : Tendsto Ix.i S.ends S.l := by
  intro P hP
  exact ⟨Chords.pure_le hP, Chords.net_le hP, Chords.net_le hP⟩

lemma lim_t : Tendsto Ix.t S.ends (𝓝 0) := by
  intro P h
  have h0 := mem_of_mem_nhds h
  exact ⟨h0, show (∀ᶠ _ in S.k, 0 ∈ P) from .of_forall fun _ => h0, S.valid.small h⟩

variable {E J H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev Secant (f : S.Ix → E → J) (d : E → J) (x : E) :=
  SecantAt ∞ S.k S.step (fun i => f (S.left i)) (fun i => f (S.right i)) (f S.o) d x

def dot (f : S.Ix → E → J) (x : E) :=
  deriv (fun r => f ⟨S.base, r⟩ x) 0

def Has (f : S.Ix → E) (v : E) : Prop :=
  S.Secant (fun i _ => f i) (fun _ => v) (0 : ℝ)

abbrev Still (f : S.Ix → E) := S.Has f 0

variable {S}

namespace Has

variable {f f' : S.Ix → E} {v v' : E} {g : S.Ix → J} {w : J}

lemma sec (hf : S.Has f v) : S.Secant (fun i _ => f i) (fun _ => v) (0 : ℝ) := hf

lemma const {c : E} : S.Has (fun _ => c) 0 :=
  .mk S.valid tendsCAt_fixed (by simp only [sub_self, smul_zero]; exact tendsCAt_fixed)

lemma unique (hf : S.Has f v) (hf' : S.Has f v') : v = v' :=
  hf.sec.unique hf'.sec

lemma congr (hf : S.Has f v) (e : f =ᶠ[S.ends] f') : S.Has f' v :=
  hf.sec.congr (tendsto_fst.eventually (S.left_ends.eventually e))
    (tendsto_fst.eventually (S.right_ends.eventually e)) (.of_forall fun _ => S.here e) .rfl

lemma eq (hf : S.Has f v) (hf' : S.Has f' v') (e : f =ᶠ[S.ends] f') : v = v' :=
  (hf.congr e).unique hf'

lemma zero {c} (hf : S.Has f v) (e : f =ᶠ[S.ends] fun _ => c) : v = 0 :=
  hf.eq const e

lemma tends (hf : S.Has f v) : Tendsto f S.ends (𝓝 (f S.o)) :=
  fun P h => ⟨show f S.o ∈ P from mem_of_mem_nhds h, hf.sec.base.tendsto_apply tendsto_const_nhds h,
    hf.sec.right.tendsto_apply tendsto_const_nhds h⟩

lemma pair (hf : S.Has f v) (hg : S.Has g w) :
    S.Has (fun i => (f i, g i)) (v, w) :=
  hf.sec.prodMk hg.sec

lemma through [CompleteSpace J] {g : S.Ix → E → J} {w}
    (hf : S.Has f v) (hg : S.Secant g w (f S.o)) :
    S.Has (fun i => g i (f i)) (fderiv ℝ (g S.o) (f S.o) v + w (f S.o)) :=
  hf.sec.andThen hg (by decide) (by decide)

lemma post [CompleteSpace J] {g : E → J}
    (hf : S.Has f v) (hg : ContDiffAt ℝ ∞ g (f S.o)) :
    S.Has (fun i => g (f i)) (fderiv ℝ g (f S.o) v) :=
  hf.sec.post hg (by decide) (by decide)

lemma clm (hf : S.Has f v) (L : E →L[ℝ] J) :
    S.Has (fun i => L (f i)) (L v) := hf.sec.clm L

lemma add (hf : S.Has f v) (hf' : S.Has f' v') :
    S.Has (fun i => f i + f' i) (v + v') := hf.sec.add hf'.sec

lemma neg (hf : S.Has f v) : S.Has (fun i => -f i) (-v) := hf.sec.neg
lemma sub (hf : S.Has f v) (hf' : S.Has f' v') :
    S.Has (fun i => f i - f' i) (v - v') := hf.sec.sub hf'.sec

lemma bil (hf : S.Has f v) (hg : S.Has g w) (B : E →L[ℝ] J →L[ℝ] H) :
    S.Has (fun i => B (f i) (g i)) (B (f S.o) w + B v (g S.o)) :=
  hf.sec.bilinear hg.sec B

lemma smul {r : S.Ix → ℝ} {s} (hr : S.Has r s) (hf : S.Has f v) :
    S.Has (fun i => r i • f i) (r S.o • v + s • f S.o) := hr.sec.smul hf.sec

variable {m n k : ℕ}

lemma app {f : S.Ix → Fin n → E} {v} (hf : S.Has f v) (j) :
    S.Has (fun i => f i j) (v j) := hf.sec.apply j

lemma pi {f : S.Ix → Fin n → E} {v : Fin n → E}
    (hf : ∀ j, S.Has (fun i => f i j) (v j)) : S.Has f v :=
  SecantAt.pi S.valid fun j => (hf j).sec

lemma sum {α : Type} [Fintype α] {f : α → S.Ix → E} {v : α → E}
    (hf : ∀ j, S.Has (f j) (v j)) :
    S.Has (fun i => ∑ j, f j i) (∑ j, v j) :=
  SecantAt.sum S.valid fun j _ => (hf j).sec

variable {M : S.Ix → Mat m n} {N : S.Ix → Mat n k} {a : Mat m n} {b : Mat n k}
  {z : S.Ix → V n} {c : V n}

lemma elem (h : S.Has M a) (j k) : S.Has (fun i => M i j k) (a j k) :=
  h.clm (entryL j k)

lemma mat (h : ∀ j k, S.Has (fun i => M i j k) (a j k)) : S.Has M a :=
  pi (f := fun i j k => M i j k) (v := fun j k => a j k) fun j => pi (h j)

lemma mm (h : S.Has M a) (h' : S.Has N b) :
    S.Has (fun i => M i * N i) (M S.o * b + a * N S.o) :=
  h.bil h' matrixMulB

lemma mv (h : S.Has M a) (h' : S.Has z c) :
    S.Has (fun i => M i *ᵥ z i) (M S.o *ᵥ c + a *ᵥ z S.o) :=
  h.bil h' mulVecB

end Has

namespace Still

variable {f f' : S.Ix → E} {g : S.Ix → J}

lemma has (hf : S.Still f) : S.Has f 0 := hf

lemma const {c : E} : S.Still (fun _ => c) := Has.const

lemma agree (hf : S.Still f) (e : f =ᶠ[S.ends] f') : S.Still f' := hf.has.congr e

lemma of_const {c} (e : f =ᶠ[S.ends] fun _ => c) : S.Still f :=
  const.agree e.symm

lemma pair (hf : S.Still f) (hg : S.Still g) :
    S.Still (fun i => (f i, g i)) :=
  hf.has.pair hg.has

lemma post [CompleteSpace J] {g : E → J}
    (hf : S.Still f) (hg : ContDiffAt ℝ ∞ g (f S.o)) :
    S.Still (fun i => g (f i)) := by
  have h := hf.has.post hg
  rw [map_zero] at h
  exact h

lemma app {n} {f : S.Ix → Fin n → E} (hf : S.Still f) (j) :
    S.Still (fun i => f i j) := hf.has.app j

lemma add (hf : S.Still f) (hf' : S.Still f') :
    S.Still (fun i => f i + f' i) := by
  simpa only [add_zero] using hf.has.add hf'.has

lemma neg (hf : S.Still f) : S.Still (fun i => -f i) := by
  simpa only [neg_zero] using hf.has.neg

lemma sub (hf : S.Still f) (hf' : S.Still f') :
    S.Still (fun i => f i - f' i) := by
  simpa only [sub_self] using hf.has.sub hf'.has

lemma smul {r : S.Ix → ℝ} (hr : S.Still r) (hf : S.Still f) :
    S.Still (fun i => r i • f i) := by
  simpa only [smul_zero, zero_smul, add_zero] using hr.has.smul hf.has

lemma mul {r s : S.Ix → ℝ} (hr : S.Still r) (hs : S.Still s) :
    S.Still (fun i => r i * s i) := hr.smul hs

lemma sum {α : Type} [Fintype α] {f : α → S.Ix → E} (hf : ∀ j, S.Still (f j)) :
    S.Still (fun i => ∑ j, f j i) := by
  simpa only [Finset.sum_const_zero] using Has.sum fun j => (hf j).has

end Still

namespace Varies

variable {f : S.Ix → E → J} {x : E}

lemma ends (hf : S.Varies f x) : TendsCAt ∞ S.ends f (f S.o) x :=
  (tendsCAt_id.prodMk (tendsCAt_const S.lim_t)).andThen (hf.toTends.reindex S.lim_i)

variable [CompleteSpace J]

lemma sec (hf : S.Varies f x) : S.Secant f (S.dot f) x := by
  have h := ((tendsCAt_snd (p := ((0 : ℝ), x))).prodMk tendsCAt_fst).andThen
    (hf.toTends.filter_mono Chords.net_le)
  refine (SecantAt.path S.valid h (by decide) (by decide)).congr_lim .rfl ?_
  have hd := (h.contDiffAt.of_le (m := 1) (by decide)).eventually (by decide)
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hd] with y hy
  have hD : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const y (0 : ℝ))).hasDerivAt
  exact ((hy.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 hD).deriv.symm

lemma has (hf : S.Varies f x) : S.Has (fun i => f i x) (S.dot f x) :=
  hf.sec.pre tendsCAt_fixed

lemma still_iff (hf : S.Varies f x) :
    S.Still (fun i => f i x) ↔ S.dot f x = 0 :=
  ⟨hf.has.unique, fun e => show S.Has (fun i => f i x) 0 from e ▸ hf.has⟩

lemma dot_cd (hf : S.Varies f x) : ContDiffAt ℝ ∞ (S.dot f) x :=
  hf.sec.slope.contDiffAt

lemma hasD (hf : S.Varies f x) :
    S.Has (fun i => fderiv ℝ (f i) x) (fderiv ℝ (S.dot f) x) :=
  (hf.sec.fderiv_right (by decide)).pre tendsCAt_fixed

lemma hasDv (hf : S.Varies f x) (v : E) :
    S.Has (fun i => fderiv ℝ (f i) x v) (fderiv ℝ (S.dot f) x v) :=
  hf.hasD.clm (ContinuousLinearMap.apply ℝ J v)

lemma has_pd {n} {f : S.Ix → V n → J} {x} (hf : S.Varies f x) (j) :
    S.Has (fun i => SmoothBranching.pd j (f i) x) (SmoothBranching.pd j (S.dot f) x) := hf.hasDv _

end Varies

/-! ### Principal parts -/

open Asymptotics

omit [NormedSpace ℝ E] in
lemma bound_apply {v : E → J} {L : E → J →L[ℝ] H} {x}
    (h : ContinuousAt L x) : (fun y => L y (v y)) =O[𝓝 x] v := by
  refine IsBigO.of_bound (‖L x‖ + 1) ?_
  filter_upwards [h.tendsto.norm.eventually (gt_mem_nhds <| lt_add_one _)] with y hy
  exact ((L y).le_opNorm _).trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))

lemma slope_affine {f : E → J} {x v : E} {w : J}
    (df : DifferentiableAt ℝ f x) (h : ∀ s : ℝ, f (x + s • v) = f x + s • w) :
    fderiv ℝ f x v = w := by
  have d := df.hasFDerivAt
  rw [show x = x + (0 : ℝ) • v by rw [zero_smul, add_zero]] at d
  have k := d.comp_hasDerivAt 0 (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  simp only [zero_smul, add_zero, one_smul, Function.comp_def, h] at k
  simpa only [one_smul] using k.unique (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add _)

/-- The principal expression on variations can be read off directly
by perturbing that part at the reference. -/
lemma principal {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace H] {b : S.Ix → E → J} {p : S.Ix → E → P} {U : Set E}
    {v : E → J} {w : E → P} {r : E → H}
    (L : E × J × P → H)
    (cd : ∀ y ∈ U, ContDiffAt ℝ ∞ L (y, b S.o y, p S.o y))
    (law : ∀ y ∈ U, ∀ᶠ i in S.ends, L (y, b i y, p i y) = 0)
    (main : ∀ y ∈ U, ∀ s : ℝ, L (y, b S.o y, p S.o y + s • w y) =
      L (y, b S.o y, p S.o y) + s • r y)
    (hb : ∀ y ∈ U, S.Has (fun i => b i y) (v y))
    (hp : ∀ y ∈ U, S.Has (fun i => p i y) (w y))
    {x} (hx : x ∈ U) (cb : ContinuousAt (b S.o) x) (cp : ContinuousAt (p S.o) x) :
    r =O[𝓝[U] x] v := by
  let D y := fderiv ℝ L (y, b S.o y, p S.o y)
  have c : ContinuousAt D x :=
    ((cd x hx).continuousAt_fderiv (by decide)).tendsto.comp
      (tendsto_id.prodMk_nhds (cb.prodMk_nhds cp))
  have t : (fun y => ((0 : E), v y, (0 : P))) =O[𝓝 x] v :=
    (isBigO_zero ..).prod_left ((isBigO_refl ..).prod_left (isBigO_zero ..))
  refine (((bound_apply c).trans t).neg_left.mono nhdsWithin_le_nhds).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hz : D y (0, v y, w y) = 0 :=
    ((Has.const.pair ((hb y hy).pair (hp y hy))).post (cd y hy)).zero (law y hy)
  have hd : D y (0, 0, w y) = r y := by
    refine slope_affine ((cd y hy).differentiableAt (by decide)) ?_
    simpa using main y hy
  rw [← hd, neg_eq_iff_add_eq_zero, ← map_add]
  simpa using hz

/-- Staying still along a curve via an ODE identity (up to a still
remainder). -/
lemma propagate [CompleteSpace J]
    {f : S.Ix → E → J} {c c' : ℝ → E}
    (v : S.Ix → ℝ × J → J) {U : Set ℝ} (hU : IsPreconnected U)
    (hc : ∀ t ∈ U, HasDerivAt c (c' t) t)
    (hf : ∀ t ∈ U, S.Varies f (c t))
    (hv : ∀ t ∈ U, S.Varies v (t, f S.o (c t)))
    (still : ∀ t ∈ U, S.Still (fun i => v i (t, f S.o (c t))))
    (ode : ∀ t ∈ U, S.Still
      (fun i => fderiv ℝ (f i) (c t) (c' t) - v i (t, f i (c t))))
    {r s} (hr : r ∈ U) (start : S.Still (fun i => f i (c r))) (hs : s ∈ U) :
    S.Still (fun i => f i (c s)) := by
  let p t := (t, f S.o (c t))
  let L t := (fderiv ℝ (v S.o) (p t)).comp (ContinuousLinearMap.inr ℝ ℝ J)
  have cl : ContinuousOn L U := by
    intro t ht
    have cp : ContinuousAt p t :=
      tendsto_id.prodMk_nhds ((hf t ht).cd.continuousAt.tendsto.comp (hc t ht).continuousAt)
    have d : ContinuousAt (fun t => fderiv ℝ (v S.o) (p t)) t :=
      ((hv t ht).cd.continuousAt_fderiv (by decide)).tendsto.comp cp
    exact (d.clm_comp continuousAt_const).continuousWithinAt
  let d := S.dot f ∘ c
  have e : d r = 0 := (hf r hr).still_iff.mp start
  refine (hf s hs).still_iff.mpr
    (unique_homogeneous_ode (δ := fun _ => 0) hU cl ?_ ?_ hr e hs)
  · intro t ht
    have g := hf t ht
    have k := hv t ht
    have h₁ := (Has.const.pair g.has).through k.sec
    rw [k.still_iff.mp (still t ht), add_zero] at h₁
    have h₂ : fderiv ℝ (S.dot f) (c t) (c' t) = L t (d t) :=
      sub_eq_zero.mp (((g.hasDv (c' t)).sub h₁).unique (ode t ht))
    rw [← h₂]
    exact ((g.dot_cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (hc t ht)).hasDerivWithinAt
  · intro t _
    rw [map_zero]
    exact (hasDerivAt_const t 0).hasDerivWithinAt

end Stage

/-! ## Linearized uniqueness in the cone

Parallel to the characteristic uniqueness calculation in
`News.R.Uniqueness`. For a variation of a connection, preserving
K=YM=0, we keep fixed its radial component and assume curvature fixed
(to first order) on the boundary when read in corresponding frames.

Compare curvatures in those frames everywhere to avoid derivative
loss through variation of Christoffels in Maxwell's equations: we
write the system *before differentiation*, using a matrix field M which
takes coordinate slots to slots for the curvature unknown (slots of
the reference coframe). Thus M=1 at reference; dM = M Γ + lower
(algebraic in the connection). The Γ terms thereby drop out.
In variations we now get Maxwell up to lower order errors; couple
to the radial transport for the connection itself. Thus the characteristic
energy argument applies to show no variation.
-/

namespace Linear
open SmoothBranching.Extensions

open _root_.Matrix Asymptotics NP.G

abbrev Two := Fin 4 → Fiber

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

def realize (f : E →ₗ[ℝ] J) : E →L[ℝ] J :=
  ⟨f, f.continuous_of_finiteDimensional⟩

def slot : (Fin 4 → E) →L[ℝ] V 4 →L[ℝ] E :=
  realize {
    toFun := fun f => realize ⟨⟨evalOne f, evalOne_add f⟩, evalOne_smul f⟩
    map_add' := by
      intros f g; apply ContinuousLinearMap.ext; intro v
      change evalOne (f + g) v = evalOne f v + evalOne g v
      simp only [evalOne, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    map_smul' := by
      intros r f; apply ContinuousLinearMap.ext; intro v
      change evalOne (r • f) v = r • evalOne f v
      simp only [evalOne, Pi.smul_apply, Finset.smul_sum, SMulCommClass.smul_comm r] }

end

def ev : Two →L[ℝ] V 4 →L[ℝ] V 4 →L[ℝ] Mat 6 6 :=
  (ContinuousLinearMap.compL ℝ _ _ _ slot).comp slot

abbrev basis (i : Fin 4) : V 4 := Pi.single i 1

lemma ev_eq (f : Two) (u v) : ev f u v = evalTwo f u v := by
  change evalOne (evalOne f u) v = _
  rw [evalTwo, Finset.sum_comm]
  simp only [evalOne, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul, mul_comm]

lemma ev_basis (f : Two) (j k) : ev f (basis j) (basis k) = f j k := by
  change evalOne (evalOne _ _) _ = _
  rw [evalOne_single, evalOne_single]

lemma expand (v : V 4) : ∑ j, v j • basis j = v := by
  ext i; simp [basis, Pi.single_apply]

def view (f : Two) (P : Mat 4 4) : Two :=
  fun j k => ev f (P *ᵥ basis j) (P *ᵥ basis k)

lemma ev_view (f : Two) (P : Mat 4 4) (u v) :
    ev (view f P) u v = ev f (P *ᵥ u) (P *ᵥ v) := by
  rw [← expand u, ← expand v, mulVec_sum, mulVec_sum, map_sum]
  simp only [map_sum, map_smul, mulVec_smul, _root_.sum_apply, _root_.smul_apply,
    ev_basis, view]

def spine (B A : Conn) (x : V 4) : Two :=
  view (F A x) ((coframe (A x))⁻¹ * coframe (B x))

def template (B : Conn) (x : V 4) := (coframe (B x))⁻¹
def M (B : Conn) (x : V 4) (a : Fiber) (j : Fin 4) :=
  template B x *ᵥ middle (e a j)
def low (B : Conn) (x : V 4) (a : Fiber) (i j : Fin 4) :=
  pd i (template B) x *ᵥ middle (e a j) -
    template B x *ᵥ middle (metric a i j • Y a + a i *ᵥ e a j)

def raw (B : Conn) (x : V 4) (a : Fiber) (f : Two) (j k) :=
  ev f (M B x a j) (M B x a k)

def connLaw (B : Conn) (x : V 4) (a : Fiber) (f : Two) (p : Fin 4 → Two) (i j k) :=
  raw B x a (p i) j k +
    ev f (low B x a i j) (M B x a k) +
    ev f (M B x a j) (low B x a i k) +
    a i * raw B x a f j k - raw B x a f j k * a i

variable {x : V 4}

section
variable {B A : Conn}

lemma temp {k} (h : Regular B k x) : ContDiffAt ℝ k (template B) x :=
  (cd_coframe h.cd).matrix_inv h.good.det_coframe

lemma center (h : Good (B x)) (j) : M B x (B x) j = basis j := by
  rw [M, template, ← evalOne_single (e _) j, ← coframe_mulVec, inv_mulVec_mulVec₀ h.det_coframe]

lemma raw_spine_det (hb : (coframe (B x)).det ≠ 0) (ha : (coframe (A x)).det ≠ 0)
    (j k) : raw B x (A x) (spine B A x) j k = F A x j k := by
  have h (i) : ((coframe (A x))⁻¹ * coframe (B x)) *ᵥ M B x (A x) i = basis i := by
    rw [M, template, ← mulVec_mulVec, mulVec_inv_mulVec₀ hb, ← evalOne_single (e _) i,
      ← coframe_mulVec, inv_mulVec_mulVec₀ ha]
  rw [raw, spine, ev_view, h, h, ev_basis]

lemma raw_spine (hb : Good (B x)) (ha : Good (A x))
    (j k) : raw B x (A x) (spine B A x) j k = F A x j k :=
  raw_spine_det hb.det_coframe ha.det_coframe j k

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {y : E} {f : E → Two} {u v : E → V 4} {P : E → Mat 4 4} {k : ℕ∞ω}

lemma cd_ev (hf : ContDiffAt ℝ k f y) (hu : ContDiffAt ℝ k u y) (hv : ContDiffAt ℝ k v y) :
    ContDiffAt ℝ k (fun z => ev (f z) (u z) (v z)) y := by
  simp only [ev_eq, evalTwo]
  exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun i _ =>
    ((contDiffAt_pi.mp hu j).mul (contDiffAt_pi.mp hv i)).smul
      (contDiffAt_pi.mp (contDiffAt_pi.mp hf j) i)

lemma cd_view (hf : ContDiffAt ℝ k f y) (hp : ContDiffAt ℝ k P y) :
    ContDiffAt ℝ k (fun z => view (f z) (P z)) y :=
  contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ =>
    cd_ev hf (hp.matrix_mulVec contDiffAt_const) (hp.matrix_mulVec contDiffAt_const)

variable {z : E → V 4} {a : E → Fiber}

lemma cd_M (hz : ContDiffAt ℝ k z y) (hb : Regular B k (z y))
    (ha : ContDiffAt ℝ k a y) (j) :
    ContDiffAt ℝ k (fun w => M B (z w) (a w) j) y :=
  ((temp hb).comp y hz).matrix_mulVec (cd_middle (contDiffAt_pi.mp (cd_e ha) j))

variable (hz : ContDiffAt ℝ ∞ z y) (hb : Regular B ∞ (z y))
    (ha : ContDiffAt ℝ ∞ a y)
include hz hb ha

lemma cd_raw (hf : ContDiffAt ℝ ∞ f y) (j k) :
    ContDiffAt ℝ ∞ (fun w => raw B (z w) (a w) (f w) j k) y :=
  cd_ev hf (cd_M hz hb ha j) (cd_M hz hb ha k)

lemma cd_low (hg : Good (a y)) (i j) :
    ContDiffAt ℝ ∞ (fun w => low B (z w) (a w) i j) y :=
  let d := contDiffAt_pi.mp (cd_e ha) j
  ((((temp hb).pd i (by decide)).comp y hz).matrix_mulVec (cd_middle d)).sub
    (((temp hb).comp y hz).matrix_mulVec (cd_middle ((((cd_metric ha).matrix_elem i j).smul
      (cd_Y ha hg.det)).add ((contDiffAt_pi.mp ha i).matrix_mulVec d))))

lemma cd_connLaw (hg : Good (a y)) (hf : ContDiffAt ℝ ∞ f y)
    {p : E → Fin 4 → Two} (hp : ContDiffAt ℝ ∞ p y) (i j k) :
    ContDiffAt ℝ ∞ (fun w => connLaw B (z w) (a w) (f w) (p w) i j k) y :=
  let e := cd_raw hz hb ha hf j k
  let t := contDiffAt_pi.mp ha i
  ((((cd_raw hz hb ha (contDiffAt_pi.mp hp i) j k).add
      (cd_ev hf (cd_low hz hb ha hg i j) (cd_M hz hb ha k))).add
      (cd_ev hf (cd_M hz hb ha j) (cd_low hz hb ha hg i k))).add
      (t.matrix_mul e)).sub (e.matrix_mul t)

end

lemma pd_ev {f : V 4 → Two} {u v : V 4 → V 4} (df : DifferentiableAt ℝ f x)
    (du : DifferentiableAt ℝ u x) (dv : DifferentiableAt ℝ v x) (i) :
    pd i (fun y => ev (f y) (u y) (v y)) x =
      ev (pd i f x) (u x) (v x) + ev (f x) (pd i u x) (v x) + ev (f x) (u x) (pd i v x) := by
  have h : DifferentiableAt ℝ (fun y => slot (f y) (u y)) x :=
    IsBoundedBilinearMap.differentiableAt_comp (B := fun a v => slot a v)
      ((slot (E := Fiber)).isBoundedBilinearMap (G := Fiber)) df du
  change pd i (fun y => slot (slot (f y) (u y)) (v y)) x = _
  rw [pd_bilinear _ h dv, pd_bilinear _ df du, map_add, _root_.add_apply]
  rfl

def mid : V 6 →L[ℝ] V 4 :=
  realize ⟨⟨middle, middle_add⟩, middle_smul⟩

section

variable [GeometryAPI] (hb : Regular B 2 x) (ha : Regular A 2 x) (hk : K A x = 0)
include hb ha hk

lemma pd_M (i j) :
    pd i (fun y => M B y (A y) j) x =
      (∑ l, Gamma A x l i j • M B x (A x) l) + low B x (A x) i j := by
  have de := (contDiffAt_pi.mp (cd_e ha.cd) j)
  have dm : pd i (fun y => middle (e (A y) j)) x =
      middle (pd i (fun y => e (A y) j) x) :=
    pd_clm_comp mid (de.differentiableAt (by decide))
  have h : pd i (fun y => e (A y) j) x + A x i *ᵥ e (A x) j =
      evalOne (e (A x)) (fun l => Gamma A x l i j) -
      metric (A x) i j • Y (A x) - sch A x i j • X :=
    D_e_of_K (ha.of_le (by decide)) hk i j
  simp only [M, low]
  rw [pd_matrix_mulVec ((temp hb).differentiableAt (by decide))
    ((cd_middle de).differentiableAt (by decide)), dm, eq_sub_iff_add_eq.mpr h]
  simp only [middle_sub, middle_add, middle_smul, middle_X, smul_zero, sub_zero,
    evalOne, middle_sum, mulVec_sub, mulVec_add, mulVec_sum, mulVec_smul]
  abel

lemma connLaw_eq (i j k) :
    connLaw B x (A x) (spine B A x) (fun l => pd l (spine B A) x) i j k =
      nablaF A x i j k := by
  have hF : ContDiffAt ℝ 1 (F A) x := cd_F ha.cd
  have hs : ContDiffAt ℝ 1 (spine B A) x :=
    cd_view hF (((temp ha).matrix_mul (cd_coframe hb.cd)).of_le (by decide))
  have d j := (cd_M (z := fun y => y) contDiffAt_id hb ha.cd j).differentiableAt (by decide)
  have e : (fun y => F A y j k) =ᶠ[𝓝 x] (fun y => raw B y (A y) (spine B A y) j k) := by
    filter_upwards [(cd_coframe hb.cd).continuousAt.matrix_det.eventually_ne hb.good.det_coframe,
      (cd_coframe ha.cd).continuousAt.matrix_det.eventually_ne ha.good.det_coframe] with y hy ha
    exact (raw_spine_det hy ha j k).symm
  rw [nablaF, ← pd_apply (hF.differentiableAt (by decide)),
    ← pd_apply ((contDiffAt_pi.mp hF j).differentiableAt (by decide)), e.pd_eq]
  unfold connLaw
  simp only [← raw_spine hb.good ha.good]
  unfold raw
  rw [pd_ev (hs.differentiableAt (by decide)) (d j) (d k),
    pd_M hb ha hk, pd_M hb ha hk]
  simp only [map_add, map_sum, map_smul, _root_.add_apply, _root_.sum_apply, _root_.smul_apply]
  abel

end

lemma connLaw_main (hb : Good (B x)) (f p w) (i j k) (s : ℝ) :
    connLaw B x (B x) f (p + s • w) i j k =
      connLaw B x (B x) f p i j k + s • w i j k := by
  simp only [connLaw, raw, center hb, ev_basis, Pi.add_apply, Pi.smul_apply]
  abel

end

variable {S : Stage}

lemma reg_F {A : S.Ix → Conn} (h : S.Varies A x) :
    S.Varies (fun i => F (A i)) x :=
  .pi fun j => .pi fun k => ((((h.pd j).app k).sub ((h.pd k).app j)).add
    ((h.app j).mm (h.app k))).sub ((h.app k).mm (h.app j))

structure Solves (B A : Conn) (x : V 4) : Prop where
  regular : Regular A 2 x
  torsion : K A x = 0
  ym : Cartan.ym A x = 0
  radial : (fun y => evalOne (A y) y) =ᶠ[𝓝 x] (fun y => evalOne (B y) y)

variable [Chords S]

structure Test (U : Set (V 4)) (A : S.Ix → Conn) : Prop where
  reg : ∀ x ∈ U, S.Varies A x
  solves : ∀ x ∈ U, ∀ᶠ i in S.ends, Solves (A S.o) (A i) x
  boundary : ∀ x ∈ U, rad (sp x) = x 0 →
    S.Still (fun i => spine (A S.o) (A i) x)

def fml (A : S.Ix → Conn) (i : S.Ix) := spine (A S.o) (A i)
def f (A : S.Ix → Conn) := S.dot (fml A)
def costs (A : S.Ix → Conn) (x) := (f A x, S.dot A x)

variable {U : Set (V 4)} {A : S.Ix → Conn}

omit [Chords S] in
lemma fml_reg (h : S.Varies A x) (hg : Good (A S.o x)) :
    S.Varies (fml A) x :=
  let e := h.post (cd_coframe contDiffAt_id)
  ((reg_F h).pair ((e.mi hg.det_coframe).mm (.fix e.cd))).post
    (cd_view contDiffAt_fst contDiffAt_snd)

def b (A : S.Ix → Conn) (i : S.Ix) (x) := (fml A i x, A i x)
def p (A : S.Ix → Conn) (i : S.Ix) (x) (j : Fin 4) := pd j (fml A i) x
def w (A : S.Ix → Conn) (x) (j : Fin 4) := pd j (f A) x

namespace Test

variable (h : Test U A)
include h

lemma base (hx : x ∈ U) : Regular (A S.o) ∞ x :=
  ⟨(h.reg x hx).cd, (S.here (h.solves _ hx)).regular.eventually_good⟩

lemma vf (hx : x ∈ U) : S.Varies (fml A) x :=
  fml_reg (h.reg _ hx) (h.base hx).good

lemma hb (x) (hx : x ∈ U) : S.Has (fun i => b A i x) (costs A x) :=
  (h.vf hx).has.pair (h.reg _ hx).has

lemma hp (x) (hx : x ∈ U) : S.Has (fun i => p A i x) (w A x) :=
  .pi (h.vf hx).has_pd

lemma cb (hx : x ∈ U) : ContinuousAt (b A S.o) x :=
  ((h.vf hx).pair (h.reg _ hx)).cd.continuousAt

lemma cp (hx : x ∈ U) : ContinuousAt (p A S.o) x :=
  (Varies.pi (f := p A) (h.vf hx).pd).cd.continuousAt

abbrev Data := V 4 × (Two × Fiber) × (Fin 4 → Two)
def law (A : S.Ix → Conn) (i j k : Fin 4) (z : Data) :=
  connLaw (A S.o) z.1 z.2.1.2 z.2.1.1 z.2.2 i j k

lemma cdLaw (hx : x ∈ U) (i j k) :
    ContDiffAt ℝ ∞ (law A i j k) (x, b A S.o x, p A S.o x) :=
  cd_connLaw contDiffAt_fst (h.base hx) contDiffAt_snd.fst.snd (h.base hx).good
    contDiffAt_snd.fst.fst contDiffAt_snd.snd i j k

lemma mainLaw (hx : x ∈ U) (s : ℝ) (i j k) :
    law A i j k (x, b A S.o x, p A S.o x + s • w A x) =
      law A i j k (x, b A S.o x, p A S.o x) + s • pd i (f A) x j k :=
  connLaw_main (h.base hx).good _ _ (w A x) _ _ _ _

section
variable [GeometryAPI]

lemma solvesLaw (hx : x ∈ U) {r} (hr : Solves (A S.o) (A r) x) (i j k) :
    law A i j k (x, b A r x, p A r x) = nablaF (A r) x i j k :=
  connLaw_eq ((h.base hx).of_le (by decide)) hr.regular hr.torsion i j k

lemma curl [YMAPI] (hx : x ∈ U) (i j k) :
    (fun y => pd i (f A) y j k + pd j (f A) y k i + pd k (f A) y i j)
      =O[𝓝[U] x] costs A := by
  refine principal (fun d => law A i j k d + law A j k i d + law A k i j d) ?_ ?_ ?_
    h.hb h.hp hx (h.cb hx) (h.cp hx)
  · exact fun _ hy => ((h.cdLaw hy _ _ _).add (h.cdLaw hy _ _ _)).add (h.cdLaw hy _ _ _)
  · intro y hy
    filter_upwards [h.solves y hy] with r hr
    rw [h.solvesLaw hy hr, h.solvesLaw hy hr, h.solvesLaw hy hr,
      YMAPI.bianchi hr.regular]
  · intro y hy s
    simp only [h.mainLaw hy, smul_add]
    abel

lemma div (hx : x ∈ U) (k) :
    (fun y => ∑ i, ∑ j, (metric (A S.o y))⁻¹ i j • pd i (f A) y j k)
      =O[𝓝[U] x] costs A := by
  refine principal (fun d : Data => ∑ i, ∑ j, (metric d.2.1.2)⁻¹ i j • law A i j k d) ?_ ?_ ?_
    h.hb h.hp hx (h.cb hx) (h.cp hx)
  · intro y hy
    have d : ContDiffAt ℝ ∞ (fun z : Data => (metric z.2.1.2)⁻¹)
        (y, b A S.o y, p A S.o y) := by
      refine (cd_metric contDiffAt_snd.fst.snd).matrix_inv ?_
      exact (h.base hy).good.det
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (d.matrix_elem i j).smul (h.cdLaw hy i j k)
  · intro y hy
    filter_upwards [h.solves y hy] with r hr
    simp only [h.solvesLaw hy hr]
    exact congrFun hr.ym k
  · intro y hy s
    simp only [h.mainLaw hy, smul_add, smul_comm _ s, Finset.sum_add_distrib, Finset.smul_sum]
    rfl

end

def coeff (A : S.Ix → Conn) (i j : Fin 4) (d : V 4 × Two × Fiber) :=
  raw (A S.o) d.1 d.2.2 d.2.1 j i - F (A S.o) d.1 j i -
    d.2.2 j * (d.2.2 i - A S.o d.1 i) + (d.2.2 i - A S.o d.1 i) * d.2.2 j

def lead (A : S.Ix → Conn) (i j : Fin 4) (x : V 4) :=
  fderiv ℝ (coeff A i j) (x, b A S.o x) (0, costs A x)

lemma cd_coeff (hx : x ∈ U) (i j) :
    ContDiffAt ℝ ∞ (coeff A i j) (x, b A S.o x) := by
  let p := (x, b A S.o x)
  have ha := h.base hx
  have t : ContDiffAt ℝ ∞ (fun z => A S.o z.1) p :=
    ha.cd.comp p contDiffAt_fst
  have u := contDiffAt_pi.mp (contDiffAt_snd (p := p) (n := ∞) (𝕜 := ℝ)).snd
  have v := (u i).sub (contDiffAt_pi.mp t i)
  have r : ContDiffAt ℝ ∞ (fun z => F (A S.o) z.1) p :=
    (reg_F (h.reg _ hx)).cd.comp p contDiffAt_fst
  exact (((cd_raw contDiffAt_fst ha contDiffAt_snd.snd contDiffAt_snd.fst j i).sub
    (contDiffAt_pi.mp (contDiffAt_pi.mp r j) i)).sub
      ((u j).matrix_mul v)).add (v.matrix_mul (u j))

lemma coeff_bound (hx : x ∈ U) (i j) : lead A i j =O[𝓝 x] costs A := by
  have c := ((h.cd_coeff hx i j).continuousAt_fderiv (by decide)).tendsto.comp
    (tendsto_id.prodMk_nhds (h.cb hx))
  exact (bound_apply c).trans ((isBigO_zero ..).prod_left (isBigO_refl ..))

lemma coeff_eq (hx : x ∈ U) (i) :
    S.dot A x i + fderiv ℝ (S.dot A) x x i = ∑ j, x j • lead A i j x := by
  have rhs (j) :
      S.Has (fun r => x j • coeff A i j (x, b A r x)) (x j • lead A i j x) := by
    have w := (Has.const (c := x j)).smul
      ((Has.const.pair (h.hb x hx)).post (h.cd_coeff hx i j))
    rw [zero_smul, add_zero] at w
    exact w
  have g := h.reg x hx
  have s := ((g.has.app i).sub (Has.const (c := A S.o x i))).add
    (((g.hasDv x).app i).sub (Has.const (c := fderiv ℝ (A S.o) x x i)))
  rw [sub_zero, sub_zero] at s
  refine s.eq (.sum rhs) ?_
  filter_upwards [h.solves _ hx] with r hr
  have da := hr.regular.cd.differentiableAt (by decide)
  have db := g.cd.differentiableAt (by decide)
  have H := radial_sub da db hr.radial i
  rw [fderiv_sub da db, _root_.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply] at H
  rw [H]
  simp only [coeff, b, fml, raw_spine (h.base hx).good hr.regular.good,
    evalOne, Finset.sum_mul, Finset.mul_sum, smul_add, smul_sub, mul_smul_comm,
    smul_mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma transport (hx : x ∈ U) :
    (fun y => S.dot A y + fderiv ℝ (S.dot A) y y)
      =O[𝓝[U] x] (fun y => ‖y‖ • costs A y) := by
  refine isBigO_pi.mpr fun i => ?_
  have idj j : (fun y => y j) =O[𝓝 x] (fun y => ‖y‖) :=
    isBigO_pi.mp (isBigO_refl id _).norm_right j
  have w := IsBigO.fun_sum (s := Finset.univ)
    (fun j _ => (idj j).smul (h.coeff_bound hx i j))
  refine (w.mono nhdsWithin_le_nhds).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with y hy using (h.coeff_eq hy i).symm

end Test

lemma skew_spine (B A : Conn) (x j k) :
    spine B A x j k = -spine B A x k j := by
  have e (j k) : F A x j k = -F A x k j := by unfold F; abel
  simp only [spine, view, ev_eq, evalTwo, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [e, smul_neg, mul_comm]

omit [Chords S] in
lemma skew_f (x i j) : f A x i j = -f A x j i := by
  let c (t : ℝ) := fml A ⟨S.base, t⟩ x
  change deriv c 0 i j = -deriv c 0 j i
  by_cases hc : DifferentiableAt ℝ c 0
  · have d := differentiableAt_pi.mp hc
    simp only [deriv_pi d, deriv_pi (differentiableAt_pi.mp (d i)),
      deriv_pi (differentiableAt_pi.mp (d j)), ← deriv.fun_neg]
    rw [show (fun t => c t i j) = _ from funext fun t => skew_spine _ _ _ _ _]
    rfl
  · rw [deriv, fderiv_zero_of_not_differentiableAt hc]
    exact (neg_zero).symm

open NP.Forms

/- Packaging as in `News.R.Uniqueness`. -/

abbrev Slot := Fin 6 × Fin 6

def box : Mat 6 6 →L[ℝ] Form0 Slot :=
  realize ⟨⟨fun m i => m i.1 i.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def box1 : Fiber →L[ℝ] Form1 Slot := realize
  ⟨⟨fun m i => box (m i), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def box2 : Two →L[ℝ] Form2 Slot := realize
  ⟨⟨fun m i => box1 (m i), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def unbox1 : Form1 Slot →L[ℝ] Fiber := realize
  ⟨⟨fun u i => Matrix.of (fun j k => u i (j, k)), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def unbox2 : Form2 Slot →L[ℝ] Two := realize
  ⟨⟨fun u i => unbox1 (u i), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def fees (A : S.Ix → Conn) (x) := (box2 (f A x), box1 (S.dot A x))

omit [Chords S] in
lemma cheaper : costs A =O[𝓝[U] x] fees A :=
  (unbox2.prodMap unbox1).isBigO_comp (fees A) _

namespace Test

variable (h : Test U A)
include h

lemma df (hx : x ∈ U) : DifferentiableAt ℝ (f A) x :=
  (h.vf hx).dot_cd.differentiableAt (by decide)
lemma da (hx : x ∈ U) : DifferentiableAt ℝ (S.dot A) x :=
  (h.reg _ hx).dot_cd.differentiableAt (by decide)

variable [GeometryAPI] [YMAPI] {g : V 4 → Mat 4 4}

lemma bounds (hg : ∀ x ∈ U, g x = metric (A S.o x)) :
    RadialBounds U g (fun x => box2 (f A x)) (fun x => box1 (S.dot A x)) where
  df _ hx := box2.differentiableAt.comp _ (h.df hx)
  da _ hx := box1.differentiableAt.comp _ (h.da hx)
  boundary x hx hb := by
    have e : f A x = 0 := (h.vf hx).still_iff.mp (h.boundary x hx hb)
    rw [e, map_zero]
  af _ _ := Eventually.of_forall fun y i j =>
    show box (f A y i j) = -box (f A y j i) from by rw [skew_f, map_neg]
  curl x hx := by
    refine IsBigO.trans ?_ cheaper
    refine isBigO_pi.mpr fun i => isBigO_pi.mpr fun j => isBigO_pi.mpr fun k => ?_
    refine (IsBigO.trans (box.isBigO_comp _ _) (h.curl hx i j k)).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [d2, pd_clm_comp box2 (h.df hy)]
    rfl
  div x hx := by
    refine IsBigO.trans ?_ cheaper
    refine isBigO_pi.mpr fun i =>
      (IsBigO.trans (box.isBigO_comp _ _) (h.div hx i)).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [div2, pd_clm_comp box2 (h.df hy), Finset.sum_apply, Pi.smul_apply,
      map_sum, map_smul, hg y hy]
    rfl
  transport x hx := by
    refine IsBigO.trans ?_ ((isBigO_refl ..).smul cheaper)
    refine (IsBigO.trans (box1.isBigO_comp _ _) (h.transport hx)).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    change _ = _ + fderiv ℝ (box1 ∘ S.dot A) y y
    rw [(box1.hasFDerivAt.comp y (h.da hy).hasFDerivAt).fderiv]
    rfl

end Test
end Linear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report
