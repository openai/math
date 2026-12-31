module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessAction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Floe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Segment construction and local differential inverse

[V] C1.3. Two ways to solve a divergence equation:

* `Leg.equation`: push the source along segments, producing both a stress
  and a residual; explicit kernel structure.
* `End.bears`: at a Killing witness, finish with a differential operator.

Uses: compact local stress solver (`Witness`); `RecipeRaw` for the closed
equation. `Floe` statements throughout give also continuity of the recipe.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open HasIntegral.Extensions
open scoped EO Est PD TensRing
set_option autoImplicit false
open scoped Accelerate

open Filter Topology _root_.MeasureTheory

/-!
## Unnormalized stress equation; integration helpers
-/

section
namespace First.Red.Bridge

abbrev IX := Fin 4
abbrev Pt := X 4
abbrev Ten := Mat 4
abbrev Conn := Pt → Arr3 4

/-- Divergence on contravariant densities, allowing an arbitrary connection. -/
def raw (C : Conn) (T : Pt → Ten) (x : Pt) : Pt :=
  fun i => (∑ j, pd j T x j i) + ∑ j, ∑ k, C x i j k * T x j k

/-- Admissible stress with prescribed force (at a point). -/
structure Bears (C : Conn) (T : Pt → Ten) (x f : Pt) : Prop where
  reg : CAt 1 T x
  sym : (T x).Symm
  raw_eq : raw C T x = f

namespace Bears

variable {C C' : Conn} {T T' : Pt → Ten} {x f f' : Pt}

theorem zero : Bears C (fun _ => 0) x 0 :=
  ⟨by est, fun _ _ => rfl, by funext i; simp [raw]⟩

theorem congr (h : Bears C T x f) (he : T' =ᶠ[𝓝 x] T) : Bears C T' x f := by
  refine ⟨h.reg.congr he, he.eq_of_nhds.symm ▸ h.sym, ?_⟩
  rw [← h.raw_eq]
  funext i
  simp only [raw, he.eq_of_nhds, pd_congr _ he]

theorem change (h : Bears C T x f) (he : T x = 0 ∨ C' x = C x) : Bears C' T x f := by
  refine ⟨h.reg, h.sym, ?_⟩
  rw [← h.raw_eq]
  funext i
  rcases he with he | he <;> simp [raw, he]

theorem add (h : Bears C T x f) (h' : Bears C T' x f') :
    Bears C (fun y => T y + T' y) x (f+f') := by
  refine ⟨h.reg.add h'.reg, fun i j => congrArg₂ (· + ·) (h.sym i j) (h'.sym i j), ?_⟩
  rw [← h.raw_eq, ← h'.raw_eq]
  funext i
  simp only [raw, pd_add _ h.reg.diff1 h'.reg.diff1, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
  abel

theorem smul (h : Bears C T x f) (c : ℝ) :
    Bears C (fun y => c • T y) x (c • f) := by
  have := h.reg
  refine ⟨by est, fun i j => congrArg (c * ·) (h.sym i j), ?_⟩
  rw [← h.raw_eq]
  funext i
  unfold raw
  pdiff
  simp [mul_add, Finset.mul_sum, mul_left_comm]

theorem sum {ι : Type} {s : Finset ι} {T : ι → Pt → Ten} {f : ι → Pt}
    (h : ∀ i ∈ s, Bears C (T i) x (f i)) :
    Bears C (fun y => ∑ i ∈ s, T i y) x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end Bears

section

variable {α E F ι : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.IntJet.b_val [Axes E ι] {n : ℕ∞} {f : E → α → F} {x : E}
    (h : IntJet n μ f x) :
    HasIntegral μ (f x) (∫ a, f x a ∂μ) :=
  ⟨h.int [] (by simp), rfl⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.IntJet.b_pd [Axes E ι] {f : E → α → F} {x : E}
    (h : IntJet 1 μ f x) (i : ι) :
    HasIntegral μ (fun a => pd i (fun y => f y a) x)
      (pd i (fun y => ∫ a, f y a ∂μ) x) :=
  ⟨h.int [i] (by simp), (h.pds [i] (by simp)).symm⟩

variable [CompleteSpace E] [CompleteSpace F]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral.b_fst {f : α → E × F} {x : E × F} (h : HasIntegral μ f x) :
    HasIntegral μ (fun a => (f a).1) x.1 :=
  h.clm (ContinuousLinearMap.fst ℝ E F)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral.b_snd {f : α → E × F} {x : E × F} (h : HasIntegral μ f x) :
    HasIntegral μ (fun a => (f a).2) x.2 :=
  h.clm (ContinuousLinearMap.snd ℝ E F)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral.b_eval [Fintype ι] {f : α → ι → E} {x : ι → E}
    (h : HasIntegral μ f x) (i : ι) :
    HasIntegral μ (fun a => f a i) (x i) :=
  h.clm (ContinuousLinearMap.proj i)

theorem integral_pi [Fintype ι] {f : α → ι → E} {x : ι → E}
    (h : ∀ i, HasIntegral μ (fun a => f a i) (x i)) :
    HasIntegral μ f x := by
  have hi : Integrable f μ := integrable_pi_iff.mpr fun i => (h i).int
  exact ⟨hi, funext fun i => (hi.hasIntegral.b_eval i).unique (h i)⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral.b_sym {T : α → Ten} {S : Ten}
    (h : HasIntegral μ T S) (hs : ∀ᵐ a ∂μ, (T a).Symm) :
    S.Symm :=
  fun i j => (((h.b_eval i).b_eval j).congr (hs.mono fun _ ha => ha i j)).unique
    ((h.b_eval j).b_eval i)

theorem integral_raw {C : Conn} {T : Pt → α → Ten} {x : Pt}
    (h : IntJet 1 μ T x) :
    HasIntegral μ (fun a => raw C (fun y => T y a) x) (raw C (fun y => ∫ a, T y a ∂μ) x) :=
  integral_pi fun i => .add (.sum fun j _ => ((h.b_pd j).b_eval j).b_eval i)
    (.sum fun j _ => .sum fun k _ => ((h.b_val.b_eval j).b_eval k).smul (C x i j k))

theorem Bears.integral {C : Conn} {T : Pt → α → Ten} {x : Pt} {f : α → Pt}
    (h : IntJet 1 μ T x)
    (h' : ∀ᵐ a ∂μ, Bears C (fun y => T y a) x (f a)) :
    Bears C (fun y => ∫ a, T y a ∂μ) x (∫ a, f a ∂μ) := by
  refine ⟨h.reg, h.b_val.b_sym (h'.mono fun _ ha => ha.sym), ?_⟩
  exact ((integral_raw (C := C) h).congr (h'.mono fun _ ha => ha.raw_eq)).eq.symm

end

theorem ftc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → F} (hf : ∀ t, CAt 1 f t) :
    HasIntegral (volume.restrict unitInterval) (pd () f) (f 1 - f 0) := by
  have hc : Continuous (pd () f) := continuous_iff_continuousAt.mpr fun t =>
    ((hf t).pd () (l := 0) (by simp)).continuousAt
  refine ⟨hc.continuousOn.integrableOn_compact isCompact_Icc, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hf t).diff1.hasDerivAt) (hc.intervalIntegrable _ _)

theorem off_support {α : Type} [Zero α] {f : Pt → α} {s : Set Pt} {x : Pt}
    (hs : IsCompact s) (hz : ∀ y, y ∉ s → f y = 0) (hx : x ∉ s) :
    f =ᶠ[𝓝 x] fun _ => 0 :=
  (hs.isClosed.isOpen_compl.eventually_mem hx).mono fun y => hz y

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Pt → F} {s : Set Pt}

theorem pd_ibp (i : IX) (hs : IsCompact s) (hf : ∀ x, CAt 1 f x)
    (hz : ∀ x, x ∉ s → f x = 0) : HasIntegral volume (pd i f) 0 := by
  have hj : IntJet 1 volume (fun x y => f (x+y)) 0 := by
    apply intJet_compact_support
      ((hs.prod (isCompact_closedBall 0 1)).image (continuous_fst.sub continuous_snd))
    · intro y _
      change CAt 1 (fun a : Pt × Pt => f (a.1+a.2)) _
      est
    · filter_upwards [Metric.closedBall_mem_nhds (0 : Pt) zero_lt_one] with x hx
      intro y hy
      have : x+y ∈ s := by_contra fun h => hy (hz _ h)
      exact ⟨(x+y, x), ⟨this, hx⟩, by simp⟩
  have hi := hj.b_pd i
  simp only [integral_add_left_eq_self, pd_const] at hi
  refine hi.congr (.of_forall fun y => ?_)
  unfold pd
  simp [fderiv_comp_add_right]

theorem pd_ibp' (i : IX) (hs : IsCompact s) (hf : ∀ x, CAt 1 f x)
    (hz : ∀ x, x ∉ s → f x = 0) :
    HasIntegral (volume.restrict s) (pd i f) 0 := by
  have h := pd_ibp i hs hf hz
  refine ⟨h.int.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h.eq]
  intro x hx
  rw [pd_congr i (off_support hs hz hx), pd_const]

end

end First.Red.Bridge
end

/-!
## Transport a force along a family of segments

A leg is a connection `C` and a velocity kernel `k(x,v)`. Given a direction
`p` (typically a basis vector) and scalar profile `f`, produce a stress of
divergence `f mass p - rem`. Here `mass` integrates `k` in velocity, and `rem`
is a smooth integral operator supported on segment endpoints. See `equation`.
The stress is an average of `f(y-tv)` against an amplitude, supported on the
segments; when `k` is even, the leading amplitude is odd.

Construction uses the transpose of Killing transport.
A prolonged state pair `(U,V)` propagates along each segment `y=x+tv`, linearly.
For fixed `v`, define a current (endpoint force and stress) from this state at `y`
and its derivatives at `y`. It satisfies an exact continuity equation (with
connection term). The current can also be written without derivatives of `f`
upon integration in `v`; that expression defines the kernels. `W=V/t` stays
regular up to `t=0`.

`Regular` lemmas: smooth convergence through the recipe.
`Current` namespace: continuity calculation and velocity integration by parts.
-/

section
namespace First.Red.Bridge

-- For specializing parametric convergence to the constant-family case.

private theorem slice {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {y : E} {n : ℕ∞}
    (h : Floe n (fun q => f q.2) ((0 : ℝ), y)) : CAt n f y :=
  h.reg.chain (f := fun y => ((0 : ℝ), y)) (by est)

structure Leg where
  C : Conn
  k : Pt × Pt → ℝ

namespace Leg

abbrev Pair := Pt × Ten

/-- `(t,x,v)` parameterizes points on the segments. -/
abbrev Params := ℝ × Pt × Pt

/-- Prolongation coupling. -/
def m (v : Pt) (V : Ten) (a : IX) : Ten :=
  fun i j => (v a * (V i j + V j i) + v i * (V a j - V j a) + v j * (V a i - V i a)) / 2

/-- First-order coupling for the current. -/
def L (v : Pt) (a : IX) : Ten →L[ℝ] Pair :=
  LinearMap.toContinuousLinearMap {
    toFun := fun V => (V a, m v V a)
    map_add' := by
      intro V W
      refine Prod.ext rfl ?_
      funext i j
      simp only [Prod.snd_add, Pi.add_apply, m]
      ring
    map_smul' := by
      intro c V
      refine Prod.ext rfl ?_
      funext i j
      simp only [Prod.smul_snd, Pi.smul_apply, m, smul_eq_mul, RingHom.id_apply]
      ring
  }

theorem L_eq (v : Pt) (a : IX) (V : Ten) :
    L v a V = (V a, m v V a) := rfl

def rhs (C : Conn) (y v : Pt) (P : Pair) : Pair :=
  (fun k => -∑ a, ∑ i, ∑ j, (L v a P.2).2 i j * pd a C y k i j,
   fun a k => -(v a * P.1 k + ∑ i, ∑ j, (L v a P.2).2 i j * C y k i j))

def op (C : Conn) (y v : Pt) : Pair →L[ℝ] Pair :=
  LinearMap.toContinuousLinearMap {
    toFun := rhs C y v
    map_add' := by
      intro P Q
      ext <;>
        simp only [rhs, Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply] <;> tens_ring
    map_smul' := by
      intro c P
      ext <;>
        simp only [rhs, Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply] <;> tens_ring
  }

/-- Segment state `(U,V)`; multiply by `f(x)` for a given force profile. -/
def path (l : Leg) (p : Pt) (z : Params) : Pair :=
  Ode.prop (fun t => op l.C (z.2.1 + t • z.2.2) z.2.2) 0 z.1 (l.k z.2 • p, 0)

/-- `V/t`, extended through zero. -/
def W (l : Leg) (p : Pt) (z : Params) : Ten :=
  ∫ s in unitInterval, pd () (fun t => (l.path p (t, z.2)).2) (s * z.1)

/-- Residual and stress kernels after velocity IBP. -/
def kern (l : Leg) (p : Pt) (z : Params) : Pair :=
  ((l.path p z).1, 0) - ∑ a, pd a (fun v => L v a (l.W p (z.1, z.2.1, v))) z.2.2

def amp (l : Leg) (p : Pt) (z : Params) : Ten := (l.kern p z).2

/-- Residual force kernel; arguments `(source,target)`. -/
def endpt (l : Leg) (p : Pt) (z : Pt × Pt) : Pt := (l.kern p (1, z.1, z.2-z.1)).1

def stress (l : Leg) (V : Set Pt) (p : Pt) (f : Pt → ℝ) (y : Pt) : Ten :=
  ∫ t in unitInterval, ∫ v in V, f (y - t • v) • l.amp p (t, y - t • v, v)

def rem (l : Leg) (K : Set Pt) (p : Pt) (f : Pt → ℝ) (y : Pt) : Pt :=
  ∫ x in K, f x • l.endpt p (x, y)

def mass (l : Leg) (V : Set Pt) (x : Pt) : ℝ :=
  ∫ v in V, l.k (x, v)

section Smooth

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {x : E} {n : ℕ∞}

theorem floe_clm {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ❄ (E → F →L[ℝ] G)}
    (h : ∀ v, Floe n (fun z => f z v) x) :
    Floe n f x := by
  let b := Module.finBasis ℝ F
  let S := fun i => ContinuousLinearMap.smulRightL ℝ F G ((b.coord i).toContinuousLinearMap)
  have eq : @f = (fun [Flake] z => ∑ i, S i (f z (b i))) := by
    ext j z v
    rw [sum_apply]
    change f z v = ∑ i, b.repr v i • f z (b i)
    simp_rw [← map_smul, ← map_sum, b.sum_repr]
  rw [eq]
  exact Floe.sum _ fun i _ => (h _).clm _

omit [Axes E ι] in
@[est 2000] theorem L_reg (a : IX) {v : E → Pt} {V : E → Ten}
    (hv : CAt n v x) (hV : CAt n V x) :
    CAt n (fun z => L (v z) a (V z)) x := by
  simp only [L_eq]
  unfold m
  est

@[est 2000] theorem L_floe (a : IX) {v : ❄ (E → Pt)} {V : ❄ (E → Ten)}
    (hv : Floe n v x) (hV : Floe n V x) :
    Floe n (fun z => L (v z) a (V z)) x :=
  (hv.prodMk hV).smooth (g := fun p : Pt × Ten => L p.1 a p.2) (by est)

variable [Fintype ι] {c : ❄ (E → Conn)}

theorem floe_op (hc : ∀ y, Floe (n+1) (fun z : E × Pt => c z.1 z.2) (x, y))
    (y v : Pt) :
    Floe n (fun z : E × Pt × Pt => op (c z.1) z.2.1 z.2.2) (x, y, v) := by
  refine floe_clm fun P => ?_
  change Floe n (fun z : E × Pt × Pt =>
    rhs (fun u => duo c z.1 u) z.2.1 z.2.2 P) _
  unfold rhs
  dsimp only
  est

structure Regular (n : ℕ∞) (l : ❄ (E → Leg)) (x : E) : Prop where
  C : ∀ y, Floe n (fun z : E × Pt => (l z.1).C z.2) (x, y)
  k : ∀ y, Floe n (fun z : E × Pt × Pt => (l z.1).k z.2) (x, y)

variable {l : ❄ (E → Leg)}

omit [Fintype ι] in
theorem Regular.lower {m : ℕ∞} (h : Regular n l x) (hm : m ≤ n) : Regular m l x :=
  ⟨fun y => (h.C y).lower hm, fun y => (h.k y).lower hm⟩

theorem Regular.path (h : Regular (n+1) l x) (p : Pt) (z : Params) :
    Floe n (fun q : E × Params => (l q.1).path p q.2) (x, z) := by
  let O : ❄ (E × Pt × Pt → Pair →L[ℝ] Pair) := fun q => op (l q.1).C q.2.1 q.2.2
  have ho (y v : Pt) : Floe n O (x, y, v) := floe_op (c := fun x => (l x).C) h.C y v
  let K : ❄ (E × Pt × Pt → ℝ) := fun q => (l q.1).k q.2
  have hk (y) : Floe (n+1) K (x, y) := h.k y
  change Floe n (fun q : E × Params =>
    Ode.prop (fun t => O (q.1, q.2.2.1 + t • q.2.2.2, q.2.2.2)) 0 q.2.1 (K (q.1, q.2.2) • p, 0)) _
  est

theorem Regular.W (h : Regular (n+2) l x) (p : Pt) (z : Params) :
    Floe n (fun q : E × Params => (l q.1).W p q.2) (x, z) := by
  change Floe n (fun q : E × Params =>
    ∫ s in unitInterval, pd () (fun t => (duo (fun x => (l x).path p) q.1 (t, q.2.2)).2) (s*q.2.1)) _
  est [Regular.path (n := n+1) (h.lower (by enat_omega)) p]
  exact isCompact_Icc

theorem Regular.kern (h : Regular (n+3) l x) (p : Pt) (z : Params) :
    Floe n (fun q : E × Params => (l q.1).kern p q.2) (x, z) := by
  change Floe n (fun q : E × Params =>
    ((duo (fun x => (l x).path p) q.1 q.2).1, (0 : Ten)) -
      ∑ a, pd a (fun v => L v a (duo (fun x => (l x).W p) q.1 (q.2.1, q.2.2.1, v))) q.2.2.2) _
  est [Regular.path (n := n+2) (h.lower (by enat_omega)) p,
    Regular.W (n := n+1) (h.lower (by enat_omega)) p]

theorem Regular.amp (h : Regular (n+3) l x) (p : Pt) (z : Params) :
    Floe n (fun q : E × Params => (l q.1).amp p q.2) (x, z) :=
  (h.kern p z).snd

theorem Regular.endpt (h : Regular (n+3) l x) (p : Pt) (z : Pt × Pt) :
    Floe n (fun q : E × (Pt × Pt) => (l q.1).endpt p q.2) (x, z) := by
  change Floe n (fun q : E × Pt × Pt =>
    (duo (fun x => (l x).kern p) q.1 (1, q.2.1, q.2.2 - q.2.1)).1) _
  est [h.kern p]

theorem Regular.stress (h : Regular (n+3) l x)
    {f : ❄ (E → Pt → ℝ)} (hf : ∀ y, Floe n (fun q : E × Pt => f q.1 q.2) (x, y))
    {V : Set Pt} (hV : IsCompact V) (p y : Pt) :
    Floe n (fun q : E × Pt => (l q.1).stress V p (f q.1) q.2) (x, y) := by
  change Floe n (fun q : E × Pt => ∫ t in unitInterval, ∫ v in V,
    duo f q.1 (q.2 - t • v) • duo (fun x => (l x).amp p) q.1 (t, q.2 - t • v, v)) _
  est [h.amp p]
  exact isCompact_Icc

theorem Regular.rem (h : Regular (n+3) l x)
    {f : ❄ (E → Pt → ℝ)} (hf : ∀ y, Floe n (fun q : E × Pt => f q.1 q.2) (x, y))
    {K : Set Pt} (hK : IsCompact K) (p y : Pt) :
    Floe n (fun q : E × Pt => (l q.1).rem K p (f q.1) q.2) (x, y) := by
  change Floe n (fun q : E × Pt => ∫ z in K,
    duo f q.1 z • duo (fun x => (l x).endpt p) q.1 (z, q.2)) _
  est [h.endpt p]

end Smooth

structure Good (n : ℕ∞) (l : Leg) : Prop where
  C : ∀ y, CAt n l.C y
  k : ∀ y, CAt n l.k y

theorem Regular.good {n : ℕ∞} {l : Leg} (h : Regular n (fun _ => l) (0 : ℝ)) :
    Good n l :=
  ⟨fun y => slice (h.C y), fun y => slice (h.k y)⟩

namespace Good

variable {n : ℕ∞} {l : Leg}

theorem lower (h : Good n l) {m : ℕ∞} (hm : m ≤ n) : Good m l :=
  ⟨fun y => (h.C y).lower hm, fun y => (h.k y).lower hm⟩

theorem regular (h : Good n l) : Regular n (fun _ => l) (0 : ℝ) :=
  ⟨fun y => .fixed ((h.C _).chain (f := Prod.snd) (by est)),
   fun y => .fixed ((h.k _).chain (f := Prod.snd) (by est))⟩

theorem path (h : Good (n+1) l) (p : Pt) (z : Params) :
    CAt n (l.path p) z :=
  slice (h.regular.path p z)

theorem W (h : Good (n+2) l) (p : Pt) (z : Params) :
    CAt n (l.W p) z :=
  slice (h.regular.W p z)

theorem kern (h : Good (n+3) l) (p : Pt) (z : Params) :
    CAt n (l.kern p) z :=
  slice (h.regular.kern p z)

theorem amp (h : Good (n+3) l) (p : Pt) (z : Params) :
    CAt n (l.amp p) z :=
  slice (h.regular.amp p z)

theorem endpt (h : Good (n+3) l) (p : Pt) (z : Pt × Pt) :
    CAt n (l.endpt p) z :=
  slice (h.regular.endpt p z)

theorem stress (h : Good (n+3) l) {f : Pt → ℝ} (hf : ∀ x, CAt n f x)
    {V : Set Pt} (hV : IsCompact V) (p y : Pt) : CAt n (l.stress V p f) y :=
  slice (h.regular.stress (f := fun _ => f) (fun _ => by est) hV p y)

/-- Endpoint smoothing. Push forward to the graph of `f` to differentiate
in y without needing derivatives of `f`. -/
theorem rem (h : Good (n+3) l) {f : Pt → ℝ} (hf : Continuous f)
    {K : Set Pt} (hK : IsCompact K) (p y : Pt) : CAt n (l.rem K p f) y := by
  let g (x : Pt) := (x, f x)
  let μ := (volume.restrict K).map g
  have cg : Continuous g := continuous_id.prodMk hf
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  have hμ : ∀ᵐ z ∂μ, z ∈ g '' K := by
    refine (ae_map_iff cg.measurable.aemeasurable (hK.image cg).measurableSet).mpr ?_
    exact (ae_restrict_mem hK.measurableSet).mono fun _ hx => ⟨_, hx, rfl⟩
  have hj (y : Pt) : IntJet n μ (fun y z => z.2 • l.endpt p (z.1, y)) y := by
    apply intJet_compact_measure (hK.image cg) hμ
    intro z _
    change CAt n (fun q : Pt × Pt × ℝ => q.2.2 • l.endpt p (q.2.1, q.1)) _
    est [h.endpt p]
  refine (hj y).reg.congr (Eventually.of_forall fun z => ?_)
  exact (integral_map cg.measurable.aemeasurable (hj z).b_val.int.1).symm

end Good

variable {l : Leg}

lemma path_zero (l : Leg) (p x v : Pt) :
    l.path p (0, x, v) = (l.k (x, v) • p, 0) := by simp [path]

lemma path_deriv (h : Good 1 l) (p x v : Pt) (t : ℝ) :
    HasDerivAt (fun t => l.path p (t, x, v)) (rhs l.C (x + t • v) v (l.path p (t, x, v))) t := by
  have hc : Ode.Coeff (fun t => op l.C (x + t • v) v) 0 t := by
    intro s _
    have := floe_op (n := 0) (c := fun _ => l.C) h.regular.C (x + s • v) v
    exact (this.reg.chain (f := fun t => ((0 : ℝ), x + t • v, v)) (by est))
  simpa only [map_zero, add_zero] using!
    hc.hasDerivAt.clm_apply (hasDerivAt_const t ((l.k (x, v) • p, 0) : Pair))

lemma W_mul (h : Good 2 l) (p x v : Pt) (t : ℝ) :
    t • l.W p (t, x, v) = (l.path p (t, x, v)).2 := by
  let f (t : ℝ) := (l.path p (t, x, v)).2
  have hf (t) : CAt 1 f t := by unfold f; est [h.path (n := 1) p]
  have h0 : f 0 = 0 := by simp [f, path_zero]
  have hi := ftc (f := fun s => f (s*t)) (by intro; est)
  simp only [one_mul, zero_mul, h0, sub_zero] at hi
  change t • ∫ s in unitInterval, pd () f (s*t) = f t
  rw [← integral_smul]
  refine (hi.congr (Eventually.of_forall fun s => ?_)).eq
  pdiff
  simp

lemma W_zero (h : Good 1 l) (p x v : Pt) (i j : IX) :
    l.W p (0, x, v) i j = -(v i * (l.k (x, v) * p j)) := by
  have h' : pd () (fun s => (l.path p (s, x, v)).2) 0 =
      (rhs l.C (x + (0 : ℝ) • v) v (l.path p (0, x, v))).2 :=
    HasDerivAt.deriv <|
      (ContinuousLinearMap.snd ℝ Pt Ten).hasFDerivAt.comp_hasDerivAt 0 (path_deriv h p x v 0)
  simp [W, unitInterval, h', path_zero, rhs]

lemma path_dead {x v : Pt} (h : l.k (x, v) = 0) (p : Pt) (s : ℝ) :
    l.path p (s, x, v) = 0 := by
  unfold path
  rw [h, zero_smul]
  exact map_zero _

lemma W_dead {x v : Pt} (h : l.k (x, v) = 0) (p : Pt) (t : ℝ) :
    l.W p (t, x, v) = 0 := by simp [W, path_dead h]

lemma kern_dead {x v : Pt} (hv : ∀ᶠ w in 𝓝 v, l.k (x, w) = 0) (p : Pt) (t : ℝ) :
    l.kern p (t, x, v) = 0 := by
  have hd (a : IX) : pd a (fun v => L v a (l.W p (t, x, v))) v = 0 := by
    refine (pd_congr _ ?_).trans (pd_const _ (0 : Pair))
    filter_upwards [hv] with w hw
    rw [W_dead hw, map_zero]
  simp only [kern, path_dead hv.self_of_nhds, hd, Finset.sum_const_zero, sub_zero]
  rfl

lemma amp_odd (h : Good 3 l) (p x : Pt) (hk : ∀ v, l.k (x, -v) = l.k (x, v)) (v : Pt) :
    l.amp p (0, x, -v) = -l.amp p (0, x, v) := by
  let F (a : IX) (w : Pt) := L w a (l.W p (0, x, w))
  have hf (a w) : CAt 1 (F a) w := by
    unfold F; est [h.W (n := 1) p]
  have he (a : IX) : (fun w => (F a (-w)).2) = fun w => (F a w).2 := by
    funext w i j
    simp only [F, L_eq, m, Pi.neg_apply, W_zero (h.lower (by norm_num)), hk]
    ring
  have d (a : IX) : (pd a (F a) (-v)).2 = -(pd a (F a) v).2 := by
    have eq := congrArg (fun f => pd a f v) (he a)
    pdiff at eq
    apply neg_eq_iff_eq_neg.mp
    simpa using eq
  have de (v) : l.amp p (0, x, v) = -(∑ a, (pd a (F a) v).2) := by simp [amp, kern, F, Prod.snd_sum]
  simp [de, d]

/-! ### Pointwise balance law -/

namespace Current

abbrev Y := ℝ × Pt

local notation "τ" => (Sum.inl ())
local notation "s_" => (Sum.inr)

/-- Linear first-order expression in the segment state `P=(U,V)`; spatial
derivatives here in the arrival variable (`y=x+tv`). -/
def current (v : Pt) (P : Y → Pair) (z : Y) : Pair :=
  ((P z).1, 0) - ∑ a, L v a (pd (s_ a) P z).2

structure Balance (C : Conn) (J : Y → Pair) (z : Y) : Prop where
  sym : (J z).2.Symm
  eqn (k : IX) :
    (pd τ J z).1 k + (∑ i, (pd (s_ i) J z).2 i k) +
      ∑ i, ∑ j, C z.2 k i j * (J z).2 i j = 0

theorem current_sym (v : Pt) (P : Y → Pair) (z : Y) :
    (current v P z).2.Symm := by
  intro i j
  simp only [current, Prod.snd_sum, Finset.sum_apply, L_eq, Prod.snd_sub,
    Pi.sub_apply, Pi.zero_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro _ _
  unfold m
  ring

variable {v : Pt} {P : Y → Pair} {C : Conn}

def Evol (C : Conn) (v : Pt) (P : Y → Pair) : Prop :=
  ∀ z, pd τ P z = rhs C z.2 v (P z) - ∑ i, v i • pd (s_ i) P z

-- Differentiate the V component of the ODE, thus computing the time
-- derivative of the current. Second derivatives cancel by design of m.

theorem evo_pd (h : Evol C v P) {z : Y} (hP : CAt 2 P z) (hC : CAt 1 C z.2)
    (a k : IX) :
    (pd τ (pd (s_ a) P) z).2 a k =
      -(v a * (pd (s_ a) P z).1 k + ∑ i, ∑ j,
        (m v (pd (s_ a) P z).2 a i j * C z.2 k i j +
         m v (P z).2 a i j * pd a C z.2 k i j)) -
      ∑ i, v i * (pd (s_ a) (pd (s_ i) P) z).2 a k := by
  have hd := congrArg (fun Q : Y → Pair => pd (s_ a) (fun y => (Q y).2 a k) z) (funext h)
  simp only [rhs, Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hd
  pdiff at hd
  rw [pd_comm _ _ hP]
  simpa [L_eq, ite_apply] using hd

theorem current_balance (h : Evol C v P) {z : Y} (hP : CAt 2 P z) (hC : CAt 1 C z.2) :
    Balance C (current v P) z := by
  refine ⟨current_sym _ _ _, fun k => ?_⟩
  unfold current
  pdiff
  rw [h z]
  simp only [rhs, L_eq, Prod.fst_sum, Prod.snd_sum, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, evo_pd h hP hC]
  unfold m
  have hc (i a b j : IX) : (pd (s_ i) (pd (s_ a) P) z).2 b j =
      (pd (s_ a) (pd (s_ i) P) z).2 b j := by rw [pd_comm _ _ hP]
  tens_ring [hc]

theorem int_balance {V : Set Pt} (hV : IsCompact V) {J : Y → Pt → Pair} {z : Y}
    (h : IntJet 1 (volume.restrict V) J z)
    (hb : ∀ v ∈ V, Balance C (fun z => J z v) z) :
    Balance C (fun z => ∫ v in V, J z v) z := by
  have hmem := ae_restrict_mem (μ := volume) hV.measurableSet
  refine ⟨h.b_val.b_snd.b_sym (hmem.mono fun _ hv => (hb _ hv).sym), fun k => ?_⟩
  refine HasIntegral.unique (.add (.add ((h.b_pd τ).b_fst.b_eval k)
    (.sum fun i _ => ((h.b_pd (s_ i)).b_snd.b_eval i).b_eval k))
    (.sum fun i _ => .sum fun j _ => ((h.b_val.b_snd.b_eval i).b_eval j).smul (C z.2 k i j))) ?_
  exact HasIntegral.zero.congr (hmem.mono fun _ hv => ((hb _ hv).eqn k).symm)

lemma spatial {P : Y → Pair} {t : ℝ} {x : Pt} (h : CAt 1 P (t, x)) (a : IX) :
    (pd (s_ a) P (t, x)).2 = pd a (fun y => (P (t, y)).2) x := by
  rw [pd_inr _ h.diff1]
  exact (pd_clm _ (ContinuousLinearMap.snd ℝ Pt Ten)
    (f := fun y => P (t, y)) (CAt.diff1 (by est))).symm

theorem bears {J : Y → Pair} (hr : ∀ z, CAt 1 J z) (h : ∀ z, Balance C J z)
    (x : Pt) :
    Bears C (fun y => ∫ t in unitInterval, (J (t, y)).2) x ((J (0, x)).1 - (J (1, x)).1) := by
  have hf := ftc (f := fun t => (J (t, x)).1) (by intro; est)
  rw [← neg_sub, ← hf.neg.eq]
  apply Bears.integral
  · apply intJet_compact isCompact_Icc
    intro t _
    change CAt 1 (fun z : Pt × ℝ => (J (z.2, z.1)).2) _
    est
  · refine Eventually.of_forall fun t => ⟨by est, (h (t, x)).sym, ?_⟩
    have hl : pd () (fun t => (J (t, x)).1) t = (pd τ J (t, x)).1 := by
      rw [pd_inl () (g := J) (hr _).diff1]
      exact pd_clm _ (ContinuousLinearMap.fst ℝ Pt Ten)
        (f := fun t => J (t, x)) (CAt.diff1 (by est))
    rw [hl]
    funext k
    simp only [raw, ← spatial (hr _), Pi.neg_apply]
    linarith only [(h (t, x)).eqn k]

/-- State with the force profile, in arrival variables. -/
def fly (l : Leg) (p : Pt) (f : Pt → ℝ) (v : Pt) (z : Y) : Pair :=
  f (z.2 - z.1 • v) • l.path p (z.1, z.2 - z.1 • v, v)

variable {f : Pt → ℝ}

lemma fly_reg (h : Good 3 l) (hf : ∀ x, CAt 2 f x) (p v : Pt) (z : Y) :
    CAt 2 (fly l p f v) z := by
  unfold fly
  est [h.path (n := 2) p]

lemma evol_fly (h : Good 3 l) (hf : ∀ x, CAt 2 f x) (p v : Pt) :
    Evol l.C v (fly l p f v) := by
  let P := fly l p f v
  have hp (z) : CAt 2 P z := fly_reg h hf p v z
  rintro ⟨t, y⟩
  let x := y - t • v
  have he : x + t • v = y := sub_add_cancel ..
  let d := pd () (fun t => P (t, x + t • v)) t
  have d₁ : d = rhs l.C y v (P (t, y)) := by
    have he' : (fun t => P (t, x + t • v)) = (fun t => f x • l.path p (t, x, v)) := by
      funext t; simp [P, fly]
    have hd := path_deriv (h.lower (by decide)) p x v t
    rw [he] at hd
    unfold d
    rw [he', pd_real]
    exact (hd.const_smul (f x)).deriv.trans (map_smul (op l.C y v) (f x) _).symm
  have d₂ : d = pd τ P (t, y) + ∑ i, v i • pd (s_ i) P (t, y) := by
    unfold d
    pdiff
    simp [Fintype.sum_sum_type, he]
  exact eq_sub_of_add_eq (d₂.symm.trans d₁)

lemma int_fly (h : Good 3 l) (hf : ∀ x, CAt 2 f x) (p : Pt)
    {V : Set Pt} (hV : IsCompact V) (z : Y) :
    IntJet 1 (volume.restrict V) (fun z v => current v (fly l p f v) z) z := by
  apply intJet_compact hV
  intro v _
  suffices Floe 1 (fun u : Y × Pt => current u.2 (fly l p f u.2) u.1) (z, v) from this.reg
  unfold current fly
  est [h.path (n := 2) p]

lemma shear {G : Pt × Pt → Pair} (hG : ∀ q, CAt 1 G q)
    (t : ℝ) (y v : Pt) (a : IX) :
    pd a (fun z => t • G (z - t • v, v)) y =
      pd a (fun w => G (y - t • v, w)) v - pd a (fun w => G (y - t • w, w)) v := by
  pdiff
  simp [Fintype.sum_sum_type]

/-- After velocity integration, shear transforms each spatial derivative in
the current into a velocity derivative that doesn't touch `f`. The cancellation
uses the factor t from `W_mul`. -/
lemma ibp_current (h : Good 3 l) (hf : ∀ x, CAt 2 f x)
    {V : Set Pt} (hV : IsCompact V) (hs : ∀ x v, v ∉ V → l.k (x, v) = 0)
    (p : Pt) (t : ℝ) (y : Pt) :
    HasIntegral (volume.restrict V) (fun v => f (y - t • v) • l.kern p (t, y - t • v, v))
      (∫ v in V, current v (fly l p f v) (t, y)) := by
  let G (a : IX) (q : Pt × Pt) := L q.2 a (l.W p (t, q.1, q.2))
  have hG (a) (q) : CAt 1 (G a) q := by
    unfold G
    est [h.W (n := 1) p]
  let H (a : IX) (q : Pt × Pt) := f q.1 • G a q
  have hH (a) (q) : CAt 1 (H a) q := by unfold H; est
  -- Integrate a velocity divergence at fixed arrival y.
  have hi (a : IX) :
      HasIntegral (volume.restrict V) (pd a (fun v => H a (y - t • v, v))) 0 := by
    refine pd_ibp' _ hV (by intro; est) fun v hv => ?_
    simp [H, G, W_dead (hs _ _ hv)]
  have hz := (int_fly h hf p hV (t, y)).b_val.sub (.sum (s := Finset.univ) fun a _ => hi a)
  rw [Finset.sum_const_zero, sub_zero] at hz
  refine hz.congr (Eventually.of_forall fun v => ?_)
  -- Its summands are precisely the difference between the spatial-derivative
  -- terms of the current and the velocity-derivative terms of the kernel,
  -- since the spatial derivatives fall on t • H.
  let P := fly l p f v
  have hP : CAt 1 P (t, y) := (fly_reg h hf p v (t, y)).lower (by decide)
  have he (a) :
      L v a (pd (s_ a) P (t, y)).2 =
        f (y - t • v) • pd a (fun w => G a (y - t • v, w)) v -
        pd a (fun w => H a (y - t • w, w)) v := by
    have ef : (fun z => t • H a (z - t • v, v)) = fun z => L v a (P (t, z)).2 := by
      funext z
      change t • f (z - t • v) • L v a (l.W p (t, z - t • v, v)) =
        L v a (f (z - t • v) • (l.path p (t, z - t • v, v)).2)
      rw [smul_comm, ← map_smul, W_mul (h.lower (by decide)), ← map_smul]
    have ed : pd a (fun z => L v a (P (t, z)).2) y = L v a (pd (s_ a) P (t, y)).2 := by
      rw [spatial hP]
      exact pd_clm _ (L v a)
        (f := fun z => (P (t, z)).2) (CAt.diff1 (by est))
    rw [← ed, ← ef, shear (hH a)]
    congr 1
    unfold H
    dsimp only
    pdiff
    rfl
  change current v P (t, y) - _ = f (y - t • v) • l.kern p (t, y - t • v, v)
  unfold current kern
  simp only [he, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum]
  rw [sub_sub, sub_add_cancel]
  exact congrArg₂ (· - ·) (Prod.ext rfl (smul_zero _).symm) rfl

lemma start_current (h : Good 3 l) (hf : ∀ x, CAt 2 f x) (p v y : Pt) :
    (current v (fly l p f v) (0, y)).1 = f y • l.k (y, v) • p := by
  let P := fly l p f v
  have he (x : Pt) : P (0, x) = (f x • l.k (x, v) • p, 0) := by
    simp [P, fly, path_zero, Prod.smul_mk]
  have hp : CAt 1 P (0, y) := (fly_reg h hf p v (0, y)).lower (by decide)
  have hd (a : IX) : (pd (s_ a) P (0, y)).2 = 0 := by
    rw [spatial hp]
    simp [he]
  change (current v P (0, y)).1 = _
  simp [current, he, hd]

end Current

open Current

/-- One-leg divergence identity. -/
theorem equation (h : Good 3 l)
    {V : Set Pt} (hV : IsCompact V) (hs : ∀ x v, v ∉ V → l.k (x, v) = 0)
    {K : Set Pt} {f : Pt → ℝ} (hf : ∀ x, CAt 2 f x) (hz : ∀ x, x ∉ K → f x = 0)
    (p y : Pt) :
    Bears l.C (l.stress V p f) y (f y • l.mass V y • p - l.rem K p f y) := by
  let J (z : Y) := ∫ v in V, current v (fly l p f v) z
  have hb (z) : Balance l.C J z := by
    exact int_balance hV (int_fly h hf p hV z) fun v _ =>
      current_balance (evol_fly h hf p v) (fly_reg h hf p v z) ((h.C _).lower (by decide))
  have h0 : (J (0, y)).1 = f y • l.mass V y • p := by
    unfold J
    rw [← (int_fly h hf p hV (0, y)).b_val.b_fst.eq]
    simp only [start_current h hf, integral_smul, integral_smul_const, mass]
  have h1 : (J (1, y)).1 = l.rem K p f y := by
    unfold J
    rw [← (ibp_current h hf hV hs p 1 y).b_fst.eq]
    simp only [one_smul, Prod.smul_fst]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [rem, setIntegral_eq_integral_of_forall_compl_eq_zero]
      · rw [← integral_sub_left_eq_self _ volume y]
        simp [endpt]
      · intro x hx; simp [hz x hx]
    · intro v hv
      simp [kern_dead (off_support hV (f := fun w => l.k (y-v, w)) (hs (y-v)) hv)]
  have he : l.stress V p f = fun x => ∫ t in unitInterval, (J (t, x)).2 := by
    funext x
    exact setIntegral_congr_fun measurableSet_Icc fun t _ =>
      (ibp_current h hf hV hs p t x).b_snd.eq
  rw [← h0, ← h1, he]
  exact bears (fun z => (int_fly h hf p hV z).reg) hb y

def Active (l : Leg) (x v : Pt) : Prop :=
  v ∈ tsupport (fun w => l.k (x, w))

theorem amp_active {p x v : Pt} {t : ℝ} (h : l.amp p (t, x, v) ≠ 0) : l.Active x v := by
  by_contra hn
  exact h (congrArg Prod.snd (kern_dead (notMem_tsupport_iff_eventuallyEq.mp hn) p t))

theorem endpt_active {p x y : Pt} (h : l.endpt p (x, y) ≠ 0) : l.Active x (y-x) := by
  by_contra hn
  exact h (congrArg Prod.fst (kern_dead (notMem_tsupport_iff_eventuallyEq.mp hn) p 1))

end Leg

theorem int_ne {α F : Type} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set α} (hs : MeasurableSet s) {f : α → F} {μ : Measure α}
    (h : (∫ x in s, f x ∂μ) ≠ 0) : ∃ x ∈ s, f x ≠ 0 := by
  by_contra! hn
  exact h ((setIntegral_congr_fun hs hn).trans (integral_zero _ _))

theorem unsmul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {x : F} (h : t • x ≠ 0) : t ≠ 0 ∧ x ≠ 0 :=
  ⟨fun e => h (by simp [e]), fun e => h (by simp [e])⟩

namespace Leg

variable {l : Leg} {V K : Set Pt} {p y : Pt} {f : Pt → ℝ}

theorem stress_active (hV : IsCompact V) (h : l.stress V p f y ≠ 0) :
    ∃ x v, f x ≠ 0 ∧ l.Active x v ∧ ∃ t ∈ unitInterval, x + t • v = y := by
  unfold stress at h
  obtain ⟨t, ht, h⟩ := int_ne measurableSet_Icc h
  obtain ⟨v, _, hv⟩ := int_ne hV.measurableSet h
  exact ⟨_, v, (unsmul hv).1, amp_active (unsmul hv).2, t, ht, by simp⟩

theorem rem_active (hK : IsCompact K) (h : l.rem K p f y ≠ 0) :
    ∃ x, f x ≠ 0 ∧ l.Active x (y-x) := by
  unfold rem at h
  obtain ⟨x, _, hx⟩ := int_ne hK.measurableSet h
  exact ⟨x, (unsmul hx).1, endpt_active (unsmul hx).2⟩

end Leg

end First.Red.Bridge
end

/-!
## The differential inverse at witness endpoints

The transpose equation to `Bears` is recovery from Lie variation; see
`lie_ibp`. By `linWit_lie`, Lie variation of the metric determines that
of curvature scalars. Full Jacobian rank (`spark > 0`) thus gives a
recovery operator; we use the Gram inverse with a smooth cutoff. In
`End`:

* `charges`: local recovery testing against `f` known to be supported
  where the cutoff is identically 1 (only need it to take value 1).
  `ink` is the coefficient on each component of the jet of `lie v g`.
* `bill`: integrate this identity by parts (`shuffle`). `finish` is
  the resulting tensor to contract with `lie v g`.
* `bears`: then `finish` solves the divergence equation, testing against
  arbitrary smooth `v`.
-/

section
namespace First.Red.Bridge

theorem integral_eq {a b : Pt → ℝ}
    (h : HasIntegral volume (fun x => a x - b x) 0) :
    (∫ x, a x) = ∫ x, b x := by
  by_cases hb : Integrable b
  · simpa using (h.add hb.hasIntegral).eq
  · have ha : ¬Integrable a := fun ha => hb (by simpa using ha.sub' h.int)
    rw [integral_undef ha, integral_undef hb]

theorem lie_ibp {K : Set Pt} (hK : IsCompact K)
    {g T : Pt → Ten} {v : Pt → Pt}
    (hg : ∀ x ∈ K, MetricAt 1 g x)
    (hv : ∀ x ∈ K, CAt 1 v x)
    (hT : ∀ x, CAt 1 T x)
    (hs : ∀ x, (T x).Symm)
    (hz : ∀ x, x ∉ K → T x = 0) :
    (∫ x, ∑ i, ∑ j, lie v g x i j * T x i j) =
    ∫ x, -2 * (v x ⬝ᵥ (g x).mv (raw (christ g) T x)) := by
  let u (i : IX) (x : Pt) := ∑ j, ∑ k, 2 * v x k * g x k j * T x i j
  have hu (i) (x) (hx : x ∉ K) : u i x = 0 := by simp [u, hz x hx]
  have hr (i x) : CAt 1 (u i) x := by
    by_cases hx : x ∈ K
    · have := (hg x hx).reg
      specialize hv x hx
      unfold u
      est
    · exact CAt.congr (by est) (off_support hK (hu i) hx)
  refine integral_eq (((HasIntegral.sum (s := Finset.univ)
    (fun i _ => pd_ibp i hK (hr i) (hu i))).trans (by simp)).congr (.of_forall fun x => ?_))
  by_cases hx : x ∈ K
  · specialize hg x hx
    have := hg.reg
    specialize hv x hx
    simp only [lie_nablaV hg, nablaV, dotProduct, Mat.mv, raw, u]
    pdiff
    simp only [pd_metric hg]
    tens_ring [hg.isMetric.symm, christ_symm hg, hs x]
  · have hb : Bears (christ g) T x 0 := .congr .zero (off_support hK hz hx)
    simp [pd_congr _ (off_support hK (hu _) hx), hz x hx, hb.raw_eq]

namespace End

abbrev Digit := TapeIdx IX 10

def marker (b : Bool) (g : Pt → Ten) (x : Pt) : Mat 5 4 :=
  (witJac_jet b).lift (tape 11 g x)

def gram (A : Mat 5 4) : Ten := A.tp.mm A

def spark (b : Bool) (g : Pt → Ten) (x : Pt) : ℝ :=
  (gram (marker b g x)).det ^ 2

def left (A : Mat 5 4) (δ : ℝ) : Mat 4 5 :=
  Real.smoothTransition (2 * ((gram A).det^2 / δ) - 1) • (gram A).inv.mm A.tp

section

variable (b : Bool) (g : Pt → Ten) (δ : ℝ) (f : Pt → Pt)

def slot (i j : IX) (w : Digit) : Tape IX Ten 10 :=
  Pi.single w (Pi.single i (Pi.single j 1))

def ink (i j : IX) (w : Digit) (x : Pt) : ℝ :=
  -2 * ((left (marker b g x) δ).mv
    (witCoeff b (tape 10 g x) (slot i j w)) ⬝ᵥ (g x).mv (f x))

def sheet (x : Pt) : Ten :=
  fun i j => ∑ w : Digit, (-1) ^ w.val.length *
    pds w.val.reverse (ink b g δ f i j w) x

def finish (x : Pt) : Ten :=
  fun i j => (sheet b g δ f x i j + sheet b g δ f x j i) / 2

end

variable {n : ℕ∞}

theorem gram_ne {A : Mat 5 4} (h : Function.Injective A.mv) : (gram A).det ≠ 0 := by
  apply Mat.det_ne_of_ker
  intro x hx
  apply h
  rw [Mat.mv_zero, ← dotProduct_self_eq_zero, ← Mat.dot_tp_mv, ← Mat.mm_mv]
  rw [← gram, hx, dotProduct_zero]

theorem left_reg {p : Mat 5 4 × ℝ} (hp : 0 < p.2) :
    CAt n (fun q : Mat 5 4 × ℝ => left q.1 q.2) p := by
  let a := fun q : Mat 5 4 × ℝ => 2 * ((gram q.1).det^2 / q.2) - 1
  have ha : CAt n a p := by
    unfold a gram
    est
    exact hp.ne'
  by_cases h : (gram p.1).det = 0
  · have hao : a p < 0 := by simp [a, h]
    refine CAt.congr (f := fun _ => 0) (by est) ?_
    filter_upwards [ha.continuousAt.eventually (gt_mem_nhds hao)] with q hq
    unfold left
    rw [Real.smoothTransition.zero_of_nonpos hq.le, zero_smul]
  · unfold left
    apply ContDiffAt.fun_smul
    · exact (Real.smoothTransition.contDiff.contDiffAt.comp p ha)
    · unfold gram
      change CAt n _ _
      est
      exact h

section Floe

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    (b : Bool) {g : ❄ (E → Pt → Ten)} {δ : ❄ (E → ℝ)} {f : ❄ (E → Pt → Pt)}
    {p : E × Pt}

theorem floe_tape {k : ℕ}
    (hg : Floe (n+k) (fun q : E × Pt => g q.1 q.2) p) :
    Floe n (fun q : E × Pt => tape k (g q.1) q.2) p := by
  refine .pi fun w => .right_pds w.val (hg.lower ?_)
  have := w.property
  enat_omega

theorem floe_marker (hg : Floe (n+11) (fun q : E × Pt => g q.1 q.2) p)
    (hne : (@g noon p.1 p.2).det ≠ 0) :
    Floe n (fun q : E × Pt => marker b (g q.1) q.2) p := by
  exact (floe_tape (k := 11) (g := g) (n := n) hg).smooth
    (((witJac_jet b).reg (by exact hne)).lower le_top)

theorem floe_spark (hg : Floe (n+11) (fun q : E × Pt => g q.1 q.2) p)
    (hne : (@g noon p.1 p.2).det ≠ 0) :
    Floe n (fun q : E × Pt => spark b (g q.1) q.2) p :=
  (floe_marker b hg hne).smooth (g := fun A => (gram A).det ^ 2)
    (by unfold gram; est)

theorem floe_ink
    (hg : Floe (n+11) (fun q : E × Pt => g q.1 q.2) p)
    (hne : (@g noon p.1 p.2).det ≠ 0)
    (hf : Floe n (fun q : E × Pt => f q.1 q.2) p)
    (hd : Floe n (fun q : E × Pt => δ q.1) p)
    (hd' : 0 < @δ noon p.1) (i j w) :
    Floe n (fun q : E × Pt => ink b (g q.1) (δ q.1) (f q.1) i j w q.2) p := by
  have ht := floe_tape (k := 10) (g := g) (n := n) (hg.lower (by enat_omega))
  have hc := ht.smooth ((witCoeff_cAt b (by exact hne)).lower le_top)
  have hl := ((floe_marker b hg hne).prodMk hd).smooth (left_reg (by exact hd'))
  unfold ink dotProduct Mat.mv
  est

theorem floe_finish
    (hg : Floe (n+21) (fun q : E × Pt => g q.1 q.2) p)
    (hne : (@g noon p.1 p.2).det ≠ 0)
    (hf : Floe (n+10) (fun q : E × Pt => f q.1 q.2) p)
    (hd : Floe (n+10) (fun q : E × Pt => δ q.1) p)
    (hd' : 0 < @δ noon p.1) :
    Floe n (fun q : E × Pt => finish b (g q.1) (δ q.1) (f q.1) q.2) p := by
  have hs : Floe n (fun q : E × Pt => sheet b (g q.1) (δ q.1) (f q.1) q.2) p := by
    refine .pi fun i => .pi fun j => .sum _ fun w _ => .mul (by est) ?_
    have hi := floe_ink b (hg.lower (by enat_omega)) hne hf hd hd' i j w
    have := w.property
    exact Floe.right_pds (n := n) w.val.reverse (hi.lower (by rw [List.length_reverse]; enat_omega))
  unfold finish
  simp only [div_eq_mul_inv]
  est

end Floe

section

variable {b : Bool} {g : Pt → Ten} {δ : ℝ} {f : Pt → Pt} {x : Pt}

theorem spark_pos (hg : MetricAt 11 g x) (hw : HasWit b g x) :
    0 < spark b g x := by
  unfold spark marker
  rw [(witJac_jet b).lift_tape hg.reg hg.det]
  exact sq_pos_of_ne_zero (gram_ne hw.mv_injective)

theorem spark_congr (b : Bool) {g' : Pt → Ten} (he : g =ᶠ[𝓝 x] g') :
    spark b g x = spark b g' x := by
  unfold spark marker tape
  simp_rw [pds_congr _ he]

theorem finish_zero (b : Bool) (g : Pt → Ten) (δ : ℝ)
    (hz : f =ᶠ[𝓝 x] fun _ => 0) :
    finish b g δ f x = 0 := by
  have he (i j w) : ink b g δ f i j w =ᶠ[𝓝 x] fun _ => 0 :=
    hz.mono fun y hy => by simp [ink, show f y = 0 from hy]
  funext i j
  simp [finish, sheet, pds_congr _ (he _ _ _), pds_zero]

theorem spark_reg (b : Bool) (hg : MetricAt (n+11) g x) :
    CAt n (spark b g) x := by
  have := hg.reg
  exact slice (floe_spark (g := fun _ => g) (p := (0, x)) b (by est) hg.det)

theorem ink_reg (b : Bool) (hg : MetricAt (n+11) g x)
    (hf : CAt n f x) (hd : 0 < δ) (i j w) :
    CAt n (ink b g δ f i j w) x := by
  have := hg.reg
  exact slice (floe_ink (g := fun _ => g) (δ := fun _ => δ) (f := fun _ => f)
    (p := (0, x)) b (by est) hg.det (by est) (by est) hd _ _ _)

theorem finish_reg (b : Bool) (hg : MetricAt (n+21) g x)
    (hf : CAt (n+10) f x) (hd : 0 < δ) :
    CAt n (finish b g δ f) x := by
  have := hg.reg
  exact slice (floe_finish (g := fun _ => g) (δ := fun _ => δ) (f := fun _ => f)
    (p := (0, x)) b (by est) hg.det (by est) (by est) hd)

theorem left_mv {A : Mat 5 4} (hd : 0 < δ) (ha : δ ≤ (gram A).det ^ 2)
    (x : Pt) : (left A δ).mv (A.mv x) = x := by
  have h := (one_le_div hd).mpr ha
  have hn : (gram A).det ≠ 0 := by
    intro he
    rw [he, sq, zero_mul] at ha
    exact hd.not_ge ha
  unfold left
  rw [Real.smoothTransition.one_of_one_le (by linarith only [h]),
    one_smul, Mat.mm_mv, ← Mat.mm_mv A.tp]
  exact Mat.inv_mv_mv hn x

theorem expand (T : Tape IX Ten 10) :
    ∑ i, ∑ j, ∑ w, T w i j • slot i j w = T := by
  funext w i j
  simp [slot, Pi.single_apply, apply_ite, ite_apply]

theorem charges (hg : MetricAt 11 g x)
    {v : Pt → Pt} (hv : CAt 12 v x)
    (hd : 0 < δ) (hw : f x ≠ 0 → δ ≤ spark b g x) :
    ∑ i, ∑ j, ∑ w : Digit, pds w.val (lie v g) x i j * ink b g δ f i j w x =
    -2 * (v x ⬝ᵥ (g x).mv (f x)) := by
  by_cases hz : f x = 0
  · simp [ink, hz]
  let L : Tape IX Ten 10 →ₗ[ℝ] ℝ :=
    { toFun := fun T => -2 * ((left (marker b g x) δ).mv
        (witCoeff b (tape 10 g x) T) ⬝ᵥ (g x).mv (f x))
      map_add' := by simp [Mat.mv_add, add_dotProduct, mul_add]
      map_smul' := by simp [smul_dotProduct, mul_left_comm] }
  trans L (tape 10 (lie v g) x)
  · rw [← expand (tape 10 (lie v g) x)]
    simp only [map_sum, map_smul]
    rfl
  · have hl : CAt 10 (lie v g) x := lie_reg (hv.lower (by decide)) hg.reg
    have he : marker b g x = witJac b g x :=
      (witJac_jet b).lift_tape hg.reg hg.det
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← linWit_coeff b (hg.reg.lower (by decide)) hg.det hl,
      linWit_lie b hg hv, ← he, left_mv hd (hw hz)]

theorem shuffle (i j : IX) (w : List IX)
    {K : Set Pt} (hK : IsCompact K)
    {u : Pt → Ten} {a : Pt → ℝ}
    (hu : ∀ x, CAt w.length u x) (ha : ∀ x, CAt w.length a x)
    (hz : ∀ x, x ∉ K → a x = 0) :
    HasIntegral volume (fun x =>
      u x i j * ((-1)^w.length * pds w.reverse a x) - pds w u x i j * a x) 0 := by
  induction w generalizing a with
  | nil => simpa using HasIntegral.zero
  | cons k w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu ha
    have h1 : (1 : ℕ∞) ≤ w.length + 1 := by enat_omega
    have hz' (x) (hx : x ∉ K) : pd k a x = 0 := by
      rw [pd_congr k (off_support hK hz hx), pd_const]
    specialize ih (fun x => (hu x).lower (by enat_omega)) (fun x => (ha x).pd k le_rfl) hz'
    have hp (x) : CAt 1 (pds w u) x := (hu x).pds w (by enat_omega)
    have hs := pd_ibp k hK (f := fun x => pds w u x i j * a x)
      (by intro x; est) (by intro x hx; simp [hz x hx])
    refine (((ih.add hs).neg).trans (by simp)).congr (.of_forall fun x => ?_)
    rw [List.reverse_cons, pds_append]
    pdiff
    simp only [List.length_cons, pow_succ, pds_cons, pds_nil]
    ring

variable {K : Set Pt} (hK : IsCompact K)
    (hg : ∀ x, MetricAt 22 g x)
    (hf : ∀ x, CAt 11 f x)
    (hz : ∀ x, x ∉ K → f x = 0)
    (hd : 0 < δ) (hw : ∀ x, f x ≠ 0 → δ ≤ spark b g x)
include hK hg hf hz hd hw

theorem bill {v : Pt → Pt} (hv : ∀ x, CAt 12 v x) :
    (∫ x, ∑ i, ∑ j, lie v g x i j * finish b g δ f x i j) =
    ∫ x, -2 * (v x ⬝ᵥ (g x).mv (f x)) := by
  have hp (i j) (w : Digit) :=
    shuffle i j w.val hK (u := lie v g)
      (fun x => (lie_reg (k := 11) (hv x) ((hg x).reg.lower (by decide))).lower
        (by have := w.property; enat_omega))
      (fun x => (ink_reg b (hg x) (hf x) hd i j w).lower (by have := w.property; enat_omega))
      (fun x hx => by simp [ink, hz x hx])
  refine integral_eq (((HasIntegral.sum (s := Finset.univ) fun i _ =>
    HasIntegral.sum (s := Finset.univ) fun j _ =>
      HasIntegral.sum (s := Finset.univ) fun w _ => hp i j w).trans (by simp)).congr
        (.of_forall fun x => ?_))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum,
    charges ((hg x).lower (by decide)) (hv x) hd (hw x)]
  congr 1
  change ∑ i, ∑ j, lie v g x i j * sheet b g δ f x i j = _
  unfold finish
  tens_ring [lie_symm v (hg x).symm]

theorem bears (x : Pt) : Bears (christ g) (finish b g δ f) x (f x) := by
  let T := finish b g δ f
  have hr (x) : CAt 1 T x := finish_reg b (hg x) (hf x) hd
  have hs (x) : (T x).Symm := fun i j => by simp [T, finish, add_comm]
  have ho (x) (hx : x ∉ K) : T x = 0 :=
    finish_zero _ _ _ (off_support hK hz hx)
  refine ⟨hr x, hs x, Mat.mv_injective (hg x).det ?_⟩
  funext i
  have h1 : Continuous (fun y => (g y).mv (raw (christ g) T y) i) := by
    refine continuous_iff_continuousAt.mpr fun y => (?_ : CAt 0 _ y).continuousAt
    have := (hg y).reg
    unfold raw
    est
    exact (hg y).det
  have h2 : Continuous (fun y => (g y).mv (f y) i) := by
    refine continuous_iff_continuousAt.mpr fun y => (?_ : CAt 0 _ y).continuousAt
    have := (hg y).reg
    est
  refine congrFun ((h1.ae_eq_iff_eq volume h2).mp
    (ae_eq_of_integral_contDiff_smul_eq h1.locallyIntegrable h2.locallyIntegrable ?_)) x
  intro φ hφ _
  let v := fun x => φ x • (Pi.single i (1 : ℝ) : Pt)
  have hv (x) : CAt 12 v x := by
    have : CAt ⊤ φ x := hφ.contDiffAt
    unfold v
    est
  have hb := (lie_ibp hK (fun x _ => (hg x).lower (by decide))
      (fun x _ => (hv x).lower (by decide)) hr hs ho).symm.trans
      (bill hK hg hf hz hd hw hv)
  rw [integral_const_mul, integral_const_mul] at hb
  simpa [v, smul_dotProduct] using mul_left_cancel₀ (by norm_num) hb

end

end End

end First.Red.Bridge
end

/-!
## Localization helpers
-/

namespace First.Red.Bridge

open Metric
variable {n : ℕ∞} {a x : Pt}

theorem exists_bump {s : Set Pt} (h : s ∈ 𝓝 a) :
    ∃ b : ContDiffBump a, closedBall a b.rOut ⊆ s := by
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp h
  exact ⟨⟨r/2, r, by linarith, by linarith⟩, hb⟩

section

variable (b : ContDiffBump a)

/-- Smooth extension device for germs on the outer ball. -/
def tuck (b : ContDiffBump a) (x : Pt) : Pt := a + b x • (x - a)

theorem tuck_mem (x) : tuck b x ∈ closedBall a b.rOut := by
  by_cases h : b.rOut ≤ dist x a
  · simpa [tuck, b.zero_of_le_dist h] using b.rOut_pos.le
  · unfold tuck
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg b.nonneg, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg b.le_one).trans (le_of_not_ge h)

theorem tuck_eq (hx : x ∈ closedBall a b.rIn) : tuck b x = x := by
  simp [tuck, b.one_of_mem_closedBall hx]

@[est] theorem tuck_reg : CAt n (tuck b) x := by
  have : CAt n b x := b.contDiffAt
  unfold tuck
  est

theorem tuck_metric {g : Pt → Ten} (hg : ∀ y ∈ closedBall a b.rOut, MetricAt n g y) :
    MetricAt n (fun y => g (tuck b y)) x := by
  exact .of_ev ((hg _ (tuck_mem b x)).reg.comp x (tuck_reg b))
    (.of_forall fun y => (hg _ (tuck_mem b y)).isMetric)

end

end First.Red.Bridge

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
