module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Tools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Symbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A half-box IBVP: Picard contracts

This analytic component of the sweep solves a coupled quasilinear
system (smooth, small-source regime) including energy-conserving
boundary conditions on a strip and nonlocal, current-time,
zeroth-order couplings. Used to build the nonlinear correction in
a patch parametrix.

* `Input`: linear half-box system for the spin variables.
* `Picard`: small residual correction.

## Geometry

`box T` has time radius T, a normal interval `0 ≤ z ≤ 1/2`, and two
further directions with coordinates in `[-1/2, 1/2]`. The walls are
the two ends in z. We impose reflection on both. The solver is designed
for charts near the first wall or in the interior; in particular the second
wall is artificial.

There needn't be boundary conditions at edges in the last two directions:
there, the principal coefficients in these directions are zero. Internally
one can still periodize in these directions.

## Through conventions

Fields are extended across all faces. We use `Nice T u` to say all-order
`ContDiffAt` at box points; PDEs are required on the box. For the final
output we can arrange smoothness on an actual neighborhood as well.

## Nonstandard convention

The small-source result is an asymptotic statement. Coefficients bounded
through a given finite order and source term of order σ there (positive
infinitesimal); output of order σ through a lower order. All data smooth,
and no estimates needed above the given order. Further discussion below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Half

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions Ultra.Extensions
open _root_.Filter _root_.Set Ultra CEFE
open scoped _root_.ContDiff Topology
open scoped FastInstances FastInstances.Normed

/- Instance shortcuts for CLM `map_` lemmas. -/

namespace FastCLM

variable (E F : Type*) [TopologicalSpace E] [TopologicalSpace F]
    [AddCommMonoid E] [AddCommMonoid F] [Module ℝ E] [Module ℝ F]

scoped instance (priority := 1001) : ZeroHomClass (E →L[ℝ] F) E F := inferInstance
scoped instance (priority := 1001) : AddHomClass (E →L[ℝ] F) E F := inferInstance
scoped instance (priority := 1001) : AddMonoidHomClass (E →L[ℝ] F) E F := inferInstance
scoped instance (priority := 1001) : MulActionHomClass (E →L[ℝ] F) ℝ E F := inferInstance

end FastCLM
open scoped FastCLM

/-! ## Box -/

def low (T : ℝ) : V 4 := row4 (-T) 0 (-(1/2)) (-(1/2))
def high (T : ℝ) : V 4 := row4 T (1/2) (1/2) (1/2)
def box (T : ℝ) : Set (V 4) := Icc (low T) (high T)

/-- At a wall (box membership separate). -/
def Wall (p : V 4) : Prop := p 1 = 0 ∨ p 1 = 1/2

/-- At an edge (box membership separate). -/
def Edge (T : ℝ) (p : V 4) : Prop :=
  |p 0| = T ∨ |p 2| = 1/2 ∨ |p 3| = 1/2

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Nice (T : ℝ) (u : V 4 → E) : Prop :=
  ∀ p ∈ box T, ContDiffAt ℝ ∞ u p

structure Vanishes (T : ℝ) (u : V 4 → E) : Prop where
  nice : Nice T u
  bottom : ∀ p ∈ box T, p 0 = 0 → FlatAt u p

def Tiny (T : ℝ) (u : Hy (V 4 → E)) : Prop :=
  ∀ p : Hy (V 4), Ev (p ∈ box T) → ‖u p‖ ≺ 1

def Bdd (T : ℝ) (u : Hy (V 4 → E)) : Prop :=
  ∀ p : Hy (V 4), Ev (p ∈ box T) → ‖u p‖ ≲ 1
end

/-! ## Linear -/

abbrev EndS := Spin →L[ℝ] Spin
abbrev Coeff := Fin 4 → EndS

def Sym (R : EndS) : Prop :=
  ∀ u v, Symbol.pairSpin (R u) v = Symbol.pairSpin u (R v)

structure Mirror (R : EndS) : Prop where
  sym : Sym R
  sq : R * R = 1

def Pos (R : EndS) : Prop :=
  ∀ ⦃v⦄, v ≠ 0 → 0 < Symbol.pairSpin v (R v)

/-- Open positive time / non-characteristic wall condition. -/
structure Good (a : Coeff) : Prop where
  pos : Pos (a 0)
  inj : Function.Injective (a 1)

def Safe (a : Hy Coeff) : Prop := ∃ a₀, Good a₀ ∧ Near (𝓝 a₀) a

structure Frozen (a : Coeff) : Prop where
  first : a 0 = 1
  two : a 2 = 0
  three : a 3 = 0

def Anti (R : EndS) (a : Coeff) : Prop :=
  R * a 1 = -(a 1 * R)

/-- Structure for energy estimates (cellwise positivity/invertibility
is requested separately, with robustness for asymptotic versions). -/
structure Principal (T : ℝ) (R : EndS) (A : V 4 → Coeff) : Prop where
  mirror : Mirror R
  nice : Nice T A
  sym : ∀ p ∈ box T, ∀ i, Sym (A p i)
  wall : ∀ p ∈ box T, Wall p → Anti R (A p)
  edge : ∀ p ∈ box T, Edge T p → Frozen (A p)

/-- Additional requirements for linear solvability. -/
structure Input (T : ℝ) (R : EndS) (A : V 4 → Coeff) (f : V 4 → Spin) : Prop
    extends Principal T R A where
  good : ∀ p ∈ box T, Good (A p)
  vanishes : Vanishes T f
  const : ∃ a, ∀ p ∈ box T, Edge T p →
    ∀ᶠ q in 𝓝 p, A q = a ∧ f q = 0

def action (A : V 4 → Coeff) (u : V 4 → Spin) (p : V 4) : Spin :=
  ∑ i, A p i (pd i u p)

def Reflects (T : ℝ) (R : EndS) (u : V 4 → Spin) : Prop :=
  ∀ p ∈ box T, Wall p → R (u p) = u p

/-! ## Picard -/

/-- Transmission between boxes. -/
structure Link where
  weight : V 4 → ℝ
  map : V 4 → V 4

namespace Link

def live (T : ℝ) (l : Link) : Set (V 4) :=
  box T ∩ tsupport l.weight

structure Valid (T : ℝ) (l : Link) : Prop where
  nice : Nice T l.weight
  cd : ∀ p ∈ l.live T, ContDiffAt ℝ ∞ l.map p
  det : ∀ p ∈ l.live T, (fderiv ℝ l.map p).det ≠ 0
  maps : MapsTo l.map (l.live T) (box T)
  time : ∀ p ∈ l.live T, l.map p 0 = p 0
  inj : InjOn l.map (l.live T)

def transmit (l : Link) (u : V 4 → State) (p : V 4) : State :=
  l.weight p • u (l.map p)

end Link

variable {I : Type}

/-- Input to nonlinearities, based on the current state in other boxes. -/
def view (l : I → I → Link) (i : I) (u : I → V 4 → State) (p : V 4) (j : I) : State :=
  (l i j).transmit (u j) p

/-- A network of nonlinearities (principal, source). -/
structure Network (I : Type) where
  a : I → V 4 × (I → State) → Coeff
  f : I → V 4 × (I → State) → State
  mirror : I → EndS
  /-- Wall traces for transport variables. May depend on space only.
  We write this as an operator (that must annihilate the trace). -/
  constraint : I → V 3 → Tr →L[ℝ] Tr

namespace Network

def source (n : Network I) (i : I) (p : V 4) : State := n.f i (p, 0)

def A (n : Network I) (l : I → I → Link) (u : I → V 4 → State) (i : I) (p : V 4) : Coeff :=
  n.a i (p, view l i u p)

def F (n : Network I) (l : I → I → Link) (u : I → V 4 → State) (i : I) (p : V 4) : State :=
  n.f i (p, view l i u p)

structure Basics (T : ℝ) (n : Network I) : Prop where
  mirror (i) : Mirror (n.mirror i)
  edge (i) : ∃ a, Frozen a ∧ ∀ p ∈ box T, Edge T p →
    ∀ᶠ q in 𝓝 p, ∀ h, n.a i (q, h) = a ∧ n.f i (q, h) = 0
  vanishes (i) : Vanishes T (n.source i)

/-- Permitted states. -/
structure Field (T : ℝ) (n : Network I) (u : I → V 4 → State) : Prop where
  vanishes (i) : Vanishes T (u i)
  reflects (i) : Reflects T (n.mirror i) (fun p => (u i p).spin)
  constraint (i) : ∀ p ∈ box T, Wall p → n.constraint i (sp p) (u i p).tr = 0

/-- Required behavior at the wall when fed permitted states. -/
def Adapted (T : ℝ) (l : I → I → Link) (n : Network I) (u : I → V 4 → State) : Prop :=
  ∀ i, ∀ p ∈ box T, Wall p →
    Anti (n.mirror i) (n.A l u i p) ∧ n.constraint i (sp p) (n.F l u i p).tr = 0

/-- Asymptotic hypotheses on a network. Links `l` fixed. `m` will be
one below the total order controlled. -/
structure Bounds [Fintype I] (T : ℝ) (l : I → I → Link) (n : Hy (Network I))
    (m : ℕ) (σ : Hy ℝ) : Prop where
  link (i j) : (l i j).Valid T
  basic : Ev (Basics T n)
  regular (i) (p : Hy (V 4)) (h : Hy (I → State)) : Ev (p ∈ box T) → ‖h‖ ≺ 1 →
    Ev (ContDiffAt ℝ ∞ (n.a i) (p, h) ∧ ContDiffAt ℝ ∞ (n.f i) (p, h) ∧
      ∀ j, Sym (n.a i (p, h) j)) ∧
    JetAt .base (m + 1) 1 (n.a i) (p, h) ∧ JetAt .base (m + 1) 1 (n.f i) (p, h) ∧
    Safe (n.a i (p, h))
  source (i) (p : Hy (V 4)) : Ev (p ∈ box T) → JetAt .base m σ (n.source i) p
  wall (u : Hy (I → V 4 → State)) : Ev (n.Field T u) → (∀ i, Tiny T (u i)) →
    Ev (n.Adapted T l u)

/-- One step; `Step T l n u u` for a solution. -/
structure Step (T : ℝ) (l : I → I → Link) (n : Network I)
    (u w : I → V 4 → State) : Prop extends Field T n w where
  tr (i) : ∀ p ∈ box T, pd 0 (fun p => (w i p).tr) p = (n.F l u i p).tr
  spin (i) : ∀ p ∈ box T,
    action (n.A l u i) (fun p => (w i p).spin) p = (n.F l u i p).spin

end Network

/-- Small-source parametrix theorem. -/
class Picard : Prop where
  solve {I : Type} [Fintype I] {T : ℝ} {l : I → I → Link} {n : Hy (Network I)}
    {σ : Hy ℝ} {k : ℕ}
    (hT : 0 < T) (pos : Ev (0 < σ)) (small : σ ≺ 1)
    (h : Network.Bounds T l n (k + 19) σ) :
    ∃ u : Hy (I → V 4 → State),
      Ev (n.Step T l u u) ∧
      Ev (∀ i, ∀ p ∈ box T, SmoothNear (u i) p) ∧
      ∀ i (p : Hy (V 4)), Ev (p ∈ box T) → JetAt .base k σ (u i) p

/-! ## Box geometry -/

variable {T : ℝ} {p : V 4}

lemma low_lt_high (hT : 0 < T) (i : Fin 4) : low T i < high T i := by
  fin_cases i
  · exact (neg_lt_zero.mpr hT).trans hT
  · exact one_half_pos
  all_goals exact (neg_lt_zero.mpr one_half_pos).trans one_half_pos

lemma mem_box_iff :
    p ∈ box T ↔ ∀ i, p i ∈ Icc (low T i) (high T i) :=
  ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma mem_box :
    p ∈ box T ↔ |p 0| ≤ T ∧ p 1 ∈ Icc 0 (1 / 2) ∧ |p 2| ≤ 1 / 2 ∧ |p 3| ≤ 1 / 2 := by
  rw [abs_le, abs_le, abs_le, mem_box_iff]
  exact ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun h i => by
    fin_cases i; exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2⟩

lemma convex_box : Convex ℝ (box T) := convex_Icc ..

lemma isCompact_box : IsCompact (box T) := isCompact_Icc

lemma box_interior (hT : 0 < T) : (interior (box T)).Nonempty := by
  rw [box, ← pi_univ_Icc, interior_pi_set (toFinite _)]
  simp_rw [interior_Icc]
  choose p hp using fun i => exists_between (low_lt_high hT i)
  exact ⟨p, fun i _ => hp i⟩

lemma closure_interior_box (hT : 0 < T) : closure (interior (box T)) = box T :=
  (convex_box.closure_interior_eq_closure_of_nonempty_interior (box_interior hT)).trans
    isCompact_box.isClosed.closure_eq

lemma unique_box (hT : 0 < T) : UniqueDiffOn ℝ (box T) :=
  uniqueDiffOn_convex convex_box (box_interior hT)

open Function

lemma update_box {i : Fin 4} {s : ℝ} (hp : p ∈ box T)
    (hs : s ∈ Icc (low T i) (high T i)) : update p i s ∈ box T := by
  rw [mem_box_iff]
  intro j
  rcases eq_or_ne j i with rfl | h
  · simpa using hs
  · simpa [h] using mem_box_iff.mp hp j

lemma deriv_update (p : V 4) (i : Fin 4) (s : ℝ) :
    HasDerivAt (update p i) (Pi.single i 1) s := by
  refine hasDerivAt_pi.mpr fun j => ?_
  rcases eq_or_ne j i with rfl | h
  · simpa using hasDerivAt_id' s
  · simpa [h] using hasDerivAt_const s (p j)

/-! ## Box calculus -/

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : V 4 → E}

namespace Nice

lemma finite (hu : Nice T u) (hp : p ∈ box T) {k : ℕ} : ContDiffAt ℝ k u p :=
  (hu _ hp).of_le (cast_le_infty _)

lemma diff (hu : Nice T u) (hp : p ∈ box T) : DifferentiableAt ℝ u p :=
  (hu _ hp).differentiableAt (by simp)

lemma continuousOn (hu : Nice T u) : ContinuousOn u (box T) :=
  fun p hp => (hu p hp).continuousAt.continuousWithinAt

lemma add (hu : Nice T u) (hv : Nice T v) : Nice T (fun p => u p + v p) :=
  fun p hp => (hu p hp).add (hv p hp)

lemma sub (hu : Nice T u) (hv : Nice T v) : Nice T (fun p => u p - v p) :=
  fun p hp => (hu p hp).sub (hv p hp)

lemma const (c : E) : Nice T (fun _ => c) :=
  fun _ _ => contDiffAt_const

lemma post (hu : Nice T u) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    Nice T (fun p => f (u p)) :=
  fun p hp => hf.contDiffAt.comp p (hu p hp)

lemma map (hu : Nice T u) (L : E →L[ℝ] F) :
    Nice T (fun p => L (u p)) :=
  hu.post L.contDiff

protected lemma pd (hu : Nice T u) (i : Fin 4) : Nice T (pd i u) :=
  fun p hp => (hu p hp).pd i (by simp)

protected lemma pds (hu : Nice T u) (l : List (Fin 4)) : Nice T (pds l u) := by
  induction l with
  | nil => exact hu
  | cons i _ ih => exact ih.pd i

variable {i : Fin 4}

lemma deriv (hu : Nice T u) {s : ℝ} (hp : update p i s ∈ box T) :
    HasDerivAt (fun t => u (update p i t)) (pd i u (update p i s)) s :=
  (hu.diff hp).hasFDerivAt.comp_hasDerivAt s (deriv_update p i s)

/-- Differentiate tangentially along a segment of the box. -/
lemma pd_congr (hu : Nice T u) (hv : Nice T v) (hT : 0 < T) (hp : p ∈ box T)
    (h : ∀ s ∈ Icc (low T i) (high T i), u (update p i s) = v (update p i s)) :
    pd i u p = pd i v p := by
  have hpi := mem_box_iff.mp hp i
  have hs := update_box hp hpi
  have hd := uniqueDiffOn_Icc (low_lt_high hT i) _ hpi
  rw [← update_eq_self i p, ← (hu.deriv hs).hasDerivWithinAt.derivWithin hd]
  exact ((hv.deriv hs).hasDerivWithinAt.congr_of_mem h hpi).derivWithin hd

lemma tangent (hu : Nice T u) (hT : 0 < T) {j : Fin 4} (hji : j ≠ i) {t : ℝ}
    (h : ∀ q ∈ box T, q j = t → u q = 0) (hp : p ∈ box T) (ht : p j = t) :
    pd i u p = 0 := by
  refine (hu.pd_congr (const 0) hT hp (fun s hs => ?_)).trans ?_
  · exact h _ (update_box hp hs) (by simpa [hji] using ht)
  · simp [pd]

lemma pds_congr (hu : Nice T u) (hv : Nice T v) (hT : 0 < T)
    (h : EqOn u v (box T)) (l : List (Fin 4)) :
    EqOn (pds l u) (pds l v) (box T) := by
  intro p hp
  rw [pds_eq_iteratedFDeriv (hu.finite hp), pds_eq_iteratedFDeriv (hv.finite hp),
    iter_congr_rel (unique_box hT) hp (hu.finite hp) (hv.finite hp) h.eventuallyEq_nhdsWithin]

lemma comm (hu : Nice T u) (hp : p ∈ box T) (l : List (Fin 4)) (i : Fin 4) :
    pds l (pd i u) p = pd i (pds l u) p :=
  pds_pd_comm (by simpa using hu.finite hp (k := l.length + 1)) i

end Nice

namespace Vanishes

lemma val (hu : Vanishes T u) (hp : p ∈ box T) (ht : p 0 = 0) : u p = 0 :=
  (hu.bottom _ hp ht).val

lemma word (hu : Vanishes T u) (hp : p ∈ box T) (ht : p 0 = 0) (l : List (Fin 4)) :
    pds l u p = 0 := by
  rw [pds_eq_iteratedFDeriv (hu.nice.finite hp), (hu.bottom _ hp ht).iter]
  rfl

lemma of_word (hu : Nice T u)
    (h : ∀ p ∈ box T, p 0 = 0 → ∀ l, pds l u p = 0) : Vanishes T u := by
  refine ⟨hu, fun p hp ht => FlatAt.of_iter (hu _ hp) (fun k => norm_le_zero_iff.mp ?_)⟩
  simpa [h _ hp ht] using norm_iteratedFDeriv_le_sum_pds (hu.finite hp (k := k))

lemma zero : Vanishes T (fun _ => (0 : E)) :=
  ⟨.const _, fun _ _ _ => .zero⟩

lemma sub (hu : Vanishes T u) (hv : Vanishes T v) :
    Vanishes T (fun p => u p - v p) :=
  ⟨hu.nice.sub hv.nice, fun _ hp ht => (hu.bottom _ hp ht).sub (hv.bottom _ hp ht)⟩

protected lemma pds (hu : Vanishes T u) (l : List (Fin 4)) :
    Vanishes T (pds l u) :=
  of_word (hu.nice.pds l) fun _ hp ht r => by simpa [pds_append] using hu.word hp ht (r ++ l)

lemma map (hu : Vanishes T u) (L : E →L[ℝ] F) :
    Vanishes T (fun p => L (u p)) :=
  of_word (hu.nice.map L) fun _ hp ht _ => by
    rw [pds_clm_comp L (hu.nice.finite hp), hu.word hp ht, map_zero]

lemma pair {v : V 4 → F} (hu : Vanishes T u) (hv : Vanishes T v) :
    Vanishes T (fun p => (u p, v p)) :=
  ⟨fun _ hp => (hu.nice _ hp).prodMk (hv.nice _ hp),
    fun _ hp ht => (hu.bottom _ hp ht).prodMk (hv.bottom _ hp ht)⟩

end Vanishes

/-! ## Algebra -/

open Symbol

variable {a : Coeff} {R S : EndS}

lemma isOpen_pos : IsOpen {R | Pos R} := by
  have ho : IsOpen {x : EndS × Spin | 0 < pairSpin x.2 (x.1 x.2)} :=
    isOpen_lt continuous_const
      ((pairSpin.continuous.comp continuous_snd).clm_apply
        (continuous_fst.clm_apply continuous_snd))
  refine isOpen_iff_mem_nhds.mpr fun R (hr : Pos R) => ?_
  obtain ⟨s, v, hs, _, hrs, hv, h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := R)) (isCompact_sphere 0 1) ho (by
      rintro ⟨S, u⟩ ⟨(rfl : S = R), hu⟩
      exact hr (by rintro rfl; simp at hu))
  filter_upwards [hs.mem_nhds (hrs rfl)] with S hS u hu
  have hn : ‖u‖⁻¹ • u ∈ Metric.sphere 0 1 := by simp [norm_smul, hu]
  have hb : 0 < pairSpin (‖u‖⁻¹ • u) (S (‖u‖⁻¹ • u)) :=
    @h (S, _) ⟨hS, hv hn⟩
  rw [map_smul, smul_apply, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc] at hb
  exact pos_of_mul_pos_right hb (mul_self_nonneg _)

lemma isOpen_good : IsOpen {a | Good a} := by
  refine isOpen_iff_mem_nhds.mpr fun a (ha : Good a) => ?_
  have c (i : Fin 4) : ContinuousAt (fun a => a i) a := (continuous_apply i).continuousAt
  filter_upwards [c 0 (isOpen_pos.mem_nhds ha.pos),
    c 1 (ContinuousLinearMap.isOpen_injective.mem_nhds ha.inj)] with b hb hb'
  exact ⟨hb, hb'⟩

lemma Safe.good {a : Hy Coeff} (h : Safe a) : Ev (Good a) :=
  let ⟨_, ha, hn⟩ := h
  hn (isOpen_good.mem_nhds ha)

lemma Pos.inj (h : Pos R) : Injective R := by
  refine (injective_iff_map_eq_zero R).mpr fun v hv => not_ne_iff.mp fun hne => ?_
  have := h hne
  rw [hv, map_zero] at this
  exact lt_irrefl _ this

lemma Pos.one : Pos 1 := fun _ h => pdSpin.pos h

lemma Sym.one : Sym 1 := fun _ _ => rfl

lemma Sym.zero : Sym 0 := by intro u v; simp

lemma Sym.neg (h : Sym R) : Sym (-R) := by
  intro u v
  simp [h u v]

lemma Sym.smul (h : Sym R) (c : ℝ) : Sym (c • R) := by
  intro u v
  simp [h u v]

lemma Sym.add (h : Sym R) (g : Sym S) : Sym (R + S) := by
  intro u v
  simp [h u v, g u v]

lemma Pos.mix (h : Pos R) (g : Pos S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Pos (t • R + (1-t) • S) := by
  intro u hu
  simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
  rcases ht.1.eq_or_lt with ht' | ht'
  · simpa [← ht'] using g hu
  · exact add_pos_of_pos_of_nonneg (mul_pos ht' (h hu))
      (mul_nonneg (sub_nonneg.mpr ht.2) (g hu).le)

lemma Sym.conj (h : Sym S) (g : Sym R) : Sym (R * S * R) := fun u v =>
  calc
    _ = pairSpin (S (R u)) (R v) := g _ _
    _ = pairSpin (R u) (S (R v)) := h _ _
    _ = _ := g _ _

lemma Mirror.one : Mirror 1 := ⟨.one, one_mul _⟩

lemma Mirror.of_unit {n : V 3} (h : dot n n = 1) : Mirror (mirrorL n) :=
  ⟨mirror_symm n, mirror_sq h⟩

lemma Mirror.of_align {x y : V 3} (h : x + y ≠ 0) : Mirror (align x y) :=
  ⟨align_symm x y, align_sq h⟩

lemma Mirror.twice (h : Mirror R) (u : Spin) : R (R u) = u :=
  DFunLike.congr_fun h.sq u

lemma Mirror.inj (h : Mirror R) : Injective R :=
  LeftInverse.injective h.twice

lemma Pos.conj (h : Pos S) (g : Mirror R) : Pos (R * S * R) := by
  intro u hu
  change 0 < pairSpin u (R (S (R u)))
  rw [← g.sym]
  exact h (fun he => hu (g.inj (he.trans (map_zero _).symm)))

lemma Anti.app (ha : Anti R a) (u : Spin) : R (a 1 u) = -(a 1 (R u)) :=
  DFunLike.congr_fun ha u

lemma Anti.flux (ha : Anti R a) (h : Mirror R) {u : Spin} (hu : R u = u) :
    pairSpin u (a 1 u) = 0 := by
  have e := h.sym u (a 1 u)
  rw [ha.app, hu, map_neg] at e
  exact eq_zero_of_neg_eq e.symm

lemma Anti.conj (ha : Anti R a) (h : Mirror R) : R * a 1 * R = -a 1 := by
  rw [ha, neg_mul, mul_assoc, h.sq, mul_one]

/-! ## Traces -/

variable {w : V 4 → Spin}

protected lemma Reflects.pd (h : Reflects T R w)
    (hT : 0 < T) (hw : Nice T w) {i : Fin 4} (hi : i ≠ 1) :
    Reflects T R (pd i w) := by
  intro p hp hx
  have he := (hw.map R).pd_congr hw hT hp (i := i) (fun _ hs =>
    h _ (update_box hp hs) (by simpa [Wall, Ne.symm hi] using hx))
  rw [pd_clm_comp R (hw.diff hp)] at he
  exact he

protected lemma Reflects.pds (h : Reflects T R w)
    (hT : 0 < T) (hw : Nice T w) {l : List (Fin 4)} (hl : 1 ∉ l) :
    Reflects T R (pds l w) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    simp only [List.mem_cons, not_or] at hl
    exact (ih hl.2).pd hT (hw.pds l) (Ne.symm hl.1)

/-! ## Differentiating the equation -/

variable {A : V 4 → Coeff}

lemma Nice.eval {J : Type} [Fintype J] {f : V 4 → J → E} (hf : Nice T f) (j : J) :
    Nice T (fun p => f p j) :=
  fun _ hp => contDiffAt_pi.mp (hf _ hp) j

protected lemma Nice.action (ha : Nice T A) (hw : Nice T w) : Nice T (action A w) :=
  fun _ hp => ContDiffAt.sum fun j _ => (ha.eval j _ hp).clm_apply (hw.pd j _ hp)

lemma pd_action (ha : Nice T A) (hw : Nice T w) (i : Fin 4) (hp : p ∈ box T) :
    pd i (action A w) p = action (pd i A) w p + action A (pd i w) p := by
  have hd j : DifferentiableAt ℝ (fun q => A q j (pd j w q)) p :=
    ((ha.eval j).diff hp).clm_apply ((hw.pd j).diff hp)
  unfold action
  rw [pd_fun_sum (fun j _ => hd j), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_clm_apply ((ha.eval j).diff hp) ((hw.pd j).diff hp), pd_apply (ha.diff hp),
    pd_comm (by exact_mod_cast hw.finite hp (k := 2))]

abbrev Word := List (Fin 4)

/-- The commutator is a universal sum over splittings of the word,
with at least one derivative falling on the coefficient. -/
lemma commutator (l : Word) :
    ∃ d : List (Word × Word),
      (∀ rs ∈ d, rs.1 ≠ [] ∧ (rs.1 ++ rs.2).Perm l) ∧
      ∀ {T : ℝ} {A : V 4 → Coeff} {w : V 4 → Spin}, 0 < T →
        Nice T A → Nice T w → ∀ {p}, p ∈ box T →
        pds l (action A w) p = action A (pds l w) p +
          (d.map fun rs => action (pds rs.1 A) (pds rs.2 w) p).sum := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨[], by simp, fun _ _ _ _ _ => (add_zero _).symm⟩
  | append_singleton l i ih =>
    obtain ⟨d, hd, ih⟩ := ih
    refine ⟨(d.map fun rs => (rs.1, rs.2 ++ [i])) ++
      (([i], l) :: d.map fun rs => (rs.1 ++ [i], rs.2)), ?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_cons]
      rintro _ (⟨rs, h, rfl⟩ | rfl | ⟨rs, h, rfl⟩)
      · exact ⟨(hd _ h).1, by rw [← List.append_assoc]; exact (hd _ h).2.append_right _⟩
      · exact ⟨by simp, List.perm_append_comm⟩
      · refine ⟨by simp, List.Perm.trans ?_ ((hd rs h).2.append_right _)⟩
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
    · intro T A w hT ha hw p hp
      have h1 := (ha.pd i).action hw
      have h2 := ha.action (hw.pd i)
      have h := ((ha.action hw).pd i).pds_congr (h1.add h2) hT
        (fun _ hq => pd_action ha hw i hq) l hp
      rw [pds_fun_add (h1.finite hp) (h2.finite hp), ih hT (ha.pd i) hw hp,
        ih hT ha (hw.pd i) hp, add_comm (_ + _), add_assoc] at h
      simp only [pds_append, List.map_append, List.map_cons, List.sum_append,
        List.map_map, List.sum_cons, Function.comp_def]
      exact h

lemma action_recover (A : V 4 → Coeff) (w : V 4 → Spin) (i : Fin 4) (p : V 4) :
    A p i (pd i w p) = action A w p - ∑ j ∈ Finset.univ.erase i, A p j (pd j w p) :=
  eq_sub_iff_add_eq.mpr (Finset.add_sum_erase _ (fun j => A p j (pd j w p)) (Finset.mem_univ i))

/-- Flat source + zero bottom value ⇒ flat. -/
lemma vanishes_spin (hT : 0 < T) (ha : Nice T A)
    (hg : ∀ p ∈ box T, Good (A p))
    (hw : Nice T w) (hb : ∀ p ∈ box T, p 0 = 0 → w p = 0)
    {f : V 4 → Spin} (hf : Vanishes T f)
    (he : EqOn (action A w) f (box T)) : Vanishes T w := by
  suffices h : ∀ (n : ℕ) (l : Word), l.length ≤ n →
      ∀ p ∈ box T, p 0 = 0 → pds l w p = 0 from
    Vanishes.of_word hw (fun _ hp ht l => h _ l le_rfl _ hp ht)
  intro n
  induction n with
  | zero =>
    intro l hl
    obtain rfl : l = [] := by simpa using hl
    exact hb
  | succ n ih =>
    rintro (_ | ⟨i, l⟩) hl
    · exact hb
    intro p hp ht
    have hl' : l.length ≤ n := Nat.le_of_succ_le_succ hl
    have tangent (j) (hj : j ≠ 0) : pd j (pds l w) p = 0 :=
      (hw.pds l).tangent hT hj.symm (ih l hl') hp ht
    rcases ne_or_eq i 0 with hi | rfl
    · exact tangent i hi
    obtain ⟨d, hd, eqn⟩ := commutator l
    have e := (ha.action hw).pds_congr hf.nice hT he l hp
    rw [hf.word hp ht, eqn hT ha hw hp, List.sum_eq_zero, add_zero] at e
    · change pd 0 (pds l w) p = 0
      apply (hg _ hp).pos.inj
      rw [action_recover, e, Finset.sum_eq_zero, sub_self, map_zero]
      exact fun j hj => by rw [tangent j (Finset.mem_erase.mp hj).1, map_zero]
    · intro z hz
      obtain ⟨rs, hm, rfl⟩ := List.mem_map.mp hz
      have hlen : rs.2.length + 1 ≤ n := by
        have h1 := List.length_pos_iff.mpr (hd _ hm).1
        have h2 := (hd _ hm).2.length_eq
        rw [List.length_append] at h2
        omega
      refine Finset.sum_eq_zero fun j _ => ?_
      have hv : pd j (pds rs.2 w) p = 0 := ih (j :: rs.2) hlen p hp ht
      rw [hv, map_zero]

lemma vanishes_transport (hT : 0 < T)
    (hu : Nice T u) (hb : ∀ p ∈ box T, p 0 = 0 → u p = 0)
    (hv : Vanishes T v)
    (he : EqOn (pd 0 u) v (box T)) : Vanishes T u := by
  suffices h : ∀ (l : Word), ∀ p ∈ box T, p 0 = 0 → pds l u p = 0 from
    Vanishes.of_word hu (fun _ hp ht l => h l _ hp ht)
  intro l
  induction l with
  | nil => exact hb
  | cons i l ih =>
    intro p hp ht
    rcases ne_or_eq i 0 with hi | rfl
    · exact (hu.pds l).tangent hT hi.symm ih hp ht
    · change pd 0 (pds l u) p = 0
      rw [← hu.comm hp, (hu.pd 0).pds_congr hv.nice hT he l hp, hv.word hp ht]

/-! ## Vertical integration -/

lemma cd_update (i : Fin 4) :
    ContDiff ℝ ∞ (fun z : V 4 × ℝ => update z.1 i z.2) := by
  refine contDiff_pi.mpr fun j => ?_
  rcases eq_or_ne j i with rfl | h
  · simpa using contDiff_snd
  · simpa [h] using contDiff_pi.mp contDiff_fst j

open MeasureTheory in
lemma transport [CompleteSpace E] (hT : 0 < T)
    (D : V 3 → E →L[ℝ] E) (hv : Vanishes T v)
    (h : ∀ p ∈ box T, Wall p → D (sp p) (v p) = 0) :
    ∃ u : V 4 → E, Vanishes T u ∧ EqOn (pd 0 u) v (box T) ∧
      ∀ p ∈ box T, Wall p → D (sp p) (u p) = 0 := by
  let f (z : V 4 × ℝ) := v (update z.1 0 z.2)
  let u (p : V 4) := ∫ t in 0..p 0, f (p, t)
  have upd p (hp : p ∈ box T) t (ht : t ∈ uIcc 0 (p 0)) : update p 0 t ∈ box T :=
    update_box hp (ordConnected_Icc.uIcc_subset
      ⟨neg_nonpos.mpr hT.le, hT.le⟩ (mem_box_iff.mp hp 0) ht)
  have cd p (hp : p ∈ box T) t (ht : t ∈ uIcc 0 (p 0)) : ContDiffAt ℝ ∞ f (p, t) :=
    (hv.nice _ (upd p hp t ht)).comp (f := fun z : V 4 × ℝ => update z.1 0 z.2)
      (p, t) (cd_update 0).contDiffAt
  have hu : Nice T u := fun p hp =>
    contDiffAt_const.integral (contDiff_apply ..).contDiffAt (cd p hp) (by simp)
  have cd' p hp t ht : ContDiffAt ℝ ∞ (fun s => f (p, s)) t :=
    (cd p hp t ht).comp (f := fun s => (p, s)) t (contDiffAt_const.prodMk contDiffAt_id)
  have int p (hp : p ∈ box T) :
      IntervalIntegrable (fun t => f (p, t)) volume 0 (p 0) :=
    ContinuousOn.intervalIntegrable (fun t ht => (cd' p hp t ht).continuousAt.continuousWithinAt)
  have he : EqOn (pd 0 u) v (box T) := by
    intro p hp
    have hi := cd' p hp (p 0) right_mem_uIcc
    obtain ⟨s, hs, o, hx⟩ := mem_nhds_iff.mp ((hi.of_le zero_le).eventually (by simp))
    change ∀ ⦃t⦄, t ∈ s → ContDiffAt ℝ 0 (fun s => f (p, s)) t at hs
    have hd := intervalIntegral.integral_hasDerivAt_right (int p hp)
      (ContinuousOn.stronglyMeasurableAtFilter o
        (fun _ ht => (hs ht).continuousAt.continuousWithinAt) _ hx) hi.continuousAt
    have hw := hu.deriv (upd p hp (p 0) right_mem_uIcc)
    simp only [u, f, update_self, update_idem, update_eq_self] at hw hd
    exact hw.unique hd
  refine ⟨u, vanishes_transport hT hu (fun p _ ht => by simp [u, ht]) hv he, he, ?_⟩
  intro p hp hw
  unfold u
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (int p hp),
    ← intervalIntegral.integral_zero (E := E) (a := (0 : ℝ)) (b := p 0) (μ := volume)]
  apply intervalIntegral.integral_congr
  intro t ht
  have hs : sp (update p 0 t) = sp p := funext fun i => by simp [sp]
  rw [← hs]
  exact h _ (upd p hp t ht) (by simpa [Wall] using hw)

/-! ## Building steps -/

namespace Link
variable {l : Link} {z : V 4 → State}

lemma compact_live : IsCompact (l.live T) :=
  isCompact_box.inter_right (isClosed_tsupport _)

lemma off (hp : p ∈ box T) (h : p ∉ l.live T) :
    l.transmit z =ᶠ[𝓝 p] 0 := by
  have hn : p ∉ tsupport l.weight := fun hs => h ⟨hp, hs⟩
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with q hq
  simp [transmit, hq]

lemma Valid.apply (hl : l.Valid T) (hz : Nice T z) : Nice T (l.transmit z) := by
  intro p hp
  by_cases h : p ∈ l.live T
  · exact (hl.nice p hp).smul ((hz _ (hl.maps h)).comp p (hl.cd p h))
  · exact contDiffAt_const.congr_of_eventuallyEq (off hp h)

lemma Valid.vanishes (hl : l.Valid T) (hz : Vanishes T z) : Vanishes T (l.transmit z) := by
  refine ⟨hl.apply hz.nice, fun p hp ht => ?_⟩
  by_cases h : p ∈ l.live T
  · have hh := (hz.bottom _ (hl.maps h) ((hl.time _ h).trans ht)).comp (hl.cd p h)
    have he := ((Agree.refl (hl.nice p hp)).prodMk hh.agree).post
      (i := fun x => x.1 • x.2) (contDiffAt_fst.smul contDiffAt_snd)
    simp only [smul_zero] at he
    exact he.zero
  · exact FlatAt.zero.congr (off hp h).symm

end Link

variable [Fintype I] {l : I → I → Link}

lemma vanishes_view {z : I → V 4 → State} (hl : ∀ i j, (l i j).Valid T)
    (hz : ∀ i, Vanishes T (z i)) (i : I) : Vanishes T (view l i z) :=
  ⟨fun _ hp => contDiffAt_pi.mpr (fun j => ((hl i j).vanishes (hz j)).nice _ hp),
    fun _ hp ht => FlatAt.pi (fun j => ((hl i j).vanishes (hz j)).bottom _ hp ht)⟩

lemma ev_finite {J : Type} [Finite J] {P : Hy (J → Prop)} :
    Ev (∀ j, P j) ↔ ∀ j : J, Ev (P j) :=
  eventually_all

lemma underspill {J : Type} (l : Filter J) [l.IsCountablyGenerated] (P : Hy (J → Prop))
    (h : ∀ j : Hy J, Near l j → Ev (P j)) :
    ∃ s ∈ l, Ev (∀ j ∈ s, P j) :=
  (stencil_unbox P).mp (stencil_ev P h)

lemma near_zero {G : Type} [NormedAddCommGroup G] {z : Hy G} :
    Near (𝓝 0) z ↔ ‖z‖ ≺ 1 := by
  simpa [dist_zero_right] using near_nhds_iff (x := z) (a := 0)

lemma tiny_view {z : Hy (I → V 4 → State)} (hl : ∀ i j, (l i j).Valid T)
    (hz : ∀ i, Tiny T (z i)) (i : I) : Tiny T (view l i z) := by
  intro p hp
  refine near_zero.mp (near_pi.mpr (fun j => ?_))
  obtain ⟨q, hq, hn⟩ := isCompact_box.exists_near hp
  by_cases h : Ev (p ∈ (l i j).live T)
  · have hw := hn.map_nhds ((hl i j).nice _ hq).continuousAt
    have g := hw.smul (near_zero.mpr (hz j ((l i j).map p) (h.mono fun he => (hl i j).maps he)))
    rw [smul_zero] at g
    exact g
  · refine (Near.const _).congr ?_
    filter_upwards [hp, ev_not.mpr h] with k hp h
    exact (Link.off hp h).eq_of_nhds.symm

/-- Smooth linear solvability used internally. -/
def Solvable : Prop :=
  ∀ {T : ℝ} {R : EndS} {A : V 4 → Coeff} {f : V 4 → Spin},
    0 < T → Input T R A f →
      ∃ u : V 4 → Spin, Vanishes T u ∧ Reflects T R u ∧ EqOn (action A u) f (box T)

namespace Network

structure At (n : Network I) (i : I) (p : V 4) (h : I → State) : Prop where
  a : ContDiffAt ℝ ∞ (n.a i) (p, h)
  f : ContDiffAt ℝ ∞ (n.f i) (p, h)
  sym (j) : Sym (n.a i (p, h) j)
  good : Good (n.a i (p, h))

structure Feed (T : ℝ) (l : I → I → Link)
    (n : Network I) (z : I → V 4 → State) : Prop where
  basic : Basics T n
  inputs (i) : Vanishes T (view l i z)
  regular (i) : ∀ p ∈ box T, n.At i p (view l i z p)
  wall : Adapted T l n z

section
variable {n : Network I} {z : I → V 4 → State}

lemma Feed.source (h : Feed T l n z) (i : I) : Vanishes T (n.F l z i) := by
  refine ⟨fun _ hp => (h.regular i _ hp).f.comp
    (f := fun p => (p, view l i z p)) _ (contDiffAt_id.prodMk ((h.inputs i).nice _ hp)),
    fun _ hp ht => ?_⟩
  have he := (Agree.id.prodMk ((h.inputs i).bottom _ hp ht).agree).post (h.regular i _ hp).f
  exact he.flat_left ((h.basic.vanishes i).bottom _ hp ht)

lemma Feed.input (h : Feed T l n z) (i : I) :
    Input T (n.mirror i) (n.A l z i) (fun p => (n.F l z i p).spin) := by
  obtain ⟨a, ha, edge⟩ := h.basic.edge i
  exact {
    mirror := h.basic.mirror i
    nice := fun p hp => (h.regular i _ hp).a.comp (f := fun p => (p, view l i z p))
      p (contDiffAt_id.prodMk ((h.inputs i).nice _ hp))
    sym := fun _ hp => (h.regular i _ hp).sym
    wall := fun _ hp hw => (h.wall i _ hp hw).1
    edge := fun p hp he => by
      rw [A, ((edge p hp he).self_of_nhds _).1]; exact ha
    good := fun _ hp => (h.regular i _ hp).good
    vanishes := (h.source i).map projSpin
    const := ⟨a, fun p hp he => (edge p hp he).mono fun q hq =>
      ⟨(hq _).1, congrArg State.spin (hq (view l i z q)).2⟩⟩
  }

lemma Feed.exists_step (h : Feed T l n z) (hT : 0 < T) (solve : Solvable) :
    ∃ y : I → V 4 → State, n.Step T l z y := by
  choose u hu hr he using fun i => solve hT (h.input i)
  choose v hv hd hc using fun i => transport hT (n.constraint i)
    ((h.source i).map projTr) (fun _ hp hw => (h.wall i _ hp hw).2)
  exact ⟨fun i p => (v i p, u i p), ⟨fun i => (hv i).pair (hu i), hr, hc⟩, hd, he⟩

omit [Fintype I] in
lemma Field.zero : n.Field T (fun _ _ => 0) :=
  ⟨fun _ => .zero, fun _ _ _ _ => map_zero _, fun _ _ _ _ => map_zero _⟩

end

def Room (T : ℝ) (n : Network I) (r : ℝ) : Prop :=
  ∀ i, ∀ p ∈ box T, ∀ h ∈ Metric.closedBall 0 r, n.At i p h

variable {n : Hy (Network I)} {m : ℕ} {σ : Hy ℝ}

lemma Bounds.here (h : Bounds T l n m σ) (i : I)
    {p : Hy (V 4)} (hp : Ev (p ∈ box T)) {z : Hy (I → State)} (hz : ‖z‖ ≺ 1) :
    Ev (n.At i p z) :=
  let ⟨he, _, _, hs⟩ := h.regular i p z hp hz
  (he.and hs.good).mono fun g => ⟨g.1.1, g.1.2.1, g.1.2.2, g.2⟩

lemma Bounds.room (h : Bounds T l n m σ) :
    ∃ r : ℝ, 0 < r ∧ Ev (n.Room T r) := by
  obtain ⟨s, hs, he⟩ := underspill (𝓝 0)
    (fun z => ∀ i, ∀ p ∈ box T, n.At i p z) (by
      intro z hz
      refine ev_finite.mpr fun i => ev_forall.mpr fun _ => ev_imp.mpr fun hp => ?_
      exact h.here i hp (near_zero.mp hz))
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  exact ⟨r, hr, he.mono fun g i p hp z hz => g _ (hs hz) i p hp⟩

lemma Bounds.feed (h : Bounds T l n m σ) {z : Hy (I → V 4 → State)}
    (hf : Ev (n.Field T z)) (hz : ∀ i, Tiny T (z i)) :
    Ev (n.Feed T l z) := by
  have hr : Ev (∀ i, ∀ p ∈ box T, n.At i p (view l i z p)) := by
    refine ev_finite.mpr fun i => ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    exact h.here i hp (tiny_view h.link hz i p hp)
  filter_upwards [h.basic, hf, hr, h.wall z hf hz] with k hb hf hr hw
  exact ⟨hb, vanishes_view h.link hf.vanishes, hr, hw⟩

end Network

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Half
