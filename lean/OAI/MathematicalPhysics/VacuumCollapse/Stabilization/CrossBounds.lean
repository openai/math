module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabHaBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Estimate classes for the crossing calculation

Classes on fields periodic with period `P` in time and unit period in space.
All derivative orders are standard.

* `Cycle B A` charges bound `A` with budget `B`.
* `Mild`: subpower.
* `Fast`: polynomial. Allows derivatives to grow like powers of frequency.
* `Tiny`: decays faster than all powers.
* `Slack`: a mild field times a polynomial factor.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open Stabilization.Branching

open SmoothBranching.Rig SmoothBranching.Rig.Zoom SmoothBranching.Ultra Stabilization.Branching.Ultra

/-!
## Fixing a wavelength for the interaction argument

We only need a single high frequency in Mc, so for reuse of the `Zoom`
beam construction we fix depth 1. Thus `Rig.Zoom.r` is the wavelength,
`subp` the small-loss budget, and `poly` the polynomial budget.
-/

namespace Fixed

scoped instance depth : Depth := ⟨1⟩

variable [Zoom]

theorem r_eq : Ev (r = b) :=
  .of_forall (pow_one _)

variable [Early]

scoped instance slow : Slow where
  Kone := .of_forall le_rfl
  Kle := by
    filter_upwards [S_huge.one_lt] with i h
    change ((1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_one]
    exact Real.one_le_rpow h.le (by norm_num)

theorem small : r ≺[subp] 1 := by ugrow [r_eq, b_small]

theorem polynomial : r ≐[poly] 1 := by ugrow [r_eq, b_poly]

theorem tick : Ev (0 < r) ∧ r ≺[subp] 1 ∧ r ≐[poly] 1 :=
  ⟨r_pos, small, polynomial⟩

end Fixed

/-! ## The estimate classes -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Cycle (B : Budget) (A P : Hy ℝ) (f : Hy (Ground E)) : Prop where
  time : Ev (Function.Periodic f P)
  space : Ev (f.Per Set.univ)
  jet (y : Hy (V 4)) : AllJetAt B A f.uncurry y

variable [Zoom]

abbrev Mild (P : Hy ℝ) (f : Hy (Ground E)) : Prop :=
  Cycle subp 1 P f

abbrev Fast (P : Hy ℝ) (f : Hy (Ground E)) : Prop :=
  Cycle poly 1 P f

def Tiny (P : Hy ℝ) (f : Hy (Ground E)) : Prop :=
  ∃ A : Hy ℝ, A ≺[poly] 1 ∧ Cycle poly A P f

def Slack (P : Hy ℝ) (f : Hy (Ground E)) : Prop :=
  ∃ A : Hy ℝ, A ≲[poly] 1 ∧ Cycle subp A P f

end

/-!
## Basic estimates on cyclic fields

Most of the arithmetic here just bundles periodicity with jet estimates.
-/

open Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {P A A' : Hy ℝ} {B B' : Budget}
  {u v : Hy (Ground E)} {w : Hy (Ground F)}

namespace Cycle

theorem mono (h : Cycle B A P u) (a : A ≲[B] A') : Cycle B A' P u :=
  ⟨h.time, h.space, fun y => (h.jet y).mono a⟩

theorem mono_budget (h : Cycle B A P u) (a : B ≤ B') : Cycle B' A P u :=
  ⟨h.time, h.space, fun y => (h.jet y).mono_budget a⟩

theorem congr (h : Cycle B A P u) (e : Ev (u = v)) : Cycle B A P v where
  time := filter_all _i => ¡e ▸ ¡h.time
  space := filter_all _i => ¡e ▸ ¡h.space
  jet y := (h.jet y).congr (filter_all _i => by rw [¡e])

theorem bound (h : Cycle B A P u) (y : Hy (V 4)) : ‖u.uncurry y‖ ≲[B] A :=
  (h.jet y).val

theorem class_ (h : Cycle B A P u) (k : ℕ) : Ev (u.Class k univ) := by
  unfold Ground.Class
  exact ev_forall.mpr fun t => ev_imp.mpr fun _ => ev_forall.mpr fun x =>
    (h.jet (tx t x) k).cd

theorem contDiff (h : Cycle B A P u) (k : ℕ) : Ev (ContDiff ℝ k u.uncurry) := by
  exact (ev_forall.mpr fun y => (h.jet y k).cd).mono contDiff_iff_contDiffAt.mpr

theorem const {c : Hy E} (h : ‖c‖ ≲[B] A) : Cycle B A P (fun _ _ => c) :=
  ⟨.of_forall fun _ => rfl, .of_forall fun _ _ _ _ => rfl, fun _ => .const h⟩

theorem zero : Cycle B A P (fun _ _ => (0 : E)) :=
  ⟨.of_forall fun _ => rfl, .of_forall fun _ _ _ _ => rfl, fun _ => .zero⟩

theorem pointwise {C : Budget} (h : Cycle B A P u) (L : Hy (E → F))
    (e : ∀ y : Hy (V 4), AllJetAt C A' (fun z => L (u.uncurry z)) y) :
    Cycle C A' P (fun t x => L (u t x)) where
  time := filter_all _i => fun t => funext fun x => congrArg L (congrFun ((¡h.time) t) x)
  space := filter_all _i => fun _ h' _ _ => congrArg L ((¡h.space) _ h' _ _)
  jet := e

theorem pointwise₂ {C : Budget} {A'' : Hy ℝ} (h : Cycle B A P u) (g : Cycle B' A' P w)
    (L : Hy (E → F → G))
    (e : ∀ y : Hy (V 4), AllJetAt C A'' (fun z => L (u.uncurry z) (w.uncurry z)) y) :
    Cycle C A'' P (fun t x => L (u t x) (w t x)) where
  time := filter_all _i => fun t => funext fun x =>
    congrArg₂ L (congrFun ((¡h.time) t) x) (congrFun ((¡g.time) t) x)
  space := filter_all _i => fun _ h' _ _ =>
    congrArg₂ L ((¡h.space) _ h' _ _) ((¡g.space) _ h' _ _)
  jet := e

theorem add (h : Cycle B A P u) (g : Cycle B A P v) : Cycle B A P (u + v) :=
  h.pointwise₂ g (·+·) fun y => (h.jet y).add (g.jet y)

theorem sub (h : Cycle B A P u) (g : Cycle B A P v) : Cycle B A P (u - v) :=
  h.pointwise₂ g (·-·) fun y => (h.jet y).sub (g.jet y)

theorem neg (h : Cycle B A P u) : Cycle B A P (-u) :=
  h.pointwise (-·) fun y => (h.jet y).neg

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → Ground E)}
    (h : ∀ i ∈ s, Cycle B A P (f i)) : Cycle B A P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem const_smul {c : Hy ℝ} (h : Cycle B A P u) (hc : c ≲[B] A') :
    Cycle B (A' * A) P (c • u) :=
  h.pointwise (c • ·) fun y => (h.jet y).const_smul hc

theorem prodMk (h : Cycle B A P u) (g : Cycle B A P w) :
    Cycle B A P (fun t x => (u t x, w t x)) :=
  h.pointwise₂ g Prod.mk fun y => (h.jet y).prodMk (g.jet y)

theorem map (h : Cycle B A P u) (L : E →L[ℝ] F) : Cycle B A P (fun t x => L (u t x)) :=
  h.pointwise L fun y => (h.jet y).map L

theorem bilinear (h : Cycle B A P u) (g : Cycle B A' P w) (L : E →L[ℝ] F →L[ℝ] G) :
    Cycle B (A * A') P (fun t x => L (u t x) (w t x)) :=
  h.pointwise₂ g (fun a b => L a b) fun y => (h.jet y).bilinear L (g.jet y)

theorem clm {u : Hy (Ground (F →L[ℝ] G))} (h : Cycle B A P u) (g : Cycle B A' P w) :
    Cycle B (A * A') P (fun t x => u t x (w t x)) :=
  h.bilinear g (.id ..)

theorem comp {f : Hy (E → F)} (h : Cycle B 1 P u)
    (hf : ∀ y : Hy (V 4), AllJetAt B A f (u.uncurry y)) :
    Cycle B A P (fun t x => f (u t x)) :=
  h.pointwise f fun y => (h.jet y).comp_left (hf y)

theorem smul {u : Hy (Ground ℝ)} (h : Cycle B A P u) (g : Cycle B A' P w) :
    Cycle B (A * A') P (fun t x => u t x • w t x) :=
  h.pointwise₂ g (· • ·) fun y => (h.jet y).smul (g.jet y)

section Pi

variable {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] {w : Hy (Ground ((i : ι) → F i))}

theorem apply (h : Cycle B A P w) (i : ι) :
    Cycle B A P (fun t x => w t x i) :=
  h.pointwise (· i) fun y => (h.jet y).apply i

theorem pi (h : ∀ i, Cycle B A P (fun t x => w t x i)) : Cycle B A P w where
  time := by
    have : Ev (∀ i, Function.Periodic (fun t x => w t x i) P) :=
      eventually_all.mpr fun i => (h i).time
    exact this.mono fun e t => funext fun x => funext fun i => congrFun (e i t) x
  space := by
    have : Ev (∀ i, Ground.Per (fun t x => w t x i) univ) :=
      eventually_all.mpr fun i => (h i).space
    exact this.mono fun e t ht x k => funext fun i => e i t ht x k
  jet y := .pi fun i => (h i).jet y

end Pi

private theorem shift {u : Ground E} (a : ℝ) (b : V 3)
    (h : ∀ t x, u (t + a) (x + b) = u t x) (t : ℝ) (x : V 3) :
    fderiv ℝ u.uncurry (tx (t + a) (x + b)) = fderiv ℝ u.uncurry (tx t x) := by
  have e : (fun y => u.uncurry (y + tx a b)) = u.uncurry := by
    funext y
    rw [← tx_sp y, ← tx_add, Ground.uncurry_tx, Ground.uncurry_tx, h]
  rw [tx_add, ← fderiv_comp_add_right, e]

theorem fderiv (h : Cycle B A P u) :
    Cycle B A P (Ground.curry (fderiv ℝ u.uncurry)) where
  time := by
    filter_upwards [h.time] with i hi t
    funext x
    simpa only [Ground.curry_apply, add_zero] using
      shift (u := u) P 0 (fun t x => by rw [add_zero, hi]) t x
  space := by
    filter_upwards [h.space] with i hi t _ x k
    simpa only [Ground.curry_apply, add_zero] using
      shift (u := u) 0 (Micro.grid k)
        (fun t x => by rw [add_zero]; exact hi t trivial x k) t x
  jet y := by
    simp only [Ground.uncurry_curry]
    exact (h.jet y).fderiv

theorem pd (h : Cycle B A P u) (i : Fin 4) :
    Cycle B A P (Ground.curry (SmoothBranching.pd i u.uncurry)) :=
  h.fderiv.map (.apply ℝ E (Pi.single i 1))

theorem add_bound {A A' : Hy ℝ} (h : Cycle B A P u) (g : Cycle B A' P v) :
    Cycle B (|A|+|A'|) P (u + v) :=
  (h.mono (by ugrow [])).add (g.mono (by ugrow []))

theorem bilinear_one (h : Cycle B 1 P u) (g : Cycle B 1 P w) (L : E →L[ℝ] F →L[ℝ] G) :
    Cycle B 1 P (fun t x => L (u t x) (w t x)) :=
  (h.bilinear g L).mono (by ugrow [])

theorem j1 (h : Cycle B A P u) : Cycle B A P u.j1 :=
  h.prodMk (.pi fun i => h.pd i)

theorem j2 (h : Cycle B A P u) : Cycle B A P u.j2 := by
  refine h.j1.prodMk (.pi fun i => .pi fun j => ?_)
  have hs := (h.pd j).pd i
  simp only [Ground.uncurry_curry] at hs
  exact hs

end Cycle

section
variable [Zoom]

theorem Mild.fast (h : Mild P u) : Fast P u := h.mono_budget subp_poly

theorem Mild.slack (h : Mild P u) : Slack P u := ⟨1, by ugrow [], h⟩

theorem Slack.fast (h : Slack P u) : Fast P u := by
  obtain ⟨_, h, g⟩ := h
  exact (g.mono_budget subp_poly).mono h

namespace Tiny

theorem fast (h : Tiny P u) : Fast P u := by
  obtain ⟨_, h, g⟩ := h
  exact g.mono (by ugrow [h])

theorem bound (h : Tiny P u) (y : Hy (V 4)) : ‖u.uncurry y‖ ≺[poly] 1 := by
  obtain ⟨_, h, g⟩ := h
  ugrow [g.bound y, h]

theorem zero : Tiny P (fun _ _ => (0 : E)) := ⟨0, by ugrow [], .zero⟩

theorem congr (h : Tiny P u) (e : Ev (u = v)) : Tiny P v := by
  obtain ⟨_, h, g⟩ := h
  exact ⟨_, h, g.congr e⟩

theorem add (h : Tiny P u) (g : Tiny P v) : Tiny P (u + v) := by
  obtain ⟨_, a, h⟩ := h
  obtain ⟨_, b, g⟩ := g
  exact ⟨_, by ugrow [a, b], h.add_bound g⟩

theorem neg (h : Tiny P u) : Tiny P (-u) := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, a, h.neg⟩

theorem sub (h : Tiny P u) (g : Tiny P v) : Tiny P (u - v) :=
  (h.add g.neg).congr (.of_forall (sub_eq_add_neg ..).symm)

theorem symm (h : Tiny P (u - v)) : Tiny P (v - u) :=
  h.neg.congr (.of_forall (neg_sub ..))

theorem trans {w : Hy (Ground E)}
    (h : Tiny P (u - v)) (g : Tiny P (v - w)) : Tiny P (u - w) :=
  (h.add g).congr (.of_forall (sub_add_sub_cancel ..))

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → Ground E)}
    (h : ∀ i ∈ s, Tiny P (f i)) : Tiny P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem pd (h : Tiny P u) (i : Fin 4) : Tiny P (Ground.curry (SmoothBranching.pd i u.uncurry)) := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, a, h.pd i⟩

theorem map (h : Tiny P u) (L : E →L[ℝ] F) : Tiny P (fun t x => L (u t x)) := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, a, h.map L⟩

theorem bilinear (h : Tiny P u) (g : Fast P w) (L : E →L[ℝ] F →L[ℝ] G) :
    Tiny P (fun t x => L (u t x) (w t x)) := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, by ugrow [a], h.bilinear g L⟩

theorem j1 (h : Tiny P u) : Tiny P u.j1 := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, a, h.j1⟩

theorem j2 (h : Tiny P u) : Tiny P u.j2 := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, a, h.j2⟩

end Tiny

namespace Slack

theorem map (h : Slack P u) (L : E →L[ℝ] F) : Slack P (fun t x => L (u t x)) := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, a, h.map L⟩

theorem pd (h : Slack P u) (i : Fin 4) : Slack P (Ground.curry (SmoothBranching.pd i u.uncurry)) := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, a, h.pd i⟩

theorem j1 (h : Slack P u) : Slack P u.j1 := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, a, h.j1⟩

theorem j2 (h : Slack P u) : Slack P u.j2 := by
  obtain ⟨_, a, h⟩ := h
  exact ⟨_, a, h.j2⟩

theorem bilinear (h : Slack P u) (g : Slack P w) (L : E →L[ℝ] F →L[ℝ] G) :
    Slack P (fun t x => L (u t x) (w t x)) := by
  obtain ⟨_, a, h⟩ := h
  obtain ⟨_, b, g⟩ := g
  exact ⟨_, by ugrow [a, b], h.bilinear g L⟩

theorem scale (h : Slack P u) :
    ∃ A : Hy ℝ, A ≐[poly] 1 ∧ Mild P (A • u) := by
  obtain ⟨A, a, h⟩ := h
  exact ⟨(|A|+1)⁻¹, by ugrow [a], (h.const_smul (.refl _)).mono (by ugrow [])⟩

end Slack

end

/-!
## Comparison of cyclic estimates and cube gauges
-/

open SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Stabilization.Fixed

theorem Cycle.iso (h : Cycle B A P u) (k : ℕ) :
    u ≲g[B, Iso k univ] A := GBound.iso_univ_of_jet fun y => h.jet y k

theorem Cycle.of_iso [CompleteSpace E]
    (time : Ev (Function.Periodic u P)) (space : Ev (u.Per univ))
    (h : ∀ k : ℕ, u ≲g[B, Iso k univ] A) :
    Cycle B A P u where
  time := time
  space := space
  jet y k := (h (k + 1)).iso_univ_jet y

variable [Zoom]

theorem Tiny.jet_tiny (h : Tiny P u) (y : Hy (V 4)) (k : ℕ) :
    jnorm k u.uncurry y ≺[poly] 1 := by
  obtain ⟨_, a, h⟩ := h
  ugrow [(h.jet y k).bound, a]

/-- A Fast field which is pointwise tiny is tiny to all orders. -/
theorem Tiny.of_fast (h : Fast P u)
    (g : ∀ y : Hy (V 4), ‖u.uncurry y‖ ≺[poly] 1) :
    Tiny P u := by
  obtain ⟨C, c, _, e⟩ := poly.uniform_little (fun _ => True)
    (fun y => ‖u.uncurry y‖) (fun _ => 1) (fun y _ => .inr (g y))
  have lo (y : Hy (V 4)) : ‖u.uncurry y‖ ≲[poly] C :=
    .of_le (.of_forall (norm_nonneg _)) (filter_all _i => by simpa using (¡e) y trivial)
  refine ⟨|C| ^ (1 - (1 / 2 : ℝ)) * |(1 : ℝ)| ^ (1 / 2 : ℝ), by ugrow [c], h.time, h.space, fun y k => ?_⟩
  have m := (h.iso (k * 2)).iso_gn (j := k) (θ := 1 / 2) lo (by constructor <;> norm_num)
    (by push_cast; exact le_of_eq (by ring))
  exact m.iso_jet_class (.of_forall .univ) (h.class_ _) (.of_forall trivial)

theorem tiny_iff : Tiny P u ↔ Fast P u ∧ ∀ y : Hy (V 4), ‖u.uncurry y‖ ≺[poly] 1 :=
  ⟨fun h => ⟨h.fast, h.bound⟩, fun h => .of_fast h.1 h.2⟩

variable [Early]

theorem Fixed.pow (n : ℕ) : r ^ n ≐[poly] 1 := by
  induction n with
  | zero =>
    simp only [pow_zero]
    ugrow []
  | succ n ih =>
    simp only [pow_succ]
    ugrow [ih, polynomial]

theorem Fixed.all_powers {x : Hy ℝ} : x ≺[poly] 1 ↔ ∀ n : ℕ, x ≲[subp] r ^ n := by
  constructor
  · intro h n
    ugrow [h, Fixed.pow n, subp_poly]
  intro h
  apply b_huge.strict_poly_iff.mpr
  intro d hd
  obtain ⟨d', e⟩ := std_zero_iff.mp hd
  obtain ⟨n, hn⟩ := exists_nat_gt d'
  have le : Ev (b⁻¹ ^ d ≤ (r ^ n)⁻¹) := by
    filter_upwards [e, Fixed.r_eq, b_huge.one_lt] with i e he hb
    rw [e, he, ← inv_pow]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb.le hn.le
  have hi := h (n + 1)
  simp only [pow_succ] at hi
  have p : Ev (0 < r ^ n) := r_pos.mono fun hr => pow_pos hr _
  ugrow [hi, le, p, r_pos, b_pos, Fixed.small]

theorem Tiny.powers (h : Tiny P u) (n : ℕ) : Cycle subp (r ^ n) P u where
  time := h.fast.time
  space := h.fast.space
  jet y k := ⟨(h.fast.jet y k).cd, Fixed.all_powers.mp (h.jet_tiny y k) n⟩

theorem tiny_iff_powers :
    Tiny P u ↔ ∀ n : ℕ, Cycle subp (r ^ n) P u := by
  refine ⟨Tiny.powers, fun h => .of_fast ?_ ?_⟩
  · have := h 0
    simp only [pow_zero] at this
    exact Mild.fast this
  exact fun y => Fixed.all_powers.mpr fun n => (h n).bound y

omit [Early] in
theorem Tiny.iso (h : Tiny P u) (k : ℕ) :
    u ≺₀g[poly, Iso k univ] 1 := by
  obtain ⟨_, a, h⟩ := h
  obtain ⟨_, e, l⟩ := h.iso k
  exact ⟨_, e, .inr (by ugrow [l, a])⟩

theorem Tiny.of_iso [CompleteSpace E]
    (time : Ev (Function.Periodic u P)) (space : Ev (u.Per univ))
    (h : ∀ k : ℕ, u ≺₀g[poly, Iso k univ] 1) : Tiny P u := by
  refine tiny_iff_powers.mpr fun n => Cycle.of_iso time space fun k => ?_
  obtain ⟨_, e, a⟩ := h k
  exact ⟨_, e, Fixed.all_powers.mp (by ugrow [a]) n⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
