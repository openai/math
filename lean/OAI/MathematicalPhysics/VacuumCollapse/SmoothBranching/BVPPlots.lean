module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.OnFiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Fine estimates on halos

Some tools for the through-box problem.

* Gaps: differences in some order cut (such as ≈, or bounded by such-and-such size).
  These transfer under Lipschitz estimates with limited constants, and
  help express stability by composition.
* Plots: maps of halos with bounded jets. A "chart" is a plot which has
  a reverse Lipschitz estimate and correct dimension;
  we show that it has an inverse of the same type.

Here all halos and limited values are over `YY`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BVP
open scoped FilterAll Ultra.Grow

open Ultra CPU
open Param (YY)
open scoped ContDiff FastInstances FastInstances.Normed

abbrev Y := Budget.level YY

variable {b : Budget} {r : Hy ℝ}

structure Cut where
  allows : Hy ℝ → Prop
  zero : allows 0
  down {x y : Hy ℝ} : allows x → y ≲[Y] x → allows y

/-- At most this order. -/
def fee (h : Y ≤ b) (r : Hy ℝ) : Cut where
  allows x := x ≲[b] r
  zero := by ugrow []
  down h1 h2 := (h2.mono h).trans h1

def small (h : Y ≤ b) : Cut where
  allows x := x ≺[b] 1
  zero := by ugrow []
  down h1 h2 := fun e => h1 (e.trans (h2.mono h))

abbrev dust := small (b := Y) le_rfl
abbrev toll (r : Hy ℝ) := fee le_rfl r

variable {c : Cut}

lemma Cut.down₂ {x y z : Hy ℝ} (hx : c.allows x) (hy : c.allows y)
    (hz : z ≲[Y] |x| + |y|) : c.allows z := by
  by_cases h : x ≲[Y] y
  · exact c.down hy (by ugrow [h, hz])
  · exact c.down hx (by ugrow [h, hz])

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- Within some order. -/
def Gap (c : Cut) (x y : Hy E) := c.allows ‖x - y‖

@[inherit_doc] scoped notation:50 x:51 " ≈₀ " y:51 => Gap dust x y

namespace Gap
variable {x y z : Hy E}

lemma smaller {u v : Hy F} (h : Gap c x y) (e : ‖u - v‖ ≲[Y] ‖x - y‖) :
    Gap c u v :=
  c.down h e

lemma eq (h : Ev (x = y)) : Gap c x y := by
  apply c.down c.zero
  have e : Ev (‖x - y‖ = 0) := h.mono fun h => by rw [h, sub_self, norm_zero]
  ugrow [e]

@[refl] lemma refl : Gap c x x := eq (.of_forall rfl)

lemma self (x : Hy E) : Gap c x x := refl

@[symm] lemma symm (h : Gap c x y) : Gap c y x := by
  have e : Ev (‖y - x‖ = ‖x - y‖) := .of_forall (norm_sub_rev ..)
  exact h.smaller (by ugrow [e])

@[trans] lemma trans (h : Gap c x y) (g : Gap c y z) : Gap c x z := by
  apply Cut.down₂ h g
  have t : Ev (‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖) := .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [t]

instance : Trans (Gap (E := E) c) (Gap c) (Gap c) := ⟨trans⟩

lemma via (h : Gap c x y) (e : Ev (y = z)) : Gap c x z := h.trans (.eq e)

lemma pair {u v : Hy F} (h : Gap c x y) (g : Gap c u v) :
    Gap c (x, u) (y, v) := by
  apply Cut.down₂ h g
  change ‖(x - y, u - v)‖ ≲[Y] _
  vgrow []

lemma fst {p q : Hy (E × F)} (h : Gap c p q) : Gap c p.1 q.1 :=
  h.smaller <| show ‖(p - q).1‖ ≲[Y] _ by vgrow []

lemma snd {p q : Hy (E × F)} (h : Gap c p q) : Gap c p.2 q.2 :=
  h.smaller <| show ‖(p - q).2‖ ≲[Y] _ by vgrow []

lemma neg (h : Gap c x y) : Gap c (-x) (-y) := by
  have e : Ev (-x - -y = y - x) := .of_forall (neg_sub_neg ..)
  exact h.symm.smaller (by vgrow [e])

lemma add {u v : Hy E} (h : Gap c x y) (g : Gap c u v) :
    Gap c (x + u) (y + v) := by
  apply Cut.down₂ h g
  have e : Ev (x + u - (y + v) = (x - y) + (u - v)) := .of_forall (add_sub_add_comm ..)
  vgrow [e]

lemma sub {u v : Hy E} (h : Gap c x y) (g : Gap c u v) :
    Gap c (x - u) (y - v) := by simpa only [sub_eq_add_neg] using h.add g.neg

lemma norm (h : Gap c x y) : Gap c ‖x‖ ‖y‖ := by
  have e : Ev (‖‖x‖ - ‖y‖‖ ≤ ‖x - y‖) := .of_forall (abs_norm_sub_norm_le ..)
  exact h.smaller (by ugrow [e])

lemma bound {g : Y ≤ b} (h : Gap (fee g r) x y) : ‖x - y‖ ≲[b] r := h

lemma tiny {g : Y ≤ b} (h : Gap (small g) x y) : ‖x - y‖ ≺[b] 1 := h

lemma halo {g : Y ≤ b} (h : Gap (fee g r) x y) (hr : r ≺[b] 1) : x ≈₀ y := by
  change ‖x - y‖ ≺[Y] 1
  ugrow [g, h.bound, hr]

lemma exact_of_zero {g : Y ≤ b} (h : Gap (fee g 0) x y) : Ev (x = y) := by
  have e : Ev (‖x - y‖ = 0) := by ugrow [h.bound]
  exact e.mono fun h => sub_eq_zero.mp (norm_eq_zero.mp h)

lemma toll_self : Gap (toll ‖x - y‖) x y := Budget.Bound.refl _

lemma of_tiny (h : ‖x‖ ≺[Y] 1) : x ≈₀ 0 := by
  change ‖x - 0‖ ≺[Y] 1
  simpa only [sub_zero] using h

lemma tiny_zero (h : x ≈₀ 0) : ‖x‖ ≺[Y] 1 := by simpa only [sub_zero] using h.tiny

lemma lt (h : x ≈₀ y) (hr : Std YY r) (hp : Ev (0 < r)) : Ev (‖x - y‖ < r) :=
  OnPatch.small_lt h.tiny hr hp

lemma pos {x y : Hy ℝ} (h : x ≈₀ y) (l : 1 ≲[Y] y) (hy : Ev (0 < y)) : Ev (0 < x) := by
  vgrow [h.tiny, l, hy]

lemma nhds {p : Hy (E → Prop)} (h : ∀ y : Hy E, y ≈₀ x → Ev (p y)) :
    Ev (∀ᶠ y in 𝓝 x, p y) :=
  (OnPatch.of_ev (k := YY) h).nhds

omit [NormedAddCommGroup F] in
lemma germ {f g : Hy (E → F)} (h : ∀ y : Hy E, y ≈₀ x → Ev (f y = g y)) :
    Ev (f =ᶠ[𝓝 x] g) :=
  nhds (p := fun y => f y = g y) h

lemma segment [NormedSpace ℝ E] {a : Hy E} (hx : x ≈₀ a) (hy : y ≈₀ a)
    (hz : Ev (z ∈ segment ℝ x y)) : z ≈₀ a :=
  halo_segment hx.tiny hy.tiny hz

end Gap

def Lim (x : Hy E) := ‖x‖ ≲[Y] 1

namespace Lim

variable {x y : Hy E}

lemma bound (h : Lim x) : ‖x‖ ≲[Y] 1 := h
lemma real {x : Hy ℝ} (h : Lim x) : x ≲[Y] 1 := by vgrow [h.bound]

lemma const (x : E) : Lim x := (Std.const _).level_bound
lemma zero : Lim (E := E) 0 := const 0
lemma std (h : Std YY x) : Lim x := (h.map (‖·‖)).level_bound

lemma of_le (h : Lim r) (e : Ev (‖x‖ ≤ r)) : Lim x := by
  unfold Lim
  ugrow [h.real, e]

lemma pair {y : Hy F} (h : Lim x) (g : Lim y) : Lim (x, y) := by
  unfold Lim; vgrow [h.bound, g.bound]

lemma fst {p : Hy (E × F)} (h : Lim p) : Lim p.1 := by unfold Lim; vgrow [h.bound]
lemma snd {p : Hy (E × F)} (h : Lim p) : Lim p.2 := by unfold Lim; vgrow [h.bound]

lemma add (h : Lim x) (g : Lim y) : Lim (x + y) := by unfold Lim; vgrow [h.bound, g.bound]
lemma sub (h : Lim x) (g : Lim y) : Lim (x - y) := by unfold Lim; vgrow [h.bound, g.bound]

end Lim

lemma Gap.lim {x y : Hy E} (g : x ≈₀ y) (h : Lim y) : Lim x := by
  unfold Lim; vgrow! [g.tiny, h.bound]

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma Gap.map {x y : Hy E} (L : E →L[ℝ] F) (h : Gap c x y) : Gap c (L x) (L y) := by
  have e : Ev (L (x - y) = L x - L y) := .of_forall (map_sub ..)
  exact h.smaller (by vgrow [e])

/-! ## Plot calculus -/

/-- A map of halos with bounded jets. -/
structure Plot (k : ℕ) (a : Hy E) (f : Hy (E → F)) (d : Hy F) : Prop where
  order : 1 ≤ k
  base : f a ≈₀ d
  jet {x : Hy E} : x ≈₀ a → JetAt Y k 1 f x

variable {j k : ℕ} {a x y : Hy E} {f : Hy (E → F)} {d : Hy F}

namespace Plot

lemma lip (h : Plot k a f d) (hx : x ≈₀ a) (hy : y ≈₀ a) :
    ‖f x - f y‖ ≲[Y] ‖x - y‖ :=
  halo_lipschitz (fun _ g => (h.jet g).of_le (.of_forall h.order)) hx.tiny hy.tiny

lemma gap (h : Plot k a f d) (hx : x ≈₀ a) (hy : y ≈₀ a) (g : Gap c x y) :
    Gap c (f x) (f y) :=
  g.smaller (h.lip hx hy)

lemma halo (h : Plot k a f d) (hx : x ≈₀ a) : f x ≈₀ d :=
  (h.gap hx .refl hx).trans h.base

lemma lim (h : Plot k a f d) : Lim d := h.base.symm.lim (h.jet .refl).val

lemma source (h : Plot k a f d) (hx : x ≈₀ a) : Plot k x f d where
  order := h.order
  base := h.halo hx
  jet e := h.jet (e.trans hx)

lemma target {e : Hy F} (h : Plot k a f d) (g : d ≈₀ e) : Plot k a f e :=
  ⟨h.order, h.base.trans g, h.jet⟩

lemma image (h : Plot k a f d) : Plot k a f (f a) := h.target h.base.symm

lemma lower (h : Plot k a f d) (j : ℕ) (hj : j ≤ k := by decide) (hj' : 1 ≤ j := by decide) :
    Plot j a f d where
  order := hj'
  base := h.base
  jet e := (h.jet e).of_le (.of_forall hj)

lemma congr {g : Hy (E → F)} (h : Plot k a f d)
    (eq : ∀ x : Hy E, x ≈₀ a → Ev (g x = f x)) : Plot k a g d where
  order := h.order
  base := (Gap.eq (eq _ .refl)).trans h.base
  jet e := (h.jet e).congr (Gap.germ fun _ e' => eq _ (e'.trans e))

variable {e : Hy G}

lemma id (ha : Lim a) (k : ℕ) (hk : 1 ≤ k := by decide) : Plot k a (fun x => x) a where
  order := hk
  base := .refl
  jet e := .id (e.lim ha)

lemma const (hd : Lim d) (hk : 1 ≤ k := by decide) : Plot k a (fun _ => d) d where
  order := hk
  base := .refl
  jet _ := .const hd

lemma zero (hk : 1 ≤ k := by decide) : Plot k a (fun _ => (0 : F)) 0 :=
  const .zero hk

lemma andThen {g : Hy (F → G)} (h : Plot k a f d) (hg : Plot k d g e) :
    Plot k a (fun x => g (f x)) e where
  order := h.order
  base := hg.halo h.base
  jet u := (h.jet u).comp_left (hg.jet (h.halo u)) (.const k)

lemma map (L : F →L[ℝ] G) (h : Plot k a f d) : Plot k a (fun x => L (f x)) (L d) where
  order := h.order
  base := h.base.map L
  jet u := (h.jet u).map L

lemma pair {g : Hy (E → G)} (h : Plot k a f d) (hg : Plot k a g e) :
    Plot k a (fun x => (f x, g x)) (d, e) where
  order := h.order
  base := h.base.pair hg.base
  jet u := (h.jet u).prodMk (hg.jet u)

lemma fst {f : Hy (E → F × G)} {d : Hy (F × G)} (h : Plot k a f d) :
    Plot k a (fun x => (f x).1) d.1 :=
  h.map (.fst ℝ F G)

lemma snd {f : Hy (E → F × G)} {d : Hy (F × G)} (h : Plot k a f d) :
    Plot k a (fun x => (f x).2) d.2 :=
  h.map (.snd ℝ F G)

lemma add {g : Hy (E → F)} {d' : Hy F} (h : Plot k a f d) (hg : Plot k a g d') :
    Plot k a (fun x => f x + g x) (d + d') where
  order := h.order
  base := h.base.add hg.base
  jet u := (h.jet u).add (hg.jet u)

lemma sub {g : Hy (E → F)} {d' : Hy F} (h : Plot k a f d) (hg : Plot k a g d') :
    Plot k a (fun x => f x - g x) (d - d') where
  order := h.order
  base := h.base.sub hg.base
  jet u := (h.jet u).sub (hg.jet u)

protected lemma fderiv (h : Plot (k+1) a f d) (hk : 1 ≤ k := by decide) :
    Plot k a (fderiv ℝ f) (fderiv ℝ f a) where
  order := hk
  base := .refl
  jet u := (h.jet u).fderiv

lemma chord (h : Plot (k+1) a f d) (hk : 1 ≤ k := by decide) [CompleteSpace F] :
    Plot k (a, a) (SmoothBranching.chord f) (fderiv ℝ f a) where
  order := hk
  base := .eq (.of_forall (chord_diag ..))
  jet u := .chord fun _ hz => h.jet (u.fst.segment u.snd hz)

lemma dif (h : Plot k a f d) (hx : x ≈₀ a) : Ev (DifferentiableAt ℝ f x) :=
  (h.jet hx).cd.mono fun g => g.differentiableAt (by exact_mod_cast (Nat.ne_zero_of_lt h.order))

end Plot

lemma fine (b : Budget) : ∃ r : Hy ℝ, Ev (0 < r) ∧ r ≺[b] 1 := by
  obtain ⟨x, hx⟩ := b.proper
  exact ⟨|x|⁻¹, by ugrow [hx], by ugrow [hx]⟩

omit [NormedSpace ℝ E] in
lemma bound_germ (u v : Hy (E → ℝ)) (h : ∀ x : Hy E, x ≈₀ a → u x ≲[b] v x) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (∀ᶠ x in 𝓝 a, |u x| ≤ C * |v x|) := by
  obtain ⟨r, r0, hr⟩ := fine Y
  obtain ⟨C, hC, C0, e⟩ := b.uniform (fun x => ‖x - a‖ < r) u v fun x hx =>
    h x (show ‖x - a‖ ≺[Y] 1 by ugrow [hx, hr])
  refine ⟨C, by ugrow [hC], C0, ?_⟩
  filter_upwards [e, r0] with _ g p
  have t : ∀ᶠ x in 𝓝 a, ‖x - a‖ < r := by simp only [← dist_eq_norm]; exact Metric.ball_mem_nhds a p
  exact t.mono g

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma continuous_lip (h : ∀ x : Hy E, x ≈₀ a → ‖f x - f a‖ ≲[b] ‖x - a‖) :
    Ev (ContinuousAt f a) := by
  obtain ⟨C, -, -, e⟩ := bound_germ (fun x => ‖f x - f a‖) (fun x => ‖x - a‖) h
  filter_upwards [e] with _ g
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simp only [abs_norm] at g
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) g ?_
  simpa using ((show Tendsto (fun x => x) (𝓝 a) (𝓝 a) from tendsto_id).sub_const a).norm.const_mul C

open Module (finrank)
open Function (Injective Surjective)

lemma inv_inj [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : E →L[ℝ] F} (dim : finrank ℝ E = finrank ℝ F) (i : Injective L) : L.IsInvertible := by
  have j : Injective L.toLinearMap := i
  have s := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp j
  exact ⟨(LinearEquiv.ofBijective _ ⟨j, s⟩).toContinuousLinearEquiv, rfl⟩

lemma inv_bound [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : E →L[ℝ] F} (dim : finrank ℝ E = finrank ℝ F) {C : ℝ} (cp : 0 ≤ C)
    (i : ∀ x, ‖x‖ ≤ C * ‖L x‖) : L.IsInvertible ∧ ‖L.inverse‖ ≤ C := by
  have inv := inv_inj dim (L.antilipschitz_of_bound (K := ⟨C, cp⟩) i).injective
  refine ⟨inv, L.inverse.opNorm_le_bound cp (fun y => ?_)⟩
  have e := i (L.inverse y)
  rwa [inv.self_apply_inverse] at e

private lemma inv_dif {a : E} {f : E → F} {L : E →L[ℝ] F} {C : ℝ}
    (d : HasFDerivAt f L a) (h : ∀ᶠ x in 𝓝 a, ‖x - a‖ ≤ C * ‖f x - f a‖)
    (v : E) : ‖v‖ ≤ C * ‖L v‖ := by
  have t : Tendsto (fun c : ℝ => a + c⁻¹ • v) atTop (𝓝 a) := by
    have t : Tendsto (fun c : ℝ => c⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using (t.smul_const v).const_add a
  apply ge_of_tendsto ((d.lim_real v).norm.const_mul C)
  filter_upwards [t.eventually h, eventually_gt_atTop 0] with c hc p
  rw [norm_smul, mul_left_comm]
  rw [add_sub_cancel_left, norm_smul, norm_inv] at hc
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr p.ne')).mp hc

/-! ## Charts -/

structure Chart (k : ℕ) (a : Hy E) (f : Hy (E → F)) (d : Hy F) : Prop
    extends Plot k a f d where
  enough : 2 ≤ k
  limSource : Lim a
  dim : finrank ℝ E = finrank ℝ F
  reflect {x y : Hy E} {c : Cut} :
    x ≈₀ a → y ≈₀ a → Gap c (f x) (f y) → Gap c x y

namespace Chart

lemma colip (h : Chart k a f d) (hx : x ≈₀ a) (hy : y ≈₀ a) :
    ‖x - y‖ ≲[Y] ‖f x - f y‖ :=
  (h.reflect hx hy .toll_self).bound

lemma inj (h : Chart k a f d) (hx : x ≈₀ a) (hy : y ≈₀ a) (eq : Ev (f x = f y)) : Ev (x = y) :=
  (h.reflect (c := toll 0) hx hy (.eq eq)).exact_of_zero

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma unit (h : Chart k a f d) (hx : x ≈₀ a) : UnitOn Y (fderiv ℝ f x) := by
  obtain ⟨C, hC, C0, e⟩ := bound_germ (a := x) (fun y => ‖y - x‖) (fun y => ‖f y - f x‖)
    fun y hy => h.colip (hy.trans hx) hx
  have t : Ev ((fderiv ℝ f x).IsInvertible ∧ ‖(fderiv ℝ f x).inverse‖ ≤ C) := by
    filter_upwards [e, h.dif hx, C0] with _ g h' cp
    simp only [abs_norm] at g
    exact inv_bound h.dim cp.le (inv_dif h'.hasFDerivAt g)
  obtain ⟨h₁,h₂⟩ := ev_and.mp t
  exact ⟨h₁, by ugrow [h₂, hC]⟩

variable {z : Hy F}

lemma surj (h : Chart k a f d) (hz : z ≈₀ d) : ∃ x : Hy E, x ≈₀ a ∧ Ev (f x = z) := by
  let := FiniteDimensional.complete ℝ E
  have hr := (h.base.trans hz.symm).tiny
  have halo : ∀ x : Hy E, ‖x - a‖ ≲[Y] ‖f a - z‖ → x ≈₀ a :=
    fun x hx => show ‖x - a‖ ≺[Y] 1 by ugrow [hx, hr]
  obtain ⟨x, hx, g, -⟩ := (h.unit .refl).solve (f := fun x => f x - z) (f' := fderiv ℝ f)
    (y := a) (.refl _) fun x hx => by
      have e := halo x hx
      exact ⟨(h.dif e).mono fun t => t.hasFDerivAt.sub_const _,
        (Plot.fderiv (h.lower 2 h.enough)).halo e⟩
  exact ⟨x, halo x g, hx.mono sub_eq_zero.mp⟩

end Chart

/-- Inverse near an anchor: choose a closest preimage (unique on halos). -/
def back (a : E) (f : E → F) (z : F) : E :=
  Classical.epsilon fun x => f x = z ∧ ∀ y, f y = z → ‖x - a‖ ≤ ‖y - a‖

namespace Chart

variable {z : Hy F}

lemma left (h : Chart k a f d) (hx : x ≈₀ a) : Ev (back a f (f x) = x) := by
  have e : Ev (∀ y, f y = f x → ‖y - a‖ ≤ ‖x - a‖ → y = x) := by
    rw [ev_forall]; intro y
    rw [ev_imp]; intro hy
    rw [ev_imp]; intro m
    exact h.inj (show ‖y - a‖ ≺[Y] 1 by ugrow [hx.tiny, m]) hx hy
  filter_upwards [e] with _ g
  have t : f (back a f (f x)) = f x ∧
      ∀ y, f y = f x → ‖back a f (f x) - a‖ ≤ ‖y - a‖ := by
    refine Classical.epsilon_spec (p := fun b => f b = f x ∧ ∀ y, f y = f x → ‖b - a‖ ≤ ‖y - a‖)
      ⟨x, rfl, fun y e => ?_⟩
    by_contra! l
    exact l.ne (congrArg (fun y => ‖y - a‖) (g y e l.le))
  exact g _ t.1 (t.2 _ rfl)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma inverse_at (h : Chart k a f d) (hz : z ≈₀ d) :
    back a f z ≈₀ a ∧ Ev (f (back a f z) = z) := by
  obtain ⟨x,hx,e⟩ := h.surj hz
  have l := h.left hx
  have l' : Ev (back a f z = x) := filter_all _ => by rw [← ¡e]; exact ¡l
  exact ⟨(Gap.eq l').trans hx, filter_all _ => by rw [¡l']; exact ¡e⟩

lemma home (h : Chart k a f d) (hz : z ≈₀ d) : back a f z ≈₀ a :=
  (h.inverse_at hz).1

lemma right (h : Chart k a f d) (hz : z ≈₀ d) : Ev (f (back a f z) = z) :=
  (h.inverse_at hz).2

lemma back_gap (h : Chart k a f d) (hz : z ≈₀ d) {w : Hy F} (hw : w ≈₀ d) (g : Gap c z w) :
    Gap c (back a f z) (back a f w) :=
  h.reflect (h.home hz) (h.home hw) <|
    (Gap.eq (h.right hz)).trans (g.trans (Gap.eq (h.right hw)).symm)

end Chart

open ContinuousLinearMap

private lemma residual_fderiv {a : E} {f : E → F} (h : DifferentiableAt ℝ f a) (z : F) :
    (fderiv ℝ (fun p : F × E => f p.2 - p.1) (z,a)) ∘L inr ℝ F E = fderiv ℝ f a := by
  have df := (h.hasFDerivAt.comp (z,a) (snd ℝ F E).hasFDerivAt).sub (fst ℝ F E).hasFDerivAt
  have df' : HasFDerivAt (fun p : F × E => f p.2 - p.1) _ (z,a) := df
  rw [df'.fderiv]
  ext
  simp

lemma Chart.inverse [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Chart k a f d) :
    Chart k d (back a f) a where
  order := h.order
  enough := h.enough
  base := h.home .refl
  limSource := h.lim
  dim := h.dim.symm
  reflect hz hw g :=
    (Gap.eq (h.right hz)).symm.trans
      ((h.gap (h.home hz) (h.home hw) g).via (h.right hw))
  jet {z} hz := by
    let := FiniteDimensional.complete ℝ E
    let := FiniteDimensional.complete ℝ F
    have hx := h.home hz
    have hi := Plot.id (h.lim.pair h.limSource) k h.order
    have res := ((hi.snd.andThen h.toPlot).sub hi.fst).jet (hz.pair hx)
    have t := res.implicit (g := back a f) h.order
      ((h.unit hx).congr ((h.dif hx).mono fun e => (residual_fderiv e z).symm))
      (continuous_lip (b := Y) fun w hw => (h.back_gap (hw.trans hz) hz .toll_self).bound)
      (Gap.nhds (p := fun w => f (back a f w) - w = 0) fun w hw =>
        (h.right (hw.trans hz)).mono sub_eq_zero.mpr)
    exact (t.add (.const (hx.lim h.limSource))).congr
      (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

/-! ## Small-error perturbations of charts -/

lemma absorb {s : Hy ℝ} (hr : r ≺[b] s)
    (h : JetAt b k r f x) : JetAt Y k s f x :=
  ⟨h.cd, by ugrow [hr, h.bound]⟩

lemma charge {g : Hy (E → F)} (hf : JetAt b k r f x)
    (he : JetAt b k r (fun x => g x - f x) x) : JetAt b k r g x :=
  (he.add hf).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma segment_chord [CompleteSpace F]
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → JetAt b 1 r f z) :
    Ev (chord f (x,y) (x-y) = f x - f y) := by
  have g : Ev (∀ z ∈ segment ℝ x y, ContDiffAt ℝ 1 f z) := by
    rw [ev_forall]; intro z; rw [ev_imp]
    intro hz; simpa using (h z hz).cd
  exact g.mono chord_apply_sub

lemma segment_cost [CompleteSpace F]
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → JetAt b 1 r f z) :
    ‖f x - f y‖ ≲[b] r * ‖x - y‖ := by
  vgrow [segment_chord h, (JetAt.chord (k := 0) h).val]

lemma Plot.perturb {g : Hy (E → F)} (h : Plot k a f d) (hb : Y ≤ b) (hr : r ≺[b] 1)
    (he : ∀ x : Hy E, x ≈₀ a → JetAt b k r (fun x => g x - f x) x) :
    Plot k a g d where
  order := h.order
  base := Gap.trans (show g a ≈₀ f a from Gap.halo (g := hb) (he a .refl).val hr) h.base
  jet hx := charge (h.jet hx) (absorb hr (he _ hx))

lemma Chart.perturb [CompleteSpace F] {g : Hy (E → F)} (h : Chart k a f d)
    (hb : Y ≤ b) (hr : r ≺[b] 1)
    (he : ∀ x : Hy E, x ≈₀ a → JetAt b k r (fun x => g x - f x) x) :
    Chart k a g d where
  toPlot := h.toPlot.perturb hb hr he
  enough := h.enough
  limSource := h.limSource
  dim := h.dim
  reflect {x y} _ hx hy e := by
    have cost := segment_cost (x := x) (y := y) fun z hz =>
      (he _ (hx.segment hy hz)).of_le (.of_forall h.order)
    have t : Ev (‖f x - f y‖ ≤ ‖g x - g y‖ + ‖g x - f x - (g y - f y)‖) :=
      filter_all _ => by
        rw [sub_sub_sub_comm]
        simpa only [sub_sub_cancel] using norm_sub_le (g x - g y) (g x - g y - (f x - f y))
    exact e.smaller (by ugrow [cost, hb, hr, t, h.colip hx hy])

/-! ## Plots from standard shadows or converging families -/

omit [NormedSpace ℝ E] in
lemma near_std (ha : Std YY a) : NearStd YY a x ↔ x ≈₀ a := by
  rw [NearStd.iff_dist ha]
  simp only [dist_eq_norm]
  rfl

omit [NormedSpace ℝ E] in
lemma Gap.near (h : x ≈₀ a) (ha : Std YY a) : NearStd YY a x :=
  (near_std ha).mpr h

omit [NormedSpace ℝ E] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.NearStd.bvp (h : NearStd YY a x) : x ≈₀ a :=
  (near_std h.std).mp h

omit [NormedSpace ℝ E] in
lemma Gap.fiber (h : x ≈₀ a) (ha : Std YY a) : Ev (Tendsto @x (onFiber YY) (𝓝 a)) :=
  (fiber_nhds ha).mpr (h.near ha).close

lemma Lim.shadow [FiniteDimensional ℝ E] (h : Lim x) :
    ∃ a : Hy E, Std YY a ∧ x ≈₀ a := by
  let := FiniteDimensional.proper_real E
  obtain ⟨a,h⟩ := NearStd.of_bounded h.bound
  exact ⟨a,h.std,h.bvp⟩

lemma fiber_halo : InHalo YY (onFiber YY) (α := UIdx) inferInstance := by
  refine ⟨std_onFiber, (fiber_near std_onFiber).mp ?_⟩
  exact .of_forall (by intro; exact tendsto_id)

lemma Plot.std (ha : Std YY a) (hf : Std YY f)
    (h : Ev (ContDiffAt ℝ k f a)) (hk : 1 ≤ k := by decide) :
    Plot k a f (f a) where
  order := hk
  base := .refl
  jet hx := ((hx.near ha).nearJet (.const _) hf h).jet

lemma Plot.fiber {g : Hy (E → F)} (ha : Std YY a) (hg : Std YY g)
    (h : Ev (TendsCAt k (onFiber YY) @f g a)) (hk : 1 ≤ k := by decide) :
    Plot k a f (g a) := by
  have aux (x : Hy E) (hx : x ≈₀ a) : NearStdJet YY k g a f x :=
    fiber_halo.nearJet (.const _) (.const @f) hg (hx.near ha) h
  exact ⟨hk, (aux a .refl).value.bvp, fun hx => (aux _ hx).jet⟩

lemma Lim.plot [FiniteDimensional ℝ E] (ha : Lim a)
    {f : E → F} (k : ℕ) (h : ContDiff ℝ k f) (hk : 1 ≤ k := by decide) :
    Plot k a f (f a) := by
  obtain ⟨a₀,ha₀,e⟩ := ha.shadow
  exact ((Plot.std ha₀ (.const f) (.of_forall h.contDiffAt) hk).source e).image

/-! ## Positive units -/

structure Clear (r : Hy ℝ) : Prop where
  pos : Ev (0 < r)
  unit : r ≐[Y] 1

namespace Clear

variable {s : Hy ℝ}

lemma ne (h : Clear r) : Ev (r ≠ 0) := h.pos.mono fun p => p.ne'
lemma lim (h : Clear r) : Lim r := by unfold Lim; vgrow [h.unit]

lemma std (h : Std YY r) (hp : Ev (0 < r)) : Clear r :=
  ⟨hp, (NearStd.refl h).order_one (hp.mono fun p => p.ne')⟩

lemma const (r : ℝ) (hp : 0 < r := by positivity) : Clear r :=
  std (.const _) (.of_forall hp)

lemma of_halo (h : Clear r) (g : s ≈₀ r) : Clear s :=
  ⟨g.pos h.unit.2 h.pos, by vgrow [h.unit, g.tiny]⟩

lemma mul (h : Clear r) (g : Clear s) : Clear (r * s) :=
  ⟨filter_all _ => mul_pos ¡h.pos ¡g.pos, by ugrow [h.unit, g.unit]⟩

lemma inv (h : Clear r) : Clear r⁻¹ :=
  ⟨filter_all _ => inv_pos.mpr ¡h.pos, by ugrow [h.unit]⟩

lemma div (h : Clear r) (g : Clear s) : Clear (r / s) :=
  ⟨filter_all _ => div_pos ¡h.pos ¡g.pos, by ugrow [h.unit, g.unit]⟩

lemma plot (hr : Clear r) {f : ℝ → E} (k : ℕ) (h : ∀ x, 0 < x → ContDiffAt ℝ k f x)
    (hk : 1 ≤ k := by decide) : Plot k r f (f r) := by
  obtain ⟨r₀,h₀,e⟩ := hr.lim.shadow
  exact ((Plot.std h₀ (.const f) ((hr.of_halo e.symm).pos.mono (h _)) hk).source e).image

lemma log_plot (hr : Clear r) (k : ℕ) (hk : 1 ≤ k := by decide) :
    Plot k r Real.log (Real.log r) :=
  hr.plot _ (fun _ hx => Real.contDiffAt_log.mpr hx.ne') hk

lemma log (hr : Clear r) : Lim (Real.log r) := (hr.log_plot 1).lim

end Clear

lemma Lim.exp_plot (h : Lim r) (k : ℕ) (hk : 1 ≤ k := by decide) :
    Plot k r Real.exp (Real.exp r) :=
  h.plot k Real.contDiff_exp hk

lemma Lim.exp (h : Lim r) : Clear (Real.exp r) := by
  obtain ⟨r₀,h₀,e⟩ := h.shadow
  exact (Clear.std (h₀.map Real.exp) (.of_forall (Real.exp_pos _))).of_halo
    (((Lim.std h₀).exp_plot 1).halo e)

end BVP

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
