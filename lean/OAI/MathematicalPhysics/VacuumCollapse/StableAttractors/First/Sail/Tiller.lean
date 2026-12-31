module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Colors
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Shoal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

/-!
# Corrected force equation

Taking the derivative of `ang (ang p + bowsprit)` against the actual
direction flow yields the macro force modulo good terms. Indeed, the
correction transported by macro velocity offsets the force fluctuation;
using actual velocity instead is a matched key×jet error, as is
differentiating vertically against actual force. Also harmless are the
force nonlinearities and the normalization back to unit momentum.

All in the `W` world coordinates; rearrangement to port coordinates in
the final rigging step. Outline:

* Direction flow (`paddle`: speeds horizontal and vertical).
* Soft-background quantities.
* Switching from background to actual metric: good changes of
  coefficients, even with key costs. `forceline`: force residual
  good, leaving `mainForce` to be cancelled by the correction.
* Easy oscillation estimates on changes of quantities linear in
  metric derivatives (as needed for redshift and spin).
* `ticket`: the format in which we'll combine main force
  and transport symbols. The frozen Ricci term is good.
* Assembly as sum of corrections `shift`; each cancels a
  `forcePiece`, via matching transport ticket and symbol identity.
  `balance`: the total (`bowsprit`) cancels the force difference.
* Restoring unit length; `drift_good` and `heading_good` are the
  final good-error estimates needed for the ray comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section

open scoped Est TensRing VDom
open Set Filter
open scoped Accelerate
attribute [local instance] Run.curr

/-! ## Direction flow -/

section
variable (m : Met) (x : X 4) (n : X 3)

def speed := course (m x, n)

/-- Unprojected force covector. -/
def row : X 4 := fun k =>
  dollar (m x, n) * (pd k m x).bil (speed m x n) (speed m x n)

/-- Vertical speed in the momentum sphere. -/
def force := flap n (row m x n)

theorem force_eq (l) :
    force m x n l =
      ∑ k, ∑ i, ∑ j, coin (m x, n) l k i j * pd k m x i j := by
  rw [force, ← flap_sum]
  unfold row speed coin Mat.bil
  tens_ring

theorem force_tangent (h : len n = 1) :
    n ⬝ᵥ force m x n = 0 := by
  have e := dot_of_mem_shell (show n ∈ shell 3 from h)
  simp [force, flap_apply, dotProduct_sub, dotProduct_smul, e]

end

def head (y : W) := ang y.2

/-- Ray vector field on directions (homogeneous extension). -/
def paddle (m : Met) (y : W) : W :=
  (speed m y.1 (head y), len y.2 • force m y.1 (head y))

theorem paddle_head (m : Met) {y : W} (hy : y.2 ≠ 0) :
    fderiv ℝ head y (paddle m y) = force m y.1 (head y) := by
  change fderiv ℝ (ang ∘ Prod.snd) _ _ = _
  rw [fderiv_comp _ (differentiableAt_ang hy) differentiableAt_snd, fderiv_snd]
  change fderiv ℝ ang y.2 (len y.2 • _) = _
  rw [map_smul, fderiv_ang hy, smul_inv_smul₀ (len_ne_zero.mpr hy)]
  exact tanPart_of_dot (force_tangent _ _ _ (len_ang hy))

/-! ## The soft background -/

private theorem dcourse : COn 2 course face := fun _ h => (course_reg h).lower le_top

private theorem dcoin (l k i j) : COn 2 (fun d => coin d l k i j) face :=
  fun _ h => (coin_reg h _ _ _ _).lower le_top

private def peso (i j : Fin 4) (d : Drum) :=
  dollar d * course d i * course d j

private theorem dpeso (i j) : COn 2 (peso i j) face := by
  intro d h
  apply CAt.lower _ (show (2 : ℕ∞) ≤ ⊤ from le_top)
  unfold peso; est [dollar_reg h, course_reg h]

private theorem row_write (m : Met) (x n k) :
    row m x n k = ∑ i, ∑ j, peso i j (m x, n) * pd k m x i j := by
  unfold row speed peso Mat.bil
  tens_ring

variable [Run] [Ride] {y : ℋ W}

theorem soft_snd : Soft (fun y => y.2) := by
  refine ⟨fun _ => Ev.all differentiableAt_snd,
    ⟨fun t => Scale.Bd.zero_iff.mpr (beach t).safe.dom, ?_⟩, ?_⟩
  · intro t u; vdom [(beach t).ptiny, (beach u).ptiny]
  · intro i
    simp only [pd, fderiv_snd]
    exact (flat _).mild

theorem head_soft : Soft head :=
  soft_snd.smooth (fun _ e => contDiffAt_ang e) (fun t => (beach t).safe)

theorem soft_len : Soft (fun y => len y.2) :=
  soft_snd.smooth (fun _ h => contDiffAt_len h) (fun t => (beach t).safe)

theorem Beach.head_reg (hy : Beach y) : Ev (CAt ⊤ head y) := by
  evt [hy.safe.mem] with h
  exact (contDiffAt_ang h).comp _ contDiffAt_snd

theorem Beach.head_safe (hy : Beach y) : Safe {(0 : X 3)}ᶜ (head y) :=
  (Gauge.Safe.of_compact (isCompact_shell 3) hy.arrow).mono fun _ => ne_zero_of_mem_shell

variable [Cut] [Stage] [Cylinder]

theorem chart_soft : Soft baseDrum := still_base.soft.pair head_soft

theorem bg_soft {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Drum → E} (d : COn 2 u face) : Soft (fun y => u (baseDrum y)) :=
  chart_soft.smooth (d.lower (by decide)) fun t => (beach t).chart

theorem grad_base_soft (k) : Soft (fun y => pd k base y.1) :=
  (still_base.pd k).soft

theorem pd_soft (k i j) : Soft (fun y => pd k base y.1 i j) :=
  ((grad_base_soft k).apply i).apply j

theorem soft_base_force : Soft (fun y => force base y.1 (head y)) := by
  refine Soft.pi fun l => ?_
  simp only [force_eq]
  exact Soft.sum _ fun k _ => Soft.sum _ fun i _ => Soft.sum _ fun j _ =>
    (bg_soft (dcoin l k i j)).mul (pd_soft k i j)

/-! ## Switching to the actual metric -/

section
variable [GaugeLine]

def hullDrum : ℋ (W → Drum) := fun y => (hull y.1, head y)

theorem hullDrum_good : Good (fun y => hullDrum y - baseDrum y) := by
  have g : Good (fun y => hull y.1 - base y.1) := by
    refine Good.pi fun i => Good.pi fun j => ?_
    refine (spray_splash i j).key.good.congr fun y hy => ?_
    evt [hy.halo.splash_eq i j] with e; rw [inv_mul_cancel_left₀ N.pos.ne', e]; rfl
  simp only [hullDrum, head, baseDrum, Prod.mk_sub_mk, sub_self]
  exact g.pair good_zero

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {u : Drum → E} {f : ℋ (W → ℝ)}

theorem changed (d : COn 2 u face) :
    Good (fun y => u (hullDrum y) - u (baseDrum y)) :=
  hullDrum_good.smooth_pair chart_soft d (fun t => (beach t).chart)

/-- A change in a smooth coefficient, even multiplied by N times a key,
is good. Indeed the change factors (softly) through the metric increment;
N times the latter is a jet. -/
theorem Key.bulk (h : Key f) (d : COn 2 u face) :
    Good (fun y => (N.val * f y) • (u (hullDrum y) - u (baseDrum y))) := by
  have r : Good (fun y => (N.val * f y) • (hullDrum y - baseDrum y)) := by
    simp only [hullDrum, head, baseDrum, Prod.mk_sub_mk, sub_self, Prod.smul_mk, smul_zero]
    refine Good.pair (Good.pi fun i => Good.pi fun j => ?_) good_zero
    refine (h.pair (spray_splash i j)).congr fun y hy => ?_
    evt [hy.halo.splash_eq i j] with e
    simp only [e, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  obtain ⟨p, v, e⟩ := hullDrum_good.slope chart_soft d (fun t => (beach t).chart)
  refine (v.eval_good r).congr_germ fun t => ?_
  evt [e t] with e
  filter_upwards [e] with x hx
  rw [map_smul, hx]

end

theorem change_key {u : Drum → ℝ} (d : COn 2 u face) :
    Key (fun y => u (hullDrum y) - u (baseDrum y)) := by
  refine ⟨changed d, fun h => (h.key.bulk d).congr fun _ _ => Ev.all ?_⟩
  intro; rw [mul_inv_cancel_left₀ N.pos.ne', smul_eq_mul, mul_comm]

theorem speed_soft : Soft (fun y => speed hull y.1 (head y)) :=
  (changed dcourse).restore (bg_soft dcourse)

theorem Key.hull_pd {f : ℋ (W → ℝ)} (h : Key f) (k i j) :
    Good (fun y => f y * pd k hull y.1 i j) := by
  have a := h.good.mul (pd_soft k i j)
  have b := h.pair (spray_pd k i j)
  refine (a.add b).congr fun y hy => ?_
  evt [hy.halo.diff_eq k i j] with e
  rw [e, mul_add]

theorem Key.force {f : ℋ (W → ℝ)} (h : Key f) (l) :
    Good (fun y => f y * force hull y.1 (head y) l) := by
  simp only [force_eq, Finset.mul_sum]
  refine Good.sum _ fun k _ => Good.sum _ fun i _ => Good.sum _ fun j _ => ?_
  have d := dcoin l k i j
  have c := (changed d).restore (bg_soft d)
  exact (c.mul_good (h.hull_pd k i j)).congr fun _ _ => Ev.all (mul_left_comm ..)

/-- Principal part of the force. -/
def mainForce [Cur] (l : Fin 3) (y : W) :=
  ∑ k, ∑ i, ∑ j, coin (baseDrum y) l k i j * pd k (splash i j) y.1

/-- Force residual after removing background and principal part.
A changed coefficient times rough derivative is good by jet products. -/
private theorem forceline (l) :
    Good (fun y =>
      force hull y.1 (head y) l - force base y.1 (head y) l - mainForce l y) := by
  simp only [force_eq, mainForce, ← Finset.sum_sub_distrib]
  refine Good.sum _ fun k _ => Good.sum _ fun i _ => Good.sum _ fun j _ => ?_
  refine ((change_key (dcoin l k i j)).hull_pd k i j).congr fun y hy => ?_
  evt [hy.halo.diff_eq k i j] with e
  rw [e]
  unfold hullDrum baseDrum head
  ring

/-! ## Oscillation estimates for linear functions of metric derivatives -/

open Ride ContinuousLinearMap

theorem pd_osc (k) :
    Osc (fun t => pd k hull (z t).1 - pd k base (z t).1) := by
  refine Osc.pi fun i => Osc.pi fun j => ?_
  have h := (spray_pd k i j).osc tiny_zero
  refine h.congr fun t => ?_
  evt [(beach t).halo.diff_eq k i j] with e
  simp [e, path]

theorem strain_osc {u : Drum → (Fin 4 → Mat 4) →L[ℝ] ℝ} {S : Set Drum}
    (d : COn 2 u S) (s : ∀ t : ℋ I, Safe S (baseDrum (z t))) :
    Osc (fun t => u (hullDrum (z t)) (fun k => pd k hull (z t).1) -
      u (baseDrum (z t)) (fun k => pd k base (z t).1)) := by
  have a := chart_soft.smooth (d.lower (by decide : (1 : ℕ∞) ≤ 2)) s
  have b := hullDrum_good.smooth_pair chart_soft d s
  have c : Soft (fun y k => pd k base y.1) := Soft.pi grad_base_soft
  have k : Osc (fun t => (fun k => pd k hull (z t).1) - (fun k => pd k base (z t).1)) :=
    Osc.pi pd_osc
  refine (((b.restore a).val.eval_osc k).add (b.eval c).val.osc).congr fun _ => Ev.all ?_
  intro
  rw [map_sub, sub_apply]
  abel

private theorem linear_osc {u : Drum → ℝ} (d : COn 2 u face) (k i j) :
    Osc (fun t =>
      u (hullDrum (z t)) * pd k hull (z t).1 i j - u (baseDrum (z t)) * pd k base (z t).1 i j) := by
  let p : (Fin 4 → Mat 4) →L[ℝ] ℝ :=
    (proj j : X 4 →L[ℝ] ℝ).comp ((proj i : Mat 4 →L[ℝ] X 4).comp (proj k))
  exact strain_osc (u := fun w => u w • p) (fun w h => (d w h).smul contDiffAt_const)
    (fun t => (beach t).chart)

theorem row_osc (k : Fin 4) : Osc (fun t =>
    row hull (z t).1 (head (z t)) k - row base (z t).1 (head (z t)) k) := by
  simp only [row_write, ← Finset.sum_sub_distrib]
  exact Osc.sum _ fun i _ => Osc.sum _ fun j _ => linear_osc (dpeso i j) k i j

theorem force_osc :
    Osc (fun t => force hull (z t).1 (head (z t)) - force base (z t).1 (head (z t))) := by
  refine Osc.pi fun l => ?_
  simp only [Pi.sub_apply, force_eq, ← Finset.sum_sub_distrib]
  exact Osc.sum _ fun k _ => Osc.sum _ fun i _ => Osc.sum _ fun j _ =>
    linear_osc (dcoin l k i j) k i j

theorem force_mild : Mild (fun t => force hull (z t).1 (head (z t))) := by
  simpa using force_osc.mild.add soft_base_force.val.mild

end

/-! ## Symbol tickets -/

def spot (i j : Fin 4) : Mat 4 :=
  fun u v => (if i = u ∧ j = v then 2⁻¹ else 0) + (if i = v ∧ j = u then 2⁻¹ else 0)

omit [Run] [Ride] [Cut] [Stage] [Cylinder] in
theorem spot_symm (i j) : (spot i j).Symm := fun _ _ => add_comm ..

section
omit [Ride]
variable [Cur] (y : W)

/-- Quantization of i times a symbol with a symmetric tensor argument,
applied to the metric increment (using symmetrized matrix units `spot`). -/
def ticket (Q : X 4 → Mat 4 → ℝ) :=
  ∑ i, ∑ j, op Complex.I (fun ξ => Q ξ (spot i j)) (splash i j) y.1

variable (Q R : X 4 → Mat 4 → ℝ)

theorem ticket_congr {Q R}
    (e : ∀ ξ h, Mat.Symm h → Q ξ h = R ξ h) :
    ticket y Q = ticket y R := by
  unfold ticket; simp_rw [fun ξ i j => e ξ _ (spot_symm i j)]

theorem ticket_add :
    ticket y (fun ξ h => Q ξ h + R ξ h) = ticket y Q + ticket y R := by
  simp [ticket, op_add, Finset.sum_add_distrib]

theorem ticket_sub :
    ticket y (fun ξ h => Q ξ h - R ξ h) = ticket y Q - ticket y R := by
  simp [ticket, op_sub, Finset.sum_sub_distrib]

theorem ticket_mul (a : ℝ) :
    ticket y (fun ξ h => a * Q ξ h) = a * ticket y Q := by
  simp [ticket, op_scale, Finset.mul_sum]

theorem ticket_sum {α : Type} (s : Finset α) (F : α → X 4 → Mat 4 → ℝ) :
    ticket y (fun ξ h => ∑ i ∈ s, F i ξ h) = ∑ i ∈ s, ticket y (F i) := by
  simp only [ticket, op_sum]
  symm; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem ticket_entry (s : swell.Symm) (L : Scalar) (i j) :
    ticket y (fun ξ h => h i j * L ξ) = op Complex.I L (splash i j) y.1 := by
  have e : splash j i = splash i j := funext fun _ => s _ _ _
  simp only [ticket, op_scale]
  simp only [spot, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero, e]
  ring

/-- Transfer assumption for one derivative (with a tensor entry). -/
def Fork (L : Scalar) : Prop :=
  ∀ k i j, ticket y (fun ξ h => L ξ * (ξ k * h i j)) =
    op 1 L (pd k (splash i j)) y.1

theorem ticket_churnSymbol (L : Scalar) (h : Fork y L) (i j l) :
    ticket y (fun ξ g => L ξ * churnSymbol ξ g i j l) =
      op 1 L (churn i j l) y.1 := by
  unfold Fork at h; unfold churn
  simp only [churnSymbol, mul_sub, mul_add, ticket_sub, ticket_add, h, op_feed_sub, op_feed_add]

/-- The current differs from the frozen prescription by the
commutator `snag` with the (extended) background inverse metric. -/
theorem ticket_currentSymbol (L : Web) (h : Fork y (L y)) (k i j) :
    ticket y (fun ξ g => L y ξ * currentSymbol (pier y.1) ξ g k i j) =
      castoff 1 L (current k i j) y + ∑ l, snag 1 L (fun x => pier x k l) (churn i j l) y := by
  unfold currentSymbol snag castoff current
  simp only [Finset.mul_sum, ticket_sum, op_feed_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_left_comm _ (pier y.1 k l), ticket_mul, ticket_churnSymbol y _ h]
  ring

end

open Rack

section
variable [Rack] {L : ℋ Web} (w : Weave L)
include w

theorem fork_pd (k i j) (hy : Beach y) :
    Ev (op Complex.I (fun ξ => ξ k * L y ξ) (splash i j) y.1 =
      castoff 1 L (pd k (splash i j)) y) := by
  have f := splash_fabric i j
  evt [w.spool hy, f.feed, f.differentiable le_high, (pd_splash_fabric k i j).feed]
    with h a d p
  rw [castoff, op_pd h a d _ _ _ p, one_mul]; rfl

theorem fork (hy : Beach y) : Ev (Fork y (L y)) := by
  simp only [Fork, Ev.forall_finite]
  intro k i j
  evt [fork_pd w k i j hy, swell_symm] with e s
  refine Eq.trans ?_ e
  rw [← ticket_entry y s]
  exact ticket_congr y (fun _ _ _ => by ring)

/-- Quantization commutes with the variable-coefficient divergence
up to precisely the current commutator. -/
theorem ticket_div (s k i j) (hy : Beach y) :
    Ev (P⁻¹ * (ticket y (fun ξ g => L y ξ *
      (ξ s * currentSymbol (pier y.1) ξ g k i j)) -
      castoff (-Complex.I) L (pd s (current k i j)) y) =
      ∑ l, snag 1 (teeth s L) (fun x => pier x k l) (churn i j l) y) := by
  evt [fork (w.toothed s) hy, exchange w (current_fabric k i j) hy (-Complex.I) (by decide) s, ppos]
    with f d p
  rw [d, neg_mul, Complex.I_mul_I, neg_neg, mul_sub,
    inv_mul_cancel_left₀ p.ne', sub_eq_iff_eq_add', ← ticket_currentSymbol _ _ f, ← ticket_mul]
  exact ticket_congr _ fun _ _ _ => by unfold teeth; ring

variable [GaugeLine]

theorem div_good (s k i j) :
    Good (fun y => width * (P⁻¹ * (ticket y (fun ξ g => L y ξ *
      (ξ s * currentSymbol (pier y.1) ξ g k i j)) -
      castoff (-Complex.I) L (pd s (current k i j)) y))) := by
  refine (Good.sum Finset.univ fun l _ =>
    snag_good (w.toothed s) (slack_pier k l) ((churn_fabric i j l).lower (by decide))
      (spray_churn i j l) 1).congr fun y hy => ?_
  evt [ticket_div w s k i j hy] with e
  rw [e, Finset.mul_sum]

/-- Ricci ticket is good, via commutation (`div_good`) and stable
means of Ricci flux divergence (`torrent_good`). -/
theorem torrentSymbol_good (i j) :
    Good (fun y => width * (P⁻¹ * ticket y (fun ξ g =>
      L y ξ * torrentSymbol (baseDrum y).1.inv ξ g i j))) := by
  have d := Good.sum Finset.univ fun k _ =>
    (div_good w j k k i).sub (div_good w k k j i)
  have t := (soft_const narrow).mul_good (torrent_good w (-Complex.I) i j)
  refine (d.add t).congr fun y hy => ?_
  evt [pier_eq hy.halo] with e
  rw [show (baseDrum y).1.inv = pier y.1 from e.symm]
  unfold torrentSymbol torrent castoff
  simp only [Finset.mul_sum, mul_sub, ticket_sum, ticket_sub, op_feed_sum,
    op_feed_sub, Finset.sum_sub_distrib]
  ring

end

/-! ## Assembling corrections -/

variable [GaugeLine]

/-- A good correction f whose derivative along actual rays cancels
g modulo good errors. We also carry its regularity. -/
structure Cancels (f g : ℋ (W → ℝ)) : Prop where
  reg {y : ℋ W} : Beach y → Ev (CAt high f y)
  good : Good f
  error : Good (fun y => fderiv ℝ f y (paddle hull y) + g y)

namespace Cancels

variable {f g f' g' : ℋ (W → ℝ)}

theorem adjust (h : Cancels f g) (k : Good (fun y => g' y - g y)) :
    Cancels f g' :=
  ⟨h.reg, h.good, (h.error.add k).congr fun _ _ => Ev.all (by intro; abel)⟩

theorem fuse {α : Type} {s : ℋ (Finset α)} {p q : ℋ (α → W → ℝ)}
    (hs : Bound (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ α, Ev (i ∈ s) → Cancels (p i) (q i)) :
    Cancels (fun y => ∑ i ∈ s, p i y) (fun y => ∑ i ∈ s, q i y) := by
  have d {y : ℋ W} (hy : Beach y) : Ev (∀ i ∈ s, CAt high (p i) y) := by
    simp only [Ev.forall_iff, Ev.imp_iff]; exact fun i hi => (h i hi).reg hy
  let e : ℋ (α → W → ℝ) := fun i y => fderiv ℝ (p i) y (paddle hull y) + q i y
  refine ⟨fun hy => (d hy).mono fun u => ContDiffAt.sum u,
    good_sum hs (fun i hi => (h i hi).good),
    (good_sum hs (a := e) (fun i hi => (h i hi).error)).congr fun _ hy => ?_⟩
  evt [d hy] with u
  unfold e
  rw [fderiv_fun_sum (fun i hi => (u i hi).diff le_high), Finset.sum_add_distrib, sum_apply]

private theorem congr (h : Cancels f g) (e : Ev ((f : W → ℝ) = f' ∧ (g : W → ℝ) = g')) :
    Cancels f' g' where
  reg hy := by evt [h.reg hy, e] with d e; rwa [← e.1]
  good := h.good.congr fun _ _ => by evt [e]; rw [e.1]
  error := h.error.congr fun _ _ => by evt [e]; rw [e.1, e.2]

theorem sum {α : Type} [Fintype α] {p q : ℋ (α → W → ℝ)}
    (h : ∀ i, Cancels (p i) (q i)) :
    Cancels (fun y => ∑ i, p i y) (fun y => ∑ i, q i y) := by
  refine fuse (bounded _) fun i _ => ?_
  obtain ⟨j, e⟩ : ∃ j, Ev (j = i) := Ev.exists_finite.mp (Ev.all ⟨_, rfl⟩)
  exact (h j).congr (by evt [e]; rw [e]; exact ⟨rfl, rfl⟩)

end Cancels

/-! ## Differentiating one op -/

section
variable [Rack] {L : ℋ Web} (w : Weave L) (i j : Fin 4)
include w

theorem spray_key (b : ℂ) : Key (castoff b L (splash i j)) := by
  have e [Cur] (x : ℝ) : N.val⁻¹ * (N.val * x) = x := inv_mul_cancel_left₀ N.pos.ne' x
  simpa only [castoff, op_feed_scale, e] using!
    castoff_key w (scaled_splash_fabric i j) (spray_splash i j) b

private theorem vertical (k : Fin 3) :
    Good (fun y => (paddle hull y).2 k *
      pd (.inr k) (fun z => width * castoff 1 L (splash i j) z) y) := by
  have a := spray_key (w.tilted (.inr k)) i j 1
  refine (soft_len.mul_good (a.force k)).congr fun y hy => ?_
  evt [castoff_right w (splash_fabric i j) hy 1 le_high k, wpos] with d p
  rw [pd_scale, d, mul_inv_cancel_left₀ p.ne', paddle]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem horizontal (k : Fin 4) :
    Good (fun y => (paddle hull y).1 k *
      pd (.inl k) (fun z => width * castoff 1 L (splash i j) z) y -
      width * (course (baseDrum y) k *
        op Complex.I (fun ξ => ξ k * L y ξ) (splash i j) y.1)) := by
  -- Symbol derivative times actual speed goes to the error.
  have a := (speed_soft.apply k).mul_good (spray_key (w.tilted (.inl k)) i j 1).good
  -- So does the gradient term times the change of speed.
  have b := castoff_key w ((pd_splash_fabric k i j).lower (by decide)) (spray_pd k i j) 1
  have c := (b.bulk dcourse).map (ContinuousLinearMap.proj k)
  refine ((soft_const narrow).mul_good (a.add c)).congr fun y hy => ?_
  evt [castoff_left w (splash_fabric i j) hy 1 le_high k, fork_pd w k i j hy] with d t
  rw [pd_scale, d, t, mul_inv_cancel_left₀ N.pos.ne']
  simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    paddle, speed, hullDrum]
  ring

/-- Differentiating along actual rays gives the op with transport
factor iξ·V (using *background* velocity V), modulo good errors. -/
theorem op_cancels :
    Cancels (fun y => width * castoff 1 L (splash i j) y)
      (fun y => -(width * op Complex.I (fun ξ => (ξ ⬝ᵥ course (baseDrum y)) * L y ξ)
        (splash i j) y.1)) where
  reg hy := (castoff_reg w (splash_fabric i j) hy 1 high le_rfl).mono fun d =>
    contDiffAt_const.mul d
  good := (soft_const narrow).mul_good (spray_key w i j 1).good
  error := by
    refine ((Good.sum Finset.univ fun k _ => horizontal w i j k).add
      (Good.sum Finset.univ fun k _ => vertical w i j k)).congr fun y _ => Ev.all ?_
    intro
    rw [fderiv_eq_sum, Fintype.sum_sum_type]
    have dot (u v : X 4) : u ⬝ᵥ v = ∑ k, v k * u k := dotProduct_comm ..
    simp only [dot, Finset.sum_mul, mul_assoc, op_sum,
      op_scale, Finset.mul_sum, Finset.sum_sub_distrib, smul_eq_mul, Axes.coord_inl,
      Axes.coord_inr, Axes.coord_pi]
    exact (add_sub_right_comm ..).symm

end

/-! ## A single tint -/

/-- One piece of our correction. -/
def shift [Cur] (c : Tint) (l : Fin 3) (y : W) :=
  ∑ i, ∑ j, c.aperture *
    op 1 (fun ξ => helmCut c (baseDrum y) l ξ (spot i j)) (splash i j) y.1

/-- The corresponding piece of the principal force. -/
def forcePiece [Cur] (c : Tint) (l : Fin 3) (y : W) :=
  ∑ k, ∑ i, ∑ j,
    coin (baseDrum y) l k i j * op 1 (banner c (baseDrum y)) (pd k (splash i j)) y.1

attribute [local instance] plant
open Sail.Flag

section
variable [Flag] (l : Fin 3)

private def sailTicket [Cur] (l : Fin 3) (y : W) :=
  width * ticket y (fun ξ h =>
    (ξ ⬝ᵥ course (baseDrum y)) * helmCut color (baseDrum y) l ξ h)

private theorem sail_ticket :
    Cancels (shift color l) (fun y => -sailTicket l y) := by
  simp only [sailTicket, ticket, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Cancels.sum fun i => Cancels.sum fun j =>
    op_cancels (weave_helmCut l (spot i j)) i j

omit [GaugeLine] in
private theorem forcePiece_eq (hy : Beach y) :
    Ev (forcePiece color l y =
      ticket y (fun ξ h => banner color (baseDrum y) ξ *
        (∑ k, ∑ i, ∑ j, coin (baseDrum y) l k i j * ξ k * h i j))) := by
  evt [fork weave_banner hy] with f
  simp only [forcePiece, Finset.mul_sum, ticket_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [← f k i j, ← ticket_mul]
  exact ticket_congr y (fun _ _ _ => by ring)

private theorem glancing :
    Good (fun y => glint color * ticket y (leeCut color (baseDrum y) l)) :=
  (soft_const glint_bound).mul_good (Good.sum Finset.univ fun i _ =>
    Good.sum Finset.univ fun j _ =>
      (spray_key (weave_leeCut l (spot i j)) i j Complex.I).good)

/-- Principal force plus transport is good, by the symbol identity (`gild`). -/
private theorem twin_tickets :
    Good (fun y => forcePiece color l y + sailTicket l y) := by
  have k := Good.sum Finset.univ fun i _ => Good.sum Finset.univ fun j _ =>
    torrentSymbol_good (weave_hawserCut l i j) i j
  refine ((glancing l).add k).congr fun y hy => ?_
  evt [forcePiece_eq l hy, hy.chart.mem] with e d
  symm
  rw [e, sailTicket]
  simp only [← ticket_mul, ← ticket_sum, ← ticket_add]
  refine ticket_congr y (fun ξ h s => ?_)
  refine (gild color _ l d ξ s).trans ?_
  simp only [Finset.mul_sum, mul_assoc]
  rfl

/-- The transport equation modulo good errors, on one dyadic slice. -/
theorem tint_balance : Cancels (shift color l) (forcePiece color l) := by
  apply (sail_ticket l).adjust
  simpa only [sub_neg_eq_add] using twin_tickets l

end

/-! ## Summing and terminating -/

private theorem low (k i j) :
    Good (fun y => op 1 (pass alto) (pd k (splash i j)) y.1) := by
  let : Flag := ⟨⟨alto, 0⟩, overlap.mono fun h => ⟨le_rfl, h⟩, Ev.all (Nat.zero_le _)⟩
  exact low_pass (weave_pass (Ev.all rfl)) 1 alto_mag.1 i j k

private theorem sky (k i j) :
    Good (fun y => pd k (splash i j) y.1 - op 1 (pass treble) (pd k (splash i j)) y.1) := by
  let : Flag := ⟨⟨treble, 0⟩, overlap.mono fun h => ⟨h, le_rfl⟩, Ev.all (Nat.zero_le _)⟩
  refine high_pass (weave_pass (Ev.all rfl)) ?_ ?_ (pd_splash_fabric k i j)
  · exact Ev.all (blob_on (by simp))
  · change N.Lo 2.2 (bass treble * (4 ^ (0 : ℕ))⁻¹)
    simpa using treble_mag.2

private theorem wash (k i j) :
    Good (fun y => pd k (splash i j) y.1 -
      ∑ c ∈ palette, op 1 (banner c (baseDrum y)) (pd k (splash i j)) y.1) := by
  refine ((sky k i j).add (low k i j)).congr fun y hy => ?_
  evt [overlap, hy.chart.mem] with h g
  rw [← op_sum]
  simp only [palette, resolution h g.2, op_sub]
  ring

/-- The piecewise sum differs from the principal force by a good error
(the two frequency tails; `wash` uses the resolution of identity). -/
private theorem forcePiece_gap (l) :
    Good (fun y => mainForce l y - ∑ c ∈ palette, forcePiece c l y) := by
  refine (Good.sum Finset.univ fun k _ => Good.sum Finset.univ fun i _ =>
    Good.sum Finset.univ fun j _ =>
      (bg_soft (dcoin l k i j)).mul_good (wash k i j)).congr fun _ _ => Ev.all ?_
  intro
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mainForce, forcePiece]
  congr 1
  symm; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Our full correction. -/
def bowsprit : ℋ (W → X 3) :=
  fun y l => ∑ c ∈ palette, shift c l y

/-- Bowsprit cancels the force difference. -/
theorem balance (l) :
    Cancels (fun y => bowsprit y l)
      (fun y => force hull y.1 (head y) l - force base y.1 (head y) l) := by
  refine Cancels.adjust ?_ (forceline l)
  refine Cancels.adjust ?_ (forcePiece_gap l)
  refine Cancels.fuse palette_card fun c h => ?_
  let := raise h
  exact tint_balance l

section
omit [Ride] [GaugeLine]

theorem bowsprit_ang [Cur] (y : W) : bowsprit (y.1, ang y.2) = bowsprit y := by
  ext; simp [bowsprit, shift, baseDrum]

theorem bowsprit_per :
    Ev (∀ x p, bowsprit (x + X.cons period 0, p) = bowsprit (x, p)) := by
  evt [base_per, swell_per] with h s
  intro x p
  have e : baseDrum (x + X.cons period 0, p) = baseDrum (x, p) := by
    dsimp only [baseDrum]; rw [h x]
  ext l
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [e]
  rw [op_period]
  intro x; unfold splash; rw [s x]

end

/-! ## Finishing the correction -/

open Ride

def cane : ℋ (W → X 3) := fun y => head y + bowsprit y

/-- Corrected direction: after adding bowsprit, normalize back to
unit length. -/
def fixDir : ℋ (W → X 3) := fun y => ang (cane y)

theorem cane_head : Good (fun y => cane y - head y) := by
  simp only [cane, add_sub_cancel_left]
  exact Good.pi fun l => (balance l).good

theorem cane_soft : Soft cane := cane_head.restore head_soft

theorem Beach.bow_reg (hy : Beach y) : Ev (CAt high bowsprit y) := by
  simp only [CAt, contDiffAt_pi, Ev.forall_finite]
  exact fun l => (balance l).reg hy

theorem Beach.cane_reg (hy : Beach y) : Ev (CAt high cane y) := by
  evt [hy.head_reg, hy.bow_reg] with h b; exact (h.lower le_top).add b

theorem cane_safe (t : ℋ I) : Safe {(0 : X 3)}ᶜ (cane (z t)) :=
  safe_near (beach t).head_safe isClosed_singleton.isOpen_compl (cane_head.val t)

theorem fix_gap : Good (fun y => fixDir y - head y) := by
  change Good (fun y => ang (cane y) - ang y.2)
  simpa only [head, ang_ang] using cane_head.smooth_pair head_soft
    (fun _ h => contDiffAt_ang h) (fun t => (beach t).head_safe)

/-- The corrected direction equation before normalizing. -/
private theorem cane_good :
    Good (fun y => fderiv ℝ cane y (paddle hull y) - force base y.1 (head y)) := by
  refine Good.pi fun l => ?_
  refine (balance l).error.congr fun y hy => ?_
  evt [hy.safe.mem, hy.head_reg, hy.bow_reg] with n h b
  have d := b.diff le_high
  unfold cane
  rw [fderiv_fun_add (h.diff le_top) d, add_apply, paddle_head _ n,
    Pi.sub_apply, Pi.add_apply, fderiv_pi (differentiableAt_pi.mp d)]
  simp only [ContinuousLinearMap.pi_apply]
  abel

private def breeze : ℋ (W → Drum) := fun y => (base y.1, fixDir y)

private theorem breeze_good : Good (fun y => breeze y - baseDrum y) := by
  simp only [breeze, baseDrum, Prod.mk_sub_mk, sub_self]
  exact good_zero.pair fix_gap

private theorem adj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Drum → E} (d : COn 2 u face) :
    Good (fun y => u (breeze y) - u (baseDrum y)) :=
  breeze_good.smooth_pair chart_soft d (fun t => (beach t).chart)

/-- The horizontal discrepancy at the corrected direction is good. -/
theorem drift_good :
    Good (fun y => speed hull y.1 (head y) - speed base y.1 (fixDir y)) := by
  simpa only [sub_sub_sub_cancel_right] using! (changed dcourse).sub (adj dcourse)

private theorem adj_force :
    Good (fun y => force base y.1 (fixDir y) - force base y.1 (head y)) := by
  refine Good.pi fun l => ?_
  simp only [Pi.sub_apply, force_eq, ← Finset.sum_sub_distrib, ← sub_mul]
  exact Good.sum _ fun k _ => Good.sum _ fun i _ => Good.sum _ fun j _ =>
    (adj (dcoin l k i j)).mul (pd_soft k i j)

omit [Run] [Ride] [GaugeLine] [Cut] [Stage] [Cylinder] in
private theorem ang_reg (k : ℕ∞) :
    COn k (fderiv ℝ ang) {(0 : X 3)}ᶜ := by
  intro x h
  exact (contDiffAt_ang (k := ↑(k+1)) h).fderiv_right (by simp)

theorem dAng_gap :
    Good (fun y => fderiv ℝ ang (cane y) - fderiv ℝ ang (head y)) :=
  cane_head.smooth_pair head_soft (ang_reg 2) fun t => (beach t).head_safe

/-- Passing the equation through the normalization: its differential
is soft and keeps our background force (by tangency), modulo good. -/
private theorem straightened :
    Good (fun y =>
      fderiv ℝ ang (cane y) (fderiv ℝ cane y (paddle hull y)) -
      force base y.1 (head y)) := by
  have r := cane_soft.smooth (ang_reg 1) cane_safe
  refine ((r.eval_good cane_good).add (dAng_gap.eval soft_base_force)).congr
    fun y hy => ?_
  evt [hy.arrow] with e
  have h : head y ∈ shell 3 := e
  rw [map_sub, sub_apply, fderiv_ang_of_mem h,
    tanPart_of_dot (force_tangent _ _ _ h)]
  abel

/-- The vertical discrepancy at the corrected direction is good. -/
theorem heading_good :
    Good (fun y => fderiv ℝ fixDir y (paddle hull y) - force base y.1 (fixDir y)) := by
  refine (straightened.sub adj_force).congr_germ fun t => ?_
  evt [(cane_safe t).mem, (beach t).cane_reg] with n r
  have e := r.eventually (by simp)
  filter_upwards [e, r.continuousAt.eventually (isClosed_singleton.isOpen_compl.eventually_mem n)]
    with y ry ny
  rw [sub_sub_sub_cancel_right]
  unfold fixDir
  rw [fderiv_fun_comp _ (differentiableAt_ang ny) (CAt.diff ry le_high)]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail
