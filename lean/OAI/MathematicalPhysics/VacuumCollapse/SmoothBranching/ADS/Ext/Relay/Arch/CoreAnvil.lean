module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.CoreMeridian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.CoreStove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRGeometryGeodProofAction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi

/-!
# Completing the arch core

Given a solution of the meridian problem, complete the arch core. Two parts:

* Working in the label parameters; cost, lag and budgets.
* Verifying the resulting trajectories; assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Probe

/-!
## Arch labels

After solving the dial, we can work with all the label parameters.
In this part we handle the geometry at the turn for these families.
Besides setting up the rendering, we verify the key cost estimates
and build the lag and cost budgets, then extend the budgets all the
way to trajectories.
-/

section

open Geod ZoomCalc AxK Set
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

namespace Writer

/-! ### Holomorphy from that of a univariate derivative -/

variable [IntegrationTheory] {x : K} {r : ℝ}

theorem primitive {g f : K → K}
    (lg : LiftsOn g (disc r x)) (lf : LiftsOn f (disc r x))
    (deriv : ∀ y ∈ disc r x, HasDifZ g y 1 (f y))
    (hol : Hol f (disc r x)) :
    Hol g (disc r x) := by
  let k (y t : K) := x + (y-x)*t
  have line (y) (hy : y ∈ disc r x) : MapsTo (k y) (uIcc 0 1) (disc r x) := by
    intro t ht
    unfold k
    rw [mem_disc, add_sub_cancel_left]
    have := (mem_disc.mp hy).mul_price
      (Price.one.of_abs_le (Hearth.ui ht))
    rwa [add_zero] at this
  have lift (y) : LiftsOn (k y) (uIcc 0 1) :=
    (LiftsOn.const x).add ((LiftsOn.const _).mul .id)
  let d (y t) := (y-x) * f (k y t)
  have l (y) (hy : y ∈ disc r x) : LiftsOn (d y) (uIcc 0 1) :=
    (LiftsOn.const _).mul (lf.comp (lift y) (line y hy))
  have h : Hol (fun y => integralZ (boxZ 0 1) (d y)) (disc r x) := by
    apply hol_integralZ
    · rw [boxZ_set_k]
      intro t ht
      have v : Hol (fun y => y-x) (disc r x) := Hol.id.sub (.const _)
      exact v.mul (hol.comp ((Hol.const x).add (v.mul (.const _))) fun y hy => line y hy ht)
    · intro y hy
      exact LiftsOn.integrableZ (by rw [boxZ_set_k]; exact l y hy)
  refine (h.add (.const (g x))).congr ?_
  intro y hy
  beta_reduce
  rw [integralZ_eq_sub (lg.comp (lift y) (line y hy)) (l y hy)]
  · simp [k]
  · intro t ht
    have z := (deriv _ (line y hy (uIoo_subset_uIcc_self ht))).dir_smul (y-x)
    intro p
    obtain ⟨q, a⟩ := z p
    exact ⟨q, fun u hu ne => by
      beta_reduce
      rw [show k y (t + u • 1) = k y t + u • ((y-x) • 1) by
        simp only [k, smul_eq_mul]; ring]
      exact a _ hu ne⟩

end Writer

open scoped ZoomCalc.Fast

variable [Request] [Design] [Block]
variable {f : Forge K} {dw : ℝ} {C E : K}

/-- Arch setup after solving the dial. -/
structure Hammer (f : Forge K) (dw : ℝ) (C E : K) :
    Prop extends Hearth f dw C E, f.Solved

namespace Hammer

/- These calculation lemmas are internal and used in fixed context. -/

set_option linter.unusedSectionVars false

open Hearth
open Forge (fee)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
variable [TravelAPI] [AxK.Theory]
variable [TransferTheory] [FilterTheory] [RenderIntegrationTheory]

variable (h : Hammer f dw C E)
include h

/-! ### Parameters -/

theorem times :
    f.dial.1.1 ∈ Icc (-1.571) (-1.57) ∧ f.dial.1.2 ∈ Icc 1.57 1.571 ∧
    |f.dial.2.1 - 0.05010973885| ≤ 1e-9 ∧ |f.dial.2.2| ≤ 1e-9 := by
  have k := h.box
  simp only [Dial.box, Dial.center, mem_ofPred, Prod.sub_def, sub_zero] at k
  rodprobe h.pegs [k]

theorem core : f.core ∈ f.turns := by
  simp only [Forge.core, Dial.turn, Dial.turnWith, Forge.turns, mem_ofPred, sub_self]
  rodprobe h.pegs [h.times]

theorem center : (f.core, 0) ∈ f.window :=
  ⟨h.core, show |(0:K)| ≤ _ by norm_num⟩

theorem span {t} (ht : t ∈ f.span) : |t| ≤ 1.6 := by
  rodprobe (unfold := [Forge.span, Forge.toe]) h.pegs [h.times, ht]

theorem hinge (i : Copy) : (i.hinge : K) ∈ f.span := by
  cases i <;> simp only [Forge.span, Forge.toe, Copy.hinge] <;>
    rodprobe h.pegs [h.times]

theorem center_scene : Hearth.Scene f dw C E (f.core, 0) :=
  ⟨h.toHearth, h.center⟩

theorem line : f.line ∈ f.steps := h.line_step h.tilt

variable (i : Copy) {x y : K}

theorem offset : size (f.step i) ≤ 1 := by
  cases i <;> simp only [Forge.step, Forge.stepWith]
  · rodprobe h.pegs
  · rodprobe h.pegs
  · change size (_ • (_ - _ • f.line)) ≤ 1
    rodprobe h.pegs [h.line]

theorem bend_def (x) :
    f.bend i x = f.core + x • f.line + f.δ • f.step i := rfl

theorem bend_close :
    size (f.bend i x - f.core) ≤ 2*|x| + f.δ := by
  rw [h.bend_def, add_assoc, add_sub_cancel_left]
  apply (Cart.size_add_le _ _).trans
  rw [Cart.size_smul, Cart.size_smul, mul_comm 2]
  refine add_le_add (mul_le_mul_of_nonneg_left h.line.1 (abs_nonneg _)) ?_
  rodprobe (unfold := [Forge.δ]) h.pegs [h.offset i]

theorem turns (hx : |x| ≤ f.breadth) : f.bend i x ∈ f.turns := by
  have k := h.bend_close (x := x) i
  simp only [Prod.sub_def, Forge.core, Dial.turn, Dial.turnWith] at k
  constructor
  · rodprobe (unfold := [Forge.δ, Forge.breadth]) h.pegs [k, hx]
  constructor
  · apply (abs_sub_le _ f.dial.2.1 _).trans
    rodprobe (unfold := [Forge.δ, Forge.breadth]) h.pegs [k, hx, h.times]
  · rodprobe (unfold := [Forge.δ, Forge.breadth]) h.pegs [k, hx, h.times]

theorem scene (hx : |x| ≤ f.breadth) {t} (ht : t ∈ f.span) :
    Hearth.Scene f dw C E (f.bend i x, t) :=
  ⟨h.toHearth, h.turns i hx, h.span ht⟩

/-- A larger apron of labels. -/
def apron : Set K := {x | |x| ≤ 1e-7}

def hem : Set K := {x | |x| ≤ 5e-8}

theorem apron_hem (hx : x ∈ hem) : x ∈ apron := by rodprobe h.pegs [hx]

theorem hem_of (hx : |x| ≤ f.breadth) : x ∈ hem := by
  rodprobe (unfold := [Forge.breadth]) h.pegs [hx]

theorem apron_disc (hx : x ∈ hem) (hy : y ∈ disc (fee dw 604) x) :
    y ∈ apron := by
  rodprobe h.pegs [hx, dust ((mem_disc.mp hy).mono (h.nonneg _))]

theorem hem_disc (hx : |x| ≤ f.breadth) (hy : y ∈ disc (fee dw 604) x) :
    y ∈ hem := by
  rodprobe (unfold := [Forge.breadth]) h.pegs
    [hx, dust ((mem_disc.mp hy).mono (h.nonneg _))]

theorem hem_segment (hx : x ∈ hem) (hy : y ∈ hem) :
    uIcc x y ⊆ hem := fun _ hz => by
  rcases mem_uIcc.mp hz with q|q <;> rodprobe h.pegs [hx, hy, q]

theorem hem_zero : 0 ∈ hem := by rodprobe h.pegs

theorem inner (hx : x ∈ apron) :
    Inner (f.bend i x) := by
  rw [← add_sub_cancel f.core (f.bend i x)]
  exact h.inner_add (h.porch h.core) ((h.bend_close i).trans
    (by rodprobe (unfold := [Forge.δ]) h.pegs [hx]))

theorem out (hx : x ∈ apron) :
    Outer (f.bend i x) :=
  h.outer (h.inner i hx)

theorem bend_hol (S : Set K) : Hol (f.bend i) S :=
  ((Hol.const f.core).add (Hol.id.smul (.const f.line))).add (.const _)

theorem bend_dif (x) : HasDifZ (f.bend i) x 1 f.line :=
  (((HasDifZ.const f.core).add (HasDifZ.id.smul (.const f.line))).add
    (.const (f.δ • f.step i))).congr_value (by simp)

theorem bend_budget (hx : x ∈ apron) :
    Coffer f.large (f.bend i) x 20 := by
  have k : Coffer f.large (fun _ => f.core) x 1 :=
    .const h.large le_rfl (h.turn_size (h.outer (h.porch_inner (h.porch h.core))))
  have l : Coffer f.large (fun _ => f.line) x 2 :=
    .const h.large (by norm_num) h.line.1
  have j : Coffer f.large (fun _ => f.δ • f.step i) x 1 :=
    .const h.large le_rfl (by rodprobe (unfold := [Forge.δ]) h.pegs [h.offset i])
  have v := Coffer.id (x := x) h.large le_rfl (by rodprobe h.pegs [hx])
  exact ((k.add (v.smul l)).add j).mono (by norm_num)

theorem bend_disc (x) (r : ℝ) : MapsTo (f.bend i) (disc r x) (disc r (f.bend i x)) := by
  intro y hy
  rw [mem_disc, h.bend_def, h.bend_def, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
    ← sub_smul]
  have := (mem_disc.mp hy).smul_price (stack (h.line.1.trans (by norm_num)))
  rwa [add_zero] at this

theorem top_budget (hx : x ∈ apron) :
    Coffer f.large (f.top i) x (f.m^41)⁻¹ :=
  ((h.coffer_seed (h.out i hx)).comp (h.bend_budget i hx)).mono (by rodprobe h.pegs)

theorem top_disc (hx : x ∈ apron) :
    Hol (f.top i) (disc (fee dw 604) x) :=
  (h.seed_hol (h.inner i hx)).comp (h.bend_hol i _)
    (fun _ hy => disc_anti h.wider (h.bend_disc i _ _ hy))

theorem gain_box (hx : x ∈ apron) : (f.top i x).2 0 ∈ Icc 1.7 1.8 :=
  h.gain (h.out i hx)

theorem gain_exact (hx : x ∈ apron) : ExactPrice 0 ((f.top i x).2 0) :=
  cash (by rodprobe h.pegs [h.gain_box i hx])

theorem plate (hx : x ∈ apron) : Studio.Plate f (fee dw 604) i x :=
  ⟨fun hy => h.regular (h.outer_disc (h.inner i hx)
      (disc_anti (h.nonneg _) (h.bend_disc i _ _ hy))),
    h.top_disc i hx, by rodprobe h.pegs [h.gain_box i hx]⟩

theorem plates (hx : x ∈ apron) :
    ∀ y ∈ uIcc 0 x, Studio.Plate f (fee dw 604) i y :=
  fun _ hy => h.plate i ((ui hy).trans hx)

open West

/-! ### Cost -/

theorem cost_eq (x) :
    f.cost i x = (f.top i x).2 2 * (f.top i x).1 1 / (f.top i x).2 0 :=
  congrArg (· / _) (spin_dot _ _ _)

theorem cost_hol (hx : x ∈ hem) :
    Hol (f.cost i) (disc (fee dw 604) x) := by
  rw [funext (h.cost_eq i)]
  have z := h.top_disc i (h.apron_hem hx)
  exact ((z.snd.apply 2).mul (z.fst.apply 1)).div (z.snd.apply 0)
    (fun _ hy => h.gain_exact i (h.apron_disc hx hy))

theorem gain_inv (hx : x ∈ apron) :
    Coffer f.large (fun x => ((f.top i x).2 0)⁻¹) x (f.m^125)⁻¹ :=
  (((h.top_budget i hx).snd.apply 0).inv10 h.toHearth
    (by rodprobe h.pegs [h.gain_box i hx])).mono (by rodprobe h.pegs)

theorem cost_budget (hx : x ∈ apron) :
    Coffer f.large (f.cost i) x (f.m^210)⁻¹ := by
  rw [funext (h.cost_eq i)]
  have z := h.top_budget i hx
  exact Coffer.div_mul ((((z.snd.apply 2).mul (z.fst.apply 1)).mul
    (h.gain_inv i hx)).mono (by rodprobe h.pegs))

theorem top_dx (hx : x ∈ apron) :
    HasDifZ (fun x => (f.top i x).1) x 1 (difZ f.point (f.bend i x) f.line) :=
  (h.bend_dif i x).comp (h.coffer_point (h.out i hx)).hol

/-- Variation of momentum at launch (before translating). -/
def weight (f : Forge K) (i : Copy) (x) := difZ (fun x => (f.top i x).2) x 1

theorem weight_bound (hx : x ∈ apron) : size (weight f i x) ≤ f.m^450 := by
  have z := ((h.bend_dif i x).comp (h.coffer_seed (h.out i hx)).snd.hol).difZ
  rw [show weight f i x = _ from z]
  exact h.mom_dif (h.inner i hx) h.line.1

theorem mom (hx : x ∈ apron) : size ((f.top i x).2 - anchor) ≤ f.m^993 :=
  h.mom_err (h.out i hx)

theorem payable (hx : x ∈ apron) :
    (f.top i x).2 2 ∈ Icc 2.99999999 3.00000001 ∧
    (f.top i x).2 0 ∈ Icc 1.73205080 1.73205082 := by
  rodprobe h.pegs [h.mom i hx, anchor_zero, anchor_two] with
    [(f.top i x).2 0 - anchor 0, (f.top i x).2 2 - anchor 2]

theorem apron_of (hx : |x| ≤ f.breadth) : x ∈ apron :=
  h.apron_hem (h.hem_of hx)

theorem zero_span : (0:K) ∈ f.span := by
  rodprobe (unfold := [Forge.span, Forge.toe]) h.pegs [h.times]

theorem pitch_focus (hx : |x| ≤ f.breadth) :
    pitch (f.bend i x).1 ∈ Icc 0.07999999 0.08000001 := by
  rodprobe h.pegs [(h.scene i hx h.zero_span).pitch_close]

theorem cue (hx : |x| ≤ f.breadth) :
    (f.top i x).1 1 ∈ Icc 0.2399999 0.2400001 := by
  change radius f.toAlloy (f.bend i x) * pitch (f.bend i x).1 ∈ _
  rodprobe h.pegs [h.pitch_focus i hx, h.rim (h.out i (h.apron_of hx))]

theorem cost (hx : |x| ≤ f.breadth) :
    f.cost i x ∈ Icc 0.41569 0.41570 := by
  rw [h.cost_eq]
  rodprobe h.pegs [h.cue i hx, h.payable i (h.apron_of hx)]

theorem cue_dir (hx : |x| ≤ f.breadth) :
    difZ f.point (f.bend i x) f.line 1 ∈ Icc (-38*f.m^9) (-37*f.m^9) := by
  have k := h.out i (h.apron_of hx)
  rw [(h.site k).point_dif]
  change f.S * (f.tilt * f.m^9) * pitch (f.bend i x).1 +
    radius f.toAlloy (f.bend i x) * f.m^9 * (-(f.bend i x).1 / pitch (f.bend i x).1) ∈ _
  rodprobe h.pegs [h.pitch_focus i hx, h.rim k, k, h.tilt, h.spin]

/-- For the cost derivative, the key is how the axial vector
changes with pitch; momentum variation is negligible. -/
theorem slope (hx : |x| ≤ f.breadth) :
    difZ (f.cost i) x 1 / f.μ ∈ Icc (-66) (-63) := by
  have a := h.apron_of hx
  have m : HasDifZ (fun x => (f.top i x).2) x 1 (weight f i x) :=
    (h.top_budget i a).snd.hol.hasDifZ 1
  rw [funext (h.cost_eq i),
    (((m.apply 2).mul ((h.top_dx i a).apply 1)).div (m.apply 0) (h.plate i a).gain).difZ]
  rodprobe (unfold := [Forge.μ]) h.pegs
    [h.cue_dir i hx, h.cue i hx, h.weight_bound i a, h.payable i a]

/-! ### The lag adjustment -/

theorem delay_hol (hx : x ∈ hem) :
    Hol (f.delay i) (disc (fee dw 604) x) :=
  let z := h.top_disc i (h.apron_hem hx)
  (z.snd.dotZ (z.fst.hol_difZ_const (.disc ..) 1)).div (z.snd.apply 0)
    (fun _ hy => h.gain_exact i (h.apron_disc hx hy))

theorem anchor_perp (hx : x ∈ apron) :
    anchor ⬝ᵥ difZ f.point (f.bend i x) f.line = 0 := by
  rw [(h.site (h.out i hx)).point_dif, anchor, neg_dotProduct, add_dotProduct,
    smul_dotProduct, smul_dotProduct, time_dot, west_dot]
  simp [radial, radialWith, meridian]

theorem delay (hx : x ∈ apron) : |f.delay i x| ≤ f.m^980 := by
  simp only [Forge.delay, (h.top_dx i hx).difZ]
  rw [← sub_zero (_ ⬝ᵥ _), ← h.anchor_perp i hx, ← sub_dotProduct]
  rodprobe h.pegs [h.mom i hx, h.payable i hx, h.point_dif (h.out i hx) h.line]

theorem delay_coin (hx : x ∈ apron) :
    Coin (f.delay i) x (f.large^2) (f.large^2) (f.large^2) := by
  have z := h.top_budget i hx
  have k := (z.snd.coin.dot (z.fst.slope (v := 1) (by rodprobe h.pegs))
    (d := 4) (by norm_num)).mul (h.gain_inv i hx).coin
  exact Coffer.relax (Coin.div_mul k) (by rodprobe (unfold := [Forge.large]) h.pegs)

theorem lifts_delay : LiftsOn (f.delay i) apron :=
  (Studio.lifts_delay h.width.lifts _ i).mono fun _ => h.plate i

theorem lifts_lag : LiftsOn (f.lag i) apron :=
  (Studio.lifts_lag h.width.lifts _ i).mono fun _ => h.plates i

theorem lag_dif (hx : x ∈ hem) :
    HasDifZ (f.lag i) x 1 (f.delay i x) :=
  hasDifZ_primitive (h.lifts_delay i)
    (fun _ hy => (ui hy).trans (h.apron_hem hx)) ⟨_, fun _ => h.apron_disc hx⟩

theorem lag_zero : f.lag i 0 = 0 := by
  have e := boxZ_symm_k ((h.lifts_delay i).mono (show uIcc 0 0 ⊆ _ from
    fun _ hx => (ui hx).trans (h.apron_hem h.hem_zero)))
  exact neg_eq_self.mp e.symm

theorem lag_lip_left (hx : x ∈ hem) (hy : y ∈ hem) (lt : y < x) :
    |f.lag i x - f.lag i y| ≤ |x-y| := by
  have s : Icc y x ⊆ hem := fun _ hz => h.hem_segment hy hx (mem_uIcc.mpr (.inl hz))
  obtain ⟨z, hz, e⟩ := mean_valueZ lt
    ((h.lifts_lag i).mono (fun _ hz => h.apron_hem (s hz)))
    (fun _ hz => h.lag_dif i (s (Ioo_subset_Icc_self hz)))
  rw [e, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((h.delay i
    (h.apron_hem (s (Ioo_subset_Icc_self hz)))).trans (by rodprobe h.pegs))

theorem lag_lip (hx : x ∈ hem) (hy : y ∈ hem) :
    |f.lag i x - f.lag i y| ≤ |x-y| := by
  rcases lt_trichotomy y x with lt|rfl|lt
  · exact h.lag_lip_left i hx hy lt
  · simp
  rw [abs_sub_comm, abs_sub_comm x]
  exact h.lag_lip_left i hy hx lt

theorem lag (hx : x ∈ hem) : |f.lag i x| ≤ 1 := by
  have k := h.lag_lip i hx h.hem_zero
  rw [h.lag_zero, sub_zero, sub_zero] at k
  exact k.trans (by rodprobe h.pegs [hx])

theorem lag_hol (hx : |x| ≤ f.breadth) :
    Hol (f.lag i) (disc (fee dw 604) x) :=
  have s : disc (fee dw 604) x ⊆ apron := fun _ hy => h.apron_disc (h.hem_of hx) hy
  Writer.primitive ((h.lifts_lag i).mono s) ((h.lifts_delay i).mono s)
    (fun _ hy => h.lag_dif i (h.hem_disc hx hy))
    (h.delay_hol i (h.hem_of hx))

theorem lag_budget (hx : |x| ≤ f.breadth) :
    Coffer f.large (f.lag i) x (f.large^2) := by
  have p : 1 ≤ f.large^2 := one_le_pow₀ h.large
  have d := h.delay_coin i (h.apron_of hx)
  have ev := (eventually_high_nhdsZ (x := x) _).mono fun _ hy => h.lag_dif i (h.hem_disc hx hy)
  exact .of_deriv h.large p
    (Coin.of_scalar ⟨_, h.lag_hol i hx⟩ ev (d.hol.hasDifZ 1)
      ((h.lag i (h.hem_of hx)).trans p)
      ((Cart.size_k _).symm.trans_le d.val)
      ((Cart.size_k _).symm.trans_le (d.dif_unit (by rodprobe h.pegs))))
    d ev

end Hammer

/-! ### Derivative budgets without value bounds

Translations can be unbounded. We often still know bounds, uniform in the
translations, for the derivatives of a function. We realize this by
recentring values.
-/

section
omit [Request] [Design] [Block]

variable {X A B : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

def Token (L : K) (f : X → A) (x : X) (p : K) : Prop :=
  ∃ a, Coffer L (fun y => f y - a) x p

variable {L : K} {F : X → A} {x : X} {p q : K}

theorem Coffer.token (h : Coffer L F x p) : Token L F x p :=
  ⟨0, h.congr (.of_forall fun _ => (sub_zero _).symm)⟩

variable [GenericTheory] [ArcTheory]

theorem Coffer.translate (v : X) (h : Coffer L F (x+v) p) :
    Coffer L (fun y => F (y+v)) x p := by
  have c := h.coin.comp (f := fun y => y+v) ((Coin.id x).add (.const v))
  simp only [add_zero, mul_zero, mul_one, one_pow] at c
  exact ⟨h.lo, h.one, c, fun w hw => by rw [iterZ_add_const]; exact h.third _ hw⟩

theorem Coffer.comp_token {g : A → B} (hg : Coffer L g (F x) q) (hf : Token L F x p) :
    Coffer L (fun x => g (F x)) x (5*q*p^3) := by
  obtain ⟨a, h⟩ := hf
  have h' := Coffer.translate (x := F x - a) a (F := g) (by rw [sub_add_cancel]; exact hg)
  simpa only [sub_add_cancel] using h'.comp (f := fun y => F y - a) h

namespace Token

theorem comp {g : A → B} (hg : Token L g (F x) q) (hf : Token L F x p) :
    Token L (fun x => g (F x)) x (5*q*p^3) :=
  let ⟨a, h⟩ := hg
  ⟨a, h.comp_token hf⟩

theorem id (lo : 1 ≤ L) (x : X) : Token L (fun y => y) x 1 := by
  refine ⟨x, ?_⟩
  simp only [sub_eq_add_neg]
  exact Coffer.translate (F := fun y => y) _ (.id lo le_rfl (by simp [Cart.size_zero]))

omit [ArcTheory] in
theorem mono (h : Token L F x p) (le : p ≤ q) : Token L F x q :=
  let ⟨_, h⟩ := h
  ⟨_, h.mono le⟩

theorem add {g} (hf : Token L F x p) (hg : Token L g x q) :
    Token L (fun x => F x + g x) x (p+q) :=
  let ⟨a, h⟩ := hf
  let ⟨b, k⟩ := hg
  ⟨a+b, (h.add k).congr (.of_forall fun _ => (add_sub_add_comm ..).symm)⟩

theorem pair {g : X → B} (hf : Token L F x p) (hg : Token L g x q) :
    Token L (fun x => (F x, g x)) x (p+q) :=
  let ⟨a, h⟩ := hf
  let ⟨b, k⟩ := hg
  ⟨(a, b), h.pair_add k⟩

theorem fst {g : X → A × B} (h : Token L g x p) :
    Token L (fun x => (g x).1) x p :=
  let ⟨c, h⟩ := h
  ⟨c.1, h.fst⟩

theorem snd {g : X → A × B} (h : Token L g x p) :
    Token L (fun x => (g x).2) x p :=
  let ⟨c, h⟩ := h
  ⟨c.2, h.snd⟩

theorem apply {n : Type} [Finite n] {g : X → n → A} (h : Token L g x p) (i : n) :
    Token L (fun x => g x i) x p :=
  let ⟨c, h⟩ := h
  ⟨c i, h.apply i⟩

theorem smul_const {g : X → K} (h : Token L g x p) {v : A} (hv : size v ≤ 1) :
    Token L (fun x => g x • v) x (8*p*1) :=
  let ⟨c, h⟩ := h
  ⟨c • v, (h.smul (.const h.lo le_rfl hv)).congr (.of_forall fun _ => sub_smul ..)⟩

/-- Bounds themselves. -/
structure Bounds (F : X → A) (x : X) (p : K) : Prop where
  first {v} : size v ≤ 1 → size (difZ F x v) ≤ p
  second {v} : size v ≤ 1 → size (iterZ 2 F x v) ≤ p
  third {v} : size v ≤ 1 → size (iterZ 3 F x v) ≤ p

theorem bounds (h : Token L F x p) (le : p*L ≤ q) : Bounds F x q := by
  obtain ⟨a, h⟩ := h
  have c := h.coin.add (.const a)
  simp only [add_zero, sub_add_cancel] at c
  have hi := (le_mul_of_one_le_right h.nonneg h.lo).trans le
  refine ⟨fun hv => (c.dif_unit hv).trans hi, fun hv => (c.iter_unit hv).trans hi,
    fun {v} hv => ?_⟩
  have k := h.hol.iterZ_add (.const a) 3 v
  have z : iterZ 3 (fun _ => a) x v = 0 := by simp [iterZ_three, ddZ]
  simp only [sub_add_cancel, z, add_zero] at k
  rw [k]
  exact (h.third _ hv).trans le

end Token
end

/-! ### Chart points -/

/- These calculation lemmas are internal and used in fixed context. -/

set_option linter.unusedSectionVars false

open DSL
open Forge (fee)

def Forge.route (f : Forge K) (i : Copy) (a : Coord K) : ShotPt K :=
  (f.bend i (a.1 2), a.2)

/-- Setup at a valid pair of labels and time. -/
structure Mark (f : Forge K) (dw : ℝ) (C E : K) (i : Copy) (a : Coord K) :
    Prop extends Hammer f dw C E where
  small : |a.1 2| ≤ f.breadth
  at_time : a.2 ∈ f.span

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
variable [TravelAPI] [AxK.Theory]
variable [TransferTheory] [FilterTheory] [RenderIntegrationTheory]

theorem Hammer.iv (h : Hammer f dw C E) : Glint.Invariant f.g := ⟨h.toric⟩

theorem Hammer.hinge_mark (h : Hammer f dw C E) (i : Copy) {l : Launch K}
    (hl : |l 2| ≤ f.breadth) :
    Mark f dw C E i (l, i.hinge) :=
  ⟨h, hl, h.hinge i⟩

namespace Mark

variable {i : Copy} {a : Coord K} (k : Mark f dw C E i a)
include k

theorem at_shot : Hearth.Scene f dw C E (f.route i a) :=
  k.scene i k.small k.at_time

theorem at_box : Hearth.Box (f.route i a) := k.at_shot.box

theorem at_view : Hearth.View (f.route i a) := k.at_shot.view

theorem hem : a.1 2 ∈ Hammer.hem := k.hem_of k.small

theorem apron : a.1 2 ∈ Hammer.apron := k.apron_of k.small

theorem arc : f.arc i a.1 a.2 =
    Glint.phase (f.clock i a.1) (a.1 1) (Tape.ray f (f.route i a)) := rfl

theorem rad_eq : srad (f.chart i a) = srad (Tape.ray f (f.route i a)).1 :=
  Glint.srad_move ..

theorem chart_rad : srad (f.chart i a) ∈ Icc 2.99 3.01 := by
  rw [k.rad_eq]; exact k.ray_rad k.at_box

theorem chart_band : f.chart i a ∈ Round.band := by
  change |srad _ - 3| ≤ _
  rw [k.rad_eq]
  exact k.ray_band k.at_box

theorem det : (f.g (f.chart i a)).det ≠ 0 := by
  rodprobe k.pegs [(k.service.slate _ k.chart_band).det]

/-! #### Widths -/

local notation "D" => disc (fee dw 604) a

theorem route_hol : Hol (f.route i) D :=
  ((k.bend_hol i univ).comp (Hol.id.fst.apply 2) (fun _ _ => trivial)).pair Hol.id.snd

theorem slice (j : Fin 3) : MapsTo (fun b => b.1 j) D (disc (fee dw 604) (a.1 j)) :=
  fun _ hb => (mem_disc.mp hb).fst.apply j

theorem route_disc : MapsTo (f.route i) D (disc (fee dw 604) (f.route i a)) :=
  fun _ hb =>
    (mem_disc.mp (k.bend_disc i _ _ (k.slice 2 hb))).pair (mem_disc.mp hb).snd

theorem tangent_eq {b} (hb : b ∈ D) :
    f.tangent i b = rot (b.1 1) (f.vAt (f.route i b)) :=
  k.iv.velocity (z := Tape.ray f (f.route i b)) (f.clock i b.1) (b.1 1)
    (k.ray_band (k.box_disc k.at_view (k.route_disc hb)))

theorem hol_rot {g : Coord K → K4} (hg : Hol g D) :
    Hol (fun b => rot (b.1 1) (g b)) D :=
  (AxK.hol_rot (a.1 1)).comp ((Hol.id.fst.apply 1).pair hg)
    fun _ hb => ⟨disc_anti (k.nonneg _) (k.slice 1 hb), trivial⟩

theorem clock_hol : Hol (fun b => f.clock i b.1) D :=
  (Hol.id.fst.apply 0).sub
    ((k.lag_hol i k.small).comp (Hol.id.fst.apply 2) (k.slice 2))

theorem chart_hol : Hol (f.chart i) D :=
  let p := k.hol_rot ((k.ray_hol k.at_view).comp k.route_hol k.route_disc).fst
  let z := hol_shiftT.comp (k.clock_hol.pair p) (fun _ _ => trivial)
  z

theorem tangent_hol : Hol (f.tangent i) D :=
  (k.hol_rot ((k.vel_hol k.at_view).comp k.route_hol k.route_disc)).congr
    fun _ hb => (k.tangent_eq hb).symm

/-- At a hinge, the `goods` supplied to a launcher. -/
def packet (f : Forge K) (i : Copy) (b : Coord K) :=
  (f.cost i (b.1 2), f.chart i b, (f.top i (b.1 2)).2 0, f.tangent i b)

theorem packet_hol : Hol (packet f i) D :=
  ((k.cost_hol i k.hem).comp (Hol.id.fst.apply 2) (k.slice 2)).pair
    (k.chart_hol.pair
      ((((k.top_disc i k.apron).comp (Hol.id.fst.apply 2) (k.slice 2)).snd.apply 0).pair
        k.tangent_hol))

/-! #### Budgets -/

theorem proj (j : Fin 3) :
    Token f.large (fun b => b.1 j) a 1 :=
  (Token.id k.large a).fst.apply j

theorem route_budget :
    Token f.large (f.route i) a 110 :=
  (((k.bend_budget i k.apron).comp_token (F := fun b : Coord K => b.1 2)
    (k.proj 2)).token.pair (Token.id k.large a).snd).mono (by norm_num)

theorem rot_budget {g : ShotPt K → K4}
    (h : Coffer f.large g (f.route i a) (f.m^11000)⁻¹) :
    Coffer f.large (fun b => rot (b.1 1) (g (f.route i b))) a f.large := by
  have w := h.comp_token k.route_budget
  have s := (Coffer.sine k.large _).comp_token (k.proj 1)
  have c := (Coffer.cosine k.large _).comp_token (k.proj 1)
  apply Coffer.pi
  intro j
  fin_cases j
  · exact (w.apply 0).mono (by rodprobe (unfold := [Forge.large]) k.pegs)
  · exact ((c.mul (w.apply 1)).sub (s.mul (w.apply 2))).mono
      (by rodprobe (unfold := [Forge.large]) k.pegs)
  · exact ((s.mul (w.apply 1)).add (c.mul (w.apply 2))).mono
      (by rodprobe (unfold := [Forge.large]) k.pegs)
  · exact (w.apply 3).mono (by rodprobe (unfold := [Forge.large]) k.pegs)

theorem tangent_budget : Coffer f.large (f.tangent i) a f.large :=
  (k.rot_budget (k.vel_budget k.at_box)).congr
    ((eventually_high_nhdsZ _).mono fun _ hb => (k.tangent_eq hb).symm)

theorem clock_budget :
    Token f.large (fun b => f.clock i b.1) a (f.large^3) := by
  simp only [Forge.clock, sub_eq_add_neg]
  exact ((k.proj 0).add
    ((k.lag_budget i k.small).comp_token (F := fun b : Coord K => b.1 2)
      (k.proj 2)).neg.token).mono (by rodprobe (unfold := [Forge.large]) k.pegs)

theorem chart_eq (b) :
    f.chart i b = rot (b.1 1) (Tape.ray f (f.route i b)).1 + f.clock i b.1 • dt :=
  shiftT_eq_add_smul ..

theorem chart_budget : Token f.large (f.chart i) a (f.large^4) := by
  rw [funext k.chart_eq]
  have d : size (dt : K4) ≤ 1 := by rw [dt, Hearth.size4]; norm_num
  exact ((k.rot_budget (k.ray_budget k.at_box).fst).token.add
    (k.clock_budget.smul_const d)).mono (by rodprobe (unfold := [Forge.large]) k.pegs)

theorem chart_bounds : Token.Bounds (f.chart i) a f.cap :=
  k.chart_budget.bounds (by rodprobe (unfold := [Forge.large, Forge.cap]) k.pegs)

theorem packet_budget : Token f.large (packet f i) a (f.large^5) := by
  have g := (k.top_budget i k.apron).comp_token
    (F := fun b : Coord K => b.1 2) (k.proj 2)
  have c := (k.cost_budget i k.apron).comp_token
    (F := fun b : Coord K => b.1 2) (k.proj 2)
  exact (c.token.pair (k.chart_budget.pair
    ((g.snd.apply 0).token.pair k.tangent_budget.token))).mono
    (by rodprobe (unfold := [Forge.large]) k.pegs)

end Mark

namespace Hammer

variable (h : Hammer f dw C E)
include h

variable (i : Copy) {l : Launch K}

theorem goods_hol (hl : |l 2| ≤ f.breadth) :
    Hol (Forge.goods (f.pendant i)) (disc (fee dw 607) l) := by
  refine (h.hinge_mark i hl).packet_hol.comp (f := fun b => (b, i.hinge))
    (Hol.id.pair (.const _)) ?_
  intro b hb
  exact ((mem_disc.mp hb).mono h.goods_fee).pair
    (show High _ ((i.hinge:K)-i.hinge) by rw [sub_self]; exact .zero)

theorem goods_bounds (hl : |l 2| ≤ f.breadth) :
    Token.Bounds (Forge.goods (f.pendant i)) l f.cap :=
  let t := h.const (x := l) i.hinge ((h.span (h.hinge i)).trans (by norm_num))
  ((h.hinge_mark i hl).packet_budget.comp (F := fun b => (b, i.hinge))
    ((Token.id h.large l).pair t.token)).bounds
    (by rodprobe (unfold := [Forge.large, Forge.cap]) h.pegs)

theorem counter (hl : |l 2| ≤ f.breadth) :
    Studio.Counter f (fee dw 604) i l :=
  let k := h.hinge_mark i hl
  ⟨h.plates i k.apron, h.pad k.at_box, k.det⟩

theorem goods_lifts : LiftsOn (Forge.goods (f.pendant i)) {l | |l 2| ≤ f.breadth} :=
  (Studio.lifts_goods h.width.lifts _ i).mono fun _ => h.counter i

/-! ### Rendering -/

theorem acc : difZ (f.Y' f.core) 0 1 ≠ 0 := by
  have hol := (h.estimate.vector.coin h.center).hol
  have d : HasDifZ (fun x => (f.core, x)) 0 1 (0, (1:K)) :=
    (HasDifZ.const f.core).pair .id
  rw [show difZ (f.Y' f.core) 0 1 = (Tape.dot f.vectorAt (f.core, 0)).1
    from (d.comp hol).fst.difZ]
  have k := h.center_scene.ay
  simp only [K.cos_zero, mul_one] at k
  rodprobe h.pegs [k, h.peak]

theorem equipped : Studio.Equipped f (fee dw 604) :=
  ⟨fun hx => h.pad (h.toHearth.box (h.view hx)), h.wide (h.view h.center),
    h.acc, fun hl => h.counter _ hl⟩

open Ultra in
theorem made {q : Studio.Etcher} (hq : Etches q) {g : Hy (Forge ℝ)} {s : Hy ℝ}
    (r : f.Read g) (hs : Fine (fee dw 608) s) :
    f.Made (Studio.product q g s) :=
  h.equipped.made h.estimate hq r (Studio.shrink hs h.render_fee)

end Hammer
end

/-!
## Arch trajectories

Starting both at the turn and at the hinges, we get genuine
trajectories with all the chart properties, including estimates of the
variational screen columns. So we assemble the arch.
-/

section

open Geod ZoomCalc AxK Set
open ZoomCalc.Cart (size)
open scoped Matrix
open DSL

open scoped ZoomCalc.Fast

variable [Request] [Design] [Block] [Zoom]
variable {f : Forge K} {dw : ℝ} {C E : K}

section

/- These calculation lemmas are internal and used in fixed context. -/

set_option linter.unusedSectionVars false

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
variable [TravelAPI] [AxK.Theory]
variable [TransferTheory] [FilterTheory] [RenderIntegrationTheory]
variable [StabilityAPI] [ActionAPI] [RoundTheory] [SolveTheory]

namespace Hammer

variable (h : Hammer f dw C E)
include h

/-! ### Tracking by symmetry -/

theorem band_disc {z : Phase K} (hz : Round.Frame f.S f.g z) {y}
    (hy : y ∈ disc (Forge.fee dw 600) z.1) : y ∈ Round.band := by
  obtain ⟨_, e, p⟩ := (mem_disc.mp hy).mono (h.nonneg _)
  have b : size (srad y - srad z.1) ≤ 1e-9 := Hearth.dust ⟨_, e, price_srad_sub p⟩
  exact (abs_sub_le _ (srad z.1) _).trans (by rodprobe h.pegs [hz.band, b])

theorem track_band {z : Phase K} (hz : Round.Seed f.S f.g z) {t} (ht : |t| ≤ 4)
    {u} (hu : u ∈ Icc 0 1) :
    disc (Forge.fee dw 600) (track f.g z t u).1 ⊆ Round.band :=
  let b : |t*u| ≤ 4 := by rodprobe h.pegs [ht, hu]
  fun _ => h.band_disc (h.service.read hz b).frame

theorem action {z : Phase K} (hz : Round.Seed f.S f.g z) {t} (ht : |t| ≤ 4) :
    Action f.g z t :=
  (h.safe hz ht).action (fun _ hu _ hy => h.profile.symm _ (h.track_band hz ht hu hy))

theorem match_trajectory {z : Phase K} (a b) (hz : Round.Seed f.S f.g z)
    (hz' : Round.Seed f.S f.g (Glint.phase a b z)) {t} (ht : |t| ≤ 4) :
    sail f.g (Glint.phase a b z) t = Glint.phase a b (sail f.g z t) := by
  rw [← track_one, ← track_one _ z, ← Glint.motion_phase a b (track _ z _ _)]
  refine Geod.Proof.track_match (Glint.motion_det a b) (Glint.motion_phase a b z).symm
    (h.safe hz ht) (h.safe hz' ht).reach ?_ _ (right_mem_Icc.mpr zero_le_one)
  exact fun _ hu => (eventually_high_nhdsZ _).mono fun _ hy =>
    let m := h.track_band hz ht hu hy
    ⟨h.profile.symm _ m, h.iv.motion_eq a b m⟩

variable (i : Copy) {l : Launch K}

theorem start (hl : l 2 ∈ apron) : Round.Seed f.S f.g (Glint.start f i l) :=
  h.iv.seed (z := f.top i (l 2)) (f.clock i l) (l 1)
    (h.band (h.out i hl)) (h.seed (h.out i hl))

theorem sail_arc (hl : l 2 ∈ apron) {t} (ht : |t| ≤ 4) :
    sail f.g (Glint.start f i l) t = f.arc i l t :=
  h.match_trajectory (f.clock i l) (l 1) (h.seed (h.out i hl)) (h.start i hl) ht

theorem neighborhood (hl : l 2 ∈ hem) : ∀ᶠ b in nhdsZ l, b 2 ∈ apron :=
  (eventually_high_nhdsZ _).mono fun _ hb => h.apron_disc hl (hb.apply 2)

end Hammer

namespace Mark

variable {i : Copy} {a : Coord K} (k : Mark f dw C E i a)
include k

theorem time_bound : |a.2| ≤ 4 := k.at_box.2

theorem hol : HolAt (f.chart i) a := ⟨_, k.chart_hol⟩

theorem started : Round.Seed f.S f.g (Glint.start f i a.1) :=
  k.start i k.apron

theorem reached : Reaches f.g (Glint.start f i a.1) a.2 :=
  (k.safe k.started k.time_bound).reach

theorem hit : sail f.g (Glint.start f i a.1) a.2 = f.arc i a.1 a.2 :=
  k.sail_arc i k.apron k.time_bound

theorem shot :
    sail f.g (f.arc i a.1 i.hinge) (a.2-i.hinge) = f.arc i a.1 a.2 :=
  let j := k.hinge_mark i k.small
  (congrArg (fun z => sail f.g z _) j.hit.symm).trans
    ((j.reached.restart k.reached).trans k.hit)

theorem frame : Round.Frame f.S f.g (f.arc i a.1 a.2) := by
  rw [← k.hit]
  exact (k.service.read k.started k.time_bound).frame

theorem launch_ok : Glint.LaunchOK f i a.1 :=
  ⟨(k.top_budget i k.apron).hol, (k.lag_budget i k.small).hol,
    (k.lag_dif i k.hem).difZ, (k.plate i k.apron).gain⟩

theorem frame_start : Round.Frame f.S f.g (Glint.start f i a.1) := by
  rw [← sail_zero f.g (Glint.start f i a.1)]
  exact (k.service.read k.started (by norm_num)).frame

theorem pull (v) : (f.arc i a.1 a.2).2 ⬝ᵥ difZ (f.chart i) a (v, 0) =
    (f.pendant i).gain (a.1 2) * (v 0 + (f.pendant i).cost (a.1 2) * v 1) :=
  k.launch_ok.pull (k.action k.started k.time_bound) (k.safe k.started k.time_bound).ode.1
    ((k.neighborhood k.hem).mono fun _ hb => (k.start i hb).null)
    k.frame_start
    ((k.neighborhood k.hem).mono fun _ hb => k.sail_arc i hb k.time_bound)
    k.hol v

/-! ### Chart derivatives -/

theorem strip : HolAt (fun x : K × K => (f.bend i x.1, x.2)) (Glint.pick a) :=
  ((k.bend_budget i k.apron).hol.comp (x := Glint.pick a) (f := Prod.fst) HolAt.id.fst).pair
    HolAt.id.snd

theorem setup : Glint.SetUp f i a :=
  ⟨k.launch_ok.lag, k.launch_ok.delay,
    k.at_shot.tape.pos_hol.comp (f := fun x : K × K => (f.bend i x.1, x.2))
      (x := Glint.pick a) k.strip⟩

theorem run_dif (u : K × K) :
    difZ (Glint.run f i) (Glint.pick a) u =
    difZ (Tape.pos f) (f.route i a) (u.1 • f.line, u.2) := by
  have d : HasDifZ (fun x : K × K => (f.bend i x.1, x.2)) (Glint.pick a) u
      (u.1 • f.line, u.2) := by
    have j := HasDifZ.id (x := Glint.pick a) (v := u)
    rw [← (k.bend_dif i (a.1 2)).difZ, ← (k.bend_budget i k.apron).hol.difZ_eq_smul]
    exact (j.fst.comp (k.bend_budget i k.apron).hol).pair j.snd
  exact (d.comp k.at_shot.tape.pos_hol).difZ

theorem deriv : difZ (f.chart i) a (0, 1) = f.tangent i a := by
  rw [k.setup.dif, k.run_dif, k.tangent_eq mem_disc_self]
  simp only [Glint.pick, Pi.zero_apply, zero_smul, add_zero, zero_mul, sub_zero]
  exact congrArg _ k.at_shot.tape.pos_dot

theorem pitches :
    |Round.pitch 0 f.g (f.arc i a.1 a.2) - 0.08| ≤ 1e-5 ∧
    |Round.pitch f.S f.g (f.arc i a.1 a.2) - 0.08| ≤ 1e-5 := by
  have hz := k.ray_band k.at_box
  rw [k.arc, k.iv.pitch _ _ hz, k.iv.pitch _ _ hz]
  exact k.at_shot.pitches

theorem pace : Round.T (f.tangent i a) = Round.pace f.g (Tape.ray f (f.route i a)) := by
  rw [k.tangent_eq mem_disc_self]
  rfl

theorem column :
    f.column i a.1 a.2 =
    Hearth.Scene.screen f (f.route i a) (f.delay i (a.1 2)) := by
  have hz := k.ray_band k.at_box
  rw [k.setup.column (l := a.1) (t := a.2) k.iv hz, Glint.SetUp.spanVec]
  rw [show difZ (Glint.run f i) (a.1 2, a.2) (1, 0) = _ from k.run_dif (1, 0)]
  simp only [one_smul]
  rfl

theorem chart_time :
    f.chart i a 0 - a.1 0 =
    Tape.time f (f.route i a) * K.sqrt 27 - f.lag i (a.1 2) := by
  rw [Tape.time_eq, Alloy.τ, Round.T, div_mul_cancel₀ _ West.sqrt27]
  change (Tape.pos f (f.route i a)) 0 + (a.1 0 - _) - _ = _
  rw [add_sub_assoc, sub_right_comm, sub_self, zero_sub]
  exact (sub_eq_add_neg ..).symm

theorem clock_est : |f.chart i a 0 - a.1 0| ≤ 10 := by
  rw [k.chart_time]
  rodprobe k.pegs [k.lag i k.hem, k.at_shot.clock_close, k.at_shot.time_bound]

theorem merid : f.meridian (f.chart i a) = f.lineSpot i (a.1 2) a.2 :=
  Glint.SetUp.merid ..

variable (w : f.Spread dw)
include w

theorem needle : f.Needle i (a.1 2) a.2 := w.needle k.small k.at_time

theorem hinge_seed (ht : |a.2| ≤ 1.4) :
    let z := f.arc i a.1 a.2
    Round.Seed f.S f.g (Round.rescale (Round.pace f.g z)⁻¹ z) := by
  refine Glint.hinge_seed k.frame ?_ ?_ ?_ (.inr (k.at_shot.polar_y ht))
  · change |(f.meridian (f.chart i a)).2| ≤ _
    rw [k.merid]
    change |f.R (f.bend i (a.1 2)) a.2| ≤ _
    rodprobe k.pegs [(k.needle w).r_range]
  · rw [k.arc, k.iv.V _ _ (k.ray_band k.at_box), k.at_shot.V_eq]
    exact k.at_shot.vbound.2.trans (by norm_num)
  · rodprobe k.pegs [k.pitches]

theorem jac : f.d^s 611 ≤ (f.jac i a).det := by
  have r : 0 < srad (f.chart i a) := by rodprobe k.pegs [k.chart_rad]
  rw [k.setup.jac_det k.s_pos r k.hol k.deriv (k.needle w).hol]
  rodprobe k.pegs [k.chart_rad, k.spin, w.area (k := i) k.small k.at_time]

theorem land :
    Round.land f.m f.g (f.top i (a.1 2)) a.2 :=
  k.at_shot.land (fun _ hu => w.left k.small k.at_time hu)

theorem angles :
    |f.column i a.1 a.2 1 + 12.5 * K.cos a.2| ≤ 1e-7 ∧
    f.column i a.1 a.2 1 ≤ -(f.m^1957) := by
  rw [k.column]
  exact k.at_shot.angles (k.land w) k.line _ (k.delay i k.apron)
    (k.needle w).y_range.1

theorem traj : f.Trajectory i a.1 a.2 where
  hol := k.hol
  jac := k.jac w
  deriv := k.deriv
  first _ := k.chart_bounds.first
  second _ := k.chart_bounds.second
  time := k.clock_est
  merid := Filter.Eventually.of_forall (Glint.SetUp.merid f i)
  shot := k.shot
  frame := k.frame
  pitch := k.pitches.1
  corot := k.pitches.2
  pace := k.pace
  pull := k.pull
  rad := by rw [k.column]; exact k.at_shot.screen_rad k.tilt _ (k.delay i k.apron)
  ang := (k.angles w).1
  ang_sign := (k.angles w).2

end Mark
end

/-! ### Lipschitz inverse

Use the estimate in the meridian, then also compare time and
longitude. The longitude comparison here need only work on arcs of
length up to 4.
-/

section
omit [Request] [Design] [Block]

namespace Ruler

def polar (x : K4) : K := x 1 ^ 2 + x 2 ^ 2

theorem polar_eq {x : K4} (hx : srad x ≠ 0) :
    polar x = srad x ^ 2 * (1 - lat x ^ 2) := by
  have e := div_mul_cancel₀ (x 3) hx
  rw [mul_sub, mul_one, mul_comm _ (_ ^ 2), ← mul_pow, lat, e,
    ← Hearth.sp_sq, dotProduct, Fin.sum_univ_three]
  change x 1 ^ 2 + x 2 ^ 2 = x 1 * x 1 + x 2 * x 2 + x 3 * x 3 - x 3 ^ 2
  ring

theorem chord {a b : K} (r : |a-b| ≤ 4) {x : K4} (hx : 0 < polar x) :
    (a-b)^2 ≤ 9 * ((rot a x 1 - rot b x 1)^2 + (rot a x 2 - rot b x 2)^2) / polar x := by
  have e :
      (rot a x 1 - rot b x 1)^2 + (rot a x 2 - rot b x 2)^2 =
      4*K.sin ((a-b)/2)^2 * polar x := by
    rw [← K.chord_sq]
    simp only [rot, vec4_1, vec4_2, polar]
    ring
  rw [e, ← mul_assoc, mul_div_cancel_right₀ _ hx.ne']
  set t := (a-b)/2
  have ht : |t| ≤ 2 := by rw [abs_div, abs_of_pos (by norm_num : (0:K) < 2)]; linarith
  have h : |t| ≤ 3 * |t.sin| := by
    linarith only [K.abs_sub_sin_le t, abs_sub_abs_le_abs_sub t t.sin,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 2) (abs_nonneg t)]
  have h := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, sq_abs] at h
  unfold t at *
  linarith only [h]

end Ruler

namespace Hearth

theorem convex {x y t a b : K} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (ht : t ∈ Icc 0 1) : x + t * (y - x) ∈ Icc a b :=
  (convex_Icc a b).add_smul_sub_mem hx hy ht

theorem convex_abs {x y t b : K} (hx : |x| ≤ b) (hy : |y| ≤ b)
    (ht : t ∈ Icc 0 1) : |x + t * (y - x)| ≤ b :=
  abs_le.mpr (convex (abs_le.mp hx) (abs_le.mp hy) ht)

theorem box_segment {x y : ShotPt K} (hx : Box x) (hy : Box y)
    (t : K) (ht : t ∈ Icc 0 1) : Box (x + t • (y-x)) :=
  ⟨⟨convex hx.1.1 hy.1.1 ht, convex_abs hx.1.2.1 hy.1.2.1 ht, convex_abs hx.1.2.2 hy.1.2.2 ht⟩,
   convex_abs hx.2 hy.2 ht⟩

variable [GenericTheory]

theorem sp_norm (x : K4) : size (ksp x) ≤ srad x := by
  refine BigZ.size_pi_le_iff.mpr fun j => ?_
  rw [Cart.size_k]; exact sp_le x j

theorem sp_sub (x y : K4) : size (ksp x - ksp y) ≤ size (x-y) :=
  BigZ.size_pi_le_iff.mpr fun j => BigZ.size_apply_le (x-y) j.succ

end Hearth

variable [GenericTheory]

theorem assemble {a b : Coord K} {s : K}
    (h₀ : |a.1 0 - b.1 0| ≤ s) (h₁ : |a.1 1 - b.1 1| ≤ s)
    (h₂ : |a.1 2 - b.1 2| ≤ s) (h : |a.2 - b.2| ≤ s) :
    size (a-b) ≤ s := by
  refine BigZ.size_prod_le (BigZ.size_pi_le_iff.mpr fun j => ?_)
    ((Cart.size_k _).trans_le h)
  rw [Cart.size_k]
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

end

/- These calculation lemmas are internal and used in fixed context. -/

set_option linter.unusedSectionVars false

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
variable [TravelAPI] [AxK.Theory]
variable [TransferTheory] [FilterTheory] [RenderIntegrationTheory]
variable [StabilityAPI] [ActionAPI] [RoundTheory] [SolveTheory]

namespace Hearth
variable (h : Hearth f dw C E)
include h

theorem lifts_pos : LiftsOn (Tape.pos f) {x | Box x} :=
  let ⟨g, r⟩ := Studio.exists_read h.width.lifts
  let ⟨σ, hs⟩ := exists_fine (Forge.fee dw 604)
  ⟨(fun x => (Studio.ray g σ x.1 x.2).1), fun _ hx _ hy => ((h.pad hx).ray r hs hy).fst⟩

/-- Before translations, Lipschitz in the box. -/
theorem pos_lip {x y : ShotPt K} (hx : Box x) (hy : Box y) :
    size (Tape.pos f x - Tape.pos f y) ≤ (f.m^11001)⁻¹ * size (x-y) := by
  have t := Coin.taylor (x := y) (y := x) h.lifts_pos (fun z hz => (h.ray_budget hz).fst.coin)
    (box_segment hy hx)
  have d := (h.ray_budget hy).fst.coin.dif (x-y)
  rw [← sub_add_cancel (Tape.pos f x - Tape.pos f y) (difZ (Tape.pos f) y (x-y))]
  refine (Cart.size_add_le ..).trans ((add_le_add t d).trans ?_)
  rw [sq, ← mul_assoc, mul_div_right_comm, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Cart.size_nonneg _)
  rodprobe h.pegs [h.shot_size hx, h.shot_size hy]

end Hearth

namespace Mark

variable {i : Copy} {a : Coord K} (k : Mark f dw C E i a)
include k

local notation "X" a:max => Tape.pos f (f.route i a)

theorem clock_diff (b : Coord K) :
    a.1 0 - b.1 0 =
    (f.chart i a 0 - f.chart i b 0) - ((X a) 0 - (X b) 0) +
      (f.lag i (a.1 2) - f.lag i (b.1 2)) := by
  rw [Glint.chart_eq, Glint.chart_eq _ _ b, Glint.move_time, Glint.move_time]
  change _ = (((X a) 0 + (a.1 0 - f.lag i (a.1 2))) -
    ((X b) 0 + (b.1 0 - f.lag i (b.1 2)))) - _ + _
  abel

theorem route_sub (b) : f.route i a - f.route i b =
    ((a.1 2 - b.1 2) • f.line, a.2 - b.2) := by
  simp only [Forge.route, Prod.sub_def, k.bend_def, sub_smul,
    add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]

variable (w : f.Spread dw)
include w

theorem polar : Ruler.polar (X a) ∈ Icc 0.01 10 := by
  rw [Ruler.polar_eq _]
  · have y : lat (X a) ∈ Icc (f.m^1956) 0.997 := (k.needle w).y_range
    have r : srad (X a) ∈ Icc 2.99 3.01 := k.ray_rad k.at_box
    have pos : 0 ≤ lat (X a) := le_trans (by rodprobe k.pegs) y.1
    rodprobe k.pegs [y, r, pos]
  exact (k.ray_rad_pos k.at_box).ne'

/- To bound the distance between labels by 100q, assume the chart
points are closer than this by another factor `d ^ s 615`. First
work with q at most one: we can use it as an auxiliary scale. -/

variable {b : Coord K} (j : Mark f dw C E i b)
  {q : K} (aux : 0 < q ∧ q ≤ 1)
  (hyp : size (f.chart i a - f.chart i b) ≤ q * 100 * f.d ^ s 615)
include j aux hyp

omit w in
theorem meridian_delta :
    size (f.lineSpot i (a.1 2) a.2 - f.lineSpot i (b.1 2) b.2) ≤ q * f.d ^ s 614.8 := by
  have r := k.chart_rad
  have u := j.chart_rad
  rw [← k.merid, ← j.merid]
  have A := Hearth.sp_norm (f.chart i a)
  have B := Hearth.sp_norm (f.chart i b)
  have D := (Hearth.sp_sub _ _).trans hyp
  change size ((ksp (f.chart i a) 2 / srad _, Round.R _ _) -
    (ksp (f.chart i b) 2 / srad _, Round.R _ _)) ≤ _
  rodprobe (unfold := [Round.R, srad]) (aux := aux) k.pegs [r, u, A, B, D, k.spin]

theorem parameters :
    |a.1 2 - b.1 2| ≤ q * f.d ^ s 614.6 ∧ |a.2 - b.2| ≤ q * f.d ^ s 614.6 := by
  have d := k.meridian_delta j aux hyp
  have m := (w.close (k := i) k.small k.at_time j.small j.at_time).trans
    (show _ ≤ q * f.d ^ s 614.6 by rodprobe (aux := aux) k.pegs [d])
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans m,
    (le_add_of_nonneg_left (abs_nonneg _)).trans m⟩

theorem pos_delta :
    size (X a - X b) ≤ q * f.d ^ s 614.5 := by
  apply (k.pos_lip k.at_box j.at_box).trans
  rw [k.route_sub]
  rodprobe (aux := aux) k.pegs [k.parameters w j aux hyp, k.line]

theorem time_delta :
    |a.1 0 - b.1 0| ≤ q * 100 := by
  rw [k.clock_diff b]
  rw [← Pi.sub_apply, ← Pi.sub_apply]
  have p := k.parameters w j aux hyp
  rodprobe (aux := aux) k.pegs [k.pos_delta w j aux hyp, hyp,
    (k.lag_lip i k.hem j.hem).trans p.1]

variable (range : |a.1 1 - b.1 1| ≤ 4)
include range

theorem longitude :
    |a.1 1 - b.1 1| ≤ q * 100 := by
  refine le_of_sq_le_sq ?_ (by rodprobe (aux := aux) k.pegs)
  have r := k.polar w
  rw [sq_abs]
  apply (Ruler.chord range (show 0 < Ruler.polar (X a) by rodprobe k.pegs [r])).trans
  -- At these longitudes the 1, 2 components after rotation are chart components.
  have e := Glint.rot_add_right (b.1 1) (X b) (X a - X b)
  rw [add_sub_cancel] at e
  rw [e, Pi.add_apply, Pi.add_apply, ← sub_sub, ← sub_sub]
  change 9 * (((f.chart i a - f.chart i b) 1 - _)^2 + ((f.chart i a - f.chart i b) 2 - _)^2) / _ ≤ _
  have m := k.pos_delta w j aux hyp
  simp only [rot, vec4_1, vec4_2]
  rodprobe (aux := aux) k.pegs [r, hyp, m]

theorem small_case : size (a-b) ≤ q*100 := by
  have p := k.parameters w j aux hyp
  have c : q * f.d ^ s 614.6 ≤ q*100 := by rodprobe (aux := aux) k.pegs
  exact assemble (k.time_delta w j aux hyp) (k.longitude w j aux hyp range)
    (p.1.trans c) (p.2.trans c)

omit aux w

theorem large_case (hq : 1 ≤ q) : size (a-b) ≤ q*100 := by
  have z : |f.chart i a 0 - f.chart i b 0| ≤ q * 100 * f.d ^ s 615 :=
    (BigZ.abs_apply_le_size (_ - _) 0).trans hyp
  have z := z.trans (show _ ≤ q*1 by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rodprobe k.pegs) (zero_le_one.trans hq))
  have t : |a.1 0 - b.1 0| ≤ q * 100 := by
    have u := abs_le.mp k.clock_est
    have v := abs_le.mp j.clock_est
    rw [abs_le]
    constructor <;> linarith only [u.1, u.2, v.1, v.2, (abs_le.mp z).1, (abs_le.mp z).2, hq]
  refine assemble t ?_ ?_ ?_
  · exact range.trans (by rodprobe k.pegs [hq])
  · rodprobe (unfold := [Forge.breadth]) k.pegs [k.small, j.small, hq]
  · rodprobe k.pegs [k.time_bound, j.time_bound, hq]

omit hyp
include w

theorem close_chart :
    size (a-b) ≤ size (f.chart i a - f.chart i b) / f.d ^ s 615 := by
  have p : 0 < f.d ^ s 615 := by rodprobe k.pegs
  have p100 : (0:K) < 100 := by norm_num
  refine le_of_forall_gt_imp_ge_of_dense fun r gt => ?_
  let q := r / 100
  have gt0 := (div_nonneg (Cart.size_nonneg _) p.le).trans_lt gt
  have qp : 0 < q := div_pos gt0 p100
  have e : q*100 = r := div_mul_cancel₀ r p100.ne'
  rw [← e] at gt ⊢
  rw [div_lt_iff₀ p] at gt
  rcases le_total q 1 with lo|hi
  · exact k.small_case w j ⟨qp, lo⟩ gt.le range
  · exact k.large_case j gt.le range hi

end Mark

/-! ### Completion -/

namespace Hammer
variable (h : Hammer f dw C E)
include h
variable (w : f.Spread dw)
include w

theorem guide (i : Copy) {l : Launch K} (hl : |l 2| ≤ f.breadth) :
    f.Guidepost i dw l where
  hol := h.goods_hol i hl
  first _ := (h.goods_bounds i hl).first
  second _ := (h.goods_bounds i hl).second
  third _ := (h.goods_bounds i hl).third
  gain := h.gain_box i (h.apron_of hl)
  cost := h.cost i hl
  slope := h.slope i hl
  seed := (h.hinge_mark i hl).hinge_seed w (by
    change |(i.hinge:K)| ≤ 1.4
    cases i <;> norm_num [Copy.hinge])

theorem finish : f.Crafted dw where
  toPrimed := h.toPrimed
  toDrawn := h.toDrawn
  velocity := w.velocity
  needle := w.needle
  skew := w.skew
  close := w.close
  hook := w.hook
  guide := h.guide w _
  lifts := h.goods_lifts
  traj {_ l t} hl ht := Mark.traj (a := (l, t)) ⟨h, hl, ht⟩ w
  close_chart ha ht hb hu :=
    Mark.close_chart ⟨h, ha, ht⟩ w ⟨h, hb, hu⟩

end Hammer

variable [MeridianTheory]

theorem Forge.Primed.hammer (p : f.Primed dw) : ∃ C E, Hammer f dw C E :=
  let ⟨_, _, h⟩ := p.hearth
  ⟨_, _, h, MeridianTheory.solve p.estimate⟩

end

open Geod ZoomCalc

/-- Build the arch core from the meridian problem and background services. -/
public theorem anvil
    [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
    [Geod.Theory] [AxK.Theory] [TransferTheory] [FilterTheory]
    [RenderIntegrationTheory] [RoundTheory] [SolveTheory]
    [MeridianTheory] : CoreTheory where
  draw := fun p => (MeridianTheory.solve p.estimate).toDrawn
  craft := fun p m =>
    let ⟨_, _, h⟩ := p.hammer
    h.finish (MeridianTheory.spread p.estimate m)
  manufacturer := by
    intro _ _ _
    obtain ⟨q, hq⟩ := MeridianTheory.etcher
    refine ⟨Studio.product q, ?_⟩
    intro _ _ _ _ _ c r hs
    obtain ⟨_, _, h⟩ := c.toPrimed.hammer
    exact h.made hq r hs

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.anvil

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
