module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorTheory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorSpecialDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorLocal
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorUtilities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import Mathlib.Tactic.Abel

/-!
# Parametrix assembly

This is a set of seams *within* Interior, for the following separation:

* gluing **local** path estimates, resulting in a certain `WaveSolver`
  already on full histories;
* analysis of **feedback** and how to restore or lift solutions;
* corrections with a **small cap**, for slow (and/or Slot) forcing;
* final assembly (ordinary and mixed).

The second part of the file gives some tools and assembles the parametrices
from these ingredients: `rough_step`, `nominal_step`. These are
our versions of the ordinary (not dual) test assemblies in EAssign;
the nominal wave step is reused for the special estimates.

Common conventions: estimates on level 20 of the full cylinder
unless indicated otherwise; band order `j.order`; typically x
for width, c for price. We work in powers, in particular past
starts need only be semantic, not literal support conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false
open scoped Accelerate

public section
noncomputable section

open scoped Price

open Ep (K Weight eps0 χ State SView)

/-! ## Ingredients -/

@[expose] section

variable [Epoch]

/-- Coupler for the mixed wave problem. Mostly we take 0. -/
abbrev Job.Coil (j : Job) := ℋ (Coupler j.shape)

/-- Off-diagonal coupling, RHS convention as in `Twin`. -/
def coupled {k : Shape} (C : Coupler k) (u : X 4 → k.Idx → ℝ) : X 4 → k.Idx → ℝ :=
  fun y => (C.actual y).acc u y

namespace Start

variable {j : Job} (a : Start j)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On time, as for `Ok` but with general field view. -/
def On (d : View K (X 4)) (f : ℋ (X 4 → E)) : Prop :=
  a.ret → (d.through a.time).Null f

/-- Delayed (by a positive amount of at least zeroth order). -/
def Late (d : View K (X 4)) (f : ℋ (X 4 → E)) : Prop :=
  a.ret → ∃ t : ℋ ℝ, Ev (a.time < t) ∧ K.Lo 0 (t - a.time) ∧ (d.through t).Null f

end Start

/-! ### Wave problems -/

@[price_unfold] def broad := 0.000001 * Ep.b
@[price_unfold] def fine : ℝ := 0.000001

/-- Rate unit ℓ to pay for incidentals like widening or lifting.
There's a broad level and (for rough restarts) a much cheaper one. -/
def Tariff (j : Job) (x ℓ : ℝ) : Prop :=
  j.Range x ∧ (ℓ = broad ∨ j.rough ∧ x = eps0 ∧ ℓ = fine)

/-- Main cost requests. Prices t charged in units b.
Mark for a reduced loss with peel exception. -/
inductive Route : (j : Job) → ℋ ℝ → j.Coil → Bool → ℝ → ℋ j.Field → Prop
  | rough {j : Job} {γ : ℋ ℝ} {f : ℋ j.Field} :
      j.rough → Route j γ 0 false 0 f
  | nominal {γ : ℋ ℝ} {f : ℋ ER.TenF} :
      Route .nominal γ 0 false 2.06 f
  | peel {f : ℋ ER.TenF} :
      Route .nominal 0 0 true 1.04 f
  | save {C : Job.nominal.Coil} {d : ℝ} {f : ℋ ER.TenF} :
      d ∈ Set.Icc 0 1.3 → Ep.EntrySave d f → Route .nominal 0 C false (d + 0.00001) f

/-- Wave reply equation: slow error plus a wide-cap tail.
N is a cost, not a positive precision. -/
def WaveError (j : Job) (a : Start j) (d : View K (X 4))
    (x c N : ℝ) (e : ℋ j.Field) : Prop :=
  ∃ g : ℋ j.Field,
    d.Band j.order slowCut c g ∧ a.Late d g ∧
    d.Band j.order x N (e - g)

/-- Priced up to a peeled exception (`Route.peel`). -/
def WithPeel (j : Job) (γ : ℋ ℝ) (x c : ℝ) (u : ℋ j.Field) : Prop :=
  ∃ v : ℋ j.Field,
    (∀ i, Ep.Peeled Ep.bendRadius (fun y => v y i)) ∧
    (full 20 γ).Band j.order x c (u - v)

/-- Displacement u solving the local (no-feedback) wave equation
with input f on full cylinder, up to slow error plus tail.
When marking we allow a peeled exception to the price c;
when not marking a second, coupled solve is available on wedge. -/
structure WaveResult (j : Job) (γ : ℋ ℝ) (C : j.Coil)
    (a : Start j) (mark : Bool) (x c N : ℝ) (f u : ℋ j.Field) : Prop where
  cap : (full 20 γ).Cap x u
  band : mark = false → (full 20 γ).Band j.order x c u
  peel : mark = true → WithPeel j γ x c u
  start : a.On (full 20 γ) u
  err : WaveError j a (full 20 γ) x c N (f - j.op u)
  partner : mark = false → ∃ w : ℋ j.Field,
    (wed 20 γ).Band j.order x c w ∧
    WaveError j a (wed 20 γ) x c N (coupled C u - j.op w)

/-- Solve for each route at given main cost plus 20 incidentals,
requesting arbitrarily good tail precision. -/
def WaveSolver (j : Job) (γ : ℋ ℝ) (C : j.Coil) : Prop :=
  ∀ (a : Start j) {x ℓ : ℝ}, Tariff j x ℓ →
  ∀ {mark : Bool} {t c : ℝ} {f : ℋ j.Field}, Route j γ C mark t f →
    (full 20 γ).Band j.order x c f → a.On (full 20 γ) f →
    ∀ N : ℝ,
    ∃ u : ℋ j.Field, WaveResult j γ C a mark (x + χ) (c + 20*ℓ + t*Ep.b) N f u

/-- Band coefficients needed by the wave solver and elsewhere. -/
def CoeffBand (j : Job) : Prop :=
  (Ep.workV 55).Band Ep.root (2 * Ep.p) fine
    (j.shape.wave Region.interior.frozen Region.interior.actual)

/-! ### Restoration and lift of feedbacks -/

/-- Reply with priced defect, as used in small-cap solvers. -/
structure WithDebt (j : Job) (a : Start j) (d : SView)
    (x c e : ℝ) (f u : ℋ j.St) : Prop where
  band : d.Band j.order x c u
  err : d.Band j.order x e (f - j.L u)
  start : a.ret → (d.through a.time).Null u

/-- Lifting a small-cap reply (for the actual feedback problem)
from wedge. Proved like `lift_tail`, preserving nonlocal terms. -/
def SmallLift (j : Job) (γ : ℋ ℝ) : Prop :=
  ∀ (a : Start j) {x c e : ℝ},
    4 * Ep.p ≤ x → x ≤ eps0 → e ≤ c →
  ∀ {f u : ℋ j.St},
    (zone γ).Band j.order x c f → a.Ok γ f →
    WithDebt j a (wedS 20 γ) x c e f u →
    ∃ v : ℋ j.St,
      (wedS 20 γ).Null (v - u) ∧
      WithDebt j a (zone γ) (x + Ep.p / 100) (c + 5*fine) e f v

/-- Set field component; copy both streams. -/
def plug {ι : Type} (u : State ι) (f : X 4 → ι → ℝ) : State ι :=
  (f, u.F, u.M)

/-- Rough: putting back feedback for a displacement u.
Difference from wave operator (paired with identity on streams)
is slow g (delayed) plus a small debt d. -/
def RoughRefund (j : Job) (γ : ℋ ℝ) : Prop :=
  ∀ (a : Start j) {c : ℝ} {u : ℋ j.St},
    (zone γ).Band j.order j.top c u → a.Ok γ u →
    ∃ g : ℋ j.Field,
      (full 20 γ).Band j.order slowCut (c + 5*fine) g ∧ a.Late (full 20 γ) g ∧
      let d : ℋ j.St := plug u (j.op u.h - g) - j.L u
      (zone γ).Band j.order eps0 (c - 0.009) d ∧ a.Ok γ d

open Ep (root streamV XState)
open ER (TenF)

/-- Gentle source: slow plus slot. -/
def GentleField (γ : ℋ ℝ) (c : ℝ) (f : ℋ TenF) : Prop :=
  ∃ s : ℋ TenF, Ep.Slot γ c s ∧ (full 20 γ).Band root slowCut c (f - s)

/-- Gentle field, both streams unrestricted except for cost. -/
structure Gentle (γ : ℋ ℝ) (c : ℝ) (f : ℋ XState) : Prop where
  h : GentleField γ c f.h
  F : (streamV γ).Bd c f.F
  M : (streamV γ).Bd c f.M

/-- Restoration term for the defect of a nominal wave reply:
`D u` embedded in the state, minus L applied to the embedded u. -/
def restore (u : ℋ TenF) : ℋ XState :=
  State.field (Job.nominal.op u) - Ep.nominal (State.field u)

/-- Nominal: putting back feedback. Difference from wave operator
is gentle. Price is computed excluding long terms. -/
structure NominalRefund (γ : ℋ ℝ) : Prop where
  gentle {c : ℝ} {u : ℋ TenF} :
    (full 20 γ).Band root 2 c u →
    Gentle γ (c + 100*broad) (restore u)
  with_peel : @γ = (0 : ℋ ℝ) → ∀ {c : ℝ} {u : ℋ TenF},
    (full 20 γ).Cap 2 u → WithPeel .nominal γ 2 c u →
    Gentle γ (c + 100*broad) (restore u)

/-! ### Small-cap solvers -/

/-- Rough: delayed slow input solved up to small debt. -/
def RoughSlow (j : Job) (γ : ℋ ℝ) : Prop :=
  ∀ (a : Start j) {c : ℝ} {f : ℋ j.Field},
    (full 20 γ).Band j.order slowCut c f → a.Late (full 20 γ) f →
    ∃ u : ℋ j.St, WithDebt j a (zone γ) eps0 (c + 20*fine) (c - 0.006)
      (State.field f) u

/-- Certificate: u solves the nominal problem with input f, up to
high accuracy priced relative to its budget c. Also for mixed estimates. -/
structure Cert (γ : ℋ ℝ) (x c : ℝ) (f u : ℋ XState) : Prop where
  band : (zone γ).Band root x c u
  err : (zone γ).Band root x (c - 25 * Ep.theta) (f - Ep.nominal u)

/-- Nominal: any gentle input solved up to tiny debt. -/
def GentleSolver (γ : ℋ ℝ) : Prop :=
  ∀ {c : ℝ} {f : ℋ XState}, Gentle γ c f →
    ∃ u : ℋ XState, Cert γ eps0 (c + 0.013) f u

end

/-! ## Tools -/

section

/-! ### Starts -/

namespace Start

variable {j : Job} {a : Start j}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : View K (X 4)} {u v : ℋ (X 4 → E)}

lemma Late.onTime (h : a.Late d u) : a.On d u := by
  intro r
  obtain ⟨t, ht, _, hu⟩ := h r
  exact hu.restrict (through_mono <| ht.mono fun h => h.le)

lemma Late.add (hu : a.Late d u) (hv : a.Late d v) : a.Late d (u + v) := by
  intro r
  obtain ⟨s, ls, gs, ns⟩ := hu r
  obtain ⟨t, lt, gt, nt⟩ := hv r
  rcases (Ev.or_iff.mp <| Ev.all <| le_total s t) with h | h
  · exact ⟨s, ls, gs, ns.add (nt.restrict (through_mono h))⟩
  · exact ⟨t, lt, gt, (ns.restrict (through_mono h)).add nt⟩

variable [Epoch] {γ : ℋ ℝ}

lemma On.field {u : ℋ j.Field} (hu : a.On (full 20 γ) u) :
    a.Ok γ (State.field u) :=
  fun r => .field (hu r)

lemma Ok.h {u : ℋ j.St} (hu : a.Ok γ u) :
    a.On (full 20 γ) u.h :=
  fun r => (hu r).h

end Start

variable [Epoch]

/-! ### Local budget -/

namespace Tariff

variable [Ladder] {j : Job} {x ℓ : ℝ}

omit [Ladder] in
lemma broadCase (h : j.Range x) : Tariff j x broad :=
  ⟨h, .inl rfl⟩

lemma fineCase (r : j.rough) : Tariff j eps0 fine :=
  ⟨j.cheap, .inr ⟨r, rfl, rfl⟩⟩

lemma ge_fine (h : Tariff j x ℓ) : fine ≤ ℓ := by
  rcases h.2 with rfl | ⟨_, _, rfl⟩ <;> price

lemma nonneg (h : Tariff j x ℓ) : 0 ≤ ℓ := (show 0 ≤ fine by price).trans h.ge_fine

lemma limit (h : Tariff j x ℓ) : x ≤ Epoch.big 600000 := by
  apply h.1.2.trans
  unfold Job.limit
  split <;> price

lemma step_large (h : Tariff j x ℓ) : x + χ ≤ Epoch.big 700000 := by
  price only [h.limit]

lemma toll (h : Tariff j x ℓ) {z : ℝ} (le : z ≤ x + χ) : j.Toll z ℓ := by
  rcases h.2 with rfl | ⟨hr, rfl, rfl⟩
  · exact .inl ⟨le.trans h.step_large, le_rfl⟩
  · exact .inr ⟨hr, by price only [le], by price⟩

lemma broad_lift {z : ℝ} (le : z ≤ Epoch.big 700000) : liftFee z ≤ broad :=
  (show liftFee z ≤ liftFee (Epoch.big 700000) by price only [le]).trans (by price)

lemma fine_lift {z : ℝ} (le : z ≤ eps0 + χ) : liftFee z ≤ fine :=
  (show liftFee z ≤ liftFee (eps0 + χ) by price only [le]).trans (by price)

lemma lift (h : Tariff j x ℓ) {z : ℝ} (le : z ≤ x + χ) : liftFee z ≤ ℓ := by
  rcases h.2 with rfl | ⟨_, rfl, rfl⟩
  · exact broad_lift (le.trans h.step_large)
  · exact fine_lift le

lemma diff (h : Tariff j x ℓ) : 10 * (x + χ) ≤ ℓ := by
  rcases h.2 with rfl | ⟨_, rfl, rfl⟩
  · price only [h.limit]
  · price

end Tariff

namespace Route

variable {j : Job} {γ : ℋ ℝ} {C : j.Coil} {b : Bool} {t : ℝ} {f : ℋ j.Field}

-- Here @ at Route indices avoids eta-expanding (for cases).

lemma marked (h : Route j @γ @C true t @f) : @γ = (0 : ℋ ℝ) := by
  cases h
  rfl

lemma unmarked (h : Route j @γ @C b t @f) (r : j.rough) : b = false := by
  cases h with
  | peel => cases r
  | _ => rfl

lemma nonneg (h : Route j @γ @C b t @f) : 0 ≤ t := by
  cases h with
  | save lo _ => price only [lo.1]
  | _ => price

end Route

lemma plug_sub {ι : Type} (u : State ι) (f : X 4 → ι → ℝ) :
    plug u f = u - State.field (u.h - f) := by
  refine Prod.ext (sub_sub_cancel u.h f).symm (Prod.ext ?_ ?_)
  · exact (sub_zero u.F).symm
  · exact (sub_zero u.M).symm

/-! ### Wave operator estimates -/

open Ep (root)

lemma order_range [Ladder] (j : Job) : 2 ≤ j.order ∧ j.order ≤ root := by
  have h : (100 : ℝ) ≤ root := by price
  have k : 100 ≤ root := by exact_mod_cast h
  cases j <;> simp only [Job.order] <;> omega

lemma bare55 {γ : ℋ ℝ} : (full 20 γ).bare.Sub (Ep.workV 55) :=
  (full_mono (γ := γ) (show Ev ((20 : ℝ) ≤ 55) from Ev.all (by norm_num))).bare

variable {d : View K (X 4)} {j : Job} {u v : ℋ j.Field} {x y c : ℝ}

lemma op_add (hu : d.Cap x u) (hv : d.Cap y v) :
    d.Null (j.op (u+v) - (j.op u + j.op v)) := by
  refine View.Null.zero.germ fun z hz => ?_
  evt [hu.uc z hz 2 le_top, hv.uc z hz 2 le_top] with a b
  filter_upwards [a.ev_nat, b.ev_nat] with z a b
  exact (sub_eq_zero.mpr (Twin.single_add _ a b)).symm

lemma CoeffBand.op_null (b : CoeffBand j) (s : d.bare.Sub (Ep.workV 55)) (h : d.Null u) :
    d.Null (j.op u) :=
  h.single (b.restrict s).cap

lemma CoeffBand.op [Ladder] (b : CoeffBand j) (s : d.bare.Sub (Ep.workV 55))
    (lo : 2 * Ep.p ≤ x) (h : d.Band j.order x c u) :
    d.Band j.order x (c + fine + 2*x) (j.op u) :=
  (h.single (((b.lower (order_range j).2).restrict s).widen lo)).grow (by price only [lo])

end

/-! ## Parametrix assembly -/

section Rough

variable [Epoch] [Ladder]
variable {j : Job} {γ : ℋ ℝ} {a : Start j} {x c ℓ : ℝ} {f : ℋ j.St}

/-- Solve the local acceleration part and put back feedback.
This leaves a slow source g to solve plus a cheaply priced debt d,
and an error to arbitrary precision N. -/
private lemma rough_first (r : j.rough) (wave : WaveSolver j γ 0) (refund : RoughRefund j γ)
    (t : Tariff j x ℓ) (N : ℝ)
    (hf : (zone γ).Band j.order x c f) (start : a.Ok γ f) :
    ∃ (u : ℋ j.St) (g : ℋ j.Field) (d : ℋ j.St),
      ((zone γ).Band j.order (x + χ) (c + 20*ℓ) u ∧ a.Ok γ u) ∧
      ((full 20 γ).Band j.order slowCut (c + 25*ℓ) g ∧ a.Late (full 20 γ) g) ∧
      ((zone γ).Band j.order eps0 (c + 20*ℓ - 0.009) d ∧ a.Ok γ d) ∧
      (zone γ).Band j.order (x + χ) N (f - j.L u - State.field g - d) := by
  obtain ⟨v, hv⟩ := wave a t (.rough r) hf.h start.h N
  rw [zero_mul, add_zero] at hv
  obtain ⟨g₀, hg₀, later, tail⟩ := hv.err

  let u : ℋ j.St := plug f v
  have hh := hf.bd.mono (show c ≤ c + 20*ℓ by price only [t.nonneg])
  have ub : (zone γ).Band j.order (x + χ) (c + 20*ℓ) u := ⟨hv.band rfl, hh.F, hh.M⟩
  have us : a.Ok γ u := fun h => ⟨hv.start h, (start h).F, (start h).M⟩
  obtain ⟨g₁, hg₁, late', debt⟩ := refund a (ub.widen t.1.step) us
  let d : ℋ j.St := plug f (j.op v - g₁) - j.L u
  refine ⟨u, g₀+g₁, d, ⟨ub, us⟩, ⟨?_, later.add late'⟩, debt, ?_⟩
  · exact (hg₀.add_max hg₁).grow (by price only [t.nonneg, t.ge_fine])
  · have ht := SView.Band.field (d := zone γ) tail
    apply ht.congr
    evt []
    dsimp only [d]
    rw [plug_sub]
    simp only [State.field_add, State.field_sub]
    abel

private lemma rough_budget (r : j.rough) {g : ℝ} (h : j.Budget x g) :
    ∃ ℓ, Tariff j x ℓ ∧ 45 * ℓ ≤ g := by
  rcases h.2 with rfl | ⟨rfl, rfl⟩
  · refine ⟨_, .broadCase h.1, ?_⟩
    rw [Job.loss, ite_eq_left r]
    price
  · refine ⟨_, .fineCase r, ?_⟩
    rw [Job.base, ite_eq_left r]
    price

/-- Rough parametrix: add a slow correction at small cap to
the wave solve, rolling the two small-cap debts together. -/
theorem rough_step (r : j.rough) (fw : Forward j γ)
    (wave : WaveSolver j γ 0) (refund : RoughRefund j γ)
    (slow : RoughSlow j γ) : Parametrix j γ := by
  intro a x fee h f c hf hs N
  obtain ⟨ℓ, t, enough⟩ := rough_budget r h
  obtain ⟨u, g, d, ⟨ub, us⟩, ⟨gb, later⟩, ⟨db, ds⟩, tail⟩ :=
    rough_first r wave refund t N hf hs
  obtain ⟨v, p⟩ := slow a gb later
  have vc := p.band.cap.mono (Job.eps_le_top j)
  have vs : a.Ok γ v := p.start
  have add := fw.add (ub.cap.mono h.1.step) vc

  refine ⟨u+v, d + (State.field g - j.L v), ⟨?_, us.add vs⟩, ⟨?_, ?_⟩, ?_⟩
  · exact (ub.add_max (p.band.widen h.1.le_step)).grow (by price only [enough, t.ge_fine])
  · apply (db.add_max p.err).grow
    rw [Job.base, ite_eq_left r]
    price only [enough, t.nonneg]
  · exact ds.add (later.onTime.field.sub (vs.forward vc fw))
  · apply (tail.sub add.band).congr
    evt []
    abel

end Rough

section Nominal

variable [Epoch]
open Ep (root streamV XState)
open ER (TenF)

lemma GentleField.add_slow {γ : ℋ ℝ} {c : ℝ} {f g : ℋ TenF}
    (h : GentleField γ c f) (s : (full 20 γ).Band root slowCut c g) :
    GentleField γ c (f + g) := by
  obtain ⟨_, slot, b⟩ := h
  exact ⟨_, slot, (b.add s).congr (Ev.all (sub_add_eq_add_sub ..))⟩

variable [Ladder]
variable {γ : ℋ ℝ} {x t c : ℝ} {mark : Bool} {f : ℋ XState}

/-- Key nominal step. Up to a tail (error of cost N), the remaining
defect is gentle.

Used for special estimates too, particularly with WaveResult.partner. -/
lemma nominal_wave
    {C : Job.nominal.Coil} (wave : WaveSolver .nominal γ C) (refund : NominalRefund γ)
    (width : Job.nominal.Range x) (r : Route .nominal γ C mark t f.h)
    (hf : (zone γ).Band root x c f) (N : ℝ) :
    ∃ (u : ℋ TenF) (g : ℋ XState),
      WaveResult .nominal γ C {} mark (x + χ) (c + 20*broad + t*Ep.b) N f.h u ∧
      Gentle γ (c + 20*broad + t*Ep.b + 100*broad) g ∧
      (zone γ).Band root (x + χ) N (f - Ep.nominal (State.field u) - g) := by
  obtain ⟨u, q⟩ := wave {} (.broadCase width) r hf.h (by rintro ⟨⟩) N

  have deferral : Gentle γ (c + 20*broad + t*Ep.b + 100*broad) (restore u) := by
    have le := width.step.trans Job.nominal_top.le
    cases mark with
    | false => exact refund.gentle ((q.band rfl).widen le)
    | true =>
      obtain ⟨v, p, s⟩ := q.peel rfl
      exact refund.with_peel r.marked (q.cap.mono le) ⟨v, p, s.widen le⟩

  obtain ⟨g, hg, _, tail⟩ := q.err
  have hh := hf.bd.mono
    (show c ≤ c + 20*broad + t*Ep.b + 100*broad by price only [r.nonneg])
  refine ⟨u, restore u + plug f g, q, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact deferral.h.add_slow (hg.grow (by price))
  · exact deferral.F.add hh.F
  · exact deferral.M.add hh.M
  · have tail' := SView.Band.field (d := zone γ) tail
    apply tail'.congr
    evt []
    dsimp only [restore]
    rw [plug_sub]
    simp only [State.field_sub]
    abel

/-- Nominal parametrix: add a gentle correction at small cap
to the wave solve; the resulting debt has very high precision. -/
theorem nominal_step (fw : Forward .nominal γ)
    (wave : WaveSolver .nominal γ 0)
    (refund : NominalRefund γ) (solve : GentleSolver γ) :
    Parametrix .nominal γ := by
  intro a x fee h f c hf _ N
  have eq : fee = 2.07 * Ep.b := h.2.elim id And.right
  subst fee

  obtain ⟨u, g, q, soft, tail⟩ := nominal_wave wave refund h.1 .nominal hf N
  obtain ⟨v, p⟩ := solve soft

  have uf := SView.Band.field (d := zone γ) (q.band rfl)
  have vb := p.band.widen h.1.le_step
  have add := fw.add (uf.cap.mono h.1.step) (vb.cap.mono h.1.step)

  refine ⟨State.field u + v, _, ⟨?_, Start.nominal⟩, ⟨p.err.grow ?_, Start.nominal⟩, ?_⟩
  · exact (uf.add_max vb).grow (by price)
  · rw [show Job.nominal.base = 2.07 * Ep.b from rfl]; price
  · apply (tail.sub add.band).congr
    evt []
    dsimp only [Job.L]
    abel

end Nominal

/-! ## Lifting the wave component

Two consequences of the cavity lift that we use repeatedly.
In both we lift a field with error on wedge, to a similar problem on full.
The error itself can be extended causally.
-/

variable [Epoch] [Ground]
variable {j : Job} {γ : ℋ ℝ} {x c N : ℝ} {a : Start j} {u f : ℋ j.Field}

local notation "W" => (wed 20 γ)
local notation "V" => (full 20 γ)

/-- Lift with priced error. -/
lemma lift_tail (lift : Lifts j γ) (w : Weight γ)
    (lo : 4 * Ep.p ≤ x) (hi : x ≤ Epoch.big 700000) (le : N ≤ c)
    (hu : (W).Band j.order x c u)
    (hf : (V).Band j.order x c f)
    (err : (W).Band j.order x N (f - j.op u))
    (su : a.On W u) (sd : a.On W (j.op u)) (sf : a.On V f) :
    ∃ v : ℋ j.Field,
      (V).Band j.order (x + Ep.p / 100) (c + liftFee x) v ∧
      a.On V v ∧ (W).Null (v-u) ∧
      (V).Band j.order x N (f - j.op v) := by
  let ex := wed_domain w at20
  let e : ℋ j.Field := ex.extend (f - j.op u)
  have sub := (full_domain w at20).sub
  have eb := (ex.band err).restrict sub
  have ok : (W).Null (j.op u - (f-e)) :=
    (ex.error err.cap).congr (Ev.all (by intro; abel))
  have es : a.On V e := by
    intro p
    exact (ex.null_past (((sf p).restrict (through_sub wedge20)).sub (sd p))).restrict
      (through_sub sub)

  obtain ⟨v, b, n, eqd, ret⟩ := lift 20 (.inl rfl) x c lo hi u (f-e) a.ret a.time
    hu (hf.sub (eb.grow le)) ok (fun p => ⟨su p, (sf p).sub (es p)⟩)
  exact ⟨v, b, ret, n, (eb.add eqd.symm.band).congr (Ev.all (by
    intro
    change e + (f - e - j.op v) = _
    rw [← add_sub_assoc, add_sub_cancel]))⟩

/-- Lift, allowing a slow error as well. -/
lemma lift_wave [Ladder] (lift : Lifts j γ) (w : Weight γ)
    (lo : 4 * Ep.p ≤ x) (hi : x ≤ Epoch.big 700000) (le : N ≤ c)
    (hu : (W).Band j.order x c u)
    (hf : (V).Band j.order x c f)
    (err : WaveError j a W x c N (f - j.op u))
    (su : a.On W u) (sd : a.On W (j.op u)) (sf : a.On V f) :
    ∃ v : ℋ j.Field,
      (V).Band j.order (x + Ep.p / 100) (c + liftFee x) v ∧
      a.On V v ∧ (W).Null (v-u) ∧
      WaveError j a V x c N (f - j.op v) := by
  obtain ⟨g, gb, late, tail⟩ := err
  let ex := wed_domain w at20
  let s : ℋ j.Field := ex.extend g
  have sub := (full_domain w at20).sub
  have sb := (ex.band gb).restrict sub
  have late' : a.Late V s := by
    intro p
    obtain ⟨t, b, h, n⟩ := late p
    exact ⟨t, b, h, (ex.null_past n).restrict (through_sub sub)⟩

  have err : (W).Band j.order x N (f - s - j.op u) := by
    apply (tail.sub (ex.error gb.cap).band).congr
    evt []
    change (f-j.op u-g) - (s-g) = _
    rw [sub_sub_sub_cancel_right, sub_right_comm]
  have rhs : (V).Band j.order x c (f-s) := hf.sub (sb.widen (by price only [lo]))
  obtain ⟨v, b, r, h, n⟩ := lift_tail lift w lo hi le hu rhs err su sd
    (fun p => (sf p).sub (late'.onTime p))
  exact ⟨v, b, r, h, s, sb, late', n.congr (Ev.all (sub_right_comm ..))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
