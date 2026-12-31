module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Knot
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

/-!
# Rigging: gain for the concrete model

We put together here:

* The local jet price, scaled so its inputs are all bounded and so
  it earns a ripple factor;
* The resulting ledger of estimates, including the ripple gain in
  the secant estimate;
* The estimates with environment given by actual evaluation, using
  the cable hypotheses.

This validates the Picard iteration through the full outgoing
geometry (`rigged` plus `improves`).

Also gives two stability lemmas for dealing with high-order errors
(during normalization on the collar; when setting up the portal
estimate during editing).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

/-!
## A jet calculus with angular decay

We often want to maintain an extra factor of decay just for angle
dependence. We estimate oscillation by the jet of the difference with
the function restricted to angle zero (no derivative loss).

At a given spacetime test point the `Ripple` condition says we get an
extra small factor `τ` in this oscillation. Besides products, we show
how it goes through the Taylor estimate around a slow base. This is
for differences as well: if for example `x`, `y` cost `a` around the
base, with difference cost `b`, all with ripple `τ`, we want their
secant linearization error at cost `a * b` with that same ripple.
This is used for nonlinear gain in the WKB iteration.
-/

open EAlg.Reduced (Param)
open ContinuousLinearMap Filter
open scoped ContDiff

namespace Knot

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {j : ℕ} {x : Hy Sp} {τ a b : Hy ℝ}
variable {f g : Hy (Pad → E)}

def sill : Pad →L[ℝ] Pad := (inl ..).comp (fst ..)

theorem flicker_apply (f : Pad → E) (z : Pad) : flicker f z = f z - f (sill z) := rfl

structure Ripple (x : Hy Sp) (j : ℕ) (τ a : Hy ℝ) (f : Hy (Pad → E)) : Prop where
  jet (t : Hy ℝ) : AtCost j a f (x,t)
  osc (t : Hy ℝ) : AtCost j (a * τ) (flicker f) (x,t)

namespace Ripple

theorem sill_jet (h : Ripple x j τ a f) (t : Hy ℝ) : AtCost j a (f ∘ sill) (x,t) :=
  jet_pull sill (h.jet _)

theorem congr (h : Ripple x j τ a f)
    (he : ∀ t : Hy ℝ, Ev (g =ᶠ[𝓝 (x,t)] f)) :
    Ripple x j τ a g := by
  refine ⟨fun t => (h.jet t).congr (he t), fun t => (h.osc t).congr ?_⟩
  filter_upwards [he t, he 0] with _ e e0
  exact e.sub (e0.comp_tendsto (sill.continuous.tendsto _))

theorem eqOn (h : Ripple x j τ a f) {A : Set Sp} (op : IsOpen A) (hx : Ev (x ∈ A))
    (he : Ev (EqOn f g (padded A))) : Ripple x j τ a g :=
  h.congr fun _ => (he.and hx).mono fun h =>
    h.1.symm.eventuallyEq_of_mem ((padded_open op).mem_nhds h.2)

theorem fast (hτ : τ ≲ 1) (h : ∀ t : Hy ℝ, AtCost j (a * τ) f (x,t)) :
    Ripple x j τ a f :=
  ⟨fun t => (h t).relax (by ugrow [hτ]), fun t => (h t).sub (jet_pull sill (h _))⟩

theorem slow (h : ∀ t : Hy ℝ, AtCost j a f (x,t))
    (e : ∀ [UIdx] z, f (sill z) = f z) :
    Ripple x j τ a f :=
  ⟨h, fun _ => JetAt.zero.congr (.of_forall (Eventually.of_forall fun z =>
    sub_eq_zero.mpr (e z).symm))⟩

theorem peel {u : Hy (Sp → E)} (h : AtCost j a u x) :
    Ripple x j τ a (u ∘ Prod.fst) :=
  slow (fun _ => jet_pull (fst ℝ Sp ℝ) h) (fun _ => rfl)

theorem prod {g : Hy (Pad → F)} (h : Ripple x j τ a f) (k : Ripple x j τ a g) :
    Ripple x j τ a (fun z => (f z, g z)) :=
  ⟨fun t => (h.jet t).prodMk (k.jet t), fun t => (h.osc t).prodMk (k.osc t)⟩

theorem add (h : Ripple x j τ a f) (k : Ripple x j τ a g) :
    Ripple x j τ a (f + g) := by
  refine ⟨fun t => (h.jet t).add (k.jet t), fun t => ?_⟩
  simp only [map_add]; exact (h.osc t).add (k.osc t)

theorem neg (h : Ripple x j τ a f) : Ripple x j τ a (-f) := by
  refine ⟨fun t => (h.jet t).neg, fun t => ?_⟩
  simp only [map_neg]; exact (h.osc t).neg

theorem clm {g : Hy (Pad → E →L[ℝ] F)} (k : Ripple x j τ a g) (h : Ripple x j τ b f) :
    Ripple x j τ (a * b) (fun z => g z (f z)) := by
  refine ⟨fun t => (k.jet t).clm_apply (h.jet t) (.const _), fun t => ?_⟩
  have e := (k.osc t).clm_apply (h.jet t) (.const _)
  have d := (k.sill_jet t).clm_apply (h.osc t) (.const _)
  refine ((e.relax (by ugrow [])).add (d.relax (by ugrow []))).congr ?_
  refine .of_forall (Eventually.of_forall fun z => ?_)
  simp only [flicker_apply, Function.comp_apply, sub_apply, map_sub, sub_add_sub_cancel]

variable {r : Hy (Pad → E)} {p : E} [CompleteSpace F] {H : E → F}

/-- Lipschitz estimate around a slow base, itself with a ripple gain:
use Lipschitz both for the comparison with the base, and for the
comparison between the two angles. -/
theorem lip (er : ∀ [UIdx] z, r (sill z) = r z)
    (hr : ∀ t : Hy ℝ, Appears j r (x,t) p)
    (hf : Ripple x j τ a (f - r)) (ha : a ≺ 1)
    (cd : ContDiffAt ℝ (j+1 : ℕ) H p) :
    Ripple x j τ a (H ∘ f - H ∘ r) := by
  have ef (t) := (hr t).shift (hf.jet t) ha
  refine ⟨fun t => (ef t).lip (hr t) (hf.jet t) cd, fun t => ?_⟩
  have e : Appears j (f ∘ sill) (x,t) p := ⟨jet_pull sill (ef 0).jet, (ef 0).near⟩
  have o : AtCost j (a * τ) (f - f ∘ sill) (x,t) :=
    (hf.osc t).congr (.of_forall (Eventually.of_forall fun z => by
      simp only [flicker_apply, Pi.sub_apply, Function.comp_apply, er, sub_sub_sub_cancel_right]))
  exact ((ef t).lip e o cd).congr (.of_forall (Eventually.of_forall fun z => by
    simp only [flicker_apply, Pi.sub_apply, Function.comp_apply, er, sub_sub_sub_cancel_right]))

/-- The linearization at a slow base. The chord coefficient comparing
`f` and `g`, minus the derivative, keeps the ripple estimate! -/
theorem linear {v : Hy (Pad → E)}
    (er : ∀ [UIdx] z, r (sill z) = r z)
    (hr : ∀ t : Hy ℝ, Appears j r (x,t) p)
    (hf : Ripple x j τ a (f - r)) (hg : Ripple x j τ a (g - r)) (ha : a ≺ 1)
    (h : Ripple x j τ b (f - g)) (hv : Ripple x j τ (a*b) (f - g - v))
    (cd : ContDiffAt ℝ (j+2 : ℕ) H p) :
    Ripple x j τ (a*b) (fun z => fderiv ℝ H (r z) (v z) - (H (f z) - H (g z))) := by
  have hd : ContDiffAt ℝ (j+1 : ℕ) (chord H) (p,p) :=
    contDiffAt_chord (by rw [← Nat.cast_succ, segment_same]; rintro _ rfl; exact cd) (by simp)
  have ch := lip (f := fun z => (f z, g z)) (r := fun z => (r z, r z))
    (fun z => Prod.ext (er z) (er z)) (fun t => (hr t).prod (hr t)) (hf.prod hg) ha hd
  have d : Ripple x j τ 1 (fderiv ℝ H ∘ r) :=
    slow (fun t => ((hr t).comp (cd.fderiv_right (by exact_mod_cast (j+1).le_succ))).jet)
      (fun z => congrArg (fderiv ℝ H) (er z))
  have rem := d.clm hv
  simp only [one_mul] at rem
  refine ((ch.clm h).add rem).neg.congr fun t => ?_

  have ef := (hr t).shift (hf.jet t) ha
  have eg := (hr t).shift (hg.jet t) ha
  exact (ef.secant eg (cd.of_le (by exact_mod_cast Nat.le_add_left 1 (j+1)))).mono fun e =>
    e.mono fun z he => by
      simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply,
        sub_apply, chord_diag, he]
      rw [map_sub _ (_ - _) _, sub_add_sub_cancel, neg_sub]

end Ripple

end Knot

/-!
## Local chart to ledger

The WKB jet calculation is large; we can do the nonlinear estimates
using a small abstraction (`Chart` to `Ledger`) that hides this
particular jet space. We have a scaled price chart for each test point.
The chart reads off jets, at that scale, on the whole set we're working
on (not just the test point). We give the Taylor estimates at the
test point with the scaling *fixed* in the jets.
-/

variable {d : Deck} {q b k j : ℕ} {flag : Prop} {A : Set Sp} {a : Hy ℝ}
variable {S : Hy Screen} {s : Screen} {r : Scale} {μ : Hy ℝ}

namespace Knot

/-! ## Price at a scale -/

/-- A scaling factor, `w^4` on the points of interest. -/
def factor (s : Screen) (p : Sp) := max 1 (s.w p) ^ 4

theorem factor_ne (s : Screen) (p : Sp) : factor s p ≠ 0 :=
  (pow_pos (zero_lt_one.trans_le (le_max_left ..)) _).ne'

/-- Read a defect in the new units at `p`. -/
def scale (s : Screen) (p : Sp) : Defect →ₗ[ℝ] (Pad → T × ℝ) where
  toFun u z := (u.1 z, (factor s p)⁻¹ ^ 2 • u.2 z.1)
  map_add' _ _ := funext fun _ => Prod.ext rfl (smul_add ..)
  map_smul' r _ := funext fun _ => Prod.ext rfl (smul_comm _ r _)

/-- Overall price (a better bound for del than for eik). -/
def Cost (S : Hy Screen) (A : Set Sp) (j : ℕ) (a : Hy ℝ) (u : Hy Defect) :=
  ∀ p : Hy Sp, Ev (p ∈ A) → ∀ t : Hy ℝ, AtCost j a (scale S p u) (p,t)

/-- Ripple budget for a scaled term. -/
abbrev ratio (s : Screen) (p : Sp) := factor s p / s.H p

/-- Also with ripple gain. -/
def RCost (S : Hy Screen) (A : Set Sp) (j : ℕ) (a : Hy ℝ) (u : Hy Defect) :=
  ∀ p : Hy Sp, Ev (p ∈ A) → Ripple p j (ratio S p) a (scale S p u)

section
variable {u : Hy Defect}

theorem factor_eq {p : Hy Sp} (m : Money r q (S.w p) (S.H p)) :
    Ev (factor S p = S.w p ^ 4) :=
  m.mild.mono fun h => congrArg (· ^ 4) (max_eq_right h)

theorem Cost.del (h : Cost S A j a u) : JB (padded A) j a u.1 :=
  fun z hz => (h z.1 hz z.2).fst

theorem Cost.eik (h : Cost S A j a u)
    (le : ∀ p : Hy Sp, Ev (p ∈ A) → factor S p ^ 2 * a ≲ μ) :
    JB A j μ u.2 := by
  intro p hp
  have e := jet_pull (inl ℝ Sp ℝ) (y := p) (h p hp 0).snd
  refine ((e.const_smul (.refl _)).relax (le p hp)).congr (.of_forall (Eventually.of_forall fun z => ?_))
  change _ = _ • (factor S p)⁻¹ ^ 2 • u.2 z
  rw [inv_pow, smul_inv_smul₀ (pow_ne_zero _ (factor_ne _ _))]

theorem Cost.through (h : Cost S A j a u) (bank : Bank r S q A) (easy : Easy S A) :
    Through S A j a u :=
  ⟨h.del, fun p hp => h.eik (fun _ hx => by ugrow [factor_eq (bank _ hx), easy _ hx])
    p (hp.mono (·.1))⟩

/-- Two uses of amplitude decay. First, scaling has already absorbed
phase growth into the fast fields; this gives a strong unweighted
estimate for del. Second, by keeping track of the ripple term, we
get a weighted estimate on its oscillatory part as well, affording
another transport step. -/
theorem RCost.purse (h : RCost S A j (β r * a) u) (bank : Bank r S q A) :
    Purse S A j (χ r * a) (β r * a) u := by
  have k : Cost S A j (β r * a) u := fun p hp => (h p hp).jet
  refine ⟨k.del, fun z hz => ((h z.1 hz).osc z.2).fst.relax ?_, k.eik fun p hp => ?_⟩
  · have m := bank z.1 hz
    unfold Screen.aw' Screen.aw ratio
    ugrow [m.basic, m.pay, factor_eq m]
  · have m := bank p hp
    ugrow [m.pay, factor_eq m]

end

/-! ## Ledger

To pass from pointwise prices to the estimates we'll need, isolate
an interface that won't expose the details of the price jet space.
An operand contains everything but frequency that's relevant for a
bill. -/

abbrev Operand := (Sp → Param) × Rep

abbrev fee (K : ℝ) (x : Operand) : Defect :=
  x.2.defect Reduced.qform K x.1

abbrev idle (d : Deck) (S : Screen) : Operand := (dryAir d, (d.calm S).2)

abbrev actual (d : Deck) (K : ℝ) (x : Cargo) : Operand := (d.air K x, x.2)

abbrev trend (d : Deck) (y : Cargo) : Operand := (airSlope d (y.1, y.2.g), y.2)

structure Budgeted (S : Hy Screen) (A : Set Sp) (j : ℕ) (a : Hy ℝ) (x : Hy Operand) : Prop where
  env : JB A j a x.1
  rep : Weight S A (j+2) a x.2

def Twice (r : Rep) (z : Pad) : Prop :=
  ContDiffAt ℝ 2 r.g z.1 ∧ ContDiffAt ℝ 2 r.amp z ∧ ContDiffAt ℝ 2 r.φ z.1

def SmoothRep (A : Set Sp) (x : Hy Operand) :=
  Ev (∀ z ∈ padded A, Twice x.2 z)

variable {x y : Hy Operand}

theorem Budgeted.add (hx : Budgeted S A j a x) (hy : Budgeted S A j a y) :
    Budgeted S A j a (x+y) :=
  ⟨hx.env.add hy.env, hx.rep.add hy.rep⟩

theorem Budgeted.mono (hx : Budgeted S A j a x) (ha : a ≲ μ) : Budgeted S A j μ x :=
  ⟨hx.env.mono ha, hx.rep.mono ha⟩

theorem Budgeted.of_diff (hy : Budgeted S A j a y) (h : Budgeted S A j μ (x-y)) (ha : μ ≲ a) :
    Budgeted S A j a x := by
  simpa only [sub_add_cancel] using (h.mono ha).add hy

theorem twice_of_cost {f : Hy Rep} (hf : Weight S A (j+2) a f) :
    Ev (∀ z ∈ padded A, Twice f z) := by
  have t := hf.lower (Nat.le_add_left 2 j)
  filter_upwards [t.g.cd, t.amp.cd, t.φ.cd] with _ hg ha hf z hz
  exact ⟨by simpa using hg z.1 hz, by simpa using ha z hz, by simpa using hf z.1 hz⟩

theorem Budgeted.smooth (hx : Budgeted S A j a x) : SmoothRep A x :=
  twice_of_cost hx.rep

def Vicinity (d : Deck) (r : Scale) (S : Hy Screen) (A : Set Sp) (j : ℕ) (x : Hy Operand) :=
  Budgeted S A j (β r) (x - idle d S)

theorem Vicinity.of_diff (hy : Vicinity d r S A j y)
    (h : Budgeted S A j μ (x-y)) (ha : μ ≲ β r) : Vicinity d r S A j x := by
  refine Budgeted.of_diff hy ?_ ha
  simpa only [sub_sub_sub_cancel_right]

theorem idle_budget [CableAPI] (c : d.Crew r S q b) (ha : A ⊆ d.active) (hj : j + 2 < q) :
    Budgeted S A j 1 (idle d S) :=
  ⟨((fixed_air c.toFirm (by omega)).voice c.toFirm (flag := True)).jb.restrict ha,
    (calm_cost c hj).restrict ha⟩

/-- Taylor estimates once operand changes are known:
within an O(β) vicinity admit
* Lipschitz estimate;
* product estimate on mixed increments (with the mixed error in
  the operands also of product size);
* secant estimate against the linear model (when also paying the
  error against the trend for the operands).

Here `trend` combines representative variations (which pass through
unchanged) with a slow linear environment response; the model is
exactly what would be induced in the fee, at rest and zero wavelength. -/
structure Ledger (d : Deck) (r : Scale) (S : Hy Screen) (A : Set Sp) (j : ℕ) : Prop where
  lip {x y : Hy Operand} {a : Hy ℝ}
    (hx : Vicinity d r S A j x) (hy : Vicinity d r S A j y) (h : Budgeted S A j a (x-y)) :
    Cost S A j a (fee r.K x - fee r.K y)
  mixed {x y x' y' : Hy Operand} {a μ : Hy ℝ}
    (hx : Vicinity d r S A j x) (hy : Vicinity d r S A j y)
    (hx' : Vicinity d r S A j x') (hy' : Vicinity d r S A j y')
    (h : Budgeted S A j μ (x-y))
    (hxx : Budgeted S A j a (x'-x)) (hyy : Budgeted S A j a (y'-y))
    (hm : Budgeted S A j (a*μ) (x' - y' - (x-y))) :
    Cost S A j (a*μ) (fee r.K x' - fee r.K y' - (fee r.K x - fee r.K y))
  linear {x y : Hy Operand} {a : Hy ℝ} {v : Hy Cargo}
    (hx : Vicinity d r S A j x) (hy : Vicinity d r S A j y)
    (h : Budgeted S A j a (x-y)) (hv : SmoothRep A (trend d v))
    (hv' : Budgeted S A j (β r * a) (x - y - trend d v)) :
    RCost S A j (β r * a) (d.system S (rig d) v - (fee r.K x - fee r.K y))

/-! ## Deriving the estimates with local charts -/

/-- Read a wavelength (possibly zero) and operand into a rescaled
jet via `L`. This is linear (on smooth inputs). Map further by
`F` to recover the scaled bill.

* The idle input (no wave, wavelength zero) yields only a slow jet
  and has a standard point of appearance, where F is smooth.
* We take differences to the idle input with cost including ripple.
* Change from idle along a `trend` identifies the derivative with
  our model.
-/
structure Chart (d : Deck) (S : Hy Screen) (A : Set Sp) (j : ℕ) (p : Hy Sp)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  op : IsOpen A
  here : Ev (p ∈ A)
  rest : Budgeted S A j 1 (idle d S)
  L : Hy (ℝ → Operand → Pad → E)
  F : E → T × ℝ
  sub [UIdx] {x y : Operand} {z} (p q : ℝ) (hx : Twice x.2 z) (hy : Twice y.2 z) :
    L (p-q) (x-y) z = L p x z - L q y z
  bound {k a : Hy ℝ} {x : Hy Operand} (hk : k ≲ a) (hx : Budgeted S A j a x) :
    Ripple p j (ratio S p) a (L k x)
  sounds (K x) [UIdx] : F ∘ L K⁻¹ x = scale S p (fee K x)
  slow [UIdx] (z) : L 0 (idle d S) (sill z) = L 0 (idle d S) z
  appears : ∃ w, (∀ t : Hy ℝ, Appears j (L 0 (idle d S)) (p,t) w) ∧
    ContDiffAt ℝ (j+2 : ℕ) F w
  change : Ev (∀ z ∈ padded A, ∀ y : Cargo, Twice y.2 z →
    fderiv ℝ F (L 0 (idle d S) z) (L 0 (trend d y) z) =
      scale S p (d.system S (rig d) y) z)

variable {p : Hy Sp}

namespace Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : Chart d S A j p E)

theorem eqOn_sub (hx : SmoothRep A x) (hy : SmoothRep A y) (s t : Hy ℝ) :
    Ev (EqOn (c.L (s-t) (x-y)) (c.L s x - c.L t y) (padded A)) :=
  filter_all _i => fun _ hz => c.sub _ _ ((¡hx) _ hz) ((¡hy) _ hz)

theorem eqOn_diff (hx : SmoothRep A x) (hy : SmoothRep A y) (s : Hy ℝ) :
    Ev (EqOn (c.L 0 (x-y)) (c.L s x - c.L s y) (padded A)) := by
  simpa only [sub_self] using c.eqOn_sub hx hy s s

structure Entry (c : Chart d S A j p E) (r : Scale) (x : Hy Operand) : Prop where
  smooth : SmoothRep A x
  near : Ripple p j (ratio S p) (β r) (c.L r.K⁻¹ x - c.L 0 (idle d S))

theorem entry (hx : Vicinity d r S A j x) : Entry c r x := by
  have h := (c.rest.of_diff hx (β_tiny r).bound).smooth
  exact ⟨h, (c.bound (by simpa only [sub_zero] using (Kinv_β r).bound) hx).eqOn
    c.op c.here (c.eqOn_sub h c.rest.smooth _ _)⟩

theorem diff (hx : c.Entry r x) (hy : c.Entry r y) (h : Budgeted S A j a (x-y)) :
    Ripple p j (ratio S p) a (c.L r.K⁻¹ x - c.L r.K⁻¹ y) :=
  (c.bound .zero h).eqOn c.op c.here (c.eqOn_diff hx.smooth hy.smooth _)

theorem Entry.shift {c : Chart d S A j p E} {t : Hy ℝ} {w} (hx : c.Entry r x)
    (e : Appears j (c.L 0 (idle d S)) (p,t) w) :
    Appears j (c.L r.K⁻¹ x) (p,t) w :=
  e.shift (hx.near.jet t) (β_tiny _)

private theorem smooth_sub (hx : SmoothRep A x) (hy : SmoothRep A y) :
    SmoothRep A (x-y) := by
  unfold SmoothRep
  filter_upwards [hx, hy] with _ hx hy z hz
  have g := hx z hz
  have h := hy z hz
  exact ⟨g.1.sub h.1, g.2.1.sub h.2.1, g.2.2.sub h.2.2⟩

theorem remainder {v : Hy Operand} (hx : c.Entry r x) (hy : c.Entry r y)
    (hv : SmoothRep A v) (hm : Budgeted S A j a (x-y-v)) :
    Ripple p j (ratio S p) a (c.L r.K⁻¹ x - c.L r.K⁻¹ y - c.L 0 v) :=
  (c.bound .zero hm).eqOn c.op c.here
    (filter_all _i =>
      (¡(c.eqOn_diff (smooth_sub hx.smooth hy.smooth) hv 0)).trans
        (fun _ hz => congrArg₂ (· - ·) ((¡(c.eqOn_diff hx.smooth hy.smooth r.K⁻¹)) hz) rfl))

theorem lip (hx : c.Entry r x) (hy : c.Entry r y) (h : Budgeted S A j a (x-y)) :
    ∀ t : Hy ℝ, AtCost j a (scale S p (fee r.K x - fee r.K y)) (p,t) := by
  intro t
  simp only [map_sub, ← c.sounds]
  obtain ⟨_, e, hc⟩ := c.appears
  exact (hx.shift (e t)).lip (hy.shift (e t)) ((c.diff hx hy h).jet t)
    (hc.of_le (by exact_mod_cast (j+1).le_succ))

theorem mixed {x' y' : Hy Operand}
    (hx : c.Entry r x) (hy : c.Entry r y) (hx' : c.Entry r x') (hy' : c.Entry r y')
    (h : Budgeted S A j μ (x-y))
    (hxx : Budgeted S A j a (x'-x)) (hyy : Budgeted S A j a (y'-y))
    (hm : Budgeted S A j (a*μ) (x' - y' - (x-y))) :
    ∀ t : Hy ℝ, AtCost j (a*μ)
      (scale S p (fee r.K x' - fee r.K y' - (fee r.K x - fee r.K y))) (p,t) := by
  intro t
  simp only [map_sub, ← c.sounds]
  obtain ⟨_, e, hc⟩ := c.appears
  specialize e t
  exact (hx.shift e).mixed (hy.shift e) (hx'.shift e) (hy'.shift e)
    ((c.diff hx hy h).jet t) ((c.diff hx' hx hxx).jet t) ((c.diff hy' hy hyy).jet t)
    (((c.remainder hx' hy' (smooth_sub hx.smooth hy.smooth) hm).eqOn c.op c.here
      ((c.eqOn_diff hx.smooth hy.smooth _).mono fun e _ hz => congrArg₂ (· - ·) rfl (e hz))).jet t) hc

theorem linear {v : Hy Cargo} (hx : c.Entry r x) (hy : c.Entry r y) (h : Budgeted S A j a (x-y))
    (hv : SmoothRep A (trend d v)) (hv' : Budgeted S A j (β r * a) (x-y-trend d v)) :
    Ripple p j (ratio S p) (β r * a)
      (scale S p (d.system S (rig d) v - (fee r.K x - fee r.K y))) := by
  simp only [map_sub, ← c.sounds]
  obtain ⟨_, e, hc⟩ := c.appears
  exact (Ripple.linear c.slow e hx.near hy.near (β_tiny _)
      (c.diff hx hy h) (c.remainder hx hy hv hv') hc).eqOn c.op c.here
    (filter_all _i => fun z hz =>
      congrArg₂ (· - ·) ((¡(c.change)) z hz v ((¡hv) z hz)) rfl)

theorem ledger (charts : ∀ p : Hy Sp, Ev (p ∈ A) → Chart d S A j p E) :
    Ledger d r S A j where
  lip hx hy h p hp :=
    let c := charts p hp
    c.lip (c.entry hx) (c.entry hy) h
  mixed hx hy hx' hy' h hxx hyy hm p hp :=
    let c := charts p hp
    c.mixed (c.entry hx) (c.entry hy) (c.entry hx') (c.entry hy') h hxx hyy hm
  linear hx hy h hv hv' p hp :=
    let c := charts p hp
    c.linear (c.entry hx) (c.entry hy) h hv hv'

end Chart

end Knot

namespace Knot

open scoped Quick

variable (hd : d.Crew r S q b)

/-! ## The scaled price chart -/

section
variable {p : Hy Sp}

def readout (s : Screen) (p : Sp) (t : ℝ) (x : Operand) (z : Pad) : TicketJet :=
  units (factor s p) (load t x.1 x.2 z)

theorem read_idle (d s p z) : readout s p 0 (idle d s) z =
    units (factor s p) (origin d s z.1) := by
  rw [readout]
  exact congrArg _ (Prod.ext rfl (Prod.ext rfl (reads_jFast.zero z)))

theorem read_sub (s p) {x y : Operand} {z} (t u : ℝ)
    (hx : Twice x.2 z) (hy : Twice y.2 z) :
    readout s p (t-u) (x-y) z = readout s p t x z - readout s p u y z := by
  rw [readout, readout, readout, ← map_sub]
  exact congrArg _ (Prod.ext
    (Prod.ext rfl (Prod.ext rfl (reads_j2.sub hx.1 hy.1)))
    (Prod.ext (reads_jCov.sub hx.2.2 hy.2.2) (reads_jFast.sub hx.2.1 hy.2.1)))

theorem read_price (s p K x) :
    price ∘ readout s p K⁻¹ x = scale s p (fee K x) :=
  funext fun _ => units_price (factor_ne _ _) _

theorem read_bound (bank : Bank r S q A) (hp : Ev (p ∈ A))
    {t : Hy ℝ} {x : Hy Operand} (ht : t ≲ a) (hx : Budgeted S A j a x) :
    Ripple p j (ratio S p) a (readout S p t x) := by
  have m := bank p hp
  have ratio_low : ratio S p ≲ 1 := by unfold ratio; ugrow [m.basic, factor_eq m]
  have tp : AtCost j a (fun _ => (factor S p)⁻¹ • t) p := by
    apply JetAt.const
    simp only [smul_eq_mul, Real.norm_eq_abs]
    ugrow [ht, m.mild, factor_eq m]
  have slow := tp.prodMk ((hx.env p hp).prodMk (reads_j2.jetAt (hx.rep.g p hp)))
  have cov : AtCost j a (fun z => (factor S p)⁻¹ • jCov x.2.φ z) p := by
    refine ((reads_jCov.jetAt (hx.rep.φ p hp)).const_smul .rfl).relax ?_
    unfold Screen.pw
    ugrow [m.mild, factor_eq m]
  have fast (u : Hy ℝ) : AtCost j (a * ratio S p) (fun z => factor S p • jFast x.2.amp z) (p,u) :=
    ((reads_jFast.jetAt (hx.rep.amp (p,u) hp)).const_smul .rfl).relax (by
      unfold ratio Screen.aw; ugrow [])
  exact Ripple.prod (.peel slow) (.prod (.peel cov) (.fast ratio_low fast))

theorem read_change [ClipAPI] [Reduced.ReducedAPI] (firm : d.Firm q b)
    (s p) {z : Pad} (hz : z.1 ∈ closure d.active) (hv : Airy d s z.1)
    {y : Cargo} (hy : Twice y.2 z) :
    fderiv ℝ price (readout s p 0 (idle d s) z) (readout s p 0 (trend d y) z) =
      scale s p (d.system s (rig d) y) z := by
  rw [read_idle, readout, units_derivative firm (factor_ne _ _) hz]
  exact congrArg (unitsOut (factor s p))
    (price_derivative firm hz hv hy.1 hy.2.1 hy.2.2)

include hd

theorem read_appears [CableAPI] (hj : j + 2 < q) (hp : Ev (p ∈ d.active)) :
    ∃ w, (∀ t : Hy ℝ, Appears j (readout S p 0 (idle d S)) (p,t) w) ∧
      ContDiffAt ℝ (j+2 : ℕ) price w := by
  have m := hd.bank p hp
  obtain ⟨x, hx, he⟩ := (fixed_head hd.toFirm hj).near hd.toFirm hp
  have h : AtCost j 1 (fun z => (factor S p)⁻¹ • cov S z) p :=
    ((cov_cost hd hj p hp).const_smul .rfl).relax (by ugrow [m.mild, factor_eq m])
  obtain ⟨v, hv⟩ := Appears.of_bound h
  refine ⟨still d x v, fun t =>
    ⟨(read_bound hd.bank hp .zero (idle_budget hd .rfl hj)).jet t, ?_⟩,
    (price_cd hd.toFirm hx).of_le order⟩
  simp only [read_idle, origin, units_still]
  exact ((Near.const _).prodMk he).prodMk (hv.near.prodMk (.const _))

theorem airy [CableAPI] [ClipAPI] : Ev (∀ x ∈ d.active, Airy d S x) :=
  let h : 1+2 < q := lt_of_lt_of_le (by decide) hd.large
  filter_all _i => fun x hx =>
    ⟨((¡((potential hd (flag := True) h).cost.cd)) x hx).differentiableAt (by simp),
      ((¡((ray hd (flag := True) h).cost.cd)) x hx).differentiableAt (by simp)⟩

variable [CableAPI] [ClipAPI] [Reduced.ReducedAPI]

def chart (ha : d.Boxed A) (hj : j + 2 < q) (hp : Ev (p ∈ A)) :
    Chart d S A j p TicketJet where
  op := hd.open_box ha
  here := hp
  rest := idle_budget hd ha.subset hj
  L := readout S p
  F := price
  sub := read_sub _ _
  bound := read_bound (hd.bank.restrict ha.subset) hp
  sounds _ _ _ := read_price ..
  slow z := by rw [read_idle, read_idle]; rfl
  appears := read_appears hd hj (hp.mono (fun h => ha.subset h))
  change := (airy hd).mono fun h _ hz _ =>
    read_change hd.toFirm _ _ (subset_closure (ha.subset hz)) (h _ (ha.subset hz))

theorem ledger (ha : d.Boxed A) (hj : j + 2 < q) :
    Ledger d r S A j :=
  Chart.ledger fun _ => chart hd ha hj

end

/-! ## The nonlocal part

Now verify the estimates for the air input in `actual`. The
environment is very smooth compared to the other variables; the
cable estimates allow us to charge value distances, which is
important due to phase sensitivity in evaluation.
-/

variable {x y : Hy Cargo}

structure Anchored (d : Deck) (r : Scale) (S : Hy Screen) (j : ℕ) (x : Hy Cargo) : Prop where
  dial : x.1 - d.ξ ≲g[slotsGauge] β r
  rep : Weight S d.active j (β r) (x.2 - (d.calm S).2)
  budget : Weight S d.active j 1 x.2

abbrev output (K : ℝ) (x : Cargo) := Ground.curry (x.2.eval K)

include hd in
theorem anchored (hk : j < q) (h : d.Packed S flag d.active j (β r) (x - d.calm S)) :
    Anchored d r S j x :=
  ⟨h.dial, h.rep, Weight.of_diff h.rep (calm_cost hd hk) (β_tiny r).bound⟩

attribute [local irreducible] Doctrine.env Doctrine.denvξ

namespace Anchored

theorem lower (hx : Anchored d r S j x) (le : k ≤ j) : Anchored d r S k x :=
  ⟨hx.dial, hx.rep.lower le, hx.budget.lower le⟩

include hd

theorem small (hx : Anchored d r S 1 x) :
    JB d.active 1 (β r) (output r.K x - d.u).uncurry := by
  have h := Weight.diff_low hd.bank hx.rep hx.budget
  change JB _ _ _ ((output r.K x).uncurry - _)
  simpa [output]

theorem low (hx : Anchored d r S 1 x) :
    JB d.active 1 1 (output r.K x).uncurry := by
  simpa [output] using hx.budget.low hd.bank

/-- Evaluation has a fast shift. In value it still has a gain,
even for the difference between two anchors. -/
theorem quiet (hx : Anchored d r S 1 x) (hy : Anchored d r S 1 y)
    (h : Weight S d.active 1 μ (x.2 - y.2)) :
    d.Quiet μ (output r.K x - output r.K y) ∧
    d.Quiet (β r * μ) (output r.K x - output r.K y - Ground.curry (x.2.g - y.2.g)) := by
  have hf {z : Hy Sp} := Weight.diff_fast (x := z) hd.bank (Nat.zero_le _)
    (hx.budget.lower (Nat.zero_le _)) (hy.budget.lower (Nat.zero_le _))
    hy.rep.amp_rest (h.lower (Nat.zero_le _)) (c := β r * μ) (by ugrow [Kinv_β r]) .rfl
  constructor
  · left; intro z hz
    have hg := ((hf hz).to_jet (one_le_K r)).relax (b := μ) (by ugrow [β_tiny r])
    have hi := Budget.bound_base.mp (hg.add ((h.lower (Nat.zero_le _)).g z hz)).val
    change ‖((output r.K x).uncurry - (output r.K y).uncurry) z‖ ≲ μ
    simpa only [Rep.g, Prod.fst_sub, Pi.sub_apply, sub_add_cancel, output, uncurry_curry] using hi
  · left; intro z hz
    change ‖((output r.K x).uncurry - (output r.K y).uncurry - (Ground.curry (x.2.g - y.2.g)).uncurry) z‖ ≲ _
    simpa only [output, uncurry_curry] using (hf hz).value

variable [CableAPI]

theorem vicinity (hx : Anchored d r S (j+2) x) (hk : j < q) :
    Vicinity d r S d.active j (actual d r.K x) := by
  have hu := hx.lower (show 1 ≤ j+2 by omega)
  exact ⟨(((hd.cable.lip (base_small hd.toFirm) (hu.low hd) (quiet_of_jb (hu.small hd)) hx.dial).lower
    (Nat.le_sub_one_of_lt (hk.trans_le hd.levels))).restrict (subset_univ _)), hx.rep⟩

theorem diff (hx : Anchored d r S (j+2) x) (hy : Anchored d r S (j+2) y)
    (h : Weight S d.active (j+2) μ (x.2 - y.2)) (hη : x.1 - y.1 ≲g[slotsGauge] μ) (hk : j < q) :
    Budgeted S d.active j μ (actual d r.K x - actual d r.K y) := by
  have le : 1 ≤ j+2 := by omega
  have hu := hx.lower le
  have hv := hy.lower le
  exact ⟨(((hd.cable.lip (hv.low hd) (hu.low hd) (hu.quiet hd hv (h.lower le)).1 hη).lower
    (Nat.le_sub_one_of_lt (hk.trans_le hd.levels))).restrict (subset_univ _)), h⟩

private theorem merge {u v : State} {f : TenField}
    (hu : d.Senses (u-v-Ground.curry f)) (hf : d.Senses (Ground.curry f)) (η ζ) :
    (d.env η u - d.env ζ v - d.de d.u (u-v) (η-ζ)).uncurry +
      (d.de d.u (u-v-Ground.curry f) 0).uncurry =
    (d.env η u).uncurry - (d.env ζ v).uncurry - airSlope d (η-ζ, f) := by
  have hb : d.Senses d.u := fun x _ => by
    simpa using hd.cd_base (show 1 < q from lt_of_lt_of_le (by decide) hd.large) x
  have he := hd.cable.de_add hb hf hu (η-ζ) 0
  rw [add_zero, add_sub_cancel] at he
  rw [he, ← sub_sub, airSlope_eq hd.toFirm hf]
  funext x
  exact sub_add_cancel _ _

theorem air_remainder (hx : Anchored d r S 1 x) (hy : Anchored d r S 1 y)
    (h : Weight S d.active 1 μ (x.2-y.2)) :
    JB univ (b-1) (β r * μ) (d.air r.K x - d.air r.K y -
      airSlope d (x.1-y.1, x.2.g-y.2.g)) := by
  have hs : Ev (d.Senses (Ground.curry (x.2.g-y.2.g))) :=
    senses_of_jb (by simpa using h.g)
  have ht : Ev (d.Senses (output r.K x - output r.K y - Ground.curry (x.2.g-y.2.g))) :=
    filter_all _i => fun z hz =>
      (((¡(senses_of_jb (hx.low hd))) z hz).sub ((¡(senses_of_jb (hy.low hd))) z hz)).sub ((¡hs) z hz)
  have quiet := hx.quiet hd hy h
  have e := hd.cable.secant (base_small hd.toFirm) (β_tiny r).bound (hy.small hd) (hx.small hd) quiet.1 y.1 x.1
  have f := hd.cable.de_jb (base_small hd.toFirm) ht quiet.2 (η := 0) dial_valid.zero
  exact (e.add f).congr (filter_all _i => merge hd ¡ht ¡hs _ _)

end Anchored

/-! ## Estimates for Picard -/

variable [CableAPI]
include hd

theorem vicinity_collar (h : Weight S d.collar (j+2) (β r) (x.2-(d.calm S).2)) :
    Vicinity d r S d.collar j (actual d r.K x) :=
  ⟨JB.zero.eqOn hd.open_collar (.of_forall fun hz =>
    (sub_eq_zero.mpr (hd.constant_air hz _ _)).symm), h⟩

theorem diff_collar (h : Weight S d.collar (j+2) μ (x.2-y.2)) :
    Budgeted S d.collar j μ (actual d r.K x - actual d r.K y) :=
  ⟨JB.zero.eqOn hd.open_collar (.of_forall fun hz =>
    (sub_eq_zero.mpr (hd.local_air hz _ _ _)).symm), h⟩

theorem vicinity (ha : d.Boxed A) (hj : j + 2 < q)
    (hx : d.Packed S flag A (j+2) (β r) (x - d.calm S)) :
    Vicinity d r S A j (actual d r.K x) := by
  rcases ha with rfl|rfl
  · exact (anchored hd hj hx).vicinity hd (by omega)
  · exact vicinity_collar hd hx.rep

variable [ClipAPI] [Reduced.ReducedAPI]

theorem gain (ha : d.Boxed A) (hj : j + 2 < q)
    (hx : d.Packed S flag A (j+2) (β r) (x - d.calm S))
    (hy : d.Packed S flag A (j+2) (β r) (y - d.calm S))
    (h : d.Packed S flag A (j+2) μ (x-y)) :
    RCost S A j (β r * μ) (d.system S (rig d) (x-y) - (d.bill r.K x - d.bill r.K y)) := by
  refine (ledger hd ha hj (r := r)).linear (a := μ) (v := x-y)
    (x := actual d r.K x) (y := actual d r.K y)
    (vicinity hd ha hj hx) (vicinity hd ha hj hy)
    ?_ (twice_of_cost h.rep) ⟨?_, ?_⟩
  · rcases ha with rfl|rfl
    · exact (anchored hd hj hx).diff hd (anchored hd hj hy) h.rep h.dial (by omega)
    · exact diff_collar hd h.rep
  · rcases ha with rfl|rfl
    · have le : 1 ≤ j+2 := by omega
      have e := ((anchored hd hj hx).lower le).air_remainder hd
        ((anchored hd hj hy).lower le) (h.rep.lower le)
      have l := hd.levels
      exact (e.lower (by omega)).restrict (subset_univ _)
    · refine JB.zero.eqOn hd.open_collar (.of_forall fun [_] {z} hz => ?_)
      change 0 = d.air r.K x z - d.air r.K y z - airSlope d _ z
      rw [hd.local_air hz _ x y, airSlope_collar hz, sub_zero, sub_self]
  · change Weight S _ _ _ (x.2-y.2-(x.2-y.2))
    simp only [sub_self]
    exact Weight.zero

theorem improves : d.Improves r S (rig d) q := by
  intro x y j A flag μ ha hj small hx hy
  have room : j + 2 < j + loss := Nat.add_lt_add_left (by decide) _
  have hx' : d.Packed S flag A (j+loss) (β r) (x+y - d.calm S) := by
    simpa only [add_sub_right_comm] using hx.add (hy.mono small)
  have hy' : d.Packed S flag A (j+loss) μ (x+y-x) := by simpa using hy
  have h := gain hd ha (room.trans_le hj) (hx'.lower room.le) (hx.lower room.le) (hy'.lower room.le)
  simp only [add_sub_cancel_left] at h
  exact h.purse (hd.bank.restrict ha.subset)

end Knot

theorem F_restore [ClipAPI] [Reduced.ReducedAPI] (ξ : Dial) (u : State)
    {z} (hs : Safe d.γ (u.uncurry z)) :
    (d.F ξ u).uncurry z =
      (Reduced.qform.form 1).resid ((d.env ξ u).uncurry z, WJ.j2 u.uncurry z) := by
  rw [Reduced.qform_one]
  refine Eq.trans ?_ ((ClipAPI.resid_eq (z := ((d.env ξ u).uncurry z, WJ.j2 u.uncurry z)) hs).eq_of_nhds)
  rw [← uncurry_j2]
  rfl

theorem calm_eval (d : Deck) (S : Screen) (K) : (d.calm S).2.eval K = d.u.uncurry := by
  change _ + K⁻¹ • (0 : TenField) = _
  rw [smul_zero, add_zero]
  rfl

namespace Knot

variable [ClipAPI] [Reduced.ReducedAPI] (hd : d.Crew r S q b)
include hd

theorem calm_through (ha : A ⊆ d.active) (K : Hy ℝ) :
    Through S A j a (d.bill K (d.calm S)) := by
  refine Through.restrict
    ⟨JB.zero.eqOn (padded_open hd.open_active) (.of_forall fun [_] {z} hz => Eq.symm ?_),
     Quote.zero.agree hd.open_core ?_⟩ ha
  · have he : jFast (d.calm S).2.amp z = 0 := reads_jFast.zero z
    rw [bill_del, he, QForm.del_no_amp, air, calm_eval, curry_uncurry]
    have hz' : z.1 ∈ d.active := hz
    exact (F_restore d.ξ d.u (hd.safe _ (subset_closure hz'))).symm.trans (hd.equation hz')
  · filter_upwards [hd.screen.matches'] with _ m z hz
    symm
    rw [bill_eik]
    exact m.eikonal hd.toFirm hz

/-! ## Stability with respect to the errors of normalization and of editing -/

attribute [local irreducible] Doctrine.env

variable [CableAPI] {x y x' y' : Hy Cargo} {δ : Hy ℝ}

/-- Retaining the accuracy of a variation on the collar in spite of a
small change in each operand. `a` measures absolute errors and `a*δ`
the errors in the variation. -/
theorem collar_change (hj : j+2 < q) (ha : a ≲ β r)
    (hx : Weight S d.collar (j+2) (β r) (x.2-(d.calm S).2))
    (hy : Weight S d.collar (j+2) (β r) (y.2-(d.calm S).2))
    (h : Weight S d.collar (j+2) δ (x.2-y.2))
    (hxx : Weight S d.collar (j+2) a (x'.2-x.2))
    (hyy : Weight S d.collar (j+2) a (y'.2-y.2))
    (hm : Weight S d.collar (j+2) (δ*a) (x'.2-y'.2-(x.2-y.2)))
    (he : Through S d.collar j (δ*a) (d.bill r.K x - d.bill r.K y)) :
    Through S d.collar j (δ*a) (d.bill r.K x' - d.bill r.K y') := by
  have lx := vicinity_collar hd hx
  have ly := vicinity_collar hd hy
  have xx := diff_collar hd hxx
  have yy := diff_collar hd hyy
  have m : Budgeted S d.collar j (a*δ) (actual d r.K x' - actual d r.K y' -
      (actual d r.K x - actual d r.K y)) := by
    refine ⟨JB.zero.eqOn hd.open_collar ?_, hm.mono (by ugrow [])⟩
    apply Ev.of_forall
    intro _ z hz
    change 0 = d.air r.K x' z - d.air r.K y' z - (d.air r.K x z - d.air r.K y z)
    simp only [hd.constant_air hz, sub_self]
  have hm' : Through S d.collar j (a*δ)
      (d.bill r.K x' - d.bill r.K y' - (d.bill r.K x - d.bill r.K y)) := by
    have t := (ledger hd (.inr rfl) hj).mixed lx ly (lx.of_diff xx ha)
      (ly.of_diff yy ha) (diff_collar hd h) xx yy m
    exact t.through (hd.bank.restrict d.collar_active) hd.collar_easy
  simpa only [sub_add_cancel] using (hm'.mono (by ugrow [])).add he

/-- Accuracy is retained if we change environment as induced by
a small error in evaluation, e.g., after a high-order correction. -/
theorem transfer_fee (hj : j + 2 < q) (ha : a ≲ β r)
    (hx : Anchored d r S (j+2) x) (he : Through S d.active j a (d.bill r.K x))
    {u : Hy State}
    (hu : JB d.active 1 a (u.uncurry - x.2.eval r.K)) :
    Through S d.active j a (d.mark r.K x.1 u x.2).2.1 := by
  have hv := (hx.lower (show 1 ≤ j+2 by omega)).low hd
  have hh : JB d.active 1 a (u.uncurry - (output r.K x).uncurry) := by simpa [output]
  have k : JB d.active 1 1 u.uncurry := by
    simpa only [sub_add_cancel] using (hh.mono (ha.trans (β_tiny _).bound)).add hv
  let z : Hy Operand := ((d.env x.1 u).uncurry, x.2)
  have hb : Budgeted S d.active j a (z - actual d r.K x) := by
    have dials : x.1 - x.1 ≲g[slotsGauge] a := by simpa only [sub_self] using dial_valid.zero
    have h := hd.cable.lip hv k (quiet_of_jb hh) dials
    have room := hd.levels
    refine ⟨(h.lower (by omega)).restrict (subset_univ _), ?_⟩
    change Weight S _ _ _ (x.2-x.2)
    simp only [sub_self]
    exact Weight.zero
  have lx := hx.vicinity hd (by omega)
  have h := (ledger hd (.inl rfl) hj).lip (lx.of_diff hb ha) lx hb
  have ht : Through S d.active j a ((d.mark r.K x.1 u x.2).2.1 - d.bill r.K x) :=
    ⟨h.del, by
      change Quote _ _ _ ((d.bill r.K x).2 - (d.bill r.K x).2)
      simp only [sub_self]
      exact Quote.zero⟩
  simpa only [sub_add_cancel] using ht.add he

end Knot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
