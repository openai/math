module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Weights
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

/-!
# Approximate WKB continuation and accounting for increments

This file gives the central solver iteration for approximate WKB waves.
We separate it from the underlying analysis:

* The unknowns are variation of dial and of WKB representative.
  We keep a representative on the collar as well as in the active
  region; they agree only on the row (active shadow).
* The objective is to balance the active **WKB equations** against a
  tapered copy of the ones on the collar, both for approximately
  solving and for variations.
* Given an anchor (small perturbation of the background), we
  have to handle a further increment of the collar data and extend it
  to the active layer. Its slow leading part is prescribed via a column.
* `Helm` holds solver operations. The linear inverse for the balance
  problem and a gain for the nonlinear remainder are inputs. We use
  finite Picard iteration (on a forcing term) and retain this gain
  even for extremely close waves. The same solver works with and
  without a periodicity flag.

`Pilot` summarizes the key inputs; `Ticketed` is the accuracy notion
whose propagation we are after. See `ReadyToSail.sail_ok` below:
an accurate variation (which may in particular be from the
reference), with a column in the linearized kernel, gives an
accurate variation out to the edge. We also prove negligible-change
coherence and preservation of rest.

This part of the proof belongs to our WKB argument around N3. The
two types of accuracy (control of the slow leading column, and
smallness of the WKB residuals) coexist all through our finite iteration; use of a
linearized column lets us afford the latter iterations without
contributing to the leading term. `Pays` singles out a smaller scale
`ν`, which is allowed to cover the discrepancy from pure continuation
of the leading column. It's the scale at which the wave solver for
the slow field will have to work.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

/-!
## Inputs for WKB Picard iteration

Here are conventions, hypotheses and basic accounting for the finite
iteration below. We will derive the hypotheses (`Pilot`) by
wave and transport solves, model computations, and Taylor remainder
estimates. See `Tackle`, `Model`, `Lines`, `Rigging`.
-/

section

open scoped Real

/-- Dial with representative. -/
abbrev Cargo := Dial × Rep

/-- Across the interface: collar cargo and active representative. -/
abbrev SpanPair := Cargo × Rep

def outside (x : SpanPair) : Cargo := (x.1.1, x.2)

/-- Collar variation with proposed leading field. -/
abbrev Leap := Cargo × TenField

/-- Solver operations, linear throughout.

* `wave` specifies the column equation used separately.
* `base` is the model WKB operator.
* `act` solves the extension problem for its balance.
-/
structure Helm where
  wave : Dial × TenField →ₗ[ℝ] TenField
  base : Cargo →ₗ[ℝ] Defect
  act : Leap × Defect →ₗ[ℝ] Rep

variable (d : Deck)

def calm (s : Screen) : Cargo := (d.ξ, rest s.toBeam d.u.uncurry)

def quiet (s : Screen) : SpanPair := (d.calm s, (d.calm s).2)

/-- Actual WKB error in representative form (see `label`). -/
def bill (K : ℝ) (x : Cargo) : Defect :=
  (d.label K (x.1, 0) x.2).2.1

def veilDefect : Defect →ₗ[ℝ] Defect where
  toFun f := (fun z => d.veil z.1 • f.1 z, fun z => d.veil z • f.2 z)
  map_add' x y := Prod.ext
    (funext fun z => smul_add (d.veil z.1) (x.1 z) (y.1 z))
    (funext fun z => smul_add (d.veil z) (x.2 z) (y.2 z))
  map_smul' a f := Prod.ext (funext fun z => smul_comm (d.veil z.1) a (f.1 z))
    (funext fun z => smul_comm (d.veil z) a (f.2 z))

def balance (K : ℝ) (x : SpanPair) : Defect :=
  d.bill K (outside x) - d.veilDefect (d.bill K x.1)

def model (h : Helm) : SpanPair →ₗ[ℝ] Defect where
  toFun x := h.base (outside x) - d.veilDefect (h.base x.1)
  map_add' x y := by
    rw [show outside (x+y) = outside x + outside y from rfl,
      Prod.fst_add, map_add, map_add, map_add, add_sub_add_comm]
  map_smul' a x := by
    rw [show outside (a • x) = a • outside x from rfl,
      Prod.smul_fst, map_smul, map_smul, map_smul, ← smul_sub, RingHom.id_apply]

def residue (h : Helm) (K : ℝ) (x : SpanPair) : Defect :=
  d.model h x - d.balance K x

def advance (h : Helm) : Leap × Defect →ₗ[ℝ] SpanPair where
  toFun p := (p.1.1, h.act p)
  map_add' _ _ := Prod.ext rfl (map_add ..)
  map_smul' _ _ := Prod.ext rfl (map_smul ..)

/-! ## Scales and shape

The `flag` switches on a periodicity requirement.
-/

structure Joins (x : SpanPair) : Prop where
  g : EqOn x.2.g x.1.2.g d.row
  amp : EqOn x.2.amp x.1.2.amp (padded d.row)
  φ : EqOn x.2.φ x.1.2.φ d.row

/-- Shape for a forcing: no harmonics out of beam. -/
structure Pattern (s : Screen) (A : Set Sp) (f : Carrier) : Prop where
  periodic : Shifts (padded A) (0, 2 * π) f
  flat : ∀ x ∈ A, 1 < s.ρ x → ∀ t, f (x, t) = f (x, 0)

def BillEcho (A : Set Sp) (s : Defect) :=
  Shifts (padded A) (d.jump, 0) s.1 ∧ Shifts A d.jump s.2

def Dark (s : Defect) :=
  EqOn s.1 0 (padded d.row) ∧ EqOn s.2 0 d.row

/-- Subtract angle-zero value; detects angle dependence. -/
def flicker {E : Type} [AddCommGroup E] [Module ℝ E] :
    (Pad → E) →ₗ[ℝ] (Pad → E) where
  toFun f z := f z - f (z.1, 0)
  map_add' _ _ := funext fun _ => add_sub_add_comm ..
  map_smul' a _ := funext fun _ => (smul_sub a _ _).symm

variable (S : Hy Screen)

/-- Defect control; for eikonal we only care about the core. -/
structure Through (A : Set Sp) (m : ℕ) (μ : Hy ℝ) (s : Hy Defect) : Prop where
  del : JB (padded A) m μ s.1
  eik : Quote (S.core A) m (fun _ => μ) s.2

structure Packed (flag : Prop) (A : Set Sp) (m : ℕ) (μ : Hy ℝ)
    (x : Hy Cargo) : Prop where
  dial : x.1 ≲g[slotsGauge] μ
  rep : Weight S A m μ x.2
  shape : Ev (Next.Shape S.toBeam A x.2.amp)
  periodic : flag → Ev (d.setup.Valid d.P x.1)
  echo : flag → Ev (Rep.Periodic A d.P x.2)

structure Both (flag : Prop) (m : ℕ) (μ : Hy ℝ)
    (x : Hy SpanPair) : Prop where
  first : d.Packed S flag d.collar m μ x.1
  out : d.Packed S flag d.active m μ (outside x)
  joins : Ev (d.Joins x)

def Kernel (h : Helm) (l : Leap) :=
  EqOn (h.wave (l.1.1, l.2)) 0 d.active

/-- The input leap, cost `μ` with smaller slow discrepancy `ν`. -/
structure Ticket (h : Hy Helm) (flag : Prop) (m : ℕ) (μ ν : Hy ℝ)
    (l : Hy Leap) : Prop where
  first : d.Packed S flag d.collar m μ l.1
  lead : JB d.active m μ l.2
  echo : flag → Ev (Shifts d.active d.jump l.2)
  kernel : Ev (d.Kernel h l)
  slow : JB d.collar m ν (l.1.2.g - l.2)

/-- Cost of a forcing term. The general scale is `μ`. The unweighted
del payment at `ν` will cover a more stringent cost target for the
slow channel; the stronger decay budget on the oscillatory part of
del is needed to exploit the steep weight. The latter part is measured
with `flicker`; if generated by local expressions involving amplitude,
the decay comes from at least one factor of amplitude. -/
structure Purse (A : Set Sp) (m : ℕ) (μ ν : Hy ℝ) (s : Hy Defect) : Prop where
  del : JB (padded A) m ν s.1
  osc : WJB (padded A) m S.aw' μ (flicker s.1)
  eik : JB A m μ s.2

structure Source (flag : Prop) (m : ℕ) (μ ν : Hy ℝ)
    (s : Hy Defect) : Prop extends Purse S d.active m μ ν s where
  pattern : Ev (Pattern S d.active s.1)
  dark : Ev (d.Dark s)
  echo : flag → Ev (d.BillEcho d.active s)

structure Pays (flag : Prop) (m : ℕ) (μ ν : Hy ℝ)
    (l : Hy Leap) (y : Hy SpanPair) : Prop where
  both : d.Both S flag m μ y
  slow : JB d.active m ν (y.2.g - l.2)

def Anchor (ω : Scale) (S : Hy Screen) (flag : Prop) (m : ℕ) (x : Hy SpanPair) :=
  d.Both S flag m (β ω) (x - (d.quiet S))

/-- The buffer for each solver operation. -/
def loss := 10 * W

/-- Model solving (`advance`) and remainder (`gain`) hypotheses for
the Picard argument.

* The linear solver extends a ticket and incorporates forcing. It
  solves up to a tail of order `K^(-q)` relative to payment `μ`.
* The nonlinear remainder between a small anchor and a `μ`-change
  has a small factor. We gain `χ = √β` into general costs of a
  forcing term, but still gain `β` into the cost that matters for
  slow discrepancies. -/
structure Pilot (ω : Scale) (S : Hy Screen) (h : Hy Helm) (q : ℕ) : Prop where
  advance {flag j} {μ ν : Hy ℝ} {l : Hy Leap} {s : Hy Defect} (room : j + loss ≤ q)
    (small : ν ≲ μ)
    (leap : d.Ticket S h flag (j + loss) μ ν l)
    (source : d.Source S flag (j + loss) μ ν s) :
    d.Pays S flag j μ ν l (Deck.advance h (l, s)) ∧
    Through S d.active j (μ * toll ω q) (d.model h (Deck.advance h (l, s)) - s)
  gain {flag j} {μ : Hy ℝ} {x y : Hy SpanPair} (room : j + loss ≤ q)
    (small : μ ≲ β ω)
    (hx : d.Anchor ω S flag (j + loss) x)
    (hy : d.Both S flag (j + loss) μ y) :
    d.Source S flag j (χ ω * μ) (β ω * μ)
      (d.residue h ω.K (x+y) - d.residue h ω.K x)

/-- Calibration of the helm's column test. -/
def Reads (h : Hy Helm) :=
  ∀ c : Hy Request, d.Column W c →
    Ev (EqOn (h.wave (c.1, c.2.uncurry)) 0 d.active)

/-! ## Basic accounting -/

variable {d S} {A : Set Sp} {flag : Prop} {m j : ℕ} {μ ν : Hy ℝ} {h : Hy Helm} {ω : Scale}

namespace Packed

variable {x y : Hy Cargo}

theorem lower (hx : d.Packed S flag A m μ x) (hj : j ≤ m) :
    d.Packed S flag A j μ x :=
  { hx with rep := hx.rep.lower hj }

theorem mono (hx : d.Packed S flag A m μ x) (ha : μ ≲ ν) :
    d.Packed S flag A m ν x :=
  { hx with rep := hx.rep.mono ha, dial := hx.dial.trans_base ha }

theorem zero : d.Packed S flag A m μ 0 :=
  ⟨dial_valid.zero, .zero, Ev.of_forall .zero, fun _ => Ev.of_forall
    ⟨fun _ => rfl, fun _ _ _ => rfl⟩, fun _ => Ev.of_forall .zero⟩

theorem add (hx : d.Packed S flag A m μ x) (hy : d.Packed S flag A m μ y) :
    d.Packed S flag A m μ (x + y) :=
  ⟨dial_valid.add hx.dial hy.dial, hx.rep.add hy.rep,
    (hx.shape.and hy.shape).mono fun h => h.1.add h.2,
    fun f => ((hx.periodic f).and (hy.periodic f)).mono fun h =>
      ⟨h.1.1.add h.2.1, fun n i hi =>
        show x.1 n i + y.1 n i = 0 by rw [h.1.2 n i hi, h.2.2 n i hi, add_zero]⟩,
    fun f => ((hx.echo f).and (hy.echo f)).mono fun h => h.1.add h.2⟩

end Packed

theorem Joins.zero : d.Joins 0 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Joins.add {x y} (hx : d.Joins x) (hy : d.Joins y) : d.Joins (x+y) :=
  ⟨fun _ h => congrArg₂ (· + ·) (hx.g h) (hy.g h),
    fun _ h => congrArg₂ (· + ·) (hx.amp h) (hy.amp h),
    fun _ h => congrArg₂ (· + ·) (hx.φ h) (hy.φ h)⟩

variable {x y : Hy SpanPair}

theorem Both.zero : d.Both S flag m μ 0 :=
  ⟨.zero, .zero, Ev.of_forall .zero⟩

theorem Both.add (hx : d.Both S flag m μ x) (hy : d.Both S flag m μ y) :
    d.Both S flag m μ (x + y) :=
  ⟨hx.first.add hy.first, hx.out.add hy.out,
    (hx.joins.and hy.joins).mono fun h => h.1.add h.2⟩

theorem Both.lower (hx : d.Both S flag m μ x) (hj : j ≤ m) : d.Both S flag j μ x :=
  ⟨hx.first.lower hj, hx.out.lower hj, hx.joins⟩

theorem Both.mono (hx : d.Both S flag m μ x) (ha : μ ≲ ν) : d.Both S flag m ν x :=
  ⟨hx.first.mono ha, hx.out.mono ha, hx.joins⟩

theorem Anchor.lower (hx : d.Anchor ω S flag m x) (hj : j ≤ m) : d.Anchor ω S flag j x :=
  Both.lower hx hj

theorem Anchor.quiet : d.Anchor ω S flag m (d.quiet S) := by
  unfold Anchor
  simp only [sub_self]
  exact .zero

theorem Anchor.add (hx : d.Anchor ω S flag m x) (hy : d.Both S flag m μ y) (ha : μ ≲ β ω) :
    d.Anchor ω S flag m (x + y) := by
  unfold Anchor
  simpa only [sub_add_eq_add_sub] using Both.add hx (hy.mono ha)

variable {s t : Hy Defect} {l : Hy Leap}

theorem Ticket.lower (hl : d.Ticket S h flag m μ ν l) (hj : j ≤ m) :
    d.Ticket S h flag j μ ν l :=
  ⟨hl.first.lower hj, hl.lead.lower hj, hl.echo, hl.kernel, hl.slow.lower hj⟩

theorem Ticket.zero : d.Ticket S h flag m μ ν 0 := by
  refine ⟨.zero, .zero, fun _ => Ev.of_forall .zero,
    Ev.of_forall ?_, ?_⟩
  · intro _
    change EqOn (h.wave 0) 0 d.active
    rw [map_zero]
    exact fun _ _ => rfl
  · change JB _ _ _ ((0 : TenField) - 0)
    simp only [sub_zero]
    exact .zero

variable {μ' ν' : Hy ℝ} {q b : ℕ}

namespace Purse

theorem zero : Purse S A m μ ν 0 := by
  refine ⟨.zero, ?_, .zero⟩
  simp only [Prod.fst_zero, map_zero]
  exact .zero

theorem mono (hs : Purse S A m μ ν s) (ha : μ ≲ μ') (hb : ν ≲ ν') :
    Purse S A m μ' ν' s :=
  ⟨hs.del.mono hb, hs.osc.mono ha, hs.eik.mono ha⟩

theorem sub (hs : Purse S A m μ ν s) (ht : Purse S A m μ ν t) :
    Purse S A m μ ν (s - t) :=
  ⟨hs.del.sub ht.del, by simp only [Prod.fst_sub, map_sub]; exact hs.osc.sub ht.osc,
    hs.eik.sub ht.eik⟩

theorem veil (hd : d.Firm q b) (hs : Purse S d.collar m μ ν s) :
    Purse S d.active m μ ν (d.veilDefect s) := by
  refine ⟨hd.cut_pad.bound hs.del, ?_, hd.cut.bound hs.eik⟩
  have e (f : Defect) : flicker (d.veilDefect f).1 = d.curtain • flicker f.1 :=
    funext fun _ => (smul_sub ..).symm
  simp only [e]
  exact hd.cut_pad.quote hs.osc

end Purse

theorem Source.zero : d.Source S flag m μ ν 0 :=
  ⟨.zero, Ev.of_forall ⟨.zero, fun _ _ _ _ => rfl⟩,
    Ev.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => Ev.of_forall ⟨.zero, .zero⟩⟩

theorem Source.lower (hs : d.Source S flag m μ ν s) (hj : j ≤ m) :
    d.Source S flag j μ ν s :=
  { hs with toPurse := ⟨hs.del.lower hj, hs.osc.lower hj, hs.eik.lower hj⟩ }

theorem Source.mono (hs : d.Source S flag m μ ν s) (ha : μ ≲ μ') (hb : ν ≲ ν') :
    d.Source S flag m μ' ν' s :=
  { hs with toPurse := hs.toPurse.mono ha hb }

namespace Through

theorem mono (hs : Through S A m μ s) (ha : μ ≲ ν) : Through S A m ν s :=
  ⟨hs.del.mono ha, hs.eik.enlarge fun _ _ => ha⟩

theorem lower (hs : Through S A m μ s) (hj : j ≤ m) : Through S A j μ s :=
  ⟨hs.del.lower hj, hs.eik.lower hj⟩

theorem restrict {U} (hs : Through S A m μ s) (sub : U ⊆ A) : Through S U m μ s :=
  ⟨hs.del.restrict (padded_mono sub), hs.eik.subset (.of_forall fun h => ⟨sub h.1, h.2⟩)⟩

theorem add (hs : Through S A m μ s) (ht : Through S A m μ t) : Through S A m μ (s+t) :=
  ⟨hs.del.add ht.del, hs.eik.add ht.eik⟩

theorem sub (hs : Through S A m μ s) (ht : Through S A m μ t) : Through S A m μ (s-t) :=
  ⟨hs.del.sub ht.del, hs.eik.sub ht.eik⟩

theorem veil (hd : d.Firm q b) (hs : Through S d.collar m μ s) :
    Through S d.active m μ (d.veilDefect s) := by
  refine ⟨hd.cut_pad.bound hs.del, hd.cut.on (.of_forall ?_) hs.eik⟩
  intro _
  exact ⟨fun _ h => h.1, fun _ h => ⟨h.1, h.2.2⟩⟩

theorem of_full (del : JB (padded A) m μ s.1) (eik : JB A m μ s.2) :
    Through S A m μ s :=
  ⟨del, fun _ hx => eik _ (hx.mono fun h => h.1)⟩

end Through

end

/-! ## Picard

We iterate on the forcing term, rather than the fields. The step
both gains a small factor and satisfies a cocycle identity. This
makes it straightforward to keep track of differences.

Here are the identities. Suppose we have a base `x` in the regime
of small anchors. Write `M` for the model operator and `B` for
the true balance. `advance` extends the prescribed leap and solves
`M(y) ≈ s`, so
```
B(x+y) - B(x) ≈ s - [(M-B)(x+y) - (M-B)(x)].
```
Thus to zero the LHS we iterate the bracketed quantity as new source.
-/

variable (d : Deck)

/-- The Picard step on the source. -/
def kick (h : Helm) (K : ℝ) (x : SpanPair) (l : Leap) (s : Defect) : Defect :=
  d.residue h K (x + advance h (l, s)) - d.residue h K x

def run (h : Helm) (K : ℝ) (x : SpanPair) (l : Leap) (i : ℕ) : Defect :=
  Nat.rec 0 (fun _ => d.kick h K x l) i

def extend (h : Helm) (K : ℝ) (x : SpanPair) (l : Leap) (i : ℕ) : SpanPair :=
  advance h (l, d.run h K x l i)

variable {d} {flag : Prop} {ω : Scale} {S : Hy Screen}
variable {m j : ℕ} {μ ν : Hy ℝ}

section
variable {h : Helm}

theorem run_zero (K : ℝ) (x : SpanPair) (l : Leap) : d.run h K x l 0 = 0 :=
  rfl

theorem run_succ (K : ℝ) (x : SpanPair) (l : Leap) (i : ℕ) :
    d.run h K x l (i+1) = d.kick h K x l (d.run h K x l i) :=
  rfl

theorem kick_diff (K : ℝ) (x : SpanPair) (l l' : Leap) (s t : Defect) :
    d.kick h K x l' t - d.kick h K x l s =
      d.kick h K (x + advance h (l, s)) (l'-l) (t-s) := by
  unfold kick
  rw [sub_sub_sub_cancel_right,
    show (l'-l, t-s) = (l', t) - (l, s) from rfl, map_sub, add_assoc, add_sub_cancel]

end

variable {x : Hy SpanPair} {h : Hy Helm} {t : Hy Defect} {l : Hy Leap}

def spend (i : ℕ) := (2 * loss) * i

theorem budget_step {i} (room : j + spend (i+1) ≤ m) :
    j + loss + loss + spend i ≤ m := by
  rw [spend, Nat.mul_add, Nat.mul_one] at room
  unfold spend
  omega

theorem Pilot.lower (hp : d.Pilot ω S h m) (hj : j ≤ m) : d.Pilot ω S h j where
  gain room := hp.gain (room.trans hj)
  advance room small leap source :=
    let r := hp.advance (room.trans hj) small leap source
    ⟨r.1, r.2.mono (.mul .rfl (Kpow_inv_le ω hj))⟩

/-- Common resources for Picard iteration. -/
structure Batch (d : Deck) (ω : Scale) (S : Hy Screen) (h : Hy Helm) (flag : Prop) (m : ℕ)
    (x : Hy SpanPair) (μ ν : Hy ℝ) (l : Hy Leap) : Prop where
  pilot : d.Pilot ω S h m
  anchor : d.Anchor ω S flag m x
  leap : d.Ticket S h flag m μ ν l
  small : ν ≲ μ
  low : μ ≲ β ω
  ample : β ω * μ ≲ ν

namespace Batch

variable (b : d.Batch ω S h flag m x μ ν l)
include b

/-- Every Picard iterate is affordable at the specified pair of
budgets. In particular the secondary scale ν, although as low as
`β * μ`, persists. -/
theorem run_ok (i : ℕ) (room : j + spend i ≤ m) :
    d.Source S flag j μ ν (d.run h ω.K x l i) := by
  induction i generalizing j with
  | zero => exact .zero
  | succ i ih =>
    simp only [run_succ, kick]
    have hr := budget_step room
    have ha := b.pilot.advance (j := j + loss) (by omega) b.small (b.leap.lower (by omega)) (ih hr)
    exact (b.pilot.gain (by omega) b.low (b.anchor.lower (by omega)) ha.1.both).mono
      (by ugrow [χ_tiny ω]) b.ample

theorem valid (i : ℕ) (room : j + loss + spend i ≤ m) :
    d.Pays S flag j μ ν l (d.extend h ω.K x l i) ∧
      Through S d.active j (μ * toll ω m)
        (d.model h (d.extend h ω.K x l i) - d.run h ω.K x l i) :=
  b.pilot.advance (by omega) b.small (b.leap.lower (by omega)) (b.run_ok i room)

variable {l' : Hy Leap} {a : Hy ℝ}

theorem kick_increment (i : ℕ) (room : j + spend (i+1) ≤ m)
    (leap : d.Ticket S h flag m a a (l' - l))
    (diff : d.Source S flag (j + loss + loss) a a (t - d.run h ω.K x l i))
    (low : a ≲ β ω) :
    d.Source S flag j (χ ω * a) (χ ω * a)
      (d.kick h ω.K x l' t - d.run h ω.K x l (i+1)) := by
  have hr := budget_step room
  have v := (b.valid i hr).1.both
  have ha := (b.anchor.lower (by omega)).add v b.low
  have hy := (b.pilot.advance (by omega) .rfl (leap.lower (by omega)) diff).1.both
  simp only [run_succ, kick_diff]
  exact (b.pilot.gain (by omega) low ha hy).mono .rfl ((β_χ ω).bound.mul .rfl)

theorem run_lip (leap : d.Ticket S h flag m a a (l' - l))
    (low : a ≲ β ω) (i : ℕ) (room : j + spend i ≤ m) :
    d.Source S flag j a a (d.run h ω.K x l' i - d.run h ω.K x l i) := by
  induction i generalizing j with
  | zero =>
    simp only [run_zero, sub_self]
    exact .zero
  | succ i ih =>
    exact (b.kick_increment i room leap (ih (budget_step room)) low).mono
      (by ugrow [χ_tiny ω]) (by ugrow [χ_tiny ω])

theorem extend_lip (leap : d.Ticket S h flag m a a (l' - l))
    (low : a ≲ β ω) (i : ℕ) (room : j + loss + spend i ≤ m) :
    d.Both S flag j a (d.extend h ω.K x l' i - d.extend h ω.K x l i) := by
  have hs := b.run_lip leap low i room
  simp only [extend, ← map_sub]
  exact (b.pilot.advance (by omega) .rfl (leap.lower (by omega)) hs).1.both

theorem increment (i : ℕ) (room : j + spend (i+1) ≤ m) :
    d.Source S flag j (χ ω ^ i * μ) (χ ω ^ i * μ)
      (d.run h ω.K x l (i+1) - d.run h ω.K x l i) := by
  induction i generalizing j with
  | zero =>
    simpa only [run_zero, sub_zero, pow_zero, one_mul] using (b.run_ok _ room).mono .rfl b.small
  | succ i ih =>
    have hr := budget_step room
    have hroom : j + spend (i+1) ≤ m := by omega
    have low : χ ω ^ i * μ ≲ β ω := by
      simpa only [one_pow, one_mul] using ((χ_tiny ω).bound.pow i).mul b.low
    simp only [pow_succ', mul_assoc]
    exact b.kick_increment i hroom (by simp only [sub_self]; exact .zero) (ih hr) low

end Batch

variable {q b : ℕ}

theorem transfer_identity (d : Deck) (h : Helm) (K : ℝ) (x : SpanPair) (l : Leap) (i : ℕ) :
    d.bill K (outside (x + d.extend h K x l i)) - d.bill K (outside x) =
      d.model h (d.extend h K x l i) - d.run h K x l i -
      (d.run h K x l (i+1) - d.run h K x l i) +
      d.veilDefect (d.bill K (x.1 + l.1) - d.bill K x.1) := by
  rw [run_succ, kick, ← extend, residue, residue, map_add, balance, balance, map_sub,
    Prod.fst_add, show (d.extend h K x l i).1 = l.1 from rfl]
  abel

variable {i : ℕ}

/-- Residual transfer: we pay for the model tail, the last Picard
increment, and the change in collar residual. -/
theorem Batch.transfer (batch : d.Batch ω S h flag m x μ ν l) (hd : d.Firm q b)
    (room : j + spend (i+1) ≤ m) {τ : Hy ℝ}
    (approx : Through S d.collar j τ (d.bill ω.K (x.1 + l.1) - d.bill ω.K x.1))
    (tail : μ * toll ω m ≲ τ) (rate : χ ω ^ i * μ ≲ τ) :
    Through S d.active j τ
      (d.bill ω.K (outside (x + d.extend h ω.K x l i)) - d.bill ω.K (outside x)) := by
  have budget := budget_step room
  have inc := (batch.increment _ room).mono rate rate
  have e : Through S d.active j τ (d.run h ω.K x l (i+1) - d.run h ω.K x l i) :=
    .of_full inc.del inc.eik
  simp only [d.transfer_identity]
  exact (((batch.valid i (by omega)).2.mono tail).sub e).add (approx.veil hd)

/-! ## Propagation of leading data, residual bounds, coherence -/

variable {A : Set Sp}

/-- Between two approximate WKB solutions: prescribed column, leads and
change in residual. Meant on the collar or on all of the active region.
`r` dictates accuracy and also the number of iterations. -/
structure Ticketed (d : Deck) (ω : Scale) (S : Hy Screen) (flag : Prop) (A : Set Sp) (m r : ℕ)
    (δ : Hy ℝ) (c : Hy Request) (v w : Hy Cargo) : Prop where
  small : δ ≲ 1
  column : d.Column m c
  dial : Ev (w.1 - v.1 = (δ * ω.σ) • c.1)
  tip : Tip ω S A m δ c.2.uncurry (w.2 - v.2)
  shape : Ev (Next.Shape S.toBeam A (w.2 - v.2).amp)
  periodic : flag → Ev (d.setup.Valid d.P (w.1 - v.1))
  echo : flag → Ev (Rep.Periodic A d.P (w.2 - v.2))
  echo_c : flag → Ev (Shifts d.active d.jump c.2.uncurry)
  approx : Through S A m (δ * toll ω r) (d.bill ω.K w - d.bill ω.K v)

theorem Column.lower {c : Hy Request} (hc : d.Column m c) (hj : j ≤ m) :
    d.Column j c :=
  ⟨hc.knobs, hc.bound.lower hj, hc.equation⟩

def leap (σ δ : ℝ) (c : Request) (v w : Cargo) : Leap :=
  (w-v, (δ * σ) • c.2.uncurry)

variable {r : ℕ} {δ : Hy ℝ} {c : Hy Request} {v w : Hy Cargo}

theorem Ticketed.kernel (t : d.Ticketed ω S flag A m r δ c v w) (reads : d.Reads h) (hm : W ≤ m) :
    Ev (d.Kernel h (leap ω.σ δ c v w)) := by
  filter_upwards [t.dial, reads c (t.column.lower hm)] with _ hd he
  change EqOn (h.wave (w.1 - v.1, (δ * ω.σ) • c.2.uncurry)) 0 d.active
  rw [hd, ← Prod.smul_mk, map_smul]
  intro z hz
  rw [Pi.smul_apply, he hz, Pi.zero_apply, smul_zero]

theorem Ticketed.batch (t : d.Ticketed ω S flag d.collar m r δ c x.1 w)
    (ax : d.Anchor ω S flag m x)
    (reads : d.Reads h) (pilot : d.Pilot ω S h m) (hm : W ≤ m) :
    ∃ μ : Hy ℝ, δ * ω.σ ≲ μ ∧ μ ≺₀ δ * β ω ∧
      d.Batch ω S h flag m x μ (β ω * μ) (leap ω.σ δ c x.1 w) := by
  obtain ⟨μ, cost, small, rep, slow⟩ := t.tip
  refine ⟨μ, cost, small, pilot, ax, ?_, by ugrow [β_tiny ω], by ugrow [small, t.small], .rfl⟩
  have dial := (dial_valid.smul (Budget.bound_base.mpr cost) t.column.knobs).congr
    (t.dial.mono fun h => h.symm)
  refine ⟨⟨dial.trans_base (by ugrow []), rep, t.shape, t.periodic, t.echo⟩,
    (t.column.bound.const_smul cost).mono (by ugrow []),
    fun p => (t.echo_c p).mono fun h => ?_, t.kernel reads hm, slow⟩
  exact h.comp ((δ * ω.σ) • ·)

def miles (r : ℕ) := spend (10*r + 1)

theorem cruise_rate (ω : Scale) (small : μ ≲ δ) (r : ℕ) :
    χ ω ^ (10*r) * μ ≲ δ * toll ω r := by
  have h : χ ω ^ (10*r) ≲ toll ω r := by
    simpa only [inv_pow, pow_mul] using (χ_high ω).bound.pow r
  exact (h.mul small).trans (by ugrow [])

/-- Propagate for accuracy parameter `r`. -/
def sail (d : Deck) (h : Helm) (K σ : ℝ) (r : ℕ) (x : SpanPair)
    (δ : ℝ) (c : Request) (w : Cargo) : Rep :=
  x.2 + (d.extend h K x (leap σ δ c x.1 w) (10*r)).2

theorem sail_pair {h : Helm} (K σ : ℝ) (r : ℕ) (x : SpanPair) (δ : ℝ) (c : Request) (w : Cargo) :
    (w, d.sail h K σ r x δ c w) =
    x + d.extend h K x (leap σ δ c x.1 w) (10*r) := by
  refine Prod.ext ?_ rfl
  change w = x.1 + (w - x.1)
  rw [add_sub_cancel]

/-- Resources used for `sail`. -/
structure ReadyToSail (d : Deck) (ω : Scale) (S : Hy Screen) (h : Hy Helm) (m j r : ℕ) : Prop where
  deck : ∃ q b, d.Crew ω S q b
  pilot : d.Pilot ω S h m
  reads : d.Reads h
  depth : W ≤ m
  room : j + miles r ≤ m

namespace ReadyToSail

variable (ok : d.ReadyToSail ω S h m j r)
include ok

theorem lower : j ≤ m := (Nat.le_add_right ..).trans ok.room

theorem budget : j + loss + spend (10*r) ≤ m := by
  have := budget_step ok.room
  omega

/-- Main Picard conclusion. -/
theorem sail_ok (ax : d.Anchor ω S flag m x)
    (t : d.Ticketed ω S flag d.collar m r δ c x.1 w) :
    d.Anchor ω S flag j (w, d.sail h ω.K ω.σ r x δ c w) ∧
    d.Ticketed ω S flag d.active j r δ c (outside x) (w.1, d.sail h ω.K ω.σ r x δ c w) := by
  obtain ⟨μ, floor, small, b⟩ := t.batch ax ok.reads ok.pilot ok.depth
  have pv := (b.valid _ ok.budget).1
  constructor
  · simp only [sail_pair]
    exact (ax.lower ok.lower).add pv.both b.low
  obtain ⟨_, _, hd⟩ := ok.deck
  refine ⟨t.small, t.column.lower ok.lower, t.dial, ?_, ?_, t.periodic, ?_, t.echo_c, ?_⟩
  · simp only [outside, sail, add_sub_cancel_left]
    exact ⟨μ, floor, small, pv.both.out.rep, pv.slow⟩
  · simp only [outside, sail, add_sub_cancel_left]
    exact pv.both.out.shape
  · simp only [outside, sail, add_sub_cancel_left]
    exact pv.both.out.echo
  · have rm : r ≤ m := by
      have hr := ok.room
      unfold miles spend loss W at hr
      omega
    have le : μ ≲ δ := by ugrow [small, β_tiny ω]
    have tr := b.transfer hd.toFirm ok.room ?_
      (show μ * toll ω m ≲ δ * toll ω r from le.mul (Kpow_inv_le ω rm))
      (cruise_rate ω le r)
    · simpa only [← sail_pair, outside] using tr
    simp only [leap, add_sub_cancel]
    exact t.approx.lower ok.lower

end ReadyToSail

theorem Ticket.tighten (tl : d.Ticket S h flag m μ ν l) {a : Hy ℝ}
    (dial : l.1.1 ≲g[slotsGauge] a) (rep : Weight S d.collar m a l.1.2)
    (lead : JB d.active m a l.2) :
    d.Ticket S h flag m a a l :=
  ⟨{ tl.first with dial, rep }, lead, tl.echo, tl.kernel,
    rep.g.sub (lead.restrict d.collar_active)⟩

theorem Kernel.sub {h : Helm} {l l' : Leap} (t : d.Kernel h l) (t' : d.Kernel h l') :
    d.Kernel h (l-l') := by
  change EqOn (h.wave ((l.1.1, l.2) - (l'.1.1, l'.2))) 0 d.active
  rw [map_sub]
  exact fun _ hx => (congrArg₂ (· - ·) (t hx) (t' hx)).trans (sub_self _)

theorem Ticket.diff {l' : Hy Leap} {μ' ν' : Hy ℝ}
    (tl : d.Ticket S h flag m μ ν l) (tl' : d.Ticket S h flag m μ' ν' l') {a : Hy ℝ}
    (dial : l.1.1 - l'.1.1 ≲g[slotsGauge] a) (rep : Weight S d.collar m a (l.1.2 - l'.1.2))
    (lead : JB d.active m a (l.2 - l'.2)) :
    d.Ticket S h flag m a a (l-l') := by
  refine ⟨⟨dial, rep, (tl.first.shape.and tl'.first.shape).mono fun h => h.1.sub h.2,
    fun p => ?_, fun p => ?_⟩, lead, fun p => ?_,
    (tl.kernel.and tl'.kernel).mono fun h => h.1.sub h.2,
    rep.g.sub (lead.restrict d.collar_active)⟩
  · exact ((tl.first.periodic p).and (tl'.first.periodic p)).mono fun h =>
      ⟨h.1.1.sub h.2.1, fun n i hi =>
        show l.1.1 n i - l'.1.1 n i = 0 by rw [h.1.2 n i hi, h.2.2 n i hi, sub_self]⟩
  · exact ((tl.first.echo p).and (tl'.first.echo p)).mono fun h => h.1.sub h.2
  · exact ((tl.echo p).and (tl'.echo p)).mono fun h => h.1.sub h.2

/-- Exact rest for a screened representative. -/
def Lull (d : Deck) (S : Screen) (A : Set Sp) (r : Rep) :=
  EqOn r.g d.u.uncurry A ∧ EqOn r.amp 0 (padded A) ∧ EqOn r.φ S.φ A

theorem Lull.rested {S : Screen} {r : Rep} (h : d.Lull S A r)
    (e : EqOn S.φ d.beam.φ A) : d.Rested A r :=
  ⟨h.1, h.2.1, h.2.2.trans e⟩

theorem Lull.eval {S : Screen} {r : Rep} (h : d.Lull S A r) (K) :
    EqOn (r.eval K) d.u.uncurry A := by
  intro z hz
  change r.g z + K⁻¹ • r.amp _ = _
  rw [h.1 hz, h.2.1 hz, Pi.zero_apply, smul_zero, add_zero]

namespace ReadyToSail

variable (ok : d.ReadyToSail ω S h m j r)
include ok

/-- Negligibly close data (same anchor and scale) give negligible
difference of outputs. -/
theorem sail_lip {w' : Hy Cargo} {c' : Hy Request} (ax : d.Anchor ω S flag m x)
    (t : d.Ticketed ω S flag d.collar m r δ c x.1 w)
    (t' : d.Ticketed ω S flag d.collar m r δ c' x.1 w')
    (dial : w'.1 - w.1 ≺₀g[ω.poly, slotsGauge] 1)
    (rep : RepNegl ω d.collar m (w'.2 - w.2))
    (col : Negl ω d.active m (c'.2.uncurry - c.2.uncurry)) :
    Light ω S d.active j (d.sail h ω.K ω.σ r x δ c' w' - d.sail h ω.K ω.σ r x δ c w) := by
  obtain ⟨_, _, _, b⟩ := t.batch ax ok.reads ok.pilot ok.depth
  obtain ⟨_, _, _, b'⟩ := t'.batch ax ok.reads ok.pilot ok.depth
  obtain ⟨z, hz, low⟩ := dial
  have tiny : z ≺[ω.poly] 1 := by ugrow [low]
  obtain ⟨a, ha, hd, hr, hc⟩ := ((allowance_small ω.poly).and
    ((allowance_ge tiny).and (rep.allow.and col.allow))).exists
  have small : a ≲ β ω := by ugrow [ha, β_sq ω, ω.σ_poly]
  have e : d.Ticket S h flag m a a (leap ω.σ δ c' x.1 w' - leap ω.σ δ c x.1 w) := by
    refine b'.leap.diff b.leap ?_ ?_ ?_
    · simp only [leap, Prod.fst_sub, sub_sub_sub_cancel_right]
      exact ⟨z, hz, Budget.bound_base.mpr hd⟩
    · obtain ⟨_, _, crew⟩ := ok.deck
      simpa only [leap, Prod.snd_sub, sub_sub_sub_cancel_right] using
        Weight.of_easy hr crew.collar_easy
    · simp only [leap, ← smul_sub]
      exact (hc.const_smul .rfl).mono (by ugrow [t.small, β_sq ω, β_tiny ω])
  simp only [sail, add_sub_add_left_eq_sub]
  exact ⟨a, ha, (b.extend_lip e small _ ok.budget).out.rep⟩

/-- Respect rest exactly. -/
theorem sail_rest
    (t : d.Ticketed ω S flag d.collar m r δ c (d.calm S) w)
    (hr : Ev (w.1 = d.ξ ∧ d.Rested d.collar w.2 ∧ EqOn c.2.uncurry 0 d.active)) :
    Ev (d.Lull S d.active (d.sail h ω.K ω.σ r (d.quiet S) δ c w)) := by
  obtain ⟨_, _, hd⟩ := ok.deck
  obtain ⟨_, _, _, b⟩ := Ticketed.batch (x := (d.quiet S)) t .quiet ok.reads ok.pilot ok.depth
  have bz : d.Batch ω S h flag m (d.quiet S) 0 0 (leap ω.σ δ c (d.calm S) w) := by
    refine ⟨ok.pilot, .quiet, b.leap.tighten ?_ ?_ ?_, .rfl, .zero, by ugrow []⟩
    · exact dial_valid.zero.congr (hr.mono fun h => (sub_eq_zero.mpr h.1).symm)
    · refine ⟨JB.zero.eqOn hd.open_collar ?_,
        Quote.zero.eqOn (hd.open_collar.preimage continuous_fst) ?_,
        Quote.zero.eqOn hd.open_collar ?_⟩
      · exact hr.mono fun h _ hx => (sub_eq_zero.mpr (h.2.1.1 hx)).symm
      · exact hr.mono fun h _ hx => (sub_eq_zero.mpr (h.2.1.2.1 hx)).symm
      · filter_upwards [hr, hd.screen.matches'] with _ h m z hz
        exact (sub_eq_zero.mpr ((h.2.1.2.2 hz).trans (m.collar hz).symm)).symm
    · refine JB.zero.eqOn hd.open_active (hr.mono fun h _ hx => ?_)
      change 0 = (δ * ω.σ) • c.2.uncurry _
      rw [h.2.2 hx, Pi.zero_apply, smul_zero]
  have rep := (bz.valid _ ok.budget).1.both.out.rep
  have cost : RepCost d.active j 0 (d.sail h ω.K ω.σ r (d.quiet S) δ c w - (d.quiet S).2) := by
    simp only [sail, add_sub_cancel_left]
    exact rep.free
  exact (cost.g.eqOn_of_sub.and (cost.amp.eqOn_of_sub.and cost.φ.eqOn_of_sub))

end ReadyToSail

/-! ## Changing parameters of the hypotheses -/

theorem Packed.weaken (t : d.Packed S flag A m μ v) :
    d.Packed S False A m μ v :=
  { t with periodic := False.elim, echo := False.elim }

theorem Anchor.weaken (ax : d.Anchor ω S flag m x) :
    d.Anchor ω S False m x :=
  ⟨ax.first.weaken, ax.out.weaken, ax.joins⟩

theorem Ticketed.lower (t : d.Ticketed ω S flag A m r δ c v w) (hj : j ≤ m) :
    d.Ticketed ω S flag A j r δ c v w :=
  { t with column := t.column.lower hj, tip := t.tip.lower hj, approx := t.approx.lower hj }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
