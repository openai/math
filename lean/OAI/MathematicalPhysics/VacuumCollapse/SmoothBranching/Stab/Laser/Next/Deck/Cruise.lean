module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Deck.Transport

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

This part of the proof belongs around Hn. The two types of accuracy
(control of the slow leading column, and smallness of the WKB
residuals) coexist all through our finite iteration; use of a
linearized column lets us afford the latter iterations without
contributing to the leading term. `Pays` singles out a smaller scale
`ν`, which is allowed to cover the discrepancy from pure continuation
of the leading column. It's the scale at which the wave solver for
the slow field will have to work.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Deck

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ha WJ EAlg Ground Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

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

def calm : Cargo := (d.ξ, d.blank.1)

def quiet : SpanPair := (d.calm, d.calm.2)

def bill (K : ℝ) (x : Cargo) : Defect :=
  (d.label K (x.1, 0) x.2).2.1

abbrev veil := d.taper.uncurry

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

/-- The Picard step on the source. -/
def kick (h : Helm) (K : ℝ) (x : SpanPair) (l : Leap) (s : Defect) : Defect :=
  d.residue h K (x + advance h (l, s)) - d.residue h K x

def run (h : Helm) (K : ℝ) (x : SpanPair) (l : Leap) (i : ℕ) : Defect :=
  Nat.rec 0 (fun _ => d.kick h K x l) i

def extend (h : Helm) (K : ℝ) (x : SpanPair) (l : Leap) (i : ℕ) : SpanPair :=
  advance h (l, d.run h K x l i)

/-! ## Scales and shape

The `flag` switches on a periodicity requirement.
-/

structure Joins (x : SpanPair) : Prop where
  g : EqOn x.2.g x.1.2.g d.row
  amp : EqOn x.2.amp x.1.2.amp (padded d.row)
  φ : EqOn x.2.φ x.1.2.φ d.row

/-- Shape for a forcing: no harmonics out of beam. -/
structure Pattern (A : Set Sp) (f : Carrier) : Prop where
  periodic : Shifts (padded A) (0, 2 * π) f
  flat : ∀ x ∈ A, 1 < d.beam.ρ x → ∀ t, f (x, t) = f (x, 0)

def BillEcho (A : Set Sp) (s : Defect) :=
  Shifts (padded A) (d.jump, 0) s.1 ∧ Shifts A d.jump s.2

def Dark (s : Defect) :=
  EqOn s.1 0 (padded d.row) ∧ EqOn s.2 0 d.row

/-- Vanishing through the region where the WKB equations are to be solved. -/
def Clear (s : Defect) :=
  EqOn s.1 0 (padded d.active) ∧ EqOn s.2 0 (d.beam.core d.active)

structure Packed (flag : Prop) (A : Set Sp) (m : ℕ) (μ : Hy ℝ)
    (x : Hy Cargo) : Prop where
  dial : x.1 ≲g[slotsGauge] μ
  rep : RepCost A m μ x.2
  shape : Ev (Shape d.beam A x.2.amp)
  periodic : flag → Ev (d.setup.Valid d.P x.1)
  echo : flag → Ev (Rep.Periodic A d.P x.2)

structure Both (flag : Prop) (m : ℕ) (μ : Hy ℝ)
    (x : Hy SpanPair) : Prop where
  first : d.Packed flag d.collar m μ x.1
  out : d.Packed flag d.active m μ (outside x)
  joins : Ev (d.Joins x)

def Kernel (h : Helm) (l : Leap) :=
  EqOn (h.wave (l.1.1, l.2)) 0 d.active

/-- The input leap, cost `μ` with smaller slow discrepancy `ν`. -/
structure Ticket (h : Helm) (flag : Prop) (m : ℕ) (μ ν : Hy ℝ)
    (l : Hy Leap) : Prop where
  first : d.Packed flag d.collar m μ l.1
  lead : JB d.active m μ l.2
  echo : flag → Ev (Shifts d.active d.jump l.2)
  kernel : Ev (d.Kernel h l)
  slow : JB d.collar m ν (l.1.2.g - l.2)

structure Source (flag : Prop) (m : ℕ) (ν : Hy ℝ)
    (s : Hy Defect) : Prop where
  del : JB (padded d.active) m ν s.1
  eik : JB d.active m ν s.2
  pattern : Ev (d.Pattern d.active s.1)
  dark : Ev (d.Dark s)
  echo : flag → Ev (d.BillEcho d.active s)

structure Pays (flag : Prop) (m : ℕ) (μ ν : Hy ℝ)
    (l : Hy Leap) (y : Hy SpanPair) : Prop where
  both : d.Both flag m μ y
  slow : JB d.active m ν (y.2.g - l.2)
  first : Ev (y.1 = l.1)

def Anchor (ω : Scale) (flag : Prop) (m : ℕ) (x : Hy SpanPair) :=
  d.Both flag m (β ω) (x - d.quiet)

/-- The buffer for each solver operation. -/
def loss := 10 * W

structure Pilot (ω : Scale) (h : Helm) (q : ℕ) : Prop where
  advance {flag j} {μ ν : Hy ℝ} {l : Hy Leap} {s : Hy Defect} (room : j + loss ≤ q)
    (small : ν ≲ μ)
    (leap : d.Ticket h flag (j + loss) μ ν l)
    (source : d.Source flag (j + loss) ν s) :
    d.Pays flag j μ ν l (Deck.advance h (l, s)) ∧
    Ev (d.Clear (d.model h (Deck.advance h (l, s)) - s))
  gain {flag j} {μ : Hy ℝ} {x y : Hy SpanPair} (room : j + loss ≤ q)
    (small : μ ≲ β ω)
    (hx : d.Anchor ω flag (j + loss) x)
    (hy : d.Both flag (j + loss) μ y) :
    d.Source flag j (β ω * μ) (d.residue h ω.K (x+y) - d.residue h ω.K x)

variable {d} {A : Set Sp} {flag : Prop} {m j : ℕ} {μ ν : Hy ℝ} {h : Helm} {ω : Scale}

theorem dial_valid : EvValid (slotsGauge (E := ℝ)) :=
  Ev.of_forall (Gauge.pi_valid fun _ => Gauge.pi_valid fun _ => Gauge.ofNorm_valid)

namespace Packed
variable {x y : Hy Cargo}

theorem lower (hx : d.Packed flag A m μ x) (hj : j ≤ m) :
    d.Packed flag A j μ x :=
  { hx with rep := hx.rep.lower hj }

theorem mono (hx : d.Packed flag A m μ x) (ha : μ ≲ ν) :
    d.Packed flag A m ν x :=
  { hx with rep := hx.rep.mono ha, dial := hx.dial.trans_base ha }

theorem zero : d.Packed flag A m μ 0 :=
  ⟨dial_valid.zero, .zero, Ev.of_forall .zero, fun _ => Ev.of_forall
    ⟨fun _ => rfl, fun _ _ _ => rfl⟩, fun _ => Ev.of_forall .zero⟩

theorem add (hx : d.Packed flag A m μ x) (hy : d.Packed flag A m μ y) :
    d.Packed flag A m μ (x + y) :=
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

theorem Both.zero : d.Both flag m μ 0 :=
  ⟨.zero, .zero, Ev.of_forall .zero⟩

theorem Both.add (hx : d.Both flag m μ x) (hy : d.Both flag m μ y) :
    d.Both flag m μ (x + y) :=
  ⟨hx.first.add hy.first, hx.out.add hy.out,
    (hx.joins.and hy.joins).mono fun h => h.1.add h.2⟩

theorem Both.lower (hx : d.Both flag m μ x) (hj : j ≤ m) : d.Both flag j μ x :=
  ⟨hx.first.lower hj, hx.out.lower hj, hx.joins⟩

theorem Both.mono (hx : d.Both flag m μ x) (ha : μ ≲ ν) : d.Both flag m ν x :=
  ⟨hx.first.mono ha, hx.out.mono ha, hx.joins⟩

theorem Anchor.lower (hx : d.Anchor ω flag m x) (hj : j ≤ m) : d.Anchor ω flag j x :=
  Both.lower hx hj

theorem Anchor.quiet : d.Anchor ω flag m d.quiet := by
  unfold Anchor
  simp only [sub_self]
  exact .zero

theorem Anchor.add (hx : d.Anchor ω flag m x) (hy : d.Both flag m μ y) (ha : μ ≲ β ω) :
    d.Anchor ω flag m (x + y) := by
  unfold Anchor
  simpa only [sub_add_eq_add_sub] using Both.add hx (hy.mono ha)

variable {s t : Hy Defect} {l : Hy Leap}

theorem Ticket.lower (hl : d.Ticket h flag m μ ν l) (hj : j ≤ m) :
    d.Ticket h flag j μ ν l :=
  ⟨hl.first.lower hj, hl.lead.lower hj, hl.echo, hl.kernel, hl.slow.lower hj⟩

theorem Ticket.zero : d.Ticket h flag m μ ν 0 := by
  refine ⟨.zero, .zero, fun _ => Ev.of_forall .zero,
    Ev.of_forall ?_, ?_⟩
  · intro _
    change EqOn (h.wave 0) 0 d.active
    rw [map_zero]
    exact fun _ _ => rfl
  · change JB _ _ _ ((0 : TenField) - 0)
    simp only [sub_zero]
    exact .zero

theorem Source.zero : d.Source flag m μ 0 :=
  ⟨.zero, .zero, Ev.of_forall ⟨.zero, fun _ _ _ _ => rfl⟩,
    Ev.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => Ev.of_forall ⟨.zero, .zero⟩⟩

theorem Source.lower (hs : d.Source flag m μ s) (hj : j ≤ m) :
    d.Source flag j μ s :=
  { hs with del := hs.del.lower hj, eik := hs.eik.lower hj }

theorem Source.mono (hs : d.Source flag m μ s) (ha : μ ≲ ν) :
    d.Source flag m ν s :=
  { hs with del := hs.del.mono ha, eik := hs.eik.mono ha }

/-! ## Picard

We iterate on the forcing term, rather than the fields. The step
both gains a small factor and satisfies a cocycle identity. This
makes it straightforward to keep track of differences.
-/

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

def spend (i : ℕ) := (2 * loss) * i

theorem budget_step {i} (room : j + spend (i+1) ≤ m) :
    j + loss + loss + spend i ≤ m := by
  rw [spend, Nat.mul_add, Nat.mul_one] at room
  unfold spend
  omega

theorem Pilot.lower (hp : d.Pilot ω h m) (hj : j ≤ m) : d.Pilot ω h j :=
  ⟨fun room => hp.advance (room.trans hj), fun room => hp.gain (room.trans hj)⟩

structure Batch (d : Deck) (ω : Scale) (h : Helm) (flag : Prop) (m : ℕ)
    (x : Hy SpanPair) (μ ν : Hy ℝ) (l : Hy Leap) : Prop where
  pilot : d.Pilot ω h m
  anchor : d.Anchor ω flag m x
  leap : d.Ticket h flag m μ ν l
  small : ν ≲ μ
  low : μ ≲ β ω
  ample : β ω * μ ≲ ν

namespace Batch

variable (b : d.Batch ω h flag m x μ ν l)
include b

theorem run_ok (i : ℕ) (room : j + spend i ≤ m) :
    d.Source flag j ν (d.run h ω.K x l i) := by
  induction i generalizing j with
  | zero => exact .zero
  | succ i ih =>
    simp only [run_succ, kick]
    have hr := budget_step room
    have ha := b.pilot.advance (j := j + loss) (by omega) b.small (b.leap.lower (by omega)) (ih hr)
    exact (b.pilot.gain (by omega) b.low (b.anchor.lower (by omega)) ha.1.both).mono b.ample

theorem valid (i : ℕ) (room : j + loss + spend i ≤ m) :
    d.Pays flag j μ ν l (d.extend h ω.K x l i) ∧
      Ev (d.Clear (d.model h (d.extend h ω.K x l i) - d.run h ω.K x l i)) :=
  b.pilot.advance (by omega) b.small (b.leap.lower (by omega)) (b.run_ok i room)

variable {l' : Hy Leap} {a : Hy ℝ}

theorem kick_increment (i : ℕ) (room : j + spend (i+1) ≤ m)
    (leap : d.Ticket h flag m a a (l' - l))
    (diff : d.Source flag (j + loss + loss) a (t - d.run h ω.K x l i))
    (low : a ≲ β ω) :
    d.Source flag j (β ω * a) (d.kick h ω.K x l' t - d.run h ω.K x l (i+1)) := by
  have hr := budget_step room
  have v := (b.valid i hr).1.both
  have ha := (b.anchor.lower (by omega)).add v b.low
  have hy := (b.pilot.advance (by omega) .rfl (leap.lower (by omega)) diff).1.both
  simp only [run_succ, kick_diff]
  exact b.pilot.gain (by omega) low ha hy

theorem run_lip (leap : d.Ticket h flag m a a (l' - l))
    (low : a ≲ β ω) (i : ℕ) (room : j + spend i ≤ m) :
    d.Source flag j a (d.run h ω.K x l' i - d.run h ω.K x l i) := by
  induction i generalizing j with
  | zero =>
    simp only [run_zero, sub_self]
    exact .zero
  | succ i ih =>
    exact (b.kick_increment i room leap (ih (budget_step room)) low).mono
      (by ugrow [β_tiny ω])

theorem extend_lip (leap : d.Ticket h flag m a a (l' - l))
    (low : a ≲ β ω) (i : ℕ) (room : j + loss + spend i ≤ m) :
    d.Both flag j a (d.extend h ω.K x l' i - d.extend h ω.K x l i) := by
  have hs := b.run_lip leap low i room
  simp only [extend, ← map_sub]
  exact (b.pilot.advance (by omega) .rfl (leap.lower (by omega)) hs).1.both

theorem increment (i : ℕ) (room : j + spend (i+1) ≤ m) :
    d.Source flag j (β ω ^ i * μ)
      (d.run h ω.K x l (i+1) - d.run h ω.K x l i) := by
  induction i generalizing j with
  | zero =>
    simpa only [run_zero, sub_zero, pow_zero, one_mul] using (b.run_ok _ room).mono b.small
  | succ i ih =>
    have hr := budget_step room
    have hroom : j + spend (i+1) ≤ m := by omega
    have low : β ω ^ i * μ ≲ β ω := by
      simpa only [one_pow, one_mul] using ((β_tiny ω).bound.pow i).mul b.low
    simp only [pow_succ', mul_assoc]
    exact b.kick_increment i hroom (by simp only [sub_self]; exact .zero) (ih hr) low

/-- Balance error plus last Picard increment is clear algebraically. -/
theorem tail (i : ℕ) (room : j + loss + spend i ≤ m) :
    Ev (d.Clear (d.balance ω.K (x + d.extend h ω.K x l i) - d.balance ω.K x +
      (d.run h ω.K x l (i+1) - d.run h ω.K x l i))) := by
  filter_upwards [(b.valid i room).2] with _ hv
  rw [run_succ, kick, ← extend, residue, residue, map_add]
  convert hv using 1
  abel

end Batch

/-! ## Taper and gluing bounds -/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U V : Set X} {ψ : X → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Filter

structure Cut (U V : Set X) (ψ : X → ℝ) : Prop where
  subset : U ⊆ V
  smooth : ∀ n, JB V n 1 ψ
  off : ∀ x ∈ V, x ∉ U → ψ =ᶠ[𝓝 x] 0

theorem Cut.bound {f : Hy (X → E)} (h : Cut U V ψ) (hf : JB U m μ f) :
    JB V m μ (ψ • f) := by
  intro z hz
  by_cases hx : Ev (z ∈ U)
  · exact (((h.smooth m z hz).smul (hf z hx) (.const _)).mono (by ugrow []))
  refine JetAt.zero.congr ?_
  filter_upwards [hz, ev_not.mpr hx] with _ hx hu
  filter_upwards [h.off _ hx hu] with y hy
  change ψ y • f y = 0
  rw [hy, Pi.zero_apply, zero_smul]

theorem Cut.shifts {f : X → E} {w} (h : Cut U V ψ) (hp : Function.Periodic ψ w)
    (hf : Shifts U w f) : Shifts V w (ψ • f) := by
  intro x hx
  change ψ (x+w) • f (x+w) = ψ x • f x
  rw [hp]
  by_cases hx' : x ∈ U
  · rw [hf x hx']
  · rw [(h.off x hx hx').eq_of_nhds, Pi.zero_apply, zero_smul, zero_smul]

end

variable {q b : ℕ}

theorem veil_eq (x) : d.veil x = Real.smoothTransition (1 - d.h x) := by
  simp [veil, uncurry_apply, taper]

theorem veil_shadow {z} (hz : d.h z ≤ 0) : d.veil z = 1 := by
  rw [veil_eq, Real.smoothTransition.one_of_one_le (by linarith)]

theorem veil_zero {z} (hz : 1 ≤ d.h z) : d.veil z = 0 := by
  rw [veil_eq, Real.smoothTransition.zero_of_nonpos (by linarith)]

abbrev curtain (d : Deck) : Pad → ℝ := d.veil ∘ Prod.fst

theorem row_collar (d : Deck) : d.row ⊆ d.collar :=
  fun _ h => ⟨h.1, h.2.trans (by norm_num)⟩

theorem collar_active (d : Deck) : d.collar ⊆ d.active :=
  fun _ h => h.1

namespace Firm

open scoped ContDiff

variable (hd : d.Firm q b)
include hd

theorem open_row : IsOpen d.row :=
  hd.open_active.inter (isOpen_lt hd.cd_height.continuous continuous_const)

theorem open_core : IsOpen (d.beam.core d.active) :=
  isOpen_iff_mem_nhds.mpr fun z hz =>
    (hd.open_active.eventually_mem hz.1).and
      ((hd.rays.cd_ρ z (subset_closure hz.1)).continuousAt.eventually (gt_mem_nhds hz.2))

theorem veil_periodic : Function.Periodic d.veil d.jump := fun z => by
  rw [veil_eq, veil_eq, hd.echo]

theorem curtain_periodic : Function.Periodic d.curtain (d.jump, 0) :=
  fun _ => hd.veil_periodic _

theorem veil_cd : ContDiff ℝ ∞ d.veil := by
  rw [funext veil_eq]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub hd.cd_height)

theorem cut : Cut d.collar d.active d.veil where
  subset := d.collar_active
  smooth _ := (hd.folds_active.bound hd.veil_periodic (fun _ _ =>
    hd.veil_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).restrict subset_closure
  off x hx hu := by
    have hi : 2 ≤ d.h x := le_of_not_gt fun h => hu ⟨hx, h⟩
    exact (hd.cd_height.continuous.continuousAt.eventually
      (lt_mem_nhds (by linarith : 1 < d.h x))).mono fun _ hy => veil_zero hy.le

theorem cut_pad : Cut (padded d.collar) (padded d.active) d.curtain where
  subset := padded_mono d.collar_active
  smooth _ := (hd.cut.smooth _).pad
  off x hx hu := continuousAt_fst.eventually (hd.cut.off x.1 hx hu)

theorem cut_core : Cut (d.beam.core d.collar) (d.beam.core d.active) d.veil where
  subset _ h := ⟨h.1.1, h.2⟩
  smooth _ := (hd.cut.smooth _).restrict (fun _ h => h.1)
  off x hx hu := hd.cut.off x hx.1 (fun h => hu ⟨h, hx.2⟩)

end Firm

/-! ## Propagation of leading data, residual bounds, coherence -/

structure Through (d : Deck) (A : Set Sp) (m : ℕ) (μ : Hy ℝ)
    (s : Hy Defect) : Prop where
  del : JB (padded A) m μ s.1
  eik : JB (d.beam.core A) m μ s.2

theorem Through.mono (hs : d.Through A m μ s) (ha : μ ≲ ν) : d.Through A m ν s :=
  ⟨hs.del.mono ha, hs.eik.mono ha⟩

theorem Through.lower (hs : d.Through A m μ s) (hj : j ≤ m) : d.Through A j μ s :=
  ⟨hs.del.lower hj, hs.eik.lower hj⟩

theorem Through.sub (hs : d.Through A m μ s) (ht : d.Through A m μ t) :
    d.Through A m μ (s - t) :=
  ⟨hs.del.sub ht.del, hs.eik.sub ht.eik⟩

theorem Firm.through_clear (hd : d.Firm q b) (hs : d.Through d.active m μ s)
    (he : Ev (d.Clear (t-s))) :
    d.Through d.active m μ t :=
  ⟨hs.del.eqOn (hd.open_active.preimage continuous_fst)
      (he.mono fun h _ hz => (sub_eq_zero.mp (h.1 hz)).symm),
    hs.eik.eqOn hd.open_core (he.mono fun h _ hz => (sub_eq_zero.mp (h.2 hz)).symm)⟩

theorem Firm.through_veil (hd : d.Firm q b) (hs : d.Through d.collar m μ s) :
    d.Through d.active m μ (d.veilDefect s) :=
  ⟨hd.cut_pad.bound hs.del, hd.cut_core.bound hs.eik⟩

variable {i : ℕ}

theorem Batch.transfer (batch : d.Batch ω h flag m x μ ν l) (hd : d.Firm q b)
    (room : j + spend (i+1) ≤ m) {τ : Hy ℝ}
    (approx : d.Through d.collar j τ (d.bill ω.K (x.1 + l.1) - d.bill ω.K x.1))
    (rate : β ω ^ i * μ ≲ τ) :
    d.Through d.active j τ
      (d.bill ω.K (outside (x + d.extend h ω.K x l i)) - d.bill ω.K (outside x)) := by
  have budget := budget_step room
  have inc := (batch.increment _ room).mono rate
  have e : d.Through d.active j τ (d.run h ω.K x l (i+1) - d.run h ω.K x l i) :=
    ⟨inc.del, inc.eik.restrict fun _ h => h.1⟩
  refine hd.through_clear ((hd.through_veil approx).sub e) ?_
  filter_upwards [batch.tail (j := j) i (by omega)] with _ tail
  rw [map_sub, sub_sub_eq_add_sub]
  rw [balance, balance, sub_sub_sub_comm, Prod.fst_add] at tail
  rwa [add_sub_right_comm]

/-- Between two approximate WKB solutions: prescribed column, leads and
change in residual. Meant on the collar or on all of the active region.
`r` dictates accuracy and also the number of iterations. -/
structure Ticketed (d : Deck) (ω : Scale) (flag : Prop) (A : Set Sp) (m r : ℕ)
    (δ : Hy ℝ) (c : Hy Request) (v w : Hy Cargo) : Prop where
  small : δ ≲ 1
  column : d.Column m c
  dial : Ev (w.1 - v.1 = (δ * ω.σ) • c.1)
  leads : Leads ω A m δ c.2.uncurry (w.2 - v.2)
  shape : Ev (Shape d.beam A (w.2 - v.2).amp)
  periodic : flag → Ev (d.setup.Valid d.P (w.1 - v.1))
  echo : flag → Ev (Rep.Periodic A d.P (w.2 - v.2))
  echo_c : flag → Ev (Shifts d.active d.jump c.2.uncurry)
  approx : d.Through A m (δ * (ω.K ^ r)⁻¹) (d.bill ω.K w - d.bill ω.K v)

/-- Calibration of the helm's column test. -/
def Reads (d : Deck) (h : Helm) :=
  ∀ c : Hy Request, d.Column W c →
    Ev (EqOn (h.wave (c.1, c.2.uncurry)) 0 d.active)

theorem Column.lower {c : Hy Request} (hc : d.Column m c) (hj : j ≤ m) :
    d.Column j c :=
  ⟨hc.knobs, hc.bound.lower hj, hc.equation⟩

def leap (σ δ : ℝ) (c : Request) (v w : Cargo) : Leap :=
  (w-v, (δ * σ) • c.2.uncurry)

variable {r : ℕ} {δ : Hy ℝ} {c : Hy Request} {v w : Hy Cargo}

theorem Ticketed.kernel (t : d.Ticketed ω flag A m r δ c v w) (reads : d.Reads h) (hm : W ≤ m) :
    Ev (d.Kernel h (leap ω.σ δ c v w)) := by
  filter_upwards [t.dial, reads c (t.column.lower hm)] with _ hd he
  change EqOn (h.wave (w.1 - v.1, (δ * ω.σ) • c.2.uncurry)) 0 d.active
  rw [hd, ← Prod.smul_mk, map_smul]
  intro z hz
  rw [Pi.smul_apply, he hz, Pi.zero_apply, smul_zero]

theorem Ticketed.batch (t : d.Ticketed ω flag d.collar m r δ c x.1 w)
    (ax : d.Anchor ω flag m x)
    (reads : d.Reads h) (pilot : d.Pilot ω h m) (hm : W ≤ m) :
    ∃ μ : Hy ℝ, μ ≺₀ δ * β ω ∧
      d.Batch ω h flag m x μ (β ω * μ) (leap ω.σ δ c x.1 w) := by
  obtain ⟨μ, cost, small, rep, slow⟩ := t.leads.pay (t.column.bound.restrict d.collar_active)
  refine ⟨μ, small, pilot, ax, ?_, by ugrow [β_tiny ω], by ugrow [small, t.small], .rfl⟩
  have dial := (dial_valid.smul (Budget.bound_base.mpr cost) t.column.knobs).congr
    (t.dial.mono fun h => h.symm)
  refine ⟨⟨dial.trans_base (by ugrow []), rep, t.shape, t.periodic, t.echo⟩,
    (t.column.bound.const_smul cost).mono (by ugrow []),
    fun p => (t.echo_c p).mono fun h => ?_, t.kernel reads hm, slow⟩
  exact h.comp ((δ * ω.σ) • ·)

def miles (r : ℕ) := spend (5*r + 1)

theorem cruise_rate (ω : Scale) {δ μ : Hy ℝ} (small : μ ≺₀ δ * β ω) (r : ℕ) :
    β ω ^ (5*r) * μ ≲ δ * (ω.K ^ r)⁻¹ := by
  have h : β ω ^ 5 ≲ ω.K⁻¹ := by ugrow [ω.props, β_sq ω]
  have hμ : μ ≲ δ := by ugrow [β_tiny ω, small]
  have h' : β ω ^ (5*r) ≲ (ω.K ^ r)⁻¹ := by
    simpa only [inv_pow, pow_mul] using h.pow r
  simpa only [mul_comm] using hμ.mul h'

/-- Propagate for accuracy parameter `r`. -/
def sail (d : Deck) (h : Helm) (K σ : ℝ) (r : ℕ) (x : SpanPair)
    (δ : ℝ) (c : Request) (w : Cargo) : Rep :=
  x.2 + (d.extend h K x (leap σ δ c x.1 w) (5*r)).2

theorem sail_pair (K σ : ℝ) (r : ℕ) (x : SpanPair) (δ : ℝ) (c : Request) (w : Cargo) :
    (w, d.sail h K σ r x δ c w) =
    x + d.extend h K x (leap σ δ c x.1 w) (5*r) := by
  refine Prod.ext ?_ rfl
  change w = x.1 + (w - x.1)
  rw [add_sub_cancel]

/-- Resources used for `sail`. -/
structure ReadyToSail (d : Deck) (ω : Scale) (h : Helm) (m j r : ℕ) : Prop where
  deck : ∃ q b, d.Firm q b
  pilot : d.Pilot ω h m
  reads : d.Reads h
  depth : W ≤ m
  room : j + miles r ≤ m

namespace ReadyToSail

variable (ok : d.ReadyToSail ω h m j r)
include ok

theorem lower : j ≤ m := (Nat.le_add_right ..).trans ok.room

theorem budget : j + loss + spend (5*r) ≤ m := by
  have := budget_step ok.room
  omega

/-- Main Picard conclusion. -/
theorem sail_ok (ax : d.Anchor ω flag m x)
    (t : d.Ticketed ω flag d.collar m r δ c x.1 w) :
    d.Anchor ω flag j (w, d.sail h ω.K ω.σ r x δ c w) ∧
    d.Ticketed ω flag d.active j r δ c (outside x) (w.1, d.sail h ω.K ω.σ r x δ c w) := by
  obtain ⟨μ, small, b⟩ := t.batch ax ok.reads ok.pilot ok.depth
  have pv := (b.valid _ ok.budget).1
  constructor
  · simp only [sail_pair]
    exact (ax.lower ok.lower).add pv.both b.low
  obtain ⟨_, _, hd⟩ := ok.deck
  refine ⟨t.small, t.column.lower ok.lower, t.dial, ?_, ?_, t.periodic, ?_, t.echo_c, ?_⟩
  · simp only [outside, sail, add_sub_cancel_left]
    exact Leads.paid small pv.both.out.rep pv.slow
  · simp only [outside, sail, add_sub_cancel_left]
    exact pv.both.out.shape
  · simp only [outside, sail, add_sub_cancel_left]
    exact pv.both.out.echo
  · have tr := b.transfer hd ok.room ?_ (cruise_rate ω small r)
    · simpa only [← sail_pair, outside] using tr
    simp only [leap, add_sub_cancel]
    exact t.approx.lower ok.lower

end ReadyToSail

theorem Ticket.tighten (tl : d.Ticket h flag m μ ν l) {a : Hy ℝ}
    (dial : l.1.1 ≲g[slotsGauge] a) (rep : RepCost d.collar m a l.1.2)
    (lead : JB d.active m a l.2) :
    d.Ticket h flag m a a l :=
  ⟨{ tl.first with dial, rep }, lead, tl.echo, tl.kernel,
    rep.g.sub (lead.restrict d.collar_active)⟩

theorem Kernel.sub {l l' : Leap} (t : d.Kernel h l) (t' : d.Kernel h l') :
    d.Kernel h (l-l') := by
  change EqOn (h.wave ((l.1.1, l.2) - (l'.1.1, l'.2))) 0 d.active
  rw [map_sub]
  exact fun _ hx => (congrArg₂ (· - ·) (t hx) (t' hx)).trans (sub_self _)

theorem Ticket.diff {l' : Hy Leap} {μ' ν' : Hy ℝ}
    (tl : d.Ticket h flag m μ ν l) (tl' : d.Ticket h flag m μ' ν' l') {a : Hy ℝ}
    (dial : l.1.1 - l'.1.1 ≲g[slotsGauge] a) (rep : RepCost d.collar m a (l.1.2 - l'.1.2))
    (lead : JB d.active m a (l.2 - l'.2)) :
    d.Ticket h flag m a a (l-l') := by
  refine ⟨⟨dial, rep, (tl.first.shape.and tl'.first.shape).mono fun h => h.1.sub h.2,
    fun p => ?_, fun p => ?_⟩, lead, fun p => ?_,
    (tl.kernel.and tl'.kernel).mono fun h => h.1.sub h.2,
    rep.g.sub (lead.restrict d.collar_active)⟩
  · exact ((tl.first.periodic p).and (tl'.first.periodic p)).mono fun h =>
      ⟨h.1.1.sub h.2.1, fun n i hi =>
        show l.1.1 n i - l'.1.1 n i = 0 by rw [h.1.2 n i hi, h.2.2 n i hi, sub_self]⟩
  · exact ((tl.first.echo p).and (tl'.first.echo p)).mono fun h => h.1.sub h.2
  · exact ((tl.echo p).and (tl'.echo p)).mono fun h => h.1.sub h.2

namespace ReadyToSail

variable (ok : d.ReadyToSail ω h m j r)
include ok

/-- Negligibly close data (same anchor and scale) give negligible
difference of outputs. -/
theorem sail_lip {w' : Hy Cargo} {c' : Hy Request} (ax : d.Anchor ω flag m x)
    (t : d.Ticketed ω flag d.collar m r δ c x.1 w)
    (t' : d.Ticketed ω flag d.collar m r δ c' x.1 w')
    (dial : w'.1 - w.1 ≺₀g[ω.poly, slotsGauge] 1)
    (rep : RepNegl ω d.collar m (w'.2 - w.2))
    (col : Negl ω d.active m (c'.2.uncurry - c.2.uncurry)) :
    RepNegl ω d.active j (d.sail h ω.K ω.σ r x δ c' w' - d.sail h ω.K ω.σ r x δ c w) := by
  obtain ⟨_, _, b⟩ := t.batch ax ok.reads ok.pilot ok.depth
  obtain ⟨_, _, b'⟩ := t'.batch ax ok.reads ok.pilot ok.depth
  obtain ⟨z, hz, low⟩ := dial
  have tiny : z ≺[ω.poly] 1 := by ugrow [low]
  obtain ⟨a, ha, hd, hr, hc⟩ := ((allowance_small ω.poly).and
    ((allowance_ge tiny).and (rep.allow.and col.allow))).exists
  have small : a ≲ β ω := by ugrow [ha, β_sq ω, ω.σ_poly]
  have e : d.Ticket h flag m a a (leap ω.σ δ c' x.1 w' - leap ω.σ δ c x.1 w) := by
    refine b'.leap.diff b.leap ?_ ?_ ?_
    · simp only [leap, Prod.fst_sub, sub_sub_sub_cancel_right]
      exact ⟨z, hz, Budget.bound_base.mpr hd⟩
    · simpa only [leap, Prod.snd_sub, sub_sub_sub_cancel_right] using hr
    · simp only [leap, ← smul_sub]
      exact (hc.const_smul .rfl).mono (by ugrow [t.small, β_sq ω, β_tiny ω])
  simp only [sail, add_sub_add_left_eq_sub]
  exact (b.extend_lip e small _ ok.budget).out.rep.negl ha

/-- Respect rest exactly. -/
theorem sail_rest
    (t : d.Ticketed ω flag d.collar m r δ c d.calm w)
    (hr : Ev (w.1 = d.ξ ∧ d.Rested d.collar w.2 ∧ EqOn c.2.uncurry 0 d.active)) :
    Ev (d.Rested d.active (d.sail h ω.K ω.σ r d.quiet δ c w)) := by
  obtain ⟨_, _, hd⟩ := ok.deck
  obtain ⟨_, _, b⟩ := Ticketed.batch (x := d.quiet) t .quiet ok.reads ok.pilot ok.depth
  have bz : d.Batch ω h flag m d.quiet 0 0 (leap ω.σ δ c d.calm w) := by
    refine ⟨ok.pilot, .quiet, b.leap.tighten ?_ ?_ ?_, .rfl, .zero, by ugrow []⟩
    · exact dial_valid.zero.congr (hr.mono fun h => (sub_eq_zero.mpr h.1).symm)
    · refine ⟨JB.zero.eqOn hd.open_collar ?_,
        JB.zero.eqOn (hd.open_collar.preimage continuous_fst) ?_,
        JB.zero.eqOn hd.open_collar ?_⟩
      · exact hr.mono fun h _ hx => (sub_eq_zero.mpr (h.2.1.1 hx)).symm
      · exact hr.mono fun h _ hx => (sub_eq_zero.mpr (h.2.1.2.1 hx)).symm
      · exact hr.mono fun h _ hx => (sub_eq_zero.mpr (h.2.1.2.2 hx)).symm
    · refine JB.zero.eqOn hd.open_active (hr.mono fun h _ hx => ?_)
      change 0 = (δ * ω.σ) • c.2.uncurry _
      rw [h.2.2 hx, Pi.zero_apply, smul_zero]
  have rep := (bz.valid _ ok.budget).1.both.out.rep
  have cost : RepCost d.active j 0 (d.sail h ω.K ω.σ r d.quiet δ c w - d.quiet.2) := by
    simp only [sail, add_sub_cancel_left]
    exact rep
  exact (cost.g.eqOn_of_sub.and (cost.amp.eqOn_of_sub.and cost.φ.eqOn_of_sub))

end ReadyToSail

/-! ## Changing parameters of the hypotheses -/

theorem Packed.weaken (t : d.Packed flag A m μ v) :
    d.Packed False A m μ v :=
  { t with periodic := False.elim, echo := False.elim }

theorem Anchor.weaken (ax : d.Anchor ω flag m x) :
    d.Anchor ω False m x :=
  ⟨ax.first.weaken, ax.out.weaken, ax.joins⟩

theorem Ticketed.lower (t : d.Ticketed ω flag A m r δ c v w) (hj : j ≤ m) :
    d.Ticketed ω flag A j r δ c v w :=
  { t with column := t.column.lower hj, leads := t.leads.lower hj, approx := t.approx.lower hj }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Deck
