module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd.HartTrapAverage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Activation estimate with W²¹ source

The key modulation estimate when the interactions are turned on:
price bounds through five oscillator orders, and three for first
variations in the slip and relative width.

* The exchange estimate goes through one order with no restrictions on
  width ratio, with enough regularity on input states; this is a
  single-angle estimate.
* For higher orders, commute the number operator *after* averaging. By
  a rotation identity it passes onto input states plus an angular derivative.
  Integrate by parts. Twice through works: the W²¹ price condition suffices.
* Do this also after differentiating (once) in a parameter.

This completes the averaged trap toolkit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

section
open scoped ZoomCalc.KGrow ZoomCalc.ZMove
open Ultra Set Filter
open scoped FastAdd
set_option linter.unusedSectionVars false

variable [Zoom] [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [RenderIntegrationTheory] [ElemTheory] [FourierTheory] [PhaseTheory]
  [LinChangeTheory] [PolarTheory]
  [TransferTheory] [FilterTheory]
  [Hart.Point.Kernel] [Hart.Point.L4] [QuadTheory] [ForceTheory]

open Wt

variable {σ A B : K} {d : List TrapD} {j : ℕ} {u : Test KC}

/-! ### Thin cost estimates -/

abbrev cheap (x : K) := x ≲ₖ[thin] 1

theorem cheap_iff {x : K} : cheap x ↔ Price 0 x := by
  rw [price_iff_kbound, mon_zero]

theorem thin_cost (h : A ≲ₖ B) : A ≲ₖ[thin] B := h.mono (Budget.base_le _)

theorem base_cost (hu : Band 0 u) (j) : sob j u ≲ₖ[thin] knorm2 u := by
  by_cases e : knorm2 u = 0
  · rw [e, hu.softZ.integrableZ.knorm2_eq_zero.mp e, sob_zero_state]
  obtain ⟨p, hp⟩ := exists_exact e
  have h := price_order hu le_rfl hp.price j
  rw [mul_zero, sub_zero] at h
  exact (price_iff_kbound.mp h).trans (exactPrice_iff_ksame.mp hp).symm.bound

theorem base_gen (hu : Band 0 u) : knorm2 (qRotGen u) ≲ₖ[thin] knorm2 u := by
  rw [← zero_order (gen_soft hu.softZ)]
  exact (thin_cost (gen_cost hu.softZ 0)).trans (base_cost hu _)

theorem base_pump (hu : Band 0 u) (θ) : knorm2 (pump θ u) ≲ₖ[thin] knorm2 u := by
  rw [← zero_order (pump_s hu.softZ θ)]
  exact (thin_cost (pump_sob hu.softZ θ 0)).trans (base_cost hu _)

/-- One-order gain persists with width derivatives at band zero, whatever the width ratio. -/
theorem base_trap {w v s t}
    (hw : Band 0 w) (hv : Band 0 v) (hu : Band 0 u)
    (hs : s ≠ 0) (ht : t ≠ 0) (f : TrapD.angle ∉ d) (θ) :
    sob 1 (logTrapβ d s t θ w v u) ≲ₖ[thin] knorm2 w * knorm2 v * knorm2 u := by
  have U := hu.softZ
  induction d generalizing w v with
  | nil =>
    have g := gain hw.softZ hv.softZ U hs ht 0 8 8 (by decide) (by decide) (by decide) θ

    rw [pow_zero, one_mul, Nat.zero_add, Nat.zero_add] at g
    refine (thin_cost g).trans ?_
    have p : cheap (logs s (K.log t)) := by rw [cheap_iff]; exact (Price.one.add (Price.log _).abs).add (Price.log _).abs
    simpa only [one_mul] using ((p.mul (base_cost hw 8)).mul (base_cost hv 8)).mul (base_cost hu 8)
  | cons i d ih =>
    rw [List.mem_cons, not_or] at f
    have W := hw.softZ
    have V := hv.softZ
    have i_t : sob 1 (logTrapβ (.t::d) s t θ w v u) ≲ₖ[thin] knorm2 w * knorm2 v * knorm2 u := by
      rw [β_t W V U hs ht f.2]
      exact addB (soft_logTrapβ (pump_s W _) V U hs ht _ _) (soft_logTrapβ W (pump_s V _) U hs ht _ _)
        ((ih (pump_b hw le_rfl θ) hv f.2).trans (.mul (.mul (base_pump hw _) .rfl) .rfl))
        ((ih hw (pump_b hv le_rfl θ) f.2).trans (.mul (.mul .rfl (base_pump hv _)) .rfl))
    cases i
    · rw [logTrapβ_s W V U hs ht]
      refine subB ?_ (soft_logTrapβ W V U hs ht _ _) ?_ i_t
      · split
        · exact U.const_smul (kip2 v w)
        · exact .zero
      split
      · rw [sob_scale]
        exact KBound.mul (.of_le (KC.abs_nonneg _) (by rw [mul_comm];exact V.integrableZ.kip2_abs_le W.integrableZ))
          (base_cost hu 1)
      · rw [sob_zero_state]; exact .zero
    · exact i_t
    · exact (f.1 rfl).elim

/-! ### L¹ cost -/

/-- Nonnegative with affordable integral. -/
structure Funded (f : K → K) : Prop where
  lift : Lifts f
  pos : ∀ x, 0 ≤ f x
  cost : cheap (avg f)

variable {f g : K → K}

theorem Funded.add (h : Funded f) (k : Funded g) : Funded (fun x => f x + g x) :=
  ⟨h.lift.add k.lift, fun x => add_nonneg (h.pos x) (k.pos x),
    by rw [avg, integralZ_add];exact KBound.add h.cost k.cost⟩

theorem unit_fund : Funded (fun _ => 1) :=
  ⟨.const _, fun _ => zero_le_one, by rw [avg, circleZ_const]⟩

theorem Funded.dom (h : Funded g) (l : Lifts f) (p : ∀ x, 0 ≤ f x)
    (d : ∀ x, f x ≲ₖ[thin] g x) : Funded f := by
  refine ⟨l, p, ?_⟩
  -- Against 1 + g so positivity is automatic.
  have k := unit_fund.add h
  refine KBound.trans (to_budget (integralZ_nonneg (avg_int l) (fun x _ => p x))
    (integralZ_nonneg (avg_int k.lift) (fun x _ => k.pos x)) ?_ ?_) k.cost
  · rw [integralZ_add, circleZ_const]
    have := integralZ_nonneg (avg_int h.lift) (fun x _ => h.pos x)
    exact fun e => ((add_pos_of_pos_of_nonneg zero_lt_one this).ne' e).elim
  · intro c hc hl
    rw [←integralZ_const_mul]
    exact integralZ_mono (avg_int l) (avg_int ((LiftsOn.const _).mul k.lift))
      (fun x _ => (to_exact (h.pos x) (d x) hc hl).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) hc.le))

theorem Funded.slide (h : Funded f) (p : PeriodicAngle f) (ψ) :
    Funded (fun x => f (ψ-x)) := by
  refine ⟨((LiftsOn.const _).sub .id).post h.lift, fun _ => h.pos _, ?_⟩
  have e := circleZ_neg (p.translate' ψ) (((LiftsOn.const _).add .id).post h.lift)
  rw [circleZ_translate' ψ p h.lift] at e
  simp only [avg, sub_eq_add_neg, e]
  exact h.cost

/-! ### Source regularity scale -/

variable {w v : Pattern KC} {s ψ : K} {t : K → K}

abbrev amp (w : Pattern KC) (x) := knorm2 (w x)
abbrev gyro (w : Pattern KC) (x) := qRotGen (w x)

/-- A source envelope on the circle. -/
structure Fiber (w : Pattern KC) : Prop where
  lifts : Joint univ w
  periodic : PeriodicAngle w
  base : ∀ x, Band 0 (w x)

/-- One order of source regularity left. -/
structure WOne (w : Pattern KC) : Prop extends Fiber w where
  hol : ∀ x, HolAt w x
  point : ∀ x, cheap (amp w x)
  next : Fiber (slope w)
  nextL1 : Funded (amp (slope w))

theorem Fiber.bundle (h : Fiber w) : Bundle univ w :=
  ⟨h.lifts, _, fun x _ => h.base x⟩

theorem Fiber.soft (h : Fiber w) (x) : SoftZ (w x) := (h.base x).softZ

theorem Fiber.lift_amp (h : Fiber w) : Lifts (amp w) :=
  (h.bundle.sob_lift 0).congr (fun x _ => zero_order (h.soft x))

theorem WOne.spray (h : WOne w) (x) : Spray w x :=
  ⟨h.hol x, _, Eventually.of_forall h.base⟩

theorem WOne.der (h : WOne w) (x) : HasDifZ w x 1 (slope w x) :=
  (h.spray x).der 1

theorem WOne.fund (h : WOne w) : Funded (amp w) :=
  unit_fund.dom h.lift_amp (fun _ => knorm2_nonneg _) h.point

theorem packet_gen : PacketOp qRotGen :=
  ⟨gen_soft, fun {z} hz => ⟨-qRotGen z, (gen_soft hz).neg, fun hu => by rw [ip_gen hu hz, kip2_neg_left]⟩⟩

theorem Bundle.gen (h : Bundle univ w) : Bundle univ (gyro w) :=
  h.number.scale (.const (-KC.I))

theorem gen_base (h : Band 0 u) : Band 0 (qRotGen u) :=
  h.kNumber.const_smul (-KC.I)

theorem Fiber.gen (h : Fiber w) : Fiber (gyro w) :=
  ⟨h.bundle.gen.lifts, h.periodic.post _, fun x=> gen_base (h.base x)⟩

theorem gen_spray (h : WOne w) (x) : Spray (gyro w) x := by
  obtain ⟨_, l⟩ := h.hol x
  exact ⟨⟨_, fun _ a m => packet_gen.arc (l a m) (fun _ _ => h.soft _)⟩,
    _, Eventually.of_forall h.toFiber.gen.base⟩

theorem Spray.ip_slope {x} (h : Spray w x) (hu : SoftZ u) :
    HasDifZ (fun x => kip2 u (w x)) x 1 (kip2 u (slope w x)) := by
  simpa only [kip2_zero_left, zero_add] using (Spray.const hu).kip h (.const _) (h.der 1)

theorem gen_slope (h : WOne w) : slope (gyro w) = gyro (slope w) := by
  funext x
  have g := gen_spray h x
  refine (g.jet 1).2.kip2_ext (h.next.gen.soft x) ?_
  intro z hz
  obtain ⟨_, j, e⟩ := packet_gen.tester hz
  rw [gyro, e (h.next.soft x)]
  exact (g.ip_slope hz).uniq (((h.spray x).ip_slope j).congr
    (Eventually.of_forall fun _ => (e (h.soft _)).symm))

theorem WOne.gyroOK (h : WOne w) : WOne (gyro w) := by
  refine ⟨h.toFiber.gen, fun x => (gen_spray h x).hol,
    fun x => (base_gen (h.base x)).trans (h.point x), ?_, ?_⟩
  · rw [gen_slope h];exact h.next.gen
  · rw [gen_slope h]
    exact h.nextL1.dom h.next.gen.lift_amp (fun _ => knorm2_nonneg _) (fun x => base_gen (h.next.base x))

structure Wheel (f : K → K) : Prop where
  periodic : PeriodicAngle f
  lift : Lifts f
  hol : ∀ x, HolAt f x

theorem Wheel.der (h : Wheel f) (x) : HasDifZ f x 1 (slope f x) :=
  (h.hol x).hasDifZ 1

theorem ribbon_step {p} (h : Ribbon p f) : Ribbon p (slope f) where
  periodic := periodic_slope h.periodic (fun x => (show HolAt f x from ⟨_, h.hol x⟩).hasDifZ 1)
  lifts :=
    (h.lifts.difZ_local (fun x _ => ⟨subset_univ _, h.hol x⟩)).comp
      (f := fun x => (x, 1)) (.pair .id (.const _)) (fun _ _ => ⟨trivial, trivial⟩)
  hol x := (h.hol x).hol_difZ_const (.disc ..) 1

theorem from_ribbon {p} (h : Ribbon p f) : Wheel f :=
  ⟨h.periodic, h.lifts, fun x => ⟨_, h.hol x⟩⟩

theorem Wheel.div (h : Wheel f) (k : Wheel g) (n : ∀ x, g x ≠ 0) :
    Wheel (fun x => f x / g x) :=
  ⟨h.periodic.div k.periodic, h.lift.div k.lift (fun x _ => n x),
    fun x => (h.hol x).div (k.hol x) (n x)⟩

theorem wheel (t' : SpillWidth t) : Wheel t :=
  let ⟨_, h⟩ := t'.ribbon
  from_ribbon h

theorem wheel_slope (t' : SpillWidth t) : Wheel (slope t) :=
  let ⟨_, h⟩ := t'.ribbon
  from_ribbon (ribbon_step h)

abbrev velocity (t : K → K) (x) := slope t x / t x

theorem vel (h : SpillWidth t) : Wheel (velocity t) := (wheel_slope h).div (wheel h) h.nz

theorem vel_cost (h : SpillWidth t) (x) : cheap (velocity t x) := cheap_iff.mpr (h.first x)

theorem vel_L1 (h : SpillWidth t) :
    Funded (fun x => |slope (velocity t) x|) ∧ Lifts (slope (velocity t)) := by
  let a x := slope (slope t) x / t x
  obtain ⟨_, r⟩ := h.ribbon
  have l : Lifts a := ((from_ribbon (ribbon_step (ribbon_step r))).div (wheel h) h.nz).lift
  have e : slope (velocity t) = fun x => a x - velocity t x ^ 2 := by
    funext x
    refine (((wheel_slope h).der x).div ((wheel h).der x) (h.nz x)).difZ.trans ?_
    unfold a velocity
    field_simp [h.nz x]
  rw [e]
  have m : Lifts (fun x => a x - velocity t x ^ 2) := by zmove [l, (vel h).lift]
  have g : Funded (fun x => |a x|) := ⟨by zmove [l], fun _ => abs_nonneg _, cheap_iff.mpr h.second⟩
  refine ⟨(unit_fund.add g).dom (by zmove [m]) (fun _ => abs_nonneg _) (fun x => ?_), m⟩
  have v := vel_cost h x
  unfold cheap at v
  kgrow [v]

theorem inv_bound (h : SpillWidth t) : ∃ p, ∀ x, Price p (t x)⁻¹ := by
  have m := (wheel h).lift.inv (fun x _ => h.nz x)
  obtain ⟨p, b⟩ := (circleZ.compact_set.image (m.restrict _)).exists_price
  refine ⟨p, fun x => ?_⟩
  obtain ⟨k, i, a, c⟩ := IntK.exists_floor (x/(2 * K.pi))
  rw [← (wheel h).periodic.sub_period x i]
  refine b _ ⟨_, ?_, rfl⟩
  rw [circleZ_set]
  have pos : 0 < 2 * K.pi := mul_pos zero_lt_two K.pi_pos
  rw [le_div_iff₀ pos] at a
  rw [div_lt_iff₀ pos] at c
  constructor <;> linarith

theorem Fiber.scale (h : Fiber w) (l : Lifts f) (p : PeriodicAngle f) :
    Fiber (fun x => f x • w x) :=
  ⟨(h.bundle.realScale l).lifts, p.smul h.periodic, fun x => (h.base x).const_smul (f x)⟩

theorem Fiber.add (h : Fiber w) (k : Fiber v) : Fiber (fun x => w x + v x) :=
  ⟨h.lifts.add k.lifts, h.periodic.add k.periodic, fun x => (h.base x).add (k.base x)⟩

abbrev drift (t : K → K) (w : Pattern KC) (x) := velocity t x • w x

theorem WOne.driftOK (h : WOne w) (t' : SpillWidth t) : WOne (drift t w) := by
  have v := vel t'
  have n := h.toFiber.scale v.lift v.periodic
  have p x : Spray (drift t w) x := by
    refine ⟨?_, _, Eventually.of_forall n.base⟩
    obtain ⟨r, l⟩ := v.hol x
    obtain ⟨s, m⟩ := h.hol x
    refine ⟨max r s, fun _ d i y => ?_⟩
    exact (l d (fun _ e=> disc_anti (le_max_left ..) (i e))).smul
      ((m d (fun _ e=> disc_anti (le_max_right ..) (i e))).apply y)
  have e : slope (drift t w) = fun x => slope (velocity t) x • w x + velocity t x • slope w x := by
    funext x
    refine ((p x).check ?_).difZ
    exact fun y => (v.der x).smul ((h.der x).apply y)
  obtain ⟨g, l⟩ := vel_L1 t'
  have a := h.toFiber.scale l (periodic_slope v.periodic v.der)
  have b := h.next.scale v.lift v.periodic
  refine ⟨n, fun x => (p x).hol, fun x => ?_, e.symm ▸ a.add b, ?_⟩
  · rw [amp, drift, knorm2_smulK]
    simpa only [one_mul] using (vel_cost t' x).abs.mul (h.point x)
  · rw [e]
    refine (g.add h.nextL1).dom (a.add b).lift_amp (fun _ => knorm2_nonneg _) (fun x => ?_)
    unfold amp
    refine (KBound.of_le (knorm2_nonneg _) ((a.soft x).integrableZ.knorm2_add_le
      (b.soft x).integrableZ)).trans ?_
    rw [knorm2_smulK, knorm2_smulK]
    have z := h.point x
    have r := vel_cost t' x
    unfold cheap amp at z
    unfold cheap at r
    kgrow [z, r, knorm2_nonneg (slope w x)]

section
variable {p : ℝ}

theorem web_fiber (h : Web p 0 0 w) : Fiber w :=
  ⟨h.lifts.restrict _, h.periodic, fun x => ⟨((LiftsOn.const x).pair .id).post h.lifts, h.support x,
    fun y _ d i => h.hol x y (.pair (.const x) d) (fun _ e => ⟨mem_disc_self, i e⟩)⟩⟩

theorem web_spray (h : Web p 0 0 w) (x) : Spray w x :=
  ⟨⟨p, fun _ d i y => h.hol x y (d.pair (.const y)) (fun _ e => ⟨i e, mem_disc_self⟩)⟩,
    _, Eventually.of_forall (web_fiber h).base⟩

theorem web_step (h : Web p 0 0 w) : Web p 0 0 (slope w) := by
  have d z : Hol (Function.uncurry w) (disc (max p 0) z) := by
    rw [disc_prod]
    exact (h.hol _ _).mono (prod_mono (disc_anti (le_max_left ..)) (disc_anti (le_max_right ..)))
  have eq : Function.uncurry (slope w) = fun z => difZ (Function.uncurry w) z (1, 0) := by
    funext ⟨x, y⟩
    have h0 : HolAt (Function.uncurry w) (x, y) := ⟨_, d _⟩
    exact (((web_spray h x).der 1).apply y).uniq
      (((HasDifZ.id (x := x) (v := 1)).pair (.const y)).comp h0)
  refine ⟨periodic_slope h.periodic (fun x => (web_spray h x).der 1), ?_, fun x y => ?_, ?_⟩
  · rw [eq]
    exact (h.lifts.difZ_local (fun z _ => ⟨subset_univ _, d z⟩)).comp
      (f := fun z => (z, ((1, 0):K×Y))) (.pair .id (.const _)) (fun _ _ => ⟨trivial, trivial⟩)
  · rw [eq]
    exact (h.hol _ _).hol_difZ_const (.prod (.disc ..) (.disc ..)) _
  · intro x y n
    by_contra hy
    refine n ((((web_spray h x).der 1).apply y).uniq ?_)
    exact (HasDifZ.const 0).congr (Eventually.of_forall fun x => (not_not.mp (mt (h.support x y) hy)).symm)

end

structure WTwo (w : Pattern KC) : Prop extends WOne w where
  step : WOne (slope w)

theorem from_source (s : SpillSource w) : WTwo w := by
  obtain ⟨_, h⟩ := s.web
  have a := web_step h
  have b := web_fiber (web_step a)
  have k : WOne (slope w) :=
    ⟨web_fiber a, fun x => (web_spray a x).hol, fun x => cheap_iff.mpr (s.first x), b,
     b.lift_amp, fun _ => knorm2_nonneg _, cheap_iff.mpr s.second⟩
  refine ⟨⟨web_fiber h, fun x => (web_spray h x).hol, fun x => cheap_iff.mpr ?_, k.toFiber, k.fund⟩, k⟩
  simpa using KIPTheory.price_knorm2 ((web_fiber h).base x) (s.price.apply x)

/-! ### Terms under the integral -/

abbrev leaf (σ : K) (t : K → K) (m : K → KC) (d : List TrapD) (w v : Pattern KC)
    (u : Test KC) (s ψ x : K) :=
  m x • logTrapβ d s (t (ψ-x)) (half σ x) (w (ψ-x)) (v (ψ-x)) u

/-- Source variation under the integral. -/
abbrev slip (σ : K) (t : K → K) (m : K → KC) (d : List TrapD) (w v : Pattern KC)
    (u : Test KC) (s ψ x : K) :=
  leaf σ t m d (slope w) v u s ψ x + leaf σ t m d w (slope v) u s ψ x +
  leaf σ t m (.t::d) (drift t w) v u s ψ x

variable {m : K → KC}

section
open scoped ZoomCalc.ZMove.Side
variable {α R : Type} [Reps α R] {S : Set α} {a b c : α → K}

/-- Allow parameters (target width, source offset, angle) to move. -/
structure Route (S : Set α) (a b c : α → K) : Prop where
  target : LiftsOn a S
  offset : LiftsOn b S
  angle : LiftsOn c S
  nz : ∀ x∈S, a x ≠ 0
  price : ∃ p, ∀ x∈S, Price p (a x)

theorem Bundle.comp {β R' : Type} [Reps β R'] {Z : Set β} {F : β → Test KC} {g : α → β}
    (h : Bundle Z F) (l : LiftsOn g S) (m : MapsTo g S Z) :
    Bundle S (fun x => F (g x)) := by
  obtain ⟨f, p, b⟩ := h
  refine ⟨?_, p, fun x e => b _ (m e)⟩
  exact f.comp (U := S ×ˢ (univ : Set Y)) (f := fun z => (g z.1, z.2)) (by zmove [l]; zside) (fun _ e => ⟨m e.1, trivial⟩)

theorem Route.leafB (r : Route S a b c) (t' : SpillWidth t) (m' : QMeanWeight m)
    (h : Fiber w) (k : Fiber v) (l : SoftZ u) (σ d) :
    Bundle S (fun x => leaf σ t m d w v u (a x) (b x) (c x)) := by
  have i := r.offset.sub r.angle
  have j := r.angle.post (half_lift σ)
  obtain ⟨_, p⟩ := r.price
  obtain ⟨_, q⟩ := inv_bound t'
  exact ((h.bundle.comp i (mapsTo_univ ..)).force
    (k.bundle.comp i (mapsTo_univ ..)) (.const S l)
    r.target (i.post (wheel t').lift) j r.nz (fun _ _ => t'.nz _)
    (fun x e => by rw [div_eq_mul_inv];exact (p x e).mul (q _)) d).scale (r.angle.post m'.lifts)

theorem Route.slipB (r : Route S a b c) (t' : SpillWidth t) (m' : QMeanWeight m)
    (h : WOne w) (k : WOne v) (l : SoftZ u) (σ d) :
    Bundle S (fun x => slip σ t m d w v u (a x) (b x) (c x)) :=
  ((r.leafB t' m' h.next k.toFiber l σ d).add
    (r.leafB t' m' h.toFiber k.next l σ d)).add
    (r.leafB t' m' (h.driftOK t').toFiber k.toFiber l σ _)

theorem Bundle.eval {F : α → Test KC} (h : Bundle S F) (y) :
    LiftsOn (fun x => F x y) S :=
  h.lifts.comp (U := S) (.pair .id (.const y)) (fun _ e => ⟨e, trivial⟩)

end

theorem here (n : s ≠ 0) (ψ) : Route univ (fun _ => s) (fun _ => ψ) id :=
  let ⟨_, p⟩ := exists_price s
  ⟨.const _, .const _, .id, fun _ _ => n, _, fun _ _ => p⟩

section
variable (h : WOne w) (k : WOne v) (l : SoftZ u) (t' : SpillWidth t) (m' : QMeanWeight m)
  {a b c : K → K} {a' b' c' x : K}

theorem WOne.follow (h : WOne w) (p : HolAt a x) (d : HasDifZ a x 1 a') :
    HasDifZ (fun x => w (a x)) x 1 (a' • slope w (a x)) :=
  (h.spray _).follow p d (by simpa using (h.der _).dir_smul a')

include h k l t' m'

theorem leaf_chain
    (fa : HolAt a x) (fb : HolAt b x) (fc : HolAt c x) (nz : a x ≠ 0)
    (da : HasDifZ a x 1 a') (db : HasDifZ b x 1 b') (dc : HasDifZ c x 1 c')
    (σ d y) :
    HasDifZ (fun x => leaf σ t m d w v u (a x) (b x) (c x) y) x 1
      ((c' • leaf σ t (slope m) d w v u (a x) (b x) (c x) +
        (b' - c') • slip σ t m d w v u (a x) (b x) (c x) +
        (a'/a x) • leaf σ t m (.s::d) w v u (a x) (b x) (c x) +
        (σ * c'/2) • leaf σ t m (.angle::d) w v u (a x) (b x) (c x)) y) := by
  have f := fb.sub fc
  have g := db.sub dc
  have i := (wheel t').hol (b x - c x)
  have dt : HasDifZ (fun x => t (b x - c x)) x 1 ((b'-c') * slope t (b x - c x)) := by
    refine (g.comp i).congr_value ?_
    simpa using i.difZ_dir_smul (b'-c') 1
  have hf : HolAt (fun x => half σ (c x)) x :=
    ((HolAt.const σ).mul fc).div (.const 2) (by norm_num)
  have hd : HasDifZ (fun x => half σ (c x)) x 1 (σ * c'/2) :=
    (((HasDifZ.const σ).mul dc).div (.const 2) (by norm_num)).congr_value (by ring)
  have j := chain ((h.spray _).comp f) ((k.spray _).comp f) (.const l)
    (fa.pair (((wheel t').hol _ |>.comp f).pair hf)) ⟨nz, t'.nz _⟩ (h.follow f g) (k.follow f g) (.const u)
    (da.pair (dt.pair hd)) 1 d
  have z a b c e f : logTrapβ d a b c e f 0 = 0 := by
    simpa using logTrapβ_smulK_u d a b c 0 e f 0
  simp only [T_one, z, add_zero, logTrapβ_smulK_v, logTrapβ_smulK_w, mul_div_assoc (b'-c')] at j
  have dm : HasDifZ (fun x => m (c x)) x 1 (c' • slope m (c x)) := by
    have r := weight_at m' (c x)
    exact (dc.comp r).congr_value (by simpa using r.difZ_dir_smul c' 1)
  refine (dm.mul (j.apply y)).congr_value ?_
  simp only [slip, leaf, drift, logTrapβ_smulK_w, Pi.add_apply, Pi.smul_apply,
    mul_smul_comm, smul_eq_mul, smul_mul_assoc, velocity, mul_add, smul_add, smul_smul]
  exact (show ∀ A B C D E : KC, A + (B + C + D + E) = A + (B + D) + C + E by intros;abel) _ _ _ _ _

variable (n : s ≠ 0) (e : σ ^ 2 = 1)
include n e

theorem leaf_periodic (d ψ) : PeriodicAngle (leaf σ t m d w v u s ψ) := by
  intro x r i
  rw [leaf, m'.periodic _ i, half_step, ←sub_sub, h.periodic.sub_period _ i,
      k.periodic.sub_period _ i, (wheel t').periodic.sub_period _ i,
      periodic_logTrapβ (h.soft _) (k.soft _) l n (t'.nz _) d _ ((sign_int e).mul i)]

theorem leaf_parts (d ψ) :
    blend (leaf σ t m (.angle::d) w v u s ψ) =
    (σ/2)⁻¹ • (blend (slip σ t m d w v u s ψ) - blend (leaf σ t (slope m) d w v u s ψ)) := by
  have ne : σ/2 ≠ 0 := by kgrow [e]
  rw [← inv_smul_smul₀ ne (blend _)]
  refine congrArg ((σ/2)⁻¹ • ·) ?_
  rw [eq_sub_iff_add_eq, add_comm, ←sub_eq_zero, add_sub_right_comm, ←blend_real,
    ←blend_sub, ←blend_add]
  have a := (here n ψ).leafB t' (weight_slope m') h.toFiber k.toFiber l σ d
  have b := (here n ψ).slipB t' m' h k l σ d
  have c := (here n ψ).leafB t' m' h.toFiber k.toFiber l σ
  funext y
  refine circleZ_dif ((leaf_periodic h k l t' m' n e d ψ).apply y)
    ((c d).eval y) (((a.sub b).add ((c _).realScale (.const (σ/2)))).eval y) ?_
  intro x
  simpa only [one_smul, zero_sub, neg_smul, zero_div, zero_smul, add_zero, mul_one,
    ←sub_eq_add_neg] using leaf_chain h k l t' m' (x := x)
      (.const s) (.const ψ) .id n (.const _) (.const _) .id σ d y

theorem leaf_cycle (d ψ) :
    qRotGen (blend (leaf σ t m d w v u s ψ)) =
      blend (leaf σ t m d (gyro w) v u s ψ) +
      blend (leaf σ t m d w (gyro v) u s ψ) +
      blend (leaf σ t m d w v (qRotGen u) s ψ) +
      (σ/2)⁻¹ • (blend (slip σ t m d w v u s ψ) -
        blend (leaf σ t (slope m) d w v u s ψ)) := by
  have r : Bundle univ (leaf σ t m d w v u s ψ) :=
    (here n ψ).leafB t' m' h.toFiber k.toFiber l σ d
  rw [←leaf_parts h k l t' m' n e, r.packet packet_gen r.gen]
  simp only [←blend_add]
  refine congrArg blend (funext fun x => ?_)
  unfold gyro leaf
  rw [packet_gen.map_smul (soft_logTrapβ (h.soft _) (k.soft _) l n (t'.nz _) d _),
      logTrapβ_angle (h.soft _) (k.soft _) l n (t'.nz _)]
  simp only [←smul_add]
  congr 1
  abel

end

/-! ### Through fifth order -/

structure Receiver (u : Test KC) : Prop where
  base : Band 0 u
  low : cheap (knorm2 u)

theorem Receiver.spin (l : Receiver u) : Receiver (qRotGen u) :=
  ⟨gen_base l.base, (base_gen l.base).trans l.low⟩

structure Paid (j : ℕ) (u : Test KC) : Prop where
  soft : SoftZ u
  cost : cheap (sob j u)

namespace Paid
variable {z : Test KC}

theorem add (h : Paid j u) (k : Paid j z) : Paid j (u + z) :=
  ⟨h.soft.add k.soft, addB h.soft k.soft h.cost k.cost⟩

theorem sub (h : Paid j u) (k : Paid j z) : Paid j (u-z) :=
  ⟨h.soft.sub k.soft, subB h.soft k.soft h.cost k.cost⟩

theorem scale (h : Paid j u) (b : cheap B) : Paid j (B • u) := by
  refine ⟨h.soft.const_smul B, ?_⟩
  rw [sob_scaleK]
  simpa using b.abs.mul h.cost

theorem step (h : Paid j u) (k : Paid j (qRotGen u)) : Paid (j + 2) u :=
  ⟨h.soft, number_step h.soft j ((lowB h.soft j).trans h.cost) (gen_sob u j ▸ k.cost)⟩

end Paid

theorem mixed_point (h : Fiber w) (a : Funded (amp w)) (k : WOne v) :
    Funded (fun x => amp w x * amp v x) :=
  a.dom (h.lift_amp.mul k.lift_amp) (fun _ => mul_nonneg (knorm2_nonneg _) (knorm2_nonneg _))
    (fun x => by simpa using (KBound.rfl (x := amp w x)).mul (k.point x))

theorem mixed_point' (h : WOne w) (k : Fiber v) (b : Funded (amp v)) :
    Funded (fun x => amp w x * amp v x) := by
  simp only [mul_comm (amp w _)]
  exact mixed_point k b h

section
variable (t' : SpillWidth t) (n : s ≠ 0) (e : σ ^ 2 = 1)
  (ψ : K) (m' : QMeanWeight m) (f' : TrapD.angle ∉ d)
include t' n m' f'

theorem leaf_paid_low (h : Fiber w) (k : Fiber v) (l : Receiver u)
    (a : Funded (fun x => amp w x * amp v x)) :
    Paid 1 (blend (leaf σ t m d w v u s ψ)) := by
  let F := leaf σ t m d w v u s ψ
  have r : Bundle univ F := (here n ψ).leafB t' m' h k l.base.softZ σ d
  refine ⟨r.blend_soft, (KBound.of_le (sob_nonneg ..) (r.blend_sob 1)).trans ?_⟩
  have z := a.slide ((h.periodic.post knorm2).mul (k.periodic.post knorm2)) ψ
  refine (z.dom (r.sob_lift 1) (fun _ => sob_nonneg ..) (fun x => ?_)).cost
  unfold F leaf
  rw [sob_scale]
  have d := base_trap (h.base (ψ-x)) (k.base (ψ-x)) l.base n (t'.nz (ψ-x)) f' (half σ x)
  have i : cheap (m x).abs := thin_cost (m'.small 0 x)
  simpa using i.mul (d.trans (.mul .rfl l.low))

theorem leaf_paid_one (h : WOne w) (k : WOne v) (l : Receiver u) :
    Paid 1 (blend (leaf σ t m d w v u s ψ)) :=
  leaf_paid_low t' n ψ m' f' h.toFiber k.toFiber l (mixed_point h.toFiber h.fund k)

theorem slip_paid_one (h : WOne w) (k : WOne v) (l : Receiver u) :
    Paid 1 (blend (slip σ t m d w v u s ψ)) := by
  unfold slip
  rw [blend_add, blend_add]
  exact ((leaf_paid_low t' n ψ m' f' h.next k.toFiber l (mixed_point h.next h.nextL1 k)).add
    (leaf_paid_low t' n ψ m' f' h.toFiber k.next l (mixed_point' h k.next k.nextL1))).add
      (leaf_paid_one t' n ψ m' (by simp [f']) (h.driftOK t') k l)

include e

omit f' in
theorem leaf_paid_step
    (ante : ∀ {m w v u}, QMeanWeight m → WOne w → WOne v → Receiver u →
      Paid j (blend (leaf σ t m d w v u s ψ)))
    (h : WOne w) (k : WOne v) (l : Receiver u)
    (a : Paid j (blend (slip σ t m d w v u s ψ))) :
    Paid (j + 2) (blend (leaf σ t m d w v u s ψ)) := by
  apply (ante m' h k l).step
  rw [leaf_cycle h k l.base.softZ t' m' n e]
  exact (((ante m' h.gyroOK k l).add (ante m' h k.gyroOK l)).add (ante m' h k l.spin)).add
    ((a.sub (ante (weight_slope m') h k l)).scale (by unfold cheap; kgrow [e]))

theorem leaf_paid_three (h : WOne w) (k : WOne v) (l : Receiver u) :
    Paid 3 (blend (leaf σ t m d w v u s ψ)) :=
  leaf_paid_step t' n e ψ m' (j := 1) (fun b => leaf_paid_one t' n ψ b f') h k l
    (slip_paid_one t' n ψ m' f' h k l)

variable (h : WTwo w) (k : WTwo v) (l : Receiver u)
include h k l

theorem slip_paid_three : Paid 3 (blend (slip σ t m d w v u s ψ)) := by
  unfold slip
  rw [blend_add, blend_add]
  exact ((leaf_paid_three t' n e ψ m' f' h.step k.toWOne l).add
    (leaf_paid_three t' n e ψ m' f' h.toWOne k.step l)).add
      (leaf_paid_three t' n e ψ m' (by simp [f']) (h.driftOK t') k.toWOne l)

theorem leaf_paid_five : Paid 5 (blend (leaf σ t m d w v u s ψ)) :=
  leaf_paid_step t' n e ψ m' (j := 3) (fun b => leaf_paid_three t' n e ψ b f')
    h.toWOne k.toWOne l (slip_paid_three t' n e ψ m' f' h k l)

end

/-! ### Endpoint comparison -/

abbrev seg01 := uIcc (0:K) 1
abbrev sheet := seg01 ×ˢ (univ : Set K)

theorem inside {x : K} (h : x ∈ uIoo 0 1) : NearZ x seg01 := by
  rw [uIoo_of_le zero_le_one, mem_Ioo] at h
  obtain ⟨p, q⟩ := exists_mon_lt (lt_min h.1 (sub_pos.mpr h.2))
  rw [seg01, uIcc_of_le zero_le_one]
  refine ⟨p + 1, fun y i => ?_⟩
  have e := lt_min_iff.mp ((price_mon_all_iff.mp (mem_disc.mp i).price _ (lt_add_one p)).trans q)
  rw [abs_lt, abs_lt] at e
  constructor <;> linarith

section
variable {F H : K → Pattern KC}

theorem bundle_blend (h : Bundle sheet (Function.uncurry F)) :
    Bundle seg01 (fun r => blend (F r)) := by
  obtain ⟨p, b⟩ := h.band
  refine ⟨?_, p, fun r i => ?_⟩
  · change LiftsOn (fun z : K × Y => ∫ᶻ x, F z.1 x z.2 ∂circleZ) _
    apply LiftsOn.integralZ_finite
    exact h.lifts.comp (f := fun z : (K × Y) × K => ((z.1.1, z.2), z.1.2)) (by zmove)
      (fun _ e => ⟨⟨e.1.1, trivial⟩, trivial⟩)
  · have g : Bundle univ (F r) :=
      h.comp (.pair (.const r) .id) (fun _ _ => ⟨i, trivial⟩)
    exact g.blend_band (fun x => b (r, x) ⟨i, trivial⟩)

theorem endpoint_cost (f' : Bundle sheet (Function.uncurry F))
    (h' : Bundle sheet (Function.uncurry H))
    (d : ∀ r∈seg01, ∀ x y, HasDifZ (fun z => F z x y) r 1 (H r x y))
    (p : ∀ r∈seg01, sob j (blend (H r)) ≲ₖ[thin] B) :
    sob j (blend (F 1) - blend (F 0)) ≲ₖ[thin] B := by
  have q (r) (e : r ∈ uIoo 0 1) (y) : HasDifZ (fun z => blend (F z) y) r 1 (blend (H r) y) := by
    have i : seg01 ×ˢ circleZ.set ⊆ sheet := fun _ h => ⟨h.1, trivial⟩
    exact hasDifZ_integralZ (f := fun z x => F z x y) (g := fun z x => H z x y)
      (inside e) ((f'.eval y).mono i) ((h'.eval y).mono i) (fun r hr x _ => d r hr x y)
  obtain ⟨l, _, b⟩ := bundle_blend h'
  obtain ⟨r, e, m⟩ := Wt.mean (bundle_blend f').eval l b q j
  rw [sub_zero, abs_one, one_mul] at m
  exact (KBound.of_le (sob_nonneg ..) m).trans (p r e)

end

theorem leaf_endpoint (h : WTwo w) (k : WTwo v) (l : Receiver u)
    (t' : SpillWidth t) (m' : QMeanWeight m) (e : σ ^ 2 = 1) (f' : TrapD.angle ∉ d)
    {s' ψ' : K} (n : s ≠ 0) (p : |s'/s - 1| ≤ 1/2) :
    sob 3 (blend (leaf σ t m d w v u s' ψ') - blend (leaf σ t m d w v u s ψ))
      ≲ₖ[thin] |s'/s - 1| + |ψ'-ψ| := by
  let a (r : K) := s + r * (s'-s)
  let b (r : K) := ψ + r * (ψ'-ψ)
  have g r (i : r ∈ seg01) : a r ≐ₖ s := by
    rw [seg01, uIcc_of_le zero_le_one] at i
    have q : |(a r)/s - 1| ≤ 1/2 := by
      rw [show (a r)/s-1 = r * (s'/s - 1) by unfold a; field_simp; ring,
        abs_mul, abs_of_nonneg i.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) i.2).trans p
    rw [abs_le] at q
    have j : (1/2:K) ≤ (a r)/s := by linarith only [q.1]
    have j' : (a r)/s ≤ 2 := by linarith only [q.2]
    kgrow [j, j', n]
  have nz r i := (g r i).symm.bound.nz n
  have R : Route sheet (fun z => a z.1) (fun z => b z.1) Prod.snd := by
    obtain ⟨P, ps⟩ := exists_price s
    exact ⟨by unfold a; zmove, by unfold b; zmove, by zmove,
      fun _ i => nz _ i.1, P, fun _ i => price_iff_kbound.mpr ((thin_cost (g _ i.1).bound).trans (price_iff_kbound.mp ps))⟩
  let F d r := leaf σ t m d w v u (a r) (b r)
  let H r x := (ψ'-ψ) • slip σ t m d w v u (a r) (b r) x +
    ((s'-s)/a r) • F (.s::d) r x
  have q := R.leafB t' m' h.toFiber k.toFiber l.base.softZ σ
  suffices sob 3 (blend (F d 1) - blend (F d 0)) ≲ₖ[thin] |s'/s - 1| + |ψ'-ψ| by
    simpa [F, a, b] using this
  refine endpoint_cost (F := F d) (H := H) (q d) ?_ ?_ ?_
  · exact ((R.slipB t' m' h.toWOne k.toWOne l.base.softZ σ d).realScale (.const (ψ'-ψ))).add
      ((q _).realScale ((LiftsOn.const (s'-s)).div R.target R.nz))
  · intro r i x y
    have ha (A B : K) : HolAt (fun r => A + r * B) r := (HolAt.const _).add (.mul .id (.const _))
    have da (A B : K) : HasDifZ (fun r => A + r * B) r 1 B :=
      ((HasDifZ.const A).add (.mul (HasDifZ.id (x := r) (v := 1)) (.const B))).congr_value (by simp)
    simpa only [zero_smul, sub_zero, mul_zero, zero_div, zero_add, add_zero] using
      leaf_chain h.toWOne k.toWOne l.base.softZ t' m' (a := a) (b := b)
        (ha ..) (ha ..) (.const x) (nz r i) (da _ _) (da _ _) (.const x) σ d y
  · intro r i
    have z := slip_paid_three t' (nz r i) e (b r) m' f' h k l
    have y := leaf_paid_three t' (nz r i) e (b r) m' (d := .s::d) (by simp [f']) h.toWOne k.toWOne l
    unfold H F
    rw [blend_add, blend_real, blend_real]
    rw [show s'/s - 1 = (s'-s)/s by rw [sub_div, div_self n]]
    refine addB (z.soft.const_smul (ψ'-ψ)) (y.soft.const_smul ((s'-s)/a r)) ?_ ?_
    · exact (scaleB .rfl z.cost).trans (by kgrow [])
    · exact (scaleB .rfl y.cost).trans (thin_cost (by kgrow [g r i]))

/-! ### The activation bounds -/

abbrev beam (x : K) : KC := ((1 - K.cos x : K) : KC)

theorem beam_weight : QMeanWeight beam := by
  simpa only [Int.cast_zero, zero_mul, KC.phase_zero, KC.smul_def, mul_one] using cos_weight 0

theorem as_blend (σ d s t w v ψ u) :
    spill σ d s t w v ψ u = blend (leaf σ t beam d w v u s ψ) :=
  funext fun _ => integralZ_congr (fun _ _ => KC.smul_def ..)

section
variable (h : SpillSource w) (k : SpillSource v) (l : Band 0 u) (n : s ≠ 0) (t' : SpillWidth t)
include h k l n t'

theorem spill_band {p} (a : 0 ≤ p) (b : ∀ x, Price (-p) (s/t x)) (σ d ψ) :
    Band p (spill σ d s t w v ψ u) := by
  rw [as_blend]
  have i := (from_source h).toFiber
  have j := (from_source k).toFiber
  exact ((here n ψ).leafB t' beam_weight i j l.softZ σ d).blend_band (fun x =>
    (band_logTrapβ (i.base _) (j.base _) (up l a) le_rfl a n (t'.nz _) (by rw [zero_sub];exact b _)
      d _).const_smul (beam x))

variable (low : Price 0 (knorm2 u)) (e : σ ^ 2 = 1) (f' : TrapD.angle ∉ d)
include low e f'

theorem spill_cost (ψ) : Price 0 (sob 5 (spill σ d s t w v ψ u)) := by
  rw [as_blend, ←cheap_iff]
  exact (leaf_paid_five t' n e ψ beam_weight f' (from_source h) (from_source k)
    ⟨l, cheap_iff.mpr low⟩).cost

theorem spill_diff {s' : K} (p : |s'/s-1| ≤ 1/2) (ψ ψ') :
    Price 0 (sob 3 (spill σ d s' t w v ψ' u - spill σ d s t w v ψ u) /
      (|s'/s-1| + |ψ'-ψ|)) := by
  have via {A B : K} (g : A ≲ₖ[thin] B) : Price 0 (A/B) := by
    rw [price_iff_kbound, mon_zero]
    kgrow [g]
  rw [as_blend, as_blend]
  exact via (leaf_endpoint (from_source h) (from_source k) ⟨l, cheap_iff.mpr low⟩
    t' beam_weight e f' n p)

end

end

open Qd
open scoped FastAdd

theorem providesTrap [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [RenderIntegrationTheory] [ElemTheory] [FourierTheory] [PhaseTheory]
  [LinChangeTheory] [PolarTheory]
  [TransferTheory] [FilterTheory]
  [Hart.Point.Kernel] [Hart.Point.L4] [QuadTheory] [ForceTheory] : TrapTheory where
  integralZ_qSize_four := size_four
  integralZ_qSize_four_half := half_four
  band_qMeanTrap := mean_band
  soft_qMeanTrap h k l a b _ := mean_soft h k l a b
  kip2_qMeanTrap h k l a b _ z _ := mean_ip h k l z a b
  sob_qMeanError h k l a b _ _ _ := resid_sob h k l a b
  sob_qMeanTrap_zero h k l m p s n _ :=
    mod_cost h k m (le_max_right ..) p n s l (le_max_left ..)
  qMeanWeight_phase := phase_weight
  qMeanWeight_cos := cos_weight
  band_spill h k l n t' := spill_band h k l n t'
  price_spill := spill_cost
  price_spill_sub h k l n t' low e f := spill_diff h k l n t' low e f

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Qd.providesTrap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd
