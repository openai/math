module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Prelude.Seats
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# The price of admission: EH slot wages

For ADS `dann`: read the slot wage on a booth, and on an active ticket
rewrite it as a Penrose phase plus a delayed-slot echo. The wage itself
might vary too fast to exponentiate analytically. Two useful
compensations:

* when moving on the Penrose chart with fixed raw sky and clock, remove
  the Penrose phase;
* when moving along the sky or calendar, remove the same slot wage a
  very small distance away.

We also extend the slot wages (exponentiated) with a joint lift,
using a cell selection keyed on the code.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Prelude

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc T.Glide Place Weather
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} {s : Show j}

open scoped Matrix ComplexConjugate

variable {d d' : SeatPoint} {p p' q q' : KV 4} {C : j.a.Cell} {job : Job b.page}
variable {e : Code b.page K} {y : Slate b.page K}

variable {x x' : K × KV 4}

/-- Linear raw wage in coordinates (beat, pocket representative). -/
def wage (s : Show j) (C : j.a.Cell) (job : Job b.page) (x : K × KV 4) : Code b.page K →ₗ[K] K where
  toFun e := s.program.wage C job e x.1 x.2
  map_add' e f := by
    have echo (q) :
        s.program.echo C job (e.1+f.1) q =
        s.program.echo C job e.1 q + s.program.echo C job f.1 q := by
      unfold Program.echo
      split
      · simp only [Pi.add_apply, add_sub_add_comm, add_mul, Finset.sum_add_distrib]
      · simp
    simp only [Program.wage, Prod.fst_add, echo, Atlas.theme, Atlas.note, Pi.add_apply,
      add_dotProduct, Finset.sum_add_distrib, mul_add]
    abel
  map_smul' t e := by
    have echo (q) :
        s.program.echo C job (t • e.1) q = t * s.program.echo C job e.1 q := by
      unfold Program.echo
      split
      · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_assoc, ← Finset.mul_sum]
      · simp
    simp only [Program.wage, Prod.smul_fst, echo, Atlas.theme, Atlas.note, Pi.smul_apply,
      smul_dotProduct, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

theorem dyeE_zero (s : Show j) d : s.dyeE d 0 = 1 := by
  unfold Show.dyeE Show.wage
  split
  · change KC.phase (-wage s _ _ (j.beat d, _) 0) = _
    simp
  · simp

/-- Charge properties on the E-code. -/
structure Bond (j : Jar b) (C : j.a.Cell) (job : Job b.page) (e : Code b.page K) : Prop where
  work : j.a.works C job
  own : e.1.Owned job
  int : ∀ r i, IntK (e.1 r i)
  size : Price (-b.i 4) e.1
  timer : j.a.timer C e.1 = 0

namespace Horn
variable (h : Horn j)
include h

theorem rates_i :
    b.clock < b.i 2 ∧
    100*b.i 2 < b.i 4 ∧
    b.i 4 < b.i 21 ∧
    100*b.i 21 < b.i 50 ∧
    100*b.i 50 < b.d ∧
    100*b.d < reach b ∧
    10^6*reach b < snow b := by
  have f := h.tariff.f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> eprice [f]

theorem bond [Wire] (sound : s.Sound) (a : s.Entry d C job e y) :
    Bond j C job e := by
  have u : cost b s.program.level ≤ b.i 4 := calc
    _ ≤ cost b 1 := (cost_strict h.tariff.f).monotone sound.program.level.2
    _ ≤ _ := by unfold cost; karith [h.rates_i, h.rates]
  have v : (Fund.fixed _ (-b.i 4)).Backs y :=
    fun r i =>
      let t := a.witness.budget r i
      ⟨t.int, t.price.mono (neg_le_neg u)⟩
  have w := Wire.law.funded_rect v
  rw [← a.wire]
  exact ⟨a.slot.works, Wire.law.owned_rect (owned a), fun r i => (w r i).1,
    fun r i => (w r i).2, h.timer a.slot.works (owned a)⟩

theorem listen (bond : Bond j C job e) (s : Show j) x :
    wage s C job x e =
      let q := j.a.unroll C job x.1 x.2
      j.a.tel C e.1 q + 2*K.pi * s.program.echo C job e.1 q := by
  change s.program.wage _ _ _ _ _ = _
  rw [Program.wage, ((h.receipt bond.work).ticket bond.own).listen, bond.timer,
    mul_zero, add_zero]

omit h in
theorem echo_slide (s : Show j) C job y q t z :
    s.program.echo C job y (slide t z q) = s.program.echo C job y q := by
  simp [Program.echo, Atlas.intercept, slide]

/-- Reading the wage on deck representatives in the cell. Does not
require actual admission or even a beat in the cell's pulse range. -/
theorem wage_deck (s : Show j) (work : j.a.works C job) (own : e.1.Owned job)
    (int : ∀ r i, IntK (e.1 r i)) (ξ)
    (w : p ∈ j.a.window C) (w' : p' ∈ j.a.window C)
    (k : b.ann.pocketChart p = b.ann.pocketChart p') :
    KC.phase (-wage s C job (ξ, p) e) = KC.phase (-wage s C job (ξ, p') e) := by
  obtain ⟨z, -, g, rfl⟩ := h.geometry.atlas.deck w w' k
  simp only [wage, LinearMap.coe_mk, AddHom.coe_mk, Program.wage,
    h.meter.unroll job ξ w, Atlas.tram, echo_slide, KC.phase_neg, KC.phase_add,
    h.theme_deck work own int ξ w g]

theorem wage_dye (sound : s.Sound) (a : s.Active d C job)
    (bond : Bond j C job e) (w : Seat j C d p) :
    s.dyeE d e = KC.phase (-wage s C job (pair j d p) e) := by
  have ex : ∃ t : j.a.Cell × Job b.page, s.Active d t.1 t.2 := ⟨(C, job), a⟩
  obtain ⟨c, k⟩ := h.geometry.seating.unique sound sound ex.choose_spec a
  rw [Show.dyeE, Show.wage, dite_eq_left ex, c, k]
  exact h.wage_deck s bond.work bond.own bond.int _ a.slot.window
    (win_fly w.win _) ((h.here a).trans (h.post w.toSample).symm)

/-! ### Echo variations -/

omit h in
theorem echo_hol (s : Show j) C job y :
    Hol (s.program.echo C job y) Set.univ := by
  unfold Program.echo Atlas.intercept
  by_cases w : s.program.delay job = true
  · simp only [ite_eq_left w]
    have i : Hol (fun x : KV 4 => x) Set.univ := .id
    apply Hol.sum
    intro v _
    exact (Hol.const _).mul (((i.apply 2).sub ((Hol.const _).mul (i.apply 3))).sub (.const _))
  · simp only [ite_eq_right w]
    exact .const _

theorem echo_move (s : Show j) (bond : Bond j C job e) {r} (k : High r (q' - q)) :
    High (-b.i 4+r) (s.program.echo C job e.1 q' - s.program.echo C job e.1 q) := by
  unfold Program.echo
  split
  · rw [← Finset.sum_sub_distrib]
    apply High.sum
    intro v _
    dsimp only
    rw [← mul_sub]
    exact (((bond.size.apply _).apply _).sub ((bond.size.apply _).apply _)).mul_high
      (h.intercept bond.work rfl (k.apply 2) (k.apply 3))
  · rw [sub_self]
    exact .zero

/-! ### Penrose chart compensation -/

theorem tel_slide (C) y q t z :
    j.a.tel C y (slide t z q) =
      j.a.tel C y q + j.a.bell C y 0 0 * t + j.a.bell C y 0 1 * z := by
  rw [h.bells.slide_tel]
  simp [Atlas.bell, Atlas.graver, Finset.sum_apply]

theorem patron (sound : s.Sound) (a : s.Active d C job)
    (u : j.Point C d q) (k : q' ∈ disc (b.i 50) q) :
    let ds := j.patron C d q'
    s.Active ds C job ∧ j.Point C ds q' ∧
    j.pen C job ds q' - q' = j.pen C job d q - q := by
  intro ds
  have lo : 0 ≤ fog b := by karith [h.cheap]
  have hi : fog b ≤ 0.2*b.d := by karith [h.cheap, h.rates]
  have z : b.clock + fog b ≤ b.i 50 := by karith [h.cheap, h.rates, h.rates_i]
  obtain ⟨w, -⟩ := h.geometry.layout.neighbors u.stalls
    (High.mono k (by karith [h.rates, z, lo]))
  have v : j.Point C ds q' := ⟨w, rfl⟩
  have m := h.geometry.layout.mark (c := C) (job := job)
    u.stalls.1 w.1 lo hi (High.mono k z)
  obtain ⟨bump, pen, -⟩ := (h.geometry.seating.seated u).patron job w
    (h.pulse sound a) (m.mono lo)
  refine ⟨h.active (h.at_point v) a.slot.works a.slot.booked ?_, v, pen⟩
  unfold ds
  rw [← sub_add_sub_cancel _ (j.beat d), bump]
  exact (m.price.mono (by karith [h.cheap_show sound])).add a.slot.pulse

theorem raw [Wire] [ElemTheory] (sound : s.Sound) (a : s.Entry d C job e y)
    (u : j.Point C d q) :
    Hol (fun q' => s.dyeE (j.patron C d q') e * KC.phase (j.a.tel C e.1 q'))
      (disc (b.i 50) q) := by
  obtain ⟨t, z, f⟩ := (h.geometry.seating.seated u).pen_slide job
  have bond := h.bond sound a
  have v : Hol (fun q' => KC.wave (-s.program.echo C job e.1 q')) (disc (b.i 50) q) := by
    refine (hol_wave _).comp ((echo_hol ..).neg.mono (Set.subset_univ _))
      (show Set.MapsTo _ _ (disc 0 (-s.program.echo C job e.1 q)) from ?_)
    intro q' k
    show High _ _
    rw [neg_sub_neg]
    exact (h.echo_move s bond k).sub_symm.mono (by karith [h.rates_i, h.rates])
  refine (v.mul (.const (KC.phase (- j.a.bell C e.1 0 0*t - j.a.bell C e.1 0 1*z)))).congr ?_
  intro q' k
  obtain ⟨b', w, p⟩ := h.patron sound a.toActive u k
  rw [f] at p
  have g : j.pen C job (j.patron C d q') q' = slide t z q' := by
    rw [sub_eq_iff_eq_add.mp p]
    unfold slide; abel
  dsimp only
  rw [h.wage_dye sound b' bond (h.at_point w), h.listen bond, KC.wave,
    ← KC.phase_add, ← KC.phase_add]
  unfold Jar.pen Jar.booth at g
  dsimp only [pair]
  rw [g, h.tel_slide, echo_slide]
  congr 1; ring

/-! ### Fine movement of a wage -/

omit [Request] [Design] [Forecast] h in
private theorem slice {A B : Type} [Arcs A] [Arcs B] {f : A → B → K}
    (k : Hol (Function.uncurry f) Set.univ) (a) : Hol (f a) Set.univ :=
  fun _ g _ => k ((Arc.const a).pair g) (fun _ _ => trivial)

theorem tel_hol C y : Hol (j.a.tel C y) Set.univ :=
  slice (h.bells.hol C) y

theorem wage_hol (s : Show j) (bond : Bond j C job e) :
    Hol (fun x => wage s C job x e) (Set.univ ×ˢ j.a.window C) := by
  simp only [h.listen bond]
  exact ((h.tel_hol C _).add ((Hol.const _).mul (echo_hol ..))).comp
    (h.meter.hol_unroll C job) (fun _ _ => trivial)

theorem bell_price (bond : Bond j C job e) (w : q ∈ Glass.patch) :
    Price (-2*reach b) (j.a.bell C e.1 q) := by
  have t := (h.receipt bond.work).clear bond.own bond.size
  have m : Price (-b.i 21) (j.a.base⁻¹ • j.a.bell C e.1 q) := by
    simpa using ((t.bell w).mono (by karith [h.rates, h.rates_i])).add t.blade
  simpa [smul_inv_smul₀ h.tariff.base.ne_zero] using
    (h.tariff.base.price.smul m).mono
      (show -2*reach b ≤ -reach b + -b.i 21 by karith [h.rates, h.rates_i])

theorem tel_move [ArcTheory] (bond : Bond j C job e) (w : q ∈ Glass.patch)
    {r} (k : High r (q'-q)) (hr : 0 ≤ r) :
    High (-2*reach b+r) (j.a.tel C e.1 q' - j.a.tel C e.1 q) := by
  refine ((h.tel_hol C e.1).mono (Set.subset_univ (disc 0 q))).high_sub_of_difZ
    ?_ (k.mono hr) mem_disc_self k
  intro z hz v hv
  have m : High 0 (z-q) := hz
  have w' : z ∈ Glass.patch :=
    ⟨by simpa using (m.apply 2).price.add w.1, by simpa using (m.apply 3).price.add w.2⟩
  rw [h.bells.gradient, dotProduct]
  exact .sum (fun i _ => by simpa using ((h.bell_price bond w').apply i).mul (hv.apply i))

/-- Crude unroll bound on a disc. -/
theorem crude (job) (w : x.2 ∈ j.a.window C)
    (k : x' ∈ disc (10*b.d) x) :
    x'.2 ∈ j.a.window C ∧
    Price (-3*b.d) (j.a.unroll C job x'.1 x'.2 - j.a.unroll C job x.1 x.2) := by
  let q' := j.a.unroll C job x'.1 x'.2
  let q := j.a.unroll C job x.1 x.2
  have m : High (10*b.d) (x'.2 - x.2) := High.snd k
  have t : Touches b 0 x.2 x'.2 :=
    ⟨(m.apply 2).mono (by karith [h.dp]), (m.apply 3).mono (by karith [h.dp])⟩

  have w' := t.win le_rfl w
  have g := h.meter.gauge (h.meter.read job x'.1 w') (h.meter.read job x.1 w)
    (show 0 ≤ 0.2*b.d by karith [h.dp])
  obtain ⟨l, r⟩ := g.spatial.mp t
  have z : 0 ≤ 10*b.d := by karith [h.dp]
  have v : Price 0 (j.a.vert q' - j.a.vert q) :=
    (g.pulse.mp ((High.fst k).mono z)).price.mono (by karith [h.rates])
  have u := (g.fibers v).2.mp ((m.apply 1).mono z)
  have ax := h.tariff.ax C
  have p : Price (-3*b.d) (q' 0 - q 0) := by
    rw [← mul_div_cancel_left₀ (q' 0 - q 0) ax.ne_zero]
    exact (u.price.div ax.low).mono (by karith [h.dp])
  refine ⟨w', fun i => ?_⟩
  have o : -3*b.d ≤ 0 := by karith [h.dp]
  fin_cases i
  · exact p
  · rw [Atlas.vert, Atlas.vert, sub_sub_sub_comm, ← mul_sub] at v
    change Price _ (q' 1 - q 1)
    rw [← sub_add_cancel (q' 1 - q 1) (j.a.lamp.τ^3 * (q' 0 - q 0))]
    exact (v.mono o).add ((((h.field.clear.price.pow 3).price).mul p).mono (by
      push_cast; karith [h.dp]))
  · exact l.price.mono o
  · exact r.price.mono o

theorem wage_move [ArcTheory] (s : Show j) (bond : Bond j C job e)
    (w : x.2 ∈ j.a.window C) (k : High (snow b/2) (x'-x)) :
    High (snow b/8) (wage s C job x' e - wage s C job x e) := by
  have m := ((h.meter.hol_unroll C job).sub
      (.const (j.a.unroll C job x.1 x.2))).mono
    (show disc (10*b.d) x ⊆ _ from fun _ hz => ⟨trivial, (h.crude job w hz).1⟩)
  have n := m.high_sub_disc (fun _ hz => (h.crude job w hz).2)
    (k.mono (by karith [h.top, h.dp])) mem_disc_self k
  dsimp only [Function.uncurry] at n
  rw [sub_self, sub_zero] at n
  have tau : Price 0 (2*K.pi) := by simpa [map_ofNat] using! Price.real (2*Real.pi)
  simp only [h.listen bond, add_sub_add_comm, ← mul_sub]
  exact ((h.tel_move bond (h.meter.read job x.1 w).patch n
    (by karith [h.top, h.dp])).mono (by karith [h.rates_i, h.rates])).add
      ((tau.mul_high (h.echo_move s bond n)).mono (by karith [h.rates_i, h.rates]))

end Horn

omit [Request] [Design] [Forecast] in
theorem arc_conj {f : K → KC} (h : Arc f) : Arc (fun t => conj (f t)) :=
  ⟨by simpa using h.1, by simpa using h.2.neg⟩

theorem unitE (s : Show j) d e : conj (s.dyeE d e) * s.dyeE d e = 1 := by
  rw [Show.dyeE, KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero]

namespace Horn
variable (h : Horn j)
include h

theorem wage_arc (bond : Bond j C job e) {D P} (g : Spot s C job D P) :
    Arc (fun t => wage s C job (pair j (D t) (P t)) e) :=
  h.wage_hol s bond g.pair_arc (fun _ ht => (g.seat ht).pair_mem)

/-! ### Consequences -/

variable [ArcTheory] [Wire]

theorem arc_ratio [ElemTheory] (sound : s.Sound)
    (w : s.Entry d C job e y) {D D' P} (g : Spot s C job D P)
    (a : Arc (D' - D)) (m : ∀ t ∈ delta, High (snow b) (D' t - D t)) :
    Arc (fun t => s.dyeE (D t) e * conj (s.dyeE (D' t) e)) := by
  have bnd := h.bond sound w
  obtain ⟨_, g', k⟩ := h.spot_shift sound g a m
  refine (hol_phase 0 ((h.wage_arc bnd g').sub (h.wage_arc bnd g)) ?_).congr ?_
  · intro t ht
    show High _ _
    rw [sub_zero]
    exact (h.wage_move s bnd (g.seat ht).pair_mem.2 (k t ht)).mono (by karith [h.dp, h.top])
  · intro t ht
    dsimp only
    rw [h.wage_dye sound (g.active ht) bnd (g.seat ht),
      h.wage_dye sound (g'.active ht) bnd (g'.seat ht),
      KC.conj_phase, neg_neg, ← KC.phase_add, neg_add_eq_sub]

theorem constant_ratio (sound : s.Sound)
    (m : High (snow b) (d'-d)) :
    ∃ L : Code b.page K →ₗ[K] K, ∀ l, s.Admits d l →
      High (snow b / 8) (L l.1) ∧
      s.dyeE d l.1 = KC.phase (L l.1) * s.dyeE d' l.1 := by
  by_cases act : ∃ C job, s.Active d C job
  swap
  · refine ⟨0, fun l w => ⟨.zero, ?_⟩⟩
    have z : l.1 = 0 := by
      by_contra n
      obtain ⟨_, _, _, x⟩ := w.entry n
      exact act ⟨_, _, x.toActive⟩
    rw [z, dyeE_zero, map_zero, KC.phase_zero, dyeE_zero, one_mul]
  obtain ⟨C, job, f⟩ := act
  obtain ⟨P, g⟩ := h.constant f
  obtain ⟨P', g', k⟩ := h.spot_shift sound g (D' := fun _ => d') (.const _) (fun _ _ => m)
  refine ⟨wage s C job (pair j d' (P' 0)) - wage s C job (pair j d (P 0)), fun l w => ?_⟩
  by_cases z : l.1 = 0
  · rw [z, dyeE_zero, map_zero, KC.phase_zero, dyeE_zero, one_mul]; exact ⟨.zero, rfl⟩
  obtain ⟨_, _, _, x⟩ := w.entry z
  obtain ⟨rfl, rfl⟩ := h.geometry.seating.unique sound sound f x.toActive
  have bnd := h.bond sound x
  have seat := g.seat zero_mem_delta
  refine ⟨h.wage_move s bnd seat.pair_mem.2 (k _ zero_mem_delta), ?_⟩

  rw [h.wage_dye sound f bnd seat, h.wage_dye sound (g'.active zero_mem_delta) bnd
    (g'.seat zero_mem_delta), LinearMap.sub_apply, ← KC.phase_add]
  congr 1; abel

theorem glitterE [ElemTheory] (sound : s.Sound) {l} (w : s.Admits d l)
    {D} (a : Arc D) (m : Set.MapsTo D delta (disc (snow b) d)) :
    Arc (fun t => s.dyeE (D t) l.1) := by
  by_cases z : l.1 = 0
  · simp only [z, dyeE_zero]
    exact .const _
  obtain ⟨_, _, _, e⟩ := w.entry z
  obtain ⟨_, g⟩ := h.constant e.toActive
  have r := h.arc_ratio sound e g (a.sub (.const _)) (fun _ ht => m ht)
  have v : Arc (fun t => conj (s.dyeE d l.1 * conj (s.dyeE (D t) l.1))) := arc_conj r
  refine (v.mul (.const (s.dyeE d l.1))).congr (fun _ _ => ?_)
  dsimp only
  rw [map_mul, starRingEnd_self_apply, mul_comm (conj _), mul_assoc, unitE, mul_one]

end Horn

/-! ### Joint internal reading -/

section Lift
variable {A R : Type} [Reps A R] {U : Set A}

omit [Request] [Design] [Forecast] [Zoom] in
private theorem select {I : Type} [Fintype I] [Reps I I] [StandardZ I]
    {B S : Type} [Reps B S] {f : A → I} (hf : LiftsOn f U) (g : I → A → B)
    (hg : ∀ i, LiftsOn (g i) U) :
    LiftsOn (fun a => g (f a) a) U := by
  let e := Fintype.equivFin I
  have k : LiftsOn (fun a i => g (e.symm i) a) U := .pi (fun _ => hg _)
  simpa using k.index (hf.standard e)

namespace Horn
variable (h : Horn j)
include h

theorem lift_intercept {c : A → j.a.Cell} (hc : LiftsOn c U) v
    {q} (hq : LiftsOn q U) :
    LiftsOn (fun a => j.a.intercept (c a) v (q a)) U :=
  let u := (hc.post h.venue.read.vX).apply v
  let l := (hc.post h.venue.read.x).apply v.node
  let r := (hc.post h.venue.read.s).apply v.node
  ((hq.apply 2).sub (u.mul (hq.apply 3))).sub (l.sub (u.mul r))

theorem lift_echo (s : Show j) {c : A → j.a.Cell} (hc : LiftsOn c U)
    {r} (hr : LiftsOn r U) {w} (hw : LiftsOn w U) {q} (hq : LiftsOn q U) :
    LiftsOn (fun a => s.program.echo (c a) (r a) (w a) (q a)) U := by
  refine select hr (fun job a => s.program.echo (c a) job (w a) (q a)) (fun job => ?_)
  by_cases d : s.program.delay job = true
  · simp only [Program.echo, ite_eq_left d]
    apply LiftsOn.sum
    intro v _
    exact (((hw.apply _).apply _).sub ((hw.apply _).apply _)).mul (h.lift_intercept hc _ hq)
  · simp only [Program.echo, ite_eq_right d]
    exact .const _

theorem lift_wage (s : Show j) {c : A → j.a.Cell} (hc : LiftsOn c U)
    {r} (hr : LiftsOn r U) {ξ} (hξ : LiftsOn ξ U) {p} (hp : LiftsOn p U)
    (w : ∀ a ∈ U, p a ∈ j.a.window (c a)) {e} (he : LiftsOn e U) :
    LiftsOn (fun a => wage s (c a) (r a) (ξ a, p a) (e a)) U := by
  have m := h.view.theme.comp (hc.pair (he.fst.pair (hξ.pair hp))) w
  have n := h.view.unroll.comp (hc.pair (hr.pair (hξ.pair hp))) w
  exact m.add ((LiftsOn.const (2*K.pi)).mul (h.lift_echo s hc hr he.fst n))

end Horn
end Lift

/-- Extension with fee agreement (middle argument is a beat value). -/
structure Teller (s : Show j) (F : PixelSite × Code b.page K → KC) : Prop where
  lift : LiftsOn F {p | CartInt p.2}
  zero (d : PixelSite) : F (d, 0) = 1
  entry {d₁ : SeatPoint} {c j₁ e₁ y₁} : s.Entry d₁ c j₁ e₁ y₁ → CartInt e₁ →
    F ((d₁.1, j.beat d₁, d₁.2.2), e₁) = s.dyeE d₁ e₁

abbrev StampArgs (b : Book) := Air × K × Code b.page K

def quoteE (s : Show j) (f : j.a.Cell → KV 4 → K)
    (z : StampArgs b) (C : j.a.Cell) (q : KV 4) : KC :=
  let p := b.fly z.1 ((j.a.lensAt C).port q)
  let e := z.2.2
  f C q • (KC.phase (-wage s C e.job (z.2.1, p) e) - 1)

namespace Horn
variable (h : Horn j) {f g : j.a.Cell → KV 4 → K}
include h

theorem quote_deck [Wire] (mask : j.a.Mask f g) {z : StampArgs b}
    (stamp : j.Stamp z.2.2 C) (int : CartInt z.2.2)
    (k : q ∈ Glass.patch) (k' : q' ∈ Glass.patch) (eq : j.a.screen C q = j.a.screen C q') :
    quoteE s f z C q = quoteE s f z C q' := by
  have w := h.port C k
  have w' := h.port C k'
  have chart := h.geometry.aperture.fly (h.geometry.atlas.here w) z.1
  have chart' := h.geometry.aperture.fly (h.geometry.atlas.here w') z.1
  have v : f C q' = f C q := by
    obtain ⟨_, -, rfl, -⟩ := h.geometry.atlas.same_screen k k' eq
    exact (mask.slide C q k _ _).1
  have i := (Wire.law.int_slate _).mp (cartInt_prod.mp int).1
  dsimp only [quoteE]
  rw [v, h.wage_deck s stamp.works stamp.owned i _ (win_fly w z.1) (win_fly w' z.1)
    (by rw [chart, chart']; exact congrArg (flight z.1) eq)]

omit h in
theorem lift_fly {A R : Type} [Reps A R] {U : Set A}
    {V P} (v : LiftsOn V U) (p : LiftsOn P U) :
    LiftsOn (fun a => b.fly (V a) (P a)) U := by
  simp only [Book.fly, slide, div_eq_mul_inv]
  refine p.add (.pi (fun i => ?_))
  fin_cases i
  · exact ((v.apply 0).mul (.const _)).mul (.const _)
  · exact ((v.apply 1).mul (.const _)).mul (.const _)
  · exact .const 0
  · exact .const 0

theorem lift_quote [Wire] {A R : Type} [Reps A R] {U : Set A}
    (mask : j.a.Mask f g)
    {Z : A → StampArgs b} (l : LiftsOn Z U) {c} (lc : LiftsOn c U) {Q} (lq : LiftsOn Q U)
    (int : ∀ a ∈ U, CartInt (Z a).2.2)
    (patch : ∀ a ∈ U, Q a ∈ Glass.patch) :
    LiftsOn (fun a => quoteE s f (Z a) (c a) (Q a)) U := by
  have atq : Set.MapsTo (fun a => (c a, Q a)) U (Set.univ ×ˢ Glass.patch) :=
    fun _ ha => ⟨trivial, patch _ ha⟩
  have m := mask.inner.comp (lc.pair lq) atq
  have p := lift_fly (b := b) l.fst (h.view.port.comp (lc.pair lq) atq)
  have job := Wire.law.lifts_job.comp l.snd.snd int
  exact m.smul ((h.lift_wage s lc job l.snd.fst p
    (fun _ ha => win_fly (h.port _ (patch _ ha)) _) l.snd.snd).neg.phase.sub (.const 1))

theorem seat_hit (sound : s.Sound) (w : s.Entry d C job e y) (ne : e ≠ 0)
    (u : j.Point C d q) : q ∈ j.a.Seats C := by
  have n : y ≠ 0 := fun z => ne (by rw [← w.wire, z, map_zero])
  obtain ⟨v, nv⟩ := Function.ne_iff.mp n
  have x := w.witness.hit nv
  have t := Price.high x.onRay (h.cheap_show sound).1
  rw [(h.geometry.seating.seated u).intercept] at t
  exact (h.geometry.layout.born v (x.job.symm ▸ w.slot.works) u.stalls t).1.1

theorem teller [Wire] (loc : j.Locator) (sound : s.Sound) : ∃ F, Teller s F := by
  obtain ⟨f, g, mask⟩ := h.geometry.mask
  let U := {z : StampArgs b | CartInt z.2.2}
  let stamp (z : StampArgs b) := j.Stamp z.2.2
  let F z X := if k : ∃ t : j.a.Cell × KV 4, stamp z t.1 ∧ t.2 ∈ Glass.patch ∧
      j.a.screen t.1 t.2 = X then
      quoteE s f z k.choose.1 k.choose.2 else 0
  have on (z) (hz : z ∈ U) (C q) (w : stamp z C) (k : q ∈ Glass.patch) :
      F z (j.a.screen C q) = quoteE s f z C q := by
    unfold F
    split
    next t =>
      obtain ⟨w', k', e⟩ := t.choose_spec
      have eC := loc.single w' w k' k e
      -- isolate chosen pair
      generalize t.choose = P at w' k' e eC ⊢
      subst C
      exact h.quote_deck mask w' hz k' k e
    next t => exact (t ⟨(C, q), w, k, rfl⟩).elim
  have lift : LiftsOn (Function.uncurry F) (U ×ˢ Set.univ) := by
    refine mask.descent (useCell := stamp)
      (loc.lift.comp (LiftsOn.id.fst.snd.snd.pair LiftsOn.id.snd) (fun _ k => k.1)) ?_ ?_
    · intro z _ X ne
      unfold F at ne
      split at ne
      swap
      · exact (ne rfl).elim

      rename_i t
      obtain ⟨w, k, e⟩ := t.choose_spec
      have fne : f t.choose.1 t.choose.2 ≠ 0 := fun e => ne (by simp [quoteE, e])
      exact ⟨_, w, _, k, e, by rw [mask.nest k fne]; exact one_ne_zero⟩
    · exact (h.lift_quote (s := s) mask LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd
        (fun _ k => k.1) (fun _ k => k.2.2)).congr
        (fun _ k => (on _ k.1 _ _ k.2.1 k.2.2).symm)
  have zero v ξ X : 1 + F (v, ξ, 0) X = 1 := by
    unfold F
    split
    next t => exact (t.choose_spec.1.ne rfl).elim
    next => rw [add_zero]
  refine ⟨fun z => 1 + F (z.1.1, z.1.2.1, z.2) z.1.2.2, ⟨?_, fun _ => zero _ _ _, ?_⟩⟩
  · exact (LiftsOn.const _).add (lift.comp
      ((LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd)).pair
        LiftsOn.id.fst.snd.snd)
      (fun _ k => ⟨k, trivial⟩))
  · intro d C job e y a i
    dsimp only
    by_cases ne : e = 0
    · rw [ne, zero, dyeE_zero]
    obtain ⟨w, rfl⟩ := loc.anchor ⟨ne, s, sound, _, _, a⟩
    obtain ⟨q, p⟩ := h.center a.toActive
    rw [← p.screen, on (d.1, j.beat d, e) i _ q w p.stalls.1]
    rw [h.wage_dye sound a.toActive (h.bond sound a) (h.at_point p)]
    simp [quoteE, mask.one (h.seat_hit sound a ne p), pair]

open SlotAperture in
theorem toll [Wire] (loc : j.Locator) (sound : s.Sound) :
    ∃ F : PixelSite × Code b.page K → KC, LiftsOn F {p | CartInt p.2} ∧
      ∀ a ξ x l, CartInt l → s.Admits (j.ring a ξ x) l →
        F ((a, ξ, x), l.1) = s.dyeE (j.ring a ξ x) l.1 := by
  obtain ⟨F, g⟩ := h.teller loc sound
  refine ⟨fun p => F ((p.1.1, |cfrac p.1.2.1|, p.1.2.2), p.2), ?_, ?_⟩
  · have k := lifts_comp_cfrac LiftsOn.id.abs (abs_neg _)
    exact g.lift.comp
      ((LiftsOn.id.fst.fst.pair ((LiftsOn.id.fst.snd.fst.post k).pair
        LiftsOn.id.fst.snd.snd)).pair LiftsOn.id.snd)
      (fun _ hx => hx)
  · intro v ξ x l i w
    dsimp only
    by_cases z : l.1 = 0
    · rw [z, g.zero, dyeE_zero]
    obtain ⟨_, _, _, a⟩ := w.entry z
    obtain ⟨u, t⟩ := h.pulse_loc (h.pulse sound a.toActive)
    rw [cfrac_eq (y := j.beat (j.ring v ξ x)) ⟨by karith [u], by karith [t]⟩,
      abs_of_nonneg (by karith [u])]
    · exact g.entry a (cartInt_prod.mp i).1
    · rw [beat_ring, Aurora.dial, sub_sub_cancel]
      exact .floor _

/-! ### Small Cartesian displacement -/

variable {u : KV 4} (hu : Price (tiny j) u)

omit [Request] [Design] [Forecast] h in
theorem slide_sub (d : SeatPoint) : PixelSite.slide u d - d = (0, 0, u) := by
  simp [PixelSite.slide, Prod.ext_iff]

omit [Request] [Design] [Forecast] h in
theorem slide_arc (u) (D : K → SeatPoint) :
    Arc ((fun t => PixelSite.slide u (D t)) - D) :=
  (Arc.const (0, 0, u)).congr (fun _ _ => (slide_sub _).symm)

include hu

theorem slide_high (d : SeatPoint) :
    High (snow b) (PixelSite.slide u d - d) := by
  rw [slide_sub]
  exact .pair .zero (.pair .zero ((h.tinier hu).mono (by karith [h.top, h.dp])))

variable [ArcTheory]

theorem also_slide (sound : s.Sound) (d : SeatPoint) :
    s.Also d (PixelSite.slide u d) :=
  h.also_tiny sound ((h.slide_high hu _).mono (by karith [h.top, h.dp]))

theorem beat_slide (sound : s.Sound) (a : s.Active d C job) :
    j.beat (PixelSite.slide u d) = j.beat d + jitter j u d.2.2 := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  refine h.pulse_motion sound a ((h.jitter_price hu _).high (by karith [h.top, h.dp])) ?_
  have i := h.jitter_yaw hu a.lit d.1
  dsimp only [Jar.beat, PixelSite.slide]
  convert ((dial_int (d.2.1+j.yaw d.1 (d.2.2+u))).sub
    (dial_int (d.2.1+j.yaw d.1 d.2.2))).add i using 1
  abel

variable [G.Wx.SkyTheory] [ElemTheory] [Wire]

theorem glaze [Geo.Locate] (loc : j.Locator) (sound : s.Sound)
    {v ξ X} (a : s.Entry (j.ring v ξ X) C job e y) (i : CartInt e) :
    b.Glaze X (fun z =>
      let d := j.ring z.1 ξ z.2
      s.dyeE d e * conj (s.dyeE (PixelSite.slide u d) e)) := by
  have step (v' Y) (bxy : b.Boxlet X Y) : s.Entry (j.ring v' ξ Y) C job e y :=
    (h.awake sound).boxlet a (by rw [beat_ring, beat_ring]) bxy
  constructor
  · -- Lift on the Boxlet by inserting the two pocket beats in the teller
    obtain ⟨F, g⟩ := h.teller loc sound
    refine ((g.lift.comp
      ((LiftsOn.id.fst.pair ((LiftsOn.const (Aurora.dial ξ)).pair LiftsOn.id.snd)).pair (.const e))
      (fun _ _ => i)).mul (g.lift.comp
      ((LiftsOn.id.fst.pair (((LiftsOn.const (Aurora.dial ξ)).add
        (LiftsOn.id.snd.post (h.jitter_lift hu))).pair
        (LiftsOn.id.snd.add (.const u)))).pair (.const e)) (fun _ _ => i)).conj).congr ?_
    intro z hz
    have entry := step z.1 z.2 hz
    dsimp only
    rw [← g.entry entry i, ← g.entry ((h.also_slide hu sound _).entry.mp entry) i,
        h.beat_slide hu sound entry.toActive, beat_ring]
    rfl

  · rintro sc hs v' p g ⟨t, ht, k⟩
    have atPoint := step (v' t) _ k
    obtain ⟨r, m⟩ := h.warm_field hs g ξ ⟨t, ht, atPoint.lit⟩
    obtain ⟨_, w⟩ := h.spot sound r m ht atPoint.toActive
    exact h.arc_ratio sound a w (slide_arc u _) (fun _ _ => h.slide_high hu _)

/-- Ratio through day motions provided there's ever an admission. -/
theorem dayE (sound : s.Sound) {D} (g : s.ZoomPose s.day D)
    {t} (ht : t ∈ delta) {l} (w : s.Admits (D t) l) :
    Arc (fun z => s.dyeE (D z) l.1 * conj (s.dyeE (PixelSite.slide u (D z)) l.1)) := by
  by_cases n : l.1 = 0
  · simp only [n, dyeE_zero]
    exact .const _
  obtain ⟨_, _, _, a⟩ := w.entry n
  obtain ⟨_, r, m⟩ := h.day sound g ht a.lit
  obtain ⟨_, k⟩ := h.spot sound r m ht a.toActive
  exact h.arc_ratio sound a k (slide_arc u _) (fun _ _ => h.slide_high hu _)

end Horn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Prelude
