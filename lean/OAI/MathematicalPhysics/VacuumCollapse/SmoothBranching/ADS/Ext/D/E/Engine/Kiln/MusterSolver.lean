module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnBylaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnMusterTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnChef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Muster
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat

/-!
# Split and recombine batch receipts

Here we obtain tuple expansions using the economic rules in the kiln.
Then we feed these and the coherence rules into the counting argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

namespace Muster

open ZoomCalc Place Aurora
open scoped Classical ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom] {b : Book}

/-! ## Launch pieces -/

structure Launch (o : Office b) (s : Show o.toJar) (F : Batch o.a)
    (u : Packet b.page) (f : Kick o.a → Packet b.page) : Prop where
  book : Booked F
  whole (i) : s.Contract (F i)
  part (k i) : s.Contract (F.chooseAt k i)
  fire : FireLaw o s f
  hearth : Kindling b (o.house s .warm) u

variable {o : Office b} {s : Show o.toJar} {F : Batch o.a} {u : Packet b.page}
    {f : Kick o.a → Packet b.page}

variable (L : Launch o s F u f)

section
include L

theorem Launch.chips (i : Part) (l : Leaf o.a) :
    s.Contract (piece (F i) l) :=
  L.part (fun _ => key l) i

theorem Launch.bunch (i : Part) : Bunch (o.house s .warm) (f ∘ piece (F i)) :=
  L.fire.bunch (lifts_piece (L.whole i).call) (L.chips i)

theorem Launch.vanish (i) (l : Leaf o.a) (h : F i (key l) = 0) :
    f (piece (F i) l) = 0 := by
  rw [piece, h, Pi.single_zero, L.fire.zero]

theorem Launch.sum [GenericTheory] (i : Part) :
    f (F i) = packetSum (f ∘ piece (F i)) := by
  simpa only [L.book.sum_piece] using
    L.fire.tab (lifts_piece (L.whole i).call) (L.chips i)

end

variable {a : Atlas b} {I : Finset Part}

theorem Launch.select [Nonempty I] (L : Launch o s F u f) (i : Part) :
    Bunch (o.house s .warm) (fun t : Slots o.a I => f (Muster.select F t i)) :=
  (L.bunch i).comp (LiftsOn.id.apply (seatOf I i))

/-! ## Tuple expansion before seat readout -/

structure Branch {A : Type} [Zero A] (P : TabSpec A)
    (F : Batch a) (I : Finset Part) [Nonempty I] (G : Batch a → A) : Prop
    extends Cusp F I G where
  lifts : P.lift (fun t : Slots a I => G (select F t))
  total : G F = P.sum (fun t : Slots a I => G (select F t))

theorem Launch.branch [GenericTheory] {A : Type} [AddCommGroup A] [Prices A] [Arcs A]
    [Module K A] [Module KC A] {P : TabSpec A} {g : Packet b.page → A} {J : Kiln.Slots b A}
    (L : Launch o s F u f)
    (h : Calorie b (o.house s .warm) P g J) (I : Finset Part) [Nonempty I] :
    Branch P F I (fun H => J Part u (fun i => f (H i)) I) where
  play {k} ne i hi hk := by
    apply ne
    apply h.eq_zero L.hearth (fun i => L.fire.fuel (L.part k i)) hi
    rw [Batch.chooseAt, hk, Pi.single_zero, L.fire.zero]
  congr {k k'} he := h.congr L.hearth (fun i => L.fire.fuel (L.part k i))
    fun i hi => by rw [Batch.chooseAt, Batch.chooseAt, he i hi]
  lifts := h.lifts (fun _ => L.hearth) (Bunch.const h.stable L.hearth.metB).lift L.select I
  total := by
    let e : I ≃ (Finset.univ : Finset I) :=
      ⟨fun i => ⟨i, Finset.mem_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
    calc
      _ = J I u (fun i => f (F i.val)) Finset.univ :=
        h.reindex L.hearth (fun i => L.fire.fuel (L.whole i)) e (fun _ => rfl)
      _ = P.sum (fun t : Slots o.a I =>
          J I u (fun i => f (piece (F i.val) (t i))) Finset.univ) :=
        h.multi L.hearth (fun i => L.fire.fuel (L.whole _))
          (fun i : I => L.bunch i.val) (fun i => L.sum i.val)
      _ = _ := by
        apply congrArg P.sum
        funext t
        exact (h.reindex L.hearth (fun i => L.fire.fuel (L.part (picks t) i)) e fun i => by
          simp only [Batch.chooseAt, picks, seatOf_self]
          rfl).symm

/-! ## Reading out -/

section
variable {F : Batch a}

omit [Size] [Socket] in
theorem Cusp.post {A B : Type} [Zero A] [Zero B] {G : Batch a → A} (r : Cusp F I G)
    (z : A → B) (hz : z 0 = 0) : Cusp F I (fun H => z (G H)) where
  play ne := r.play (fun e => ne ((congrArg z e).trans hz))
  congr h := congrArg z (r.congr h)

variable [Nonempty I]

omit [Size] [Socket] in
theorem Branch.scalar {G : Batch a → KC} (r : Branch scalarSpec F I G) : Expansion F I G :=
  ⟨r.toCusp, r.lifts, r.total⟩

variable {G : Batch a → Packet b.page}

theorem Branch.stop (r : Branch packetSpec F I G) {e z} (h : Stop o e z)
    (hz : z 0 = 0) (hc : ∀ t : Slots a I, Cabin o e (G (select F t))) :
    Branch packetSpec F I (fun H => z (G H)) where
  toCusp := r.post z hz
  lifts := h.lift hc r.lifts
  total := (congrArg z r.total).trans (h.tab hc r.lifts)

theorem Branch.paid (r : Branch packetSpec F I G) {e} (h : Latch o e)
    (hc : ∀ t : Slots a I, Cabin o e (G (select F t))) (k) :
    Branch packetSpec F I (fun H => due o k (G H)) :=
  let x := r.stop h.pay_law (linear_pay o).map_zero hc
  let y := x.stop h.off_law (linear_off o).map_zero (fun _ => h.pay_law.closed (hc _))
  y.stop (h.keep_law k) (linear_keep k).map_zero
    (fun _ => h.off_law.closed (h.pay_law.closed (hc _)))

omit [Socket] in
theorem Branch.bulk (r : Branch packetSpec F I G) :
    LiftsPacket (fun t : Slots a I => G (select F t)) := r.lifts

variable [GenericTheory] [IntegrationTheory] [FourierTheory]

theorem Branch.seats (r : Branch packetSpec F I G) (d l) :
    Expansion F I (fun H => (G H).seats d l) where
  toCusp := r.post (fun v => v.seats d l) (by rw [seats_zero]; rfl)
  lifts := liftsOn_seat
    (f := fun t x => G (select F t) x.1 x.2)
    (LiftsOn.mono r.bulk (Set.subset_univ _)) (.const d) (.const l)
  total := (congrArg (fun v : Packet b.page => v.seats d l) r.total).trans
    (seat_integral (g := fun t x => G (select F t) x.1 x.2)
      (LiftsOn.mono r.bulk (Set.subset_univ _)) d l)

omit [Socket] in
theorem Branch.mode (r : Branch packetSpec F I G) (v w X) :
    Expansion F I (fun H => Clock.mode (G H v) w X) where
  toCusp := r.post (fun y => Clock.mode (y v) w X)
    (by rw [Pi.zero_apply, Clock.mode_zero]; rfl)
  lifts := liftsOn_fourierCoeffZ
    (f := fun t x => G (select F t) v (x,X))
    (LiftsOn.comp (p := fun y => G (select F y.1) y.2.1 y.2.2)
      (f := fun z : _ × _ => (z.1, v, z.2, X))
      r.bulk (LiftsOn.id.fst.pair ((LiftsOn.const v).pair (LiftsOn.id.snd.pair (.const X))))
      (fun _ _ => trivial))
    (.const w)
  total := (congrArg (fun y : Packet b.page => Clock.mode (y v) w X) r.total).trans
    (mode_packetSum r.bulk v w X)

end

/-! ## Leg sets and labels -/

local instance : Nonempty ↥(Finset.univ : Finset Place.Part) :=
  Finset.nonempty_coe_sort.mpr Finset.univ_nonempty

omit [Size] [Socket] [Zoom] in section

theorem sun_inj {m : Menu} {t : Target m} : Function.Injective (Kiln.sun t) := by
  intro a c h
  unfold Kiln.sun Node.ask at h
  injection h

theorem moon_inj {m : Menu} {d : Date m} : Function.Injective (moon d) := by
  intro p q h
  have e : Job.star d p = Job.star d q := congrArg (fun u => u.node.job) h
  injection e

omit [Forecast] in section

theorem thickness :
    Fintype.card Place.Part ≤ (Finset.univ : Finset Place.Part).card + 1 := by simp

theorem near_thickness (i : Part) :
    Fintype.card Place.Part ≤ (Finset.univ.erase i).card + 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  omega

theorem near_play (i : Part) : Nonempty ↥(Finset.univ.erase i) := by
  rw [Finset.nonempty_coe_sort, ← Finset.card_pos]
  have h := near_thickness i
  rw [ZMod.card] at h
  have := dims.big
  omega

end
end

/-! ## Night quotation

The raw bid regularity on single placements is also joint with
the test point, by `lifts_focus` uniformly. The full receipt law
is for the projected fee; there coherence holds.
-/

variable [GenericTheory]
variable {e : Age} {d : Date b.page}

structure Night (o : Office b) (e : Age) (F : Batch o.a) (u : Packet b.page) : Prop where
  lamp : Thermal o (e.showing o.toJar) .warm (.mac none)
  fire : Launch o (e.showing o.toJar) F u (foam o e.j u)

theorem Night.rawBid (n : Night o e F u) {p} (hp : Walk b p) (v i) :
    Expansion F Finset.univ (fun H => H.bid o u e.j v p i) :=
  (n.fire.branch (n.lamp.arrow v hp i) Finset.univ).scalar

theorem Night.view (n : Night o e F u) (h) : LiftsOn
    (fun z : (o.a.Cell × Chit b.page K) × K × KV 4 =>
      (F.focus z.1.1 h z.1.2).bid o u e.j z.2.1 z.2.2)
    {z | CartInt z.1.2 ∧ Walk b z.2.2} := by
  apply LiftsOn.pi
  intro i
  refine lifts_focus (U := {z : (o.a.Cell × Chit b.page K) × K × KV 4 |
      CartInt z.1.2 ∧ Walk b z.2.2})
    (c := fun z => z.1.1) (x := fun z => z.1.2) (I := Finset.univ)
    n.fire.book LiftsOn.id.fst.fst h LiftsOn.id.fst.snd
    (fun _ hz => hz.1)
    (G := fun z H => H.bid o u e.j z.2.1 z.2.2 i)
    (fun z hz => (n.rawBid (p := z.2.2) hz.2 z.2.1 i).toCusp) ?_
  have l := (n.lamp.lifts (fun _ => n.fire.hearth)
    (Bunch.const n.lamp.stable n.fire.hearth.metB).lift (n.fire.select (I := Finset.univ))
    Finset.univ).ticket
  exact (l.apply i).comp (f := fun z : (_ × _) × _ => (z.2, z.1.2))
    (LiftsOn.id.snd.pair LiftsOn.id.fst.snd) (fun _ hz => hz.1.2)

variable [IntegrationTheory]

theorem Night.moonQuote (n : Night o e F u) (c : Crust o e d F u) :
    MoonQuote o F e d u where
  fee hp v i :=
    (n.fire.branch (n.lamp.fee v hp i) Finset.univ).scalar.cash n.fire.book moon_inj
      (fun _ play ne =>
        ⟨(c.fee (fun i => play i (Finset.mem_univ _)) hp
          (fun hz => ne (congrFun hz i))).1, thickness⟩)
  raw hp v i := (n.rawBid hp v i).values n.fire.book _ thickness
  lifts := n.view

variable [FourierTheory]

theorem Night.zeroQuote (n : Night o e F 0) (c : Cookie o e d F) :
    ZeroQuote o F e d where
  toMoonQuote := n.moonQuote c.toCrust
  y {I} hi z _ hl hz := by
    have : Nonempty I := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by omega))
    exact ((n.fire.branch n.lamp.y I).seats z _).cash n.fire.book moon_inj
      (fun _ play ne => (c.dews hi play hl hz (.inl ne)).2)
  density {I} hi z _ hl hz := by
    have : Nonempty I := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by omega))
    exact ((n.fire.branch n.lamp.F I).seats z _).cash n.fire.book moon_inj
      (fun _ play ne => (c.dews hi play hl hz (.inr ne)).2)

/-! Wage response. Here the charge is a projection before taking
the seat. Use the fact that the split pieces still live in the
cabin after running the density jet. -/

variable {j : ℕ}

theorem Night.due (n : Night o (.wage j true) F u) (h : Latch o (.wage j true))
    (B : Bridge o j) (cap : Captain o (.wage j true) u)
    (C : ∀ k, Muffin o j d (F.chooseAt k) u)
    (I : Finset Place.Part) [Nonempty I] (kin z l) :
    Expansion F I (dueQuote o u j I kin z l) :=
  ((n.fire.branch n.lamp.F I).paid h (fun t => B.split cap.floor
    (fun i => ((C (picks t)).hp i).plank)
    (Finset.nonempty_coe_sort.mp inferInstance)) kin).seats z l

theorem Night.wageQuote (n : Night o (.wage j true) F u) (h : Latch o (.wage j true))
    (B : Bridge o j) (cap : Captain o (.wage j true) u)
    (c : Muffin o j d F u) (C : ∀ k, Muffin o j d (F.chooseAt k) u) :
    WageQuote o F d u j where
  toMoonQuote := n.moonQuote c.toCrust
  fresh i z _ _ := by
    have := near_play i
    exact (n.due h B cap C (Finset.univ.erase i) _ z _).cash n.fire.book moon_inj
      (fun _ play ne => ⟨c.fresh play ne, near_thickness i⟩)
  host z _ _ :=
    (n.due h B cap C Finset.univ _ z _).cash n.fire.book moon_inj
      (fun _ play ne => ⟨c.host (fun i => play i (Finset.mem_univ _)) ne, thickness⟩)
  split i :=
    ⟨Tablet.of (Leaf o.a), _, (n.fire.bunch i).lift, (n.fire.bunch i).bd,
      (n.fire.sum i).symm, fun l ne =>
        ⟨key l, fun hz => ne (n.fire.vanish i l hz), rfl⟩⟩

/-! ## The complete batch law -/

structure Kitchen (o : Office b) : Prop where
  licence : Licence o
  kettle {s : Show o.toJar} : s.Valid → s.program.stage ≠ .idle → Kettle o s
  bridge {j : ℕ} : 0 < j → j ≤ Rung.steps b.page → Bridge o j
  clasp : Clasp o
  inn : Inn o

omit [GenericTheory] [IntegrationTheory] [FourierTheory] in section

omit [Size] [Socket] in
theorem f_pos (b : Book) : 0 < b.f :=
  mul_pos b.yr.pos (Nat.cast_pos.mpr (zero_lt_one.trans b.page.one_lt_ratio))

theorem Kitchen.night (r : Kitchen o) (he : e.Valid b) (ha : e.stage ≠ .idle)
    (hg : F.Good o.toJar e) (c : Crust o e d F u)
    (hu : Kindling b (o.hearth e) u) :
    Night o e F u :=
  let hv := he.showing (f_pos b) o.toJar
  ⟨r.licence.thermal hv Season.warm_valid (by nofun),
    ⟨booked (f_pos b) hv.sound hg, hg, c.chooseAt, (r.kettle hv ha).foam hu e.j, hu⟩⟩

omit [Size] [Socket] in
theorem night_choose {F : Batch a} (hn : F.Night d) (k) : (F.chooseAt k).Night d := by
  intro i v ne
  rw [Batch.chooseAt, Pi.single_apply] at ne
  split at ne
  · subst v; exact hn ne
  · exact (ne rfl).elim

end

-- Actually the stronger quotation for pilot always.

theorem Kitchen.pilot (r : Kitchen o) (he : e.Valid b) (ha : e.stage ≠ .idle)
    (hd : e.j ≤ d.val) (hg : F.Good o.toJar e) (hn : F.Night d) :
    ZeroQuote o F e d :=
  let hv := he.showing (f_pos b) o.toJar
  let c := r.inn.pilot he ha hd hg hn
  let hu := (r.licence.thermal hv Season.warm_valid (t := .mac none) (by nofun)).zero
  (r.night he ha hg c.toCrust hu).zeroQuote c

theorem Kitchen.all (r : Kitchen o) : Muster o Show.Valid where
  pilot he ha hd hg hn _ := (r.pilot he ha hd hg hn).toMoonQuote
  dew he h hg hn _ :=
    r.pilot he (by rw [h]; nofun)
      ((le_of_not_gt (fun hj => by have := he.late.mpr hj; rw [h] at this; cases this)).trans
        (Nat.zero_le _))
      hg hn
  wage hp hd cap hg hn _ :=
    let c := r.inn.wage hp hd hg hn cap
    have hj := hd.trans (Nat.lt_succ_iff.mp (Fin.is_lt _))
    let he := Age.wage_valid hp hj true
    let n := r.night he (by nofun) hg c.toCrust cap.kindling
    n.wageQuote (r.clasp.latch he rfl) (r.bridge hp hj) cap c
      (fun k => r.inn.wage hp hd (c.chooseAt k) (night_choose hn k) cap)
  sun {e t σ F} _ h hv hf _ v w X coherence := by
    -- The cut case: work in its special grade. Contract
    -- on every single placement now comes just from cellar.
    let s := spa o.toJar e t σ
    have ha : s.program.stage ≠ .idle := show e.stage ≠ .idle by rw [h]; nofun
    have hs : s.cellar ≠ none := by nofun
    have th := r.licence.thermal hv Season.warm_valid (t := .wall) (by nofun)
    have n : Launch o s F 0 o.seed :=
      ⟨booked th.pos hv.sound hf, hf, fun k i => pin_contract (hf i) hs (k i),
        (r.kettle hv ha).seed, th.zero⟩
    exact ((n.branch th.F Finset.univ).mode v w X).cash n.book sun_inj
      (fun k play ne => ⟨coherence k (fun i => play i (Finset.mem_univ _)) ne, thickness⟩)

end Muster

open ZoomCalc

public theorem makeMusterTheory
    [Request] [Design] [Forecast] [Size] [Place.Socket] [Charter]
    [GenericTheory] [IntegrationTheory] [FourierTheory]
    [Archery] [ClaspTheory] [KettleTheory] [Bylaw] :
    MusterTheory where
  muster h := Muster.Kitchen.all
    ⟨h.licence, KettleTheory.kettle h, KettleTheory.bridge h, h.clasp, Bylaw.inn h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Kiln.makeMusterTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
