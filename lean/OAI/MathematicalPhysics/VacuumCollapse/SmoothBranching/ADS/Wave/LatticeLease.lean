module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeStitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Frost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock.Rig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Transmitting inside a slot

Reflecting proof, station synthesis. We now build solutions meeting
the local criteria of `Release` and producing specific total radiation
on a slot. Everything here is in the unturned frame.

* Work with a continuous parameter a along the slot and the taper
  rising (ordinary) or at one (satellite); always extend in a. We
  call this the virtual slot. The variation to implement will be
  supported strictly inside the region where this model applies.
* Build the scalar-balanced variation on the **frozen** solution,
  and at once extend it to variable mass m (without any new matching).
  This way the comparison of radiation and of level discrepancy to
  the frozen case boils down to a Cauchy estimate.
* The radiation sums by telescoping, up to small errors. Use a
  discrete primitive, even on a satellite slot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Mem WGeo Motif Lock
open Vapor (light)

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R] {U : Set X}

namespace Vapor

variable [Vapor]

abbrev tariff (x : K) : K := difZ flat x 1

private def shade (i : Site) : K := if i = 0 then 0 else 1

omit [Vapor] in
private theorem tangent_shade : Tangent 0 shade where
  lifts := (LiftsOn.id.site_eq (.const 0)).if_then_else (.const _) (.const _)
  price i := by unfold shade; split; exact .zero; exact .one

variable {u : K}

omit [Vapor] in
private theorem margins_shade (hu : Blend.Stay u) : Margins (constOrd u) where
  lifts := lifts_constOrd u
  ordinary i hi := by rw [constOrd, ite_eq_right hi]; exact hu.bound
  primary := by rw [constOrd, ite_eq_left rfl, sub_self, abs_zero]; linarith only [light_pos]

variable [VaporAD]

private theorem rate (hu : Blend.Stay u) :
    tariff u = dpot (constOrd u) shade center := by
  apply HasDifZ.difZ
  apply ((VaporAD.variation (margins_shade hu) tangent_shade).pot_deriv.apply center).congr_line
  refine .of_forall fun t => ?_
  have e : constOrd u + t • shade = constOrd (u + t • 1) := by
    funext i
    by_cases h : i = 0 <;> simp [constOrd, shade, h]
  rw [e]
  rfl

theorem tariff_price (hu : Blend.Stay u) : Price 0 (tariff u) := by
  rw [rate hu]
  exact (VaporAD.variation (margins_shade hu) tangent_shade).pot_bound.price _

theorem lifts_tariff {x : X → K} (lx : LiftsOn x U) (xs : ∀ y ∈ U, Blend.Stay (x y)) :
    LiftsOn (fun y => tariff (x y)) U := by
  have l : Joint U (fun y => constOrd (x y)) :=
    (LiftsOn.id.snd.site_eq (.const 0)).if_then_else (.const _) (lx.comp LiftsOn.id.fst (fun _ h => h))
  have s : Joint U (fun _ => shade) :=
    tangent_shade.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)
  have j := VaporAD.lifts (fun y h => margins_shade (xs y h)) (fun _ _ => tangent_shade) l s
  exact ((show LiftsOn _ _ from j).comp (.pair .id (.const center)) (fun _ h => h)).congr
    fun y hy => (rate (xs y hy)).symm

end Vapor

namespace Blend

variable [Palette] {z : Blend} {a b : Aux} {p q : ℝ}

section
variable [Vapor] [Ice]

theorem score_zero (z : Blend) : z.score 0 = 0 := by
  rw [score, fee, due, Stem.due_zero, Stem.dMass_zero, zero_mul, add_zero]

variable [Through] [HighCellarTheory]

theorem Quiet.score_smul (h : z.Quiet p a) (k : K) :
    z.score (k • a) = k * z.score a := by
  simp only [score, fee, due, h.row.due_smul, h.row.dMass_smul, smul_eq_mul]
  rw [mul_add, mul_assoc]

theorem Quiet.score_add (h : z.Quiet p a) (g : z.Quiet q b) :
    z.score (a+b) = z.score a + z.score b := by
  simp only [score, fee, due,
    h.row.due_add g.row.toEntry, h.row.dMass_add g.row.toEntry, add_mul]
  exact add_add_add_comm ..

omit [Vapor] [Ice] in
theorem Quiet.fee_price (h : z.Quiet p a) {r : K} (hr : Price 0 r) :
    Price (p - c 27) (z.fee a r) :=
  let m (k : K) (pk : Price 0 k) : Price (p - c 27) (z.stem.dMass a * k) := by
        simpa only [add_zero] using h.row.price_dMass.mul pk
  ((h.row.price.1.2.1.mono (show p - (c 27:ℝ) ≤ p by price [])).add
    (m _ (gasH_price _))).add (m _ hr)

end

variable [Through] [Book] [Prime] [paint : PaletteOK]
include paint

theorem Good.quiet_zero [FitTheory] (h : z.Good) : z.Quiet p 0 :=
  ⟨Stem.Row.zero h.ready, rfl, Stem.pkt_zero, Stem.dLoad_zero⟩

theorem Path.gas [ElemTheory] {w : K → Blend} (h : Path w) :
    Arc (fun x => gasH (w x).d.beta) := by
  have b := (h.zero.run 0).beta_inv.inv (inv_ne_zero h.zero.ne)
  rw [inv_inv] at b
  exact ((Arc.const _).sub (h.beta.log (b.mono (by norm_num)) (fun _ => h.beta_step))).congr
    fun _ hx => (gasH_eq (h.good _ hx).ne).symm

variable [HighCellarTheory]

theorem Path.transmit [ElemTheory] {w : K → Blend} (h : Path w) {d : K → Aux}
    (g : ∀ x ∈ delta, (w x).Quiet p (d x)) (ad : Arc d) (r : K) :
    Arc (fun x => (w x).stem.dRad (d x)) ∧ Arc (fun x => (w x).fee (d x) r) := by
  have a := (Aux.arc_iff.mp ad).1
  have e := HighCellarTheory.travel le_rfl (fun _ => h.ready) h.stem (fun _ => h.stem_near)
    (fun x hx => (g x hx).row.fits) a (fun x hx => (g x hx).row.price.1)
  have m := e.snd.snd
  exact ⟨e.snd.fst, ((Bud.eye_b.arc a).add (m.mul h.gas)).add (m.mul (.const _))⟩

theorem transmit {w : X → Blend} {d : X → Aux}
    (h : ∀ x ∈ U, (w x).Good) (g : ∀ x ∈ U, (w x).Quiet p (d x))
    (l : LiftsOn w U) (j : Aux.Joint d U) :
    LiftsOn (fun a : X × KS2 => (w a.1).stem.dRad (d a.1) a.2) {a | a.1 ∈ U} ∧
    ∀ {r}, LiftsOn r U → LiftsOn (fun x => (w x).fee (d x) (r x)) U := by
  have dye := joint l (.const 0) h
  have gas : LiftsOn (fun x => gasH (w x).d.beta) U :=
    ((LiftsOn.const _).sub (dye.beta.log (fun x hx => (h x hx).ne))).congr
      fun _ hx => (gasH_eq (h _ hx).ne).symm
  obtain ⟨_, rad, m⟩ := HighCellarTheory.joint (fun x hx =>
    ⟨_, _, (h x hx).ready, (g x hx).row.fits⟩)
    dye.stem j.y (fun x hx => (g x hx).row.price.1)
  exact ⟨rad, fun k => (j.y.b.add (m.mul gas)).add (m.mul k)⟩

/-- If we follow the frozen masses in the retiming, the local
variation already balances the level equation. -/
theorem Path.frozen [Vapor] [VaporLaw] [Ice] [IceLaw]
    [CellarTheory] [SingleTheory] [ArcTheory] [FitTheory]
    {w : K → Blend} (h : Path w) (f : ∀ x ∈ delta, (w x).m = (w x).ice) :
    (w 0).score (sketch w) = 0 := by
  have a : HolAt Vapor.flat (w 0).m := by
    rw [f 0 zero_mem_delta]
    exact holAt_flat (Stay.at_tenth (IceLaw.bound h.zero.admits h.zero.road)).bound
  have b := h.due.add (h.mass.comp a)
  rw [a.difZ_eq_smul] at b
  rw [score, ← f 0 zero_mem_delta]
  refine path_stop b (a := Ice.D) fun x hx => ?_
  rw [add_comm, bill, f x hx]
  exact (IceLaw.balance (h.good _ hx).admits (h.good _ hx).road).symm

variable [SingleTheory] [FitTheory]

omit [HighCellarTheory] in
theorem lifts_ρ {w : X → Blend} (h : ∀ x ∈ U, (w x).Good) (l : LiftsOn w U) :
    LiftsOn (fun a : X × KS2 => (w a.1).stem.ρ a.2) {a | a.1 ∈ U} :=
  let dye := joint l (.const 0) h
  (SingleTheory.moments.joint (fun x hx => (h x hx).plain)
    dye.stem.bud.lam dye.stem.bud.X).fst

omit [HighCellarTheory] in
theorem Good.cost_ρ (h : z.Good) : Price (-c 35) z.stem.ρ :=
  fun n =>
    (SingleTheory.moments.price h.plain (by price []) h.cash.1
      (Bud.eye_X.price h.cash) n).1.mono (by price [])

theorem Path.tick_ρ [CellarTheory] [ArcTheory] {w : K → Blend} (h : Path w)
    {q : ℝ} {t} (hq : 0 < q) (ht : Price q t) :
    Price (-c 35 + 2*q)
      ((w t).stem.ρ - (w 0).stem.ρ - t • (w 0).stem.dRad (sketch w)) := by
  intro n
  have a : Arc (fun x => (w x).stem.ρ n) :=
    (SingleTheory.moments.arc (fun x hx => (h.good x hx).plain)
      (Bud.eye_lam.arc h.stem.1) (Bud.eye_X.arc h.stem.1) n).1
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeffZ_zero,
    coeffZ_one, pow_zero, pow_one, one_smul, ← sub_sub, (h.rad.apply n).difZ,
    Nat.cast_ofNat, Pi.sub_apply, Pi.smul_apply]
    using a.price_sub_sum_range (fun x hx => (h.good x hx).cost_ρ n) hq ht 2

omit [HighCellarTheory] [SingleTheory] in
theorem Path.quietude [CellarTheory] [ArcTheory] {w : K → Blend} (h : Path w)
    (still : ∀ x ∈ delta, w x = w 0) : sketch w = 0 :=
  Aux.ext
    (path_stop h.gradient (fun x hx => show trail w x = trail w 0 by
      rw [trail, trail, still x hx]))
    rfl rfl

end Blend

namespace Lease

open Blend

/-- The conditions on a slot port. -/
structure Seal (sat : Bool) (p : Port) : Prop where
  admits : p.Admits
  edge : mon 257 ≤ 1 - p.c
  active : sat → p.ts ≠ 0

/-- Taper on a virtual slot: either rising, or set to one
(satellite action). -/
def taper : Bool → K → K
  | false, a => K.smoothTransition (a - 1)
  | true, _ => 1

def deck (sat : Bool) (p : Port) (a x : K) : Blend :=
  Blend.mk p (taper sat a) x

def glass [Ice] (sat : Bool) (p : Port) (a : K) : K :=
  Ice.mass p (taper sat a)

/-- Support. -/
def On : Bool → K → Prop
  | false, a => a ≤ 3 ∧ taper false a ≠ 0
  | true, a => a ∈ Set.Icc 2 5

/-- Slot-coordinate increment. -/
abbrev tick : K := leg⁻¹

theorem tick_price : Price (0.94 * Jj) tick :=
  leg_exact.low.inv.mono (by price [])

theorem tick_pos : 0 < tick := inv_pos.mpr leg_pos

theorem tick_le : tick ≤ 1 :=
  (le_abs_self tick).trans (by
    simpa using ((tick_price.high (by price [] : 0 < (0.94 * (Jj:ℝ)))).abs_lt
      (ExactPrice.one (A := K)).low).le)

variable {s : Bool} {p : Port}

section
omit [Loom]

theorem taper_range (s a) : taper s a ∈ Set.Icc 0 1 := by
  cases s
  · exact ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem taper_road (s a) : taper s a ∈ road :=
  ⟨le_trans (by norm_num) (taper_range s a).1,
   le_trans (taper_range s a).2 (by norm_num)⟩

theorem lifts_taper (s) {a : X → K} (l : LiftsOn a U) :
    LiftsOn (fun y => taper s (a y)) U := by
  cases s
  · exact (l.sub (.const _)).smoothTransition
  · exact .const _

theorem lifts_deck (s) {p : X → Port} {a m : X → K}
    (lp : LiftsOn p U) (la : LiftsOn a U) (lm : LiftsOn m U) :
    LiftsOn (fun y => deck s (p y) (a y) (m y)) U :=
  lifts_mk lp (lifts_taper s la) lm

theorem Seal.safe (hp : Seal s p) (a) {x} (hx : Stay x) :
    (deck s p a x).Safe :=
  ⟨⟨hp.admits, hp.edge, taper_range s a, hx.pond_mem⟩, hx⟩

/-- Arc with small steps. -/
structure Dot (q : ℝ) (a : K → K) : Prop where
  arc : Arc a
  step : ∀ u ∈ delta, Price q (a u - a 0)

namespace Dot

variable {q : ℝ} {a b : K → K}

theorem mono (ha : Dot q a) {r : ℝ} (hr : r ≤ q) : Dot r a :=
  ⟨ha.arc, fun u hu => (ha.step u hu).mono hr⟩

theorem const (c) : Dot q (fun _ => c) :=
  ⟨.const _, fun _ _ => by rw [sub_self]; exact .zero⟩

theorem line (a : K) (q : ℝ) : Dot q (fun u => a + u • mon q) :=
  ⟨(Arc.const _).add (.smul .id (.const _)), fun u hu => by
    simpa using (High.price hu).smul (Price.mon q)⟩

theorem add (ha : Dot q a) (hb : Dot q b) : Dot q (fun u => a u + b u) :=
  ⟨ha.arc.add hb.arc, fun u hu => by
    rw [add_sub_add_comm]; exact (ha.step u hu).add (hb.step u hu)⟩

theorem sub (ha : Dot q a) (hb : Dot q b) : Dot q (fun u => a u - b u) :=
  ⟨ha.arc.sub hb.arc, fun u hu => by
    rw [sub_sub_sub_comm]; exact (ha.step u hu).sub (hb.step u hu)⟩

theorem smoothTransition [ElemTheory] (ha : Dot q a) (hq : 0 ≤ q) :
    Arc (fun u => K.smoothTransition (a u)) :=
  ha.arc.smoothTransition (ha.mono hq).step

theorem stay (ha : Dot (c 36) a) (hs : Stay (a 0)) {u} (hu : u ∈ delta) : Stay (a u) :=
  hs.also ((ha.step u hu).high (by price []))

end Dot
end

section
variable [GridLaw]

theorem transition {a b : K} {q : ℝ} (hq : 0 < q) (hp : Price q (a - b)) :
    Price q (K.smoothTransition a - K.smoothTransition b) ∧
    ∃ u : K, ExactPrice 0 u ∧ K.smoothTransition a = K.smoothTransition b * u := by
  obtain ⟨w, hw, e⟩ := GridLaw.relative (a := b) (hp.high hq) hp
  rw [add_sub_cancel] at e
  refine ⟨?_, _, .add .one (hw.high hq), e⟩
  rw [e, mul_add, mul_one, add_sub_cancel_left]
  simpa using (Price.smoothTransition b).mul hw

theorem near (s) {a b : K} {q : ℝ} (hq : 0 < q) (hp : Price q (a - b)) :
    Price q (taper s a - taper s b) ∧
    ∃ u : K, ExactPrice 0 u ∧ taper s a = taper s b * u := by
  cases s
  · rw [taper, taper]
    apply transition hq
    rwa [sub_sub_sub_cancel_right]
  · rw [taper, taper, sub_self]
    exact ⟨.zero, 1, .one, (mul_one _).symm⟩

variable [ElemTheory]

theorem Dot.point (s) {a : K → K} {q : ℝ} (ha : Dot q a) (hq : 0 < q) :
    Dot q (fun u => taper s (a u)) := by
  refine ⟨?_, fun u hu => (near s hq (ha.step u hu)).1⟩
  cases s
  · exact (ha.sub (.const _)).smoothTransition hq.le
  · exact .const _

end

omit [Loom] in
private theorem assemble {t x} (ht : Dot (c 36) t) (hx : Dot (c 36) x)
    (g : ∀ u ∈ delta, (Blend.mk p (t u) (x u)).Good)
    (f : ∀ u ∈ delta, ∃ r, ExactPrice 0 r ∧ t u = t 0 * r) :
    Path (fun u => Blend.mk p (t u) (x u)) :=
  ⟨g, fun _ _ => rfl, ht.arc.pair hx.arc, fun u hu => ⟨ht.step u hu, hx.step u hu⟩, f⟩

theorem Seal.path [GridLaw] [ElemTheory] (hp : Seal s p) {a x : K → K}
    (ha : Dot (c 38) a) (hx : Dot (c 36) x) (xs : Stay (x 0)) :
    Path (fun u => deck s p (a u) (x u)) := by
  have d : Dot (c 36) (fun u => taper s (a u)) := (ha.point s (by price [])).mono (by price [])
  exact assemble d hx (fun _ hu => (hp.safe _ (hx.stay xs hu)).toGood)
    (fun u hu => (near s (by price []) (ha.step u hu)).2)

section
variable [Palette] [Vapor] [Ice] [frigid : IceLaw]
include frigid

theorem Seal.cold (hp : Seal s p) (a) : Stay (glass s p a) :=
  Stay.at_tenth (IceLaw.bound hp.admits (taper_road s a))

theorem lifts_glass {p : X → Port} {a : X → K}
    (hp : ∀ y ∈ U, Seal s (p y)) (lp : LiftsOn p U) (la : LiftsOn a U) :
    LiftsOn (fun y => glass s (p y) (a y)) U :=
  IceLaw.lifts.comp (lp.pair (lifts_taper s la))
    (fun y hy => ⟨(hp y hy).admits, taper_road s _⟩)

variable [GridLaw] [ElemTheory]

namespace Seal

variable (hp : Seal s p)
include hp

theorem chilled {a : K → K} (ha : Dot (c 34) a) :
    Arc (fun u => glass s p (a u)) :=
  let h := ha.point s (by price [])
  (IceLaw.arc hp.admits h.arc (fun _ _ => taper_road s _) h.step).1

variable [ArcTheory]

theorem cold_dot {a : K → K} (ha : Dot (c 38) a) :
    Dot (c 36) (fun u => glass s p (a u)) := by
  refine ⟨hp.chilled (ha.mono (by price [])), fun u hu => ?_⟩
  let n := mon (c 34)
  let v := (a u - a 0) * n⁻¹
  have vp : Price (c 36) v :=
    ((ha.step u hu).mul (ExactPrice.mon _).low.inv).mono (by price [])
  have e : a 0 + v • n = a u := by
    rw [smul_eq_mul, show v * n = _ from
      inv_mul_cancel_right₀ (mon_pos _).ne' (a u - a 0), add_sub_cancel]
  have g (b) : Price 0 (glass s p b) :=
    let h := (hp.cold b).pond_mem
    (show Price 0 (1.2:K) from by zprice []).of_le (le_trans (by norm_num) h.1) h.2
  rw [← e]
  simpa only [zero_smul, add_zero, zero_add] using
    (hp.chilled (.line (a 0) _)).price_sub (fun _ _ => g _)
      (vp.high (by price [])) zero_mem_delta
      (show Price (c 36) (v - 0) by simpa only [sub_zero])

end Seal
end

/-! ## Ordinary slot: retiming -/

section

variable [Ice]

/-- Traveling with fixed mass error. -/
def roll (p : Port) (a x u : K) : Blend :=
  let b := a + u • nib
  deck false p b (glass false p b + (x - glass false p a))

omit [Loom] in
theorem roll_zero (p a x) : roll p a x 0 = deck false p a x := by
  unfold roll
  simp

variable [Palette] [Vapor] [frigid : IceLaw]

def retime (p : Port) (a x : K) : Aux := nib⁻¹ • sketch (roll p a x)

namespace Seal

variable [GridLaw] [ElemTheory] [ArcTheory]
variable (hp : Seal false p) {x : K}
include frigid hp

theorem motion (a) (hx : Stay x) : Path (roll p a x) := by
  have l := Dot.line a (c 38)
  apply hp.path l ((hp.cold_dot l).add (.const _))
  simpa

theorem cross {a y : K → K} (ha : Dot (c 38) a) (hy : Dot (c 36) y)
    (ys : Stay (y 0)) {u} (hu : u ∈ delta) :
    Path (fun v => roll p (a v) (y v) u) := by
  have l := ha.add (.const (u • nib))
  apply hp.path l ((hp.cold_dot l).add (hy.sub (hp.cold_dot ha)))
  exact ((hp.motion (a 0) ys).safe (by rw [roll_zero]; exact ys) hu).stay

variable [Through] [Book] [Prime] [paint : PaletteOK] [CellarTheory] [FitTheory]
include paint

theorem retime_arc {a y : K → K} (ha : Dot (c 38) a) (hy : Dot (c 36) y)
    (ys : Stay (y 0)) :
    Arc (fun v => retime p (a v) (y v)) :=
  (Arc.const _).gsmul (Path.sketch_arc (fun _ hv => hp.motion _ (hy.stay ys hv))
    (fun _ => hp.cross ha hy ys))

omit hp in
theorem retime_joint {p : X → Port} {a y : X → K}
    (hp : ∀ v ∈ U, Seal false (p v)) (ys : ∀ v ∈ U, Stay (y v))
    (lp : LiftsOn p U) (la : LiftsOn a U) (ly : LiftsOn y U) :
    Aux.Joint (fun v => retime (p v) (a v) (y v)) U :=
  (Path.sketch_joint (fun v hv => (hp v hv).motion (a v) (ys v hv))
    fun u _ =>
      let l := la.add (.const (u • nib))
      lifts_deck _ lp l ((lifts_glass hp lp l).add (ly.sub (lifts_glass hp lp la)))).smul
        (.const _)

theorem retime_lam (a) (hx : Stay x) : (retime p a x).y.lam = 0 := by
  simp [retime, (hp.motion a hx).lam]

theorem retime_stop {a} (hx : Stay x) (off : ¬ On false a) : retime p a x = 0 := by
  suffices ∀ u ∈ delta, taper false (a + u • nib) = taper false a by
    have f : sketch (roll p a x) = 0 :=
      (hp.motion a hx).quietude fun u hu => by
        simp only [roll, glass, deck, zero_smul, add_zero, this u hu]
    rw [retime, f, smul_zero]
  intro u hu
  have n := nib_step hu
  by_cases h : a ≤ 3
  · have z : taper false a = 0 := by_contra fun g => off ⟨h, g⟩
    obtain ⟨_, _, e⟩ := (near false (by price [] : (0:ℝ) < c 38)
      (a := a+u • nib) (b := a) (by rwa [add_sub_cancel_left])).2
    rw [e, z, zero_mul]
  have m : |u • nib| < 1 := by
    simpa using (n.high (by price [])).abs_lt (ExactPrice.one (A := K)).low
  rw [abs_lt] at m
  exact (K.smoothTransition.one_of_one_le (by linarith only [h, m.1])).trans
    (K.smoothTransition.one_of_one_le (by linarith only [h])).symm

variable [HighCellarTheory] [SingleTheory]

theorem retime_quiet [PressTheory] (a) (hx : Stay x) :
    (deck false p a x).Quiet (-c 39) (retime p a x) := by
  rw [← roll_zero]
  exact ((hp.motion a hx).quiet.smul (ExactPrice.mon _).low.inv).mono (by price [])

theorem retime_score [VaporLaw] (a) :
    let x := glass false p a
    (deck false p a x).score (retime p a x) = 0 := by
  intro x
  rw [← roll_zero]
  have h := hp.motion a (hp.cold a)
  rw [retime, h.quiet.score_smul, h.frozen, mul_zero]
  intro u _
  exact show glass false p _ + (x-x) = _ by rw [sub_self, add_zero]; rfl

theorem retime_gap (a) :
    let x := glass false p a
    Price (0.8 * Jj)
      ((deck false p a x).stem.dRad (retime p a x) -
        leg • (lit p (taper false (a+tick)) 0 - lit p (taper false a) 0)) := by
  intro x
  let v := tick * nib⁻¹
  have vp : Price (0.93 * Jj) v :=
    (tick_price.mul (ExactPrice.mon _).low.inv).mono (by price [])
  have h := hp.motion a (hp.cold a)
  have start : (roll p a x 0).stem.ρ = lit p (taper false a) 0 := by
    rw [roll_zero]; rfl
  have dest : (roll p a x v).stem.ρ = lit p (taper false (a+tick)) 0 := by
    dsimp only [roll, v, x]
    rw [smul_eq_mul, inv_mul_cancel_right₀ nib_ne, sub_self, add_zero]
    rfl
  have g := leg_exact.price.smul (h.tick_ρ (by price []) vp)
  have prod : leg * v = nib⁻¹ := mul_inv_cancel_left₀ leg_pos.ne' _
  rw [dest, start, smul_sub, ← mul_smul, prod] at g
  rw [← roll_zero, retime, h.quiet.row.dRad_smul]
  exact g.sub_symm.mono (by price [])

end Seal
end

/-! ## Satellite slot: frozen rebalancing -/

abbrev perch (p : Port) (x : K) := deck true p 0 x

abbrev peak [Ice] (p : Port) := glass true p 0

section

def token : Aux := { (0 : Aux) with y.lam := 1 }

theorem joint_token : Aux.Joint (fun _ => token) U :=
  ⟨⟨.const _, .const _, .const _, .const _, .const _, .const _⟩,
    .const _, .const _⟩

variable [Palette] [Through]

def spark (p : Port) (x : K) : Aux := (perch p x).pivot token 0

namespace Seal

variable (hp : Seal true p) {x : K}
variable [Book] [Prime] [paint : PaletteOK]
include hp paint

theorem tilt (hx : Stay x) : (perch p x).s ≠ 0 := by
  obtain ⟨a, ha, _, _, e⟩ := (hp.safe 0 hx).ratio
  rw [perch, e]
  exact mul_ne_zero one_ne_zero ha.ne'

variable [CellarTheory]

theorem cue (hx : Stay x) : (perch p x).Cue token 0 := by
  have h := (hp.safe 0 hx).toGood
  have hz := (h.sky.cash.zero (p := 0)).1
  exact {
    good := h
    fits := ⟨fun _ => ⟨(h.run 0).sat.mpr (hp.active rfl), h.ready.full⟩, hz.W, hz.X⟩
    price := ⟨⟨Price.one.mono (by price []), .zero, .zero, .zero, .zero, .zero⟩, .zero, .zero⟩
    tilt := ⟨Bud.Tilt.of_X Sheaf.Tilt.zero (by simp [Bud.turn, Bud.act, token])
      (fun _ => rfl), fun _ => .zero, fun _ => .zero⟩
    stress := .zero
    w := rfl
    level := rfl
    nu := rfl
    geo := rfl
    phase := rfl
  }

variable [PressTheory]

omit hp in
theorem spark_joint {p : X → Port} {y : X → K}
    (hp : ∀ v ∈ U, Seal true (p v)) (ys : ∀ v ∈ U, Stay (y v))
    (lp : LiftsOn p U) (ly : LiftsOn y U) :
    Aux.Joint (fun v => spark (p v) (y v)) U :=
  Cue.pivot_joint (fun v hv => (hp v hv).cue (ys v hv))
    (lifts_deck true lp (.const _) ly) joint_token (.const _)
    (fun v hv => (hp v hv).tilt (ys v hv))

variable [ArcTheory] [FitTheory] [HighCellarTheory]

theorem spark_ok (hx : Stay x) :
    (perch p x).Quiet (-c 39) (spark p x) ∧ (spark p x).y.lam = 1 :=
  let r := (hp.cue hx).reply (hp.tilt hx)
  ⟨⟨r.row, r.W, r.pkt, r.dLoad⟩, r.lam⟩

end Seal
end

section

variable [Palette] [Ice] [Vapor]

/-- Perch at frozen mass. -/
abbrev mast (p : Port) := perch p (peak p)

/-- Slope of scalar mismatch there. -/
def spring (p : Port) : K := (mast p).score (mast p).mover

variable [Through]

/-- Mass correction chosen on the frozen slot. -/
def bias (p : Port) : K := - (mast p).score (spark p (peak p)) / spring p

/-- Corrected unit satellite response. -/
def flash (p : Port) (x : K) : Aux := spark p x + bias p • (perch p x).mover

/-- Its radiation on ice. -/
def burst (p : Port) : KS2 → K := (mast p).stem.dRad (flash p (peak p))

namespace Seal

variable [Book] [Prime] [paint : PaletteOK] [IceLaw] [ArcTheory] [FitTheory]
  [CellarTheory] [HighCellarTheory] [SingleTheory]
variable (hp : Seal true p)
include hp paint

theorem exact_spring : ExactPrice 0 (spring p) := by
  have g : (mast p).Safe := hp.safe 0 (hp.cold _)
  rw [spring, score, fee, g.pay, g.unit, one_mul, add_comm]
  exact IceLaw.slope g.admits g.road g.stay.bound

variable [PressTheory] [VaporAD]

theorem bias_price : Price (-c 40) (bias p) :=
  let x := hp.cold 0
  (((hp.spark_ok x).1.fee_price (Vapor.tariff_price x)).neg.div hp.exact_spring.low).mono
    (by price [])

variable {x : K}

theorem either (hx : Stay x) :
    (perch p x).Quiet (-c 41) (spark p x) ∧
    (perch p x).Quiet (-c 41) (bias p • (perch p x).mover) :=
  ⟨(hp.spark_ok hx).1.mono (by price []),
   ((hp.safe 0 hx).quiet.smul hp.bias_price).mono (by price [])⟩

theorem flash_quiet (hx : Stay x) : (perch p x).Quiet (-c 41) (flash p x) :=
  (hp.either hx).1.add (hp.either hx).2

omit [IceLaw] [SingleTheory] [VaporAD] in
theorem flash_lam (hx : Stay x) : (flash p x).y.lam = 1 := by
  have e : (perch p x).mover.y.lam = 0 := (hp.safe 0 hx).lam
  simp [flash, e, (hp.spark_ok hx).2]

theorem paid : (mast p).score (flash p (peak p)) = 0 := by
  have g : (mast p).Safe := hp.safe 0 (hp.cold _)
  obtain ⟨a, b⟩ := hp.either (x := peak p) g.stay
  rw [flash]
  have e := a.score_add b
  rw [← show mast p = perch p (peak p) from rfl, g.quiet.score_smul] at e
  exact e.trans (by rw [bias, ← spring, div_mul_cancel₀ _ hp.exact_spring.ne_zero,
    add_neg_cancel])

omit [IceLaw] [SingleTheory] [VaporAD] [HighCellarTheory] in
theorem flash_arc [GridLaw] [ElemTheory] {y : K → K} (hy : Dot (c 36) y)
    (ys : Stay (y 0)) :
    Arc (fun v => flash p (y v)) := by
  have h := hp.path (.const 0) hy ys
  have q v hv := hp.cue (hy.stay ys (u := v) hv)
  exact (h.pivot_arc (.const token) (.const 0)
    (fun v hv => (q v hv).fits) (fun v hv => (q v hv).price)).gadd
    ((Arc.const _).gsmul (h.mover_arc ys))

omit hp

variable {p : X → Port} (port : ∀ v ∈ U, Seal true (p v)) (lp : LiftsOn p U)
include port lp

theorem lifts_bias : LiftsOn (fun v => bias (p v)) U := by
  have c v hv := (port v hv).cold 0
  have g v hv := (port v hv).safe 0 (c v hv)
  have lx := lifts_glass port lp (.const 0)
  have lw := lifts_deck true lp (.const 0) lx
  have f := Vapor.lifts_tariff lx c
  have la := spark_joint port c lp lx
  have lb := mover_joint g lw
  have n := (transmit (fun v hv => (g v hv).toGood)
    (fun v hv => ((port v hv).spark_ok (c v hv)).1) lw la).2 f
  have d := (transmit (fun v hv => (g v hv).toGood)
    (fun v hv => (g v hv).quiet) lw lb).2 f
  exact n.neg.div d (fun v hv => (port v hv).exact_spring.ne_zero)

theorem flash_joint {y : X → K} (ys : ∀ v ∈ U, Stay (y v)) (ly : LiftsOn y U) :
    Aux.Joint (fun v => flash (p v) (y v)) U :=
  (spark_joint port ys lp ly).add
    ((mover_joint (fun v hv => (port v hv).safe 0 (ys v hv))
      (lifts_deck true lp (.const 0) ly)).smul (lifts_bias port lp))

theorem lifts_burst :
    LiftsOn (fun a : X × KS2 => burst (p a.1) a.2) {a | a.1 ∈ U} :=
  let c v hv := (port v hv).cold 0
  let lx := lifts_glass port lp (.const 0)
  (transmit (fun v hv => ((port v hv).safe 0 (c v hv)).toGood)
    (fun v hv => (port v hv).flash_quiet (c v hv))
    (lifts_deck true lp (.const 0) lx) (flash_joint port lp c lx)).1

end Seal
end

/-- Satellite ramp. -/
def ramp (a : K) := K.smoothTransition (a - 3)

def bump (a : K) : K := leg * (ramp (a + tick) - ramp a)

omit [Loom] in
theorem lifts_ramp : Lifts ramp :=
  (LiftsOn.id.sub (.const _)).smoothTransition

theorem lifts_bump : Lifts bump :=
  (LiftsOn.const _).mul ((lifts_ramp.comp (LiftsOn.id.add (.const _))
    (Set.mapsTo_univ ..)).sub lifts_ramp)

theorem Dot.arc_bump [ElemTheory] {a : K → K} (ha : Dot (c 38) a) :
    Arc (fun u => bump (a u)) :=
  (Arc.const _).mul
    ((((ha.add (.const tick)).sub (.const _)).smoothTransition (by price [])).sub
      ((ha.sub (.const _)).smoothTransition (by price [])))

theorem bump_nonneg (a) : 0 ≤ bump a :=
  mul_nonneg leg_pos.le (sub_nonneg.mpr
    (K.smoothTransition.monotone (by linarith only [tick_pos])))

theorem bump_price [GridLaw] (a) : Price 0 (bump a) := by
  have k : Price (-(-Jj + c 65 + c 62)) (ramp (a + tick) - ramp a) :=
    (transition (by price []) (by
      rw [sub_sub_sub_cancel_right, add_sub_cancel_left]
      exact leg_exact.low.inv)).1
  simpa only [bump, add_neg_cancel] using leg_exact.price.mul k

end Lease

open Angle

theorem joint_patch {P : X → Prop} (h : Patch U P) {a : X → Aux}
    (j : Aux.Joint a {x ∈ U | P x}) (k : Aux.Joint a {x ∈ U | ¬ P x}) :
    Aux.Joint a U where
  y := {
    lam := h.glue j.y.lam k.y.lam
    b := h.glue j.y.b k.y.b
    w := h.glue j.y.w k.y.w
    nu := h.glue j.y.nu k.y.nu
    W := (h.comp LiftsOn.id.fst (fun _ hx => hx)).glue j.y.W k.y.W
    X := (h.comp LiftsOn.id.fst (fun _ hx => hx.1)).glue
      (j.y.X.mono (fun _ hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩))
      (k.y.X.mono (fun _ hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩))
  }
  geo := h.glue j.geo k.geo
  phase := h.glue j.phase k.phase

omit [Request] [Design] [Block] [Loom] in
theorem patch_cases {Y S : Type} [Reps Y S] {f : X → Y} {b : X → Bool}
    (h : Patch U (fun x => b x = true))
    (j : ∀ (V : Set X) (_ : V ⊆ U) (c : Bool), (∀ x ∈ V, b x = c) → LiftsOn f V) :
    LiftsOn f U :=
  h.glue
    (j _ (fun _ hx => hx.1) true (fun _ hx => hx.2))
    (j _ (fun _ hx => hx.1) false (fun _ hx => Bool.eq_false_iff.mpr hx.2))

theorem joint_cases {a : X → Aux} {b : X → Bool}
    (h : Patch U (fun x => b x = true))
    (j : ∀ (V : Set X) (_ : V ⊆ U) (c : Bool), (∀ x ∈ V, b x = c) → Aux.Joint a V) :
    Aux.Joint a U :=
  joint_patch h
    (j _ (fun _ hx => hx.1) true (fun _ hx => hx.2))
    (j _ (fun _ hx => hx.1) false (fun _ hx => Bool.eq_false_iff.mpr hx.2))

namespace Lease

open Blend

/-! ## Slot prescriptions -/

theorem bump_stop {a} (off : ¬ On true a) : bump a = 0 := by
  have e : ramp (a + tick) = ramp a := by
    unfold ramp
    rcases lt_or_ge a 2 with h|h
    · rw [K.smoothTransition.zero_of_nonpos (by linarith only [h, tick_le]),
        K.smoothTransition.zero_of_nonpos (by linarith only [h])]
    have l : 5 < a := lt_of_not_ge (fun g => off ⟨h, g⟩)
    rw [K.smoothTransition.one_of_one_le (by linarith only [l, tick_pos]),
        K.smoothTransition.one_of_one_le (by linarith only [l])]
  rw [bump, e, sub_self, mul_zero]

variable [Palette] [Through] [Ice] [Vapor]

/-- Local direction on the virtual slot. -/
def ship : Bool → Port → K → K → Aux
  | false, p, a, x => retime p a x
  | true, p, a, x => bump a • flash p x

/-- Predicted radiation primitive. -/
def rail : Bool → Port → K → KS2 → K
  | false, p, a => lit p (taper false a) 0
  | true, p, a => ramp a • burst p

def rate (s : Bool) (p : Port) (a : K) : KS2 → K := leg • (rail s p (a + tick) - rail s p a)

/-- Validity of the prescription on a slot.
Work in any blend z, as long as it agrees with the virtual slot
on our support (and there its mass is close to frozen). -/
structure Valid (s : Bool) (p : Port) (a : K) (z : Blend) : Prop where
  quiet : z.Quiet (-c 42) (ship s p a z.m)
  stop : ¬ On s a → ship s p a z.m = 0
  lam : (ship s p a z.m).y.lam = if s then bump a else 0
  score : Price (0.02 * Jj) (z.score (ship s p a z.m))
  gap : Price (0.02 * Jj) (z.stem.dRad (ship s p a z.m) - rate s p a)

/-- All the slot tools for the angular planning and deployment. -/
structure Recipes : Prop where
  flash {p} : Seal true p →
    (mast p).Quiet (-c 41) (flash p (peak p)) ∧ (flash p (peak p)).y.lam = 1
  valid {s p z} (a) : Seal s p → Safe z →
    (On s a → z = deck s p a z.m ∧ Price (0.03 * Jj) (z.m - glass s p a)) →
    Valid s p a z
  arc {s p a y} : Seal s p → Dot (c 38) a → Dot (c 36) y → Stay (y 0) →
    Arc (fun v => ship s p (a v) (y v))
  joint {X R : Type} [Reps X R] {U : Set X} {s : X → Bool} {p a y} :
    (∀ v ∈ U, Seal (s v) (p v)) → Patch U (fun v => s v = true) →
    LiftsOn p U → LiftsOn a U → LiftsOn y U →
    (∀ v ∈ U, Stay (y v)) →
    Aux.Joint (fun v => ship (s v) (p v) (a v) (y v)) U
  lifts {X R : Type} [Reps X R] {U : Set X} {s : X → Bool} {p a n} :
    (∀ v ∈ U, Seal (s v) (p v)) → Patch U (fun v => s v = true) →
    LiftsOn p U → LiftsOn a U → LiftsOn n U →
    LiftsOn (fun v => rail (s v) (p v) (a v) (n v)) U

/-! ### Verification -/

structure Plan (s : Bool) (p : Port) : Prop where
  quiet (a) {x} : Stay x → (deck s p a x).Quiet (-c 42) (ship s p a x)
  stop (a) {x} : Stay x → ¬ On s a → ship s p a x = 0
  lam (a) {x} : Stay x → (ship s p a x).y.lam = if s then bump a else 0
  score (a) :
    let x := glass s p a
    (deck s p a x).score (ship s p a x) = 0
  gap (a) :
    let x := glass s p a
    Price (0.8 * Jj) ((deck s p a x).stem.dRad (ship s p a x) - rate s p a)
  arc {a y} : Dot (c 38) a → Dot (c 36) y → Stay (y 0) →
    Arc (fun v => ship s p (a v) (y v))

variable [Book] [Prime] [paint : PaletteOK] [IceLaw] [ArcTheory] [GridLaw] [ElemTheory]
  [HighCellarTheory] [VaporAD]
variable {s : Bool} {p : Port}
include paint

private theorem compare (hp : Seal s p) (plan : Plan s p)
    (a x) (hx : Price (0.03 * Jj) (x - glass s p a)) :
    let z := deck s p a x
    let d := ship s p a x
    Price (0.02 * Jj) (z.score d) ∧
    Price (0.02 * Jj) (z.stem.dRad d - rate s p a) := by
  let y (u : K) := glass s p a + u • mon (c 36)
  have dy : Dot (c 36) y := .line _ _
  have e : y 0 = glass s p a := by simp [y]
  have ys : Stay (y 0) := e.symm ▸ hp.cold a
  let t := (x - glass s p a) * (mon (c 36))⁻¹
  have ty : y t = x := by
    dsimp only [y, t]
    rw [smul_eq_mul, inv_mul_cancel_right₀ (mon_pos _).ne', add_sub_cancel]
  have pt : Price (0.025 * Jj) t :=
    (hx.mul (ExactPrice.mon _).low.inv).mono (by price [])
  have td := pt.high (by price [] : (0:ℝ) < _)
  rw [← sub_zero t] at pt
  have path := hp.path (.const a) dy ys
  have q u hu := plan.quiet a (dy.stay ys (u := u) hu)
  obtain ⟨r, f⟩ := path.transmit q (plan.arc (.const a) dy ys) (Vapor.tariff (glass s p a))
  constructor
  · have m := f.price_sub (fun u hu => (q u hu).fee_price (Vapor.tariff_price (hp.cold a)))
      td zero_mem_delta pt
    have z := plan.score a
    change (deck s p a (glass s p a)).fee _ (Vapor.tariff (glass s p a)) = 0 at z
    rw [ty, e, z, sub_zero] at m
    exact m.mono (by price [])
  · have k : Price (0.02 * Jj)
        ((deck s p a x).stem.dRad (ship s p a x) -
          (deck s p a (glass s p a)).stem.dRad (ship s p a (glass s p a))) := by
      intro n
      have m := (show Arc (fun u => (deck s p a (y u)).stem.dRad (ship s p a (y u)) n)
        from r n).price_sub (fun u hu => (q u hu).row.price_dRad n) td zero_mem_delta pt
      rw [ty, e] at m
      exact m.mono (by price [])
    exact k.sub_trans ((plan.gap a).mono (by price []))

variable [FitTheory]

private theorem verify (hp : Seal s p) (plan : Plan s p)
    {z : Blend} {a} (hz : Safe z)
    (agree : On s a → z = deck s p a z.m ∧ Price (0.03 * Jj) (z.m - glass s p a)) :
    Valid s p a z := by
  by_cases on : On s a
  · obtain ⟨e, c⟩ := agree on
    rw [e]
    obtain ⟨cost, gap⟩ := compare hp plan _ _ c
    exact ⟨plan.quiet a hz.stay, plan.stop a hz.stay, plan.lam a hz.stay, cost, gap⟩
  · have gap := plan.gap a
    dsimp only at gap
    rw [plan.stop a (hp.cold a) on, Stem.dRad_zero] at gap
    refine ⟨?_, plan.stop a hz.stay, plan.lam a hz.stay, ?_, ?_⟩ <;>
      rw [plan.stop a hz.stay on]
    · exact hz.quiet_zero
    · rw [score_zero]; exact .zero
    · rw [Stem.dRad_zero]; exact gap.mono (by price [])

variable [CellarTheory] [SingleTheory] [PressTheory]

private theorem plan [VaporLaw] (hp : Seal s p) : Plan s p := by
  cases s
  · exact {
      quiet := fun a _ hx => (hp.retime_quiet a hx).mono (by price [])
      lam := fun a => hp.retime_lam a
      stop := fun _ => hp.retime_stop
      arc := hp.retime_arc
      score := fun a => by
        dsimp only
        rw [ship]
        exact hp.retime_score a
      gap := fun a => by
        dsimp only
        rw [ship, rate, rail, rail]
        exact hp.retime_gap a
    }
  · have hx := hp.cold 0
    have q : (mast p).Quiet _ (flash p (peak p)) := hp.flash_quiet hx
    have d (a) : deck true p a (peak p) = mast p := rfl
    have i (a) : glass true p a = peak p := rfl
    refine {
      quiet := fun a _ g => ((hp.flash_quiet g).smul (bump_price a)).mono (by price [])
      lam := fun a x g => by simp [ship, hp.flash_lam g]
      stop := fun a x _ off => by rw [ship, bump_stop off, zero_smul]
      arc := fun ha hy ys => ha.arc_bump.gsmul (hp.flash_arc hy ys)
      score := fun a => by
        dsimp only
        rw [ship, i, d, q.score_smul, hp.paid, mul_zero]
      gap := fun a => ?_
    }
    dsimp only
    rw [ship, i, d, q.row.dRad_smul, rate, rail, rail, ← sub_smul, ← mul_smul]
    rw [burst, bump, sub_self]
    exact .zero

theorem recipes [VaporLaw] : Recipes where
  flash hp := ⟨hp.flash_quiet (hp.cold 0), hp.flash_lam (hp.cold 0)⟩
  valid _ hp := verify hp (plan hp)
  arc hp := (plan hp).arc
  joint := by
    intro X R inst U s p a y hp patch lp la ly ys
    refine joint_cases patch (fun V sub c e => ?_)
    have h (v) (hv : v ∈ V) : Seal c (p v) := e v hv ▸ hp v (sub hv)
    have st v hv := ys v (sub hv)
    have j : Aux.Joint (fun v => ship c (p v) (a v) (y v)) V := by
      cases c
      · exact Seal.retime_joint h st (lp.mono sub) (la.mono sub) (ly.mono sub)
      · exact (Seal.flash_joint h (lp.mono sub) st (ly.mono sub)).smul
          (lifts_bump.comp (la.mono sub) (Set.mapsTo_univ ..))
    exact j.congr (fun v hv => by rw [e v hv])
  lifts := by
    intro X R inst U s p a n hp patch lp la ln
    refine patch_cases patch (fun V sub c e => ?_)
    have h (v) (hv : v ∈ V) : Seal c (p v) := e v hv ▸ hp v (sub hv)
    have rp := lp.mono sub
    have ra := la.mono sub
    have rn := LiftsOn.id.pair (ln.mono sub)
    have l : LiftsOn (fun v => rail c (p v) (a v) (n v)) V := by
      cases c
      · exact (lifts_ρ
          (fun v hv => ((h v hv).safe (a v) ((h v hv).cold (a v))).toGood)
          (lifts_deck false rp ra (lifts_glass h rp ra))).comp rn (fun _ hv => hv)
      · have z := (Seal.lifts_burst h rp).comp rn (fun _ hv => hv)
        simpa only [rail, Pi.smul_apply] using (lifts_ramp.comp ra (Set.mapsTo_univ ..)).smul z
    exact l.congr (fun v hv => by rw [e v hv])

end Lease

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
