module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Exit.Issue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.ExitMask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.BandExitTint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Inflation and gate deletion

ADS `dann`, F.D9–11, last payment. Here: the argument internal to
the corridor. We separate out the calculations independent of engine
calibration and higher-level geometry. See `Issue` for definitions
of the corridor and the input and output criteria themselves.

* Schwarz price bound: `Pump.deletion`.
* `Stock` of waveform pieces, inflation to a deformed record (`bare`).
* Speaker payment assignment (`assessment`) for one omitted part.
* `Monitor`: operation of a gate with these payments on the forecast,
  and on the two records.
* `Stock.viewed_bare`: the deformation at any deletion passes its gate!
* `Reel.porch`: recovery for porch exit.

We use an auxiliary parameter per vertex class of a payment. A
single fresh vertex carries one parameter; the expensive remainder
carries their product. If deleting **any** of several vertices
annihilates an observable exactly, then the price on the inflated
polydisc yields a much better price at the true point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Exit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped RealArith

open ZoomCalc

section
variable [Zoom] {ι : Type}

/-! ## Product Schwarz estimate -/

namespace Pump

def domain (ι : Type) : Set (ι → K) :=
  {t | ∀ i, t i ∈ delta}

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : (ι → K) → A} {p r : ℝ}

/-- A function on the parameter polydisc gains price on shrinkage for
*each* parameter whose deletion suffices to make it vanish. -/
theorem deletion [ArcTheory] (h : Hol f (domain ι))
    (hp : ∀ t ∈ domain ι, Price p (f t))
    {s : Finset ι} (zero : ∀ i ∈ s, ∀ t ∈ domain ι, t i = 0 → f t = 0)
    {t : ι → K} (ht : t ∈ domain ι) (hr : ∀ i ∈ s, Price r (t i)) :
    Price (p + s.card * r) (f t) := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simpa using hp t ht
  | @insert i s hi ih =>
    let g (u : K) := Function.update t i u
    have d : Set.MapsTo g delta (domain ι) := by
      intro u hu j
      by_cases k : j = i
      · simpa [g, k]
      · simpa [g, k] using ht j
    have a : Arc g := by
      intro j
      by_cases k : j = i
      · simpa [g, k] using Arc.id
      · simpa [g, k] using Arc.const (t j)
    have b (u : K) (hu : u ∈ delta) : Price (p + s.card * r) (f (g u)) := by
      apply ih (fun j hj => zero j (Finset.mem_insert_of_mem hj)) (d hu)
      intro j hj
      have jne : j ≠ i := by rintro rfl; contradiction
      simpa [g, jne] using hr j (Finset.mem_insert_of_mem hj)
    have c : i ∈ insert i s := Finset.mem_insert_self ..
    have z := zero i c _ (d zero_mem_delta) (by simp [g])
    have e : g (t i) = t := Function.update_eq_self ..
    simpa only [z, e, sub_zero, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, ←add_assoc] using
      (h a d).price_sub b (ht i) zero_mem_delta (show Price r _ by simpa using hr i c)

def point (ι : Type) (r : ℝ) : ι → K := fun _ => mon r

theorem point_mem (ι : Type) (hr : 0 < r) : point ι r ∈ domain ι :=
  fun _ => mem_delta.mpr ((Price.mon _).high hr)

section
variable [ArcTheory] [Fintype ι] (h : Hol f (domain ι))
    (hp : ∀ t ∈ domain ι, Price p (f t)) (hr : 0 < r)
include h hp hr

theorem deletion_all (z : ∀ i t, t ∈ domain ι → t i = 0 → f t = 0) :
    Price (p + Fintype.card ι * r) (f (point ι r)) :=
  deletion h hp (s := Finset.univ) (fun i _ => z i) (point_mem ι hr) (fun _ _ => .mon _)

theorem deletion_exception (j : ι)
    (z : ∀ i, i ≠ j → ∀ t ∈ domain ι, t i = 0 → f t = 0) :
    Price (p + (Fintype.card ι - 1 : ℝ) * r) (f (point ι r)) := by
  classical
  let : Nonempty ι := ⟨j⟩
  have k : ((Finset.univ.erase j).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [←k]
  exact deletion h hp (fun i hi => z i (Finset.mem_erase.mp hi).1)
    (point_mem ι hr) (fun _ _ => .mon _)

end

/-! ## Changes in amplitudes -/

variable {t : ι → K} {i : ι}

/-- Inflated parameter at one vertex. -/
def leaf (r : ℝ) (t : ι → K) (i : ι) : K := mon (-r) * t i

theorem leaf_point (i : ι) : leaf r (point ι r) i = 1 := by
  simp [leaf, point, ←mon_add]

theorem leaf_delete (r : ℝ) (ht : t i = 0) : leaf r t i = 0 := by
  simp [leaf, ht]

theorem leaf_arc {g : K → ι → K} (hg : Arc g) (i : ι) :
    Arc (fun s => leaf r (g s) i) :=
  (Arc.const _).mul (hg i)

theorem leaf_price (ht : t ∈ domain ι) (i : ι) :
    Price (-r) (leaf r t i) := by
  simpa [leaf] using (Price.mon (-r)).mul (mem_delta.mp (ht i)).price

theorem leaf_sub_one_price (hr : 0 < r) (ht : t ∈ domain ι) (i : ι) :
    Price (-r) (leaf r t i - 1) :=
  (leaf_price ht i).sub (Price.one.mono (neg_nonpos.mpr hr.le))

variable [Fintype ι]

/-- Inflated parameter product for the pricey term. -/
def crown (r : ℝ) (t : ι → K) : K := ∏ i, leaf r t i

theorem crown_point : crown r (point ι r) = 1 := by
  simp [crown, leaf_point]

theorem crown_delete (r : ℝ) (ht : t i = 0) : crown r t = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (leaf_delete r ht)

theorem crown_arc {g : K → ι → K} (hg : Arc g) :
    Arc (fun s => crown r (g s)) := by
  classical
  suffices ∀ l : Finset ι, Arc (fun s => ∏ i ∈ l, leaf r (g s) i) from this _
  intro l
  induction l using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Arc.const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (leaf_arc hg i).mul ih

theorem crown_sub_one_price (hr : 0 < r) (ht : t ∈ domain ι) :
    Price (-(Fintype.card ι * r)) (crown r t - 1) := by
  refine Price.sub ?_ (Price.one.mono (neg_nonpos.mpr (by positivity)))
  simpa [crown] using Price.prod (fun i (_ : i ∈ Finset.univ) => leaf_price (r := r) ht i)

end Pump

end

/-! ## Budgets -/

open Pump Engine Engine.Kiln Place

variable [Request] [Design] [Forecast] [Zoom]

section Costs
variable (b : Book)

/-- End-step per-participant charge. -/
abbrev penny := b.bill (J b)

abbrev pay := b.pay (J b)

abbrev m : ℝ := Rung.order

/-- Zoom parameter inflation slack per leaf. -/
def bite := penny b / m

/-- Inflation exponent. -/
def radius := penny b - bite b

abbrev freshPay := pay b (1 - 0.1/m)
abbrev partPay := penny b - (1/4) * bite b
abbrev offPay := pay b (m + 0.1)
abbrev target := pay b (m + 1)
abbrev fit := pay b (m + 3)
abbrev cover := b.f * b.page.v 224.4
abbrev aim := pay b m / 2

omit [Forecast] [Zoom] in
theorem m_large : 100 ≤ m := by
  eprice []

omit [Forecast] [Zoom] in
theorem m_pos : 0 < m :=
  lt_of_lt_of_le (by norm_num) m_large

theorem penny_pos : 0 < penny b :=
  mul_pos (f_pos b) (Rung.fee_pos ..)

theorem pay_mono : Monotone (pay b) :=
  fun _ _ h => mul_le_mul_of_nonneg_right h (penny_pos b).le

theorem bite_pos : 0 < bite b :=
  div_pos (penny_pos b) m_pos

theorem penny_bite : m * bite b = penny b :=
  mul_div_cancel₀ _ m_pos.ne'

theorem bite_small : 100 * bite b ≤ penny b :=
  (mul_le_mul_of_nonneg_right m_large (bite_pos b).le).trans (penny_bite b).le

theorem radius_pos : 0 < radius b := by
  unfold radius
  rarith [bite_pos b, bite_small b]

theorem pay_eq (x : ℝ) : pay b x = x * penny b := rfl

theorem fresh_eq : freshPay b = penny b - (1/10) * bite b := by
  rw [freshPay, pay_eq, bite]; ring

theorem pay_add (x : ℝ) : pay b (m + x) = pay b m + x * penny b :=
  add_mul ..

theorem end_large : 100 * penny b ≤ pay b m :=
  pay_mono b m_large

omit [Forecast] [Zoom] in
theorem numParts : (Fintype.card Part : ℝ) = m :=
  congrArg Nat.cast (ZMod.card _)

theorem inflation_pay : m * radius b = pay b m - penny b := by
  rw [radius, mul_sub, penny_bite]

theorem levels : 0 < cover b ∧ cover b ≤ budget b ∧ budget b ≤ opening b := by
  eprice [f_pos b]

theorem cover_opening : cover b ≤ opening b := (levels b).2.1.trans (levels b).2.2

theorem opening_pos : 0 < opening b := (levels b).1.trans_le (cover_opening b)

/-- Lots of room: even the opening price is tiny compared with the
inflation slack per participant. -/
theorem opening_small : 100 * opening b ≤ bite b := by
  apply (le_div_iff₀ m_pos).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Rung.seed_le b.page (J b)) (f_pos b).le)
  eprice [f_pos b]

theorem penny_large : 100 * opening b ≤ penny b :=
  (opening_small b).trans (by rarith [bite_pos b, bite_small b])

omit [Request] [Design] [Forecast] [Zoom] in
private theorem tenth : (0.1:ℝ) = 1/10 := by norm_num

theorem partPay_le : partPay b ≤ freshPay b - 2 * opening b := by
  rw [partPay, fresh_eq]
  rarith [opening_small b, opening_pos b]

theorem leaf_payment : 10 * opening b ≤ -radius b + partPay b := by
  rw [partPay, radius]
  rarith [opening_small b, opening_pos b]

theorem crown_payment : 10 * opening b ≤ -(Fintype.card Part * radius b) + offPay b := by
  rw [numParts, inflation_pay, offPay, pay_add, tenth]
  rarith [penny_large b, opening_pos b]

theorem porch_payment :
    aim b ≤ -penny b + (Fintype.card Part - 1) * radius b := by
  rw [numParts, sub_mul, inflation_pay, aim, radius]
  rarith [end_large b, penny_pos b, bite_pos b]

theorem toll_payment :
    target b ≤ pay b 8 + Fintype.card Part * radius b := by
  rw [numParts, inflation_pay, target, pay_add, pay_eq b 8]
  rarith [penny_pos b]

theorem fit_target : target b + 2 * penny b = fit b := by
  rw [target, fit, pay_add, pay_add]
  ring

theorem aim_target : aim b ≤ target b := by
  rw [aim, target, pay_add]
  rarith [end_large b, penny_pos b]

theorem fit_opening : opening b ≤ fit b := by
  rw [fit, pay_add]
  rarith [penny_large b, opening_pos b, end_large b]

end Costs

/-! ## Deformation

Masking on both sides matters. The improved prices used for inflating
increments to the forecast are only local. Likewise we only know the
high-quality fit of the forecast to the bare record locally. The second
mask lets us edit the bare record by a *globally* well-priced arc.
-/

variable [E.Size] [Socket] {b : Book}

abbrev Params := Part → K

def test (b : Book) : Params := point Part (radius b)

omit [E.Size] [Socket] in
theorem test_mem (b : Book) : test b ∈ domain Part :=
  point_mem Part (radius_pos b)

def cropPage (f : KV 4 → K) (Y : Page b) : Page b :=
  (fun a X => f X • Y.1 a X, crop f Y.2)

/-- Stock of waveform pieces. We interpolate from `base` by
scaling each piece with its own inflated parameter; we scale the
expensive remainder with *all* parameters. -/
structure Stock (b : Book) where
  mask : KV 4 → K
  base : Packet b.page
  remainder : Packet b.page
  pieces : Part → Packet b.page

namespace Stock
variable (s : Stock b)

def allΔ (b : Book) (t : Params) : KC := algebraMap K KC (crown (radius b) t - 1)

def partΔ (b : Book) (t : Params) (i : Part) : KC := algebraMap K KC (leaf (radius b) t i - 1)

/-- Change in waveform. -/
def change (t : Params) : Packet b.page :=
  allΔ b t • crop s.mask s.remainder +
    ∑ i, partΔ b t i • crop s.mask (s.pieces i)

/-- Deformed input to the macroscopic calculation. -/
def send (t : Params) := s.base + s.change t

/-- Bare record deformation with the deformed forecast in the corridor. -/
def bare (o : Office b) (Y : Page b) (t : Params) :=
  shadow o Y + cropPage s.mask (forecast o (s.send t) - shadow o Y)

/-- Actual record deformation, via restoration. -/
def full (o : Office b) (Y : Page b) (t : Params) :=
  restore o (s.bare o Y t)

omit [Socket]
variable {t : Params}

omit [E.Size] in
theorem allΔ_delete (b : Book) {i : Part} (h : t i = 0) :
    allΔ b t = -1 := by
  rw [allΔ, crown_delete _ h, zero_sub, map_neg, map_one]

omit [E.Size] in
theorem partΔ_delete (b : Book) {i : Part} (h : t i = 0) :
    partΔ b t i = -1 := by
  rw [partΔ, leaf_delete _ h, zero_sub, map_neg, map_one]

theorem send_test : s.send (test b) = s.base := by
  simp [send, test, change, allΔ, partΔ, crown_point, leaf_point]

theorem arc_send {g : K → Params} (hg : Arc g) : Arc (s.send ∘ g) := by
  intro a z
  simp only [Function.comp_apply, send, change, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, allΔ, partΔ, algebraMap_smul]
  exact (Arc.const _).add ((((crown_arc hg).sub (.const 1)).smul (.const _)).add
    (Arc.sum fun i _ => ((leaf_arc hg i).sub (.const 1)).smul (.const _)))

end Stock

structure Trim (f : KV 4 → K) (b : Book) : Prop where
  lid : Lid b f
  supp {X} : f X ≠ 0 → X ∈ bar b
  one {X} : X ∈ lane b → f X = 1

namespace Trim
variable {p : ℝ} {f : KV 4 → K} (h : Trim f b)
include h
omit [Socket]

omit [E.Size] in
private theorem localize {X : KV 4} (w : KM) (g : X ∈ bar b → Price p w) :
    Price p (f X • w) := by
  by_cases z : f X = 0
  · simp [z]
  simpa only [zero_add] using (h.lid.price X).smul (g (h.supp z))

theorem bar_bound {u : Packet b.page}
    (g : ∀ X ∈ bar b, ∀ a k, Price p (u a (k, X))) :
    Price p (crop f u) :=
  fun a z => h.localize _ (fun hx => g _ hx a z.1)

theorem page_bound {Y : Page b}
    (g : ∀ X ∈ bar b, (∀ a, Price p (Y.1 a X)) ∧ ∀ a k, Price p (Y.2 a (k, X))) :
    Price p (cropPage f Y) :=
  ⟨fun a _ => h.localize _ (fun hx => (g _ hx).1 a), h.bar_bound fun _ hx => (g _ hx).2⟩

theorem page_price {Y : Page b} (g : Price p Y) :
    Price p (cropPage f Y) :=
  h.page_bound fun _ _ => ⟨fun a => g.1 a _, fun a _ => g.2 a _⟩

end Trim

abbrev hearth (o : Office b) := o.hearth (wage b)

namespace Stock

/-- Pieces admissible, even after mask, with enough price for
inflation. And we have a forecast close enough to shadow, locally. -/
structure Ready (s : Stock b) (o : Office b) (Y : Page b) : Prop
    extends Trim s.mask b where
  fits : Lid.Fits s.mask o (wage b)
  shadow : Legal o (wage b) (Band.shadow o Y)
  base : s.base.Met (hearth o)
  cost : Price (cover b) s.base
  remainder : s.remainder.Met (hearth o)
  pieces (i) : (s.pieces i).Met (hearth o)
  high : Price (offPay b) (crop s.mask s.remainder)
  grows (i) : Price (partPay b) (crop s.mask (s.pieces i))
  close : Price (fit b) (cropPage s.mask (forecast o s.base - Band.shadow o Y))

namespace Ready
variable {s : Stock b} {o : Office b} {Y : Page b} (R : s.Ready o Y)
  {t : Params}
include R

theorem increment (ht : t ∈ domain Part) :
    Price (10 * opening b) (s.send t - s.base) := by
  simp only [send, add_sub_cancel_left, change, allΔ, partΔ, algebraMap_smul]
  exact (((crown_sub_one_price (radius_pos b) ht).smul R.high).mono (crown_payment b)).add
    (.sum fun i _ =>
      ((leaf_sub_one_price (radius_pos b) ht i).smul (R.grows i)).mono (leaf_payment b))

theorem cost_send (ht : t ∈ domain Part) : Price (cover b) (s.send t) := by
  rw [← sub_add_cancel (s.send t) s.base]
  exact ((R.increment ht).mono (by rarith [cover_opening b, opening_pos b])).add R.cost

theorem close_bare :
    Price (fit b) (s.bare o Y (test b) - Band.shadow o Y) := by
  rw [bare, add_sub_cancel_left, send_test]
  exact R.close

theorem opening_bare
    (h : Price (opening b) (forecast o (s.send t) - forecast o s.base)) :
    Price (opening b) (s.bare o Y t - Band.shadow o Y) := by
  have add (A B : Page b) :
      cropPage s.mask (A + B) = cropPage s.mask A + cropPage s.mask B :=
    Prod.ext (funext fun _ => funext fun _ => smul_add ..)
      (funext fun _ => funext fun _ => smul_add ..)
  rw [bare, add_sub_cancel_left,
    ← sub_add_sub_cancel (forecast o (s.send t)) (forecast o s.base), add]
  exact (R.page_price h).add (R.close.mono (fit_opening b))

end Ready

omit [Socket] in
theorem arc_bare {s : Stock b} {o : Office b} (Y : Page b) {g : K → Params}
    (h : Arc (fun t => forecast o (s.send (g t)))) :
    Arc (s.bare o Y ∘ g) :=
  ⟨fun a x => (Arc.const _).add ((Arc.const _).smul ((h.1 a x).sub (.const _))),
    fun a z => (Arc.const _).add ((Arc.const _).smul ((h.2 a z).sub (.const _)))⟩

end Stock

/-! ## Cutoffs on pages -/

/-- Structural part of a legal record. -/
structure Well (o : Office b) (Y : Page b) : Prop where
  met : (hearth o).Met Y.1
  symm (a x) : (Y.1 a x).IsSymm
  wave : (hearth o).Wave Y.2

namespace Well
variable {o : Office b} {Y Z : Page b} {w : ℝ} (g : (hearth o).space.Full w)

theorem of_legal (h : Legal o (wage b) Y) : Well o Y :=
  ⟨h.met, h.symm, h.wave⟩

include g

theorem add (h : Well o Y) (k : Well o Z) : Well o (Y+Z) :=
  ⟨h.met.add g.stable k.met, fun a x => (h.symm a x).add (k.symm a x),
    h.wave.add g.stable k.wave⟩

theorem sub (h : Well o Y) (k : Well o Z) : Well o (Y-Z) :=
  ⟨h.met.sub g.stable k.met, fun a x => (h.symm a x).sub (k.symm a x),
    h.wave.sub g.stable k.wave⟩

omit g in
theorem crop {f} (hf : Lid.Fits f o (wage b)) (h : Well o Y) :
    Well o (cropPage f Y) :=
  ⟨hf.met h.met, fun a x => (h.symm a x).smul _, hf.wave h.wave⟩

omit g in
theorem legal (h : Well o Y) (k : Legal o (wage b) Z) (p : Price (opening b) (Y-Z)) :
    Legal o (wage b) Y where
  met := h.met
  symm := h.symm
  price := (p.1.mono (levels b).2.2).sub_trans k.price
  wave := h.wave
  cash := by
    rw [← sub_add_cancel Y.2 Z.2]
    exact p.2.add k.cash

end Well

theorem Stock.Ready.legal_of {o : Office b} {s : Stock b} {Y : Page b}
    (R : s.Ready o Y) {w : ℝ} (g : (hearth o).space.Full w)
    {t : Params} (well : Well o (forecast o (s.send t)))
    (p : Price (opening b) (forecast o (s.send t) - forecast o s.base)) :
    Legal o (wage b) (s.bare o Y t) :=
  have k := Well.of_legal R.shadow
  (k.add g ((well.sub g k).crop R.fits)).legal R.shadow (R.opening_bare p)

theorem Stock.Ready.met_send {o : Office b} {s : Stock b} {Y : Page b}
    (R : s.Ready o Y) {w : ℝ} (g : (hearth o).space.Full w) (t : Params) :
    (s.send t).Met (hearth o) :=
  have mask := R.fits
  R.base.add g.stable (((mask.packet_met R.remainder).smul g.stable _).add g.stable
    (.sum g.stable fun i _ => (mask.packet_met (R.pieces i)).smul g.stable _))

/-! ## The bare forecast solve -/

abbrev stove (o : Office b) := o.rig.furnace (.mac none)

/-- Working conditions for the forecast chamber. -/
structure Fixture (o : Office b) : Prop where
  lit : (hearth o).Lit (stove o) .bare
  small : 10^6 * o.oracle.w ≤ opening b
  paid {u : Packet b.page} : u.Met (hearth o) → Price (cover b) u →
    (hearth o).Paid (stove o) .bare (u.spill o.oracle.venue)

namespace Fixture

variable {o : Office b} (h : Fixture o)
include h

theorem full : (hearth o).space.Full o.oracle.w := h.lit.full

theorem wide_pos : 0 < o.oracle.w := h.lit.valid.pos

theorem venue : (hearth o).Met o.oracle.venue := by
  have m := (h.paid (.zero h.full.stable) .zero).metric.1
  rwa [Packet.spill, Packet.split_zero, Prod.fst_zero, add_zero] at m

variable [BoilerTheory] {u v : Packet b.page}

theorem well (hu : u.Met (hearth o)) (pu : Price (cover b) u) :
    Well o (forecast o u) :=
  let p := h.paid hu pu
  ⟨p.metric.1, fun a => (p.metric.2 a).symm, (h.lit.ticket p).graded.y⟩

variable [IntegrationTheory]

theorem lip [GenericAPI.BoundTheory] (hu : u.Met (hearth o)) (hv : v.Met (hearth o))
    (pu : Price (cover b) u) (pv : Price (cover b) v)
    (pd : Price (10 * opening b) (u-v)) :
    Price (opening b) (forecast o u - forecast o v) := by
  have e := Packet.price_spill_sub (hu.has.lifts h.full.stable) (hv.has.lifts h.full.stable)
    pd o.oracle.venue
  exact ⟨e.1.mono (by rarith [opening_pos b]),
    (h.lit.stability (h.paid hu pu) (h.paid hv pv) e).y.mono (by
      change _ ≤ _ - 10 ^ 5 * o.oracle.w
      linarith only [h.small, h.wide_pos])⟩

omit [BoilerTheory] in
theorem arc [AfterTheory] {f : K → Packet b.page}
    (hf : ∀ t ∈ delta, (f t).Met (hearth o)) (pf : ∀ t ∈ delta, Price (cover b) (f t))
    (af : Arc f) :
    Arc (forecast o ∘ f) :=
  have a := Packet.arc_spill (fun t ht => (hf t ht).has.lifts h.full.stable) af o.oracle.venue
  ⟨a.1, (h.lit.arc_solve a (fun t ht => h.paid (hf t ht) (pf t ht))).y⟩

end Fixture

omit [Socket] in
theorem total_sub (Y Z : Page b) :
    total (Y-Z) = total Y - total Z :=
  funext fun _ => funext fun _ => sub_add_sub_comm ..

namespace Well

variable {o : Office b} {Y : Page b}

theorem split_total (h : Well o Y) : Packet.split (total Y) = Y := by
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · simp only [Packet.split, total, Clock.mean_add, Clock.mean_inert, h.wave.mean, add_zero]
  · simp only [Packet.split, total, Clock.osc_add, Clock.osc_inert, h.wave.osc, zero_add]

theorem has_total (h : Well o Y) (g : (hearth o).space.Stable) : (hearth o).Has (total Y) :=
  Hearth.Has.add g h.met h.wave.has

theorem fit_of_total [IntegrationTheory] [GenericAPI.BoundTheory]
    (h : Well o Y) (g : (hearth o).space.Stable) {f} (hf : Trim f b)
    (fit' : ∀ X ∈ bar b, ∀ a k, Price (fit b) (total Y a (k, X))) :
    Price (fit b) (cropPage f Y) := by
  rw [← h.split_total]
  apply hf.page_bound
  intro X hX
  have p (a) := Packet.price_split_at ((h.has_total g).lifts g a) (fit' X hX a)
  exact ⟨fun a => (p a).1, fun a => (p a).2⟩

end Well

namespace Stock.Ready

variable [IntegrationTheory] {o : Office b} {s : Stock b} {Y : Page b}
  (R : s.Ready o Y) (h : Fixture o)
include R h

theorem legal [GenericAPI.BoundTheory] [BoilerTheory] {t} (ht : t ∈ domain Part) :
    Legal o (wage b) (s.bare o Y t) :=
  have ht' := R.met_send h.full t
  R.legal_of h.full (h.well ht' (R.cost_send ht))
    (h.lip ht' R.base (R.cost_send ht) R.cost (R.increment ht))

theorem hol [AfterTheory] : Hol (s.bare o Y) (domain Part) :=
  fun _ ag d => arc_bare _ (h.arc (fun _ _ => R.met_send h.full _)
    (fun _ ht => R.cost_send (d ht)) (s.arc_send ag))

end Stock.Ready

end

/-!
## The exit gate phases (ADS dann, F.D9–11)

After leaving out a part of the last cohort, pay every speaker
in the corridor. Multiple hits at a wing must belong to a star of
the last date. Their issue is consistent except on that one part;
arrange that even there, we assign the *same* payment across points.
Thus these fees extend to linear forms at every point and we get
a gate respecting not just products but leg transport.
-/

section

open ZoomCalc Engine Engine.Aurora Place

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Last cohort -/

def Last (b : Book) (job : Job b.page) : Prop :=
  job.kind = .star ∧ job.date.val = Rung.steps b.page

variable {b : Book}

theorem Last.root {n : Node b.page} (h : Last b n.job) :
    n = Node.root n.job := by
  induction n using Node.inductionOn with
  | root => rfl
  | kid r arm d later ih =>
    change Last b r.node.job at h
    have e := congrArg (fun n => n.date.val) (ih h)
    exact False.elim ((not_lt_of_ge (((e.trans h.2).symm) ▸ Nat.le_of_lt_succ d.isLt))
      (show r.node.date.val < d.val from later))

theorem Last.date {n : Node b.page} (h : Last b n.job) :
    n.date.val = Rung.steps b.page :=
  (congrArg (fun n => n.date.val) h.root).trans h.2

private theorem day_after (b : Book) (d : Date b.page) :
    (d.val : K) ≤ Rung.steps b.page :=
  Nat.cast_le.mpr (Nat.le_of_lt_succ d.isLt)

private theorem late_star {a : Atlas b} (v : a.SheetOK) {n : Node b.page} {c : a.Cell}
    (hw : a.works c n.job)
    (h : (Rung.steps b.page : K) + 1 < a.birth c n) :
    Last b n.job := by
  have T : (0 : K) ≤ Rung.steps b.page := Nat.cast_nonneg _
  induction n using Node.inductionOn with
  | kid _ _ d =>
    change _ < (d.val : K) at h
    linarith only [day_after b d, h]
  | root j =>
    change _ < a.rho c at h
    have z := v.on_day c
    rw [v.purpose hw] at z
    cases j with
    | cut =>
      have zm : a.rho c ≤ 0.20 := (le_abs_self _).trans z
      linarith only [zm, T, h]
    | loom d =>
      linarith only [day_after b d, z.2, h]
    | star d p =>
      refine ⟨rfl, ?_⟩
      by_contra hd
      linarith only [day_after b d, (ite_eq_right hd).mp z.2, h]

private theorem pad_bounds (b : Book) : 0 < b.pad ∧ 2*b.pad ≤ 0.2*b.d := by
  eprice [b.yr.pos]

variable {j : Jar b} {s : Show j}

/-- Wing births through the corridor are too late for any
nonfinal meetings. -/
theorem wing_job (hs : s.Sound) (g : j.Geometry)
    (H : Shelter j.a) (v : j.a.SheetOK)
    {d : PixelSite} {c : j.a.Cell} {job : Job b.page} {n : Node b.page}
    (act : s.Active d c job) (wing : s.Wing d c job n)
    (L : d.2.2 ∈ lane b) :
    Last b job := by
  obtain ⟨q, hq, -⟩ := g.seating.center act.lit act.slot.window
  have node := ((g.seating.seated hq).node ..).mp wing.2.2
  cases wing.1
  have wb := hs.program.pad
  have k := (g.layout.born_node n act.slot.works
    ((half_pos (pad_bounds b).1).trans_le wb.1) (wb.2.trans (pad_bounds b).2) node).2.2.1
  rw [← H.shutter_level hq.stalls.2] at k
  have l : Fuzzy (j.a.depth (j.a.birth c n)) (b.ann.level d.2.2) :=
    hq.screen ▸ k
  have gap : Gap b (exitDo b) (j.a.depth ((Rung.steps b.page : K) + 1)) := by
    rw [end_near, ← map_natCast K.real, ← map_one K.real, ← map_add]
    exact H.near_day (by norm_num) (by linarith)
  exact late_star v act.slot.works (H.depth_anti.lt_iff_gt.mp (gap.below (l.trans L.2.1)))

/-! ## Assignments -/

abbrev Rate (b : Book) := Code b.page K →ₗ[K] K

variable (j) in
structure Registry : Prop where
  pair (c job) : j.a.works c job → ∀ r t : Ray b.page,
    r.node.job = job → t.node.job = job →
    ∃ L : Rate b, ∀ k : Stem j.a, k.c = c → k.r ∈ ({r, t} : Set _) → k.r.Visible k.x →
      L k.code = j.a.coin k.c k.r k.x
  star (c job) : j.a.works c job → Last b job → ∀ i : Part,
    ∃ L : Rate b, ∀ k : Stem j.a, k.c = c → k.job = job → k.r.part ≠ i → k.r.Visible k.x →
      L k.code = j.a.coin k.c k.r k.x

variable (j)

/-- Rate chosen for a last job. Used through all points of the corridor. -/
def schedule (i : Part) (c : j.a.Cell) (job : Job b.page) : Rate b :=
  Classical.epsilon fun L : Rate b =>
    ∀ k : Stem j.a, k.c = c → k.job = job → k.r.part ≠ i → k.r.Visible k.x →
      L k.code = j.a.coin k.c k.r k.x

open Classical in
/-- Payment target of an assignment; depends on the stem, not
on the seat point. -/
def quota (i : Part) (k : Stem j.a) :=
  if Last b k.job then schedule j i k.c k.job k.code else j.a.coin k.c k.r k.x

variable {j} (s)

/-- Linear local fee functional, paying the quotas of all speakers at the point. -/
def assessment (i : Part) (d : PixelSite) : Rate b :=
  Classical.epsilon fun L : Rate b => ∀ k, s.Speaks d k → L k.code = quota j i k

/-- Gate through the corridor for one omitted part. -/
def kiosk (i : Part) : Gate b.page where
  ok := fun _ _ => True
  axis d := d.2.2 ∈ lane b
  weight u d l := KC.phase (assessment s i d l.1 * u)
  quiet := ∅

theorem kiosk_valid (i : Part) : (kiosk s i).Valid s.canvas where
  zero _ := trivial
  add _ _ _ _ _ _ := trivial
  weight_zero _ u := by
    show KC.phase (_ * u) = _
    rw [Prod.fst_zero, map_zero, zero_mul, KC.phase_zero]
  weight_add _ _ _ _ _ _ _ u := by
    simp only [kiosk, Prod.fst_add, map_add, add_mul, KC.phase_add]

structure Open : Prop where
  sound : s.Sound
  admission : s.Admission
  shelter : Shelter j.a
  sheet : j.a.SheetOK
  geom : j.Geometry
  reg : Registry j

namespace Open
variable {s} (H : Open s) {i : Part} {d : PixelSite} {k : Stem j.a}
include H

/-- Extend the payments from speakers to all codes. It's important
that `quota` depends on stem but not point, even for part i at a last
job: thus a single schedule there suffices through that job. -/
private theorem have_extensions (i : Part) (L : d.2.2 ∈ lane b) :
    ∃ M : Rate b, ∀ k, s.Speaks d k → M k.code = quota j i k := by
  by_cases some : ∃ k, s.Speaks d k
  swap
  · exact ⟨0, fun k hk => (some ⟨k, hk⟩).elim⟩
  obtain ⟨k₀, s₀⟩ := some
  by_cases last : Last b k₀.job
  · refine ⟨schedule j i k₀.c k₀.job, ?_⟩
    intro k sk
    obtain ⟨hc, hj⟩ := H.geom.seating.unique H.sound H.sound sk.active s₀.active
    rw [quota, hj, ite_eq_left last, hc]
  rcases H.admission.grammar.crossing s₀.active ⟨_, s₀.hit⟩ with ⟨n, wing⟩ | ⟨r, t, hit⟩
  · exact (last (wing_job H.sound H.geom H.shelter H.sheet s₀.active wing L)).elim
  have sr : s.Hit d k₀.c k₀.job r := Set.ext_iff.mp hit r |>.mpr (Or.inl rfl)
  have st : s.Hit d k₀.c k₀.job t := Set.ext_iff.mp hit t |>.mpr (Or.inr rfl)
  obtain ⟨M, hM⟩ := H.reg.pair _ _ s₀.active.slot.works r t sr.job st.job
  refine ⟨M, ?_⟩
  intro k sk
  obtain ⟨hc, hj⟩ := H.geom.seating.unique H.sound H.sound sk.active s₀.active
  rw [quota, hj, ite_eq_right last]
  exact hM k hc (by rw [←hit, ←hc, ←hj]; exact sk.hit) sk.visible

theorem account (i : Part) (L : d.2.2 ∈ lane b) (sk : s.Speaks d k) :
    assessment s i d k.code = quota j i k :=
  Classical.epsilon_spec (H.have_extensions i L) k sk

theorem quota_eq (sk : s.Speaks d k)
    (ok : Last b k.job → k.r.part ≠ i) :
    quota j i k = j.a.coin k.c k.r k.x := by
  unfold quota
  split
  · next last =>
    exact Classical.epsilon_spec (H.reg.star _ _ sk.active.slot.works last i)
      k rfl rfl (ok last) sk.visible
  exact rfl

theorem passage (i : Part) {d' : PixelSite} (L : d.2.2 ∈ lane b) (L' : d'.2.2 ∈ lane b)
    (sk : s.Speaks d k) (sk' : s.Speaks d' k) (u) :
    (kiosk s i).weight u d k.word = (kiosk s i).weight u d' k.word := by
  show KC.phase (assessment s i d k.code * _) = KC.phase (assessment s i d' k.code * _)
  rw [H.account i L sk, H.account i L' sk']

theorem same (i : Part) {d' : PixelSite} (w : High (100*b.d) (d'-d)) :
    assessment s i d = assessment s i d' := by
  have speak : s.Speaks d = s.Speaks d' :=
    funext fun _ => propext ⟨fun sk =>
      (H.admission.sturdy.small sk.active.lit w).speaks.mp sk, fun sk =>
      (H.admission.sturdy.small sk.active.lit w.sub_symm).speaks.mp sk⟩
  rw [assessment, assessment, speak]

theorem coin {v : Vignette j} (hv : v.Coinage)
    (L : d.2.2 ∈ lane b) {l : Label b.page} (adm : s.Admits d l)
    (one : l.1 ≠ 0 → l.1.Single)
    (ok : l.1 ≠ 0 → Last b l.1.point.node.job → l.1.point.part ≠ i) :
    assessment s i d l.1 = v.coin d.2.2 l.1 := by
  by_cases e : l.1 = 0
  · rw [e, hv.zero, map_zero]
  obtain ⟨c, job, y, entry⟩ := adm.entry e
  let k : Stem j.a := (c, l.1.point, l.1.phrase)
  obtain ⟨job_eq, wire, sk⟩ := H.admission.grammar.single entry (one e)
  have back : k.code = l.1 := by subst job; exact wire
  rw [← back, H.account i L sk, H.quota_eq sk (ok e)]
  exact (hv.speaks H.sound sk).1.symm

end Open
end

open ZoomCalc Engine Engine.Kiln Engine.Aurora Place
open scoped Engine.ArrayFast

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom] {b : Book} (o : Office b)

/-! ## Solver with a gate -/

abbrev screening := (wage b).showing o.toJar
abbrev screen := kiosk (screening o)

def Marked (i : Part) (u : Packet b.page) : Prop :=
  Space.Matrix (screen o i).Holds (fun z => u z.1 z.2)

def Viewed (i : Part) (Y : Page b) : Prop :=
  Marked o i (fun a => inert (Y.1 a)) ∧ Marked o i Y.2

def booth (i : Part) : Space (Site (Knobs b)) :=
  fun f => (hearth o).space f ∧ (screen o i).Holds f

def hall (i : Part) := o.rig.hearth o.ether (booth o i)

/-- Evaluation at an analysis slot (`Packet.seats` as a linear map). -/
def seatL (d : PixelSite) (l : Label b.page) : Packet b.page →ₗ[KC] KM where
  toFun u := seat (Function.uncurry u) d l
  map_add' u v := congrFun (congrFun (seat_add (Function.uncurry u) (Function.uncurry v)) d) l
  map_smul' c u := congrFun (congrFun (seat_smul (Function.uncurry u) c) d) l

variable {o} {i : Part} {d : PixelSite} {l : Label b.page} {u v : Packet b.page}

theorem seatL_entry (d : PixelSite) (l : Label b.page) (u : Packet b.page) (m n) :
    seatL d l u m n = seat (fun z => u z.1 z.2 m n) d l :=
  seat_entry (Function.uncurry u) ..

theorem seatL_congr (eq : ∀ w, u d.1 (w, d.2.2) = v d.1 (w, d.2.2)) :
    seatL d l u = seatL d l v := by
  unfold seatL seat
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Function.uncurry_apply_pair, eq]

theorem seatL_admits (h : (hearth o).Has u) (cart : CartInt l)
    (ne : seatL d l u ≠ 0) : (screening o).Admits d l := by
  by_contra n
  apply ne
  ext m k : 1
  rw [seatL_entry]
  by_contra nz
  exact n ((h m k).1.carries cart nz)

namespace Marked

theorem axis (h : Marked o i u) (cart : CartInt l) (L : d.2.2 ∈ lane b) (c : K) :
    seatL (d.shift c) l u = (screen o i).weight c d l • seatL d l u :=
  Matrix.ext fun m k => by
    rw [Matrix.smul_apply, seatL_entry, seatL_entry]
    exact (h m k).axis cart L c

theorem of_axis
    (q : ∀ {d : PixelSite} {l}, CartInt l → d.2.2 ∈ lane b → ∀ c,
      seatL (d.shift c) l u = (screen o i).weight c d l • seatL d l u) :
    Marked o i u :=
  fun m k => {
    ok := fun _ _ => trivial
    quiet := fun h => False.elim h
    axis := by
      intro d l cart L c
      rw [← seatL_entry, ← seatL_entry, q cart L]
      rfl
  }

theorem congr (h : Marked o i u)
    (eq : ∀ X ∈ lane b, ∀ a k, u a (k, X) = v a (k, X)) :
    Marked o i v :=
  of_axis fun {d l} cart L c => by
    rw [← seatL_congr (d := d.shift c) (eq _ L _), ← seatL_congr (eq _ L _)]
    exact h.axis cart L c

theorem add (h : Marked o i u) (g : Marked o i v) : Marked o i (u+v) :=
  of_axis fun cart L _ => by rw [map_add, map_add, smul_add, h.axis cart L, g.axis cart L]

end Marked

theorem Viewed.total {Y} (h : Viewed o i Y) : Marked o i (total Y) :=
  h.1.add h.2

theorem venue_marked [FourierTheory]
    (shift : ∀ X ∈ lane b, ∀ a c,
      o.oracle.venue (a + Pi.single 1 c) X = o.oracle.venue a X) (i) :
    Marked o i (fun a => inert (o.oracle.venue a)) := by
  classical
  refine Marked.of_axis fun {d l} cart L c => ?_
  let : Decidable (l = 0) := Classical.propDecidable _
  have eq (e : PixelSite) :
      seatL e l (fun a => inert (o.oracle.venue a)) =
        if l = 0 then o.oracle.venue e.1 e.2.2 else 0 :=
    fourierCoeffZ_const (o.oracle.venue e.1 e.2.2) cart
  rw [eq, eq]
  split
  · next el =>
    subst l
    rw [(kiosk_valid (screening o) i).weight_zero L, one_smul]
    exact shift _ L _ _
  · exact (smul_zero _).symm

theorem hall_has :
    (hall o i).Has u ↔ (hearth o).Has u ∧ Marked o i u :=
  ⟨fun h => ⟨fun m k => (h m k).1, fun m k => (h m k).2⟩,
    fun h m k => ⟨h.1 m k, h.2 m k⟩⟩

theorem hall_met {g} :
    (hall o i).Met g ↔ (hearth o).Met g ∧ Marked o i (fun a => inert (g a)) :=
  hall_has

/-- The solver at a kiosk: lit with the extra gate imposed, for the
two records and their bare forecast. -/
structure Monitor (o : Office b) (i : Part) : Prop where
  bare : (hall o i).Lit (stove o) .bare
  second : (hall o i).Lit (stove o) .second
  mean {u : Packet b.page} : (hall o i).Has u → (hall o i).Met (fun a => Clock.mean (u a))
  venue : Marked o i (fun a => inert (o.oracle.venue a))
  ether {c} : o.ether c → ∀ a t (z : K4 × K4), z.1 ∈ lane b → c (a + Pi.single 1 t) z = c a z

namespace Monitor
variable (h : Monitor o i)
include h

theorem paid (f : Fixture o) (hu : u.Met (hearth o)) (pu : Price (cover b) u)
    (m : Marked o i u) :
    (hall o i).Paid (stove o) .bare (u.spill o.oracle.venue) := by
  have g := hall_has.mpr ⟨hu.has, m⟩
  have a := h.mean g
  have v := hall_met.mpr ⟨f.venue, h.venue⟩
  have s := h.bare.full.stable
  have p := f.paid hu pu
  exact ⟨⟨v.add s a, p.metric.2⟩, ⟨g.sub s a, p.wave.mean, p.wave.sliced⟩, p.price⟩

theorem viewed [BoilerTheory] (f : Fixture o) (hu : u.Met (hearth o))
    (pu : Price (cover b) u) (m : Marked o i u) :
    Viewed o i (forecast o u) :=
  have p := h.paid f hu pu m
  ⟨(hall_met.mp p.metric.1).2, (hall_has.mp (h.bare.ticket p).graded.y.has).2⟩

variable {l : Load} {Y : Page b}

omit h in
private theorem done (hy : (hearth o).Done (stove o) l Y.1 Y.2) (v : Viewed o i Y) :
    (hall o i).Done (stove o) l Y.1 Y.2 :=
  ⟨⟨hall_met.mpr ⟨hy.metric.1, v.1⟩, hy.metric.2⟩,
    hall_has.mpr ⟨hy.has, v.2⟩, hy.symm, hy.price⟩

variable [HullTheory] [IntegrationTheory] [FourierTheory] [AfterTheory]

/-- Suppression of sky-direction 1 variation on average.
It's the zero slot test that transports through the optical calculation. -/
theorem shift_J
    (hl : l = .bare ∨ l = .second)
    (hy : (hearth o).Done (stove o) l Y.1 Y.2) (v : Viewed o i Y)
    (a : Air) (c : K) {z} (hz : z ∈ o.oracle.Ω) (L : z.1 ∈ lane b) :
    (out o l Y).J (a + Pi.single 1 c) z = (out o l Y).J a z := by
  have lit : (hall o i).Lit (stove o) l := hl.elim (· ▸ h.bare) (· ▸ h.second)
  rw [as_finish (.mac none)]
  have j := (lit.warm.hot (done hy v)).J
  refine tint_congr (θ := 0) j (fun _ he => h.ether he _ _ _ L) (fun _ hf => ?_) hz
  have w := hf.2.axis (d := (a, 0, z.1)) CartInt.zero L c
  rw [(kiosk_valid (screening o) i).weight_zero (d := (a, 0, z.1)) L, one_mul] at w
  exact w

end Monitor

/-! ## Gate after deletion

When we omit part i, the expensive remainder is gone too. So in the
corridor the remaining waveform has only speakers or base slots,
all at their paid axial phases — we removed even the slots excepted
by this gate. Thus the forecast too passes the gate.
-/

/-- Paid phase at the raw slot charge. -/
def bill (o : Office b) (d : PixelSite) (l : Label b.page) (c : K) :=
  KC.phase (o.vignette.coin d.2.2 l.1 * c)

/-- The participant owns the last-job slot. -/
def Owns (b : Book) (i : Part) (l : Label b.page) : Prop :=
  l.1 ≠ 0 ∧ Last b l.1.point.node.job ∧ l.1.point.part = i

structure Fair (o : Office b) : Prop where
  open_ : Open (screening o)
  coinage : o.vignette.Coinage

namespace Fair
variable (f : Fair o)
include f

theorem loyal (h : (hearth o).Has u) (cart : CartInt l)
    (L : d.2.2 ∈ lane b) (nz : seatL d l u ≠ 0)
    (one : (screening o).Admits d l → l.1 ≠ 0 → l.1.Single)
    (not_fresh : ¬Owns b i l) (c : K) :
    (screen o i).weight c d l = bill o d l c := by
  have adm := seatL_admits h cart nz
  show KC.phase (_ * c) = _
  rw [f.open_.coin f.coinage L adm (one adm) (fun ne h e => not_fresh ⟨ne, h, e⟩)]
  rfl

/-- Porch deletion for a watched metric. -/
theorem forgiven (h : (hearth o).Has u) (m : Marked o i u) (cart : CartInt l)
    (L : d.2.2 ∈ lane b)
    (one : (screening o).Admits d l → l.1 ≠ 0 → l.1.Single)
    (not_fresh : ¬Owns b i l) (c : K) :
    seatL (d.shift c) l u = bill o d l c • seatL d l u := by
  rw [m.axis cart L]
  by_cases z : seatL d l u = 0
  · rw [z, smul_zero, smul_zero]
  · rw [f.loyal h cart L z one not_fresh]

end Fair

namespace Stock

def quiet (s : Stock b) : Packet b.page := s.base - s.remainder

open Classical in
/-- The quiet part with its own exact axialization, plus a way of
handling its final-cohort slots individually. -/
structure Parts (s : Stock b) (o : Office b) : Prop where
  has : (hearth o).Has s.quiet
  single {d : PixelSite} {l : Label b.page} : CartInt l →
    seatL d l s.quiet ≠ 0 → l.1 ≠ 0 → l.1.Single
  echo {d : PixelSite} {l : Label b.page} : CartInt l → ∀ c,
    seatL (d.shift c) l s.quiet = bill o d l c • seatL d l s.quiet
  cut (j) {d : PixelSite} {l : Label b.page} : CartInt l →
    seatL d l (s.pieces j) = if Owns b j l then seatL d l s.quiet else 0

open Classical in
private def cutWeight (b : Book) (l : Label b.page) (t : Params) : KC :=
  1 + ∑ i, if Owns b i l then partΔ b t i else 0

namespace Parts
variable {s : Stock b} {t : Params}

omit [Socket] [E.Size] in
private theorem cutWeight_delete (own : Owns b i l) (ht : t i = 0) :
    cutWeight b l t = 0 := by
  rw [cutWeight, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_,
    ite_eq_left own, partΔ_delete b ht, add_neg_cancel]
  intro j _ ne
  exact ite_eq_right (fun own' => ne (own'.2.2.symm.trans own.2.2))

private theorem seatL_crop (r : Trim s.mask b) (L : d.2.2 ∈ lane b) (l : Label b.page) (u) :
    seatL d l (crop s.mask u) = seatL d l u :=
  seatL_congr fun _ => by rw [crop, r.one L, one_smul]

variable (p : s.Parts o)
include p

private theorem seatL_send (r : Trim s.mask b) (L : d.2.2 ∈ lane b) (cart : CartInt l)
    (ht : t i = 0) :
    seatL d l (s.send t) = cutWeight b l t • seatL d l s.quiet := by
  simp only [send, change, map_add, map_sum, map_smul, seatL_crop r L]
  rw [allΔ_delete b ht, neg_one_smul, ← add_assoc, cutWeight, add_smul, one_smul]
  congr 1
  · rw [quiet, map_sub, sub_eq_add_neg]
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [p.cut j cart]
  split
  · rfl
  · rw [smul_zero, zero_smul]

theorem marked (r : Trim s.mask b) (f : Fair o) (ht : t i = 0) :
    Marked o i (s.send t) := by
  refine Marked.of_axis fun {d l} cart L c => ?_
  rw [p.seatL_send r (d := d.shift c) L cart ht, p.seatL_send r L cart ht, p.echo cart]
  by_cases own : Owns b i l
  · rw [cutWeight_delete own ht, zero_smul, zero_smul, smul_zero]
  by_cases z : seatL d l s.quiet = 0
  · simp only [z, smul_zero]
  rw [f.loyal p.has cart L z (fun _ => p.single cart z) own]
  exact smul_comm ..

end Parts

theorem viewed_bare [BoilerTheory] {s : Stock b} {Y} {t}
    (r : s.Ready o Y) (p : s.Parts o)
    (f : Fair o) (h : Fixture o) (w : Monitor o i)
    (ht : t ∈ Pump.domain Part) (ti : t i = 0) :
    Viewed o i (s.bare o Y t) := by
  have v := w.viewed h (r.met_send h.full t) (r.cost_send ht) (p.marked r.toTrim f ti)
  refine ⟨v.1.congr ?_, v.2.congr ?_⟩
  · intro X hX a k
    show _ = (shadow o Y).1 a X + s.mask X • (_ - _)
    rw [r.one hX, one_smul, add_sub_cancel]
    rfl
  intro X hX a k
  show _ = (shadow o Y).2 a (k, X) + s.mask X • (_ - _)
  rw [r.one hX, one_smul, add_sub_cancel]

end Stock

/-- Defect in axialization through one slot. -/
def defect (o : Office b) (d : PixelSite) (l : Label b.page) (c : K) (Y : Page b) : KM :=
  seatL (d.shift c) l (total Y) - bill o d l c • seatL d l (total Y)

/-! ## Porch recovery -/

variable (d : PixelSite) (l : Label b.page) (c : K)

private def reading (u : Packet b.page) (z : Label b.page) :=
  u d.1 (enc z.1 z.2 d.2.1, d.2.2)

private theorem readingLifts (lu : Lifts (u d.1)) :
    LiftsOn (reading d u) unitZ.set :=
  lu.comp ((liftsOn_enc LiftsOn.id.fst LiftsOn.id.snd (.const _)).pair (.const _))
    (fun _ _ => Set.mem_univ _)

theorem arc_seatL [IntegrationTheory] {f : K → Packet b.page}
    (lf : ∀ t ∈ delta, ∀ a, Lifts (f t a)) (h : Arc f) :
    Arc (fun t => seatL d l (f t)) := by
  show Arc (fun t => fourierCoeffZ (reading d (f t)) l)
  simp only [fourierCoeffZ_apply]
  exact arc_integralZ_finite
    (fun _ _ => (Arc.const _).smul' (h _ _))
    (fun t ht => ((LiftsOn.const _).pairZ .id).wave.smul (readingLifts d (lf t ht _)))

theorem price_seatL [FourierTheory] {p} (lu : ∀ a, Lifts (u a)) (h : Price p u) :
    Price p (seatL d l u) :=
  price_fourierCoeffZ (readingLifts d (lu _)) (fun _ _ => h _ _) l

namespace Fixture

variable (h : Fixture o) {Y : Page b}
include h

private theorem lifts (g : Well o Y) (a) : Lifts (total Y a) :=
  (g.has_total h.full.stable).lifts h.full.stable a

theorem arc_defect [IntegrationTheory] {f : K → Page b}
    (lf : ∀ t ∈ delta, Legal o (wage b) (f t)) (af : Arc f) :
    Arc (defect o d l c ∘ f) :=
  have a (e) : Arc (fun t => seatL e l (total (f t))) :=
    arc_seatL e l (fun t ht => h.lifts (.of_legal (lf t ht)))
      (fun a z => (af.1 a z.2).add (af.2 a z))
  (a _).sub ((Arc.const _).smul' (a _))

theorem crude (g : Legal o (wage b) Y) : Price (-penny b) Y := by
  have v : Price (-o.oracle.w) o.oracle.venue :=
    fun a X => (h.lit.valid.patch a X).price X mem_disc_self
  have w := penny_large b
  refine ⟨?_, g.cash.mono (by linarith only [penny_pos b, opening_pos b])⟩
  rw [← sub_add_cancel Y.1 o.oracle.venue]
  exact (g.price.mono (by linarith only [(levels b).1, (levels b).2.1, penny_pos b])).add
    (v.mono (by linarith only [h.small, h.wide_pos, w]))

variable [FourierTheory]

theorem price_defect {p} (g : Well o Y) (py : Price p Y) :
    Price p (defect o d l c Y) := by
  have a (e) := price_seatL e l (h.lifts g) (fun x z => (py.1 x z.2).add (py.2 x z))
  refine (a _).sub ?_
  have bp : Price 0 (bill o d l c) := .phase _
  simpa using bp.smul (a d)

theorem lip_defect {Z p} (hy : Well o Y) (hz : Well o Z) (e : Price p (Y-Z)) :
    Price p (defect o d l c Y - defect o d l c Z) := by
  rw [defect, defect, sub_sub_sub_comm, ← map_sub, ← smul_sub, ← map_sub, ← total_sub]
  exact h.price_defect d l c (hy.sub h.full hz) e

end Fixture

open Pump

/-- Deletions watched by the exit gates. -/
structure Reel (o : Office b) (Y : Page b) (F : Params → Page b) : Prop where
  legal {t} : t ∈ domain Part → Legal o (wage b) (F t)
  hol : Hol F (domain Part)
  viewed {i t} : t ∈ domain Part → t i = 0 → Viewed o i (F t)
  actual : Legal o (wage b) Y
  close : Price (target b + penny b) (F (test b) - Y)

theorem Reel.porch [IntegrationTheory] [FourierTheory] [ArcTheory]
    {Y F} (g : Reel o Y F)
    (h : Fixture o) (f : Fair o) (cart : CartInt l) (L : d.2.2 ∈ lane b)
    (one : (screening o).Admits d l → l.1 ≠ 0 → l.1.Single) :
    Price (aim b) (defect o d l c Y) := by
  have good : Hol (defect o d l c ∘ F) (domain Part) :=
    fun _ a m => h.arc_defect d l c (fun _ ht => g.legal (m ht)) (g.hol a m)
  have well {t} (ht : t ∈ domain Part) := Well.of_legal (g.legal ht)
  have price (t) (ht : t ∈ domain Part) :=
    h.price_defect d l c (well ht) (h.crude (g.legal ht))
  let j := l.1.point.part
  have zero (i) (ne : i ≠ j) (t) (ht : t ∈ domain Part) (del : t i = 0) :
      defect o d l c (F t) = 0 :=
    sub_eq_zero.mpr (f.forgiven ((well ht).has_total h.full.stable)
      (g.viewed ht del).total cart L one (fun own => ne own.2.2.symm) c)
  have e : Price (aim b) (defect o d l c (F (test b))) :=
    (deletion_exception good price (radius_pos b) j zero).mono (porch_payment b)
  have err := h.lip_defect d l c (well (test_mem b)) (.of_legal g.actual) g.close
  rw [← sub_add_cancel (defect o d l c Y) (defect o d l c (F (test b)))]
  exact (err.sub_symm.mono (by linarith only [aim_target b, penny_pos b])).add e

theorem Stock.reel_bare [IntegrationTheory] [GenericAPI.BoundTheory] [BoilerTheory] [AfterTheory]
    {s : Stock b} {Y} (r : s.Ready o Y) (p : s.Parts o)
    (h : Fixture o) (f : Fair o) (w : ∀ i, Monitor o i) :
    Reel o (shadow o Y) (s.bare o Y) where
  legal := r.legal h
  hol := r.hol h
  viewed := viewed_bare r p f h (w _)
  actual := r.shadow
  close := r.close_bare.mono (by linarith only [fit_target b, penny_pos b])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Exit
