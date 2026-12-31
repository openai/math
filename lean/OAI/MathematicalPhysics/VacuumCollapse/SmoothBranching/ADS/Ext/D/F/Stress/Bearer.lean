module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.StressBooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Flux

/-!
# D carrier estimates

## Twist waves: analyticity and the Ward bias

This file prepares the analytic ingredients of the price induction.

* `Burner`: from the shielded solo twists get `Wicks`, i.e. analyticity
  and spectrum for the local hard-charge inks. Record their exact
  commutation rule, and the key Ward estimate against the pin wave.
* `Comb`: using the path widths as well, this gives precise price
  rules. In particular we prepare the soft-charge cap, and the
  implication (`Offer.bake`) from hard-lane prices to hard-charge cap
  and planarity.
* Each hard charge uses a common plane (`base`). Its convention here
  is unscaled: thus size of order brass, not unity. When a single leaf
  is at play, link it to a precise null carrier, and we express the
  Ward cancellation directly in terms of the plane (`Comb.moist`).

## Hard carriers: polarization, inversion and sharp pricing

On the portico we always have a pit frame and an exact null wave.
Here are the pointwise data (`Helm`). They serve both the
pricing and the planar comparison. For actual transport of energy,
we also record the Breeze data and bounds on the spill; and the
analyticity of the TT projection.

We can then pull back the ED hard inversion to our twist problem.
As a first application, we conclude the sanitation estimates (sharp
pricing at every clean index). See `Oven.sanitize`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open ZoomCalc
open Wave Spool Road Fees Bare
open scoped Matrix Classical

theorem reindex
    {I J M : Type*} [AddCommMonoid M] {g : I → J} (hg : Function.Injective g) (w : J → M)
    (hw : ∀ i, i ∉ Set.range g → w i = 0) :
    (∑ᶠ i, w (g i)) = ∑ᶠ j, w j := by
  rw [← finsum_mem_range (f := w) hg, finsum_mem_def]
  refine finsum_congr fun i => ?_
  by_cases hi : i ∈ Set.range g
  · rw [Set.indicator_of_mem hi]
  · rw [Set.indicator_of_notMem hi, hw i hi]

variable [Request] [Design] [Forecast] [Zoom]

variable {f : Gateway} {q : Charges f} {ℓ : f.register.Label} {l : f.Leaf}
variable {p x : Place} {z : Cyl}

theorem portico_of (h : live f f.c.wall ℓ p) (ne : ℓ.D l ≠ 0) :
    portico f l p :=
  ⟨h.tube ne, fun _ => h.coupon ne⟩

namespace Batch

variable {σ : Type} [Finite σ] {d : Index f.c σ} {b : Batch f σ}

structure Burner (b : Batch f σ) : Prop extends b.Lit where
  room : f.c.Room

abbrev rub (i : Bool × f.Glider) := noteOf i.1 i.2

theorem rub_inj : Function.Injective (rub (f := f)) := by
  rintro ⟨a, j⟩ ⟨c, k⟩ e
  have h := congrArg (fun ℓ => ℓ.G j) e
  simp only [rub, noteOf, Register.Label.G_primary, Finsupp.single_apply, ite_true] at h
  split at h
  · exact Prod.ext (orient_inj h) (by symm; assumption)
  · exact (orient_ne _ h).elim

/-- Local cut chi and its intended amplitudes. -/
def soot (b : Batch f σ) (l : f.Leaf) (z : Cyl) : KC :=
  if portico f l z.2.2 then b.g.chi l z else 0

theorem stroke_eq (b : Batch f σ) (l z) :
    b.stroke z l = -KC.I * b.soot l z := by
  rw [stroke, soot]; split; rfl; rw [mul_zero]

def row (b : Batch f σ) (l : f.Leaf) (ℓ : f.register.Label) (p : Place) : KC :=
  if h : ℓ ∈ Set.range rub then
    if portico f l p then b.g.solo h.choose.1 l h.choose.2 p else 0
  else 0

theorem row_rub (b : Batch f σ) (l p i) :
    b.row l (rub i) p = if portico f l p then b.g.solo i.1 l i.2 p else 0 := by
  have h : rub i ∈ Set.range rub := ⟨i, rfl⟩
  rw [row, dite_eq_left h, rub_inj h.choose_spec]

theorem row_off (b : Batch f σ) (l) (h : ℓ ∉ Set.range rub) :
    b.row l ℓ = 0 :=
  funext fun _ => dite_eq_right h

namespace Burner

variable (h : b.Burner)
include h

theorem hood_symm (hx : x ∈ f.road.hood .regular p) :
    p ∈ f.road.hood .regular x := by
  rw [Road.hood_eq (r := f.road) h.room hx]
  exact Road.hood_self

theorem portico_move (hx : x ∈ f.road.hood .regular p) (hl : portico f l p) :
    portico f l x :=
  ⟨(((b.won.rays l).here le_rfl hl.1).stable .regular).tube hx.2,
    fun i ne => (hl.2 i ne).move (Road.hood_gate (r := f.road) (a := p) (b := x) h.room hx)⟩

theorem portico_hood (hx : x ∈ f.road.hood .regular p) :
    portico f l x ↔ portico f l p :=
  ⟨h.portico_move (h.hood_symm hx), h.portico_move hx⟩

theorem row_ne (hp : p ∈ f.bench) (ne : b.row l ℓ p ≠ 0) :
    charge ℓ = 0 ∧ f.road.Plays (inkCost f) p ℓ ∧ portico f l p := by
  by_cases he : ℓ ∈ Set.range rub
  · obtain ⟨i, rfl⟩ := he
    rw [row_rub] at ne
    split at ne
    · rename_i hl
      exact ⟨charge_of_D _ rfl, h.shield.live hp hl ne, hl⟩
    · contradiction
  · exact (ne (congrFun (b.row_off l he) p)).elim

theorem bands (l) : f.road.Bands f.bench .regular (inkCost f) (b.row l) where
  plays _ _ _ hp ne := (h.row_ne hp ne).2.1
  hol p hp a _ := by
    by_cases he : a ∈ Set.range rub
    · obtain ⟨i, rfl⟩ := he
      by_cases hl : portico f l p
      · exact (h.shield.hol hp hl i.1 i.2).congr fun x hx =>
          (by rw [row_rub, ite_eq_left (h.portico_move hx hl)])
      · exact (Hol.const 0).congr fun x hx =>
          (by rw [row_rub, ite_eq_right (mt (h.portico_hood hx).mp hl)])
    · rw [b.row_off _ he]
      exact .const _

theorem soot_eq (l) (hz : z ∈ f.onBench) :
    b.soot l z = f.road.play (b.row l) z := by
  let w := fun a => gleam f a z * b.row l a z.2.2
  calc
    _ = ∑ᶠ i, w (rub i) := by
      by_cases hl : portico f l z.2.2
      · simp only [soot, Glass.chi, w, row_rub, ite_eq_left hl]
      · simp [soot, w, row_rub, hl]
    _ = ∑ᶠ a, w a := reindex rub_inj w (fun a ha => by simp [w, b.row_off _ ha])
    _ = _ := finsum_eq_sum_of_support_subset w fun a ha =>
      (b.stage.room _ hz).mem_of (h.row_ne hz (right_ne_zero_of_mul ha)).2.1
        (b.paying.trans (limit_le _))

theorem soot_line [FourierTheory] (l) :
    Line f (inkCost f) 0 (b.soot l) ∧
    ∀ a, f.road.Tickets a → f.bench.EqOn (f.road.band a (b.soot l)) (b.row l a) :=
  line_play b.stage (h.bands l) (b.paying.trans (limit_le _))
    (fun _ hp ne => (h.row_ne hp ne).1) (fun _ hz => h.soot_eq l hz)

theorem soot_price (l) (hz : z ∈ f.onBench) :
    Price (-10 * f.c.ω) (b.soot l z) := by
  rw [soot]
  split
  · rename_i hl
    rw [h.shield.chi_eq hz hl (Shield.finite_choir b.won _).coe_toFinset.ge]
    exact Price.sum fun i _ => by simpa only [zero_add] using
      (price_gleam (rub (f := f) i) z).mul (h.shield.price hz hl i.1 i.2)
  · exact .zero

theorem soot_launch (hl : portico f l z.2.2) (hz : z ∈ f.onBench)
    (hd : f.c.DeckY (z.2.2.2.2 - f.start l)) :
    b.soot l z = 0 := by
  simp [soot, Glass.chi, hl, h.shield.launch hz hl hd]

/-- Internal sum over primary waves. -/
theorem soot_lift [GenericTheory] [FourierTheory] (l) :
    LiftsOn (b.soot l) {z | z ∈ f.onBench ∧ portico f l z.2.2} := by
  let x (a : Bool) (z : Cyl) (j : f.Glider) :=
    gleam f (noteOf a j) z * b.g.solo a l j z.2.2
  suffices hx : LiftsOn (fun z => ∑ a, ∫ᶻ j, x a z j ∂tabZ f.Glider)
      {z | z ∈ f.onBench ∧ portico f l z.2.2} by
    refine hx.congr fun z hz => ?_
    have hf := Shield.finite_choir b.won z.2.2
    rw [soot, ite_eq_left hz.2, h.shield.chi_eq hz.1 hz.2 hf.coe_toFinset.ge,
      Ticket.pairs, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => tabInt_finset _ (fun j hj => ?_)
    exact mul_eq_zero_of_right _ (by_contra fun ne =>
      hj (hf.mem_toFinset.mpr (h.shield.sings hz.1 hz.2 ne)))
  apply LiftsOn.sum
  intro a _
  apply LiftsOn.tabIntOn
  apply LiftsOn.mul
  · exact (b.benched.arg.comp (f := fun z : Cyl × f.Glider => (noteOf a z.2, z.1))
      (.pair (.label_primary (.snd .id) (.const _)) (.fst .id)) (fun _ _ => trivial)).phase
  · exact (h.shield.lifts a l).comp (f := fun z : Cyl × f.Glider => (z.2, z.1.2.2))
      (.pair (.snd .id) (.snd (.snd (.fst .id)))) (fun _ hz => hz.1)

end Burner

theorem ink_eq (b : Batch f σ) (q z) :
    b.ink q z = J.Word.dot (look q) (b.stroke z) := rfl

theorem ink_single (b : Batch f σ) {n : ℤ} (he : look q = Finsupp.single l n) (z) :
    b.ink q z = (n * -KC.I) * b.soot l z := by
  rw [ink_eq, he, J.Word.single_dot, stroke_eq, zsmul_eq_mul, mul_assoc]

theorem ink_beam (b : Batch f σ) (l n z) :
    b.ink (charge (.beam l n)) z = (n * -KC.I) * b.soot l z :=
  b.ink_single ((look_charge _ (Register.Label.clear_beam ..))) z

theorem portico_beam {n : ℤ} (hn : n ≠ 0)
    (hp : ED.Here f.road (.beam l n) p) :
    portico f l p :=
  portico_of hp.2 (by simpa using hn)

namespace Burner
variable (h : b.Burner)
include h

theorem wicks [GenericTheory] [FourierTheory] : b.Wicks where
  price q {_} hz := by
    rw [ink_eq]
    refine price_dot fun l _ => ?_
    rw [stroke_eq]
    simpa only [zero_add] using Price.I.neg.mul (h.soot_price l hz)
  ink q := by
    rw [funext (b.ink_eq q)]
    change Line _ _ _ (fun z => ∑ l ∈ (look q).support, look q l • b.stroke z l)
    simp only [stroke_eq, zsmul_eq_mul, ← mul_assoc]
    exact Wire.sum fun l _ => (h.soot_line l).1.const_smul _
  launch hn hp hd := by
    rw [ink_beam, h.soot_launch (portico_beam hn hp) hp.1 hd, mul_zero]
  lifts he := by
    obtain ⟨l, n, hn, rfl⟩ := he
    rw [funext (b.ink_beam l n)]
    exact .mul (.const _) ((h.soot_lift l).mono fun _ hp => ⟨hp.1, portico_beam hn hp⟩)

theorem stroke_market {τ} (hz : z ∈ f.onBench) (hm : market f τ z.2.2) :
    Price 0 (∑ i, b.stroke z (τ, i)) := by
  simp only [stroke, ite_eq_left (market_portico hm _)]
  exact h.shield.ink_marketable b.won hz hm

end Burner

theorem OK.symm (h : b.OK d) (hz : z ∈ f.onBench) :
    (b.M d z).IsSymm :=
  ((h.row.bg.symm hz).add (h.row.y.symm hz)).smul (b.cash d)

/-! ## Pin wave and bias -/

section
variable [FourierTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [Bare.Theory]

theorem pin_off (b : Batch f σ) (ht : f.road.Tickets ℓ) (hp : p ∈ f.bench)
    (he : ℓ ∉ Set.range rub) :
    f.road.band ℓ (b.M (token .pin)) p = 0 := by
  by_contra ne
  obtain ⟨j, a, rfl⟩ := b.pin_only ht hp ne
  exact he ⟨(a, j), rfl⟩

theorem line_pin (b : Batch f σ) :
    Line f (payload (token (c := f.c) (σ := σ) .pin)) 0 (b.M (token .pin)) where
  meter := (b.step .pin).M_tunes.wheels
  hears ht hp ne := by
    obtain ⟨j, a, rfl⟩ := b.pin_only ht hp ne
    exact charge_of_D _ rfl

theorem fuel_pin (b : Batch f σ) (hz : z ∈ f.onBench) :
    (b.fuel 0 (token .pin) z).1 = b.M (token .pin) z := by
  have h := b.step .pin
  rw [h.fuel_value hz, b.Z_soft, rawM, b.line_pin.chop_eq b.stage h.wall hz, ite_eq_left rfl]

namespace Burner
variable (h : b.Burner)
include h

theorem ward_lane (hp : p ∈ f.bench) (hl : portico f l p) (ht : f.road.Tickets ℓ) :
    let r := baton f true l p
    Price (0.5 * priceKey f)
      (2 * (r ⬝ᵥ fun i => listen f ℓ p (dx f.c i (b.soot l))) -
        f.c.brass * (r ⬝ᵥ (f.road.band ℓ (b.M (token .pin)) p *ᵥ r))) := by
  dsimp only
  obtain ⟨k, e⟩ := h.soot_line l
  have he {v} (hv : (f.road.hood .regular p).EqOn (b.row l ℓ) v) :
      (fun i => listen f ℓ p (dx f.c i (b.soot l))) =
        fun i => f.c.der (f.road.momentum ℓ) i v p :=
    funext fun i => ((k.meter.differentiated b.stage (b.paying.trans (limit_le _)) i).2 _ ht hp).trans
      (f.c.der_congr (Filter.mem_of_superset Stage.hood_near
        (fun _ hx => (e _ ht (b.stage.closed p hp hx)).trans (hv hx))) rfl i)
  by_cases hm : ℓ ∈ Set.range rub
  · obtain ⟨j, rfl⟩ := hm
    rw [he (v := b.g.solo j.1 l j.2)
      (fun x hx => by rw [row_rub, ite_eq_left (h.portico_move hx hl)]),
      rub, h.toLit.note _ _ hp]
    exact h.shield.shift hp hl j.1 j.2
  rw [he (v := fun _ => 0) (fun x _ => congrFun (b.row_off l hm) x),
    b.pin_off ht hp hm]
  simp [Chance.der_zero]

/-- Ward bias, pointwise on the cylinder. -/
theorem ward (hz : z ∈ f.onBench) (hl : portico f l z.2.2) :
    let r := baton f true l z.2.2
    Price (0.5 * priceKey f)
      (2 * (r ⬝ᵥ fun i => dx f.c i (b.soot l) z) -
        f.c.brass * (r ⬝ᵥ (b.M (token .pin) z *ᵥ r))) := by
  dsimp only
  have hw := b.paying.trans (limit_le _)
  have e : (fun i => dx f.c i (b.soot l) z) =
      ∑ a ∈ f.road.roll z.2.2,
        gleam f a z • (fun i => listen f a z.2.2 (dx f.c i (b.soot l))) := by
    funext i
    rw [Finset.sum_apply]
    exact ((h.soot_line l).1.meter.differentiated b.stage hw i).1.expand b.stage hw hz
  rw [e, b.line_pin.meter.expand b.stage (b.step .pin).wall hz, Road.play, dotProduct_sum,
    Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Price.sum fun a ha => ?_
  have t := (price_gleam a z).mul (h.ward_lane hz hl ((b.stage.room _ hz).tickets ha))
  rw [dotProduct_smul, stage_def, Matrix.smul_mulVec, dotProduct_smul]
  rw [zero_add] at t
  convert! t using 1
  simp only [gleam, smul_eq_mul]; ring

end Burner
end

/-! ## Brazier certification -/

theorem hearth [ArcTheory] (b : Batch f σ) (hp : p ∈ f.bench) :
    Hearth (priceKey f) b.Λ (f.c.volume p) (f.c.spot p) := by
  have hh := room_price f
  exact ⟨key_pos f, (b.rock.ground (b.benched.rock hp)
    (b.ready.prepped.price.mono (by unfold Chance.flagFee; linarith))).weaken
      (by unfold Chance.flagFee dust; linarith)⟩

theorem table (b : Batch f σ) (hz : z ∈ f.onBench) :
    q ∈ (b.stoveAt z).table ↔ Alive f z.2.2 q :=
  mem_stock b.stage hz

theorem Burner.warm (g : b.Burner) (hz : z ∈ f.onBench) :
    (b.stoveAt z).Warm where
  metric := b.rock.metric (b.benched.rock hz)
  two := le_max_left ..
  origin := stock_zero b.stage hz
  nil q := congrFun (b.rawJ_zero q) z
  fee ht := by
    obtain ⟨hq, rfl⟩ := Brazier.mem_tuples.mp ht
    rw [← neg_sub]
    exact (price_fee b.won (fun i => (b.table hz).mp (hq i))
      (fun _ hm => g.stroke_market hz hm)).neg

variable [FourierTheory] [ArcTheory] [ElemTheory]

theorem OK.stock (h : b.OK d) (hz : z ∈ f.onBench) :
    (b.stoveAt z).Stock d :=
  fun _ le q hn => by_contra fun ne =>
    let hu := h.mono le
    hn ((hu.lineJ q).in_stock b.stage hu.thru hz ne)

theorem OK.kindled (h : b.OK d) (g : b.Burner) (hz : z ∈ f.onBench) :
    (b.stoveAt z).Kindled (priceKey f) d :=
  ⟨b.hearth hz, g.warm hz, h.stock hz⟩

section
variable [TransferTheory] [FilterTheory] [Bare.Theory]
variable {t : Ticket f}

theorem OK.has (h : b.OK d) (hd : d ≤ t.degree) (hz : z ∈ f.onBench) :
    (b.stoveAt z).Has t.pattern d where
  fit := t.fits_degree.mono hd
  stock := h.stock hz
  raw {c} le q hn := by
    by_contra ne
    have hu := h.mono le
    obtain ⟨a, ha, e, nz⟩ := chop_ne ne
    have ht := (b.stage.room _ hz).tickets ha
    have ho : Origin f c a := by_contra fun hno =>
      nz ((hu.absent ht hno).jets hu ht hz)
    exact hn (e ▸ ho.paid (le.trans hd))

end

/-! ## Twisted jump -/

def smoke (b : Batch f σ) (q : Charges f) (z : Cyl) : Smoke where
  s i := dx f.c i (b.ink q) z
  ds i j := dx f.c i (dx f.c j (b.ink q)) z

variable [GenericTheory]

theorem Burner.ink_hol (g : b.Burner) (hz : z ∈ f.onBench) (q) :
    HolAt (b.ink q) z :=
  (g.wicks.ink q).meter.holAt b.stage (b.paying.trans (limit_le _)) hz

theorem OK.fuel_eq (h : b.OK d) (g : b.Burner) (hz : z ∈ f.onBench) (q) :
    b.fuel q d z = f.c.jet (b.Z q d) z + (b.stoveAt z).ash (b.smoke q z) q d := by
  let F := shift pinTag (b.ink q z) (fun c => f.c.jet (b.rawM q c) z)
  let G := (b.stoveAt z).fuel q
  have e : ∀ c ≤ d, F c = G c :=
    fun c hc => shift_congr fun _ k => (h.mono (k.le.trans hc)).jet_rawM q hz
  have e' {u v : Index f.c σ → Jet} (k : ∀ c ≤ d, u c = v c) (c) (hc : c ≤ d) :
      bump pinTag u c = bump pinTag v c := by
    unfold bump; split; rfl; exact k _ (tsub_le_self.trans hc)
  have hy (c) (hc : c ≤ d) : HolAt (b.rawM q c) z :=
    let h' := h.mono hc
    (h'.lineM q).meter.holAt b.stage h'.wall hz
  change G d = _
  rw [← e _ le_rfl, jet_roll pinTag f.c (g.ink_hol hz q) hy F rfl, e' e _ le_rfl,
    e' (e' e) _ le_rfl]
  rfl

theorem OK.force_eq [Bare.Theory] (h : b.OK d) (g : b.Burner)
    (hz : z ∈ f.onBench) (hq : q ≠ 0) :
    b.force q d z =
      (b.stoveAt z).many q d + (b.stoveAt z).flow (b.smoke q z) q d := by
  rw [force, h.fuel_eq g hz q, add_sub_cancel_left, h.urge_eq hz, ite_eq_right hq, add_zero,
    add_comm, add_assoc]
  rfl

end Batch

/-! ## Width calculus

Local through-hood price estimates, and the soft momentum case.
-/

abbrev hood (f : Gateway) (p : Place) := f.road.hood .regular p

abbrev breezeCost (f : Gateway) := 200 * f.c.ω

abbrev Through (f : Gateway) (p : Place) {V : Type} [Prices V] (r : ℝ) (u : Place → V) :=
  ∀ x ∈ hood f p, Price r (u x)

def Pass (f : Gateway) (p : Place) {V : Type} [Prices V] [Arcs V]
    (r : ℝ) (u : Place → V) :=
  Hol u (hood f p) ∧ Through f p r u

namespace Batch

variable {σ : Type} [Finite σ] {d : Index f.c σ} {b : Batch f σ}

/-- Adding in the hood path widths. -/
structure Comb (b : Batch f σ) : Prop extends b.Burner where
  path {p : Place} : p ∈ f.bench → ∀ x ∈ hood f p, ∀ i (t : K), High (breezeCost f) t →
    x + t • f.c.velocity i ∈ hood f p

abbrev Plays (f : Gateway) (p : Place) := f.road.Plays f.c.wall p

theorem closed (b : Batch f σ) (hp : p ∈ f.bench) : hood f p ⊆ f.bench :=
  b.stage.closed _ hp

theorem stable (b : Batch f σ) (hp : p ∈ f.bench)
    (hx : x ∈ hood f p) : Plays f p ℓ → Plays f x ℓ :=
  (b.stage.stable hp hx le_rfl).mp

theorem rigAt (b : Batch f σ) (hp : p ∈ f.bench) (hl : Plays f p ℓ) :
    f.RigAt ℓ p :=
  b.usable.rig.here ⟨by simpa only [mul_comm] using hp.1.price, hl⟩

theorem wide (b : Batch f σ) (hp : p ∈ f.bench) (hl : Plays f p ℓ) :
    Hol (f.road.momentum ℓ) (hood f p) :=
  (b.rigAt hp hl).hol.mono (b.benched.regular _)

theorem soft (b : Batch f σ) (hp : p ∈ f.bench) (hl : Plays f p ℓ) (h0 : charge ℓ = 0) :
    Price (-1.01 * f.c.ω) (f.road.momentum ℓ p) := by
  simpa [(charge_eq_zero ℓ hl.clear).mp h0] using (b.rigAt hp hl).diff

theorem soft_pass (b : Batch f σ) (hp : p ∈ f.bench) (hl : Plays f p ℓ) (h0 : charge ℓ = 0) :
    Pass f p (-breezeCost f) (f.road.momentum ℓ) :=
  ⟨b.wide hp hl, fun _ hx =>
    (b.soft (b.closed hp hx) (b.stable hp hx hl) h0).mono
      (by unfold breezeCost; linarith only [(room_price f).1])⟩

variable [ArcTheory]

theorem Comb.pack (g : b.Comb) (hp : p ∈ f.bench)
    {r} {P : Chance.Covector} {u : Place → KM}
    (hu : Pass f p r u) (hP : Pass f p (-breezeCost f) P) :
    Count (breezeCost f) r (f.c.pack P u p) :=
  f.c.count_pack Stage.wide hu.1 hP.1 hu.2 hP.2 (g.path hp) Road.hood_self

variable [FourierTheory] [ElemTheory]

theorem Comb.dx_free (g : b.Comb) {r n} (hn : n ≤ f.c.wall) {u : Cyl → KC}
    (hu : Line f n 0 u) (hr : ∀ z ∈ f.onBench, Price r (u z)) (i : Fin 4) :
    Line f n 0 (dx f.c i u) ∧
    ∀ z ∈ f.onBench, Price (r - breezeCost f) (dx f.c i u z) := by
  obtain ⟨h, e⟩ := hu.meter.differentiated b.stage hn i
  have hv : Line f n 0 (dx f.c i u) :=
    ⟨h, fun {a p} ht hp ne => by
      by_contra hn
      have he : Filter.EventuallyEq (nhdsZ p) (f.road.band a u) (fun _ => 0) :=
        Filter.mem_of_superset (b.open_bench.near hp) (fun _ hx =>
          by_contra fun nz => hn (hu.hears ht hx nz))
      exact ne (by rw [e _ ht hp, f.c.der_congr he rfl, f.c.der_zero])⟩
  refine ⟨hv, fun z hz => ?_⟩
  rw [h.expand b.stage hn hz, Road.play]
  refine Price.sum fun a ha => ?_
  rw [stage_def]
  by_cases ne : f.road.band a (dx f.c i u) z.2.2 ≠ 0
  · have hl := (b.stage.room _ hz).mem.mp ha
    have ht := hl.toAllowed
    have hh := b.soft_pass hz hl (hv.hears ht hz ne)
    rw [e _ ht hz]
    refine ((Price.phase _).smul (f.c.price_der (r := r) (hu.meter.hol _ hz _ ht)
      (fun _ hx => hu.meter.band_price (b.closed hz hx) (fun _ _ => hr _ (b.closed hz hx)))
      Road.hood_self (hh.2 _ Road.hood_self) i (g.path hz _ Road.hood_self i))).mono (by simp)
  · rw [not_ne_iff.mp ne, smul_zero]; exact .zero

variable [GenericTheory]

theorem Comb.costs (g : b.Comb) (hz : z ∈ f.onBench) (q) :
    (b.smoke q z).Costs (dust (priceKey f)) := by
  have hn := b.paying.trans (limit_le _)
  have d₁ := g.dx_free hn (g.wicks.ink q) (fun _ hx => g.wicks.price q hx)
  have d₂ j := g.dx_free hn (d₁ j).1 (d₁ j).2
  constructor
  · exact fun i => ((d₁ i).2 z hz).mono (by unfold breezeCost dust; linarith only [room_price f])
  · exact fun i j => ((d₂ j i).2 z hz).mono (by unfold breezeCost dust; linarith only [room_price f])

namespace Soft

variable {r : ℝ} (h : b.Soft d r) (g : b.Comb)
include h g

omit [ArcTheory] [ElemTheory] in
theorem soft_pass (hp : p ∈ f.bench) (hl : Plays f p ℓ) (h0 : charge ℓ = 0) :
    Pass f p (r - slotFee f) (b.lane d ℓ) := by
  have ht := hl.toAllowed
  refine ⟨(h.bands g.wicks).hol p hp ℓ ht, fun _ hx => ?_⟩
  rw [h.toOK.lane_soft ht (b.closed hp hx) h0]
  exact h.paid g.toLit ht ((charge_eq_zero _ hl.clear).mp h0) (b.closed hp hx)

theorem fuel (hz : z ∈ f.onBench) :
    Count (dust (priceKey f)) (r - slotFee f) (b.fuel 0 d z) := by
  rw [h.toOK.fuel_soft hz, h.toOK.assemble_jet g.wicks hz]
  refine Count.sum fun _ ha => ?_
  obtain ⟨he, hl, _⟩ := of_roster b.stage hz ha
  have ha := hl.mono (b.stage.room _ hz).braid le_rfl (limit_le _)
  exact ((g.pack hz (h.soft_pass g hz ha he) (b.soft_pass hz ha he)).smul_zero
    (price_gleam _ _)).weaken le_rfl (by unfold breezeCost dust; linarith only [room_price f])

end Soft

variable [Bare.Theory]

/- Upgrading a pointwise nonlinear price to bench income. -/

omit [GenericTheory] in
theorem OK.soft (h : b.OK d) {r}
    (hc : b.Covered d) (hr : r ≤ 20 * priceKey f)
    (hi : d = token .pin → r ≤ 0.995 * priceKey f)
    (hf : ∀ z ∈ f.onBench, Price r ((b.stoveAt z).fire 0 d)) :
    b.Soft d r where
  toOK := h
  toCovered := hc
  le := hr
  pin := hi
  pay ht hn hp := by
    rw [h.urge_soft ht hp (charge_of_D _ hn), b.urge_soft]
    refine (h.lineS 0).meter.band_price hp (fun _ _ => ?_)
    rw [← b.urge_soft, h.urge_eq hp, ite_eq_left rfl, ← Brazier.soft_eq]
    exact (hf _ hp).add ((hc.issue h hp).mono hr)

abbrev Tender (b : Batch f σ) (d : Index f.c σ) :=
  ∀ z ∈ f.onBench, (b.stoveAt z).Tender (priceKey f) d

theorem Comb.pin (g : b.Comb) : b.Tender (token .pin) :=
  fun _ hz => ⟨(b.pin_soft.fuel g hz).mono (by unfold slotFee; linarith only [room_price f]),
    fun n => (n rfl).elim⟩

theorem OK.tender (h : b.OK d) (g : b.Comb) (hc : b.Covered d)
    (hf : ∀ z ∈ f.onBench, Price (1.97 * priceKey f) ((b.stoveAt z).fire 0 d)) :
    b.Tender d ∧ (sharp d ≤ b.wt d → Secured b.s d) := by
  obtain rfl | ne := eq_or_ne d (token .pin)
  · exact ⟨g.pin, fun he => b.pin_soft.secure g.toLit
      (by unfold slotFee; linarith only [he, room_price f])⟩
  have k := h.soft hc (by linarith only [key_pos f]) (fun e => (ne e).elim) hf
  refine ⟨fun z hz => ?_, fun he => k.secure g.toLit
    (by unfold slotFee; linarith only [he, room_price f])⟩
  have w := k.fuel g hz
  exact ⟨w.mono (by unfold slotFee; linarith only [room_price f]),
    fun _ => w.mono (by unfold slotFee; linarith only [room_price f])⟩

end Batch

/-! ## Hard fee

Any charge has an associated central momentum (`crack`). We allow all
low-scale discrepancies to be measured separately. This gives the
plane-jet precision needed both in pricing the drift and in the
boosted comparison.
-/

abbrev ringD (f : Gateway) (l : f.Leaf) := f.road.momentum (.beam l 1)

def crack (f : Gateway) (q : Charges f) (p : Place) : Fin 4 → K :=
  J.Word.dot (look q) (fun l => ringD f l p)

section
omit [Request] [Design] [Forecast]

/-- Complexification. -/
def steel : (Fin 4 → K) →ₗ[K] (Fin 4 → KC) :=
  LinearMap.pi (fun i => (Algebra.linearMap K KC).comp (LinearMap.proj i))

theorem steel_price {r} {x} (h : Price r x) : Price r (steel x) :=
  fun i => (h.apply i).ofK

end

/-- Hard plane at a charge. -/
def base (f : Gateway) (p : Place) (q : Charges f) :=
  steel (crack f q p)

/-- Hard planes at signed D leaves. -/
def drums (f : Gateway) (p : Place) : Drums f.register :=
  fun a l => orient a • steel (ringD f l p)

theorem base_neg (q : Charges f) (p) :
    base f p (-q) = -base f p q := by
  simp [base, crack]

theorem base_single {k : ℤ} (e : look q = Finsupp.single l k) (p) :
    base f p q = k • steel (ringD f l p) := by
  rw [base, crack, e, J.Word.single_dot, map_zsmul]

theorem base_haul (a τ i p) :
    base f p (haul a τ {i}) = drums f p a (τ, i) :=
  base_single (look_haul_singleton ..) p

namespace Batch

variable {σ : Type} [Finite σ] {d : Index f.c σ} {b : Batch f σ}

section
variable (b)
include b

theorem true_beam (hl : portico f l p) : f.c.TrueBeam (ringD f l) p :=
  (b.usable.rig.solo.beam hl.1).beam one_ne_zero

theorem ring_price (hl : portico f l p) : Price (-priceKey f) (ringD f l p) :=
  (b.true_beam hl).price

theorem drums_price (hl : portico f l p) (a) :
    Price (-priceKey f) (drums f p a l) :=
  price_zsmul (steel_price (b.ring_price hl)) _

theorem base_price (hl : Plays f p ℓ) : Price (-priceKey f) (base f p (charge ℓ)) := by
  rw [base, crack, look_charge _ hl.clear]
  exact steel_price (price_dot (fun _ ne => b.ring_price (portico_of hl ne)))

theorem diff (hp : p ∈ f.bench) (hl : Plays f p ℓ) :
    Price (-1.01 * f.c.ω) (f.road.momentum ℓ p - crack f (charge ℓ) p) := by
  rw [crack, look_charge _ hl.clear]
  exact (b.rigAt hp hl).diff

theorem hard (hp : p ∈ f.bench) (hl : Plays f p ℓ) :
    Price (-priceKey f) (f.road.momentum ℓ p) := by
  rw [← sub_add_cancel (f.road.momentum ℓ p) (crack f (charge ℓ) p)]
  refine ((b.diff hp hl).mono (by linarith only [room_price f])).add ?_
  rw [crack, look_charge _ hl.clear]
  exact price_dot (fun _ ne => b.ring_price (portico_of hl ne))

theorem hard_pass (hp : p ∈ f.bench) (hl : Plays f p ℓ) :
    Pass f p (-priceKey f) (f.road.momentum ℓ) :=
  ⟨b.wide hp hl, fun _ hx => b.hard (b.closed hp hx) (b.stable hp hx hl)⟩

theorem base_alive (h : Alive f p q) :
    Price (-priceKey f) (base f p q) :=
  steel_price (price_dot (fun _ ne => b.ring_price (h.port b.won ne)))

theorem base_diff (hp : p ∈ f.bench) (hl : Plays f p ℓ) :
    Price (-breezeCost f)
      (steel (f.road.momentum ℓ p) - base f p (charge ℓ)) := by
  rw [base, ← map_sub]
  exact steel_price ((b.diff hp hl).mono
    (by unfold breezeCost; linarith only [(room_price f).1]))

end

variable [ArcTheory]

theorem Comb.lane_err (g : b.Comb) (hp : p ∈ f.bench) (hl : Plays f p ℓ)
    {r} {u} (hu : Pass f p r u) :
    Count (priceKey f) (r + priceKey f - breezeCost f)
      (f.c.pack (f.road.momentum ℓ) u p - plane (base f p (charge ℓ)) (u p)) := by
  have hw := b.hard_pass hp hl
  rw [← sub_add_sub_cancel _ (plane (steel (f.road.momentum ℓ p)) (u p))]
  refine Count.add ?_ (count_plane_sub (steel_price (b.hard hp hl))
    (b.base_price hl) (b.base_diff hp hl) (hu.2 _ Road.hood_self))
  refine count_pack_plane (by unfold breezeCost; linarith only [room_price f])
    (hu.1.atZ Stage.hood_near) (hw.1.atZ Stage.hood_near)
    (g.pack hp hu ⟨.const _, fun _ _ => .zero⟩)
    (b.hard hp hl) (fun i j => ?_)
  exact price_difZ (hw.1.apply j) (fun _ hx => (hw.2 _ hx).apply j)
    (g.path hp _ Road.hood_self i)

/-- Uniform bid on lane amplitudes of this charge. -/
structure Offer (b : Batch f σ) (d : Index f.c σ) (q : Charges f) (r : ℝ) : Prop where
  lane {ℓ : _} {p : _} : charge ℓ = q → ED.Here f.road ℓ p → Price r (b.lane d ℓ p)

variable {r : ℝ} [GenericTheory] [FourierTheory]

namespace Offer

variable (e : b.Offer d q r) (h : b.OK d) (g : b.Comb)
include e h g

omit [ArcTheory] in
theorem pass (hp : p ∈ f.bench) (hl : Plays f p ℓ) (he : charge ℓ = q) :
    Pass f p r (b.lane d ℓ) :=
  ⟨(h.bands g.wicks).hol p hp ℓ hl.toAllowed,
   fun _ hx => e.lane he ⟨b.closed hp hx, b.stable hp hx hl⟩⟩

omit [ArcTheory] in
theorem price (hz : z ∈ f.onBench) : Price r (b.Z q d z) := by
  rw [h.assemble g.wicks hz]
  refine Price.sum fun a ha => ?_
  obtain ⟨he, hl, _⟩ := of_roster b.stage hz ha
  simpa only [zero_add] using (price_gleam a z).smul
    (e.lane he ⟨hz, hl.mono (b.stage.room _ hz).braid le_rfl (limit_le _)⟩)

variable [ElemTheory]

theorem err (hz : z ∈ f.onBench) :
    Count (priceKey f) (r + priceKey f - breezeCost f)
      (f.c.jet (b.Z q d) z - plane (base f z.2.2 q) (b.Z q d z)) := by
  rw [h.assemble_jet g.wicks hz, h.assemble g.wicks hz, map_sum, ← Finset.sum_sub_distrib]
  refine Count.sum fun a ha => ?_
  obtain ⟨rfl, hl, _⟩ := of_roster b.stage hz ha
  have ha := hl.mono (b.stage.room _ hz).braid le_rfl (limit_le _)
  rw [map_smul, ← smul_sub]
  exact (g.lane_err hz ha (e.pass h g hz ha rfl)).smul_zero (price_gleam _ _)

theorem bake (hz : z ∈ f.onBench) {s} (hs : r ≤ s + 0.29 * priceKey f)
    (hu : ∀ c < d, Under pinTag c d → Count (priceKey f) s (b.fuel q c z)) :
    Brazier.Bake (priceKey f) (base f z.2.2 q) r (b.fuel q d z) := by
  by_cases nil : b.fuel q d z = 0
  · rw [nil]; exact .zero
  have ha : Alive f z.2.2 q :=
    (b.table hz).mp ((h.lineFuel g.wicks q).in_stock b.stage h.thru hz nil)
  have ee := h.fuel_value hz q
  have pe : Price r (b.fuel q d z).1 := ee.symm ▸ e.price h g hz
  refine Brazier.bake (b := b.stoveAt z) (key_pos f) (b.base_alive ha)
    (g.costs hz q) hs hu pe ?_
  change Count _ _ (b.fuel q d z - _ - plane _ (b.fuel q d z).1)
  rw [ee, h.fuel_eq g.toBurner hz q, add_sub_cancel_right]
  exact (e.err h g hz).mono (by unfold breezeCost; linarith only [room_price f])

end Offer
end Batch

/-! ## Normalizing the ring -/

abbrev bronze (f : Gateway) : KC := f.c.brass

theorem bronze_price (f : Gateway) : ExactPrice (-priceKey f) (bronze f) :=
  (ExactPrice.mon _).ofK

section
omit [Request] [Design] [Forecast]

theorem steel_smul (x) (r : K) : steel (r • x) = (r : KC) • steel x :=
  (steel.map_smul ..).trans (algebraMap_smul KC r _).symm

theorem steel_inv (A : Matrix (Fin 4) (Fin 4) K) :
    (A.map (algebraMap K KC))⁻¹ = A⁻¹.map (algebraMap K KC) := by
  rw [← RingHom.mapMatrix_apply, Matrix.inv_def, Matrix.inv_def,
    ← RingHom.map_det, ← RingHom.map_adjugate]
  ext i j : 1
  simp

theorem steel_dot (A : Matrix (Fin 4) (Fin 4) K) (p q) :
    Tree.dot (A.map KC.ofK) (steel p) (steel q) = Tree.dot A p q := by
  change _ ⬝ᵥ ((A.map (algebraMap K KC))⁻¹ *ᵥ steel q) =
    algebraMap K KC (p ⬝ᵥ (A⁻¹ *ᵥ q))
  rw [steel_inv, RingHom.map_dotProduct]
  congr 1
  exact funext fun i => ((algebraMap K KC).map_mulVec _ _ i).symm

end

theorem meter_inv (f : Gateway) (p) :
    (f.c.met p)⁻¹ = (f.c.gp p)⁻¹.map (algebraMap K KC) :=
  steel_inv _

theorem nail_ring (a) : nail f a l p = ((orient a : K) / f.c.brass) • ringD f l p := by
  rw [ringD, momentum, Road.chirp_beam_one]
  rfl

theorem nail_steel (a) :
    steel (nail f a l p) = (bronze f)⁻¹ • drums f p a l := by
  rw [nail_ring, steel_smul, KC.ofK_div, KC.ofK_intCast, div_eq_inv_mul, mul_smul,
    Int.cast_smul_eq_zsmul]
  rfl

theorem nail_up (a) :
    bronze f • steel (nail f a l p) = drums f p a l := by
  rw [nail_steel, smul_smul, mul_inv_cancel₀ (bronze_price f).ne_zero, one_smul]

theorem baton_eq (a) :
    baton f a l p = (f.c.met p)⁻¹ *ᵥ steel (nail f a l p) := by
  rw [meter_inv]
  exact funext fun i => (algebraMap K KC).map_mulVec _ _ i

theorem base_nail {k : ℤ} (e : look q = Finsupp.single l k) (p) :
    base f p q = (k * bronze f : KC) • steel (nail f true l p) := by
  rw [base_single e, mul_smul, nail_up, Int.cast_smul_eq_zsmul, drums, orient_true, one_smul]

namespace Batch

variable {σ : Type} [Finite σ] {b : Batch f σ}

section

variable [GenericTheory] [TransferTheory] [FilterTheory] [ArcTheory]
  [ElemTheory] [FourierTheory] [Bare.Theory]

omit [GenericTheory] [TransferTheory] [FilterTheory] [Bare.Theory] in
theorem Comb.smokeQ (g : b.Comb) (hz : z ∈ f.onBench)
    {k : ℤ} (e : look q = Finsupp.single l k) :
    (b.smoke q z).q = (k : KC) • (fun i => dx f.c i (b.soot l) z) := by
  have hw := (g.soot_line l).1.meter.holAt b.stage (b.paying.trans (limit_le _)) hz
  funext i
  change KC.I * difZ (b.ink q) z _ = _ * difZ (b.soot l) z _
  rw [funext (b.ink_single e), (HolAt.const _).difZ_mul hw, difZ_const, zero_mul, zero_add,
    ← mul_assoc, mul_left_comm KC.I, mul_neg, KC.I_mul_I]
  simp

theorem Comb.moist (g : b.Comb) (hz : z ∈ f.onBench) (hl : portico f l z.2.2)
    {k : ℤ} (e : look q = Finsupp.single l k) :
    (b.stoveAt z).Moist (priceKey f) (b.smoke q z) (base f z.2.2 q) where
  tender := g.pin z hz
  symm := by
    change (b.fuel 0 (token .pin) z).1.IsSymm
    rw [b.fuel_pin hz]; exact (b.step _).symm hz
  echo := by
    have hp := ((Price.intCast k).pow 2).mul (bronze_price f).price
    have h := (hp.mul (g.ward hz hl)).mono
      (show -0.6* priceKey f ≤ _ by norm_num; linarith only [key_pos f])
    have hs := (b.rock.metric (b.benched.rock hz)).isSymm
    change Price _ (Stress.echo _ (f.c.met z.2.2) _ (b.fuel 0 (token .pin) z).1)
    rw [b.fuel_pin hz, Stress.echo, Tree.dot, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hs.inv.eq, g.smokeQ hz e, base_nail e,
      Matrix.mulVec_smul, ← baton_eq, dotProduct_smul, smul_dotProduct,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
    convert! h using 1
    simp only [smul_eq_mul, bronze]
    ring

end
end Batch

end

/-! ## Hard carriers: polarization, inversion and sharp pricing -/

open ZoomCalc
open Road Bare Spool
open scoped Matrix

section
variable [Zoom] {g : KM} {w : Tree.V KC}

theorem null_scale (h : Tree.sq g w = 0) (c : KC) : Tree.sq g (c • w) = 0 := by
  change w ⬝ᵥ _ = 0 at h
  rw [Tree.sq, Tree.dot, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, h, smul_zero, smul_zero]

theorem polar_scale {y} (h : Tree.Polar g w y) (c : KC) : Tree.Polar g (c • w) y :=
  ⟨null_scale h.null c, h.symm,
    by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h.transverse, smul_zero], h.trace⟩

theorem write_scale {c : KC} (ne : c ≠ 0) (E : KM) :
    Pit.write g E (c • w) = Pit.write g E w := by
  have e : Pit.pitch E (c • w) = Pit.pitch E w := by
    funext i
    rw [Pit.pitch, Pit.pitch, Pit.gain, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ ne]
    rfl
  have q : Pit.co g E (c • w) = Pit.co g E w := by
    funext i; simp only [Pit.co, Pit.wing, e]
  funext t; rw [Pit.write, Pit.pol, q]; rfl

theorem get_polar (hn : Tree.sq g w = 0) {E : KM} (ne : Pit.gain E w ≠ 0) {y}
    (ht : SW.TT g⁻¹ (Pit.nullify g g⁻¹ E w) (Pit.back E) y) :
    Tree.Polar g w y := by
  have ns : SW.sq g⁻¹ (Pit.normalized E w) = 0 := null_scale hn _
  have h := ht.2.1
  rw [Pit.nullify, ns, mul_zero, zero_smul, sub_zero, Pit.normalized, Matrix.mulVec_smul,
    Matrix.mulVec_smul] at h
  exact ⟨hn, ht.1.1, (smul_eq_zero.mp h).resolve_left (inv_ne_zero ne), ht.2.2⟩

end

variable [Request] [Design] [Forecast] [Zoom]
variable (f : Gateway)

abbrev screen (p : Place) : KM := (face f p).E

def lens (p : Place) : KM →ₗ[KC] ED.Amp :=
  IsLinearMap.mk' _ (Pit.linear_read (screen f p))

abbrev sheet (l : f.Leaf) (p : Place) := steel (ringD f l p)

/-- The pitched polarizations used for pairing with source. -/
abbrev signet (l : f.Leaf) (p : Place) := (face f p).pols (sheet f l p)

def printTT (l : f.Leaf) (p : Place) : ED.Amp →ₗ[KC] KM :=
  IsLinearMap.mk' _ (Pit.linear_write (f.c.met p) (screen f p) (sheet f l p))

/-- Project onto TT. -/
def stamp (l : f.Leaf) (p : Place) : KM →ₗ[KC] KM :=
  (printTT f l p).comp (lens f p)

abbrev nib (a : Bool) (l : f.Leaf) (p : Place) := steel (nail f a l p)

def rudder (a : Bool) (l : f.Leaf) (p : Place) :=
  (Pit.gain (screen f p) (nib f a l p))⁻¹ • front f p

structure Hold (p : Place) : Prop where
  gram : Pit.Gram (f.c.met p) (f.c.met p)⁻¹ (screen f p)
  g : Price 0 (f.c.met p)
  inv : Price 0 (f.c.met p)⁻¹
  E : Price 0 (screen f p)

structure Helm (l : f.Leaf) (p : Place) : Prop extends Hold f p where
  cost : Price (-priceKey f) (sheet f l p)
  gain : ExactPrice (-priceKey f) (Pit.gain (screen f p) (sheet f l p))
  null : Tree.sq (f.c.met p) (sheet f l p) = 0

def factor (a : Bool) : KC := (bronze f)⁻¹ * orient a

theorem factor_ne (a) : factor f a ≠ 0 :=
  mul_ne_zero (inv_ne_zero (bronze_price f).ne_zero) (by exact_mod_cast orient_ne a)

theorem factor_price (a) : Price (priceKey f) (factor f a) := by
  simpa [factor] using (bronze_price f).inv.price.mul (Price.intCast (orient a))

variable {f} {p : Place} {l : f.Leaf} {r : ℝ}

theorem nib_eq (a) : nib f a l p = factor f a • sheet f l p := by
  rw [nib, nail_steel, factor, mul_smul, Int.cast_smul_eq_zsmul]
  rfl

theorem print_nib (a) :
    Pit.write (f.c.met p) (screen f p) (nib f a l p) = printTT f l p := by
  rw [nib_eq, write_scale (factor_ne f a)]
  rfl

theorem Hold.price_lens (h : Hold f p) {x} (hx : Price r x) : Price r (lens f p x) :=
  Pit.price_read h.E hx

theorem Hold.pair [SW.Theory] (h : Hold f p) {x} (e : tryAt f p x = 0) :
    ∀ y, SW.Slice (front f p) y → EE.pair y x = 0 :=
  (Pit.test_iff h.gram.pivot_dot x).mp e

namespace Helm
variable (h : Helm f l p)
include h

theorem normal : Price 0 (Pit.normalized (screen f p) (sheet f l p)) :=
  (h.gain.inv.price.smul h.cost).mono (by simp)

theorem price_signet (i) : Price 0 (signet f l p i) :=
  (Pit.price_pol h.g h.E h.normal).apply i

theorem price_print {t} (ht : Price r t) : Price r (printTT f l p t) :=
  Pit.price_write h.g h.E h.normal ht

theorem price_stamp {x} (hx : Price r x) : Price r (stamp f l p x) :=
  h.price_print (h.price_lens hx)

theorem null_nib (a) : Tree.sq (f.c.met p) (nib f a l p) = 0 := by
  rw [nib_eq]; exact null_scale h.null _

theorem price_nib (a) : Price 0 (nib f a l p) := by
  rw [nib_eq]; exact ((factor_price f a).smul h.cost).mono (by simp)

theorem price_baton (a) : Price 0 (baton f a l p) := by
  rw [baton_eq]
  simpa only [add_zero] using h.inv.mulVec (h.price_nib a)

theorem setup (a) :
    SW.Setup (f.c.met p) (f.c.met p)⁻¹ (nib f a l p) (rudder f a l p) := by
  refine ⟨h.gram.symm, h.gram.inv, ?_⟩
  rw [rudder, dotProduct_smul]
  apply inv_mul_cancel₀
  rw [nib_eq, Pit.gain, smul_dotProduct]
  exact mul_ne_zero (factor_ne f a) h.gain.ne_zero

variable [SW.Theory]

theorem polar_signet (i) : Tree.Polar (f.c.met p) (sheet f l p) (signet f l p i) :=
  get_polar h.null h.gain.ne_zero ((h.gram.frame h.gain.ne_zero).tt i)

theorem polar_print (t) : Tree.Polar (f.c.met p) (sheet f l p) (printTT f l p t) :=
  get_polar h.null h.gain.ne_zero (h.gram.tt h.gain.ne_zero t)

theorem polar_stamp (x) : Tree.Polar (f.c.met p) (sheet f l p) (stamp f l p x) :=
  h.polar_print _

theorem slice_print (t) : SW.Slice (front f p) (printTT f l p t) :=
  (h.gram.tt h.gain.ne_zero t).1

theorem slice_stamp (x) : SW.Slice (front f p) (stamp f l p x) :=
  h.slice_print _

theorem tt (a x) :
    SW.TT (f.c.met p)⁻¹ (nib f a l p) (rudder f a l p) (stamp f l p x) := by
  have hp : Tree.Polar _ (nib f a l p) (stamp f l p x) :=
    (nib_eq a).symm ▸ polar_scale (h.polar_stamp x) _
  exact ⟨⟨hp.symm, by rw [rudder, Matrix.mulVec_smul, (h.slice_stamp x).2, smul_zero]⟩,
    hp.transverse, hp.trace⟩

end Helm

namespace Batch
variable {σ : Type} [Finite σ] (b : Batch f σ)

def chest (f : Gateway) (p : Place) : Pit.Stock KC Place where
  has F := Hol F (hood f p)
  zero := .const _
  one := .const _
  half := .const _
  add := Hol.add
  neg := Hol.neg
  mul := Hol.mul

section
include b

theorem hol_meter (hp : p ∈ f.bench) : Hol f.c.met (hood f p) :=
  (b.rock.met.wide (b.benched.rock hp)).mono (b.benched.shoe _ _ hp)

theorem hol_sheet (hl : portico f l p) : Hol (ringD f l) (hood f p) :=
  ((b.usable.rig.solo.beam hl.1).wide 1).mono (b.benched.regular _)

theorem hol_screen (hp : p ∈ f.bench) :
    (chest f p).mat (screen f) :=
  fun i j => (((b.rock.frame true).wide (b.benched.rock hp)).entryZ i j |>.mono
    (b.benched.shoe _ _ hp)).linear (Algebra.linearMap K KC)

variable [Geo.MeridianTheory]

theorem hold (hp : p ∈ f.bench) : Hold f p := by
  have hr := b.benched.rock hp
  exact ⟨by rw [meter_inv]; exact Pit.gram_frame (b.rock.close hr) _,
    b.rock.met.price hr, b.rock.met_inv.price hr, fun i j =>
    Price.ofK ((b.rock.frame true).price hr i j)⟩

theorem helm (hp : p ∈ f.bench) (hl : portico f l p) : Helm f l p where
  toHold := b.hold hp
  cost := steel_price (b.ring_price hl)
  gain := by
    rw [show Pit.gain (screen f p) (sheet f l p) = (f.c.gain true (ringD f l) p : KC) from
      ((algebraMap K KC).map_dotProduct (ringD f l p)
        (Geo.Meridian.counter (f.c.gp p) true)).symm]
    exact (b.true_beam hl).gain.ofK
  null := by
    rw [Tree.sq, sheet, Chance.met, steel_dot]
    change KC.ofK (f.c.square _ _) = _
    rw [(b.true_beam hl).null, KC.ofK_zero]

end

theorem Burner.stamp [Geo.MeridianTheory] [ArcTheory] {b : Batch f σ} (g : b.Burner)
    (hp : p ∈ f.bench) (hl : portico f l p)
    {u} (hu : Hol u (hood f p)) :
    Hol (fun x => stamp f l x (u x)) (hood f p) := by
  have hs := (b.hol_sheet hl).linear steel
  have he := b.hol_screen hp
  let ch := chest f p
  have hw : ch.vec (sheet f l) := fun i => hs.apply i
  have ht : Hol (fun x => Pit.gain (screen f x) (sheet f l x)) (hood f p) := ch.gain he hw
  have gain := ht.inv (fun _ hx =>
    (b.helm (b.closed hp hx) (g.portico_move hx hl)).gain)
  have hn : ch.vec (fun x => Pit.normalized (screen f x) (sheet f l x)) :=
    fun i => gain.mul (hs.apply i)
  have ht := ch.write (b.hol_meter hp).entryZ he hn (ch.read he hu.entryZ)
  exact fun _ ha he i j => ht i j ha he

end Batch

/-! ## The transport data -/

section

open Filter
variable [ArcTheory]

theorem curl (c : Chance) (χ : Chirp) (h : HolAt χ.space p.2) (i j) :
    c.dp i (c.momentum χ) p j = c.dp j (c.momentum χ) p i := by
  let z : Cyl := (0, 0, p)
  have e (i j) :
      dx c i (dx c j (χ.arg 0)) z = c.dp i (c.momentum χ) p j := by
    have eq : dx c j (χ.arg 0) =ᶠ[nhdsZ z] fun u => c.momentum χ u.2.2 j := by
      filter_upwards [(LimZ.id (x := z)).snd.snd.snd.tendsto.eventually h.eventually]
        with u hu using χ.dx_arg c 0 hu j
    refine (difZ_congr eq _).trans ((dx_place c i (fun x => c.momentum χ x j) z).trans ?_)
    exact (χ.holAt_momentum c h).difZ_apply _ _
  rw [← e, ← e]
  exact (χ.holAt_arg 0 (z := z) h).difZ_comm _ _

namespace Batch
variable {σ : Type} [Finite σ] (b : Batch f σ)
include b

omit [ArcTheory] in
theorem hol_space (hl : portico f l p) : HolAt (f.arrow l).chirp.space p.2 :=
  (((b.won.rays l).here le_rfl hl.1).stable .regular).space.atZ (Stage.wideXY.near cell_self)

theorem seam_eq (hl : portico f l p) (a i) :
    seam f.c (nail f a l) p i = factor f a • steel (f.c.dp i (ringD f l) p) := by
  let L : (Fin 4 → K) →ₗ[K] (Fin 4 → KC) := factor f a • steel
  rw [seam, show pitch (nail f a l) = (fun x => L (ringD f l x)) from funext (fun _ => nib_eq a)]
  exact ((b.hol_sheet hl).atZ Stage.hood_near).difZ_linear L _

theorem seam_price (hl : portico f l p) (a) :
    Price (-0.03 * f.c.ω) (seam f.c (nail f a l) p) := by
  intro i
  rw [b.seam_eq hl]
  refine ((factor_price f a).smul (steel_price ((b.true_beam hl).fine i))).mono ?_
  unfold Chance.Hfreq priceKey; linarith only

omit [ArcTheory] in
theorem vol (hp : p ∈ f.bench) : ExactPrice 0 (f.c.volume p) := by
  have hr := b.benched.rock hp
  have ne : f.c.volume p ≠ 0 := fun e =>
    (neg_ne_zero.mpr (b.rock.metric hr).isUnit_det.ne_zero)
      (by rw [← b.rock.volume_sq hr, e]; simp)
  exact ⟨b.rock.vol.price hr, by simpa using (b.rock.vol_inv.price hr).inv (inv_ne_zero ne)⟩

theorem breeze [Geo.MeridianTheory] (hp : p ∈ f.bench) (hl : portico f l p) (a) :
    Breeze f.c b.Λ (nail f a l) (rudder f a l p) (priceKey f) p where
  hearth := b.hearth hp
  vol := b.vol hp
  hol := (b.hol_meter hp).atZ Stage.hood_near
  sym := mem_of_superset (b.open_bench.near hp) fun _ hx => (b.hold hx).gram.symm
  crest := by
    rw [show nail f a l = _ from funext (fun _ => nail_ring a)]
    exact .smul (.const _) ((b.hol_sheet hl).atZ Stage.hood_near)
  setup := (b.helm hp hl).setup a
  null := (b.helm hp hl).null_nib a
  closed i j := by
    rw [b.seam_eq hl, b.seam_eq hl, ringD, momentum, chirp_beam_one]
    exact congrArg (fun x : K => factor f a * x) (curl f.c _ (b.hol_space hl) i j)
  p0 := (b.helm hp hl).price_nib a
  p1 := (b.seam_price hl a).mono (by unfold dust; linarith only [room_price f])
  brass := bronze_price f

omit b in
def blow (f : Gateway) (a : Bool) (l : f.Leaf) (p : Place) :=
  spill (f.c.met p) (f.c.spot p).2.1 (nib f a l p) (seam f.c (nail f a l) p)

omit [ArcTheory] b in
theorem transport_eq (a ℓ B) :
    along f a l ℓ B p + blow f a l p * B p =
      transport f.c (nail f a l) (f.road.momentum ℓ) B p := by
  rw [along, baton_eq, add_comm]; rfl

theorem blow_price [Geo.MeridianTheory] (hp : p ∈ f.bench) (hl : portico f l p) (a) :
    Price (-0.11 * f.c.ω) (blow f a l p) := by
  have h := b.helm hp hl
  have hh := room_price f
  have hd := (b.rock.ground (b.benched.rock hp) (Λp := 0) Price.zero).jet.one.mono
    (show -0.03 * f.c.ω ≤ _ by unfold Chance.flagFee; linarith)
  have hc : Price (-0.03 * f.c.ω) (EE.christ (f.c.met p)⁻¹ (f.c.spot p).2.1) := by
    intro i j k
    refine (Pit.price_half.mul (Price.sum fun t _ => Price.mul (h.inv i t)
      (Price.sub (Price.add (hd _ _ _) (hd _ _ _)) (hd _ _ _)))).mono ?_
    simp
  unfold blow spill EE.nablaCov
  exact Price.sum fun i _ => Price.sum fun j _ =>
    (Price.mul (h.inv i j) (Price.sub (b.seam_price hl a i j)
      (Price.sum fun t _ => (Price.mul (hc t i j) (h.price_nib a t)).mono
        (by simp)))).mono (by linarith)

end Batch
end

def tinted (f : Gateway) (l : f.Leaf) (u : Place → KM) := fun x => stamp f l x (u x)

theorem Batch.Comb.envelope [Geo.MeridianTheory] [ArcTheory] [SW.Theory]
    {σ : Type} [Finite σ] {b : Batch f σ}
    (g : b.Comb) (hp : p ∈ f.bench) (hl : portico f l p)
    {u} (hu : Pass f p r u) (hs : (u p).IsSymm)
    (he : Through f p (r + 0.3 * priceKey f) (u - tinted f l u))
    {Q : Chance.Covector} (hQ : Pass f p (-breezeCost f) Q)
    {t a} {P : Chance.Covector}
    (heq : ∀ᶠ x in nhdsZ p, ∀ i, KC.I * pitch P x i = KC.I * pitch Q x i + t * nib f a l x i) :
    Envelope f.c (nail f a l) (rudder f a l p) (priceKey f) p t P Q r u (tinted f l u) := by
  have hn : NearZ p (hood f p) := Stage.hood_near
  have ht : Hol (tinted f l u) _ := g.stamp hp hl hu.1
  have hm : ∀ᶠ x in nhdsZ p, Helm f l x := Filter.mem_of_superset hn
    (fun _ hx => b.helm (b.closed hp hx) (g.portico_move hx hl))
  have le : breezeCost f ≤ dust (priceKey f) := by
    unfold breezeCost dust; linarith only [room_price f]
  refine ⟨hu.1.atZ hn, ht.atZ hn, hQ.1.atZ hn, heq, hs,
    hm.mono (fun _ h => (h.slice_stamp _).1),
    hm.mono (fun _ h => (h.tt a _).2.1),
    (b.helm hp hl).tt a _, (g.pack hp hu hQ).weaken le_rfl le, ?_⟩
  have hw := hu.1.sub ht
  have e := f.c.pack_add (hw.atZ hn) (ht.atZ hn) (hQ.1.atZ hn)
  simp only [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]
  exact (g.pack hp ⟨hw, he⟩ hQ).weaken le_rfl le

/-! ## Crossing

Set up a `Booth` from chosen amplitudes. At a crossing this is
safe, and our central plane for any charge from a subset can also
use the quick (boost-compatible) momentum.
-/

def stall (f : Gateway) (p : Place) (a : Bool) (τ : f.Txn) (u : f.Leg → KM) : Booth f :=
  ⟨a, τ, mid p, fun i => lens f p (u i)⟩

namespace Batch
variable {σ : Type} [Finite σ] (b : Batch f σ)
include b
variable {τ : f.Txn} (hm : market f τ p)
include hm

theorem cross : Price (-100 * f.c.ω) (∑ i, ringD f (τ, i) p) :=
  b.usable.rig.solo.cross hm.1

theorem stall_r (a u i) : (stall f p a τ u).r i = nib f a (τ, i) p := by
  rw [nib, nail_ring, ringD, (b.usable.rig.solo.beam (market_portico hm i).1).bridge
    (u := mid p) 1 rfl, one_smul]
  rfl

theorem stall_h (a u i) : (stall f p a τ u).h i = stamp f (τ, i) p (u i) := by
  rw [Booth.h, b.stall_r hm]
  exact congrFun (print_nib (p := p) (l := (τ, i)) a) (lens f p (u i))

theorem stall_quick (a u s) :
    (stall f p a τ u).quick s = steel (J.Word.dot (run a τ s) (fun l => ringD f l p)) := by
  simp only [Booth.quick, b.stall_r hm, Finset.smul_sum, nib]
  rw [run_dot, Finset.smul_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul]; exact nail_up a

theorem quick_price (a u s) : Price (-priceKey f) ((stall f p a τ u).quick s) := by
  rw [b.stall_quick hm, run_dot]
  exact steel_price (price_zsmul (Price.sum fun i _ => b.ring_price (market_portico hm i)) _)

theorem quick_diff (a u s) : Price (-100 * f.c.ω)
    ((stall f p a τ u).quick s - base f p (haul a τ s)) := by
  rw [b.stall_quick hm, base, ← map_sub]
  exact steel_price (price_look_haul_dot (b.cross hm))

theorem quick_bake {a s y}
    (hy : Brazier.Bake (priceKey f) (base f p (haul a τ s)) r y)
    (u) : Brazier.Bake (priceKey f) ((stall f p a τ u).quick s) r y where
  count := hy.count
  plane := by
    have hh := room_price f
    have h := b.quick_price hm a u s
    have e := b.quick_diff hm a u s
    have v := h.sub (e.mono (by linarith))
    rw [sub_sub_cancel] at v
    rw [← sub_add_sub_cancel _ (plane (base f p (haul a τ s)) y.1)]
    exact hy.plane.add ((count_plane_sub (t := 100 * f.c.ω) v h
      (by simpa using e.neg) hy.count.zero).mono (by linarith))

theorem safe [Geo.MeridianTheory] (hp : p ∈ f.bench) (a) {u} (hu : Price 0 u) :
    (stall f p a τ u).Safe where
  pos := (room_price f).1
  large := by change _ ≤ priceKey f; linarith only [room_price f]
  seed := b.won.seed
  planar := (b.won.exchange hm.1).planar _ rfl
  gram := (b.hold hp).gram
  g := (b.hold hp).g
  inv := (b.hold hp).inv
  E := (b.hold hp).E
  null i := by rw [b.stall_r hm]; exact (b.helm hp (market_portico hm i)).null_nib _
  r i := by rw [b.stall_r hm]; exact (b.helm hp (market_portico hm i)).price_nib _
  tt i := (b.hold hp).price_lens (hu i)
  total := by
    simp only [b.stall_r hm, nib_eq, sheet, ← Finset.smul_sum, ← map_sum]
    exact ((factor_price f a).smul (steel_price (b.cross hm))).mono
      (by change 0.9 * priceKey f ≤ _; linarith only [room_price f])

end Batch

/-! ## Hard inversion

* `Primer` at a hard charge, degree d, price s: lower degree inputs
  ready. In particular we have jet cap at s for this charge.
* `Lacquer` (single leaf): add glaze (polar accuracy) of these same
  lower inputs. Then Ward gives muted flow. So to upgrade price to r,
  it suffices to have the many-charge interactions at r − 0.994h
  (and launch). `Capped` is the resulting polarized cap.
* Charges with many leaves: upgrade instead from many-charge interactions
  at r − 1.999h.
* Always r ≤ s + 0.29h.
-/

open Fees

variable {q : Charges f} {k : ℤ} {ℓ : f.register.Label} {z : Cyl}

structure Mono (q : Charges f) (l : f.Leaf) (k : ℤ) : Prop where
  ne : k ≠ 0
  one : look q = Finsupp.single l k

def IsMono (q : Charges f) := ∃ l k, Mono q l k

namespace Mono
variable (m : Mono q l k)
include m

theorem hard : q ≠ 0 := by
  rintro rfl
  simpa [m.ne] using m.one.symm

theorem single (ht : f.road.Tickets ℓ) (he : charge ℓ = q) :
    ℓ.D = Finsupp.single l k :=
  (look_charge _ ht.clear).symm.trans (he.symm ▸ m.one)

theorem pureD (ht : f.road.Tickets ℓ) (he : charge ℓ = q) (hd : ℓ.PureD) :
    ℓ = .beam l k :=
  Register.Label.ext (m.single ht he) (Register.Label.pureD_iff.mp hd).2.1
    (Register.Label.pureD_iff.mp hd).2.2

theorem port (hp : ED.Cell f.road ℓ p) (he : charge ℓ = q) : portico f l p :=
  portico_of hp (by rw [m.single hp.toAllowed he]; simpa using m.ne)

theorem base : Stress.base f p q = (k : KC) • sheet f l p := by
  rw [base_single m.one, Int.cast_smul_eq_zsmul, sheet]

theorem polar {x} (h : Tree.Polar (f.c.met p) (sheet f l p) x) :
    Tree.Polar (f.c.met p) (Stress.base f p q) x :=
  m.base.symm ▸ polar_scale h _

theorem price (h : Helm f l p) : Price (-priceKey f) (Stress.base f p q) :=
  m.base.symm ▸ ((Price.intCast k).smul h.cost).mono (by simp)

end Mono

omit [Request] [Design] [Forecast] in
def duet (x : KM) : KM →ₗ[KC] KC where
  toFun := EE.pair x
  map_add' := EE.pair_add x
  map_smul' := by intros; rw [EE.pair_smul]; rfl

namespace Batch
variable {σ : Type} [Finite σ] (b : Batch f σ)

structure Oven : Prop extends b.Comb where
  sharp : ED.Sharp f b.Λ

abbrev Baked (d : Index f.c σ) (q : Charges f) (s : ℝ) :=
  ∀ z ∈ f.onBench, Brazier.Bake (priceKey f) (base f z.2.2 q) s (b.fuel q d z)

abbrev Iced (d : Index f.c σ) (q : Charges f) (s : ℝ) :=
  ∀ z ∈ f.onBench, (b.stoveAt z).Glazed (priceKey f) (base f z.2.2 q) s (b.fuel q d z)

abbrev Many (d : Index f.c σ) (q : Charges f) (s : ℝ) :=
  ∀ z ∈ f.onBench, Price s ((b.stoveAt z).many q d)

structure Primer (d : Index f.c σ) (q : Charges f) (s : ℝ) : Prop extends b.OK d where
  hard : q ≠ 0
  tender : ∀ c < d, b.Tender c
  prev : ∀ z ∈ f.onBench, ∀ c < d, Count (priceKey f) s (b.fuel q c z)

structure Lacquer (d : Index f.c σ) (q : Charges f) (s : ℝ) (l : f.Leaf) (k : ℤ) : Prop extends
    b.OK d, Mono q l k where
  tender : ∀ c < d, b.Tender c
  prev : ∀ c < d, b.Iced c q s

abbrev LaunchCost (d : Index f.c σ) (l : f.Leaf) (k : ℤ) (r : ℝ) :=
  Price r (b.rate d • b.rail.ed d (.beam l k))

/-- Result for a single lane. -/
structure Lacquered (d : Index f.c σ) (l : f.Leaf) (ℓ : f.register.Label) (r : ℝ) : Prop where
  price {p : _} : p ∈ f.bench → Price r (b.lane d ℓ p)
  tint {p : _} : p ∈ f.bench → Price (r + 0.4 * priceKey f)
    (b.lane d ℓ p - stamp f l p (b.lane d ℓ p))
  foot {p : _} : ℓ.PureD → p ∈ f.bench → portico f l p →
    Price (r + 0.001 * f.c.ω)
      (lens f p (b.lane d ℓ p) - b.rate d • b.rail.ed d ℓ (p.1, (f.arrow l).foot p.2))

structure Capped (d : Index f.c σ) (q : Charges f) (r : ℝ) (l : f.Leaf) : Prop where
  iced : b.Iced d q r
  lane {ℓ : _} : f.road.Tickets ℓ → charge ℓ = q → b.Lacquered d l ℓ r
  tint {z : _} : z ∈ f.onBench → Price (r + 0.4 * priceKey f)
    (b.Z q d z - stamp f l z.2.2 (b.Z q d z))

variable {b} {d : Index f.c σ} {s : ℝ}

theorem Lacquer.primer (v : b.Lacquer d q s l k) : b.Primer d q s :=
  ⟨v.toOK, v.hard, v.tender, fun z hz c hc => (v.prev c hc z hz).count⟩

theorem Primer.hardD (v : b.Primer d q s) (ht : f.road.Tickets ℓ) (he : charge ℓ = q) :
    ℓ.D ≠ 0 :=
  (charge_eq_zero ℓ ht.clear).not.mp (he.symm ▸ v.hard)

abbrev drift (b : Batch f σ) (q) (d) (z) := (b.stoveAt z).flow (b.smoke q z) q d

variable [ArcTheory] [ElemTheory] [FourierTheory] [GenericTheory]

theorem OK.heel (h : b.OK d) (g : b.Oven) (ht : f.road.Tickets ℓ)
    (ne : k ≠ 0) (he : ℓ = .beam l k) (hp : p ∈ f.bench)
    (hd : f.c.DeckY (p.2.2 - f.start l)) :
    ED.readD f.c (b.lane d ℓ) p = b.rate d • b.rail.ed d ℓ (p.1, p.2.1) := by
  by_cases hc : ED.Cell f.road ℓ p
  · exact h.lane_launch g.wicks ne he ⟨hp, hc⟩ hd
  · have hn : ℓ.D ≠ 0 := by simp [he, ne]
    have hslot := h.row.slot ht
    have e₁ : b.s.yl d ℓ p = 0 := by_contra fun n => hc ((hslot.driven hn).live _ hp n)
    have e₂ : b.lane d ℓ p = 0 := by_contra fun n => hc ((h.driven g.wicks ht hn).live _ hp n)
    rw [← hslot.launch ne he hp hd]
    change lens f p _ = _ • lens f p _
    rw [e₁, e₂, map_zero, smul_zero]

theorem OK.step_back (h : b.OK d) (g : b.Oven) (ht : f.road.Tickets ℓ)
    (ne : k ≠ 0) (he : ℓ = .beam l k) (hp : p ∈ f.bench) (hl : portico f l p) :
    ED.readD f.c (b.lane d ℓ) (p.1, (f.arrow l).path p.2 0) =
      b.rate d • b.rail.ed d ℓ (p.1, (f.arrow l).foot p.2) := by
  have hr := (b.won.rays l).here le_rfl hl.1
  have hv := hr.path (v := 0) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [Price.zero]⟩
  exact h.heel g ht ne he ⟨hv.bed hp.1, hv.active hp.2⟩ hr.launch

namespace Primer

variable (v : b.Primer d q s) (g : b.Oven)
include v g

theorem baked (hr : r ≤ s + 0.29 * priceKey f) (e : b.Offer d q r) : b.Baked d q r :=
  fun z hz => e.bake v.toOK g.toComb hz hr (fun c hc _ => v.prev z hz c hc)

variable [Bare.Theory] [MotionTheory]

omit [GenericTheory] in
theorem low (hz : z ∈ f.onBench) :
    Price (s - 1.02 * priceKey f) ((b.stoveAt z).low q d) :=
  (v.kindled g.toBurner hz).low v.hard (fun c hc => v.tender c hc z hz) (v.prev z hz)

theorem flow (hz : z ∈ f.onBench) : Price (s - 1.02 * priceKey f) (b.drift q d z) :=
  (v.kindled g.toBurner hz).flow v.hard (g.costs hz q) (fun c hc => v.tender c hc z hz)
    (v.prev z hz)

theorem press (hr : r ≤ s - 1.02 * priceKey f) (hm : b.Many d q r)
    (he : charge ℓ = q) (hp : p ∈ f.bench) :
    Price r (b.press d ℓ p) := by
  refine v.price_press g.wicks hp (fun z ez => ?_)
  subst p
  rw [he, v.force_eq g.toBurner hp v.hard]
  exact (hm _ hp).add ((v.flow g hp).mono hr)

theorem multiple (hq : ¬IsMono q) (hr : r ≤ s + 0.29 * priceKey f)
    (hm : b.Many d q (r - 1.999 * priceKey f)) :
    b.Baked d q r := by
  refine v.baked g hr ⟨fun {ℓ p} he hp => ?_⟩
  have ht := hp.2.toAllowed
  have hn := v.hardD ht he
  have n : ¬ℓ.Single :=
    fun ⟨l, k, hk, e⟩ => hq ⟨l, k, hk, by rw [← he, look_charge _ ht.clear, e]⟩
  have hf {x} := v.press (p := x) g (by linarith only [hr, key_pos f]) hm he
  exact g.sharp.many (v.driven g.wicks ht hn) hn n (p := r)
    (fun _ hx => hf hx.1) p hp.1

end Primer

variable [Geo.MeridianTheory] [SW.Theory]

omit [Geo.MeridianTheory] [SW.Theory] in
theorem OK.nil (h : b.OK d) (g : b.Oven)
    (hz : z ∈ f.onBench) (m : Mono q l k) (hn : ¬portico f l z.2.2) :
    b.fuel q d z = 0 :=
  by_contra fun ne => hn (((b.table hz).mp
    ((h.lineFuel g.wicks q).in_stock b.stage h.thru hz ne)).port b.won
      (by simp [m.one, m.ne]))

namespace Lacquer

variable (v : b.Lacquer d q s l k) (g : b.Oven)
include v g

theorem capped (hr : r ≤ s + 0.29 * priceKey f)
    (e : ∀ ℓ, f.road.Tickets ℓ → charge ℓ = q → b.Lacquered d l ℓ r) :
    b.Capped d q r l := by
  have h := v.primer.baked g hr ⟨fun he hp => (e _ hp.2.toAllowed he).price hp.1⟩
  have ht {z : Cyl} (hz : z ∈ f.onBench) :
      Price (r + 0.4 * priceKey f) (b.Z q d z - stamp f l z.2.2 (b.Z q d z)) := by
    rw [v.assemble g.wicks hz, map_sum, ← Finset.sum_sub_distrib]
    refine Price.sum fun _ ha => ?_
    rw [map_smul, ← smul_sub]
    obtain ⟨he, _, ha⟩ := of_roster b.stage hz ha
    exact ((price_gleam _ _).smul ((e _ ha he).tint hz)).mono (by simp)
  refine ⟨fun z hz => ?_, e _, ht⟩
  by_cases hl : portico f l z.2.2
  · refine ⟨h z hz, fun _ => ⟨_, v.polar ((b.helm hz hl).polar_stamp (b.Z q d z)), ?_⟩⟩
    rw [v.fuel_value hz]
    exact (ht hz).mono (by linarith only [key_pos f])
  · rw [v.nil g hz v.toMono hl]
    exact .zero

variable [Bare.Theory] [MotionTheory] [TransferTheory] [FilterTheory]

omit [SW.Theory] in
theorem muted (hz : z ∈ f.onBench) (hl : portico f l z.2.2)
    {x} (hx : Tree.Polar (f.c.met z.2.2) (sheet f l z.2.2) x) (hc : Price 0 x) :
    Price (s - 0.65 * priceKey f) (EE.pair x (b.drift q d z)) :=
  (v.kindled g.toBurner hz).muted v.hard (g.costs hz q) (fun c h => v.tender c h z hz)
    (v.price (b.helm hz hl)) (fun _ => g.moist hz hl v.one)
    (fun c h => v.prev c h z hz) (v.polar hx) hc

variable (hr : r ≤ s + 0.29 * priceKey f) (hm : b.Many d q (r - 0.994 * priceKey f))
include hr hm

theorem pair_signet (he : charge ℓ = q) (hp : ED.Here f.road ℓ p) (i) :
    Price (r - 0.994 * priceKey f) (EE.pair (signet f l p i) (b.press d ℓ p)) := by
  have hl := v.port hp.2 he
  have hj := b.helm hp.1 hl
  refine v.price_press_linear g.wicks (duet (signet f l p i)) hp.1 (fun z ez => ?_)
  subst p
  change Price _ (EE.pair (signet f l z.2.2 i) _)
  rw [he, v.force_eq g.toBurner hp.1 v.hard, EE.pair_add]
  exact ((price_pair (hj.price_signet i) (hm _ hp.1)).mono (by simp)).add
    ((v.muted g hp.1 hl (hj.polar_signet i) (hj.price_signet i)).mono
      (by linarith only [hr, key_pos f]))

variable (hc : b.LaunchCost d l k r)
include hc

theorem costs (ht : f.road.Tickets ℓ) (he : charge ℓ = q) :
    ED.SingleCosts f.road ℓ l (b.lane d ℓ) (b.press d ℓ) r where
  price _ hp := by
    change Price (r - 1.55 * priceKey f) _
    exact v.primer.press g (by linarith only [hr, key_pos f])
      (fun z hz => (hm z hz).mono (by linarith only [key_pos f])) he hp.1
  pairings _ := v.pair_signet g hr hm he
  launch hd p hp hv := by
    have eq := v.pureD ht he hd
    rw [v.lane_launch g.wicks v.ne eq hp hv, eq]
    exact hc _
  lifts := v.lane_lifts g.wicks

theorem cap : b.Capped d q r l := by
  refine v.capped g hr (fun _ ht he => ?_)
  obtain ⟨hw, htint, hback⟩ := g.sharp.single (v.driven g.wicks ht (v.primer.hardD ht he))
    v.ne (v.single ht he) (v.costs g hr hm hc ht he)
  exact ⟨hw _, htint _, fun hd hp hl =>
    v.step_back g ht v.ne (v.pureD ht he hd) hp hl ▸ hback hd _ hp hl.1⟩

end Lacquer

/-! ## Sanitation

How to price at all clean indices for D-free outputs. See ADS emission,
glider modulation with repeated primary frequencies. The input is the
shielded twist at the **scaled** primary launches. At sharp weights the
D seeds are particularly tiny. Induct in the index:

* For the soft charge we use the ordinary economics at the controlled
  source prices; this keeps the sharp weights and makes the soft jet tender.
* For hard charges we cap the *twisted* solution, at 10h, by hard inversion.
* The needed controls for the many-hard-input sources in both steps
  are ample (we may spend 2h in derivatives). This matters even when
  pricing soft: reading the returns without the transaction-twist rule would
  let powers of twist wreck their price.
-/

structure Sanitized (b : Batch f σ) (d : Index f.c σ) : Prop where
  tender : b.Tender d
  hard {q : _} : q ≠ 0 → b.Baked d q (10 * priceKey f) ∧
    (IsMono q → b.Iced d q (10 * priceKey f))
  secure : Secured b.s d

theorem Oven.sanitize [Bare.Theory] [MotionTheory] [TransferTheory] [FilterTheory]
    (g : b.Oven) (hs : b.Sanitizes) (h : b.OK d) : b.Sanitized d := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have hh := key_pos f
    have prev c hc := ih c hc (h.mono hc.le)
    have ht c hc := (prev c hc).tender
    have hu z hz c hc q hq := ((prev c hc).hard (q := q) hq).1 z hz |>.count
    have hk z hz := h.kindled g.toBurner (z := z) hz
    have many (q) : b.Many d q (18 * priceKey f) :=
      fun z hz => (hk z hz).san_many (fun c hc => ht c hc z hz) (hu z hz)
    -- Soft step
    have step := h.tender g.toComb (hs.covered d) fun z hz => by
      rw [Brazier.soft_eq]
      exact ((many 0 z hz).mono (by linarith)).add
        ((hk z hz).low_zero (fun c hc => ht c hc z hz))
    refine ⟨step.1, ?_, step.2 (hs d).ge⟩
    -- Hard step
    intro q hq
    by_cases hm : IsMono q
    · obtain ⟨l, k, m⟩ := hm
      have v : b.Lacquer d q (10 * priceKey f) l k :=
        ⟨h, m, ht, fun c hc => ((prev c hc).hard hq).2 ⟨l, k, m⟩⟩
      have e := (v.cap g (r := 10 * priceKey f) (by linarith)
        (fun z hz => (many q z hz).mono (by linarith))
        ((hs.ed _ _).mono (by linarith))).iced
      exact ⟨fun z hz => (e z hz).toBake, fun _ => e⟩
    · have v : b.Primer d q (10 * priceKey f) :=
        ⟨h, hq, ht, fun z hz c hc => hu z hz c hc q hq⟩
      exact ⟨v.multiple g hm (by linarith) (fun z hz => (many q z hz).mono (by linarith)),
        fun a => (hm a).elim⟩

end Batch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress
