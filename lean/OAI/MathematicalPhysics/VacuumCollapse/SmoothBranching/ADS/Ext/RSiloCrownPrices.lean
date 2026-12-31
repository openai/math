module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Porter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Eval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Counter.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Clock

/-!
# Pricing staged solves

Checklists for pricing a play and reading the score in the era's
world. For one actual scenario on the board (one case). Two motifs:

* To keep track of individual charges: post wages for the stamps,
  and allow a tax per stamp (per occurrence). We will get the sum
  of the wages net of tax in each positive degree.
* For use beyond the formal solver: pay dues in the economy of the
  meter and evaluate through the degree allowance of the present
  year.

We give mixed-width variations on both themes. They are useful
when parts of the bookkeeping use especially cheap terms (even
cheaper than some global width losses). We concentrate expensive
vocals in one part of spacetime and rate the work with local widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open Pen Counter ZoomCalc
open Score (Cases)
open Raw (PriceOn)
variable [Request] [Design] [Forecast] {σ β ρ : Type}

/-! ### Terms from the meter -/

namespace Counter.Meter
variable (q : Meter)

def world [Zoom] (Λ : KC) (Ω : Avg.Port) : Score.World where
  Λ := Λ
  Ω := Ω
  w := q.ow
  r := q.m.z.reserve
  e := q.m.z.cap
  gain := q.m.z.spin

/-- Net wage. -/
def net (f : σ → ℝ) (i : σ) : ℝ :=
  f i - q.tax

abbrev wt [Finite σ] (f : σ → ℝ) := MI.weight (q.net f)

/-- Target charges in positive degree for evaluation (ordinary). -/
abbrev target (j : ℕ) := q.m.z.spin * j + 2 * q.m.z.reserve

/-- Width for the cheap region in the mixed-width regime. -/
abbrev fine := q.m.y.x * c 153

/-- Cheap regional buffer in this regime. -/
abbrev buffer := q.m.y.x * c 200

end Counter.Meter

namespace Crown

variable [Zoom] {p : Plan} {a : Agency p σ β ρ}

abbrev Agency.world (a : Agency p σ β ρ) (b : Cases β ρ) :=
  a.meter.world a.Λ (a.Ω b)

/-! ### Wage estimates -/

namespace User

variable (u : User a) (k : Plays p σ β ρ) (b : Cases β ρ)

/-- Pay the posted wages for all stamps. -/
structure Marked (f : σ → ℝ) : Prop where
  pen (i : p.Leaf) (θ) : Wage (i.year a.m) i.cell ((k b).pen i θ) (f ∘ a.stamps.pen i)
  guest (h j) : Price (f (a.stamps.guest j)) (((u.guest h).single b).seed j)

variable [Finite σ]

/-- Pay wages through a budget. -/
structure Bill (D : Set (MI σ)) (f : σ → ℝ) : Prop where
  down : MI.Down D
  through : D ⊆ a.D
  marked : u.Marked k b f
  bed {n} : n ∈ D → n ≠ 0 → Price (MI.weight f n) ((k b).bed n)
  tone {n} : n ∈ D → n ≠ 0 → ∀ h j, Price (MI.weight f n) ((k b).tone h j n)

end User

/-- Difference price checklist. The user (including guests) doesn't
change. -/
structure Agency.Close [Finite σ] (a : Agency p σ β ρ)
    (k k' : Plays p σ β ρ) (b : Cases β ρ) (D : Set (MI σ)) (f : σ → ℝ)
    (d : ℝ) : Prop where
  lead : Price (a.meter.tax + d) (k.lead b - k'.lead b)
  bed {n} : n ∈ D → n ≠ 0 →
    Price (MI.weight f n + d) ((k b).bed n - (k' b).bed n)
  pen (i : p.Leaf) (θ) (l : (i.staff a.m).Lane) (e t) :
    Price (f (a.stamps.pen i (.marker ((i.staff a.m).batch l) t)) + d)
      ((k b).pen i θ l e t - (k' b).pen i θ l e t)
  tone {n} : n ∈ D → n ≠ 0 → ∀ h j,
    Price (MI.weight f n + d) ((k b).tone h j n - (k' b).tone h j n)

/-! ### The pocket: expensive region for mixed-width calls -/

/-- Use a porch for the root condition in `Pocket`. -/
theorem Agency.Porch.point {G w n f} (h : a.Porch G w)
    {v} (hv : w ≤ v) (b : Score.Cases β ρ) (hn : n ∈ a.D) (hf : G ⊤ n f) (x : K4) :
    Hol (fun y => f b.1 (b.2,y)) (disc v x) :=
  ((h.width hn hf b.1).hol (b.2,x)).comp ((Hol.const b.2).pair Hol.id) fun _ hy =>
    High.pair (mem_disc.mp mem_disc_self) (disc_anti hv hy)

/-- Guest robust on its own area. -/
structure Agency.Guest.Protects {h : p.visits} (g : a.Guest h) (b : Cases β ρ) : Prop where
  supported (θ) {f} : (g.line.pilot b θ).zone.saneF f →
    ∀ z, z.2 ∉ g.room.area b → f z = 0
  refresh {base : Cases β ρ → MF} {m : MF} :
    g.line.accepts base →
    UniformZ a.meter.w m →
    (∀ x, Logic.Background a.meter.w (m x)) →
    (∀ x ∈ g.room.area b, Hol m (disc g.room.entry x)) →
    PriceOn (g.room.area b) (10^12 * a.meter.w) (m - base b) →
    ∀ θ, (g.line.pilot b θ).Safe a.meter.w m

namespace User

/-- Two-speed setup. The guest packet may be especially expensive
and have high global width costs. It's confined to the pocket.
The optical aperture lies over the pocket too. -/
structure Pocket (u : User a) (b : Cases β ρ) (U : Set K4) : Prop where
  ahead : ¬p.occupied .ahead
  tone : ¬p.rings
  view : a.hall.view b ⊆ U
  wide : Avg.Wide a.meter.fine U
  area (h) : (u.guest h).room.area b ⊆ U
  protects (h) : (u.guest h).Protects b
  root {n f} : n ∈ a.D → u.root ⊤ n f → ∀ x ∉ U,
    Hol (fun y => f b.1 (b.2, y)) (disc a.meter.fine x)

variable [Finite σ] (u : User a) (k : Plays p σ β ρ) (b : Cases β ρ)

/-- Two-width wage variant. -/
structure Weights (D : Set (MI σ)) (f : σ → ℝ) (U : Set K4) : Prop where
  down : MI.Down D
  through : D ⊆ a.D
  marked : u.Marked k b f
  pocket : u.Pocket b U
  lead (x) : x ∉ U → Logic.Background a.meter.fine (k.lead b x)
  bed {n} : n ∈ D → n ≠ 0 →
    PriceOn U (a.meter.wt f n + a.meter.tax) ((k b).bed n)
  cheap {n} : n ∈ D → n ≠ 0 →
    PriceOn Uᶜ (a.meter.wt f n + min a.meter.tax a.meter.buffer) ((k b).bed n)

/-! ### Evaluation -/

/-- Pay dues on all packets; other basic checks to evaluate. -/
structure Deposit : Prop where
  cap (n : MI σ) : n.size ≤ a.cap → n ∈ a.D
  symmetric {n} : n ∈ a.D → ∀ x, ((k b).bed n x).IsSymm
  pen (i θ) : ((k b).pen i θ).Pays (i.staff a.m) a.m.z.netDues
  guest (h j) : Price a.m.z.netDues (((u.guest h).single b).seed j)
  tone {n} : n ∈ a.D → n ≠ 0 → ∀ h j,
    Price (a.meter.target n.size) ((k b).tone h j n)

/-- Evaluation criteria. -/
structure WellPaid : Prop where
  deposit : u.Deposit k b
  bed {n} : n ∈ a.D → n ≠ 0 → Price (a.meter.target n.size) ((k b).bed n)

/-- Alternative evaluation criteria in a two-width call. -/
structure Dual (U : Set K4) : Prop where
  deposit : u.Deposit k b
  pocket : u.Pocket b U
  lead (x) : x ∉ U → Logic.Background a.meter.fine (k.lead b x)
  bed {n} : n ∈ a.D → n ≠ 0 →
    PriceOn U (a.m.y.x * n.size + 2*a.m.z.reserve) ((k b).bed n)
  cheap {n} : n ∈ a.D → n ≠ 0 →
    PriceOn Uᶜ (a.m.y.x * n.size + a.meter.buffer) ((k b).bed n)

inductive Paid : Prop
  | ordinary : u.WellPaid k b → Paid
  | dual {U} : u.Dual k b U → Paid

theorem Paid.deposit {u : User a} {k : Plays p σ β ρ} {b : Cases β ρ}
    (h : u.Paid k b) : u.Deposit k b := by
  cases h with
  | ordinary h => exact h.deposit
  | dual h => exact h.deposit

end User
end Crown
end

/-! ## Spending and reading in a stage economy -/

section

open ZoomCalc
variable [Request] [Design] [Forecast]

namespace Counter.Meter
variable (q : Meter) {σ : Type}

section
variable [Finite σ] (f : σ → ℝ)

theorem wt_eq (n : MI σ) :
    q.wt f n = MI.weight f n - n.size * q.tax := by
  apply MI.weight_unique _ (fun n => MI.weight f n - n.size * q.tax) _ _ n
  · simp
  · intro n i
    simp only [MI.weight_add, MI.weight_basis, MI.size_add, MI.size_basis,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_add_comm]
    rfl

theorem taxed {n : MI σ} (hn : n ≠ 0) :
    q.wt f n + q.tax ≤ MI.weight f n := by
  rw [q.wt_eq, ← le_sub_iff_add_le, sub_le_sub_iff_left]
  exact le_mul_of_one_le_left q.tax_pos.le (by exact_mod_cast MI.size_pos.mpr hn)

end

/-- Half the tax, used as a reserve in positive-degree estimates. -/
def half := q.tax / 2

theorem half_add : q.half + q.half = q.tax := add_halves _
theorem half_pos : 0 < q.half := _root_.half_pos q.tax_pos
theorem half_le : q.half ≤ q.tax := half_le_self q.tax_pos.le

theorem half_budget {m : ℝ} (hm : m ≤ 10^30) : m * q.ow ≤ q.half := by
  apply (mul_le_mul_of_nonneg_right hm q.ow_pos.le).trans
  rw [half, le_div_iff₀' (by norm_num), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by norm_num) q.ow_pos.le).trans q.ow_tax

theorem reserve_budget {m : ℝ} (hm : m ≤ 10^30) : m * q.ow ≤ q.m.z.reserve :=
  (q.half_budget hm).trans <| q.half_le.trans <| q.tax_le.trans q.spin_le

theorem half_margin : q.ow + q.w ≤ q.half := by
  apply (add_le_add_right q.w_le _).trans
  rw [← two_mul]
  exact q.half_budget (by norm_num)

theorem ordinary_target (j : ℕ) :
    q.m.z.spin * j + q.m.z.reserve + 10^13 * q.ow ≤ q.target j := by
  rw [target, two_mul, add_assoc]
  exact add_le_add_right (add_le_add_right (q.reserve_budget (by norm_num)) _) _

/-- From wage charges with a fee, one has tax-half reserve over net wages
and some additional margin for seed prices. -/
theorem wt_seed [Finite σ] (f : σ → ℝ) {n} (hn : n ≠ 0) :
    q.wt f n + q.half + q.ow ≤ MI.weight f n - q.w := by
  rw [le_sub_iff_add_le, add_assoc, add_assoc]
  apply le_trans _ (q.taxed f hn)
  rw [← q.half_add]
  exact add_le_add_right (add_le_add_right q.half_margin _) _

/-- World in which meter calls are read. -/
theorem world_ok [Zoom] {Λ Ω}
    (wide : Avg.Wide q.ow Ω) (lambda : Price (-q.ow) Λ)
    (momentum : ∀ z ∈ Ω, Price (-q.ow) z.2) : (q.world Λ Ω).OK where
  pos := q.ow_pos
  lt := by
    have h : q.ow ≤ q.half :=
      (le_add_of_nonneg_right q.w_pos.le).trans q.half_margin
    exact (h.trans_lt (half_lt_self q.tax_pos)).trans_le q.tax_le
  reserve := by
    calc
      q.m.z.spin + 10000*q.ow ≤ q.m.z.spin + q.m.z.spin :=
        add_le_add_right ((q.half_budget (by norm_num)).trans (q.half_le.trans q.tax_le)) _
      _ = 2 * q.m.z.spin := (two_mul _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right (by norm_num) q.spin_pos.le).trans q.spin_reserve
  wide := wide
  lambda := lambda
  momentum := momentum

variable {q}

theorem OK.x_spin (h : q.OK) : q.m.y.x ≤ q.m.z.spin :=
  h.x_w.trans <| q.w_le.trans <| q.ow_le.trans q.tax_le

/-- Truncation budget. -/
theorem OK.world_far [Zoom] (h : q.OK) (Λ Ω) {v : ℝ} (hv : q.m.y.x ≤ v) :
    (q.world Λ Ω).Far q.m.y.depth v where
  slope := q.m.y.pos.le.trans hv
  bound := by
    change 100 * (max q.m.z.reserve q.m.z.cap + 10^12*q.ow) ≤ _
    rw [max_eq_right (q.reserve_le.trans q.dues_le)]
    calc
      _ ≤ 100 * (q.m.z.cap + q.m.z.cap) :=
        mul_le_mul_of_nonneg_left (add_le_add_right
          ((q.reserve_budget (by norm_num)).trans (q.reserve_le.trans q.dues_le)) _) (by norm_num)
      _ ≤ 10^100 * q.m.z.cap := by
        rw [← two_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) q.cap_pos.le
      _ ≤ q.m.y.x * q.m.y.depth := h.mileage.coverage
      _ ≤ _ := mul_le_mul hv (le_add_of_nonneg_right zero_le_one)
        (Nat.cast_nonneg _) (q.m.y.pos.le.trans hv)

end Counter.Meter

namespace Crown

variable [Zoom] {σ β ρ : Type} [Finite σ] {p : Plan} {a : Agency p σ β ρ}

theorem Agency.Licensed.represents (h : a.Licensed) (b) :
    (a.world b).Represents a.hall b := by
  refine ⟨?_, rfl, rfl, a.meter.w_le, le_rfl⟩
  have wide := h.aperture.budget.trans a.meter.w_le
  apply a.meter.world_ok
  · exact fun z hz => (disc_anti wide).trans (h.aperture.ports.wide b z hz)
  · exact h.lambda.mono (neg_nonpos.mpr a.meter.ow_pos.le)
  · intro z hz
    apply (h.aperture.ports.price b z hz).mono
    apply neg_le_neg
    apply le_trans _ (h.aperture.charge.trans wide)
    exact le_mul_of_one_le_left h.meter.ok.toll.charge_pos.le (by norm_num)

theorem Agency.Basic.far (h : a.Basic) (b) :
    (a.world b).Far a.cap a.m.y.x :=
  h.meter.ok.world_far _ _ le_rfl

end Crown
end

/-! ## Paying the seeds

We check the stamp and budget pricing on the seeds of a play.
This is a direct calculation packet by packet, and doesn't yet
need validation of a score run. -/

namespace Crown

open Pen Counter ZoomCalc
open Score (Cases)

variable [Zoom] {σ β ρ : Type} [Finite σ]

/-- The guest voice contributes at its exact posted wages. -/
theorem Single.price_emit {k p : ℕ} {g : Single k p} {stamp : Fin p → σ} {w : σ → ℝ}
    (h : ∀ j, Price (w (stamp j)) (g.seed j)) (n : MI σ) :
    Price (MI.weight w n) (g.emit stamp n) :=
  Price.sum fun j _ => by
    split
    · rename_i e
      rw [← e, MI.weight_basis]
      exact h j
    · exact Price.zero

variable [Request] [Design] [Forecast] {p : Plan} {a : Agency p σ β ρ}

namespace Agency

abbrev tariff (a : Agency p σ β ρ) (D : Set (MI σ)) (w : σ → ℝ) :=
  Logic.Tariff.weighted D (a.meter.net w) a.meter.half

/-- Price ink on one leaf at a constant wage (e.g. net dues). -/
theorem Basic.mark {q : Ink K KC} {v r : ℝ} (h : a.Basic)
    (i : p.Leaf) (hp : q.Pays (i.staff a.m) r) (hr : v ≤ r) (hv : v ≤ a.m.z.netDues) :
    Wage (i.year a.m) i.cell q (fun _ => v) where
  wave _ _ := hv.trans (a.meter.net_le.trans (h.meter.ok.mileage.fare (i.here _) _ _ _))
  mark l e t z := (hp l e t z).mono hr

variable [Press]

variable {f : a.Drapes}

omit [Finite σ] in
theorem Allows.mild (h : a.Allows f) (i b θ) : Mild (f b i θ) := by
  obtain ⟨_, hε, hp⟩ := (h i).tiny
  exact fun l e t z => (hp b θ l e t z).high hε

variable [Chief]

/-- Fair access to the pages. -/
structure Credible (a : Agency p σ β ρ) : Prop where
  basic : a.Basic
  fair (i b ct cm c x) :
    Fair a.meter.w (((a.snap i b).device (i.key a.m)).page ct cm c x)

namespace Credible

variable (h : a.Credible)
include h

theorem fair_rig (f : a.Drapes) (i b ct cm c x) :
    Fair a.meter.w (((a.rig f i).device b).page ct cm c x) := by
  rw [a.rig_device]
  exact h.fair _ _ _ _ _ _

theorem price_emit {b : Cases β ρ} {w : σ → ℝ}
    (hf : a.Allows f) (i : p.Leaf) (g : Pigment p.tune β ρ)
    (hw : ∀ θ, Wage (i.year a.m) i.cell (g b θ) (w ∘ a.stamps.pen i)) (n : MI σ) :
    Price (MI.weight w n - a.meter.w) ((a.rig f i).emit g b n) :=
  fun z => (h.fair_rig f i b _ _ _ _).emit (h.basic.firm.leaflet i)
    (hf.mild i b z.1) (hw z.1) n

/-- Uniform bounds required during installation. No wage schedule
need be supplied. -/
theorem bound (i : p.Leaf) (g : Pigment p.tune β ρ) (hf : a.Allows f)
    (hp : ∃ r, g.Pays (i.staff a.m) r) (n : MI σ) :
    ∃ v, ∀ b, Price v ((a.rig f i).emit g b n) := by
  obtain ⟨r,hp⟩ := hp
  let w : σ → ℝ := fun _ => min r a.m.z.netDues
  exact ⟨_, fun b => h.price_emit (w := w) hf i g (fun θ =>
    h.basic.mark i (hp b θ) (min_le_left ..) (min_le_right ..)) n⟩

end Credible
end Agency

namespace User
variable {u : User a} {k k' : Plays p σ β ρ} {b : Cases β ρ} {w : σ → ℝ}
variable {D : Set (MI σ)} {n : MI σ} {d : ℝ}

theorem Deposit.marked (h : u.Deposit k b) (ha : a.Basic) :
    u.Marked k b (fun _ => a.m.z.netDues) where
  pen i θ := ha.mark i (h.pen i θ) le_rfl le_rfl
  guest := h.guest

variable [Press] [Chief] {f : a.Drapes}

/-- Pen seeds result from emissions, guest seeds from posted payments;
tone seeds are supplied directly. -/
theorem Marked.seed (h : u.Marked k b w) (ha : a.Credible) (hf : a.Allows f)
    {v : ℝ} (hv : v ≤ MI.weight w n - a.meter.w)
    (tone : ∀ r j, Price v ((k b).tone r j n)) (i : p.tune.Note) :
    Price v ((u.ink f k b).seed i n) := by
  cases i using p.noteCases with
  | pen i j =>
    rw [u.seed_pen, Rig.seed, Device.seed]
    split
    · exact (ha.price_emit hf i (k.pen i) (h.pen i) n).mono hv
    · exact Price.zero
  | guest g =>
    rw [u.seed_guest]
    exact fun z => (Single.price_emit (h.guest g) n _).mono
      (hv.trans (sub_le_self _ a.meter.w_pos.le))
  | tone r j =>
    rw [u.seed_tone]
    exact tone r j

theorem Deposit.seed (h : u.Deposit k b) (ha : a.Credible) (hf : a.Allows f)
    (hn : n ∈ a.D) (hn0 : n ≠ 0) (i : p.tune.Note) :
    Price (a.meter.target n.size) ((u.ink f k b).seed i n) := by
  apply (h.marked ha.basic).seed ha hf _ (h.tone hn hn0)
  rw [MI.weight_const, nsmul_eq_mul]
  exact a.meter.dues_n (MI.size_pos.mpr hn0)

theorem Bill.seed (h : u.Bill k b D w) (ha : a.Credible) (hf : a.Allows f)
    (hn : n ∈ D) (hn0 : n ≠ 0) :
    ∀ i, Price (MI.weight w n - a.meter.w) ((u.ink f k b).seed i n) :=
  h.marked.seed ha hf le_rfl (fun r j => (h.tone hn hn0 r j).mono
    (sub_le_self _ a.meter.w_pos.le))

theorem Bill.seed_sub (h : u.Bill k b D w) (h' : u.Bill k' b D w)
    (c : a.Close k k' b D w d) (ha : a.Credible) (hf : a.Allows f)
    (hn : n ∈ D) (hn0 : n ≠ 0) (i : p.tune.Note) :
    Price (MI.weight w n - a.meter.w + d) ((u.ink f k b).seed i n - (u.ink f k' b).seed i n) := by
  cases i using p.noteCases with
  | pen i j =>
    rw [u.seed_pen, u.seed_pen, Rig.seed, Rig.seed, Device.seed, Device.seed]
    split
    · exact fun z => (ha.fair_rig f i b _ _ _ _).emit_sub
        (ha.basic.firm.leaflet i) (hf.mild i b z.1) (h.marked.pen i z.1) (h'.marked.pen i z.1)
        (fun _ _ _ _ _ => c.pen i z.1 _ _ _ _) n
    · rw [sub_self]; exact Price.zero
  | guest =>
    rw [u.seed_guest, u.seed_guest, sub_self]
    exact Price.zero
  | tone r j =>
    rw [u.seed_tone, u.seed_tone]
    exact (c.tone hn hn0 r j).mono (add_le_add_left (sub_le_self _ a.meter.w_pos.le) _)

/-! ### Paying the score -/

omit [Press] [Chief] in
theorem Bill.pricePlan (h : u.Bill k b D w) :
    a.hall.PricePlan (a.tariff D w) a.meter.ow :=
  ⟨Logic.Tariff.weighted_balanced h.down, h.through, a.meter.w_le, le_rfl,
    a.meter.half_budget (by norm_num)⟩

omit [Press] [Chief] in
private theorem tariff_le (a : Agency p σ β ρ) (D w) (hn : n ≠ 0) :
    (a.tariff D w).p n ≤ MI.weight w n :=
  (add_le_add_right a.meter.half_le _).trans (a.meter.taxed w hn)

theorem Bill.funds (h : u.Bill k b D w) (ha : a.Credible) (hf : a.Allows f) :
    (u.ink f k b).Funds (a.tariff D w) a.meter.ow where
  bed hn hn0 := (h.bed hn hn0).mono (tariff_le a D w hn0)
  seed hn hn0 i := (h.seed ha hf hn hn0 i).mono (a.meter.wt_seed w hn0)

theorem Bill.close (h : u.Bill k b D w) (h' : u.Bill k' b D w)
    (c : a.Close k k' b D w d) (ha : a.Credible) (hf : a.Allows f) :
    (u.ink f k b).Close (u.ink f k' b) (a.tariff D w) a.meter.ow d where
  lead := by
    rw [add_comm]
    exact c.lead.mono (add_le_add_left ((a.meter.half_budget (by norm_num)).trans a.meter.half_le) _)
  bed hn hn0 := (c.bed hn hn0).mono (add_le_add_left (tariff_le a D w hn0) _)
  seed hn hn0 i := by
    rw [add_right_comm]
    exact (h.seed_sub h' c ha hf hn hn0 i).mono (add_le_add_left (a.meter.wt_seed w hn0) _)

theorem Deposit.symm (h : u.Deposit k b) (f : a.Drapes) :
    (u.ink f k b).Symmetric a.D :=
  fun _ => h.symmetric

theorem WellPaid.ordinary (h : u.WellPaid k b) (ha : a.Credible) (hf : a.Allows f)
    {v : ℝ} (hv : v ≤ a.m.z.spin) :
    (u.ink f k b).Ordinary (a.world b) a.cap v := by
  have price (j : ℕ) : v*j + (a.world b).r + 10^13*(a.world b).w ≤ a.meter.target j :=
    le_trans (add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg j)) _) _) (a.meter.ordinary_target j)
  exact {
    bed hn hn0 := (h.bed (h.deposit.cap _ hn) hn0).mono (price _)
    seed hn hn0 i := (h.deposit.seed ha hf (h.deposit.cap _ hn) hn0 i).mono (price _) }

end User
end Crown

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
