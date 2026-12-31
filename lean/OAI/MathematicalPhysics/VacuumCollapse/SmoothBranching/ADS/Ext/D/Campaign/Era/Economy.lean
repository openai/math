module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Permit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceGuarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Sticker economy in an era

ADS `dann`. Here we choose the meter and palette bandwidths, and
do the arithmetic used in the main and side audits.

There are distinct width budgets for geometry, for the
earlier-effective operator(s), and for elimination. In making a
coupon-wide conclusion we can afford to widen the width cost; for
the main run we need also grammar conclusions (without widening a
given width) and pass a sibling, more tightly closed grammar through
the very same elimination.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped XPay
open ZoomCalc E.Engine Counter

variable [Request] [Design] [Forecast] [Zoom]

/-- Consecutive scales, with year `z` following year `y`. -/
structure Scales (y z : Slip) : Prop where
  jump : z.x = y.f
  menu : y.page.Next z.page

variable (y z : Slip)

/-- Among earlier packets, choose the main (with a choice of load) or side collection. -/
inductive Look where
  | main (l : Load)
  | side

namespace Look

def Ω : Look → Avg.Port
  | .main _ => aperture y
  | .side => belt

/-- Price threshold over the venue. -/
def dues : Look → ℝ
  | .main .bare => 10^6 * width y
  | _ => z.year.dues

def charge : Look → ℝ
  | .main _ => Campaign.charge y
  | .side => y.f * c 70

/-- Porch coupon width, in and out. -/
def entry : Look → ℝ
  | .main _ => width y
  | .side => y.f * c 70.5

def exit : Look → ℝ
  | .main _ => 2 * width y
  | .side => y.f * c 71

/-- Committee geometry charge. Movement and geometry are paid at the
next year's scale even if the chosen packet set is empty. -/
abbrev toll (k : Look) : Toll :=
  ⟨k.charge y, z.year.η, z.year.η, z.year.uCap⟩

abbrev meter (k : Look) : Meter :=
  ⟨⟨z.year, z.year⟩, k.toll y z, z.year.uThin, true⟩

/-- Background angular width. -/
abbrev floor (k : Look) : ℝ := 1000 * k.charge y

end Look

variable {y z}

namespace Scales

variable (s : Scales y z)
include s

private theorem inc : y.page.Next z.year.menu := s.menu
private theorem step : z.year.x = y.f := s.jump

omit s in
theorem width_pos : 0 < width y := by
  xpay y.pos []

theorem due : 10^6 * width y ≤ z.year.dues := by
  xpay y.pos [s.inc, s.step]

theorem meter_ok (k : Look) : (k.meter y z).OK := by
  refine ⟨.inl rfl, ?_⟩
  have hc : z.year.uCap ≤ k.charge y ∧ k.charge y ≤ z.year.charge := by
    cases k <;> dsimp only [Look.charge] <;> xpay y.pos [s.inc, s.step]
  refine ⟨hc.1, hc.2, rfl, ?_, le_rfl, hc.1, ?_, ?_⟩ <;>
    dsimp only [Look.meter, Look.toll] <;> xpay z.year.pos []

end Scales

namespace Look

variable (y) (k : Look)

theorem entry_width : width y ≤ k.entry y := by
  cases k <;> dsimp only [entry] <;> xpay y.pos []

theorem entry_charge : k.floor y ≤ k.entry y := by
  cases k <;> dsimp only [entry, floor, Look.charge] <;> xpay y.pos []

theorem chip : Campaign.charge y ≤ k.charge y := by
  cases k <;> dsimp only [Look.charge] <;> xpay y.pos []

/-- We can take the venue's full sky family very cheaply. -/
theorem venue : y.x * c 98 ≤ k.charge y :=
  le_trans (by xpay y.pos []) (k.chip y)

theorem pitch : 0 < y.nextDialPrices.pi ∧
    1000 * y.nextDialPrices.pi ≤ k.charge y := by
  suffices 0 < Depth.pitch y.x ∧ 1000 * Depth.pitch y.x ≤ Campaign.charge y from
    ⟨this.1, le_trans this.2 (k.chip y)⟩
  xpay y.pos []

theorem charge_pos : 0 < k.charge y :=
  lt_of_lt_of_le (by xpay y.pos []) (k.chip y)

variable {y}

theorem aperture {xp} (h : xp ∈ k.Ω y) : xp ∈ Campaign.aperture y := by
  have := k.pitch y
  cases k
  · exact h
  · change ExactPrice 0 xp.2 at h
    exact ⟨h.1.mono (by linarith), h.2.mono (by linarith)⟩

theorem moment {xp} (h : xp ∈ k.Ω y) :
    Price (-k.charge y) xp.2 ∧ Low (k.charge y) xp.2 := by
  have := k.pitch y
  obtain ⟨hp, hl⟩ := k.aperture h
  exact ⟨hp.mono (by linarith), hl.mono (by linarith)⟩

theorem wide {u} (hu : k.charge y ≤ u) : Avg.Wide u (k.Ω y) := by
  intro xp hx xp' he
  have hm : High u (xp'.2 - xp.2) := High.snd he
  obtain ⟨h₁,h₂⟩ := k.pitch y
  cases k
  · obtain ⟨hp, hl⟩ := hx
    constructor <;> zprice [hp, hl, hm, hu, h₁, h₂]
  · change ExactPrice 0 xp.2 at hx
    change ExactPrice 0 xp'.2
    zprice [hx, hm, hu, h₁, h₂]

theorem ports (β ρ : Type) :
    Crown.Ports (fun _ : β × (ρ → K) => k.Ω y) (k.charge y) (k.floor y) where
  price _ _ h := (k.moment h).1
  low _ _ h := (k.moment h).2
  wide _ := k.wide (by unfold floor; linarith [k.charge_pos y])

end Look

namespace Scales
variable (s : Scales y z) (k : Look)
include s

structure Budget (y z : Slip) (k : Look) : Prop where
  meter_ok : (k.meter y z).OK
  lo : 16 * k.charge y ≤ k.entry y
  sip : k.entry y + Crown.sip z.year ≤ k.exit y
  fits : k.entry y ≤ k.exit y
  porch : k.exit y ≤ z.year.B0
  due : 10^6 * width y ≤ k.dues y z
  yaw : 10000 * (k.toll y z).wide ≤ over y

theorem budget : Budget y z k := by
  refine ⟨s.meter_ok k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (k.entry_charge y)
    unfold Look.floor; linarith [k.charge_pos y]
  · cases k <;> dsimp only [Look.entry, Look.exit] <;> xpay y.pos [s.inc, s.step]
  · cases k <;> dsimp only [Look.entry, Look.exit] <;> xpay y.pos []
  · cases k <;> dsimp only [Look.exit] <;> xpay y.pos [s.inc, s.step]
  · cases k with
    | main l => cases l; exact le_rfl; all_goals exact s.due
    | side => exact s.due
  · change 10000 * (z.year.η * c 60) ≤ over y
    xpay y.pos [s.inc, s.step]

end Scales

namespace Scales

variable (s : Scales y z)
include s

theorem entry_world (k : Look) : k.entry y ≤ z.year.x * c 191 :=
  (s.budget k).fits.trans <| (s.budget k).porch.trans (by xpay z.year.pos [])

theorem market_ok {Λ} (hl : Price 0 Λ) (k : Look) :
    (market Λ z.year (k.Ω y)).OK := by
  have h : k.charge y ≤ z.year.x * c 191 :=
    le_trans (by linarith [(s.budget k).lo, k.charge_pos y]) (s.entry_world k)
  refine ⟨(k.charge_pos y).trans_le h, ?_, ?_, k.wide h, hl.mono ?_, ?_⟩
  · dsimp only [market]; xpay z.year.pos []
  · dsimp only [market]; xpay z.year.pos []
  · exact neg_nonpos.mpr ((k.charge_pos y).trans_le h).le
  · exact fun _ hx => (k.moment hx).1.mono (neg_le_neg h)

end Scales

/-- Through the main earlier oracle, toggles are charged strictly
above the activation threshold. -/
abbrev cost (z : Slip) (l : Load) : ℝ :=
  0.9 * z.year.cheap (rank l)

theorem cost_bounds (z : Slip) (l : Load) :
    2 * z.year.dues ≤ cost z l ∧ cost z l ≤ z.year.cap ∧
    cost z l ≤ 0.99 * z.year.cheap (rank l) := by
  cases l <;>
    simp only [cost, Year.cheap, Year.p, rank, Fin.val_zero, Fin.val_one,
      show (2 : Year.Rank).val = 2 from rfl] <;> xpay z.year.pos []

section
variable [Block] [Relay.Press] [T.Disk.Engine]

def Look.cells (lane : Stage.Lane) : Look → Finset Year.Cell
  | .main .bare => ∅
  | .main .first => (mainCells lane).filter fun a => a.rank.val = 0
  | .main .second => (mainCells lane).filter fun a => a.rank.val ≤ 1
  | .main .full => mainCells lane
  | .side => sideCells lane

namespace Look
variable {lane : Stage.Lane} {a : Year.Cell} {l : Load}

omit [Zoom]
theorem main_subset : (main l).cells lane ⊆ mainCells lane := by
  cases l
  · exact Finset.empty_subset _
  · exact Finset.filter_subset ..
  · exact Finset.filter_subset ..
  · exact fun _ h => h

theorem prev_subset : (main l.prev).cells lane ⊆ (main l).cells lane := by
  cases l
  · exact Finset.empty_subset _
  · exact Finset.empty_subset _
  · simp only [cells, Load.prev, Finset.subset_iff, Finset.mem_filter]
    rintro _ ⟨h,e⟩; exact ⟨h,by omega⟩
  · exact main_subset (l := .second)

theorem rank_new (ha : a ∈ (main l).cells lane)
    (hna : a ∉ (main l.prev).cells lane) : a.rank = rank l := by
  have h := main_subset ha
  have h₀ := (Finset.mem_filter.mp h).2.1
  cases l <;>
    simp [cells, Load.prev, h] at ha hna <;>
    rw [rank] <;> apply Fin.ext
  · change _ = 0; omega
  · change _ = 1; omega
  · change _ = 2; omega

end Look

abbrev Look.plan (lane : Stage.Lane) (k : Look) : Crown.Plan :=
  ⟨∅, none, k.cells lane, none⟩

theorem Scales.good (s : Scales y z) (k : Look) (lane : Stage.Lane) :
    (k.plan lane).Good (k.meter y z) where
  ok := s.meter_ok k
  long := by
    rintro ⟨a, ha⟩
    exact False.elim (Finset.notMem_empty a ha)
  cameo := Nat.zero_le _

open Invoice

variable [Geo.Widget] [Pen.Press] [Pen.Chief]

/-- Ledger verdict, at a snapshot of the sky. -/
abbrev Look.Answer (y : Slip) (n : Silo.Brochure) (k : Look) (a : Air)
    (g F : MF) (H : OH) : Prop :=
  Invoice.Answer (earlierBill n (k.cells n.hall.lane) a)
    (market n.hall.lam n.slip.year (k.Ω y)) g F H

/-- Toggle comparison. Horizontal comparison is done at a lowered bill
threshold: the added cells all pay that price by themselves; the rest
pair in order. -/
theorem Look.toggle [RawTheory] [Guarantee]
    {n : Silo.Brochure} (s : Scales y n.slip) {l : Load} {a g F H F' H'}
    (h : (Look.main l).Answer y n a g F H)
    (h' : (Look.main l.prev).Answer y n a g F' H') :
    Price (cost n.slip l) (F - F') ∧
    Raw.PriceOn (Campaign.aperture y) (cost n.slip l) (H - H') := by
  have hc := (cost_bounds n.slip l).2.1
  have hv := Invoice.Answer.changeE h hc
  rw [← Raw.priceOn_univ]
  refine hv.agree_of_eq (Invoice.Answer.changeE h' hc)
    (Score.World.wide_univ _) (Score.World.views_univ _) ?_ rfl
  let W := (market n.hall.lam n.slip.year (Campaign.aperture y)).changeE (cost n.slip l)
  let p (x : Year.Cell) : Panel := ⟨n.slip.year, x, stageISO n a, 0⟩
  have valid (x) (hx : x ∈ (Look.main l).cells n.hall.lane) :
      (Entry.pen (p x)).Valid W := by
    apply hv.valid
    exact (Invoice.Ledger.mem_year ..).mpr ⟨x, hx, rfl⟩
  apply Align.cells
  · intro x hx he
    apply Entry.Skip.expensive
    have hgood : Panel.Valid (p x) W := valid x hx
    change (p x).Expensive (cost n.slip l)
    apply hgood.expensive99.mono
    change _ ≤ 0.99 * n.slip.year.cheap x.rank
    rw [Look.rank_new hx he]
    exact (cost_bounds _ _).2.2
  · intro x hx he
    exact False.elim (he (Look.prev_subset hx))
  · intro x hx _
    refine .pair (.refl (valid x hx).gated (.inl ?_))
    apply (Look.main l).wide
    have b := s.budget (.main l)
    have h₁ := b.porch.trans (n.slip.year.width_bounds (Year.penPage x) 0).1
    exact le_trans (by linarith [b.lo, (Look.main l).charge_pos y]) (b.fits.trans h₁)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era
