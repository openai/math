module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.UriEntry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.UriClaim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.UriIncentive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.UriPortal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Badge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Wheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Power
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowFlip

/-!
# Changing the request

For ADS `dann`, F.D9.
A launch guild, and a register for making local payments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Microwave T.Glide
open Engine.Kiln Engine.Aurora

variable [Request] [Design] [Forecast]

section
variable [Zoom] [E.Size] [Socket] {b : Book}

/-! ## Registry -/

section
variable (o : Office b) (s : Flame o.a)

/-- The request is payable to cohort D at step d. -/
structure Coin (d D : Date b.page) (F : AXJet b.page) : Prop where
  coupon : Coupon o.a d F
  ready : F.Ready o.a D (noon d).t
  date : D.val = d.val ∨ D.val = d.val + 1

structure Purchasing (d : Date b.page) (X : Packet b.page) : Prop where
  cmd : Command o (noon d) (0,X)
  clean : Clean o X
  moving : OnBeat b (0,X)
  real : Whole b (0,X)
  within : Within (lot o.a d) ((0,X) : Page b)

structure Fits (e : Age) (Y : Page b) : Prop where
  running : Running b e
  legal : Legal o e Y
  moving : OnBeat b Y
  real : Whole b Y

/-- Register of bids, translating jet requests to seed commands,
and supporting response regularity and exact localization.
At each edit, the lot bounds the change of beam within our walk
region; we can also compare different ages where changes stay
in an aperture (`angular`). -/
structure Register : Prop where
  buy {d D F} : Coin o d D F → Price (allowance b d.val) F →
    Purchasing o d (paint o s D F)
  price {d D F q} : Coin o d D F → Price q F →
    Price (q - toll b D.val - royalty b) (paint o s D F)
  linear {d D F G} : Coin o d D F → Coin o d D G → ∀ t : K,
    paint o s D (F+t•G) = paint o s D F + t • paint o s D G
  sound {e Y} : Fits o e Y → Sonorous b e (beam o .full Y)
  due {d Y Z} : Fits o (noon d) Y → Fits o (noon d) Z →
    Within (lot o.a d) (Y-Z) →
    Due o.a d (beam o .full Y - beam o .full Z)
  arc {e} {Y : K → Page b} : (∀ t ∈ delta, Fits o e (Y t)) → Arc Y →
    ∀ v p, Scope o.a (floor b) p → Arc (fun t => beam o .full (Y t) v p)
  angular {e e' Y Z} (d : Date b.page) :
    Fits o e Y → Fits o e' Z → Within (jamb o.a) (Y-Z) →
    Within {x | Age.Admit b d.val x} (Y-Z) →
    ∀ v p, Scope o.a (floor b) p → (beam o .full Y - beam o .full Z) v p ≠ 0 →
      Age.Ap b d.val (p 3)

variable [ElemTheory] [Geo.PostTheory] {d D : Date b.page} {F : AXJet b.page}

omit [Socket]

theorem Coupon.prize_coin (c : Coupon o.a d F) (h : Shelter o.a) :
    Coin o d d (prize o.a d F) :=
  ⟨c.prize_coupon h, c.prize_ready h, .inl rfl⟩

theorem Coupon.roll_coin (c : Coupon o.a d F) (h : Shelter o.a)
    (k : D.val = d.val + 1) : Coin o d D (roll o.a d F) :=
  ⟨c.roll_coupon h, c.roll_ready h k, .inr k⟩

end

section
variable {o : Office b} {d : Date b.page}

theorem Purchasing.add {X Y} (h : Purchasing o d X) (k : Purchasing o d Y)
    {t} (g : Forge o (noon d) t) : Purchasing o d (X+Y) where
  cmd := by simpa only [Prod.mk_add_mk, add_zero] using h.cmd.add k.cmd g
  clean := h.clean.add k.clean
  moving := by simpa only [Prod.mk_add_mk, add_zero] using h.moving.add k.moving
  real := by simpa only [Prod.mk_add_mk, add_zero] using h.real.add k.real
  within := by simpa only [Prod.mk_add_mk, add_zero] using h.within.add k.within

end

/-! ## The guild -/

abbrev Auth (o : Office b) (e : Age) := (e.showing o.toJar).Contract

/-- Launch license at a running age. A `claimed` certificate enforces
within-aperture; seats can trace back to a stem at the same node. -/
structure Guild (o : Office b) (e : Age) : Prop where
  running : Running b e
  zero : o.seed 0 = 0
  add {F G} : Auth o e F → Auth o e G → o.seed (F+G) = o.seed F + o.seed G
  smul {F} : Auth o e F → ∀ t : KC, o.seed (t • F) = t • o.seed F
  price {F q} : Auth o e F → Price q F → Price (q - royalty b) (o.seed F)
  tidy {F} : Auth o e F → Clean o (o.seed F)
  speaks {F p l} : Auth o e F → CartInt l → Packet.seats (o.seed F) p l ≠ 0 →
    ∃ k, F k ≠ 0 ∧ l.1.Single ∧ l.1.point = k.r
  within {F u α} : Auth o e F → (∀ k, F k ≠ 0 → claimed o.a u α k) →
    Within (aperture o.a u α) ((0,o.seed F) : Page b)
  buy {F} : Auth o e F → F.Pair F → Price (b.f * b.page.v 233.5) F →
    Command o e (0,o.seed F) ∧ OnBeat b (0,o.seed F) ∧ Whole b (0,o.seed F)

section
variable {o : Office b} {e : Age}

theorem Guild.sum (g : Guild o e) {ι : Type} {F : ι → Kick o.a} (t : Finset ι)
    (auth : ∀ i ∈ t, Auth o e (F i)) :
    Auth o e (∑ i ∈ t, F i) ∧ o.seed (∑ i ∈ t, F i) = ∑ i ∈ t, o.seed (F i) := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨Show.Contract.zero, g.zero⟩
  | insert i t h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    have a := auth i (Finset.mem_insert_self ..)
    obtain ⟨f,k⟩ := ih (fun j m => auth j (Finset.mem_insert_of_mem m))
    exact ⟨Show.Contract.add a f, (g.add a f).trans (congrArg (_ + ·) k)⟩

end

section
variable {o : Office b} (s : Flame o.a) (D : Date b.page) (F : AXJet b.page)

omit [Socket]

theorem act_mark : s.act D F dims.mark = s.tick D F := ite_eq_left rfl

theorem act_rest {i} (h : i ≠ dims.mark) : s.act D F i = s.blank D i := ite_eq_right h

variable {s D F} {e : Age}

theorem tick_auth (r : Microwave.Burn o s D F e) : Auth o e (s.tick D F) :=
  act_mark s D F ▸ r.good dims.mark

end

end

class RegisterTheory [E.Size] [Socket] [Charter] : Prop where
  guild [Zoom] {i z o e} : Badge i z o → Running (volume i) e → Guild o e
  register [Zoom] {i z o s} : Badge i z o → Microwave.Stable o s → Register o s

section

variable [Zoom] {b : Book} (d : Date b.page)

theorem alpha_border {r s : ℝ} (rmax : r < dayMax b) (lo : 0 ≤ s)
    (hi : s ≤ Rung.steps b.page + 1) : Border b r (Age.α b s) :=
  ⟨rmax, Set.Icc_subset_Icc (by norm_num) (by norm_num) (Age.α_range ⟨lo, hi⟩)⟩

theorem lot_border : Border b (pegline d) (Age.α b (gate d)) :=
  alpha_border (pegline_lt d) ((Nat.cast_nonneg _).trans (gate_day d)) (gate_last d)

theorem wedge_border : Border b (d.val - 0.13) (Age.α b (d.val + 0.25)) :=
  alpha_border (offset_lt d (by norm_num : (-0.13:ℝ) < 2)) (by positivity)
    ((gate_range d).1.trans (gate_last d))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
