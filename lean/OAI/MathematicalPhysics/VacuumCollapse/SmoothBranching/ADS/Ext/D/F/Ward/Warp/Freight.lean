module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Wake.Receipt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ward
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix

/-!
# Climate at a station

Through the compatible slab, and on each half for general rotations,
we set up the tape method for the Ward identities. In particular:

* rotate in the active strip,
* continue axially from the strip to the incoming boundary,
* let the echo propagate the rotations using locality on the ancestry set,
* charge each action term for transactions, and also charge for
  involving the wave solver.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

section

open ZoomCalc

open Ultra
variable [Request] [Design] [Forecast] [Zoom] (f : Gateway)

namespace Window
open F.Frame Ultra.Frame

def cut (x : K) :=
  switch 0 (f.foreshore / 2) x * switch (3*f.headland) (2*f.headland) x

def coat : K4 → K := cut f ∘ f.c.b.level

theorem left : 0 < f.foreshore / 2 :=
  div_pos f.foreshore_pos (by norm_num)

theorem right : 2*f.headland < 3*f.headland := by
  linarith only [f.headland_pos]

theorem range {x} (nz : cut f x ≠ 0) : 0 < x ∧ x < 3*f.headland :=
  window_range (left f) (right f) nz

theorem price {x} (nz : cut f x ≠ 0) : Price (f.c.ω * 0.270) x :=
  Price.of_le (by zprice [f.headland_exact, f.c.ω_pos]) (range f nz).1.le (range f nz).2.le

theorem halo {x} (nz : cut f x ≠ 0) : f.c.halo x :=
  (price f nz).high (by xpay f.c.y.pos [])

theorem uniform [ElemTheory] : UniformZ f.c.ω (cut f) := by
  refine window_uniform (by zprice [f.foreshore_exact, f.c.ω_pos]) ?_
  rw [show 2*f.headland - 3*f.headland = -f.headland by ring]
  zprice [f.headland_exact, f.c.ω_pos]

variable (v : f.c.Valid)
include v

theorem wide [ElemTheory] : UniformZ f.c.F75 (coat f) where
  lifts := v.lifts_level.post (uniform f).lifts
  hol X := by
    have maps : Set.MapsTo f.c.b.level (disc f.c.F75 X) (disc f.c.ω (f.c.b.level X)) :=
      fun _ h => Door.high_level v.regular (High.mono h (by xpay f.c.y.pos []))
    by_cases h : f.c.halo (f.c.b.level X)
    · exact ((uniform f).hol _).comp ((v.hol_level h).mono
        (fun _ g => High.mono g (by xpay f.c.y.pos []))) maps
    · apply (Hol.const 0).congr
      intro Y g
      symm
      by_contra e
      have z := halo f (x := f.c.b.level Y) e
      exact h (by simpa using z.sub (High.mono (maps g) (by xpay f.c.y.pos [])))

theorem ready [ElemTheory] : Coat f (coat f) f.c.F75 where
  wide := wide f v
  price _ := window_price ..
  localizes X nz := by
    change cut f (f.c.b.level X) ≠ 0 at nz
    obtain ⟨x, k, rfl⟩ := Door.exists_pocket v.regular (v.halo_tube (halo f nz))
    rw [Door.level_chart v.regular k] at nz
    refine ⟨x, ⟨⟨Fuzzy.of_le (le_trans ?_ (range f nz).1.le), Fuzzy.of_le ?_⟩, price f nz⟩, rfl⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (f.c.emit.floor_pos v _).le
    · zprice +sign [price f nz, f.c.L_pos, f.c.L_exact,
        show 2*f.c.db < f.c.ω * 0.270 by xpay f.c.y.pos []]

theorem plateau {x : K4} (h : x 2 ∈ f.fore) : coat f (cart f x) = 1 := by
  unfold coat cart
  rw [Function.comp_apply, f.anc_level_eq v (f.fore_anc h)]
  have t : (1:ℝ) < 2 := by norm_num
  apply window_one (left f) (right f)
  · have k := h.1.coeff (f.anc_pos (f.fore_anc h)).le t
    rw [map_ofNat] at k
    linarith only [k]
  · simpa only [map_ofNat] using h.2.coeff f.headland_pos.le t

end Window

theorem prism {b : Pict.House} {u} (s : Wake.Site f b u) [IntegrationTheory] :
    Prism b.blank.air (Wake.range f) := by
  have arc := s.lawful.blank_arcade
  rw [← s.ann] at arc
  apply prism_of_arcade arc
    ⟨_, fun _ h _ => f.anc_level_wide s.valid h le_rfl⟩
  rintro X h
  obtain ⟨x, hx, rfl⟩ := f.anc_branch s.valid h
  refine ⟨x, rfl, fun r hr => ?_, fun y leg => f.anc_pocket s.valid ⟨?_, ?_⟩⟩
  · rw [s.dial]
    constructor
    · refine le_trans ?_ (f.anc_pos hx).le
      exact mul_nonpos_of_nonpos_of_nonneg
        ((K.real_strictMono.monotone (by linarith only [hr])).trans_eq (map_zero _)) f.c.L_pos.le
    · have g := hx.2.coeff (mul_nonneg (by norm_num) f.c.L_pos.le)
        (show 1 < 1+r/2 by linarith only [hr])
      simp only [map_add, map_ofNat, map_one, map_div₀] at g ⊢
      linarith only [g]
  · by_cases small : y 2 ≤ 2e-7*b.z.dial.Ldiam
    · exact hx.1.trans (.of_le (leg.2 small))
    · refine .of_le (le_trans ?_ (le_of_not_ge small))
      rw [s.dial]
      zprice +sign [f.foreshore_exact, f.c.L_pos, f.c.L_exact,
        show 2*f.c.db < f.c.ω * 0.275 by xpay f.c.y.pos []]
  · intro r hr
    have g := (leg.1 (2*r) (by positivity)).2
    rw [map_add, map_mul, map_ofNat, s.dial] at g
    rw [abs_of_pos (mul_pos (by norm_num) f.c.L_pos)]
    linarith only [g]

variable {f}

/-- Sector of polarized rotation. -/
def Sector (r : Rate f) : Set K :=
  {x | x ∈ f.anc ∧ (x ∈ f.fore ∨ r.part = none) ∧ r.Here x}

def sectors (r : Rate f) : Set K4 :=
  f.c.b.level ⁻¹' Sector r

namespace Sector
variable (r : Rate f)

theorem full (e : r.part = none) {x} (h : x ∈ f.anc) : x ∈ Sector r :=
  ⟨h, .inr e, by intro k g; rw [e] at g; cases g⟩

theorem span : Set.Icc (f.shoal r.part) (f.deep r.part) ⊆ Sector r := by
  intro x h
  have k := f.part_fore _ h
  refine ⟨f.fore_anc k, .inl k, ?_⟩
  rintro (_|_) e <;> rw [e] at h
  · exact .inl h.1
  · exact .inl h.2

theorem perturb {x y} (h : x ∈ Sector r) (hy : High f.c.ω (y-x)) : y ∈ Sector r := by
  have d := hy.mono (show f.c.ω*0.275 ≤ f.c.ω by xpay f.c.y.pos [])
  have p : Price f.c.gapRate (y-x) := hy.price.mono (by xpay f.c.y.pos [])
  refine ⟨f.anc_perturb h.1 d, h.2.1.imp (fun k => f.fore_perturb k d) id, ?_⟩
  rintro (_|_) e
  · exact Chance.wire_iff.mpr ((Chance.wire_iff.mp (h.2.2 _ e)).trans (.inr p.sub_symm))
  · exact Chance.gate_iff.mpr (Below.trans (.inr p) (Chance.gate_iff.mp (h.2.2 _ e)))

theorem wide (v : f.c.Valid) : WideZ (sectors r) :=
  ⟨_, fun _ h _ k => perturb r h (Door.high_level v.regular k)⟩

theorem sub : sectors r ⊆ Wake.range f := fun _ h => h.1

theorem all (e : r.part = none) : sectors r = Wake.range f :=
  Set.Subset.antisymm (sub r) (fun _ h => full r e h)

theorem cart_mem (v : f.c.Valid) {x : K4} (h : x 2 ∈ Sector r) : cart f x ∈ sectors r := by
  change f.c.b.level (f.c.b.pocketChart x) ∈ Sector r
  rwa [f.anc_level_eq v h.1]

end Sector

variable (f)

theorem quiet {x} (hx : High f.c.ω (x-f.foreshore)) : f.road.Quiet x := by
  have p : Price f.c.gapRate (x-f.foreshore) := hx.price.mono (by xpay f.c.y.pos [])
  apply Chance.gate_iff.mpr
  refine Below.trans (.inr p) (.inl ?_)
  have h : mon f.c.outletRate ≤ f.foreshore := by
    zprice +sign [f.foreshore_exact, f.foreshore_pos,
      show f.c.ω * 0.275 < f.c.outletRate by xpay f.c.y.pos []]
  change f.center / 2 ≤ f.center - mon f.c.outletRate
  unfold Gateway.foreshore at h
  linarith only [h]

theorem incoming_of_far (v : f.c.Valid) {x : K4} (h : x 2 ∈ f.anc)
    (far : f.headland ≤ x 2) : Incoming f x :=
  ⟨f.anc_window v h, le_trans (mul_le_mul_of_nonneg_right
    (show (1.15:K) ≤ 1.2 by norm_num) f.c.emit.width_pos.le) far⟩

namespace Draft
variable {f} {b : Pict.House} (d : Draft b f)
abbrev metric := Wake.g f b d.w.slate (d.w.y d.a)
abbrev err := Wake.r f b d.w.slate (d.w.y d.a)
abbrev earn := Wake.Earn f b d.w.slate (d.w.y d.a)

structure Setup : Prop extends d.Sound where
  coat_one {x} : x 2 ∈ f.fore → d.M (cart f x) = 1

namespace Setup
variable {d} (s : d.Setup)
include s

theorem base : Wake.Base f b d.u d.w.slate (d.w.y d.a) where
  lawful := s.law
  chance := s.chance
  ash := s.sweep.dusk.ash
  plan := s.sweep.plan
  inc := s.walk.inc

theorem site : Wake.Site f b d.u := s.base.toSite

variable {x : K4}

theorem zone (h : x 2 ∈ f.anc) (q : x 2 ∈ f.fore ∨ d.r.part = none) : d.Zone x where
  window := f.anc_window s.valid h
  active := by
    by_cases fore : x 2 ∈ f.fore
    · exact .inl ⟨f.fore_box s.valid fore, s.coat_one fore⟩
    · exact .inr ⟨q.resolve_left fore, incoming_of_far f s.valid h
        (le_of_not_ge fun e => fore ⟨h.1, .of_le e⟩)⟩
  still k k' := by
    have a : cart f x ∈ Wake.range f := s.site.chart_range h
    rw [s.home_zero, s.home_zero, s.site.venue a, s.site.venue a]

theorem station (h : x 2 ∈ f.fore) : d.Zone x :=
  s.zone (f.fore_anc h) (.inl h)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [RawTheory]
variable [FourierTheory]

theorem hall : Theater d.scene Pict.lens knob (Wake.range f) :=
  s.theater (prism f s.site)

theorem spin [HullTheory] :
    Varying d.scene (sectors d.r) d.w.slate.tape (Fiber d.r) := by
  apply s.varying
  rintro X h
  change f.c.b.level X ∈ Sector d.r at h
  obtain ⟨x, hx, rfl⟩ := f.anc_branch s.valid h.1
  rw [f.anc_level_eq s.valid hx] at h
  exact ⟨x, rfl, s.zone hx h.2.1, h.2.2⟩

omit [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [RawTheory] in
theorem cold (h : High f.c.ω (x 2-f.foreshore)) :
    Frost b.blank d.w.slate.tape (Fiber d.r) (cart f x) :=
  s.labeled.frost s.won s.valid (f.fore_box s.valid
    (f.fore_perturb f.foreshore_fore (h.mono (by xpay f.c.y.pos [])))) (quiet f h)

theorem gate_velocity [HullTheory] (e : d.r.part = some .gate)
    (h : High f.c.ω (x 2-f.foreshore)) (j) :
    J.Ward.gDot d.scene knob j (cart f x) = 0 := by
  refine (s.cold h).velocity s.hall s.spin
    (Sector.cart_mem _ s.valid (Sector.perturb _ (Sector.span _ ?_) h)) _
  rw [e]
  exact ⟨le_rfl, f.foreshore_center⟩

end Setup
end Draft

/-! ## Prices for the Cartesian law -/

/-- Gain available on using a wave. -/
abbrev bonus := f.c.f * f.c.m.v 236
/-- Allowance for derivatives, coordinates, and other basic costs. -/
abbrev tax := f.c.f * ADS.c 197

variable {f} {b : Pict.House}

namespace Draft
variable (d : Draft b f)

abbrev take (k : Key) := d.w.slate.take (d.w.y d.a) k
abbrev wagon (s : K) (k : Key) : Studio.Seat Unit Index := ((), dial s 0 k)

abbrev flow := current d.scene knob
abbrev velocity (j) := J.Ward.gDot d.scene knob j
abbrev reaction (j) := J.Ward.actDot d.scene knob j

namespace Setup
variable {d} (s : d.Setup)
include s

theorem unit : f.c.f * f.c.m.v 239 ≤ b.u ∧ b.u ≤ f.c.f * f.c.m.v 240.1 :=
  s.site.unit

theorem cap : 100*b.u ≤ b.z.year.cap := by
  xpay f.c.y.pos [s.site.year_fee, s.site.year_menu, s.unit]

theorem tail : 90*b.u ≤ J.Ward.tail b.blank (Studio.slope b.z.year) := by
  have h : b.blank.fee - 90*b.blank.w ≤ 10*b.u := by
    xpay f.c.y.pos [s.site.year_fee, s.unit, s.mint.fee, s.mint.w]
  unfold J.Ward.tail
  linarith only [s.mint.depth, h, s.cap]

theorem boost : 10 * bonus f ≤ 0.999 * b.z.year.cheap 0 := by
  change 10 * bonus f ≤ 0.999 * (b.u / 10^14)
  xpay f.c.y.pos [s.unit]

variable {i : Wave.RowID b f}

theorem quote_wave (hi : b.blank.count b.blank.wave i ≠ 0) :
    3 * bonus f ≤ J.Ward.quote b.blank d.w.slate.cost i := by
  have n : i ≠ 0 := fun k => hi (k ▸ Studio.count_zero ..)
  have c : f.c.f*f.c.m.v 239 ≤ Fees.bill b.z.year b.blank.txn i :=
    s.sweep.calendar.bill_uses _ (p := fun _ => True)
      (fun h => hi (h.1.count_zero _)) le_rfl (fun _ e => False.elim (e trivial))
  rw [J.Ward.quote_of_ne _ n, s.sweep.cost]
  apply le_trans _ (sub_le_sub_right (add_le_add_left c _) _)
  xpay f.c.y.pos [s.site.w, s.mint.fee, s.site.year_fee]

theorem quote_txn (hi : 45 < b.blank.count b.blank.txn i) :
    45 * b.u ≤ J.Ward.quote b.blank d.w.slate.cost i := by
  have n : i ≠ 0 := by
    intro k
    rw [k, Studio.count_zero] at hi
    cases hi
  have g : (46:ℝ) ≤ b.blank.count b.blank.txn i := by exact_mod_cast hi
  have c := (mul_le_mul_of_nonneg_right g
    (mul_nonneg (show (0:ℝ) ≤ 0.993 by norm_num) s.site.unit_pos.le)).trans
    (s.sweep.calendar.bill_txn i)
  rw [J.Ward.quote_of_ne _ n, s.sweep.cost]
  apply le_trans _ (sub_le_sub_right (add_le_add_left c _) _)
  have h : 1000*b.blank.w ≤ 0.1*b.u := by xpay f.c.y.pos [s.site.w, s.unit]
  linarith only [h, s.mint.fee_pos, s.site.unit_pos]

theorem w : b.blank.w = f.c.f * ADS.c 190 := s.site.w

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [RawTheory]
variable [FourierTheory] [J.WardTool]

theorem receipt (j) (hi : i.size ≤ b.blank.cap) :
    J.Ward.Receipt d.scene knob j i d.w.slate.cost :=
  s.hall.valid.law.price (fun _ => s.paid _) hi

omit [IntegrationTheory] [ArcTheory] [ElemTheory] [J.WardTool] in
theorem warm (j) : (d.scene j).Warm b.z.year := by
  exact ⟨fun hi e => ((s.paid j).g hi e).mono ((s.sweep.plan.warm hi).trans
    (le_add_of_nonneg_right s.mint.fee_pos.le)), fun i => (s.silent.false i).elim⟩

theorem actual : J.Ward.Actual d.scene (Studio.slope b.z.year) :=
  s.hall.valid.law.actual (Studio.slope_pos _).le s.symm (fun j => s.mint.paid (s.warm j))

omit [J.WardTool] in
theorem velocity_price : Price (-tax f) d.velocity := by
  have m : Price (-b.blank.w) (fun j => (d.scene j).g0) :=
    price_pi_iff.mpr fun j => price_pi_iff.mpr fun X =>
      (s.mint.patch (s.fine.at_seat j) (s.warm j) (s.symm j) X).price X mem_disc_self
  exact (s.hall.metric_width.slope_price m knob).mono
    (by xpay f.c.y.pos [s.w, s.mint.room, s.site.year_fee])
theorem shore_flow [HullTheory] (e : d.r.part = none) {x : K4}
    (h : x 2 = f.foreshore) (j) :
    Price (45*b.u) (d.flow j (cart f x)) := by
  unfold flow current Series.eval
  rw [Finset.sum_apply]
  refine Price.sum fun i hi => ?_
  have k := MI.mem_cap.mp hi
  by_cases low : b.blank.count b.blank.txn i ≤ 45
  · have y : x 2 ∈ f.anc := h ▸ f.fore_anc f.foreshore_fore
    rw [(s.cold (by rw [h, sub_self]; exact .zero)).current_piece s.hall s.spin
      (s.mint.frozen s.silent) (Sector.all _ e)
      (Sector.cart_mem _ s.valid (Sector.full _ e y)) k low]
    exact .zero
  · exact ((s.receipt j k).B.apply _).mono (s.quote_txn (lt_of_not_ge low))

theorem flow_bare (j X) : Price (2 * bonus f) (d.flow j X -
    EE.Spot.boundary (Raw.vol (d.scene j).g0) (d.scene j).g0 (d.velocity j) X) := by
  refine Price.sub_trans ?_ (((s.actual.bare knob j).apply X).mono
    (le_trans (by xpay f.c.y.pos [s.unit]) s.tail))
  unfold flow current Series.eval
  rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Price.sum fun i hi => ?_
  have k := MI.mem_cap.mp hi
  by_cases wave : b.blank.count b.blank.wave i = 0
  · change Price _ (J.Ward.bonus d.scene knob j i X)
    rw [s.hall.valid.law.no_wave k wave]
    exact Price.zero
  · have g := s.receipt j k
    exact ((g.B.sub g.bare).apply X).mono
      (le_trans (by xpay f.c.y.pos []) (s.quote_wave wave))

variable [Pict.Ledger]

theorem ward {p} (earn : d.earn p) (hp : p ≤ 42*b.u)
    (s' k) {X} (hx : X ∈ Wake.range f) :
    let j := wagon s' k
    Price (p + 2*bonus f)
      (d.reaction j X - EE.pair ((d.take k).F X) (d.velocity j X)
        - EE.Spot.div (d.flow j) X) := by
  let j := wagon s' k
  have rest : d.scene j = d.take k := s.scene_rest s' k
  dsimp only
  rw [← rest]
  refine (s.actual.ward s.mint.premium knob j (p := p) (fun θ => ?_)).mono (le_min ?_ ?_)
  · rw [rest]
    exact s.base.E_price earn (hp.trans (by linarith only [s.site.unit_pos])) k (θ, X) hx
  · linarith only [hp, s.tail, s.site.unit_pos,
      show bonus f ≤ b.u by xpay f.c.y.pos [s.unit]]
  · linarith only [s.boost, Studio.slope_pos b.z.year, show 0 < bonus f by xpay f.c.y.pos []]

end Setup
end Draft

/-! ## Incoming face. The restored current is literally bare through
the cap, and the bare Euler residual has high price there. -/

open Filter

section
omit [Request] [Design] [Forecast]

theorem dm_local {g h : MF} {X} (e : g =ᶠ[nhdsZ X] h) :
    EE.Spot.dm g X = EE.Spot.dm h X := by
  refine funext fun i => Matrix.ext fun j k => ?_
  simp only [EE.Spot.dm, Matrix.of_apply, Cal.D_zoom]
  exact difZ_congr (e.mono fun _ a => by rw [a]) _

theorem density_local {g h : MF} {X} (e : g =ᶠ[nhdsZ X] h) (Λ) :
    Raw.E Λ g X = Raw.E Λ h X := by
  have d : EE.Spot.ddm g X = EE.Spot.ddm h X := by
    funext i j
    exact congrFun (dm_local ((eventually_eventually_nhdsZ e).mono
      (fun _ a => congrFun (dm_local a) j))) i
  unfold Raw.E EE.Spot.density Raw.vol
  rw [mem_of_mem_nhdsZ e, dm_local e, d]
end

variable (f)

def Bay (x : K) := High (f.c.ω * 0.275) (x-f.offing)
def bay : Set K4 := {X | Bay f (f.c.b.level X)}

namespace Bay
variable {f} {x} (h : Bay f x)
include h

theorem anc : x ∈ f.anc := f.anc_perturb f.offing_anc h

theorem inner : x ∈ Set.Icc (1.49*f.c.d.Ldiam) (1.51*f.c.d.Ldiam) := by
  have k : |x - f.offing| < 0.01 * f.c.d.Ldiam := by
    zprice +sign [show High _ _ from h, f.c.L_pos, f.c.L_exact,
      show 2*f.c.db ≤ f.c.ω * 0.275 by xpay f.c.y.pos []]
  unfold Gateway.offing at k
  constructor <;> linarith only [abs_lt.mp k]

theorem far : f.headland ≤ x := by
  refine le_trans ?_ h.inner.1
  zprice +sign [f.headland_exact, f.c.L_pos, f.c.L_exact,
    show 2*f.c.db < f.c.ω * 0.272 by xpay f.c.y.pos []]

theorem aft : ¬ Fuzzy x f.c.bedTop :=
  fun a => f.headland_not_bed ((Fuzzy.of_le h.far).trans a)
end Bay

theorem bay_offing : Bay f f.offing := by
  unfold Bay
  rw [sub_self]
  exact .zero

theorem bay_range : bay f ⊆ Wake.range f :=
  fun _ h => Bay.anc h

variable {f}

namespace Draft.Setup
variable {d : Draft b f} (s : d.Setup)
include s

theorem bay_cart {x : K4} (h : Bay f (x 2)) : cart f x ∈ bay f := by
  change Bay f (f.c.b.level (f.c.b.pocketChart x))
  rwa [f.anc_level_eq s.valid h.anc]

theorem bay_wide : doorWide b.z.year (bay f) := by
  intro X hx Y hy
  change Bay f (f.c.b.level X) at hx
  exact High.sub_trans (Door.high_level s.valid.regular (High.mono hy
    (by xpay f.c.y.pos [s.site.year_fee]))) hx

variable {X} (h : X ∈ bay f)
include h

theorem doze (t : b.blank.Take (Wave.Artist f)) (fine : t.Fine)
    {i} (hi : i.size ≤ b.blank.cap) (θ) :
    freeze (t.h i) θ =ᶠ[nhdsZ X] t.g i := by
  filter_upwards [disc_mem_nhdsZ _] with Y hy
  apply s.law.quiet t fine i hi
  rw [s.site.dial]
  change b.h.ann.level Y ∈ _
  rw [← s.site.ann]
  exact Bay.inner (s.bay_wide X h hy)

theorem sleep (t : b.blank.Take (Wave.Artist f)) (fine : t.Fine) (θ) :
    freeze (t.h.eval b.blank.cap) θ =ᶠ[nhdsZ X] t.g0 := by
  have k : ∀ᶠ Y in nhdsZ X, ∀ i ∈ MI.cap b.blank.cap, freeze (t.h i) θ Y = t.g i Y :=
    (eventually_all_finset _).mpr fun i hi => s.doze h t fine (MI.mem_cap.mp hi) θ
  filter_upwards [k] with Y hy
  change t.h.eval b.blank.cap (θ, Y) = _
  simp only [Studio.Take.g0, Series.eval, Finset.sum_apply]
  exact Finset.sum_congr rfl hy

section
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [RawTheory]
variable [FourierTheory] [J.WardTool]

theorem flow_inlet (j) : Price (90*b.u) (d.flow j X -
    EE.Spot.boundary (Raw.vol (d.scene j).g0) (d.scene j).g0 (d.velocity j) X) := by
  have same : d.flow j X = (J.Ward.bare d.scene knob j).eval b.blank.cap X := by
    simp only [flow, current, Series.eval, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => sub_eq_zero.mp ?_
    exact s.hall.valid.law.no_restore (MI.mem_cap.mp hi)
      (fun _ _ le θ => s.doze h _ (s.fine.at_seat _)
        (b.blank.down_domain.mem (MI.mem_cap.mp hi) le) θ)
  rw [same]
  exact ((s.actual.bare knob j).apply X).mono s.tail
end

variable [Pict.Ledger]

omit h in
theorem F_inlet (k) : Raw.PriceOn (bay f) (52*b.u) (d.take k).F := by
  intro Y hy
  have g := s.base.gap (bay_range f hy) k
  rw [(s.base.aft (bay_range f hy) (Bay.aft hy) k).1, zero_sub] at g
  rw [← neg_neg ((d.take k).F Y)]
  exact g.neg

variable [RawTheory]

theorem E_inlet (k θ) : Price (52*b.u) ((d.take k).E (θ, X)) := by
  have w := s.law.valid.blank_window (Pict.sky k) 0 _
    ((bay_range f).trans s.site.entrance) s.bay_wide
  have g := (w.recover (d.take k) rfl rfl (s.base.fine k)
    (s.base.cast.take_symm s.base.inc k)
    (s.base.receipt.warm k) _ (s.F_inlet k)).2
  rw [min_eq_left (mul_le_mul_of_nonneg_right (by norm_num) s.site.unit_pos.le)] at g
  exact g (θ, X) h

theorem bare_inlet [ArcTheory] [Logic.Theory] (k) :
    Price (52*b.u) (Raw.E b.blank.Λ (d.take k).g0 X) := by
  have fine : (d.take k).Fine := s.base.fine k
  rw [← density_local (s.sleep h (d.take k) fine 0)]
  have g := (s.mint.restored fine (s.base.receipt.warm k) 0).apply X
  simpa only [Pi.sub_apply, freeze, sub_sub_cancel] using
    (s.E_inlet h k 0).sub (g.mono (by linarith only [s.cap, s.site.unit_pos]))

end Draft.Setup

/-! ## Averaged reaction -/

section
omit [Request] [Design] [Forecast]

open scoped Classical in
theorem Warmth.shift_hol {ρ : Type} [Finite ρ] {q : ℝ} {g : Studio.Seat Unit ρ → K4 → KC}
    (w : Warmth q g) (i : ρ) (j X) :
    Hol (fun φ => g (J.Ward.shift i j φ) X) (disc q 0) := by
  let z (φ : K) : (ρ → K) × K4 := (j.2 + peg i φ, X)
  refine (w.hol (j.2, X)).comp (f := z) ?_ ?_
  · exact ((Hol.const _).add (Hol.id.linear (peg i))).pair (.const _)
  · intro φ h
    apply high_prod_iff.mpr
    simp only [z, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, sub_self]
    refine ⟨high_pi_iff.mpr fun a => ?_, .zero⟩
    change High q ((Pi.single i φ : ρ → K) a)
    rw [Pi.single_apply]
    split
    · simpa using (show High q (φ-0) from h)
    · exact .zero
end

theorem Warmth.lifts_orbit {q : ℝ} {g : Studio.Seat Unit Index → K4 → KC}
    (w : Warmth q g) (X s φ k) :
    Lifts (fun t => g ((), dial s φ (orbit f k t)) X) :=
  ((lifts_dial (.const s) (.const φ)
    (((LiftsOn.const k).pair .id).post (lift_orbit f))).pair (.const X)).post w.lifts

open Draft in
theorem Warmth.slope_zero [ArcTheory] [IntegrationTheory]
    {q : ℝ} {g : Studio.Seat Unit Index → K4 → KC}
    (w : Warmth q g) {r : Rate f} {X s k} (z : Scored r s (fun φ t => g ((), dial s φ (orbit f k t)) X))
    (won : f.Won) :
    (∫ᶻ t, slope knob g (wagon s (orbit f k t)) X ∂unitZ) = 0 := by
  have h := hasDifZ_integralZ_finite_hol (μ := unitZ)
    (fun t _ => w.shift_hol knob (wagon s (orbit f k t)) X)
    (fun φ _ => by
      simp only [wagon, shift_knob, zero_add]
      exact (w.lifts_orbit ..).mono (Set.subset_univ _))
    (.disc ..) 1
  have e (φ) := z.mode φ CartInt.zero
  simp only [Rate.charge_zero _ _ won, mul_zero, KC.phase_zero, one_smul,
    fourierCoeffZ_zero_index] at e
  rw [show (fun t => slope knob g (wagon s (orbit f k t)) X) = _ from
      funext fun t => (w.slope_has knob _ _).difZ.symm, ← h.difZ]
  simp only [wagon, shift_knob, zero_add, e]
  simp

namespace Draft

abbrev mark (d : Draft b f) (i : Wave.RowID b f) (j) :=
  J.Ward.act (d.scene j) i

namespace Setup
variable {d : Draft b f} (s : d.Setup) {i : Wave.RowID b f}
include s
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [RawTheory]
variable [FourierTheory] [J.WardTool]

theorem mark_width (hi : i.size ≤ b.blank.cap) : Warmth b.blank.w (d.mark i) :=
  (s.hall.valid.law.wide hi).act ()

theorem reaction_eq (j X) :
    d.reaction j X = ∑ a ∈ MI.cap b.blank.cap, slope knob (d.mark a) j X := by
  unfold reaction J.Ward.actDot J.Ward.dot
  simp only [Series.eval, Finset.sum_apply]
  exact (HasDifZ.sum (fun a ha => (s.mark_width (MI.mem_cap.mp ha)).slope_has knob j X)).difZ

theorem mark_price (hi : i.size ≤ b.blank.cap) (nz : b.blank.count b.blank.wave i ≠ 0) :
    Price (2*bonus f) (slope knob (d.mark i)) :=
  ((s.mark_width hi).slope_price (price_pi_iff.mpr fun j =>
    ((s.receipt j hi).act).mono (s.quote_wave nz)) knob).mono
    (by xpay f.c.y.pos [s.w])

variable [HullTheory] [Studio.BonusTheory]

theorem mark_test (hi : i.size ≤ b.blank.cap)
    (ok : d.r.part = none ∨ b.blank.count b.blank.wave i = 0)
    {X} (hx : X ∈ sectors d.r) :
    Fiber d.r (fun _ k => d.mark i ((), k) X) := by
  rcases ok with h | h
  · exact s.spin.action s.hall (Sector.all _ h) hi _ hx
  · exact (s.hall.valid.tape_act_quiet
      (s.spin.local_sound s.hall (Sector.wide _ s.valid) (Sector.sub _))
      (s.spin.script s.hall) hi h).1.2 _ hx

theorem reaction_price [FilterTheory] [TransferTheory]
    {p} (hp : d.r.part = none ∨ p ≤ 2 * bonus f)
    {X} (hx : X ∈ sectors d.r) (s' k) :
    Price p (∫ᶻ t, d.reaction (wagon s' (orbit f k t)) X ∂unitZ) := by
  simp_rw [s.reaction_eq]
  rw [integralZ_sum]
  refine Price.sum fun i hi => ?_
  have le := MI.mem_cap.mp hi
  by_cases ok : d.r.part = none ∨ b.blank.count b.blank.wave i = 0
  · rw [(s.mark_width le).slope_zero ((s.mark_test le ok hx).2 s' k) s.won]
    exact .zero
  · obtain ⟨half, wave⟩ := not_or.mp ok
    apply Price.mono _ (hp.resolve_left half)
    rw [← zero_add (2 * bonus f)]
    exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
      (((s.mark_width le).slope_width knob).lifts_orbit X s' 0 k |>.mono (Set.subset_univ _))
      (fun _ _ => s.mark_price le wave _ _)

end Setup
end Draft
end

/-!
# Changing coordinates in current identities

We work on a positive-depth ancestry sector. The transformation for
a current involves a determinant (positive reference volume convention)
and also the pocket unit. We verify both the divergence identity (Piola)
and that the bare boundary term transforms the same way.
-/

section

open ZoomCalc

open Pouch T.Glide
open scoped Matrix

namespace Transfer

variable [Zoom] (b : Ann K)
abbrev Vec := J.Ward.Vec
abbrev VF := J.Ward.VF

/-- Normalization $u^{-2}$. -/
def scale : KC := ((b.pocketUnit : KC)^2)⁻¹

def factor (x : K4) := scale b * volJac b x

def vector (x : K4) (v : Vec) := factor b x • ((matrix b x)⁻¹ *ᵥ v)

def flux (v : VF) (x : K4) := vector b x (v (b.pocketChart x))

theorem matrix_jac : matrix b = EE.Spot.jac KC b.pocketChart := by
  refine funext fun x => Matrix.ext fun i j => ?_
  rw [EE.Spot.jac_apply, Cal.D_zoom]
  rfl

theorem vector_sub (x v w) : vector b x (v-w) = vector b x v - vector b x w := by
  simp only [vector, Matrix.mulVec_sub, smul_sub]

theorem pull (g) : Pouch.pull b g = fun x => scale b • EE.Spot.pull b.pocketChart g x := by
  unfold Pouch.pull cov
  rw [matrix_jac]
  rfl

theorem pairing_trace (m n : KM) : EE.pair m n = (m*nᵀ).trace := by
  simp only [EE.pair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- An admissible crossing for a current. -/
structure Crossing (x : K4) : Prop where
  sound : Pouch.Sound b x
  hol : HolAt b.pocketChart x
  mat : HolAt (Pouch.matrix b) x
  inv : HolAt (fun y => (Pouch.matrix b y)⁻¹) x
  vol : HolAt (volJac b) x
  unit : (b.pocketUnit : KC) ≠ 0

variable {b}

namespace Crossing

variable {x : K4} (h : Crossing b x)
include h

theorem chart : EE.Spot.IsChartAt b.pocketChart x where
  nice := Cal.niceV_zoom.mpr h.hol
  det_ne := by
    intro e
    exact h.sound.det_ne (by rw [matrix_jac, EE.Spot.det_jac, e, map_zero])

theorem pairing (m n : KM) :
    EE.pair (den b x m) (cov b x n) = factor b x * EE.pair m n := by
  have i := Matrix.mul_nonsing_inv _ h.sound.det_ne.isUnit
  rw [den, cov, pairing_trace, pairing_trace, Matrix.transpose_smul, mul_smul_comm,
    smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  apply congrArg ((factor b x) * ·)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [mul_assoc, i, mul_one]
  rw [← mul_assoc (_ᵀ), ← Matrix.transpose_mul, i, Matrix.transpose_one, one_mul]

variable [Cal.ZoomTheory]

omit h in
private theorem boundary_rescale {g v : MF} (m : EE.Spot.IsMetricAt g x) (k : Cal.niceM v x)
    {a : KC} (ha : a ≠ 0) (μ) :
    EE.Spot.boundary μ (fun y => a • g y) (fun y => a • v y) x =
      a⁻¹ • EE.Spot.boundary μ g v x := by
  let := invertibleOfNonzero ha
  unfold EE.Spot.boundary
  rw [EE.Spot.dm_const_smul a m.nice, EE.Spot.dm_const_smul a k,
    Matrix.inv_smul _ a m.det_ne.isUnit, invOf_eq_inv]
  simpa only [one_mul, mul_one] using
    EE.boundary_rescale (mul_inv_cancel₀ ha) 1 1 (μ x) (g x)⁻¹
      (EE.Spot.dm g x) (v x) (EE.Spot.dm v x)

theorem boundary [EE.Theory] {g v : MF} (m : EE.Spot.IsMetricAt g (b.pocketChart x))
    (neg : (g (b.pocketChart x)).det.re < 0)
    (k : EE.Spot.IsSymmAt v (b.pocketChart x)) :
    EE.Spot.boundary (Raw.vol (Pouch.pull b g)) (Pouch.pull b g) (Pouch.pull b v) x =
      flux b (EE.Spot.boundary (Raw.vol g) g v) x := by
  have sc : scale b ≠ 0 := inv_ne_zero (pow_ne_zero _ h.unit)
  let μ := Raw.vol (Pouch.pull b g)
  have e := h.chart.boundary_pull m k (Raw.vol g) (ν := μ) _ (h.sound.pull_vol neg)
  rw [← matrix_jac] at e
  have k' := congrArg ((matrix b x)⁻¹ *ᵥ ·) e
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h.sound.det_ne.isUnit,
    Matrix.one_mulVec, Matrix.mulVec_smul] at k'
  change EE.Spot.boundary μ _ _ _ = _
  rw [Transfer.pull, Transfer.pull,
    boundary_rescale (m.pull h.chart) (EE.Spot.nice_pull h.chart.nice k.nice) sc μ,
    k', smul_smul]
  have a : (scale b)⁻¹ * (((b.pocketUnit:KC)^4)⁻¹ * volJac b x) = factor b x := by
    unfold factor scale
    field_simp [h.unit]
  rw [a]; rfl

open Cal

private theorem niceF : nice (factor b) x :=
  (nice_const _).mul h.vol

variable [ArcTheory]

omit [ZoomTheory] in
private theorem dvol (i) :
    D i (volJac b) x =
      volJac b x * ((matrix b x)⁻¹ * EE.Spot.dm (matrix b) x i).trace := by
  let J := matrix b
  let I := (J x)⁻¹
  let v : K4 := Pi.single i (1:K)
  have g := h.mat.hasDifZ v
  have e : EE.Spot.dm (matrix b) x i = difZ (matrix b) x v :=
    Matrix.ext fun j k => ((g.apply j).apply k).difZ
  have d := g.detM' (Matrix.mul_nonsing_inv _ h.sound.det_ne.isUnit)
  have k := h.vol.hasDifZ v
  have sq (y) : volJac b y * volJac b y = (matrix b y).det * (matrix b y).det := by
    rw [show (matrix b y).det = _ from (KC.c_det _).symm]
    simp only [volJac, ← KC.ofK_mul, abs_mul_abs_self]
  have r := (k.mul k).difZ
  simp_rw [sq] at r
  rw [(d.mul d).difZ] at r
  rw [e, D_zoom]
  apply mul_left_cancel₀ (mul_ne_zero (show (2:KC) ≠ 0 by norm_num) h.sound.volJac_ne)
  linear_combination -r - 2*(I * difZ J x v).trace * (sq x)

private theorem dfactor (i) :
    D i (factor b) x =
      factor b x * ((matrix b x)⁻¹ * EE.Spot.dm (matrix b) x i).trace := by
  unfold factor
  rw [D_mul (nice_const _) h.vol, D_const, zero_mul, zero_add, h.dvol, mul_assoc]

/-- Divergence-free cofactor. -/
private theorem cofactor (j) :
    ∑ i, D i (fun y => factor b y * (matrix b y)⁻¹ i j) x = 0 := by
  let I := (matrix b x)⁻¹
  let d := EE.Spot.dm (matrix b) x
  have sym (i l k) : d i k l = d l k i := by
    unfold d
    rw [matrix_jac]
    exact EE.Spot.dm_jac_symm KC h.chart.nice ..
  have trace : ∑ i, (I * d i).trace * I i j = ∑ i, (I * d i * I) i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [sym]
  calc
    _ = ∑ i, factor b x * ((I * d i).trace * I i j - (I * d i * I) i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have dm := EE.Spot.dm_inv (niceM_zoom.mpr h.mat) h.sound.det_ne i
      rw [D_mul h.niceF (niceM_zoom.mpr h.inv i j), h.dfactor,
        show D i (fun y => (matrix b y)⁻¹ i j) x = - (I * d i * I) i j from
          congrArg (fun m : KM => m i j) dm]
      rw [mul_assoc, mul_neg, mul_sub, sub_eq_add_neg]
    _ = 0 := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, trace, sub_self, mul_zero]

theorem div {v : VF} (n : HolAt v (b.pocketChart x)) :
    EE.Spot.div (flux b v) x = factor b x * EE.Spot.div v (b.pocketChart x) := by
  let C (i j) (y) := factor b y * (matrix b y)⁻¹ i j
  have c (i j) : nice (C i j) x := h.niceF.mul (niceM_zoom.mpr h.inv i j)
  let V (j) (y) := v (b.pocketChart y) j
  have k (j) : nice (V j) x := niceV_zoom.mpr (n.comp h.hol) j
  have expand (i) : (fun y => flux b v y i) = fun y => ∑ j, C i j y * V j y := by
    ext y : 1
    simp only [C, V, flux, vector, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc]
  have eq (i) : D i (fun y => ∑ j, C i j y * V j y) x =
      ∑ j, (D i (C i j) x * V j x + C i j x * D i (V j) x) := by
    rw [D_sum (fun j => (c i j).mul (k j))]
    exact Finset.sum_congr rfl fun j _ => D_mul (c i j) (k j) i
  change ∑ i, D i (fun y => flux b v y i) x = factor b x * ∑ j,
    D j (fun y => v y j) (b.pocketChart x)
  simp_rw [expand, eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have z : ∑ i, D i (C i j) x = 0 := h.cofactor j
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, z, zero_mul, zero_add]
  unfold C
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  let d (r) := D r (fun y => v y j) (b.pocketChart x)
  let J := matrix b x
  have step (i) : D i (V j) x = ∑ r, J r i * d r := by
    unfold J
    rw [matrix_jac]
    exact EE.Spot.D_comp_jac (niceV_zoom.mpr n j) h.chart.nice i
  calc
    _ = ∑ r, (J * J⁻¹) r j * d r := by
      simp only [step, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_comm _ (J r i)]
    _ = d j := by
      rw [Matrix.mul_nonsing_inv _ h.sound.det_ne.isUnit]
      simp [Matrix.one_apply]
end Crossing

open Wake (Deck)
open Wake.Passage

variable [Request] [Design] [Forecast] (f : Gateway)
variable [PouchTheory] (v : f.c.Valid)
include v

theorem crossing {x : K4} (hx : x ∈ Deck f) : Crossing f.c.b x where
  sound := Pouch.sound v.regular (f.anc_band v hx)
  hol := ((chart f v).hol _ hx).at_disc mem_disc_self
  mat := ((mat f v).hol _ hx).at_disc mem_disc_self
  inv := ((imat f v).hol _ hx).at_disc mem_disc_self
  vol := ((vol f v).hol _ hx).at_disc mem_disc_self
  unit := by simpa using v.regular.pocketUnit_pos.ne'

theorem scale_price : Price (-(2*toll f)) (scale f.c.b) := by
  unfold scale
  zprice [(unit f v).inv]

theorem factor_price {x : K4} (hx : x ∈ Deck f) :
    Price (-(3*toll f)) (factor f.c.b x) := by
  unfold factor
  zprice [scale_price f v, (vol f v).price hx]

theorem vector_price {x : K4} (hx : x ∈ Deck f) {p : ℝ} {w} (hw : Price p w) :
    Price (p-Wake.mist f) (vector f.c.b x w) := by
  exact ((factor_price f v hx).smul (((imat f v).price hx).mulVec hw)).mono
    (by linarith only [positive f, fog f])

/-! ### Translating a crossing -/

omit v in
def lap : K4 := Pi.single 3 f.lap

omit [Request] [Design] [Forecast] [PouchTheory] v in
def slide (z : K) : K4 := Pi.single 1 z

omit v in
def axis (z : K) : Rotate.Iso := .az 0 (z*f.c.b.pocketUnit/3)

section
omit [PouchTheory]

theorem lap_cart {x} (hx : x ∈ Deck f) : cart f (x + lap f) = cart f x := by
  have hi := f.anc_band v hx
  have g : (x+lap f) 2 ∈ f.anc := by simpa [lap] using hx
  refine (v.regular.chart_eq (q := f.c.b.pocket (x+lap f)) (f.anc_band v g)
    (r := f.c.b.pocket x) hi).mpr ⟨?_, ?_, ?_, ?_⟩
  · simp [Ann.pocket, lap]
  · simp [Ann.pocket, lap, Turn]
  · simp [Ann.pocket, lap]
  · simp [Ann.pocket, lap, Gateway.lap, Turn, add_div, v.regular.a.pos.ne', K.pi_pos.ne']

theorem slide_cart {x} (hx : x ∈ Deck f) (z) :
    cart f (x + slide z) = (axis f z).pos (cart f x) := by
  have e : f.c.b.pocket (x + slide z) =
      T.Glide.slide 0 (z*f.c.b.pocketUnit/3) (f.c.b.pocket x) := by
    funext i
    fin_cases i <;> simp [Ann.pocket, slide, T.Glide.slide]
    ring
  change f.c.b.chart (f.c.b.pocket _) = (axis f z).pos (f.c.b.chart (f.c.b.pocket x))
  rw [e, v.regular.chart_slide (q := f.c.b.pocket x) (f.anc_band v hx),
    axis, Rotate.Iso.pos_az]
  funext i
  fin_cases i <;> rfl

end

variable [ArcTheory]

theorem shift_jac {d i} (k : ∀ y ∈ Deck f, cart f (y+d) = Rotate.Iso.pos i (cart f y))
    {x} (hx : x ∈ Deck f) :
    T.Glide.jac (cart f) (x+d) = i.m * T.Glide.jac (cart f) x := by
  refine Matrix.ext fun r j => ?_
  have g (t) : HasDifZ (fun y => i.m r t * cart f y t) x (Pi.single j 1)
      (i.m r t * T.Glide.jac (cart f) x t j) :=
    (((crossing f v hx).hol.apply t).hasDifZ _).const_smul _
  have p : HasDifZ (fun y => i.pos (cart f y) r) x (Pi.single j 1)
      ((i.m * T.Glide.jac (cart f) x) r j) := by
    simpa only [add_zero] using!
      (HasDifZ.sum (s := Finset.univ) (fun t _ => g t)).add (.const (i.a r))
  have q : HasDifZ (fun y => cart f (y+d) r) x (Pi.single j 1)
      ((i.m * T.Glide.jac (cart f) x) r j) :=
    p.congr ((disc_mem_nhdsZ _).mono fun y hy =>
      congrFun (k y (f.anc_wide hx le_rfl hy)).symm r)
  exact (q.congr_line (.of_forall fun t => by rw [add_right_comm])).difZ

variable {x} (hx : x ∈ Deck f)
include hx

theorem lap_jac : T.Glide.jac (cart f) (x + lap f) = T.Glide.jac (cart f) x := by
  rw [shift_jac f v (i := .ident) (fun _ k => by simp [lap_cart f v k]) hx]
  simp

theorem lap_pull (g) :
    Pouch.pull f.c.b g (x+lap f) = Pouch.pull f.c.b g x := by
  unfold Pouch.pull cov matrix
  rw [show f.c.b.pocketChart = cart f from rfl, lap_cart f v hx, lap_jac f v hx]

theorem lap_flux (g) :
    flux f.c.b g (x+lap f) = flux f.c.b g x := by
  unfold flux vector factor volJac matrix
  rw [show f.c.b.pocketChart = cart f from rfl, lap_cart f v hx, lap_jac f v hx]

theorem slide_pull (g z) :
    Pouch.pull f.c.b g (x+slide z) = Pouch.pull f.c.b ((axis f z).pull g) x := by
  have q : matrix f.c.b (x+slide z) = (axis f z).mc * matrix f.c.b x := by
    change KC.cmat (T.Glide.jac (cart f) _) = _
    rw [shift_jac f v (fun _ k => slide_cart f v k z) hx, KC.cmat_mul]
    rfl
  unfold Pouch.pull cov Rotate.Iso.pull Rotate.Iso.unmat
  rw [show f.c.b.pocketChart = cart f from rfl, slide_cart f v hx, q, Matrix.transpose_mul]
  simp only [mul_assoc]

end Transfer

/-! ## Transport of pitches

The Ward-law raw integrands (locations, passive variables) will satisfy
a joint-width condition and a pair of one-dimensional pitch conditions.
These are propagated through arithmetic and derivatives.
-/

open Wake

variable [Request] [Design] [Forecast] [Zoom]
abbrev Screen := K × K × Spot

variable (f : Gateway)
abbrev Stage : Set Screen := {z | z.2.2 ∈ Belt f}

theorem stage_disc {z} (hz : z ∈ Stage f) : disc (width f) z ⊆ Stage f :=
  fun _ h => f.anc_wide hz (by xpay f.c.y.pos []) (High.snd h |>.snd |>.snd |>.snd)

/-- Which pitch. -/
inductive Channel
| ctrl
| slow

def pitch : Channel → Pitch
  | .ctrl => ctrlPitch
  | .slow => slowPitch f

def path (z : Screen) (t : K) : Channel → Screen
  | .ctrl => (z.1, z.2.1+t, z.2.2)
  | .slow => (z.1, z.2.1, z.2.2 + slow t)

omit [Request] [Design] [Forecast] in
@[simp] theorem path_zero (z : Screen) (i) : path z 0 i = z := by
  cases i
  · simp [path]
  · rw [path, slow_one, zero_smul, add_zero]

omit [Request] [Design] [Forecast] in
@[simp] theorem path_map (z : Screen) (t i) : (path z t i).2.2.2.2 = z.2.2.2.2 := by
  cases i <;> simp [path, slow]

theorem path_stage {z} (hz : z ∈ Stage f) (t i) : path z t i ∈ Stage f := by
  change (path z t i).2.2.2.2 2 ∈ f.anc
  rwa [path_map]

structure Ripple {A R : Type} [Reps A R] [Arcs A] (g : Screen → A) : Prop where
  wide : Adapted (width f) (Stage f) g
  tuned {z} : z ∈ Stage f → ∀ i, OnPitch (pitch f i) (fun t => g (path z t i))

variable {f}

namespace Ripple
variable {g h : Screen → KC}

theorem const (x : KC) : Ripple f (fun _ => x) :=
  ⟨.const _, fun _ _ => .const _⟩

theorem mul (a : Ripple f g) (b : Ripple f h) : Ripple f (fun z => g z * h z) :=
  ⟨a.wide.mul b.wide, fun z i => (a.tuned z i).mul (b.tuned z i)⟩

theorem add (a : Ripple f g) (b : Ripple f h) : Ripple f (fun z => g z + h z) :=
  ⟨a.wide.add b.wide, fun z i => (a.tuned z i).add (b.tuned z i)⟩

theorem neg (a : Ripple f g) : Ripple f (fun z => -g z) := by
  simpa using (const (-1)).mul a

theorem sub (a : Ripple f g) (b : Ripple f h) : Ripple f (fun z => g z - h z) := by
  simp only [sub_eq_add_neg]
  exact a.add b.neg

theorem sum {ι : Type} {h : Screen → ι → KC} (s : Finset ι)
    (a : ∀ i, Ripple f (fun z => h z i)) :
    Ripple f (fun z => ∑ i ∈ s, h z i) :=
  ⟨.sum (fun i _ => (a i).wide), fun z i => .sum _ (fun j _ => (a j).tuned z i)⟩

variable {G : Screen → KM}

theorem matrix (a : ∀ i j, Ripple f (fun z => G z i j)) : Ripple f G :=
  ⟨.matrix (fun i j => (a i j).wide), fun z k => pitch_matrix.mpr fun i j => (a i j).tuned z k⟩

theorem entry (a : Ripple f G) (i j) : Ripple f (fun z => G z i j) :=
  ⟨a.wide.entry i j, fun z k => pitch_matrix.mp (a.tuned z k) i j⟩

section
variable {A R : Type} [Reps A R] [Arcs A] {g : Screen → A}

theorem spot (a : Ripple f g) (s τ) :
    Adapted (width f) (Belt f) (fun z => g (s, τ, z)) where
  lifts := a.wide.lifts.comp ((LiftsOn.const _).pair ((LiftsOn.const _).pair .id)) (fun _ h => h)
  hol z hz := (a.wide.hol (s, τ, z) hz).comp
    ((Hol.const _).pair ((Hol.const _).pair .id)) (fun _ h => by
      simp only [disc, Set.mem_ofPred_eq, high_prod_iff, Prod.fst_sub, Prod.snd_sub, sub_self] at h ⊢
      exact ⟨.zero, .zero, h⟩)

end

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem dif (a : Ripple f g) (v : Screen) : Ripple f (fun z => difZ g z v) := by
  constructor
  · have l := a.wide.lifts.difZ_local (fun z hz => ⟨stage_disc f hz, a.wide.hol z hz⟩)
    have idlift : LiftsOn (fun z => (z, v)) (Stage f) := LiftsOn.id.pair (.const v)
    have u := l.comp idlift (fun _ hz => ⟨hz, trivial⟩)
    refine ⟨u, fun z hz => ?_⟩
    exact (a.wide.hol z hz).hol_difZ_const (.disc ..) v
  · intro z hz i
    have e (x : Screen) t : path (z+x) t i = path z t i + x := by
      cases i
      · exact Prod.ext rfl (Prod.ext (add_right_comm ..) rfl)
      · exact Prod.ext rfl (Prod.ext rfl (add_right_comm ..))
    have d (t) : HasDifZ (fun y => g (path y t i)) z v (difZ g (path z t i) v) :=
      (((a.wide.hol _ (path_stage f hz t i)).at_disc mem_disc_self).hasDifZ v).congr_line
        (.of_forall fun _ => by rw [e])
    simp_rw [← fun t => (d t).difZ]
    refine OnPitch.dif (fun t _ => by rw [(d t).difZ]; exact d t) ?_
    filter_upwards [limZ_line z v (width f + 1)] with t ht
    exact a.tuned (stage_disc f hz (ht.high (by linarith only))) i

end Ripple

def frameKey (z : Screen) : DialKey :=
  dial z.1 0 (here z.2.1 z.2.2)

omit [Request] [Design] [Forecast] in
theorem key_rate : ShiftRate 0 Set.univ frameKey := by
  have h := ShiftRate.id (A := Screen) (U := Set.univ) le_rfl
  apply ShiftRate.pi
  rintro (i | i | i)
  · exact h.snd.snd.snd.fst.apply i
  · fin_cases i
    · exact h.snd.snd.fst
    · exact h.snd.fst
  · fin_cases i
    · exact h.fst
    · exact .const 0

def direction : Channel → DialKey
  | .ctrl => dial 0 0 (ctrlKey 1)
  | .slow => dial 0 0 (slowKey 1)

omit [Request] [Design] [Forecast] in
theorem key_path (z t i) :
    frameKey (path z t i) = frameKey z + t • direction i := by
  cases i
  · rw [direction, frameKey, frameKey, dial_step, show here z.2.1 z.2.2 =
      Wave.pack z.2.1 z.2.2.1 z.2.2.2.1 from rfl, pack_ctrl]
    rfl
  · rw [direction, frameKey, frameKey, dial_step, show here z.2.1 z.2.2 =
      Wave.pack z.2.1 z.2.2.1 z.2.2.2.1 from rfl, pack_slow]
    simp only [path, here, slow, Prod.fst_add, Prod.snd_add, add_zero]
    rfl

open Wake.Passage
abbrev coords (z : Screen) := z.2.2.2.2
theorem coords_rate : ShiftRate 0 (Stage f) coords :=
  (ShiftRate.id le_rfl).snd.snd.snd.snd

section
variable {A R : Type} [Reps A R] [Arcs A] [ArcTheory]

theorem ripple_deck {g : K4 → A} (a : Adapted (width f) (Deck f) g) :
    Ripple f (fun z => g (coords z)) where
  wide := by
    simpa only [zero_add] using a.comp_shift coords_rate (fun _ h => h)
      (by xpay f.c.y.pos [])
  tuned := by
    intro z _ i
    simp only [coords, path_map]
    exact .const _

variable [PouchTheory] (v : f.c.Valid)
    {g : Studio.Seat Unit Index → K4 → A} (h : Warmth (entry f) g)
include v h

theorem cart_wide :
    Adapted (width f) (Stage f)
      (fun z => g ((), frameKey z) (cart f (coords z))) := by
  have r := ((key_rate.restrict (Set.subset_univ (Stage f))).mono (positive f).le).pair
    (scene f v coords_rate (fun _ h => h))
  have a : Adapted (entry f) Set.univ (fun z : DialKey × K4 => g ((), z.1) z.2) :=
    ⟨h.lifts, fun z _ => h.hol z⟩
  exact (a.comp_shift r (Set.mapsTo_univ ..) (start f)).mono (slack f)

theorem cart_ripple (p : ∀ i, Plays (pitch f i) (direction i) (Wake.range f) g) :
    Ripple f (fun z => g ((), frameKey z) (cart f (coords z))) where
  wide := cart_wide v h
  tuned := by
    intro z hz i
    simp only [coords, path_map, key_path]
    exact p i _ _ (f.anc_pocket v hz)
end

namespace Ripple

variable {G H : Screen → KM}

theorem mat_mul (a : Ripple f G) (b : Ripple f H) :
    Ripple f (fun z => G z * H z) :=
  .matrix fun i j => .sum Finset.univ fun k => (a.entry i k).mul (b.entry k j)

theorem smul {g} (a : Ripple f G) (b : Ripple f (A := KC) g) :
    Ripple f (fun z => g z • G z) :=
  .matrix fun _ _ => b.mul (a.entry _ _)

theorem transpose (a : Ripple f G) : Ripple f (fun z => (G z)ᵀ) :=
  .matrix fun _ _ => a.entry _ _

theorem pair (a : Ripple f G) (b : Ripple f H) :
    Ripple f (fun z => EE.pair (G z) (H z)) :=
  .sum _ fun _ => .sum _ fun _ => (a.entry _ _).mul (b.entry _ _)

variable [ArcTheory] [PouchTheory] (v : f.c.Valid)
include v

theorem cov (a : Ripple f G) :
    Ripple f (fun z => Pouch.cov f.c.b (coords z) (G z)) :=
  let m := ripple_deck ((mat f v).toAdapted.mono (lag f))
  ((m.transpose.mat_mul a).mat_mul m).smul (.const _)

theorem den (a : Ripple f G) :
    Ripple f (fun z => Pouch.den f.c.b (coords z) (G z)) :=
  let m := ripple_deck ((imat f v).toAdapted.mono (lag f))
  ((m.mat_mul a).mat_mul m.transpose).smul
    (ripple_deck ((vol f v).toAdapted.mono (lag f)))

open Transfer

theorem factor : Ripple f (fun z => Transfer.factor f.c.b (coords z)) :=
  (const _).mul (ripple_deck ((vol f v).toAdapted.mono (lag f)))

theorem vector {g : Screen → Vec} (a : Ripple f g) (j) :
    Ripple f (fun z => Transfer.vector f.c.b (coords z) (g z) j) := by
  have k (l) : Ripple f (fun z => g z l) := by
    refine ⟨a.wide.apply l, fun z i => ?_⟩
    have h := a.tuned z i
    exact ⟨h.hol.apply l, fun t e => congrFun (h.eq t e) l⟩
  have m := ripple_deck ((imat f v).toAdapted.mono (lag f))
  exact (factor v).mul (.sum Finset.univ fun l => (m.entry j l).mul (k l))

end Ripple

structure Cooling (f : Gateway) (g : K → K → K → KC) : Prop where
  lifts : Lifts (fun z : K × K × K => g z.1 z.2.1 z.2.2)
  ctrl (s τ w) : Hol (fun x => g s x w) (disc 0 τ)
  slow (s τ w) : Hol (g s τ) (disc f.c.η w)
  period (s τ w) {v} : Turn v → g s τ (w + v) = g s τ w

namespace Cooling
variable {g h : K → K → K → KC}

theorem add (a : Cooling f g) (b : Cooling f h) :
    Cooling f (fun s τ w => g s τ w + h s τ w) where
  lifts := a.lifts.add b.lifts
  ctrl _ _ _ := (a.ctrl _ _ _).add (b.ctrl _ _ _)
  slow _ _ _ := (a.slow _ _ _).add (b.slow _ _ _)
  period _ _ _ _ e := by rw [a.period _ _ _ e, b.period _ _ _ e]

theorem re (a : Cooling f g) : Cool f (fun s τ w => (g s τ w).re) where
  lifts := a.lifts.re
  ctrl _ _ _ := (a.ctrl _ _ _).linear KC.reₗ
  slow _ _ _ := (a.slow _ _ _).linear KC.reₗ
  period _ _ _ _ e := by rw [a.period _ _ _ e]

end Cooling

namespace Ripple
variable {g : Screen → KC} (a : Ripple f g)
include a

theorem ctrl {z} (hz : z ∈ Belt f) (s τ) :
    Hol (fun t => g (s, t, z)) (disc 0 τ) := by
  have h : Hol (fun t => g (s, τ+t, z)) (disc 0 0) :=
    (a.tuned (z := (s, τ, z)) hz .ctrl).hol
  have k := h.comp (U := disc 0 τ) (Hol.id.sub (.const τ)) (fun _ e => by simpa [disc])
  simpa using k

theorem pitch_slow {z} (hz : z ∈ Belt f) (s τ) :
    OnPitch (slowPitch f) (fun t => g (s, τ, z+slow t)) :=
  a.tuned (z := (s, τ, z)) hz .slow

theorem period {z} (hz : z ∈ Belt f) (s τ) {v} (t : Turn v) :
    g (s, τ, z+slow v) = g (s, τ, z) := by
  simpa only [slow_one (v := 0), zero_smul, add_zero] using (a.pitch_slow hz s τ).eq v t

variable [IntegrationTheory] [GenericTheory]

theorem mean {x} (hx : x ∈ f.anc) :
    Cooling f (fun s τ => f.mean (fun z => g (s, τ, z)) x) where
  lifts := f.lift_mean
    (a.wide.lifts.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd))
      (fun _ h => Gateway.slice_subset hx h.2))
    (.const x) LiftsOn.id.snd.snd
  ctrl s τ w := f.mean_hol
    (fun t _ => (a.spot s t).lifts.mono (Gateway.slice_subset hx))
    (fun z h => a.ctrl (Gateway.slice_subset hx h) s τ) w
  slow s τ w := f.mean_hol_w ((a.spot s τ).lifts.mono (Gateway.slice_subset hx))
    (fun z h => (a.pitch_slow (Gateway.slice_subset hx h) s τ).hol) w
  period s τ w _ e := by
    rw [f.mean_shift]
    exact f.mean_congr (fun z h => a.period (Gateway.slice_subset hx h) _ _ e) _

theorem area {x y : K} (h : Set.uIcc x y ⊆ f.anc) :
    Cooling f (fun s τ => f.area x y (fun z => g (s, τ, z))) where
  lifts := f.lift_area
    (a.wide.lifts.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd))
      (fun _ q => h q.2)) LiftsOn.id.snd.snd
  ctrl s τ w := f.area_hol
    (fun t _ => (a.spot s t).lifts.mono (fun _ e => h e))
    (fun _ e => a.ctrl (h e) s τ) w
  slow s τ w := f.area_hol_w ((a.spot s τ).lifts.mono (fun _ e => h e))
    (fun _ e => (a.pitch_slow (h e) s τ).hol) w
  period s τ w _ e := by
    rw [f.area_shift]
    exact f.area_congr (fun _ p => a.period (h p) _ _ e) _
end Ripple

end

/-!
# Pocket fields of an action rotation

We collect the local identities and regularity in pocket variables.
-/

open ZoomCalc

open Pouch Transfer
open T.Glide
open Wake (Deck Belt)

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway} {b : Pict.House}

namespace Draft
variable (d : Draft b f) (s τ : K)

/-- Rotated metric; `metric` at φ=0. -/
def reel (φ : K) (z : Spot) :=
  Pouch.pull f.c.b (d.scene ((), dial s φ (Wake.here τ z))).g0 z.2.2

def V (z : Spot) :=
  Pouch.pull f.c.b (d.velocity (wagon s (Wake.here τ z))) z.2.2

def force (z : Spot) :=
  pullDen f.c.b ((d.take (Wake.here τ z)).F) z.2.2

def labor (z : Spot) :=
  EE.pair (d.force τ z) (d.V s τ z)

def toll (i : Fin 4) (z : Spot) :=
  flux f.c.b (d.flow (wagon s (Wake.here τ z))) z.2.2 i

def cost (z : Spot) :=
  factor f.c.b z.2.2 * d.reaction (wagon s (Wake.here τ z)) (cart f z.2.2)

abbrev bare := B (d.metric τ) (d.V s τ)

end Draft

private def covLin (b : Ann K) (x : K4) : KM →ₗ[KC] KM where
  toFun := cov b x
  map_add' _ _ := by simp only [cov, mul_add, add_mul, smul_add]
  map_smul' c m := by
    dsimp only [cov]
    rw [mul_smul_comm, smul_mul_assoc, smul_comm]; rfl

namespace Draft.Setup

variable {d : Draft b f} (h : d.Setup) (s τ : K)
include h

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [RawTheory]
variable [FourierTheory]

omit [IntegrationTheory] [ArcTheory] [ElemTheory] in
theorem rest (k) : d.scene (wagon s k) = d.take k :=
  h.scene_rest _ _

omit [IntegrationTheory] [ArcTheory] [ElemTheory] in
theorem reel_zero : d.reel s τ 0 = d.metric τ := by
  funext z
  unfold reel
  rw [← wagon, h.rest]
  rfl

theorem speed (z) : HasDifZ (fun φ => d.reel s τ φ z) 0 1 (d.V s τ z) := by
  have a := h.hall.metric_width.slope_has knob (wagon s (Wake.here τ z)) (cart f z.2.2)
  simp only [wagon, shift_knob, zero_add] at a
  exact a.linear ((covLin _ _).restrictScalars K)

omit [IntegrationTheory] [ArcTheory] [ElemTheory] in
theorem reel_scored {z} (hz : depth z ∈ f.fore) :
    Scored d.r s (fun φ => d.reel s τ φ ∘ f.road.scroll z) :=
  (h.scored_metric (h.station hz) s (Wake.here τ z)).linear (covLin _ _)

omit [IntegrationTheory] [ArcTheory] [ElemTheory] in
theorem reel_hums {z} (hz : depth z ∈ f.fore) :
    f.road.Hums f.c.wall (f.c.place z.2.1 z.2.2) (d.reel s τ 0 ∘ f.road.scroll z) := by
  rw [h.reel_zero]
  exact (h.hums_home (f.fore_box h.valid hz) (Wake.here τ z)).linear (covLin _ _)

theorem tangent {z} (hz : depth z ∈ f.fore) :
    f.road.Hums f.c.wall (f.c.place z.2.1 z.2.2) (d.V s τ ∘ f.road.scroll z) ∧
      ∀ ℓ, f.road.Tickets ℓ →
        f.road.chime (d.V s τ ∘ f.road.scroll z) ℓ =
          (KC.I * (d.r.fee s ℓ : KC)) • f.road.chime (d.metric τ ∘ f.road.scroll z) ℓ := by
  rw [← h.reel_zero s]
  exact (h.reel_scored s τ hz).tangent h.won (h.reel_hums s τ hz)
    (fun _ => h.speed s τ _)

theorem reel_hol (z) : Hol (fun φ => d.reel s τ φ z) (disc b.blank.room 0) := by
  let X := cart f z.2.2
  have h' : Hol (fun φ => (d.scene ((), dial s φ (Wake.here τ z))).g0 X)
      (disc b.blank.room 0) := by
    refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => ?_
    have a := h.hall.metric_width
    have kij : Warmth b.blank.room (fun k x => (d.scene k).g0 x i j) :=
      ⟨a.lifts.entry i j, fun z => ((a.hol z).apply i).apply j⟩
    simpa only [wagon, shift_knob, zero_add] using kij.shift_hol knob (wagon s (Wake.here τ z)) X
  exact h'.linear ((covLin _ _).restrictScalars K)

omit [IntegrationTheory] [ArcTheory] [ElemTheory] in
theorem incoming (e : d.r.part = none) {z} (hz : z ∈ Belt f)
    (far : f.headland ≤ depth z) (φ) :
    d.reel s τ φ z = d.metric τ (f.road.scroll z (d.r.step s φ)) := by
  have a := h.incoming_metric e (h.zone hz (.inr e))
    (incoming_of_far f h.valid hz far) s φ (Wake.here τ z)
  exact congrArg (cov f.c.b z.2.2) a

variable [Pict.Ledger] [PouchTheory]

omit [IntegrationTheory] [ArcTheory] [ElemTheory] in
theorem reel_distance {z} (hz : z ∈ Belt f) (e : depth z ∈ f.fore ∨ d.r.part = none)
    (aft : ¬ Fuzzy (depth z) f.c.bedTop) (φ) :
    Price (0.9 * limitPrice f) (d.reel s τ φ z - Wake.ga f b z.2.2) := by
  have g (t) := h.base.g_aft (z := f.road.scroll z t) hz aft τ
  by_cases fore : depth z ∈ f.fore
  · let n := -Wake.ga f b z.2.2
    have ch := chamber h.won (f.c.place z.2.1 z.2.2)
    have sc := (h.reel_scored s τ fore).add (.const h.won n)
    have hu := (h.reel_hums s τ fore).add (.const h.won.keyed n)
    have gp := (hu.price_iff ch le_rfl (0.9 * limitPrice f)).mp (by
      rw [h.reel_zero]; intro t; simpa only [sub_eq_add_neg] using! g t)
    have k := ((sc.hums hu φ).price_iff ch le_rfl (0.9 * limitPrice f)).mpr (fun a ha => by
      rw [sc.chime h.won φ (ch.tickets ha)]
      have wt : Price 0 (d.r.twirl s φ a) := Price.phase _
      simpa only [zero_add] using wt.smul (gp a ha)) 0
    simp only [Function.comp_apply, show f.road.scroll z 0 = z by simp [Road.scroll]] at k
    rwa [sub_eq_add_neg]
  · have far : f.headland ≤ depth z :=
      le_of_not_ge fun a => fore ⟨hz.1, .of_le a⟩
    rw [h.incoming _ _ (e.resolve_left fore) hz far]
    exact g _

theorem V_aft {z} (hz : z ∈ Belt f) (e : depth z ∈ f.fore ∨ d.r.part = none)
    (aft : ¬ Fuzzy (depth z) f.c.bedTop) :
    Price (0.8 * limitPrice f) (d.V s τ z) := by
  have g := ((h.reel_hol s τ z).sub (.const _)).price_difZ_disc
    (fun φ _ => h.reel_distance s τ hz e aft φ) mem_disc_self Price.one
  rw [((h.speed s τ z).sub (.const _)).difZ, sub_zero] at g
  exact g.mono (by xpay f.c.y.pos [h.mint.room, h.site.year_fee])

end Draft.Setup

namespace Draft.Setup
variable {d : Draft b f} (h : d.Setup) (s τ : K)
include h

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [RawTheory]
variable [FourierTheory]
variable [HullTheory] [TransferTheory] [FilterTheory] [PouchTheory]

-- For the rest of this implementation we carry uniform assumptions of
-- theory bundles available in the final assembly here.

set_option linter.unusedSectionVars false

theorem room_entry : b.blank.room ≤ Wake.entry f := by
  xpay f.c.y.pos [h.mint.room, h.site.year_fee]

theorem w_entry : b.blank.w ≤ Wake.entry f := by xpay f.c.y.pos [h.w]

theorem plays (i : Channel) {a} (ha : a.size ≤ b.blank.cap) :
    Plays (pitch f i) (direction i) (Wake.range f) (fun j => (d.scene j).g a) := by
  cases i
  · exact h.film_ctrl ha _
  · apply h.film_slow ha
    intro X hx
    obtain ⟨x, m, e⟩ := f.anc_branch h.valid hx
    exact ⟨x, f.anc_window h.valid m, e⟩

theorem metric_ripple : Ripple f (fun z => d.metric z.2.1 z.2.2) := by
  have g := cart_ripple h.valid (g := fun j => (d.scene j).g0) (h.hall.metric_width.mono h.room_entry)
    (fun i j X hx => by
      simp only [Studio.Take.g0, Series.eval, Finset.sum_apply]
      exact OnPitch.sum _ fun a ha => h.plays i (MI.mem_cap.mp ha) j X hx)
  have r : Ripple f (fun z => d.reel z.1 z.2.1 0 z.2.2) := g.cov h.valid
  simp_rw [h.reel_zero] at r
  exact r

theorem V_ripple : Ripple f (fun z => d.V z.1 z.2.1 z.2.2) :=
  (cart_ripple h.valid (h.hall.gdot_width.mono h.room_entry)
    (fun i => h.hall.pitch_velocity (h.plays i))).cov h.valid

variable [Logic.Theory] [J.WardTool]

theorem toll_ripple (i) : Ripple f (fun z => d.toll z.1 z.2.1 i z.2.2) :=
  (cart_ripple h.valid (h.hall.current_width.mono h.w_entry)
    (fun k => h.hall.pitch_current (h.plays k))).vector h.valid i

theorem force_ripple : Ripple f (fun z => d.force z.2.1 z.2.2) := by
  have r := cart_ripple h.valid (h.hall.F_width.mono h.w_entry)
    (fun k => h.hall.pitch_F (h.plays k))
  simp_rw [show ∀ z : Screen, d.scene ((), frameKey z) =
    d.take (Wake.here z.2.1 z.2.2) from fun _ => h.rest _ _] at r
  exact r.den h.valid

theorem labor_ripple : Ripple f (fun z => d.labor z.1 z.2.1 z.2.2) :=
  h.force_ripple.pair h.V_ripple

theorem cost_lifts : LiftsOn (d.cost s τ) (Belt f) := by
  let r := cart_wide h.valid (g := d.reaction) (h.hall.actdot_width.mono h.w_entry)
  have k : LiftsOn (fun z => (s, τ, z)) (Belt f) :=
    (LiftsOn.const s).pair ((LiftsOn.const τ).pair .id)
  have g := ((Ripple.factor h.valid).wide.lifts.mul r.lifts).comp k (fun _ hz => hz)
  exact g

omit [Request] [Design] [Forecast] [GenericTheory] [IntegrationTheory] [ArcTheory]
  [ElemTheory] [RawTheory] [FourierTheory] [HullTheory] [TransferTheory] [FilterTheory]
  [PouchTheory] [Logic.Theory] [J.WardTool] h in
private theorem cart_slice {A R : Type} [Arcs A] [Reps A R]
    {q} {g : Studio.Seat Unit Index → K4 → A} (a : Warmth q g)
    (j X) : HolAt (g j) X :=
  ⟨q, (a.hol (j.2, X)).comp ((Hol.const _).pair .id)
    (fun _ p => high_prod_iff.mpr ⟨by simp, p⟩)⟩

theorem velocity_geom (j X) : EE.Spot.IsSymmAt (d.velocity j) X where
  nice := Cal.niceM_zoom.mpr (cart_slice h.hall.gdot_width j X)
  eventually_isSymm := .of_forall (h.hall.gdot_symm h.symm j)

theorem V_symm (z) : (d.V s τ z).IsSymm :=
  Wake.cov_symm _ _ (h.hall.gdot_symm h.symm _ _)

variable [Cal.ZoomTheory] [EE.Theory] [Pict.Ledger]

theorem V_price {z} (hz : z ∈ Belt f) :
    Price (-(2*tax f)) (d.V s τ z) :=
  (Wake.Passage.cov_price f h.valid hz (h.velocity_price _ _)).mono
    (by xpay f.c.y.pos [])

theorem labor_eq {z} (hz : z ∈ Belt f) :
    d.labor s τ z =
      factor f.c.b z.2.2 * EE.pair ((d.take (Wake.here τ z)).F (cart f z.2.2))
        (d.velocity (wagon s (Wake.here τ z)) (cart f z.2.2)) :=
  (crossing f h.valid hz).pairing _ _

theorem divergence_toll {z} (hz : z ∈ Belt f) :
    divergence (d.toll s τ) z =
      factor f.c.b z.2.2 * EE.Spot.div (d.flow (wagon s (Wake.here τ z))) (cart f z.2.2) := by
  rw [divergence_eq]
  have g := (crossing f h.valid (x := z.2.2) hz).div
    (v := d.flow (wagon s (Wake.here τ z))) (cart_slice h.hall.current_width _ _)
  exact g

/-- Pocket form of the local Ward identity. -/
theorem balance {p} (earn : d.earn p) (hp : p ≤ 42*b.u)
    {z} (hz : z ∈ Belt f) :
    Price (p + bonus f) (d.cost s τ z - d.labor s τ z - divergence (d.toll s τ) z) := by
  rw [h.divergence_toll _ _ hz, h.labor_eq _ _ hz, cost, ← mul_sub, ← mul_sub]
  exact ((factor_price f h.valid hz).mul (h.ward earn hp _ _ (h.site.chart_range hz))).mono
    (by linarith only [show 3*Wake.Passage.toll f ≤ bonus f by xpay f.c.y.pos []])

theorem negative (k X) : ((d.take k).g0 X).det.re < 0 := by
  simpa only [KC.neg_re, neg_pos] using! (h.base.patch k X).pos

theorem bare_eq {z} (hz : z ∈ Belt f) (i) :
    let j := wagon s (Wake.here τ z)
    let g := (d.scene j).g0
    d.bare s τ i z =
      vector f.c.b z.2.2
        (EE.Spot.boundary (Raw.vol g) g (d.velocity j) (cart f z.2.2)) i := by
  dsimp only
  rw [h.rest]
  have g := (crossing f h.valid (x := z.2.2) hz).boundary
    (g := (d.take (Wake.here τ z)).g0)
    (h.base.metric _ _) (h.negative _ _) (h.velocity_geom (wagon s (Wake.here τ z)) _)
  exact congrFun g i

theorem toll_principal {z} (hz : z ∈ Belt f) (i) :
    Price (bonus f) (d.toll s τ i z - d.bare s τ i z) := by
  rw [h.bare_eq _ _ hz, toll, flux, ← Pi.sub_apply, ← vector_sub]
  exact ((vector_price f h.valid hz (h.flow_bare _ _)).apply i).mono (by xpay f.c.y.pos [])

theorem inlet_toll {z : Spot} (bay : Bay f (depth z)) (i) :
    Price (50*b.u) (d.toll s τ i z - d.bare s τ i z) := by
  rw [h.bare_eq _ _ bay.anc, toll, flux, ← Pi.sub_apply, ← vector_sub]
  exact ((vector_price f h.valid bay.anc (h.flow_inlet (h.bay_cart bay) _)).apply i).mono
    (by linarith only [show Wake.mist f ≤ b.u by xpay f.c.y.pos [h.unit], h.base.unit_pos])

theorem shore_toll (e : d.r.part = none) {z} (hz : depth z = f.foreshore) (i) :
    Price (44*b.u) (d.toll s τ i z) := by
  have k : depth z ∈ f.anc := hz ▸ f.fore_anc f.foreshore_fore
  exact ((vector_price f h.valid k (h.shore_flow e hz _)).apply i).mono
    (by linarith only [show Wake.mist f ≤ b.u by xpay f.c.y.pos [h.unit]])

theorem gate_velocity_zero (e : d.r.part = some .gate)
    {z} (hz : High f.c.ω (depth z - f.foreshore)) : d.V s τ z = 0 := by
  have g := h.gate_velocity (x := z.2.2) e hz (wagon s (Wake.here τ z))
  unfold V Pouch.pull cov
  rw [show d.velocity _ (f.c.b.pocketChart _) = _ from g]
  simp

theorem labor_err {z} (hz : z ∈ Belt f) :
    Price (50*b.u) (d.labor s τ z - EE.pair (d.err τ z) (d.V s τ z)) := by
  have g : Price (52*b.u - Wake.mist f) (d.force τ z - d.err τ z) := by
    unfold force err Wake.r Wake.bill pullDen
    rw [← Wake.den_sub]
    exact Wake.Passage.den_price f h.valid hz ((h.base.gap (h.site.chart_range hz) _).sub_symm)
  simp only [labor, EE.pair, ← Finset.sum_sub_distrib, ← sub_mul, ← Matrix.sub_apply]
  refine Price.sum fun _ _ => Price.sum fun _ _ =>
    ((g.entry _ _).mul ((h.V_price s τ hz).entry _ _)).mono ?_
  linarith only [show Wake.mist f + 2*tax f ≤ b.u by xpay f.c.y.pos [h.unit], h.base.unit_pos]

theorem labor_aft {z} (hz : z ∈ Belt f) (aft : ¬ Fuzzy (depth z) f.c.bedTop) :
    Price (50*b.u) (d.labor s τ z) := by
  have e : d.err τ z = 0 := h.base.r_aft hz aft τ
  simpa [e, EE.pair] using h.labor_err s τ hz

theorem inlet_E {z} (bay : Bay f (depth z)) :
    Price (50*b.u)
      (Raw.E (cosm f.c.b b.blank.Λ) (fun x => d.metric τ (z.1, z.2.1, x)) z.2.2) := by
  let k := Wake.here τ z
  change Price _ (Raw.E _ (Pouch.pull f.c.b (d.take k).g0) _)
  rw [(h.site.sound bay.anc).pull_E _ (g := (d.take k).g0) (h.base.metric k _) (h.negative ..)]
  exact (Wake.Passage.den_price f h.valid bay.anc (h.bare_inlet (h.bay_cart bay) k)).mono
    (by linarith only [show Wake.mist f ≤ b.u by xpay f.c.y.pos [h.unit], h.base.unit_pos])

variable [Studio.BonusTheory]

theorem mean_cost {p} (hp : d.r.part = none ∨ p ≤ bonus f)
    {x} (hx : x ∈ Sector d.r) (w) :
    Price p (f.mean (d.cost s τ) x w) := by
  have l := (h.cost_lifts s τ).mono (Gateway.slice_subset hx.1)
  rw [f.mean_resolve l, ← zero_add p]
  refine price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    (LiftsOn.integralZ_finite ((f.lift_read l w).mono (Set.subset_univ _))) ?_
  intro i _
  let z := f.scan x w (i, 0)
  have step (t) : f.scan x w (i, t) = f.road.scroll z t := by
    simp only [Gateway.scan, z, Road.scroll, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    congr 2
    funext j
    fin_cases j <;> simp
  have cost_eq (t) : d.cost s τ (f.scan x w (i, t)) =
      factor f.c.b z.2.2 *
        d.reaction (wagon s (orbit f (Wake.here τ z) t)) (cart f z.2.2) := by
    rw [step]; rfl
  simp_rw [cost_eq]
  have pull {g : K × K → KC} {a : KC} :
      (∫ᶻ t, a * g t ∂unitZ) = a * (∫ᶻ t, g t ∂unitZ) :=
    (map_integralZ unitZ g (LinearMap.mulLeft K a)).symm
  rw [pull]
  have k : z.2.2 2 ∈ Sector d.r := hx
  have a : d.r.part = none ∨ p + bonus f ≤ 2 * bonus f :=
    hp.imp id (fun g => by linarith only [g])
  exact ((factor_price f h.valid k.1).mul
    (h.reaction_price a (Sector.cart_mem _ h.valid k) s (Wake.here τ z))).mono
      (by linarith only [show 3*Wake.Passage.toll f ≤ bonus f by xpay f.c.y.pos []])

theorem flow_price (j) : Price (-tax f) (d.flow j) := by
  unfold flow current Series.eval
  refine Price.sum fun i hi => ((h.receipt j (MI.mem_cap.mp hi)).B).mono ?_
  rw [h.sweep.cost, J.Ward.quote]
  have w : 1000*b.blank.w ≤ tax f := by xpay f.c.y.pos [h.w]
  split
  · linarith only [w]
  · linarith only [w, h.sweep.calendar.bill_nonneg b.blank.txn i, h.mint.fee_pos]

theorem toll_price (i) {z} (hz : z ∈ Belt f) :
    Price (-(2*tax f)) (d.toll s τ i z) :=
  ((vector_price f h.valid hz ((h.flow_price _).apply _)).apply i).mono
    (by xpay f.c.y.pos [])

theorem tilt_price : Price (10*limitPrice f) f.tilt := by
  obtain ⟨l, k⟩ := h.valid.time
  unfold Gateway.tilt
  have g : Price 0 f.c.b.red := by rw [h.valid.regular.red]; zprice []
  exact ((k.slow_price.mul (Wake.Passage.unit f h.valid).val).mul g).mono
    (by xpay f.c.y.pos [])

theorem lap_ne : f.lap ≠ 0 :=
  (mul_pos h.valid.regular.a.pos (mul_pos (by norm_num) K.pi_pos)).ne'

theorem lap_step (z : Spot) :
    z + f.lap • pdir 3 = (z.1, z.2.1, z.2.2 + lap f) := by
  rcases z with ⟨_, _, _⟩
  simp [pdir, ← Pi.single_smul, lap]

theorem belt_disc {z} (hz : z ∈ Belt f) : disc (Wake.width f) z ⊆ Belt f :=
  fun _ g => f.anc_wide hz (by xpay f.c.y.pos []) (High.snd g |>.snd)

theorem toll_run (i) : Run f (-(2*tax f)) f.anc (d.toll s τ i) where
  lifts := ((h.toll_ripple i).spot s τ).lifts
  wide := ⟨_, fun z hz => ⟨h.belt_disc hz, ((h.toll_ripple i).spot s τ).hol _ hz⟩⟩
  lap z hz := by
    rw [h.lap_step]
    exact congrFun (lap_flux f h.valid (x := z.2.2) hz (d.flow (wagon s (Wake.here τ z)))) i
  bound _ hz := h.toll_price s τ i hz

end Draft.Setup

/-! ## In the incoming region, a compatible variation is a
Lie derivative by a constant axial field. -/

namespace Draft

variable (d : Draft b f) (s τ : K)

def rate : K := 3*d.r.shift s / f.c.b.pocketUnit
def field : Vec := Pi.single 1 (d.rate s : KC)

end Draft

abbrev horizon (g : Spot → KM) (z : Spot) : MF := fun x => g (z.1, z.2.1, x)

namespace Draft.Setup
set_option linter.unusedSectionVars false

variable {d : Draft b f} (h : d.Setup) (s τ : K)
include h

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [RawTheory]
variable [FourierTheory] [HullTheory] [TransferTheory] [FilterTheory] [PouchTheory]
variable [Logic.Theory] [J.WardTool] [Cal.ZoomTheory] [EE.Theory] [Pict.Ledger] [Studio.BonusTheory]

theorem slide_metric (z : Spot) (hz : z ∈ Belt f) (φ) :
    d.metric τ (f.road.scroll z (d.r.step s φ)) =
      horizon (d.metric τ) z (z.2.2 + Transfer.slide (φ.sin * d.rate s)) := by
  let w := d.w.slate.g (d.w.y d.a)
  let u : Sky := Pi.single 1 (d.r.slide (s, φ))
  have A : axis f (φ.sin * d.rate s) = u.turn := by
    simp only [axis, Sky.turn, u, Pi.single_eq_same, Rate.slide, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    congr 1
    unfold rate
    field_simp [h.valid.regular.pocketUnit_pos.ne']
  have key : Wake.here τ (f.road.scroll z (d.r.step s φ)) =
      Pict.key ![z.1, τ] (still u+z.2.1) := by
    have a : still u = u := by funext i; fin_cases i <;> simp [still, u]
    simp only [Wake.here, Wake.pack, Road.scroll, a, d.r.step_eq]
    rw [add_comm u]
    simp [Rate.step, u]
  have e := slide_pull f h.valid (x := z.2.2) hz (w (Wake.here τ z)) (φ.sin * d.rate s)
  change Pouch.pull f.c.b (w _) z.2.2 =
    Pouch.pull f.c.b (w (Wake.here τ z)) _
  rw [key, e, A]
  exact congrArg (fun g => Pouch.pull f.c.b g z.2.2)
    (h.base.receipt.bed.sync.turn ![z.1, τ] u z.2.1)

theorem metric_geom {z} (hz : z ∈ Belt f) :
    EE.Spot.IsMetricAt (horizon (d.metric τ) z) z.2.2 :=
  h.base.pocket_metric (Wake.here τ z) hz

theorem axial (e : d.r.part = none) {z} (bay : Bay f (depth z)) :
    d.V s τ z = d.rate s • EE.Spot.dm (horizon (d.metric τ) z) z.2.2 1 := by
  let g := horizon (d.metric τ) z
  let v : K4 := Pi.single 1 1
  have r : (fun φ => d.reel s τ φ z) =
      (fun φ => g (z.2.2 + φ.sin • (d.rate s • v))) := by
    funext φ
    rw [h.incoming s τ e bay.anc bay.far, h.slide_metric s τ z bay.anc, smul_smul]
    simp only [Transfer.slide, v, ← Pi.single_smul, smul_eq_mul, mul_one]
    rfl
  have k : HasDifZ (fun φ : K => z.2.2 + φ.sin • (d.rate s • v)) 0 1 (d.rate s • v) := by
    simpa using ((HasDifZ.const z.2.2).add ((hasDifZ_sin 0 1).smul (.const (d.rate s • v))))
  have n : HolAt g z.2.2 := Cal.niceM_zoom.mp (h.metric_geom τ bay.anc).nice
  rw [← (h.speed s τ z).difZ, r, (k.comp (g := g) (by simpa)).difZ]
  simp only [K.sin_zero, zero_smul, add_zero, n.difZ_dir_smul]
  congr 1
  exact Matrix.ext fun i j => (((n.hasDifZ v).apply i).apply j).difZ.symm

open Filter

theorem inlet_Lie (e : d.r.part = none) {z} (bay : Bay f (depth z)) :
    horizon (d.V s τ) z =ᶠ[nhdsZ z.2.2]
      EE.Spot.lieCov (fun _ => d.field s) (horizon (d.metric τ) z) := by
  filter_upwards [disc_mem_nhdsZ (f.c.ω * 0.275)] with x hx
  rw [show horizon (d.V s τ) z x = _ from
    h.axial s τ e (z := (z.1, z.2.1, x)) (High.sub_trans (high_pi_iff.mp hx 2) bay)]
  let g := horizon (d.metric τ) z
  change d.rate s • EE.Spot.dm g x 1 = EE.Spot.lieCov _ g x
  refine Matrix.ext fun i j => ?_
  simp [EE.Spot.lieCov, EE.lieCov, EE.Spot.dv, Cal.D_const, field, Pi.single_apply]
  exact Algebra.smul_def _ _

end Draft.Setup

/-! ## Dependence only on the controls -/

namespace Draft.Sound
variable {d : Draft b f} (h : d.Sound)
  {path : Wave.Rail.Path f} {τ τ' : K} (e : d.a τ = path τ') (s : K)
include h e

theorem take_local (z) :
    d.take (Wake.here τ z) = (d.along path).take (Wake.here τ' z) := by
  apply (Studio.Take.mk.injEq ..).mpr
  exact ⟨rfl, Series.ext (fun i => h.stack_local e i z.1 z.2.1), rfl⟩

theorem metric_local : d.metric τ = (d.along path).metric τ' := by
  funext z
  change Pouch.pull _ (d.take (Wake.here τ z)).g0 _ =
    Pouch.pull _ ((d.along path).take (Wake.here τ' z)).g0 _
  rw [h.take_local e]

open J.Ward

theorem shifted_local (z φ) :
    d.scene (shift knob (wagon s (Wake.here τ z)) φ) =
      (d.along path).scene (shift knob (wagon s (Wake.here τ' z)) φ) := by
  simp only [wagon, shift_knob]
  exact h.scene_local e _ _ _ _

theorem V_local : d.V s τ = (d.along path).V s τ' := by
  funext z
  unfold V
  refine congrArg (fun g => Pouch.pull f.c.b g z.2.2) ?_
  funext x
  simp only [velocity, gDot, dot, h.shifted_local e s z]

theorem labor_local : d.labor s τ = (d.along path).labor s τ' := by
  funext z
  rw [labor, labor, h.V_local e, force, force, h.take_local e]

theorem toll_local : d.toll s τ = (d.along path).toll s τ' := by
  funext i z
  unfold toll flow Warp.current
  rw [B_congr (h.shifted_local e s z)]

end Draft.Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp
