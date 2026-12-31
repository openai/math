module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Calls
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Agency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Raid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.KBrokerPay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Crown
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Optical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportContracts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Extra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Linear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.KBrokerWard

/-!
# Studio certification in a single year

We prove `CrewTheory`: usage laws for the chamber's studio.

* `event_result`: gives us through-calculation licenses, booking of
  the initial grammar (the right terminal; here we're building the
  full stack *backward* through the clocks).
* `issues`: paying WKB seeds in the studio.
* `Span` wraps the built stack. Apply for qualitative facts and
  symmetry. Then use matching for isometries and reality.
* `works`: certification even at the full cap for the general
  licenses. `recordable`: sharper qualitative claim for few markers.
* `cellLedger` and `eff_settled`: paying for marker occurrences.
* `frost_result`: footprints in silent use with sparse degrees.

This gives us `Mint` (see `Era`). For other recovery laws on top
of this (and optics), see separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-!
## Preparing events of the studio

Palette and terrain under sky variation. Then: a terminal grammar for
an event, with three variants of qualitative information. The width cup
can be used in one case, an intersection with rigid ground grammar in
another. In the sharp case (for low marker counts), we can use the width
cup intersected with the tape. This way we don't need width constraints
on the tape; we get to compute quantities on this intersection using
constraints from the cup (e.g., using differentiation via finite
differences and limits).
-/

section

open ZoomCalc

variable {σ β ρ : Type}

section

variable [Zoom] [ArcTheory] [Finite ρ]

theorem Mild.stave {π : β × (ρ → K) → Sky} (h : Mild π) (b : β) :
    Stave.Mild (fun v => π (b,v)) := by
  apply Stave.Mild.pi
  intro i
  obtain ⟨a,q,hq,e⟩ := h b i
  rw [funext e]
  apply (Stave.Mild.const a).add
  let L : (ρ → K) →ₗ[K] K :=
    ∑ j ∈ MI.letters ρ, q j • (LinearMap.proj j)
  have eq v : ∑ j ∈ MI.letters ρ, v j * q j = L v := by
    rw [show L = ∑ j ∈ MI.letters ρ, q j • (LinearMap.proj j) from rfl, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [funext eq]
  exact Stave.Mild.id.linear L fun v hv => by
    rw [← eq]
    exact Price.sum fun j _ => (add_zero (0:ℝ)) ▸ (hv.apply j).mul (hq.apply j)

end

namespace Studio.Cabinet

variable [Request] [Design] [Forecast] [Zoom]
variable (b : Cabinet)

theorem cap_pos : 0 < b.y.depth := by eprice []

/-- Width at top ticket. -/
abbrev terminalWidth := b.y.x * c 81

theorem key_ge (l : b.plan.Leaf) (n) : b.terminalWidth ≤ (l.key b.m).w n := by
  rw [Crown.Plan.Leaf.key, b.year_leaf]
  exact le_trans (by eprice [b.y.pos]) (b.y.width_bounds _ n).1

theorem w_pos : 0 < b.meter.w := by
  change 0 < b.y.x * c 190; eprice [b.y.pos]

theorem ow_pos : 0 < b.meter.ow := by
  change 0 < b.y.x * c 191; eprice [b.y.pos]

theorem terminal_le : b.terminalWidth ≤ b.meter.w := by
  change _ ≤ b.y.x * c 190; eprice [b.y.pos]

section
variable [Pen.Press] [Pen.Chief]

theorem room_pos : 0 < b.studio.room := by
  change 0 < b.y.x * c 80; eprice [b.y.pos]

theorem sip_room : b.studio.room + Crown.sip b.y ≤ b.terminalWidth := by
  change b.y.x * c 80 + _ ≤ _; eprice [b.y.pos]

theorem room_terminal : b.studio.room ≤ b.terminalWidth := by
  change b.y.x * c 80 ≤ _; eprice [b.y.pos]

theorem w_fee : 10000 * b.studio.w ≤ b.studio.fee := by
  change 10000 * (b.y.x * c 190) ≤ b.y.x * c 195; eprice [b.y.pos]

end

variable {b}

namespace Stock

variable (h : b.Stock)
include h

theorem charge_pos : 0 < b.toll.charge := by rw [h.charge]; eprice [b.y.pos]

theorem ground_nonneg : 0 ≤ 1000 * b.toll.charge := by have := h.charge_pos; positivity

theorem ground_room [Pen.Press] [Pen.Chief] : 1000 * b.toll.charge ≤ b.studio.room := by
  change _ ≤ b.y.x * c 80; rw [h.charge]; eprice [b.y.pos]

theorem wide_nonneg : 0 ≤ b.toll.wide :=
  mul_nonneg h.valid.fee_nonneg (Nat.cast_nonneg _)

theorem band_le (l : b.plan.Leaf) : l.band b.toll ≤ b.toll.wide :=
  (le_add_of_nonneg_right h.valid.fee_nonneg).trans (l.band_range h.valid).2

end Stock

/-! ## Ground with variation -/

namespace Stock

variable [ArcTheory] [Finite ρ]
variable (h : b.Stock) {π : Seat β ρ → Sky} (hm : Mild π)
include h hm

theorem firm_land : (b.land π).Firm b.m b.toll (b.chem π) :=
  h.firm.pull (fun _ => ()) (Function.curry π) hm.stave fun _ hf => ⟨_,hf,rfl⟩

theorem aura_land : (b.land π).Aura b.toll :=
  h.aura.pull (fun _ => ()) (Function.curry π) hm.stave

theorem clearBed :
    Crown.ClearBed (fun i => b.venue (π i)) (1000 * b.toll.charge) where
  wide i := (hm.stave i).prodLeft.pre h.ground_nonneg (h.venue.wide ())
  good i := h.venue.good ((),π i)

theorem chem_uniform {f} (hf : b.chem π f) (i) :
    UniformZ (1000 * b.toll.charge) (f i) := by
  rcases hf with ⟨_,hA,rfl⟩
  exact (hm.stave i).prodLeft.pre h.ground_nonneg hA.1

theorem air_clear [DSL.ChartTheory] : b.air.Clear π := by
  constructor
  · intro f hf i
    exact (hm.stave i).prodLeft.uniform.lifts.post (h.clear _ hf)
  rintro _ ⟨l,hl,e,m,leg,rfl⟩
  let leaf := b.leaf l hl
  let p := ((b.land π).soil leaf).palette b.toll.wide e
  have q : p.Quality b.toll.charge b.toll.charge b.toll.fee := {
    band := h.wide_nonneg
    nonneg := h.charge_pos.le
    fee := h.charge_pos.le
    cost_nonneg := h.valid.fee_nonneg
    chart := fun i => ((((h.firm_land hm).soil leaf).stave i).wing e).chart
    warp := fun i => ((((h.firm_land hm).soil leaf).stave i).wing e).warp }
  exact (DSL.ChartTheory.vision q).normal_act leg

omit hm [ArcTheory] [Finite ρ] in
theorem chem_one : b.chem π 1 := ⟨1, ⟨.const 1,h.one⟩, rfl⟩

end Stock

variable [Pen.Press] [Pen.Chief]

theorem Stock.specs [ArcTheory] (h : b.Stock) : b.studio.Specs where
  cap_pos := b.cap_pos
  room_nonneg := b.room_pos.le
  w_pos := b.w_pos
  room_le := b.room_terminal.trans b.terminal_le
  fee_bound := b.w_fee
  txn_wave := b.txn_wave
  not_wave := Roster.Slot.not_wave
  flipStamp_twice := b.flipStamp_twice
  flipSlot_twice := Roster.Slot.flip_flip
  flip_wave := b.flipStamp_wave
  flip_txn := b.flipStamp_txn
  cost_flipStamp := b.cost_flipStamp
  stamp_flipSlot := Roster.Slot.flip_stamp
  loom_Λ _ := rfl
  price_Λ := h.price.mono (neg_nonpos.mpr b.w_pos.le)
  conj_Λ := h.real
  venue_background a x := Crown.background_mono (h.venue.good ((),a) x) b.w_pos.le
  venue_real _ _ _ _ := KC.conj_ofK _
  venue_uniform a := (uniform_freeze (h.venue.wide ()) a).mono' h.ground_room
  venue_joint hm i := ((h.clearBed hm).wide i).mono' h.ground_room
  venue_cue := h.entry
  det_cue := h.det
  vol_cue := h.vol

namespace Event

variable [Finite σ] [Finite ρ] {e : b.Event σ β ρ}

theorem Fit.basic [ArcTheory] (g : e.Fit) (h : b.Stock) : e.agency.Basic where
  meter := h.plan_good
  stamps := b.good_stamps σ
  down := g.down
  depth _ hd := g.domain hd
  lambda := h.price
  one := h.chem_one
  firm := h.firm_land g.mild

theorem Fit.cup [ArcTheory] [Crown.CupTheory] (g : e.Fit) (h : b.Stock) :
    ∃ G, e.agency.Cup G b.studio.room b.terminalWidth :=
  (g.basic h).cup (h.aura_land g.mild)
    ((mul_le_mul_of_nonneg_right (by norm_num) h.charge_pos.le).trans h.ground_room) b.sip_room

/-! ## Event tests meet the ground -/

omit [Finite σ] [Finite ρ] in
theorem stamps_wave (l : b.plan.Leaf) (v) (hv : v.Wave) :
    ∃ w ∈ b.studio.wave, (b.stamps σ).pen l v = .inr w := by
  refine ⟨_,⟨b.cell_mem l,?_⟩,rfl⟩
  obtain ⟨s,l,h⟩ := l
  cases s <;> exact hv

theorem Test.chem (g : e.Test) {f} (hf : b.chem e.sky f) : e.P 0 f := by
  cases g with
  | plain h => rw [h]; trivial
  | rigid h hz =>
    rw [h]
    rcases hf with ⟨_,_,rfl⟩
    rw [hz.choose_spec]
    exact fun _ _ => rfl
  | sharp _ h =>
    rcases hf with ⟨k,hk,rfl⟩
    exact h.sound.signal hk.2

theorem Test.wave (g : e.Test) (l : b.plan.Leaf) (v) (hv : v.Wave) :
    e.P (MI.basis (e.agency.stamps.pen l v)) 1 := by
  cases g with
  | plain h => rw [h]; trivial
  | rigid h => rw [h]; exact fun _ _ => rfl
  | sharp _ h =>
    obtain ⟨w,hw,(he : e.agency.stamps.pen l v = _)⟩ := stamps_wave (σ := σ) l v hv
    rw [he]; exact h.wave hw

theorem Fit.zero (g : e.Fit) {d} (hd : d ∈ e.agency.D) :
    e.P d 0 := by
  cases g.test with
  | plain h => rw [h]; trivial
  | rigid h => rw [h]; exact fun _ _ => rfl
  | sharp _ h => exact (h.sound.stable (g.domain hd)).zero

omit [Finite ρ] in
theorem palette_rigid {a} (hz : e.sky = fun _ => a)
    (c : b.plan.tune.Color) (i j) :
    (e.agency.palette c).rule i = (e.agency.palette c).rule j := by
  cases c using b.plan.colorCases with
  | pen l k =>
    change (((b.land e.sky).relax e.relax).palette _ _).rule i =
      (((b.land e.sky).relax e.relax).palette _ _).rule j
    rw [Crown.Terrain.palette_pen, hz]
    rfl
  | guest v => exact Fin.elim0 v

omit [Finite ρ] in
theorem edge (h : b.Stock) (hr : e.relax = false) (c : b.plan.tune.Color)
    (m : DSL.Move) (leg : m.Legal (e.agency.palette c).band) :
    ∃ E ∈ b.studio.air.move, (e.agency.palette c).act m = Track.echo e.sky E := by
  have hp : e.agency.palette = (b.land e.sky).palette b.toll := by
    change ((b.land e.sky).relax e.relax).palette b.toll = _
    rw [hr]; rfl
  rw [hp] at leg ⊢
  cases c using b.plan.colorCases with
  | pen l k =>
    rw [Crown.Terrain.palette_pen] at leg ⊢
    exact ⟨_, ⟨l.cell, b.cell_mem l, k, m, {
      scale := leg.scale
      kernel := { leg.kernel with uniform := leg.kernel.uniform.mono' (h.band_le l) }
    }, rfl⟩, rfl⟩
  | guest v => exact Fin.elim0 v

variable [ArcTheory] [HullTheory] [TapeTheory]

omit [ArcTheory] in
theorem Fit.sleeve (g : e.Fit) (h : b.Stock)
    {G : e.agency.Root} {w : ℝ} (p : e.agency.Porch G w) :
    e.agency.Porch (e.agency.sleeve G e.P) w := by
  cases g.test with
  | plain h =>
    rw [show e.agency.sleeve G e.P = G from funext fun t => funext fun d => funext fun f => by
      rw [Crown.Agency.sleeve,h,and_true]]
    exact p
  | rigid h hz =>
    rw [h]
    exact {
      ground := p.ground.fixed (palette_rigid hz.choose_spec)
      width := fun hd hf => p.width hd hf.1 }
  | sharp hr hd =>
    exact p.sleeve (hd.sound.restrict g.down g.domain) (edge h hr)

theorem Fit.rooted [Crown.CupTheory] (g : e.Fit) (h : b.Stock) : ∃ G, e.Rooted G := by
  obtain ⟨G,p⟩ := g.cup h
  have term := (g.sleeve h p.toPorch).terminal b.terminal_le (fun l => b.key_ge l 0)
  exact ⟨_, {
    booking := {
      terminal := term
      booked := {
        air := fun _ hf => ⟨_, ⟨p.mem _ _ (fun i =>
          (h.chem_uniform g.mild hf i).mono' h.ground_room),g.test.chem hf⟩, rfl⟩
        wave := fun _ _ hw _ => ⟨1, ⟨p.mem _ _ (fun _ => .const 1),
          g.test.wave _ _ hw⟩, rfl⟩ }
      holds := fun _ _ _ _ hf => hf
      guest := fun v => (b.no_visits v).elim
      tone := fun v => (b.no_rings v).elim
      guest_stays := fun v => (b.no_visits v).elim
      tone_stays := fun v => (b.no_rings v).elim
      pair := fun v _ => (b.no_visits v).elim }
    respects := fun _ hf => hf.2
    admits := fun _ hp hu => ⟨p.mem _ _ hu, hp⟩ }⟩

omit [HullTheory] [TapeTheory]

/-! ## Eligibility of beds -/

variable {G : e.agency.Root}

omit [Finite ρ] in
theorem Rooted.header [ElemTheory] (q : e.Rooted G) (h : b.Stock) :
    e.agency.Header G (fun i => b.venue (e.sky i)) := by
  have get {f} (hf : b.A f) :
      e.agency.read G 0 (fun i z => f () (e.sky (i,z.1),z.2)) := by
    rw [Crown.Agency.read,Crown.Agency.ticket_zero]
    exact DSL.GroundGrammar.raise_inert.mp (q.booking.booked.air _ ⟨f,hf,rfl⟩)
  exact {
    ok := fun i j =>
      get (f := fun _ z => b.venue z.1 z.2 i j) ⟨(h.venue.wide ()).entry i j,h.entry i j⟩
    det := get (f := fun _ z => (b.venue z.1 z.2).det⁻¹) ⟨h.venue.det (), h.det⟩
    vol := get (f := fun _ z => Raw.vol (b.venue z.1) z.2) ⟨h.venue.vol (), h.vol⟩
    vac := fun i x => Crown.background_mono (h.venue.good ((),e.sky i) x) b.w_pos.le
    opt := fun i x _ => Crown.background_mono (h.venue.good ((),e.sky i) x)
      (div_nonneg b.ow_pos.le (by norm_num)) }

theorem Rooted.through [ElemTheory] (q : e.Rooted G) (g : e.Fit) (h : b.Stock)
    {r} (s : e.Script r) :
    e.agency.Through G (fun i => (b.play (r i)).bed) where
  header := by
    change e.agency.Header G (fun i => (r i).g 0)
    simp only [s.fine.head,s.sky]; exact q.header h
  ok hd i j :=
    q.admits hd (s.g (g.domain hd) i j)
      (fun k => (s.fine.g_uniform (g.domain hd) k).entry i j)
  bound hd := s.fine.g_bounded (g.domain hd)

omit [ArcTheory]

/-! ## Eligibility of pigments

Before discussing licensing and play, we make the key checks on a
single pen. These do not depend on the leaf numbering or which stand
the cabinet uses.
-/

def pigment (l : Year.Cell) (r : b.studio.Scene σ β ρ) :
    Pen.Pigment b.plan.tune β ρ :=
  fun i _ => b.ink (r i).f l

open Filter

omit [Finite σ] [Finite ρ] in
set_option backward.isDefEq.respectTransparency.types false in
theorem paid {r : b.studio.Scene σ β ρ}
    (h : ∀ j, ∃ p, ∀ i, Price p ((r i).f j)) :
    ∃ p, ∀ l, (pigment l r).Pays b.staff p := by
  have hp : ∀ᶠ p in atBot, ∀ j i, Price p ((r i).f j) :=
    eventually_all.mpr fun j =>
      let ⟨_,h⟩ := h j
      (eventually_le_atBot _).mono fun _ hx i => (h i).mono hx
  obtain ⟨p,hp⟩ := hp.exists
  refine ⟨p, fun l i _ lane k t x => ?_⟩
  rw [pigment,Roster.ink_lane,Roster.field]
  split
  · exact hp _ i _
  · exact Price.zero

variable {r : b.studio.Scene σ β ρ} (s : e.Script r)

include s

omit [Finite ρ] in
theorem field_uniform (l : Year.Cell) (lane : b.staff.Lane) (k t i) :
    UniformZ b.studio.room
      (fun z : Perch ρ => b.field (r (i,z.1)).f l lane k t z.2) := by
  unfold Roster.field
  split
  · exact s.fine.f_uniform _ _
  · exact .const 0

variable {R : Pen.Rig b.plan.tune (b.studio.Tag σ) β ρ b.staff}
variable {S : Pen.Setup b.plan.tune (b.studio.Tag σ) β ρ b.staff}

omit [Finite ρ] in
set_option backward.isDefEq.respectTransparency.types false in
theorem legible (l : Year.Cell) (hw : b.studio.room ≤ R.key.w 200) (u : ℝ) :
    R.Legible u (pigment l r) where
  periodic _ _ := {
    periodic := by
      intro lane k t x
      rw [pigment, Roster.ink_lane]
      exact fun _ _ _ => rfl
    plain := by
      intro lane k t z x _
      rw [pigment, Roster.ink_lane] }
  skip _ _ _ _ _ := .refl _ _
  lifts lane k t i := by
    unfold Pen.Pigment.joint pigment
    simp only [Roster.ink_lane]
    exact LiftsOn.id.snd.snd.post (field_uniform s l lane k t i).lifts
  hol lane k t i z x := by
    unfold Pen.Pigment.joint pigment
    simp only [Roster.ink_lane]
    exact (((field_uniform s l lane k t i).mono' hw).hol x.2).comp Hol.id.snd.snd
      (fun _ h => High.snd h.2)

set_option backward.isDefEq.respectTransparency.types false in
theorem permitted (q : e.Rooted G) (g : e.Fit) (l : Year.Cell)
    (hw : b.studio.room ≤ R.key.w 200)
    (stamp : R.stamp = fun v => .inr (l,v))
    (book : S.book = (e.user G).book)
    (frugal : S.frugal = {d | e.relax = false ∧ 0 < b.studio.count b.marc d})
    (dry : S.noPay → e.noPay = true)
    (relax : e.relax = true → ∀ i k z,
      let w := ((R.snap i).stave.wing k).warp
      w.plus z = 1 ∧ w.minus z = 1) :
    R.Permitted S e.agency.D (pigment l r) where
  legible := legible s l hw _
  booked lane k t hd z := by
    have pay : e.P (R.mark lane t)
        (fun i x => b.field (r (i,x.1)).f l lane k t x.2) := by
      unfold Roster.field
      split
      next h =>
        rw [Pen.Rig.mark, Pen.Rig.point, stamp]
        exact s.f ⟨l,lane,k,t,h.1,h.2⟩
      next => exact g.zero hd
    rw [book]
    unfold Pen.Pigment.sheet Pen.Pigment.joint pigment
    simp only [Roster.ink_lane]
    exact ⟨_,q.admits hd pay (field_uniform s l lane k t),rfl⟩
  guards lane k t _ _ hu i θ z a _ h := by
    cases hr : e.relax
    · rw [pigment,Roster.ink_lane,Roster.field] at h
      split at h
      next he =>
        exfalso
        rw [frugal] at hu
        apply hu
        refine ⟨hr, ?_⟩
        rw [Pen.Rig.mark, Pen.Rig.point, stamp]
        exact (b.studio.count_pos _).mpr
          ⟨_, ⟨⟨l,lane,k,t,he.1,he.2⟩, rfl⟩, (MI.basis_self _).symm ▸ Nat.zero_lt_one⟩
      · exact (h rfl).elim
    · exact relax hr ..
  dry lane k t _ _ hu i _ := by
    rw [pigment,Roster.ink_lane,Roster.field]
    split
    next he => exact ((g.sparse (dry hu)).1.false ⟨l,lane,k,t,he.1,he.2⟩).elim
    · rfl

omit s

/-! ## Choice of rates at markers, sparse transmission -/

set_option backward.isDefEq.respectTransparency.types false in
theorem Fit.frugal (g : e.Fit) (l) {d d'} (hd : d ∈ e.agency.frugal l)
    (hd' : d' ∈ e.agency.frugal l) :
    d + d' ∉ e.agency.D := by
  intro h
  have low : 2 ≤ b.studio.count b.marc (d+d') := by
    rw [count_add]; exact Nat.add_le_add hd.2 hd'.2
  exact absurd (low.trans (g.thin hd.1 h).2) (by decide)

omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] in
theorem holes {s : Studio} (d : MI (s.Tag σ)) (h : s.count s.txn d ≤ 22)
    (f : Fin 24 → Bool → s.Stamp) (mem : ∀ i k, f i k ∈ s.txn)
    (inj : ∀ {i j k l}, f i k = f j l → i = j) :
    ∃ i j : Fin 24, i ≠ j ∧
      (∀ k, d (.inr (f i k)) = 0) ∧ (∀ k, d (.inr (f j k)) = 0) := by
  classical
  let W : s.Tag σ → ℕ := Sum.elim (fun _ => 0) (fun i => if i ∈ s.txn then 1 else 0)
  let ok (i) := ∀ k, d (.inr (f i k)) = 0
  let bad := Finset.univ.filter (fun i => ¬ ok i)
  have ex (i) : ∃ k, i ∈ bad → d (.inr (f i k)) ≠ 0 := by
    by_cases hi : i ∈ bad
    · obtain ⟨k,hk⟩ := not_forall.mp (Finset.mem_filter.mp hi).2
      exact ⟨k,fun _ => hk⟩
    · exact ⟨false, fun h => (hi h).elim⟩
  choose k hk using ex
  let x (i) : s.Tag σ := .inr (f i (k i))
  have le : bad.card ≤ 22 := calc
    _ = ∑ _i ∈ bad, 1 := by simp
    _ ≤ ∑ i ∈ bad, d (x i) • W (x i) := Finset.sum_le_sum fun i hi => by
      rw [show W (x i) = 1 from ite_eq_left (mem ..), smul_eq_mul, mul_one]
      exact Nat.pos_of_ne_zero (hk _ hi)
    _ = ∑ a ∈ bad.image x, d a • W a :=
      by rw [Finset.sum_image]; exact fun _ _ _ _ he => inj (Sum.inr.inj he)
    _ ≤ ∑ a ∈ MI.letters _, d a • W a :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => MI.mem_letters _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := h
  have hcard : 1 < badᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have gok {i} (hi : i ∈ badᶜ) : ok i := by simpa only [bad, Finset.mem_compl, Finset.mem_filter,
    Finset.mem_univ,true_and,not_not] using hi
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp hcard
  exact ⟨i,j,ne,gok hi,gok hj⟩

theorem Fit.missing (g : e.Fit) (l) (hp : e.agency.noPay l) (k) :
    ∃ i j, i ≠ j ∧
      (∀ t, MI.basis (e.agency.stamps.pen l (.wave k i t)) ∉ e.agency.D) ∧
      (∀ t, MI.basis (e.agency.stamps.pen l (.wave k j t)) ∉ e.agency.D) := by
  obtain ⟨d,hd,h⟩ := (g.sparse hp).2
  let f (i t) : b.studio.Stamp := (l.cell,b.returnCoin l.stand (.wave k i t))
  have mem (i t) : f i t ∈ b.studio.txn := by
    have h := b.cell_mem l
    unfold f
    obtain ⟨s,l,_⟩ := l
    cases s <;> exact ⟨⟨h,rfl⟩,rfl⟩
  obtain ⟨i,j,ne,hi,hj⟩ := holes d hd f mem fun he =>
    (Pen.Coin.wave.inj ((b.returnCoin l.stand).injective (congrArg Prod.snd he))).2.1
  exact ⟨i,j,ne, fun t h' => (MI.basis_le_iff.mp (h h')).ne' (hi _),
    fun t h' => (MI.basis_le_iff.mp (h h')).ne' (hj _)⟩

theorem Rooted.use [ArcTheory] [ElemTheory] (q : e.Rooted G) (g : e.Fit)
    (h : b.Stock) (s : e.Script r) : (e.user G).Use (b.plays r) where
  bed := q.through g h s
  accepts := {
    pen := fun l i x _ => by
      change Price _ ((r i).g 0 x - b.studio.venue (e.sky i) x)
      rw [s.fine.head,s.sky]
      rw [sub_self]; exact .zero
    guest := fun v => (b.no_visits v).elim
    tone := fun v => (b.no_rings v).elim }
  tone v := (b.no_rings v).elim
  bound v := (b.no_rings v).elim
  pen l := by
    have le := b.room_terminal.trans (b.key_ge l 200)
    obtain ⟨p,hp⟩ := paid (r := r) s.fine.f_bounded
    obtain ⟨u,l,hl⟩ := l
    cases u <;> refine ⟨permitted s q g l le rfl rfl rfl id ?_,p,hp l⟩
    all_goals
      intro hr i k z
      dsimp only [Crown.Agency.rig, Crown.Agency.land]
      rw [show e.agency.relax = _ from hr]
      exact ⟨rfl,rfl⟩

end Event

/-! ## Angular backdrop and bandwidth -/

section
omit [Pen.Press] [Pen.Chief]

variable (b)

theorem aperture_fee (h : b.Stock) : 1000 * b.toll.charge ≤ b.wA := by
  rw [h.charge]
  unfold wA
  eprice [b.y.pos]

theorem aperture_entry : b.wA ≤ b.terminalWidth := by
  unfold wA; eprice [b.y.pos]

theorem ports (h : b.Stock) :
    Crown.Ports (fun _ : Seat β ρ => b.port) b.toll.charge b.wA := by
  rw [h.charge]
  exact Crown.shell_ports (by eprice [b.y.pos]) (by unfold wA; eprice [b.y.pos])

variable (π : Seat β ρ → Sky)

theorem offerSeeds :
    (b.land π).offers = (· ∘ π) '' {f | b.Seed f} := by
  ext f
  constructor
  · rintro (⟨⟨l,i⟩,rfl⟩ | ⟨⟨l,i⟩,rfl⟩)
    · exact ⟨_,.chi _ (b.cell_mem l) i,rfl⟩
    · exact ⟨_,.inv _ (b.cell_mem l) i,rfl⟩
  · rintro ⟨_,(⟨l,hl,i⟩|⟨l,hl,i⟩),rfl⟩
    · exact (b.land π).offers_χ (b.leaf l hl) i
    · exact (b.land π).offers_recip (b.leaf l hl) i

theorem ether_pool : b.ether π = Counter.Pool.ether (b.land π).offers := by
  rw [offerSeeds]
  funext f
  rw [Counter.Pool.ether, Counter.Pool.reindex]
  apply propext
  constructor
  · rintro ⟨_,h,rfl⟩; exact ⟨_,h,rfl⟩
  · rintro ⟨_,h,e⟩
    exact ⟨_,h,congrArg Crown.joint e.symm⟩

variable [Finite ρ] [ArcTheory] [TransferTheory] [FilterTheory]

theorem aperture_aux (h : b.Stock) (d : (b.land π).Deserves b.m b.toll) :
    Crown.Aperture (b.land π) b.meter (fun _ => b.port) b.wA (b.ether π) := by
  rw [ether_pool]
  exact {
    deserves := d
    charge := b.aperture_fee h
    budget := b.aperture_entry.trans b.terminal_le
    entry := fun _ => b.aperture_entry.trans (b.key_ge _ _)
    ports := b.ports h
    bandwidth := (d.qualified (b.ports h) (b.aperture_fee h)).bandwidth
    takes := fun _ hf => Counter.Pool.seed hf }

variable {b π}

theorem Open.aperture (h : b.Open) (hm : Mild π) :
    Crown.Aperture (b.land π) b.meter (fun _ => b.port) b.wA (b.ether π) :=
  b.aperture_aux π h.toStock
    (h.deserves.pull (fun _ => ()) (Function.curry π) hm.stave h.charge_pos.le)

theorem backdrop_result (h : b.Open) :
    (∃ w, ∀ f ∈ b.back, UniformZ w (Function.uncurry f)) ∧
    ∀ f ∈ b.back, ∀ a z, z ∈ b.port → Hol (Function.uncurry f) (disc b.wA (a,z)) := by
  let π : Seat Unit (Fin 3) → Sky := Prod.snd
  have lift (f) (hf : f ∈ b.back) : b.ether π (fun _ => Function.uncurry f) := ⟨_,hf,rfl⟩
  have g := (b.aperture_aux π h.toStock h.deserves).bandwidth
  obtain ⟨w,m⟩ := g.fluid.width
  exact ⟨⟨w,fun f hf => m _ (lift f hf) ()⟩,fun f hf a => g.broad _ (lift f hf) ((),a)⟩

end

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
variable [HullTheory] [Crown.CupTheory] [TapeTheory]

theorem event_result [Finite σ] [Finite ρ] (h : b.Open) {e : b.Event σ β ρ}
    (g : e.Fit) : ∃ G, e.Admit G :=
  let ⟨G,q⟩ := g.rooted h.toStock
  ⟨G,q,{
    toBasic := g.basic h.toStock
    aperture := h.aperture g.mild
    frugal := g.frugal _
    missing := g.missing }, q.use g h.toStock⟩

end Studio.Cabinet
end

/-!
## Paying emitted seeds

For the price and erasure clauses of `Studio.Works`. We treat
prices in the difference in the very same slot assignment; the
erasure clauses on markers can then be proved by pushing these
prices to an extreme.
-/

section
namespace Studio

open ZoomCalc

variable [Zoom] {σ : Type} (s : Studio)

/-! ## Accounting

Assume the seed is supported in degrees with a wave stamp,
and that its price can be funded by slot prices and wave costs,
even without a reserve. Deduct one width as fee.
-/

structure Funding (f : s.Program) (v : s.Tag σ → ℝ) : Prop where
  wave {i} : i ∈ s.wave → v (.inr i) ≤ s.cost i
  marker (j) : Price (v (.inr (s.stamp j))) (f j)

def Boost (f f' : s.Program) (v : s.Tag σ → ℝ) (e : ℝ) : Prop :=
  ∀ j, Price (v (.inr (s.stamp j)) + e) (f j - f' j)

structure Issues (a : Sky) : Prop where
  wave {σ : Type} [Finite σ] (f) {d : MI (s.Tag σ)} :
    s.count s.wave d = 0 → ∀ n, s.seed a f n d = 0
  value {σ : Type} [Finite σ] {f} {v : s.Tag σ → ℝ} :
    s.Funding f v → ∀ n d, Price (MI.weight v d - s.w) (s.seed a f n d)
  diff {σ : Type} [Finite σ] {f f'} {v : s.Tag σ → ℝ} {e} :
    s.Funding f v → s.Funding f' v → s.Boost f f' v e →
      ∀ n d, Price (MI.weight v d - s.w + e) (s.seed a f n d - s.seed a f' n d)

namespace Issues
open scoped Classical

variable {s}

section price
variable {p : MI (s.Tag σ) → ℝ} {e : ℝ}

variable [Finite σ]

def fund (p : MI (s.Tag σ) → ℝ) (i : s.Tag σ) : ℝ :=
  p (MI.basis i) + s.fee + s.count s.wave (MI.basis i) * s.fee

theorem funding (ws : s.Specs) {t : s.Take σ} (pay : t.Paid p) :
    s.Funding t.f (fund p) where
  wave h := by
    rw [fund, s.count_basis_inr, ite_eq_left h, Nat.cast_one, one_mul, add_assoc, ← two_mul]
    exact pay.budget.wave h
  marker j := by
    rw [fund, s.count_basis_inr, ite_eq_right (ws.not_wave j), Nat.cast_zero, zero_mul, add_zero]
    exact pay.f j

theorem boost (ws : s.Specs) {t t' : s.Take σ} (shift : t.Shift t' p e) :
    s.Boost t.f t'.f (fund p) e := by
  intro j
  rw [fund, s.count_basis_inr, ite_eq_right (ws.not_wave j), Nat.cast_zero, zero_mul, add_zero]
  exact shift.f j

theorem funding_le (ws : s.Specs) (b : s.Budget p)
    {d} (hd : d.size ≤ s.cap) (hne : d ≠ 0) (hw : s.count s.wave d ≠ 0) :
    p d + s.fee + s.w ≤ MI.weight (fund p) d - s.w := by
  have hfee : 0 ≤ s.fee := le_trans (by exact mul_nonneg (by norm_num) ws.w_pos.le) ws.fee_bound
  have hw' : (1 : ℝ) ≤ s.count s.wave d := by exact_mod_cast Nat.pos_of_ne_zero hw
  suffices p d + s.fee + s.count s.wave d * s.fee ≤ MI.weight (fund p) d by
    linarith only [this, le_mul_of_one_le_left hfee hw', ws.fee_bound, ws.w_pos]
  clear hw hw'
  induction d using MI.induction with
  | zero => exact False.elim (hne rfl)
  | step d i ih =>
    by_cases hz : d = 0
    · rw [hz, zero_add, MI.weight_basis]
      exact le_rfl
    · rw [count_add, Nat.cast_add, add_mul, MI.weight_add, MI.weight_basis, fund]
      have bd := b.add hd hz (MI.basis_ne_zero _)
      rw [MI.size_add] at hd
      linarith only [ih ((Nat.le_add_right _ _).trans hd) hz, bd, hfee]

theorem pays (ws : s.Specs) {t : s.Take σ} (h : s.Issues t.sky)
    (pay : t.Paid p) (n) : s.Pays p s.w (t.seed n) := by
  intro d hd hne
  by_cases hw : s.count s.wave d = 0
  · rw [Take.seed, h.wave _ hw]
    exact Price.zero
  · exact (h.value (funding ws pay) n d).mono (funding_le ws pay.budget hd hne hw)

theorem lip (ws : s.Specs) {t t' : s.Take σ} (h : s.Issues t.sky)
    (pay : t.Paid p) (pay' : t'.Paid p) (shift : t.Shift t' p e)
    (n) : s.Pays p (e + s.w) (t.seed n - t'.seed n) := by
  intro d hd hne
  rw [Series.sub_apply, Take.seed, Take.seed, ← shift.sky]
  by_cases hw : s.count s.wave d = 0
  · rw [h.wave _ hw, h.wave _ hw, sub_self]
    exact Price.zero
  · exact (h.diff (funding ws pay) (funding ws pay') (boost ws shift) n d).mono
      (by simpa only [add_assoc, add_comm s.w e] using
        add_le_add_left (funding_le ws pay.budget hd hne hw) e)

end price

variable [Finite σ] {t t' : s.Take σ} {d : MI (s.Tag σ)}

theorem blank (ws : s.Specs) (h : s.Issues t.sky)
    (ht : t.Fine) (hf : t.f = 0) (hd : d.size ≤ s.cap) (hz : 0 < s.count s.marker d) (n) :
    t.seed n d = 0 := by
  obtain ⟨p,pay⟩ : ∃ p, t.Paid p := let ⟨_,hp⟩ := ht.eventual.exists; ⟨_,hp⟩
  have hn : d ≠ 0 := fun h => hz.ne ((congrArg _ h).trans (s.count_zero _)).symm
  refine zero_of_price fun q => ?_
  let e := max (q - p d) 0
  have bill : ({t with g := 0} : s.Take σ).Paid (s.plus p s.marker e) := {
    budget := pay.budget.plus fun _ hi hm => (ws.distinct.notMem_of_mem_left hi hm).elim
    g := fun _ _ => Price.zero
    f := fun i => by
      change Price _ (t.f i)
      rw [hf]
      exact Price.zero }
  have le : q ≤ s.plus p s.marker e d :=
    (sub_le_iff_le_add'.mp (le_max_left _ _)).trans (plus_gain hz (le_max_right _ _))
  exact (pays (t := {t with g := 0}) ws h bill n hd hn).mono (by linarith only [le, ws.fee_bound, ws.w_pos])

theorem drop {p} (pay : t.Paid p) : ({t with g := 0} : s.Take σ).Paid p where
  budget := pay.budget
  g _ _ := Price.zero
  f := pay.f

theorem no_marker (ws : s.Specs) (h : s.Issues t.sky)
    (ht : t.Fine) (ht' : t'.Fine) (sky : t.sky = t'.sky)
    (hd : d.size ≤ s.cap) (hz : s.count s.marker d = 0) (n) :
    t.seed n d = t'.seed n d := by
  by_cases hn : d = 0
  · rw [hn, Take.seed, Take.seed, ←sky,
      h.wave _ (s.count_zero _), h.wave _ (s.count_zero _)]
  obtain ⟨p,pay,pay'⟩ : ∃ p, t.Paid p ∧ t'.Paid p :=
    let ⟨_,hp⟩ := (ht.eventual.and ht'.eventual).exists; ⟨_,hp⟩
  refine eq_of_price fun q => ?_
  let e := max (q - p d) 0
  have he : 0 ≤ e := le_max_right ..
  have shift : ({t with g := 0} : s.Take σ).Shift {t' with g := 0}
      (s.plus p s.marker (-e)) e := {
    sky
    g := by
      change s.Pays _ _ (0 - 0 : Series _ MF)
      rw [sub_self]
      exact fun _ _ _ => Price.zero
    f := fun i => by
      rw [plus_basis_of_mem (show s.stamp i ∈ s.marker from ⟨i,rfl⟩),
        add_right_comm _ s.fee, neg_add_cancel_right]
      exact (pay.f i).sub (pay'.f i) }
  have val := lip (t := {t with g := 0}) ws h (drop (pay.discount he s.marker))
    (drop (pay'.discount he s.marker)) shift n hd hn
  rw [plus_of_zero hz] at val
  exact val.mono (by linarith only [le_max_left (q - p d) 0, ws.fee_bound, ws.w_pos])

end Issues

/-! ## Paying from the roster -/

namespace Cabinet

open Pen

variable [Request] [Design] [Forecast]
variable (b : Cabinet)

/-- All notes come from pen packets here. -/
theorem pen_note (i : b.plan.tune.Note) : ∃ (l : b.plan.Leaf) (j : Fin 3), i = l.seat.note j := by
  cases i using b.plan.noteCases with
  | pen => exact ⟨_,_,rfl⟩
  | guest h => exact (b.no_visits h).elim
  | tone h => exact (b.no_rings h).elim

theorem Stock.leaflet {b} (h : Stock b) {l} (hl : l ∈ b.cells) :
    b.scene.leaflet.Good b.y :=
  let i := b.leaf l hl
  show (b.terrain.leaflet i).Good b.y from b.year_leaf i ▸ h.firm.leaflet i

variable [Press] [Chief]

abbrev deposit (l : Year.Cell) (v : b.Coin) : b.studio.Tag σ :=
  .inr (l,v)

abbrev device (a l) :=
  (b.snap a l).device (b.y.key l)

variable [Finite σ]

theorem seed_leaf (l : b.plan.Leaf) (j : Fin 3) (a) (f) :
    b.studio.seed (σ := σ) a f (l.seat.note j) =
    (b.device a l.cell).seed l.seat 0 (b.scene.leaflet.drum b.y.menu l.cell)
      (fun _ => b.ink f l.cell) (b.deposit l.cell) j := by
  refine (Crown.Tape.seed_pen ..).trans ?_
  obtain ⟨u,l,h⟩ := l
  cases u <;> rfl

theorem seed_no_wave (a f) {d : MI (b.studio.Tag σ)}
    (hd : b.studio.count b.wave d = 0) (i) :
    b.studio.seed a f i d = 0 := by
  obtain ⟨l,j,rfl⟩ := b.pen_note i
  rw [b.seed_leaf, Device.seed]
  split
  · funext z
    change Device.emit _ _ _ _ _ _ _ _ _ = 0
    rw [Device.emit_eq,Finset.sum_apply]
    exact Finset.sum_eq_zero fun n _ => by
      split
      next hon =>
        have hlow : MI.basis (b.deposit l.cell n.leaf) ≤ d :=
          le_trans (n.basis_le_degree _ _) hon.1.le
        have hw : n.leaf.Wave := by
          unfold Nib.leaf
          rcases n.batch with ⟨_|_,_⟩ <;> rfl
        have hpos : 0 < b.studio.count b.wave d :=
          (b.studio.count_pos _).mpr
            ⟨_, ⟨b.cell_mem l,hw⟩, MI.basis_le_iff.mp hlow⟩
        exact absurd hd hpos.ne'
      · rfl
  · rfl

def Priced : Prop :=
  ∀ a l, l ∈ b.cells → ∀ ct cm h x,
    Counter.Fair b.studio.w ((b.device a l).page ct cm h x)

variable {b}
omit [Finite σ]

set_option backward.isDefEq.respectTransparency.types false in
theorem wage {f} {v : b.studio.Tag σ → ℝ}
    (pay : b.studio.Funding f v) {l} (hl : l ∈ b.cells) :
    Counter.Wage b.y l (b.ink f l) (v ∘ b.deposit l) where
  wave c hw := by
    apply (pay.wave (i := (l,c)) ⟨hl,hw⟩).trans
    change (if c.batch.1 then _ else _) ≤ b.y.fare _ _ c.batch.1
    cases c.batch.1
    · exact le_rfl
    · exact Counter.fare_ge ..
  mark i k t z := by
    rw [Roster.ink_lane,Roster.field]
    split
    next h => exact pay.marker ⟨l,i,k,t,h.1,h.2⟩ z.2
    · exact .zero

set_option backward.isDefEq.respectTransparency.types false in
theorem wage_boost {f f'} {v : b.studio.Tag σ → ℝ} {e}
    (shift : b.studio.Boost f f' v e) (l : Year.Cell) (n : Nib b.staff) (t z) :
    Price (v (b.deposit l (n.marker t)) + e)
      (b.ink f l n.lane n.wing t z - b.ink f' l n.lane n.wing t z) := by
  rw [Roster.ink_lane,Roster.ink_lane,Roster.field,Roster.field]
  split
  next h => exact shift ⟨l,n.lane,n.wing,t,h.1,h.2⟩ z.2
  · rw [sub_self]; exact .zero

theorem Stock.issues (h : b.Stock) (hp : b.Priced) (a : Sky) : b.studio.Issues a where
  wave := b.seed_no_wave a
  value pay i d := by
    obtain ⟨l,j,rfl⟩ := b.pen_note i
    have hl := b.cell_mem l
    rw [seed_leaf, Device.seed]
    split
    · intro z
      exact (hp a _ hl _ _ _ _).emit (h.leaflet hl) .zero (wage pay hl) d
    · exact .zero
  diff pay pay' hd i d := by
    obtain ⟨l,j,rfl⟩ := b.pen_note i
    have hl := b.cell_mem l
    rw [seed_leaf, seed_leaf, Device.seed, Device.seed]
    split
    · intro z
      exact (hp a _ hl _ _ _ _).emit_sub (h.leaflet hl) .zero (wage pay hl) (wage pay' hl)
        (fun n _ _ _ t => wage_boost hd l.cell n t _) d
    · rw [sub_self]; exact .zero

end Cabinet
end Studio
end

section
namespace Studio.Cabinet

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] [Pen.Press] [Pen.Chief]
variable {b : Cabinet}

section
variable {σ β ρ : Type} [Finite σ]

def Split (t : b.studio.Take σ) : Prop :=
  ∀ ⦃d⦄, d ∈ b.studio.domain σ → t.bare d = t.eff d - t.corr d

/-! ## The stack at an event -/

namespace Event

structure Span (e : b.Event σ β ρ) where
  root : e.agency.Root
  admit : e.Admit root
  stack : e.agency.board.Stack
  built : (e.user root).Built 0 stack

variable {e : b.Event σ β ρ}

theorem Fit.span [Finite ρ] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
    [HullTheory] [Crown.CupTheory] [TapeTheory] [Crown.Theory]
    (g : e.Fit) (h : b.Open) : Nonempty e.Span := by
  obtain ⟨root,q⟩ := event_result h g
  obtain ⟨G,u⟩ := q.booking.build q.license (e.agency.allows_zero)
  exact ⟨⟨root,q,G,u⟩⟩

namespace Span

variable (v : e.Span)

abbrev user := e.user v.root
abbrev lines := e.lines v.root
abbrev cuts := e.agency.board.cuts v.stack
abbrev first := v.cuts ∅
abbrev frame := e.agency.hall.vac v.lines v.first

theorem chain : e.agency.hall.Chain v.lines v.cuts :=
  v.built.stack.chain

theorem last : v.cuts Set.univ = (e.agency.read v.root).raise := by
  rw [cuts,Score.Board.cuts,v.built.last]
  exact Crown.Agency.read_last ..

theorem initial : e.agency.hall.Stage ∅ v.first :=
  Tune.cut_empty ▸ v.chain.stage isLowerSet_empty

variable {r : b.studio.Scene σ β ρ} (s : e.Script r)
include s

theorem played : e.agency.hall.Played v.lines v.cuts (b.colors r) := by
  rw [← Script.ink s v.root]
  exact v.built.played (v.admit.play s)

theorem score (i) : e.agency.hall.score v.lines i = b.score (r i).sky :=
  v.admit.score s i

theorem looms : e.agency.hall.looms v.lines = fun i => (r i).loom :=
  funext fun i => congrArg Score.loom (v.score s i)

variable [Score.Theory] [Finite ρ]

theorem correct : e.agency.hall.Correct v.lines v.cuts (b.colors r) :=
  (v.played s).correct

theorem ready :
    Logic.Ready v.frame (fun i => (r i).loom) (fun i => (r i).meter) (fun i => (r i).seed) :=
  v.looms s ▸ (v.correct s).ready

theorem logic :
    Logic.Correct v.frame (fun i => (r i).loom) (fun i => (r i).meter) (fun i => (r i).seed) :=
  v.looms s ▸ (v.correct s).logic

omit s

theorem link :
    DSL.Link e.degrees ∅ Set.univ v.first (e.agency.read v.root).raise := by
  have g := v.chain.guided.link isLowerSet_empty isLowerSet_univ (Set.empty_subset _)
  rwa [Tune.cut_empty,Tune.cut_univ,v.last] at g

theorem record : b.studio.Record e.sky e.P e.degrees v.first where
  sound := v.initial.sound
  master := v.chain.guided.vac isLowerSet_empty
  uniform hd hf := v.initial.vigil.uniform hd hf
  lift hd hf hu := v.link.lift hd ⟨_,v.admit.admits hd hf hu,rfl⟩
  lower hd hf := by
    obtain ⟨y,hy,eq⟩ := v.link.sliced_lower hd hf
    exact (funext fun i => funext fun z => congrFun (congrFun eq i) (0,z) : y = _) ▸
      v.admit.respects hd hy
  unaltered hd hf := v.admit.respects hd (DSL.GroundGrammar.raise_inert.mp
    (v.link.of_free hd hf (by exact fun _ _ _ _ _ _ => rfl)))
  meter hr := (v.ready hr).ground.fits
  y hr hd i := ((v.logic hr).solve_ok.yok hd i).ok

end Span

/-! ## Symmetry and splitting -/

namespace Span
variable [Score.Theory] {t : b.studio.Take σ}
variable (v : (b.solo σ t.sky).Span) (ht : t.Fine)
include v ht

theorem split : Split t := by
  intro d hd
  have h := (v.logic (solo_script ht rfl)).effective hd ((),0)
  rw [eq_sub_iff_add_eq]
  exact congrArg (fun f => freeze f 0) h.symm

theorem symmetric (hg : b.studio.Symm t.g) : t.SymmOut := by
  have s := solo_script ht rfl
  have c := v.correct s
  have he := v.score s ((),0)
  have sym : (b.colors t.solo ((),0)).Symmetric (b.studio.domain σ) := hg
  have dens : b.studio.Symm t.dens := by
    intro _ hd
    have h := c.dens_symm sym _ hd
    rw [he] at h; exact h
  have corr : b.studio.Symm t.corr := by
    intro _ hd x
    have h := c.corr_symm sym _ hd (0,x)
    rw [he] at h; exact h
  have eff : b.studio.Symm t.eff :=
    fun _ hd x => (Logic.Mirror.before (dens hd) Set.univ) (0,x)
  exact {
    y := fun i _ hd => by
      have h := c.wave_symm hd ((),0) i
      rw [he] at h; exact h
    h := fun _ hd => by
      have h := c.fabric_symm sym _ hd
      rw [he] at h; exact h
    dens
    eff
    bare := fun _ hd x => by rw [v.split ht hd]; exact (eff hd x).sub (corr hd x)
    corr }

end Span
end Event

/-! ## Off stage -/

namespace Event.Span

variable [Score.Theory] {t : b.studio.Take σ}
variable (v : (b.solo σ t.sky).Span) (ht : t.Fine)
variable {x : K4} (hx : b.Dark t.sky x)
variable {d : MI (b.studio.Tag σ)} (hd : d ∈ b.studio.domain σ)
include v ht hd

/-- The WKB coefficient at every shifted pilot has passed the
pilot's qualitative checks. -/
theorem sane (a : b.plan.tune.Note) (θ) :
    ((v.user.lines 0 a).pilot ((),0) θ).zone.saneY (Clocks.focus a (t.y a d) θ) :=
  (((v.logic (solo_script ht rfl)).solve_ok.yok hd a).sane ((),0)) θ

include hx

theorem wave_empty (a : b.plan.tune.Note) (θ) : t.y a d (θ,x) = 0 := by
  cases a using b.plan.noteCases with
  | guest h => exact False.elim (b.no_visits h)
  | tone h => exact False.elim (b.no_rings h)
  | pen i j =>
    have f := v.sane ht hd (i.seat.note j) θ
    rw [Crown.User.pilot_pen] at f
    have hl := (b.mem_plan.mp i.mem).2
    have s := v.built.approved.static i ((),0)
    refine (Clocks.focus_self (i.seat.note j) (t.y (i.seat.note j) d) θ x).symm.trans ?_
    apply s.away ((s.pilot ..).sane f)
    · rintro ⟨e,q,h,_,hq⟩
      exact hx.away _ hl e _ _ hq h.symm
    · exact (v.built.approved.ready ..).flag_untiled (hx.tiled _ hl) _

theorem empty (θ) : t.h d (θ,x) = t.meter d (θ,x) := by
  rw [Take.h_stitch, Logic.stitch_apply, Pi.add_apply, Finset.sum_apply]
  exact add_eq_left.mpr (Finset.sum_eq_zero fun _ _ => v.wave_empty ht hx hd _ θ)

end Event.Span

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
variable [HullTheory] [Crown.CupTheory] [TapeTheory] [Crown.Theory]

theorem Open.priced (w : b.Open) : b.Priced := by
  intro a l hl
  obtain ⟨v⟩ := (b.fit_solo Unit a).span w
  let i := b.leaf _ hl
  have h := v.built.credible.fair i ((),0)
  change ∀ _ _ _ _, Counter.Fair b.studio.w
    ((((b.scene.stage ((),a)).snap (i.year b.m).menu l).device ((i.year b.m).key l)).page _ _ _ _)
    at h
  rw [b.year_leaf] at h
  exact h

end

/-!
## The studio under isometries and reality

Applying the matching theory to a pair of singleton events.
-/
section
open Rotate ZoomCalc
open scoped Matrix ComplexConjugate

abbrev rigid (i : Iso) : Map := ⟨i,false⟩

/-! ## Action formulas -/

section
omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]

theorem rigid_scalar (i : Iso) (x : KC) : (rigid i).scalar x = x :=
  Map.scalar_apply ..

theorem rigid_mat (i : Iso) (m : KM) : (rigid i).mat m = i.mat m :=
  (Map.mat_apply ..).trans (congrArg i.mat (Matrix.ext fun _ _ => rigid_scalar ..))

theorem rigid_match {i : Iso} {f f'} :
    FieldMatch (rigid i) Set.univ f f' ↔ f = i.pull f' := by
  rw [eq_comm, Iso.pull_eq_iff]
  simp only [FieldMatch, rigid_mat]
  exact ⟨fun h _ => h trivial, fun h x _ => h x⟩

theorem real_match {f f'} :
    FieldMatch Map.real Set.univ f f' ↔ ∀ x i j, conj (f x i j) = f' x i j := by
  simp only [FieldMatch, Map.iso_real, Iso.pos_ident, Map.mat_real]
  exact ⟨fun h x i j => congrArg (fun m => m i j) (@h x trivial).symm,
    fun h x _ => Matrix.ext fun i j => (h x i j).symm⟩

theorem of_nom {i : Iso} {g g'} (h : NomMatch i Set.univ g g') :
    (fun x => (g x).map (algebraMap K KC)) = i.pull (fun x => (g' x).map (algebraMap K KC)) := by
  rw [eq_comm, Iso.pull_eq_iff]
  intro x
  rw [h trivial, Matrix.map_mul, Matrix.map_mul]
  rfl

end

variable {σ : Type} [Finite σ] {t t' : b.studio.Take σ}

/-- Match at a cell. -/
abbrev TurnCell (b : Cabinet) (φ : Map) (a a' : Sky) (l : Year.Cell) :=
  CellMatch φ Set.univ b.port 1 b.y b.scene.leaflet l false true (b.lobby a) (b.lobby a')

structure Turn (φ : Map) (π : Equiv.Perm (b.studio.Tag σ))
    (t t' : b.studio.Take σ) : Prop where
  cell (l) : l ∈ b.cells → b.TurnCell φ t.sky t'.sky l
  token : TokenMatch φ (Equiv.refl _) π (b.stamps σ) (b.stamps σ)
  bed : InSync π (b.studio.domain σ) (FieldMatch φ Set.univ) t.g t'.g
  ink (l lane k u x) :
    b.field t'.f l lane k (xor u φ.star) (φ.iso.pos x) = φ.scalar (b.field t.f l lane k u x)

set_option backward.isDefEq.respectTransparency.types false in
theorem Facing.turn {i : Iso} (h : b.Facing t.sky t'.sky i) (p : t.Cov t' i) :
    Turn (rigid i) (Equiv.refl _) t t' where
  cell := h.cell
  token := .of_star_false rfl _
  bed _ hd := rigid_match.mpr (p.g hd)
  ink l lane k u x := by
    rw [rigid_scalar, show (rigid i).star = _ from rfl, Bool.xor_false,
      Roster.field, Roster.field]
    split
    · exact (p.f _ x).symm
    · rfl

omit [Finite σ] in
theorem token_real (b : Cabinet) :
    TokenMatch Map.real (Equiv.refl _) (b.stars σ) (b.stamps σ) (b.stamps σ) where
  pen l c := by
    obtain ⟨s,l,hl⟩ := l
    cases s <;> rfl
  guest j := Fin.elim0 j

set_option backward.isDefEq.respectTransparency.types false in
theorem turn_of_pair (p : t.Pair t') : Turn Map.real (b.stars σ) t t' where
  cell l _ := by
    rw [p.sky]
    exact CellMatch.of_ident_iso rfl (.univ _)
  token := token_real b
  bed _ hd := real_match.mpr (p.g hd)
  ink l lane k u x := by
    rw [Map.iso_real,Iso.pos_ident, Map.star_real, Bool.xor_true,
      Roster.field,Roster.field]
    split
    next h =>
      rw [Map.scalar_real]
      exact (p.f ⟨l,lane,k,u,h.1,h.2⟩ x).symm
    · exact (map_zero _).symm

variable {φ : Map} {π : Equiv.Perm (b.studio.Tag σ)}

set_option backward.isDefEq.respectTransparency.types false in
theorem Turn.ink_match (h : Turn φ π t t') (l : Year.Cell) (w s s') :
    InkMatch φ Set.univ w false true s s' b.staff (b.ink t.f l) (b.ink t'.f l) :=
  .global fun _ _ _ _ _ => by
    rw [Bool.xor_false,Roster.ink_lane,Roster.ink_lane]
    exact h.ink ..

theorem coverage :
    Coverage π (b.studio.domain σ) (b.studio.domain σ) (b.studio.domain σ) where
  down := b.studio.down_domain
  sub := Set.Subset.rfl
  mapsTo d hd := by
    change (perm π d).size ≤ _
    rwa [size_perm]

/-! ## Applying the crown -/

abbrev Coupled (φ : Map) (π : Equiv.Perm (b.studio.Tag σ)) (t t' : b.studio.Take σ) :=
  ScoreSync φ Set.univ b.port 1 (fun _ => false) π (b.studio.domain σ)
    (b.score t.sky) (b.score t'.sky) (b.color t) (b.color t')

section

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
variable [HullTheory] [Crown.CupTheory] [TapeTheory]

theorem Turn.match_calls [CrownTheory] (h : Turn φ π t t') (w : b.Open) (ht : t.Fine) (ht' : t'.Fine) :
    Coupled φ π t t' :=
  mobile_of w (fun a => event_result w (b.fit_solo σ a)) ht ht' {
    domains := Match.domains_full b φ
    tokens := h.token
    bed := h.bed
    cell := h.cell
    ink := fun l _ => h.ink_match l .. }

end

/-! ## Extracting vacuum outputs -/

namespace Coupled

variable (h : Coupled φ π t t') {d : MI (b.studio.Tag σ)}
variable (hd : d ∈ b.studio.domain σ)
include h hd

omit h hd [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] in
theorem mirror {t : Tune} (θ : Clocks t.key) :
    Mirrors (fun _ => false) θ θ := fun _ => mirror_false.mpr rfl

theorem eff :
    FieldMatch φ Set.univ (t.eff d) (t'.eff (perm π d)) :=
  (h.e Set.univ hd).freeze (mirror 0)

theorem corr :
    FieldMatch φ Set.univ (t.corr d) (t'.corr (perm π d)) :=
  (ScoreSync.corr h hd).freeze (mirror 0)

theorem bare (s : Split t) (s' : Split t') :
    FieldMatch φ Set.univ (t.bare d) (t'.bare (perm π d)) := by
  rw [s hd, s' (coverage.mapsTo hd)]
  exact AdditiveMatch.sub (h.eff hd) (h.corr hd)

omit h hd

theorem pairOut (h : Coupled Map.real (b.stars σ) t t') (s : Split t) (s' : Split t') :
    t.PairOut t' where
  y m _ hd x := real_match.mp ((h.wave m hd).freeze (mirror x.1)) x.2
  h _ hd x := real_match.mp ((h.fabric hd).freeze (mirror x.1)) x.2
  dens _ hd x := real_match.mp ((h.dens hd).freeze (mirror x.1)) x.2
  eff _ hd := real_match.mp (h.eff hd)
  bare _ hd := real_match.mp (h.bare hd s s')
  corr _ hd := real_match.mp (h.corr hd)

theorem covOut {i} (h : Coupled (rigid i) (Equiv.refl _) t t') (s : Split t) (s' : Split t') :
    t.CovOut t' i where
  y hd m θ := rigid_match.mp ((h.wave m hd).freeze (mirror θ))
  h hd θ := rigid_match.mp ((h.fabric hd).freeze (mirror θ))
  dens hd θ := rigid_match.mp ((h.dens hd).freeze (mirror θ))
  eff hd := rigid_match.mp (h.eff hd)
  bare hd := rigid_match.mp (h.bare hd s s')
  corr hd := rigid_match.mp (h.corr hd)

end Coupled

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
variable [HullTheory] [Crown.CupTheory] [TapeTheory]

theorem Facing.sync [Rotate.CrownTheory] {i a a'} (h : b.Facing a a' i) (w : b.Open)
    (s : ∀ {σ : Type} [Finite σ] {t : b.studio.Take σ}, t.Fine → Split t) :
    b.studio.Sync a a' i where
  venue := of_nom h.nom
  resp ht ht' et et' p := by
    subst a a'
    exact ((h.turn p).match_calls w ht ht').covOut (s ht) (s ht')

end

/-! ## Basic certification -/

section
variable {σ : Type} [Finite σ]

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
variable [HullTheory] [Crown.CupTheory] [TapeTheory] [Crown.Theory]
variable [Score.Theory]

namespace Open

variable (w : b.Open)
include w

theorem split {t : b.studio.Take σ} (ht : t.Fine) : Split t :=
  let ⟨v⟩ := (b.fit_solo σ t.sky).span w
  v.split ht

theorem recordable : b.studio.Recordable where
  thin h := let ⟨v⟩ := (fit_sharp h).span w; ⟨_, v.record⟩

theorem works [Rotate.CrownTheory] : b.studio.Works where
  toSpecs := w.specs
  session σ _ _ _ _ _ h := by
    obtain ⟨v⟩ := (b.fit_broad (σ := σ) h).span w
    exact ⟨v.frame, rfl, rfl, fun hd hf => v.record.uniform hd hf,
      fun _ g h => v.ready (broad_script g h)⟩
  seed_pays _ := Issues.pays w.specs (w.issues w.priced _)
  seed_lip _ _ := Issues.lip w.specs (w.issues w.priced _)
  seed_no_wave _ _ := b.seed_no_wave _ _
  seed_no_marker := Issues.no_marker w.specs (w.issues w.priced _)
  seed_blank := Issues.blank w.specs (w.issues w.priced _)
  symm {σ} _ {t} ht :=
    let ⟨v⟩ := (b.fit_solo σ t.sky).span w
    v.symmetric ht
  pair ht ht' p := ((turn_of_pair p).match_calls w ht ht').pairOut (w.split ht) (w.split ht')

end Open

end

/-! ## The ledger -/

section

omit [Finite σ]
open scoped Classical

def cellLedger (b : Cabinet) (σ : Type) :
    Pen.Ledger (b.studio.Tag σ) {l // l ∈ b.cells} where
  size _ := b.staff.size
  stamp l := b.deposit l
  inj _ := fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)
  disjoint h e := h (Subtype.ext (congrArg Prod.fst (Sum.inr.inj e)))

variable {l : Year.Cell} {i : Fin b.staff.size} {n : Bool}

/-- Sign-independent selection of transaction markers. -/
theorem mark_iff :
    (l,Pen.Coin.mark i n) ∈ b.studio.mark b.drive ↔ b.enabled l (false,i) :=
  have g : (l,Pen.Coin.mark i n) ∈ b.marc ↔ _ :=
    Roster.marker_marc_iff (b := (false,i)) (t := n)
  ⟨fun h => g.mp h.1, fun h => ⟨g.mpr h, fun hd => Bool.false_ne_true hd.2⟩⟩

abbrev wt (A : Set b.Stamp) : b.studio.Tag σ → ℕ :=
  Sum.elim (fun _ => 0) (fun i => if i ∈ A then 1 else 0)

theorem wt_nz {A : Set b.Stamp} {s}
    (h : wt (σ := σ) (b := b) A (.inr s) ≠ 0) : s ∈ A :=
  by_contra fun no => h (ite_eq_right no)

set_option backward.isDefEq.respectTransparency.types false in
theorem selection (h : b.Stock) :
    (b.cellLedger σ).Select (wt (b.studio.mark b.drive)) (wt (b.rich b.k)) where
  capture := by
    rintro (v|x) hx
    · exact (hx rfl).elim
    obtain ⟨⟨s,rfl⟩,hs⟩ := wt_nz hx
    have no := mt s.stamp_drive_iff.mpr hs
    rw [show b.studio.stamp s = s.stamp from rfl,Roster.Slot.stamp]
    rcases he : s.batch with ⟨_ | _, i⟩
    · exact ⟨⟨_,s.mem⟩,i,s.neg,rfl⟩
    · rw [he] at no; exact (no rfl).elim
  marks g _ := ite_eq_left (mark_iff.mpr (mark_iff.mp (wt_nz g)))
  waves {l} {_ _} g j t :=
    Nat.pos_of_ne_zero ((ite_eq_left (show _ ∈ b.rich b.k from
      ⟨⟨⟨l.prop,rfl⟩,rfl⟩, h.layers.funded (mark_iff.mp (wt_nz g))⟩)).trans_ne one_ne_zero)

omit [Pen.Press] [Pen.Chief] in
theorem drive_form {x} (hx : x ∈ b.drive) :
    ∃ (l : {l // l ∈ b.cells}), ∃ i n, x = (l.val, Pen.Coin.drive i n) := by
  obtain ⟨s,rfl⟩ := hx.1
  have hs := s.stamp_drive_iff.mp hx
  rw [Roster.Slot.stamp]
  rcases he : s.batch with ⟨_ | _,i⟩
  · rw [he] at hs; cases hs
  · exact ⟨⟨_,s.mem⟩,i,s.neg,rfl⟩

end

set_option backward.isDefEq.respectTransparency.types false in
/-- Flesh: transaction part by cross-pen counting; solo part
by a single head. -/
theorem Stock.flesh {d} (h : b.Stock) (g : (b.cellLedger σ).Settled d) :
    b.studio.Flesh b.drive (b.rich b.k) d where
  one := g.one (selection h)
  two := g.two (selection h)
  solo hp := by
    obtain ⟨x,hx,hd⟩ := (b.studio.count_pos _).mp hp
    obtain ⟨l,i,n,rfl⟩ := drive_form (b := b) hx
    apply le_trans _ (b.studio.count_mono _
      ((g l).soloHead_le (b.cellLedger σ |>.inj l) (b := i) (neg := n) hd.ne'))
    have one (s) : wt b.studio.solo ((b.cellLedger σ).stamp l (.solo i s)) = 1 :=
      ite_eq_left ⟨⟨l.prop,rfl⟩, fun t => Bool.false_ne_true t.2.symm⟩
    change _ ≤ MI.weight (wt b.studio.solo) _
    rw [Pen.weight_soloHead]
    exact (Nat.add_le_add (one false).ge (one true).ge).trans (Nat.le_add_right ..)

omit [Pen.Press] [Pen.Chief]
theorem fare_mono (b : Cabinet) : Monotone b.y.p :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) h)
    (mul_nonneg b.y.f_pos.le (Nat.cast_nonneg _))

theorem flip_drive (x : b.Stamp) : b.flipStamp x ∈ b.drive ↔ x ∈ b.drive := by
  have imp : ∀ y ∈ b.drive, b.flipStamp y ∈ b.drive := by
    intro y hy
    obtain ⟨s,rfl⟩ := hy.1
    rw [← s.flip_stamp]
    exact s.flip.stamp_drive_iff.mpr (s.stamp_drive_iff.mp hy)
  exact ⟨fun h => b.flipStamp_twice x ▸ imp _ h, imp _⟩

end

omit [Pen.Chief] in
theorem twin_self (b : Cabinet) (a x) : b.Twin a a x where
  pen l _ := by
    suffices h : (b.snap a l).Echo (b.snap a l) x from ⟨h,h⟩
    rintro _ q h rfl
    refine ⟨q,h,rfl,rfl,⟨rfl,?_,?_⟩,rfl,fun _ => ?_,fun _ g => ⟨g,fun _ => rfl⟩⟩
    all_goals simp
  tile _ _ _ _ _ _ := rfl

section
/-! ## Paying for markers

Use encore across an auxiliary discrete parameter, giving a stereo
build with quiet terminal, so the payment lemma applies to the
entire solver at the effective cut.
-/

namespace Event.Span

variable {σ : Type} [Finite σ] {a : Sky}
variable (v : (b.encore σ a).Span)

def repeatScene (t : b.studio.Take σ) : b.studio.Scene σ ℕ Empty := ⟨fun _ => t⟩

theorem stereo {t : b.studio.Take σ} (ht : t.Fine) (ha : t.sky = a) :
    v.user.Stereo (b.plays (repeatScene t)) where
  licensed := v.admit.license
  booking := v.admit.booking
  playsUse := v.admit.play (encore_script ht ha)
  ports _ _ _ := rfl
  stage _ _ _ _ := rfl
  single h := (b.no_visits h).elim
  guest h := (b.no_visits h).elim
  tone h := (b.no_rings h).elim
  plays _ _ _ := rfl
  ether := by rintro _ ⟨_,_,rfl⟩; intros; rfl

theorem quiet : v.user.Quiet :=
  fun _ _ hd hf => v.admit.respects hd hf

end Event.Span

open Event _root_.Span Event.Span

theorem loose (a g f) (i d) :
    (b.plays (repeatScene (b.studio.single a g f))).Loose
      (b.encore Unit a).agency (0,0) i d where
  bed := by
    intro e _ h
    change (b.studio.single a g f).g e ≠ 0 at h
    by_cases h₀ : e = 0
    · rw [h₀]; rfl
    have h₁ : e = MI.basis (.inl ()) := not_ne_iff.mp fun ne => h (single_other _ _ _ _ h₀ ne)
    rw [h₁]
    funext c
    exact MI.basis_ne (by intro eq; cases eq)
  tone h := (b.no_rings h).elim

theorem post (d)
    (h : ∀ i, Pen.Settled (d ∘ (b.stamps Unit).pen i)) :
    (b.cellLedger Unit).Settled d := by
  have hi (i : b.plan.Leaf) :
      Pen.Settled (d ∘ b.deposit i.cell) := by
    obtain ⟨s,l,hl⟩ := i
    cases s <;> exact h ⟨_,l,hl⟩
  exact fun l => hi (b.leaf l l.prop)

variable [Crown.Pay]

namespace Event.Span

variable {a g f} (v : (b.encore Unit a).Span)
variable (ht : (b.studio.single a g f).Fine) {d} (hd : d ∈ b.studio.domain Unit)
include v ht hd

theorem eff_settled
    (hne : (b.studio.single a g f).eff d ≠ 0) : (b.cellLedger Unit).Settled d := by
  have s : (b.encore Unit a).Script (repeatScene (b.studio.single a g f)) := encore_script ht rfl
  refine post _ fun i => ((v.stereo ht rfl).final v.quiet).e hd (loose a g f i d) ?_
  unfold user
  rw [Script.ink_at s, Script.score s]
  intro zero
  exact hne (congrArg (fun v => freeze v 0) zero)

theorem ham_settled {θ z} (hz : z ∈ b.port)
    (hne : (b.score a).ham (b.color (b.studio.single a g f)) Set.univ d (θ,z) ≠ 0) :
    (b.cellLedger Unit).Settled d := by
  have s : (b.encore Unit a).Script (repeatScene (b.studio.single a g f)) := encore_script ht rfl
  refine post _ fun i => ((v.stereo ht rfl).final v.quiet).ham hd (loose a g f i d) ?_
  unfold user
  rw [Script.ink_at s, Script.score s]
  intro zero
  exact hne (@zero (θ,z) hz)

end Event.Span

end

end Studio.Cabinet
end

/-! ## Completing the certification -/

section
namespace Studio.Cabinet

open ZoomCalc
variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
variable [HullTheory] [Crown.CupTheory] [TapeTheory] [Crown.Theory]

section

variable [Zoom] {b : Cabinet}

theorem frost_result [Score.Theory] (w : b.Open) (hs : b.studio.Silent) :
    b.studio.Frost b.Twin where
  box {_ _ _ _ _ π P d} deck hd count := by
    let e := b.box π P d
    obtain ⟨v⟩ : Nonempty e.Span := (fit_box deck hs hd count).span w
    refine ⟨_,v.record,?_⟩
    intro i j x twin cold
    have ward : DSL.Agree (v.first d) i j x := by
      have twins : e.agency.Twins i j x := {
        visits := b.no_visits
        rings := b.no_rings
        noPay := fun _ => rfl
        twin := by
          rintro ⟨s,l,h⟩
          cases s <;> exact twin.pen l (b.mem_plan.mp h).2
        mast := by
          rintro ⟨s,l,h⟩
          cases s <;> exact twin.tile l (b.mem_plan.mp h).2 }
      have hh : d ∈ e.agency.D := Set.mem_Iic.mpr le_rfl
      exact v.built.ward twins hh (fun _ hg => cold (v.admit.respects hh hg)) isLowerSet_empty
    exact fun _ hf => ward hf

variable [Crown.Pay]

theorem settled_result (w : b.Open) {a g f} (ht : (b.studio.single a g f).Fine)
    {d} (hd : d ∈ b.studio.domain Unit) (hne : (b.studio.single a g f).eff d ≠ 0) :
    (b.cellLedger Unit).Settled d :=
  let ⟨v⟩ := (b.fit_encore Unit a).span w
  v.eff_settled ht hd hne

theorem fancy_result (w : b.Open) :
    b.studio.Fancy b.y b.k b.drive (b.rich b.k) where
  txn := b.rich_txn _
  cost h := (fare_mono b h.2).trans (Roster.cost_txn h.1).ge
  flesh ht _ hd hne := w.toStock.flesh (settled_result w ht hd hne)

theorem mint_result [Rotate.CrownTheory] [Score.Theory] [DSL.ChartTheory] (w : b.Open) :
    b.studio.Mint b.y b.j b.drive where
  toWorks := w.works
  toRecordable := w.recordable
  frozen hs := (frost_result w hs).frozen b.twin_self
  clear h := w.air_clear h
  cap := rfl
  room := rfl
  w := rfl
  fee := rfl
  txn_cost h := (fare_mono b (w.layers.first h.1.1)).trans (Roster.cost_txn h).ge
  solo_cost h := (div_le_div_of_nonneg_right (fare_mono b (w.layers.first h.1.1))
    (by positivity)).trans (Roster.cost_solo h).ge
  drive_marker := b.drive_marc
  flip_drive := flip_drive
  fat ht d hd hne :=
    let h := (fancy_result w).flesh ht hd hne
    have le := b.studio.count_mono_set (b.rich_txn b.k) d
    ⟨fun hn => (h.one hn).trans le, fun hn => (h.two hn).trans le, h.solo⟩

end

variable [Crown.Pay] [Score.Theory] [DSL.ChartTheory]

public theorem crew [Rotate.CrownTheory] : CrewTheory where
  event w _ _ _ _ _ _ := event_result w
  mint := mint_result
  frost := frost_result
  fancy := fancy_result
  settled w _ _ _ ht _ hd hne l hl := settled_result w ht hd hne ⟨l,hl⟩
  flesh {_ b} w a _ _ ht _ hd _ _ hz hne :=
    let ⟨v⟩ := (b.fit_encore Unit a).span w
    w.toStock.flesh (v.ham_settled ht hd hz hne)
  pair w _ _ _ _ ht ht' hp := (turn_of_pair hp).match_calls w ht ht'
  face w _ _ _ _ _ hf ht ht' hp := (hf.turn hp).match_calls w ht ht'
  sync w _ _ _ hf := hf.sync w w.split
  backdrop := backdrop_result
  empty {_ b} w σ _ t ht _ hx _ hd :=
    let ⟨v⟩ := (b.fit_solo σ t.sky).span w
    v.empty ht hx hd

end Studio.Cabinet
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Studio.Cabinet.crew

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
