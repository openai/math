module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Invoice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveAirbag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveEchoBoxTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Restore.Board
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Restore.Opening
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Shuttle.RestoreShuttle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Salute
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.TapeTheory

/-!
# Running the engine on the studio floor (ADS demit)

Gather a ledger row into a tank; solve and play the pockets; combine
with the empty-slot solver. 'Fare' inside the motor and 'Tips' outside
it are two ways of keeping the same payload account in the presence
of overlap and transaction clearing.

Then run the nonlinear ledger recursion (`Setup`) and verify *simultaneously*
for all launch histories. This yields `License`.

Also prepare the quiet voucher and exit; redeem the low solver
(`Burst`) with high recovery (`Board`); provide `Salute`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

section
open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open Wave Wave.Shuttle

namespace Pouch
variable [PouchTheory] {c : Chance} (v : c.Valid) {u : KV 4} (hu : u ∈ c.b.pocketBand)
include v hu

theorem stripDen (x : KM) :
    matrix c.b u * ((volJac c.b u)⁻¹ • den c.b u x) * (matrix c.b u)ᵀ = x := by
  have z := sound v.regular hu
  have e := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr z.det_ne)
  rw [den, inv_smul_smul₀ z.volJac_ne, ← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc,
    ← Matrix.transpose_mul, e, Matrix.transpose_one, mul_one]

theorem cheapDen (hd : u ∈ domain c.b) {p : ℝ} {x : KM} (hp : Price p (den c.b u x)) :
    Price (p - c.ω) x := by
  have z := rates v.regular
  have m := z.matrix_rate.price hd
  have mt {q} (hq : Price q (matrix c.b u)) : Price q (matrix c.b u)ᵀ := fun i j => hq j i
  rw [← stripDen v hu x]
  exact ((m.mul ((z.vinv_rate.price hd).smul hp)).mul (mt m)).mono (by eprice [c.y.pos])

theorem pull_clear (s : Side) {x : MF} :
    Shuttle.pull s c.b x u = 0 ↔ x (c.b.pocketChart u) = 0 := by
  cases s
  · have z := sound v.regular hu
    have e := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr z.det_ne)
    change cov _ _ _ = 0 ↔ _
    rw [cov, smul_eq_zero, or_iff_right
      (inv_ne_zero (pow_ne_zero _ v.unit_low.ofK.ne_zero))]
    constructor
    · intro h
      have g := congrArg (fun m => ((matrix c.b u)⁻¹)ᵀ * m * (matrix c.b u)⁻¹) h
      rwa [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, e, Matrix.transpose_one,
        one_mul, mul_assoc, e, mul_one, mul_zero, zero_mul] at g
    · intro h; rw [h, mul_zero, zero_mul]
  · change den _ _ _ = 0 ↔ _
    constructor
    · intro h; rw [← stripDen v hu (x _), h, smul_zero, mul_zero, zero_mul]
    · intro h; rw [den, h, mul_zero, zero_mul, smul_zero]

end Pouch

namespace Wave
open Classical Pict

variable {f : Gateway} {w : Wage} {n : ℕ} {p : ℝ} {F : TLine} {ℓ : f.register.Label}
namespace Shuttle.Whole

variable [PouchTheory] (h : Whole f) (v : f.c.Valid) (sy : Sync f.c.emit F)
    (wf : ∀ i j, Weft f n (component F i j))
include h v sy wf

/-- Vanishing all fast projection components means vanishing band. -/
theorem band_zero {u} (hu : u ∈ f.c.box) (s : Side) (t θ : K) (a : KV 3) :
    f.road.band ℓ (read s f F t) (f.c.place a u) = 0 ↔
    ∀ i j, f.road.proj (Sweep.slice (component F i j) t) ℓ (f.road.point θ a u) = 0 := by
  change _ ↔ ∀ i j, proj f F ℓ t θ a (f.c.b.pocketChart u) i j = (0 : KM) i j
  rw [Matrix.ext_iff, ← Pouch.pull_clear v (v.box_pocket hu) s,
    h.band sy wf s t θ a u hu, Road.stage, Chirp.wave, smul_eq_zero,
    or_iff_right (KC.phase_ne_zero _)]
  rfl

theorem earns (tips : w.Tips f F) (du : w.duty) (tk : f.road.Tickets ℓ)
    {z : Place} (hz : mid z ∈ f.c.box) (fog : Chance.fog z.2.1 f.c.emit.width)
    {s t} (ne : f.road.band ℓ (read s f F t) z ≠ 0) :
    f.road.Pays w.letters w.load w.trace ℓ z.2.1 := by
  by_contra bad
  apply ne
  have e : f.c.place (Spool.sky (origin z)) (mid z) = z :=
    congrArg (fun j => j.2.2) (eval_sky f.c (origin z))
  rw [← e]
  apply (h.band_zero v sy wf hz s t 0 _).mpr
  exact fun i j => not_ne_iff.mp fun hn => bad (tips du i j t tk hz hn fog)

theorem tips_of (s : Side)
    (earn : w.duty → ∀ ℓ, f.road.Tickets ℓ → ∀ t z, mid z ∈ f.c.box →
      f.road.band ℓ (read s f F t) z ≠ 0 → f.road.Pays w.letters w.load w.trace ℓ z.2.1) :
    w.Tips f F := by
  intro du i j t ℓ u θ a tk hu ne _
  apply earn du ℓ tk t (f.c.place a u) hu
  exact fun hn => ne ((h.band_zero v sy wf hu s t θ a).mp hn i j)

end Shuttle.Whole

theorem Packet.wefts (h : Packet f n F) (i j) : Weft f n (component F i j) :=
  (h.patch i j).toWeft

theorem Boot.Battery.mono {B : K → Boot f} (h : Battery w n p B) {q} (hq : q ≤ p) :
    Battery w n q B :=
  { h with fuel := fun t =>
    { h.fuel t with ed := (h.fuel t).ed.mono hq, gl := (h.fuel t).gl.mono hq } }

/-- The row solver comprises the engine and an empty-slot solver. -/
structure Station (f : Gateway) where
  motor : Motor f
  harp : Harp.Pad
  Λ : K

def tank (B : K → Boot f) (F : TLine) (t : K) : Tank f where
  a := B t
  b ℓ := if ℓ ∈ slots f then gather f F ℓ t else 0

variable {B B' : K → Boot f} {G : TLine}

theorem tank_spot {t t'} (a : B t = B' t') (b : Harp.Like t F t' G) :
    tank B F t = tank B' G t' := by
  unfold tank
  rw [a]
  simp_rw [gather_congr f b]

theorem tank_gather (h : ℓ ∈ slots f) (t) : (tank B F t).b ℓ = gather f F ℓ t :=
  ite_eq_left h

namespace Station
variable (s : Station f)

def covoys (B : K → Boot f) (F : TLine) : Fleet f :=
  fun ℓ t => s.motor.y (tank B F t) ℓ
def denoys (B : K → Boot f) (F : TLine) : Fleet f :=
  fun ℓ t => s.motor.wax (tank B F t) ℓ

def hard : Head f := fun B F => play f .cov (s.covoys B F)
def y : Head f := fun B F => s.hard B F + s.harp F
def wax : Head f := fun B F => play f .den (s.denoys B F)

structure Ready : Prop where
  good : f.Usable
  engine : s.motor.Approved
  soft : Harp.Ready f s.Λ s.harp
  world : Whole f

/-- A paid run, with boot and source. -/
structure Call (w : Wage) (n : ℕ) (p : ℝ) (B : K → Boot f) (F) : Prop
    extends Ready s, Cut f w n p F where
  fuel : Boot.Battery w n p B

variable {s}

namespace Call
variable (h : Call s w n p B F)
include h

theorem gat : Gathered f n F := h.world.gathered h.bound h.packet

open Register
open scoped ZoomCalc.Tablet
local instance (p : Press) : DiscreteZ p.register.Label := instDiscreteZLabelLabelRep _

theorem travels : Travels (fun t => (tank B F t).b) := by
  have r : Lifts (fun ℓ => ℓ ∈ slots f) :=
    (LiftsOn.id.label_allowed h.good.won.pay _).and (LiftsOn.id.ne (.const 0))
  refine (LiftsOn.id.fst.fst.post r).split ?_ ((LiftsOn.const 0).congr fun z hz => ?_)
  · refine (h.gat.lifts.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd))
      (fun _ hz => ⟨hz.2, trivial⟩)).congr fun z hz => ?_
    simp only [tank_gather hz.2]
  · simp only [tank, ite_eq_right hz.2, Pi.zero_apply]

variable [PouchTheory]

theorem clean (t) (tk : ℓ ∈ slots f) : CleanLane w n ℓ (gather f F ℓ t) := by
  have c := h.gat.fit tk
  refine ⟨(c.lane t).lane, fun z ne => ⟨c.dorm _ _ ne, fun du => ?_⟩, (c.lane t).symm⟩
  have bed := (c.lane t).lane.bed ne
  unfold gather at ne
  split_ifs at ne with hz
  · apply h.world.earns h.good.valid h.packet.sync h.packet.wefts h.tips du tk.1 hz bed.2
      (s := .den) (t := t)
    change f.road.band _ (den _ _ _) _ ≠ 0
    exact fun e => ne (by dsimp; rw [e, smul_zero])
  · exact (ne rfl).elim

theorem rapid : Rapid s.motor w n (p - f.c.ω) (tank B F) where
  toApproved := h.engine
  bound := h.bound
  battery := h.fuel.mono (by eprice [f.c.y.pos])
  lifts := h.travels
  source t ℓ := by
    simp only [tank]; split
    · exact h.clean _ ‹_›
    · exact .zero
  price t ℓ := by
    simp only [tank]; split
    · exact (h.gat.price h.price ℓ ‹_›).apply _
    · exact .zero
  hol ℓ t z := by
    by_cases tk : ℓ ∈ slots f <;> simp only [tank, tk, ↓reduceIte]
    · exact (h.gat.fit tk).ctrl ..
    · exact .const _

theorem lit (t) : Lit s.motor w n (p - f.c.ω) (tank B F t) := h.rapid.lit t

end Call
end Station

/-- Packet-ready motor output before playback. -/
structure Race (w : Wage) (n : ℕ) (p : ℝ) (J : Fleet f) : Prop where
  world : Whole f
  valid : f.c.Valid
  bound : n ≤ f.c.wall
  empty (t) : J 0 t = 0
  clean (ℓ t) : CleanLane w n ℓ (J ℓ t)
  lifts : Travels (fun t ℓ => J ℓ t)
  hol (ℓ t z) : Hol (fun r => J ℓ r z) (disc 0 t)
  price (ℓ : _) : Price (p + f.c.ω) (J ℓ)

namespace Race
variable {J : Fleet f} (h : Race w n p J)
include h

theorem stock : Stock f n J where
  fit {ℓ} _ := {
    lane t := {
      lifts := without_expected_type LiftsOn.post (.pair (.const (ℓ, t)) .id)
        (U := Set.univ) h.lifts
      symm := (h.clean ℓ t).symm
      lane := (h.clean ℓ t).lane }
    dorm t z ne := ((h.clean ℓ t).fare z ne).dorm
    ctrl := h.hol ℓ }
  lifts :=
    without_expected_type LiftsOn.post (U := slots f ×ˢ Set.univ)
      (.pair (.pair LiftsOn.id.fst LiftsOn.id.snd.fst) LiftsOn.id.snd.snd) h.lifts

variable (s : Side)

theorem play_ok : Played f n s J := h.world.played h.bound h.stock s

theorem band (tk : f.road.Tickets ℓ) (t) {z} (hz : mid z ∈ f.c.b.pocketBand) :
    f.road.band ℓ (read s f (play f s J) t) z = J ℓ t z := by
  by_cases e : ℓ = 0
  · rw [e, (h.play_ok s).empty _ _ hz, h.empty]; rfl
  · exact (h.play_ok s).band ⟨tk, e⟩ _ _ hz

theorem reads (t) :
    ReadsOut (fun ℓ => J ℓ t) (read s f (play f s J) t) := by
  intro z hz
  rw [(h.play_ok s).read_eq _ _ (h.valid.meter_band (f.bed_subset hz))]
  unfold convoy Road.play
  apply Finset.sum_subset (Finset.erase_subset ..)
  intro i hi miss
  have e : i = 0 := by_contra fun ne => miss (Finset.mem_erase.mpr ⟨ne, hi⟩)
  simp [e, h.empty, Road.stage, Chirp.wave]

theorem take [PouchTheory] : Take f w n p (play f s J) where
  bound := h.bound
  packet := (h.play_ok s).packet
  tips := by
    have j := (h.play_ok s).packet
    refine h.world.tips_of h.valid j.sync j.wefts s (fun du i tk t z hz ne => ?_)
    rw [h.band s tk t (h.valid.box_pocket hz)] at ne
    exact ((h.clean i t).fare z ne).pays du
  width := (h.play_ok s).width
  price := by simpa using (h.play_ok s).price (fun i _ => h.price i)

variable [PouchTheory]

theorem witness {v} (hv : v ∈ f.c.b.pocketBand) {t θ a}
    (ne : play f s J (pack t θ a) (f.c.b.pocketChart v) ≠ 0) :
    ∃ ℓ, J ℓ t (f.c.place a v) ≠ 0 := by
  by_contra! bad
  apply ne
  rw [← Pouch.pull_clear h.valid hv s, (h.play_ok s).pull_eq _ _ _ _ hv]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Road.stage, Chirp.wave, Spool.eval, bad, smul_zero]

theorem tight (i j) {v} (hv : v ∈ f.c.box) (t θ a) :
    f.road.proj (Sweep.slice (component (play f s J) i j) t) 0 (f.road.point θ a v) = 0 := by
  have k := (h.play_ok s).packet
  exact (h.world.band_zero h.valid k.sync k.wefts hv s t θ a).mp
    ((h.play_ok s).empty t _ (h.valid.box_pocket hv)) i j

end Race

namespace Station
variable {s : Station f} [PouchTheory]

namespace Call
variable (h : Call s w n p B F)
include h

theorem y_race : Race w n (p - loss f) (s.covoys B F) where
  world := h.world
  valid := h.good.valid
  bound := h.bound
  empty _ := s.motor.y_empty _
  clean _ t := (h.lit t).y_clean
  lifts := h.rapid.lift_y
  hol ℓ t z := (h.rapid.hol_y ℓ t).apply z
  price ℓ t := ((h.lit t).y_price.apply ℓ).mono (by unfold loss; eprice [f.c.y.pos])

theorem wax_race : Race w n (p - loss f) (s.denoys B F) where
  world := h.world
  valid := h.good.valid
  bound := h.bound
  empty _ := s.motor.wax_empty _
  clean _ t := (h.lit t).wax_clean
  lifts := h.rapid.lift_wax
  hol ℓ t z := h.rapid.hol_wax ℓ t z
  price ℓ t := ((h.lit t).wax_price.apply ℓ).mono (by unfold loss; eprice [f.c.y.pos])

theorem lock_depth {k v} (hv : v ∈ f.c.b.pocketBand)
    (ne : s.wax B F k (f.c.b.pocketChart v) ≠ 0) :
    Price (0.28 * f.c.ω) (v 2 - f.center) ∧
    (s.motor.rescue = true → f.c.d.Ap f.c.b 510 (v 3)) := by
  rw [← unpack k] at ne
  obtain ⟨i, witness⟩ := h.wax_race.witness .den hv ne
  exact (h.lit _).wax_support h.good.valid witness

theorem lock (r : s.motor.rescue = true) : Restore.Locked f (s.wax B F) where
  support _ _ hv ne := ⟨(h.lock_depth hv ne).1, (h.lock_depth hv ne).2 r⟩
  tight := h.wax_race.tight .den

theorem hard : Take f w n (p - loss f) (s.hard B F) := h.y_race.take .cov
theorem wax : Take f w n (p - loss f) (s.wax B F) := h.wax_race.take .den

omit [PouchTheory] in
theorem cord : Harp.Cord f F :=
  ⟨h.packet.mono h.good.won le_rfl h.bound, _, h.price⟩

omit [PouchTheory] in
theorem soft_ok : Harp.Reply f s.Λ F (s.harp F) := h.soft.reply h.cord

omit [PouchTheory] in
theorem harp : Take f w n (p - loss f) (s.harp F) where
  bound := h.bound
  packet := h.soft_ok.packet.mono h.good.won h.bound (Nat.zero_le n)
  tips := h.soft_ok.packet.tips h.good.won _
  width := h.soft_ok.width
  price := (h.soft_ok.price h.price).mono (by unfold loss; eprice [f.c.y.pos])

theorem y [RawTheory] : Take f w n (p - loss f) (s.y B F) := h.hard.add h.harp

omit h [PouchTheory] in
theorem neg_slot (tk : ℓ ∈ slots f) : -ℓ ∈ slots f :=
  ⟨tk.1.neg, neg_ne_zero.mpr tk.2⟩

theorem mirror (g : Cut f w n p G) (e : Pict.Pair F G) (t) :
    Lit.Reflected s.motor (tank B F t) (tank B G t) ℓ := by
  refine (h.lit t).mirror rfl ?_
  by_cases tk : ℓ ∈ slots f
  · rw [tank_gather tk, tank_gather (neg_slot tk)]
    exact h.world.gather_mates h.bound h.packet g.packet e ℓ tk t
  · have tn : -ℓ ∉ slots f := fun h => tk (by simpa using neg_slot h)
    simp only [tank, ite_eq_right tk, ite_eq_right tn]
    symm
    funext z
    ext i j : 1
    exact map_zero (starRingEnd KC)

theorem y_pair (g : Call s w n p B G) (e : Pict.Pair F G) :
    Pict.Pair (s.y B F) (s.y B G) :=
  (h.world.play_pair h.bound h.y_race.stock g.y_race.stock
    (fun _ _ t => (h.mirror g.toCut e t).y) .cov).add (h.soft.pair h.cord g.cord e)

theorem wax_pair (g : Call s w n p B G) (e : Pict.Pair F G) :
    Pict.Pair (s.wax B F) (s.wax B G) :=
  h.world.play_pair h.bound h.wax_race.stock g.wax_race.stock
    (fun _ _ t => (h.mirror g.toCut e t).wax) .den

omit [PouchTheory] in
theorem y_spot (g : Call s w n p B' G) {t t'} (a : B t = B' t') (b : Harp.Like t F t' G) :
    Harp.Like t (s.y B F) t' (s.y B' G) := by
  intro θ u
  simp only [Station.y, Pi.add_apply]
  refine congrArg₂ (· + ·) (play_congr f ?_ _ _ _) (h.soft.localize h.cord g.cord b θ u)
  intro i
  rw [covoys, covoys, tank_spot a b]

end Call

namespace Ready
variable (v : Ready s)
include v

omit [PouchTheory] in
theorem call (b : Boot.Battery w n p B) (a : Cut f w n p F) : Call s w n p B F :=
  ⟨v, a, b⟩

theorem y [RawTheory] : s.y.Good where
  run b a := (v.call b a).y
  pair b a g := (v.call b a).y_pair (v.call b g)
  spot b c a g := (v.call b a).y_spot (v.call c g)

theorem wax : s.wax.Good where
  run b a := (v.call b a).wax
  pair b a g := (v.call b a).wax_pair (v.call b g)
  spot _ _ _ _ a b _ _ := play_congr f (fun i => by rw [denoys, denoys, tank_spot a b]) _ _ _

end Ready
end Station

theorem Shuttle.Whole.heard (w : Whole f) (v : f.c.Valid) (h : Sync f.c.emit F)
    {r} (wi : Width r F) : Heard f F :=
  .of_width wi fun hu t θ a => w.eval h .cov t θ a _ (v.meter_band hu)

theorem Lit.matched {m : Motor f} {x} (h : Lit m w n p x)
    (tk : f.road.Tickets ℓ) (ne : ℓ ≠ 0) {z : Place} (pos : 0 ≤ z.2.1) :
    listen f ℓ z (lin f m.lambda ℓ (m.y x ℓ) z + x.b ℓ z - m.wax x ℓ z) = 0 := by
  by_cases a : ℓ.Hard
  · have r : Motor.Run f ℓ := ⟨tk, a⟩
    rw [listen, ite_eq_right ne, ite_eq_left a, Motor.wax, ite_eq_left r, Finset.sum_apply]
    apply (h.light r).test
    intro ε hε
    have re : 0 ≤ K.real ε := by
      rw [← Real.sq_sqrt hε.le, map_pow]
      exact sq_nonneg _
    exact le_trans
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) f.c.boxEnd_pos.le)
      (add_nonneg pos (mul_nonneg re (abs_nonneg _)))
  have g := ((slot_cases ℓ).resolve_left a).resolve_right ne
  rw [listen_sub, sub_eq_zero, listen, ite_eq_right ne, ite_eq_right a,
    Motor.y, Motor.wax, ite_eq_right (Motor.skip g), ite_eq_right (Motor.skip g),
    ite_eq_left g, ite_eq_left g, Motor.bell, ite_eq_left g]
  exact (h.reply g).solves z

namespace Station.Call
variable [PouchTheory] {s : Station f} (h : Call s w n p B F)
include h

theorem wax_band (tk : f.road.Tickets ℓ) (t) {z} (hz : z ∈ f.bed) :
    f.road.band ℓ (den f (s.wax B F) t) z = s.motor.wax (tank B F t) ℓ z :=
  h.wax_race.band .den tk t (h.good.valid.meter_band (f.bed_subset hz))

omit [PouchTheory] in
theorem fuel_band (tk : ℓ ∈ slots f) (t) {z} (hz : z ∈ f.bed) (hp : 0 ≤ z.2.1) :
    f.road.band ℓ (den f F t) z = (tank B F t).b ℓ z :=
  (h.gat.band tk t z hz hp).symm.trans (congrFun (tank_gather tk _).symm _)

theorem read (t) : ReadsOut (s.motor.y (tank B F t)) (cov f (s.hard B F) t) :=
  h.y_race.reads .cov t

variable [FourierTheory] [ElemTheory]

theorem y_band (tk : f.road.Tickets ℓ) (t) :
    f.bed.EqOn (f.road.band ℓ (cov f (s.y B F) t))
      (if 0 = ℓ then Harp.note f (s.harp F) t else s.motor.y (tank B F t) ℓ) :=
  (h.read t).pair h.good (h.lit t) h.soft_ok tk

theorem mute [ArcTheory] [PocketTheory] [RawTheory] {d : Studio}
    (j : Meter f d s.motor.lambda) (lam : d.Λ = s.Λ) :
    Mute f (Pict.lin d (s.y B F) + F - s.wax B F) := by
  intro ℓ tk t z hz hp
  have a := h.hard
  have e := (h.read t).pair_linear h.good (h.lit t) h.soft_ok tk j lam
    (h.world.heard h.good.valid a.packet.sync a.width) a.packet.symm a.width hz
  rw [sound_sub, sound_add]
  unfold sound
  rw [← listen_add, ← listen_sub, h.wax_band tk t hz, Station.y, e]
  by_cases m : 0 = ℓ
  · subst ℓ
    rw [ite_eq_left rfl, Motor.wax_empty, Pi.zero_apply, sub_zero, listen, ite_eq_left rfl]
    exact h.soft_ok.eqn t hz hp
  rw [ite_eq_right m, h.fuel_band ⟨tk, Ne.symm m⟩ t hz hp]
  exact (h.lit t).matched tk (Ne.symm m) hp

end Station.Call

/-! ### Wax aggregate

Unlike playing one wagon at a time, here we cannot afford a simple
`Price.sum` over ledger rows. We need to cash in — on this very wax —
the totals of the stamps (which may indeed be much cheaper than
individual rows). Return to a pocket lift at a point where
summed wax is nonzero and see the summed convoy, already priced in
the engine.
-/

section Aggregate
variable {ι : Type} {D : Finset ι} {J : ι → Fleet f} {q : ℝ}

/-- Estimate the total convoy, not its summands. -/
theorem price_convoy {t} (h : Price q (∑ d ∈ D, fun ℓ => J d ℓ t)) (z : Cyl) :
    Price q (∑ d ∈ D, convoy f (J d) t z) := by
  unfold convoy
  rw [Finset.sum_comm]
  refine .sum fun i _ => ?_
  have j := (h.apply i).apply z.2.2
  simp only [Finset.sum_apply] at j
  simp only [Road.stage, Chirp.wave, ← Finset.smul_sum]
  exact ((Price.phase _).smul j).mono (by rw [zero_add])

theorem Race.price_sum [PouchTheory] (v : f.c.Valid)
    (r : ∀ d ∈ D, ∃ w n p, Race w n p (J d))
    (h : ∀ t, Price q (∑ d ∈ D, fun ℓ => J d ℓ t)) :
    Price (q - f.c.ω) (∑ d ∈ D, play f .den (J d)) := by
  intro k X
  obtain ⟨t, θ, a, rfl⟩ : ∃ t θ a, pack t θ a = k := ⟨_, _, _, unpack k⟩
  simp only [Finset.sum_apply]
  by_cases wx : X ∈ f.c.emit.work
  swap
  · simp only [play, ite_eq_right wx, Finset.sum_const_zero]
    exact .zero
  obtain ⟨u, hu, rfl⟩ :=
    Door.exists_pocket v.regular (v.halo_tube (f.c.emit.work_halo wx))
  by_cases ze : ∑ d ∈ D, play f .den (J d) (pack t θ a) (f.c.b.pocketChart u) = 0
  · rw [ze]; exact .zero
  have dom : u ∈ Pouch.domain f.c.b := by
    obtain ⟨i, hi, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ze
    obtain ⟨_, _, _, c⟩ := r i hi
    obtain ⟨ℓ, hl⟩ := c.witness .den hu ne
    have bed : f.c.place a u ∈ f.bed := (c.clean ℓ t).lane.bed hl
    exact v.meter_domain (f.bed_subset bed)
  apply Pouch.cheapDen v hu dom
  rw [Pouch.den, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  convert price_convoy (h t) (Spool.eval f.c θ a u) using 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨_, _, _, c⟩ := r i hi
  exact (c.play_ok .den).pull_eq t θ a u hu

end Aggregate

section Film
open scoped ComplexConjugate

omit [Request] [Design] [Forecast] in
theorem fwd_real (s : Side) (b : Ann K) (u : K4) {m : KM}
    (h : ∀ i j, conj (m i j) = m i j) :
    ∀ i j, conj (fwd s b u m i j) = fwd s b u m i j := by
  have mat : (Pouch.matrix b u)ᴴ = (Pouch.matrix b u)ᵀ := by ext i j : 1; simp [Pouch.matrix]
  have mat' : ((Pouch.matrix b u)ᵀ)ᴴ = ((Pouch.matrix b u)ᵀ)ᵀ :=
    congrArg Matrix.transpose mat
  have mm : mᴴ = mᵀ := Matrix.ext fun i j => h j i
  suffices t : (fwd s b u m)ᴴ = (fwd s b u m)ᵀ from
    fun i j => Matrix.ext_iff.mpr t j i
  cases s <;>
    simp only [fwd, Pouch.cov, Pouch.den, Pouch.volJac,
      Matrix.conjTranspose_smul, Matrix.transpose_smul, Matrix.conjTranspose_mul,
      Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.conjTranspose_nonsing_inv,
      mat', mat, mm] <;> simp

omit [Request] [Design] [Forecast] in
theorem fwd_symm (s : Side) (b : Ann K) (u : K4) {m : KM} (h : m.IsSymm) :
    (fwd s b u m).IsSymm := by
  cases s <;> simp [fwd, Pouch.cov, Pouch.den, Matrix.IsSymm, h.eq, mul_assoc]

open Fees

theorem read_fwd (s : Side) (t z) : read s f F t z = fwd s f.c.b (mid z.2.2)
    (F (pack t z.1 (Spool.sky z)) (f.c.b.pocketChart (mid z.2.2))) := by cases s <;> rfl

namespace Tracked
variable {σ : Type} [Finite σ] {d : Index f.c σ} (h : Tracked f d F) (sh : Whole f)
include h sh

theorem tunes (s t) : f.Tunes (payload d) (read s f F t) :=
  sh.bench h.sync h.weft h.bound s t

variable (v : f.c.Valid)
include v

theorem heard : Heard f F := sh.heard v h.sync h.width.choose_spec

theorem color [PouchTheory] (s t) : Sheet.Color f d (read s f F t) where
  tunes := h.tunes sh _ _
  pay tk hz := sh.earns v h.sync h.weft h.tips True.intro tk (Gateway.box_of_act v hz) hz.1.2
  symm _ := by rw [read_fwd]; exact fwd_symm _ _ _ (h.symm _ _)
  real c _ _ := by rw [read_fwd]; exact fwd_real _ _ _ (h.real c _ _)

theorem filmed [FourierTheory] [ElemTheory] (b : f.Benched) : Filmed f F where
  toHeard := h.heard sh v
  bench t _ hz := ⟨_, (h.tunes sh .cov t).hol b h.bound hz⟩

end Tracked

namespace Account
variable {b : House} {u} {s} {P} (x : Account b u f s P) (sh : Whole f)
include x sh
variable [FourierTheory] [ElemTheory]

theorem left [PouchTheory] [PocketTheory] [ArcTheory] : StageLeft s :=
  x.stage_left x.rig.rock
    (fun hd => (x.tracked_bg hd).heard sh x.valid)
    (fun hd => (x.tracked_bg hd).tunes sh .cov)
    (fun hd => (x.tracked_paid (x.invoice.source x.invoice.start) hd).tunes sh .den)

theorem tape [ArcTheory] {j} (i : s.Increment j) : Tape s j :=
  ⟨i, fun hd => (x.tracked_paid i hd).filmed sh x.valid x.benched⟩

end Account
end Film

namespace Station.Ready

variable {s : Station f} (v : s.Ready)
include v

theorem workshop [FourierTheory] [ElemTheory] [PouchTheory] [ArcTheory]
    [PocketTheory] [RawTheory] {b : House} {u} {sl} {P}
    (x : Account b u f sl P) (costume : Wardrobe b f)
    (m : Meter f b.blank s.motor.lambda) (lam : b.blank.Λ = s.Λ) :
    Restore.Workshop b f where
  wardrobe := costume
  solve {p n F} _ bound note price := by
    let z : Station f := { s with motor := { s.motor with rescue := true } }
    have r : z.Ready := {
      good := v.good
      soft := v.soft
      world := v.world
      engine := ⟨v.engine.won, v.engine.slate, v.engine.act, v.engine.rings⟩ }
    have cut : Cut f .openDay n p F :=
      ⟨bound.trans x.ceiling_wall, note.packet, False.elim, price⟩
    have cheap : Restore.soft b p ≤ p - loss f := by
      unfold Restore.soft loss
      rw [x.chance, x.lawful.fee]
      eprice [b.c.y.pos]
    have c := r.call Boot.empty cut
    refine ⟨_, _,
      ⟨c.y.packet, c.y_pair c note.real, ?_⟩,
      ⟨c.wax.packet, c.wax_pair c note.real, ?_⟩,
      c.y.price.mono cheap, c.wax.price.mono cheap,
      c.lock rfl, c.mute m lam⟩
    · rw [← x.chance]; exact c.y.width
    · rw [← x.chance]; exact c.wax.width

end Station.Ready

/-! Turning aggregate wax estimates into field estimates, using recovery
and Ward control as implemented in the blank ledger. -/

abbrev margin (f : Gateway) (p : ℝ) := p - 100 * f.c.ω - f.c.ω

theorem unit_eq (b : House) : b.u = b.z.x * b.z.page.ratio * b.z.page.v 234.5 := by
  change _ * (10^32 : ℝ)^0 = _
  rw [pow_zero, mul_one]

namespace Account
variable [RawTheory] {b : House} {u} {s} {P}
variable (x : Account b u f s P) {j k} (i : s.Increment j) (ink : s.Increment k)
    (test : Mute f (s.R j - k.eval))
include x i ink test

theorem receipt_gain (r : Recovery f) (hp : p ≤ 42 * b.u)
    (price : Price (margin f p) k.eval) (a) :
    Raw.PriceOn b.roi (p - Sweep.tax f) (s.R j a) := by
  have lifts : Lifts (Function.uncurry k.eval) :=
    LiftsOn.matrix fun u v => ((x.eval_note ink).packet.patch u v).lifts
  have cheap : Cheap f (margin f p - f.c.ω) (s.R j) := by
    intro ℓ tk t z hz pos
    have e := test _ tk t z hz pos
    rw [sound_sub, sub_eq_zero] at e
    rw [e]
    exact r.cheap lifts price _ tk t z hz pos
  intro X hX
  exact (r.boost x.lawful x.chance (.inl rfl) x.rise_wall (x.claim i).packet
    (x.claim i).width ⟨_, (x.receipt i).price⟩ (x.blank_cash i).gain cheap a X hX).mono (le_min
      (le_trans (sub_le_self _ (by unfold Sweep.tax; eprice [f.c.y.pos]))
        (hp.trans (by rw [unit_eq]; xpay b.z.pos [])))
      (by unfold margin Sweep.tax; eprice [f.c.y.pos]))

theorem start (price : Price (margin f (42 * b.u)) k.eval) : Restore.Start b u f where
  run := by
    have n := (x.claim i).mono x.won x.pen_wall (rise_pen b)
    have e := (x.eval_note ink).mono x.won x.pen_wall (rise_pen b)
    have bill := (x.blank_cash i).debt
    refine ⟨_, _, x.fund i, ((x.debt_start i).sub n).add e, ?_, ?_, ?_⟩
    · refine (bill.mono ?_).add (price.mono ?_)
      · unfold Restore.opening
        rw [unit_eq]
        xpay b.z.pos []
      · unfold Restore.opening margin
        rw [unit_eq, x.chance, x.lawful.fee]
        xpay b.c.y.pos [x.lawful.pages]
    · rw [← sub_add_cancel (b.debt _ _ _) (s.R j)]
      exact (bill.mono (by rw [unit_eq]; xpay b.z.pos [])).add (x.receipt i).price
    · rwa [← sub_sub, sub_sub_cancel]

end Account

end Wave
end

/-! ## The ledger -/

section
namespace Wave
open ZoomCalc T.Glide Spool Pict Fees Shuttle
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

/-- Data for solving the ledger with a given harp and glider book. -/
structure Setup (b : House) (C : Choir) (f : Gateway) (q : Glider.Book f) where
  s : Slipway b f
  P : Shelf
  sl : ED.Slate f.road

variable {b : House} {u : Fan.Ash b.active} {C : Choir} {f : Gateway} {q : Glider.Book f}

namespace Setup
variable (e : Setup b C f q)

instance : Nonempty (Setup b C f q) := ⟨{
  s := ⟨0, .stat, 0, fun _ _ => True⟩
  P := fun _ _ => True
  sl := ⟨0⟩ }⟩

def m : Motor f := ⟨e.sl, q, false, b.lamP⟩
def station : Station f := ⟨e.m, C f, b.h.lam⟩

def code : Script e.s := script e.s e.station.y
def path := Script.path e.code
def src (a) := e.s.S (e.path a)
def tankAt (a) (d) := tank (fire a d) (e.src a d)
def ink (a : Rail.Path f) : Program b f := fun d => e.station.wax (fire a d) (e.src a d)
def tokens (j : Rail f) (d : RowID b f) : Tokens f :=
  let x := e.tankAt (fun _ => j) d 0
  ⟨e.m.tail x, e.m.knot x⟩

/-- One sweep for *all* path solves, made from the still-path solves. -/
def sweep : Sweep b f where
  slate := e.s
  run := Script.run e.code
  sheet j := page e.s e.sl (e.path (fun _ => j)) (e.tokens j)

structure Open (u : Fan.Ash b.active) : Prop extends StudioKit u C e.s e.P q e.sl where
  world : Whole f
  clothes : Wardrobe b f

namespace Open
variable {e} (h : e.Open u)
include h

theorem station_ok : e.station.Ready where
  good := h.toUsable
  engine := ⟨h.won, h.slate, h.book.ok.act, h.rings⟩
  soft := h.choir.ready h.toUsable
  world := h.world

variable [RawTheory] [PouchTheory]

theorem play_ok : Production u e.s e.P e.code :=
  h.production h.station_ok.y

variable {a : Rail.Path f} (r : Rail.Ready a) {d : RowID b f}
include r

theorem solve : e.s.Solves (e.code a) (e.path a) := h.play_ok.solve r
theorem inc : e.s.Increment (e.path a) := (h.solve r).1
theorem source : e.s.Source (e.src a) := h.invoice.source (h.inc r)

theorem eqn (hd : d.size ≤ b.blank.cap) :
    e.path a d = e.station.y (fire a d) (e.src a d) :=
  (h.solve r).2 hd

theorem mark : e.s.Increment (e.ink a) :=
  (h.production h.station_ok.wax).accept r (h.source r)

section Path
variable (hd : d.size ≤ b.blank.cap)
include hd

theorem call :
    e.station.Call (.row d) (payload d) (ask e.s d) (fire a d) (e.src a d) :=
  h.station_ok.call (h.battery r d) (h.cut_ok hd ((h.source r).line hd))

theorem lit (t) : Lit e.m (.row d) (payload d) (ask e.s d - f.c.ω) (e.tankAt a d t) :=
  (h.call r hd).lit t

theorem mirror (ℓ t) :
    Lit.Reflected e.m (e.tankAt a d t) (e.tankAt a (b.blank.flip d) t) ℓ := by
  have flip : fire a (b.blank.flip d) = fire a d := funext fun _ => h.rail_flip _ _
  unfold tankAt
  rw [flip]
  exact (h.call r hd).mirror
    (h.cut_flip hd ((h.source r).line ((h.blank_specs.size_flip _).le.trans hd)))
    ((h.source r).real hd) _

/-- The sheet uses a constant control path, but a moving-control launch reads
the same tank at every instant. Joint regularity follows from this identity. -/
theorem mirror_time (t) : e.tankAt (fun _ => a t) d 0 = e.tankAt a d t :=
  (tank_spot (show fire a d t = fire (fun _ => a t) d 0 from rfl)
    (h.play_ok.still r t hd)).symm

theorem knot (t) : (e.sweep.sheet (a t)).knot d = e.m.knot (e.tankAt a d t) :=
  congrArg e.m.knot (h.mirror_time r hd t)

theorem tail (t) : (e.sweep.sheet (a t)).tail d = e.m.tail (e.tankAt a d t) :=
  congrArg e.m.tail (h.mirror_time r hd t)

theorem walk_row : e.sweep.WalkRow a d where
  air := h.stack_air (h.inc r) hd
  rear {x} wx deep t θ θ' v := by
    by_cases bx : x ∈ f.c.box
    · exact h.stack_rear (h.inc r) hd (h.valid.box_pocket bx) deep t θ θ' v
    · exact Matrix.ext fun i j => (h.stack_air (h.inc r) hd i j).off wx bx t v θ θ'
  y {x v} bx t θ := by
    have meter : f.c.InMeter x := f.bed_subset (f.bench_subset bx)
    exact (h.tracked_paid (h.inc r) hd).heard h.world h.valid |>.read meter t θ v
  bg {x v} bx t θ := by
    have meter : f.c.InMeter x := f.bed_subset (f.bench_subset bx)
    rw [show e.sweep.slate = e.s from rfl, h.quiet d t 0 θ θ]
    exact (h.left.base hd).read meter 0 θ v
  knot t := by simp only [h.knot r hd]; exact (h.call r hd).rapid.hol_knot t
  tail t := by simp only [h.tail r hd]; exact (h.call r hd).rapid.hol_tail t
  lift_knot := by simp only [h.knot r hd]; exact (h.call r hd).rapid.lift_knot
  lift_tail := by simp only [h.tail r hd]; exact (h.call r hd).rapid.lift_tail

end Path

local notation "D" => (MI.cap b.blank.cap : Finset (RowID b f))

theorem tails (t j) : e.sweep.tails (a t) j = ∑ d ∈ D, e.m.tail (e.tankAt a d t) j := by
  rw [Sweep.tails, Sheet.tails, Finset.sum_apply]
  exact Finset.sum_congr rfl fun d hd => by rw [h.tail r (MI.mem_cap.mp hd)]

theorem knots (t s i k) :
    e.sweep.knots (a t) s i k = ∑ d ∈ D, e.m.knot (e.tankAt a d t) s i k := by
  simp only [Sweep.knots, Sheet.knots, Finset.sum_apply]
  exact Finset.sum_congr rfl fun d hd => by rw [h.knot r (MI.mem_cap.mp hd)]

theorem paid {p} (earn : ∀ t, e.sweep.Earn (a t) p) :
    Price (margin f p) (e.ink a).eval := by
  refine Race.price_sum («D» := D)
    (J := fun d => e.station.denoys (fire a d) (e.src a d)) h.valid
    (fun _ hd => ⟨_, _, _, (h.call r (MI.mem_cap.mp hd)).wax_race⟩) (fun t => ?_)
  refine Motor.wax_sum_price (m := e.m) h.station_ok.engine
    (fun d hd => ⟨_, _, _, h.lit r (MI.mem_cap.mp hd) t⟩) ?_ ?_ ?_
  · intro i
    rw [star_sum]
    have g := h.blank_specs
    have fw d (hd : d ∈ D) : b.blank.flip d ∈ D :=
      MI.mem_cap.mpr ((g.size_flip d).le.trans (MI.mem_cap.mp hd))
    symm
    exact Finset.sum_nbij' _ _ fw fw (fun d _ => g.flip_twice d) (fun d _ => g.flip_twice d)
      (fun _ hd => (h.mirror r (MI.mem_cap.mp hd) i t).bell.symm)
  · intro s i k
    rw [← h.knots r]
    exact (earn t).2 s i k
  · intro j
    rw [← h.tails r]
    exact (earn t).1 j

omit r [RawTheory] [PouchTheory] in
theorem lambda : b.blank.Λ = e.station.Λ :=
  h.lawful.valid.lambda.trans h.lawful.lam

omit h r [RawTheory] [PouchTheory] in
theorem bench_nonneg {z} (hz : z ∈ f.bench) : 0 ≤ z.2.1 := by
  have bound := hz.2 1 one_pos
  by_contra! neg
  rw [abs_of_neg neg, map_one, one_mul, add_neg_cancel] at bound
  exact (half_pos (show 0 < f.road.center from mon_pos _)).not_ge bound

omit h r [RawTheory] [PouchTheory] in
theorem hard_ne {ℓ : f.register.Label} (d : ℓ.Hard) : ℓ ≠ 0 := by
  rintro rfl; simp [Register.Label.Hard] at d

section Recover
variable [FourierTheory] [ElemTheory] [ArcTheory] [PocketTheory]

omit r in
theorem workshop : Restore.Workshop b f :=
  h.station_ok.workshop h.toAccount h.clothes h.left.meter h.lambda

theorem mute : Mute f (e.s.R (e.path a) - (e.ink a).eval) := by
  rw [Pict.Slate.R, Panel.eval, Panel.eval, ← Finset.sum_sub_distrib]
  refine .sum (fun d hd => ?_)
  replace hd := MI.mem_cap.mp hd
  rw [h.invoice.diagonal (h.inc r) hd, h.eqn r hd]
  exact (h.call r hd).mute h.left.meter h.lambda

theorem start_all (earn : ∀ t, e.sweep.Earn (a t) (42 * b.u)) : Restore.Start b u f :=
  h.start (h.inc r) (h.mark r) (h.mute r) (h.paid r earn)

theorem earnings (recall : Recovery f) {p : ℝ} (hp : p ≤ 42 * b.u)
    (earn : ∀ t, e.sweep.Earn (a t) p) (k) :
    Raw.PriceOn b.roi (p - Sweep.tax f) (e.s.R (e.path a) k) :=
  h.receipt_gain (h.inc r) (h.mark r) (h.mute r) recall hp (h.paid r earn) k

variable {z : Place} (hz : z ∈ f.bench) (t : K)
include hz

theorem hears {ℓ} (tk : f.road.Tickets ℓ) :
    listen f ℓ z (f.road.band ℓ (e.sweep.r a t) z) =
    listen f ℓ z ((∑ d ∈ D, e.m.wax (e.tankAt a d t) ℓ) z) := by
  have l := h.mute r ℓ tk t z hz.1 (bench_nonneg hz)
  rw [sound_sub, sub_eq_zero, Panel.eval, sound_sum] at l
  refine l.trans ?_
  rw [Finset.sum_apply]
  change _ = ears f ℓ z _
  rw [map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [sound, ink, (h.call r (MI.mem_cap.mp hd)).wax_band tk t hz.1]
  rfl

theorem pin (j) :
    let ℓ := Motor.pin f j
    Glider.lightTest (f.road.band ℓ (e.sweep.r a t) z) =
      Glider.lightTest (q.mark false ℓ (e.sweep.tails (a t) j) z) := by
  intro ℓ
  have g : ℓ.Gliding := ⟨rfl, rfl, by simp [ℓ, Motor.pin]⟩
  have tk : f.road.Tickets ℓ :=
    Road.allowed_primary (R := f.road) j 1
      (show 0 < f.c.m.v 241.48 from f.c.m.pos (by decide +kernel))
  have v := h.hears r hz t tk
  have ne : ℓ ≠ 0 := fun eq => Motor.no_glide (eq ▸ g)
  have nh : ¬ ℓ.Hard := fun run => Motor.skip g ⟨tk, run⟩
  rw [listen, ite_eq_right ne, ite_eq_right nh, Motor.wax_sum_gl g] at v
  rw [h.tails r]
  exact v

theorem note (i : f.Carrier) {k : ℤ} (nk : k ≠ 0) :
    let ℓ : f.register.Label := .note i k
    f.road.Tickets ℓ →
    (ED.gauge f.c false z).test (f.road.band ℓ (e.sweep.r a t) z -
      ∑ s, ED.echo f.road ℓ s (e.sweep.knots (a t) s i k) z) = 0 := by
  intro ℓ tk
  have hard : ℓ.Hard := Or.inr (by simp [ℓ, nk])
  have run : Motor.Run f ℓ := ⟨tk, hard⟩
  have v := h.hears r hz t tk
  rw [← sub_eq_zero, ← listen_sub,
    Motor.wax_sum_ed (m := e.m) h.station_ok.engine run,
    listen, ite_eq_right (hard_ne hard), ite_eq_left hard,
    show ℓ.side = false by simp [ℓ, Register.Label.side], Finset.sum_apply] at v
  simp_rw [h.knots r]
  exact v

omit hz

theorem walk (recall : Recovery f) : e.sweep.Walk q a where
  inc := h.inc r
  row := h.walk_row r
  earn _ := h.earnings r recall
  test_pin t j _ hz := h.pin r hz t j
  test_note t i _ _ hz := h.note r hz t i

end Recover

omit r
variable {j : Rail f} (v : j.Funded)
include v

section Tickets
variable (hd : d.size ≤ b.blank.cap) {ℓ : f.register.Label}
include hd

local notation "x" => e.tankAt (fun _ => j) d 0
local notation "sht" => e.sweep.sheet j

omit h v hd [RawTheory] [PouchTheory] in
theorem knot_zero (s i) : (sht).knot d s i 0 = 0 := by
  change e.m.endz x (.note i 0) s = 0
  rw [show Register.Label.note (r := f.register) i 0 = 0 by ext <;> simp,
    Motor.endz, ite_eq_right Motor.run_empty]; rfl

theorem seals : (sht).Seals d := by
  have l := h.lit v.ready hd 0
  have z := (h.call v.ready hd).rapid
  refine {
    tail _ := l.rings_bell.beats
    knot := ?_
    lift_tail := without_expected_type LiftsOn.post (U := Set.univ)
      (.pair (.const 0) .id) z.lift_tail
    lift_knot := without_expected_type LiftsOn.post (U := Set.univ)
      (.pair (.const 0) .id) z.lift_knot
    address := ?_
    load := ?_ }
  · intro s i n
    by_cases hn : n = 0
    · rw [hn, knot_zero]; exact Rail.trace0
    · exact (l.ends s).trace hn rfl
  · intro s i n ne
    have hn : n ≠ 0 := by rintro rfl; exact ne (knot_zero _ _)
    have p := l.endz_paid (ℓ := .note i n) (s := s) ne
    exact Wage.address hn p.1 p.2
  · intro i ne
    have p := l.bell_paid (ℓ := .primary i 1) ne
    exact ⟨Wage.pin_load p.1, p.2⟩

theorem source_eq (tk : ℓ ∈ slots f) : f.bench.EqOn ((sht).sl d ℓ) ((x).b ℓ) :=
  fun _ hz => (h.call v.ready hd).fuel_band tk 0 hz.1 (bench_nonneg hz)

variable [FourierTheory] [ElemTheory]
open Classical

theorem y_eq (tk : f.road.Tickets ℓ) :
    f.bench.EqOn ((sht).yl d ℓ)
      (if 0 = ℓ then Harp.note f (C f (e.src (fun _ => j) d)) 0 else e.m.y x ℓ) := by
  change f.bench.EqOn (f.road.band ℓ (cov f (e.path (fun _ => j) d) 0)) _
  rw [h.eqn v.ready hd]
  exact ((h.call v.ready hd).y_band tk 0).mono f.bench_subset

theorem soft :
    f.bench.EqOn ((sht).yl d 0) (Harp.note f (C f (e.src (fun _ => j) d)) 0) := by
  have e := h.y_eq v hd (ℓ := 0) (.zero _)
  rwa [ite_eq_left rfl] at e

theorem ed (tk : f.road.Tickets ℓ) (hard : ℓ.Hard) :
    ∃ G, (sht).TicketED j d ℓ G := by
  have run : Motor.Run f ℓ := ⟨tk, hard⟩
  have ne := hard_ne hard
  refine ⟨_, (h.lit v.ready hd 0).input run, h.source_eq v hd ⟨tk, ne⟩, ?_, ?_⟩
  · have E := h.y_eq v hd tk
    rw [ite_eq_right (Ne.symm ne), Motor.y, ite_eq_left run] at E
    exact E
  · rintro i k rfl s
    change e.m.endz x _ s = _
    rw [Motor.endz, ite_eq_left run]
    rfl

theorem gl (tk : f.road.Tickets ℓ) (g : ℓ.Gliding) :
    (sht).Glide q j d ℓ := by
  have l := h.lit v.ready hd 0
  have ne : ℓ ≠ 0 := by rintro rfl; exact Motor.no_glide g
  have src : (sht).gli d ℓ = (x).b ℓ := by
    funext z
    by_cases hz : z ∈ f.bench
    · rw [Sheet.gli, Set.indicator_of_mem hz]
      exact h.source_eq v hd ⟨tk, ne⟩ hz
    · rw [Sheet.gli, Set.indicator_of_notMem hz]
      symm
      by_contra nz
      exact hz ((l.source _).glider h.valid h.won g nz)
  constructor
  · rw [src]; exact l.ask g
  · rw [src]
    have E := h.y_eq v hd tk
    rw [ite_eq_right (Ne.symm ne), Motor.y, ite_eq_right (Motor.skip g), ite_eq_left g] at E
    exact E
  · rintro i rfl
    rw [src]
    change e.m.bell x _ = _
    rw [Motor.bell, ite_eq_left g]
    rfl

omit [FourierTheory] [ElemTheory] in
theorem conj (s i k) :
    (e.tokens j (b.blank.flip d)).knot s i (-k) = star ((e.tokens j d).knot s i k) := by
  change e.m.endz (e.tankAt _ _ _) (.note i (-k)) s = star (e.m.endz x _ s)
  rw [← Register.Label.neg_note, (h.mirror v.ready hd _ _).endz]
  rfl

end Tickets

variable [FourierTheory] [ElemTheory] [ArcTheory]

theorem notes :
    ProgramNotes u C e.s e.P q e.sl j (e.path (fun _ => j)) (e.tokens j) where
  toStudioKit := h.toStudioKit
  funded := v
  tape_ok := h.toAccount.tape h.world (h.inc v.ready)
  bg hd := (h.tracked_bg hd).color h.world h.valid .cov 0
  y hd := (h.tracked_paid (h.inc v.ready) hd).color h.world h.valid .cov 0
  S hd := (h.tracked_paid (h.source v.ready) hd).color h.world h.valid .den 0
  soft hd := h.soft v hd
  ed hd := h.ed v hd
  gl hd := h.gl v hd
  seals hd := h.seals v hd
  mirror hd := h.conj v hd

omit v
variable [PocketTheory] [Bare.Theory] [Pouch.BareTheory] [TransferTheory] [FilterTheory]

theorem valid_sweep (recall : Recovery f) : e.sweep.Valid u q where
  dusk := h.toDusk
  compat := h.toCompatible
  won := h.won
  prepped := h.book
  calendar := h.calendar
  plan := h.plan
  cost := h.cost
  base _ _ _ _ _ := h.quiet ..
  tape hd a := (h.air hd a).2.1
  walk r := h.walk r recall
  printed v := (h.notes v).printed rfl

end Open

end Setup

abbrev Factory (b : House) (C : Choir) := (f : Gateway) → (q : Glider.Book f) → Setup b C f q
def Factory.supply (l : Factory b C) : Supply b := fun f q => (l f q).sweep

structure Online (u : Fan.Ash b.active) (l : Factory b C) : Prop where
  dusk : Dusk b u
  open_at {f : Gateway} {q} :
    Compatible b u f → f.Won → q.OK (op b f) → (l f q).Open u

namespace Online

variable [FourierTheory] [ElemTheory] [ArcTheory] [RawTheory] [PouchTheory]
variable [PocketTheory] [Bare.Theory] [Pouch.BareTheory] [TransferTheory] [FilterTheory]

variable {l : Factory b C} (h : Online u l)
include h

theorem license [Block] [Recover] : License b u l.supply where
  dusk := h.dusk
  valid c w o :=
    let k := h.open_at c w o
    k.valid_sweep (recovery k.toUsable)
  accord v v' a a' shoot :=
    ((h.open_at v.compat v.won v.prepped.ok).notes a).accord
      ((h.open_at v'.compat v'.won v'.prepped.ok).notes a') shoot

omit [Bare.Theory] [Pouch.BareTheory] [TransferTheory] [FilterTheory] in
theorem support (c : Compatible b u f) (w : f.Won) (o : q.OK (op b f))
    {j : Rail f} (a : j.Funded) (earn : (l.supply f q).Earn j (42 * b.u)) :
    ∃ s P, Account b u f s P ∧ Restore.Workshop b f ∧ Restore.Start b u f :=
  let k := h.open_at c w o
  ⟨_, _, k.toAccount, k.workshop, k.start_all a.ready (fun _ => earn)⟩

end Online

end Wave
end

/-!
# Issuing and redeeming a wave solver license

## The boarding voucher

On the small junction bay there are

* sufficiently generous *whole-field* widths even in the presence of
  splitting waves;
* exact spectator periods on the coarse clock and independence of the
  rotation variable in sky slot 1.

For the latter, use dormancy on the quiet side and distance from all gliding
halos; only D leaves may remain active. This argument is applied to the
whole final bank, not just to nonlinear products up to some small degree.
We restrict the controller slots, re-index and close under Hull to obtain
a voucher as used in the junction interface.
-/

section
open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

namespace Gateway.Usable
variable [FourierTheory]
variable {f : Gateway} (h : f.Usable)
include h

/-- On the quiet side the field has no dependence on the axial sky
coordinate; its other sky periods use the *coarse* clock. -/
theorem quiet {u : K4} (hu : u ∈ f.c.box) (q : f.road.Quiet (u 2))
    {n : ℕ} {g : Road.Song} (hg : f.road.Hears n g) (hn : n ≤ f.c.wall)
    (dorm : f.road.Extra (fun i _ x => f.road.Dorm i (x 2)) g)
    {α : Sky} (r : Round f.c.y.time.coarse f.c.y.time.slow (α 2) (α 0))
    (θ : K) (a : Sky) :
    g (f.road.point θ (a + α) u) = g (f.road.point θ a u) := by
  obtain ⟨_, t⟩ := h.valid.time
  let s := α - Pi.single 1 (α 1)
  have s₀ : s 0 = α 0 := by simp [s]
  have s₁ : s 1 = 0 := by simp [s]
  have d : f.road.Deck s :=
    ⟨by simp [s₁, Turn],
      by simpa [s] using r.coarsen t.coarse_pos t.coarse_div⟩
  have e : g (f.road.point θ (a + α) u) =
      f.road.loop g θ (a + s) u (α 1 / (2 * K.pi), 0) := by
    rw [Road.loop, Road.scroll_point]
    simp only [mul_zero, add_zero]
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) K.pi_pos.ne')]
    simp only [s, add_assoc, sub_add_cancel]
  let c := h.won.chamber (f.c.place a u)
  rw [e, (hg.offdeck h.won.keyed hu hn θ a d).expand c hn,
    hg.expand hu _ _ c hn]
  refine Finset.sum_congr rfl fun i hi => ?_
  have live := c.mem.mp hi
  have G : i.G = 0 := Finsupp.ext fun j => not_ne_iff.mp fun ne =>
    halo_not_quiet h.won.good h.valid.room (live.halo ne) q
  have turn : Turn (f.road.tone i * α 0) :=
    (r.coarsen t.coarse_pos (h.won.tone_coarse h.valid G)).fast
  have w := hg.sings.deck live.toAllowed hu d θ a
  have ph : KC.phase (-(f.road.phase i (a+s) u)) = KC.phase (-(f.road.phase i a u)) := by
    have j := IntK.wave_eq_one turn
    rw [KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')] at j
    rw [Road.phase_shift, s₁, mul_zero, add_zero, s₀,
      neg_add, ← sub_eq_add_neg, KC.phase_sub, j, div_one]
  simp only [Road.env, ph] at w
  change _ • f.road.proj g i (f.road.point θ (a + s) u) = _
  rw [mul_left_cancel₀ (KC.phase_ne_zero _) w]
  by_cases z : f.road.proj g i (f.road.point θ a u) = 0
  · rw [z, smul_zero]
  have E := (dorm live.toAllowed hu z).out q
  have freq : f.road.freq i = 0 := by
    have hz : f.road.freqS.d = 0 := funext fun l => (h.won.rays l).freq
    simp [Road.freq, Score.read, G, E, hz]
  simp [waveZ, pairZ_prod, Road.pairFreq, freq]

end Gateway.Usable

namespace Chance
variable (c : Chance)

abbrev boarding : J.Params := ⟨c.m, c.f, c.y.year.f_pos⟩
abbrev pass := Pass.board c.boarding c.d.a c.y.time.coarse c.y.time.slow

theorem price_bay {x} (hx : x ∈ c.pass.zone) : Price c.ω x := by
  rcases le_total 0 x with h|h
  · have hle : c.ω ≤ c.boarding.fy (0.32 * c.boarding.w) := by
      dsimp [boarding, J.Params.fy, J.Params.w, J.Params.v]
      eprice [c.y.pos]
    exact ((ExactPrice.mon _).price.mono hle).of_le h hx.2
  · have neg := c.a_exact.price.of_le (neg_nonneg.mpr h)
      ((neg_le_neg hx.1).trans (by linarith only [c.a_pos]))
    simpa using neg.neg.mono (show c.ω ≤ _ by eprice [c.y.pos])

namespace Valid
variable {c} (v : c.Valid)
include v

theorem box_bay {u : K4} (hx : u 2 ∈ c.pass.zone) : u ∈ c.box := by
  rw [v.box_iff, Frame.wake_iff _ v, Frame.base]
  refine ⟨(c.price_bay hx).mono (by eprice [c.y.pos]), .of_le ?_⟩
  have h : 1e4 * c.d.a ≤ c.emitFloor (u 3) := (c.emit.floor_bounds v _).1
  change -(u 2) ≤ 1e-6 * c.emitFloor (u 3)
  exact (neg_le_neg hx.1).trans (by linarith only [c.a_pos, h])

theorem taper_bay {x X} (h : ExactPrice X (max x c.d.a)) (y : K) :
    c.taperPrice x y ≤ X := by
  have t : 1e4 * c.d.a ≤ c.emitFloor y := (c.emit.floor_bounds v _).1
  exact ((v.taper_exact x y).price.of_le (c.a_pos.le.trans (le_max_right _ _))
    (max_le_max le_rfl (by linarith only [t, c.a_pos]))).le h.low

end Valid

abbrev bayFee := 4 * c.Hfreq

theorem bay_turn : c.bayFee ≤ c.pass.turn := by
  change _ ≤ c.f * (c.m.v 231 : ℝ)⁻¹
  eprice [c.y.pos]

theorem bay_depth : c.pass.turn ≤ c.pass.depth := by
  change c.f * (c.m.v 231 : ℝ)⁻¹ ≤
    c.f * ((c.m.v 230.65 : ℝ)⁻¹ + 0.09 * (c.m.v 230.75 : ℝ)⁻¹)
  eprice [c.y.pos]

theorem bay_unpocket {q q' : K4} {X} (v : c.Valid)
    (h : q' ∈ ZoomCalc.box (c.pass.width X) q) :
    c.b.unpocket q' ∈ disc c.bayFee (c.b.unpocket q) ∧
      c.b.unpocket q' 2 ∈ disc (X + c.zeta) (c.b.unpocket q 2) := by
  have pa : Price 0 c.b.a := Price.one.of_le v.regular.a.pos.le v.regular.a_le
  have d := h 2
  change High (max c.pass.depth (X + c.pass.tilt)) _ at d
  have u : High (max c.pass.depth (X + c.zeta))
      (c.b.unpocket q' 2 - c.b.unpocket q 2) := by
    have : c.pass.tilt = c.zeta := (div_eq_mul_inv _ _).symm
    rw [← this]
    change High _ (c.b.a * (_ - c.b.pdag) - c.b.a * (_ - c.b.pdag))
    rw [← mul_sub, sub_sub_sub_cancel_right]
    simpa using pa.mul_high d
  refine ⟨high_pi_iff.mpr fun i => ?_, u.mono (le_max_right _ _)⟩
  have lo : c.bayFee ≤ c.pass.turn - 2 * geo c.y := by
    change _ ≤ c.f * (c.m.v 231 : ℝ)⁻¹ - _
    eprice [c.y.pos]
  fin_cases i
  · change High _ (q' 0 / _ / _ - q 0 / _ / _)
    rw [← sub_div, ← sub_div]
    apply High.mono _ lo
    simpa using! ((h 0).div v.red_exact.low).div v.unit_low
  · change High _ (q' 1 * _ / _ - q 1 * _ / _)
    rw [← sub_div, ← sub_mul]
    apply High.mono _ lo
    simpa using! ((h 1).mul_price (show Price 0 (3 : K) by zprice [])).div v.unit_low
  · exact u.mono ((c.bay_turn.trans c.bay_depth).trans (le_max_left _ _))
  · change High _ (q' 3 * _ - q 3 * _)
    rw [← sub_mul]
    apply High.mono _ c.bay_turn
    simpa using! (h 3).mul_price pa

theorem hol_unpocket {S : Set K4} : Hol c.b.unpocket S := by
  apply hol_pi_iff.mpr
  have i := Hol.id (U := S)
  simp only [Ann.unpocket, Ann.x, div_eq_mul_inv]
  intro j; fin_cases j
  · exact ((i.apply _).mul (.const _)).mul (.const _)
  · exact ((i.apply _).mul (.const _)).mul (.const _)
  · exact (Hol.const _).mul ((i.apply _).sub (.const _))
  · exact (i.apply _).mul (.const _)

theorem Valid.pass_chart [ArcTheory] {c : Chance} (v : c.Valid) (q : K4)
    (hq : c.b.x (q 2) ∈ c.pass.zone) (X) :
    Hol c.b.chart (ZoomCalc.box (c.pass.width X) q) := by
  have hu : c.b.unpocket q ∈ c.box := v.box_bay hq
  have f := (Geo.Spring.chart v.regular).hol _ (v.box_pocket hu)
  refine (f.comp c.hol_unpocket (fun _ hx =>
    disc_anti (by eprice [c.y.pos]) (c.bay_unpocket v hx).1)).congr fun q' _ => ?_
  exact congrArg c.b.chart (v.regular.pocket_unpocket q')

end Chance

namespace Gateway
variable {f : Gateway}

theorem bay_quiet {x} (hx : x ∈ f.c.pass.zone) : f.road.Quiet x := by
  have d : Price f.c.outletRate (x + mon f.c.outletRate) :=
    ((f.c.price_bay hx).mono (by eprice [f.c.y.pos])).add (.mon _)
  left
  exact le_sub_iff_add_le.mpr (by
    have lt := (d.high (by eprice [f.c.y.pos])).abs_lt
      (ExactPrice.mon (f.c.ω * 0.275)).low
    rw [abs_of_pos (mon_pos _)] at lt
    exact (le_abs_self _).trans lt.le)

namespace Usable
variable (h : f.Usable) {q : K4} {X : ℝ} {a : Sky}
include h

theorem bay_slab (hz : f.c.b.x (q 2) ∈ f.c.pass.zone)
    (hx : ExactPrice X (max (f.c.b.x (q 2)) f.c.d.a))
    {z} (hz' : z ∈ f.c.pass.box X a q) :
    (z.1, f.c.b.unpocket z.2) ∈ (f.road.width .regular (f.c.b.unpocket q)).slab
      a (f.c.b.unpocket q) := by
  let u := f.c.b.unpocket q
  obtain ⟨dq, dx⟩ := f.c.bay_unpocket h.valid hz'.2
  have hu : u ∈ f.c.box := h.valid.box_bay hz
  have dt := high_pi_iff.mp (mem_disc.mp dq)
  have ang := h.valid.angular_le f.center270 hu.2
  have t : 2 * f.c.η ≤ f.c.bayFee := by eprice [f.c.y.pos]
  have s : f.c.η ≤ f.c.pass.turn := le_trans (by eprice [f.c.y.pos]) f.c.bay_turn
  refine ⟨disc_anti s hz'.1, (dt 0).mono t, (dt 1).mono t, ?_,
    (dt 3).mono (ang.trans (by eprice [f.c.y.pos]))⟩
  let p := f.c.normalWidth f.center .regular (u 2)
  let p' := f.c.taperPrice (u 2) (u 3) + f.c.zeta
  change _ ∈ disc (max p p') _
  rcases le_total p' p with l | l
  · rw [max_eq_left l]
    exact (dt 2).mono ((h.valid.normal_le _ _ _).trans (by eprice [f.c.y.pos]))
  · rw [max_eq_right l]
    exact disc_anti (by unfold p'; gcongr; exact h.valid.taper_bay hx _) dx

theorem bay_eval {z} (hz : z ∈ f.c.pass.box X a q) :
    eval f.c 0 z.1 (f.c.b.unpocket z.2) ∈
      disc f.brush (eval f.c 0 a (f.c.b.unpocket q)) := by
  obtain ⟨dq, -⟩ := f.c.bay_unpocket h.valid hz.2
  have dt := high_pi_iff.mp (mem_disc.mp dq)
  have r : f.brush ≤ f.c.bayFee := by eprice [f.c.y.pos]
  have t := r.trans f.c.bay_turn
  have da := high_pi_iff.mp ((mem_disc.mp hz.1).mono t)
  rw [mem_disc, high_prod_iff, high_prod_iff, high_prod_iff, high_prod_iff, high_prod_iff]
  simp only [eval, Chance.place, Prod.fst_sub, Prod.snd_sub,
    h.valid.regular.pocket_unpocket, sub_self, add_sub_add_comm]
  exact ⟨.zero, ((hz.2 1).mono t).add (da 1), ⟨((hz.2 0).mono t).add (da 0), da 2⟩,
    (dt 2).mono r, (dt 3).mono r⟩

theorem line [FourierTheory] [ArcTheory] [ElemTheory]
    {n : ℕ} {g : Road.Song} (hg : f.road.Hears n g) (hn : n ≤ f.c.wall)
    (dorm : f.road.Extra (fun i _ x => f.road.Dorm i (x 2)) g) (θ) :
    f.c.pass.Line f.c.b f.c.d.a (fun z => g (θ, z)) := by
  intro q hz
  let u := f.c.b.unpocket q
  have hu : u ∈ f.c.box := h.valid.box_bay hz
  have eq (q a) : (θ, a, f.c.b.chart q) = f.road.point θ a (f.c.b.unpocket q) :=
    Prod.ext rfl (Prod.ext rfl (congrArg f.c.b.chart (h.valid.regular.pocket_unpocket q).symm))
  constructor
  · intro a α r
    simp only [eq]
    exact h.quiet hu (bay_quiet hz) hg hn dorm r θ a
  · intro X hx a
    simp only [eq]
    have T : Hol (fun x => (x.1, f.c.b.unpocket x.2)) (f.c.pass.box X a q) :=
      Hol.id.fst.pair ((f.c.hol_unpocket (S := Set.univ)).comp Hol.id.snd fun _ _ => trivial)
    refine h.reassemble hg hu hn T (fun _ => h.bay_slab hz hx) ?_ θ
    intro i hi
    refine (hol_phase (f.road.phase i a u)).comp
      ((h.phase hu le_rfl hi).comp T fun _ => h.bay_slab hz hx) fun z hz' => ?_
    rw [← arg_eval, ← arg_eval]
    exact h.high_arg (h.active_rig hu le_rfl hi) (h.bay_eval hz')

end Usable
end Gateway

namespace Wave.Account
open Pict Fees
variable {b : House} {u : Fan.Ash b.active} {f : Gateway}
variable {s : Slipway b f} {P : Shelf} (x : Account b u f s P)

private theorem board_high {a} (h : a ≤ ceiling b) : a * ceiling b ≤ high b := by
  refine (Nat.mul_le_mul_right _ h).trans ?_
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  xpay []

omit [Request] [Design] [Forecast] in
private theorem θ_lift (θ : K) (_ : Unit) : Lifts (pack 0 θ) :=
  ((LiftsOn.const 0).pair ((LiftsOn.const θ).pair LiftsOn.id)).post lift_pack

include x

theorem board_bank : b.active.air.Bank lens (ceiling b) (fold P (ceiling b)) where
  sound := x.bank.charge _ (by rw [MI.size_zero, zero_mul])
    (by intros; rw [MI.size_add, add_mul]) (MI.down_size _) fun _ hd => board_high hd
  mono h hh := x.bank.raise (Nat.mul_le_mul_right _ (MI.size_mono h)) (board_high hh)

variable [HullTheory]

theorem θ_bank (θ : K) :
    b.active.air.Bank Prod.snd (ceiling b)
      ((fold P (ceiling b)).pull id (fun _ => pack 0 θ)) where
  sound := x.board_bank.sound.pull id (θ_lift θ) ((x.lawful.mint .fan).clear mild_sky)
  mono h hh _ z := Hull.mono z fun _ ⟨g, a, hg⟩ => ⟨g, x.board_bank.mono h hh a, hg⟩

theorem θ_mem {g} (hg : P (tick (ceiling b)) g) (θ) :
    ((fold P (ceiling b)).pull id (fun _ => pack 0 θ)) (MI.basis ())
      (Strip.pull id (fun _ => pack 0 θ) g) := by
  apply x.board_bank.sound.mem_pull id (θ_lift θ)
  · change _ ≤ ceiling b
    simp
    exact b.c.m.pos (by decide +kernel)
  · simpa [fold] using hg

theorem θ_owns {g v} (h : Fund b u f (ceiling b) g v) (θ) :
    Ledger.Owns ((fold P (ceiling b)).pull id (fun _ => pack 0 θ))
      (wind b.active g v ![θ,0]) id (ceiling b) where
  toBank := x.θ_bank θ
  met i j := by
    simp only [id_eq, h.bed.metric]
    exact x.θ_mem (x.tape_metric (ceiling_le b) (houseSize_le b) h i j) θ
  pro i := by
    simp only [id_eq, h.voice.program]
    exact x.θ_mem (x.tape_receipt (ceiling_le b) h i) θ

variable [ArcTheory] [ElemTheory] [FourierTheory]

theorem voucher {g v} (h : Fund b u f (ceiling b) g v) (θ) :
    ∃ l, b.c.pass.Voucher b.c.b b.c.d.a id (wind b.active g v ![θ,0]) l := by
  have stop : b.c.pass.stop = ceiling b := congrArg b.c.m.v (show (241.40 : ℚ) = 241.4 by norm_num)
  refine ⟨_, stop.symm ▸ x.θ_owns h θ, fun {d F} hd hf => ?_⟩
  rw [stop] at hd hf
  refine Pass.line_hull _ (fun q hx X _ => x.lawful.chance.pass_chart q hx X) () hf ?_
  rintro _ ⟨g', a, rfl⟩ -
  obtain ⟨L, air⟩ := x.stock_air (by rw [tick_size]; exact board_high hd) a
  rw [tick_size] at air
  rw [← x.chance]
  exact x.toUsable.line
    ⟨air.sings 0, ((LiftsOn.const 0).pair LiftsOn.id).post (lift_slice L)⟩
    ((board_high hd).trans x.high_wall) (air.dorm 0) θ

end Wave.Account
end

/-! ## The clearing guarantee -/

section
namespace Wave
open ZoomCalc T.Glide Spool Pict
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast]

/-- Low solver with earnings cover. -/
class Burst [Block] [Zoom] : Prop where
  burst {b : House} {u : Fan.Ash b.active} : Equipped b u →
    ∃ L, License b u L ∧
      ∀ {f : Gateway} {q j}, Compatible b u f → f.Won → q.OK (op b f) → j.Funded →
        (L f q).Earn j (42 * b.u) →
        ∃ s P, Account b u f s P ∧ Restore.Workshop b f ∧ Restore.Start b u f

open Stage Silo J.Trainer

namespace Account
open J J.Ride

variable [Zoom] {b : House} {u : Fan.Ash b.active} {f : Gateway}
  {s : Slipway b f} {P : Shelf} (x : Account b u f s P)
include x

theorem stretch {X} (hx : b.h.level X ∈ Set.Icc b.goal (bay b.toPurse)) :
    X ∈ Fan.frameShelf b.c := by
  have hi : High (2 * b.c.db) (bay b.toPurse) :=
    (Price.mon _).high (by
      change _ < b.c.f * (0.32 * (b.c.m.v 230.75 : ℝ)⁻¹)
      eprice [b.c.y.pos])
  have lt := hi.abs_lt b.c.L_exact.low
  rw [abs_of_pos b.c.L_pos] at lt
  constructor
  · exact le_trans (by linarith only [b.c.L_pos]) (x.lawful.goal_pos.le.trans hx.1)
  · exact hx.2.trans ((le_abs_self _).trans (lt.le.trans (by linarith only [b.c.L_pos])))

theorem issue [HullTheory] [ArcTheory] [ElemTheory] [FourierTheory] [RawTheory]
    {g v} (h : Fund b u f (ceiling b) g v)
    (p : ∀ k X, X ∈ b.roi → Price (b.tier 0.47 X) (b.sur g v k X)) :
    ∃ w, Daybreak b u f w ∧ ∀ θ, Passage b (w θ) := by
  have day := x.daybreak h p (by
    refine (x.lawful.call h.bed h.voice).page_script x.lawful (x.cash_active le_rfl) ?_ ?_
    · intro i j
      rw [fold, tick_size, one_mul]
      exact x.tape_metric (ceiling_le b) (houseSize_le b) h i j
    · intro i
      rw [fold, tick_size, one_mul]
      exact x.tape_receipt (ceiling_le b) h i)
  refine ⟨_, day, fun θ => ⟨?_, ?_⟩⟩
  · unfold Ride.pass
    rw [x.lawful.dial]
    exact x.voucher h θ
  · intro X hx
    rw [← Wind.metric_zero]
    exact (day.ga θ 0 X (x.stretch hx)).mono (by
      change b.c.f * b.c.m.v 231.94 ≤ _
      eprice [b.c.y.pos])

end Account
variable [Block] [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Stage.Script] [Cast] [NomNext] [J.Anchor.Oracle] [Lease]

theorem salute [HullTheory] [ArcTheory] [ElemTheory] [FourierTheory] [RawTheory]
    [∀ [Zoom], Burst] [Restore.Board] : Salute where
  begin d := by
    obtain ⟨L, license, backing⟩ := Burst.burst d
    refine ⟨L, license, ⟨?_⟩⟩
    intro f q j compat won book paid earn
    obtain ⟨_, _, x, shop, start⟩ := backing compat won book paid earn
    obtain ⟨_, _, h, p⟩ := Restore.Board.settle rfl x shop start
    exact x.issue h p

end Wave
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Wave.salute

section
namespace Wave
open ZoomCalc T.Glide Spool Pict
open scoped Matrix FastAdd
variable [Request] [Design] [Forecast] [Block] [Zoom]

variable [FourierTheory] [ElemTheory] [ArcTheory] [PouchTheory] [PocketTheory]
variable [Shuttle.Theory] [Rivet] [ED.Theory] [Stockroom] [Pict.Ledger]

omit [Block] in
theorem place_setup {b : House} {u} (d : Equipped b u)
    {C} (choir : Harp.Session b.h.lam C)
    {f : Gateway} (c : Compatible b u f) (w : f.Won)
    {q} (ok : q.OK (op b f)) : ∃ e : Setup b C f q, e.Open u := by
  have k := usable (c.chance ▸ d.lawful.chance) w ok.geometry
  obtain ⟨s, P, stores⟩ := Stockroom.stock d c k
  have a : Account b u f s P := ⟨d, c, k, stores, Pict.Ledger.account d.lawful⟩
  have prepped : Prepped f b.lamP q := ⟨k, k.benched, by simp, d.lamPocket_price.ofK, ok⟩
  obtain ⟨sl, slate⟩ := ED.Theory.slate k prepped.price prepped.real
  have world := Shuttle.whole k
  exact ⟨⟨s, P, sl⟩, {
    toAccount := a
    left := a.left world
    book := prepped
    sharp := ED.Theory.sharp k prepped.price
    rings := ED.Theory.rings k
    clothes := Stockroom.wardrobe d c k
    choir
    slate
    world }⟩

variable [Recover] [Harp.Theory] [Bare.Theory] [Pouch.BareTheory] [RawTheory]
variable [TransferTheory] [FilterTheory]

/-- Assemble one choir over all layout reloads. -/
theorem burst : Burst where
  burst {b u} d := by
    obtain ⟨C, choir⟩ := Harp.Theory.hold _ d.lawful.lam_price
    let l : Factory b C := fun _ _ => Classical.epsilon fun e => e.Open u
    have h : Online u l :=
      ⟨d.toDusk, fun c w o => Classical.epsilon_spec (place_setup d choir c w o)⟩
    exact ⟨_, h.license, fun c w o => h.support c w o⟩

end Wave
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Wave.burst

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
