module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Captain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Shimmer through the private crossover

* Short arc recovery (`shape_child`)
* Coastal movement (`short`)
* Full set of gauge checks (`glint`), including
  the hard phase check at core exit

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Post

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KBnd KArith

/-!
## Small motion from the pocket

Through a stage point on the shore, lift nearby pocket positions to
the stage; follow for short affine times and drop to the pocket again.
We get a displacement, regular with a good (not adaptive) width.
We use it to pass back the coastal probes, under short edge motions
with source cut off in depth (`short`). At the relevant child the
probe widths are adaptive again; this recovery uses analytic gain
for displacement differences (`shape_child`).

-/

section

open ZoomCalc Silo Silo.Tabs

open Luma Split Bow Duhamel Glide Stage Stage.Scenario Fill Fill.Birth Tower
open scoped Matrix

open Silver (zVal Z brass pewter)

-- Internal proofs in a fixed camera context.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
  [Script] [Ridge] [Loop] [Net] [Relay.Press] [Engine]
  [Desk] [Desk.Compact] [Scenario]
  [Keel] [GenericTheory] [ArcTheory]
  [ElemTheory] [FourierTheory] [Duhamel.Solver] [IntegrationTheory]
  [TransferTheory] [FilterTheory]
  [Relay.Lens.Theory] [DSL.ChartTheory]
  [Cap] [Echo] [Loop.Layout] [Forecast.Ready]

variable (k : Post)

abbrev breadth : ℝ := s 476.85
abbrev yard : ℝ := s 476.82

theorem yard_width : k.b.width ≤ yard := k.width.trans (by zprice [])

theorem yard_send : k.b.w ≤ yard := k.b.width_w.trans k.yard_width

include k

theorem reg_pocket : ann.Regular pewter := k.home.weight.regular

theorem off {z} (h : k.b.On z) (w : High pewter (k.layer z)) :
    ¬ Luma.Ring (k.b.Z z.2) := by
  have u := w.abs_lt k.home.weight.low_quiet
  change _ < |ann.quiet| at u
  rw [abs_of_pos k.home.quiet_pos] at u
  intro r
  refine (not_le.mpr ((le_abs_self _).trans_lt u)) ?_
  change _ ≤ ann.level (k.b.send z.2)
  rw [← k.lamp (by kbnd [h.small])]
  exact (k.cup.core k.home r.price _ _).1

def run (z : Here) (t : K) := k.b.atTime z (k.b.time z + t)

theorem stay (z) : k.run z 0 = z := by rw [run, add_zero, now]

theorem run_disc {z z' t} {r : ℝ} (k' : k.b.width ≤ r) (h : z' ∈ disc r z) (w : t ∈ disc r (0:K)) :
    k.run z' t ∈ disc r z := by
  have b := k.b.back_stable k' (mem_disc.mp h)
  have c : High r (k.b.time z'+t-(k.b.time z + 0)) := by
    rw [add_sub_add_comm]
    exact (b.apply 3).add w
  have a := at_close k' h c
  rw [add_zero, now] at a
  exact a

theorem run_hol (z) :
    Hol (Function.uncurry k.run) (disc yard (z,0)) := by
  rw [disc_prod]
  refine (k.b.at_hol z (k.b.time z + 0)).comp
    (Hol.id.fst.pair (Hol.add ?_ Hol.id.snd)) ?_
  · exact ((k.b.astern_hol z).apply 3).comp Hol.id.fst
      (fun _ h => disc_anti k.yard_width h.1)
  intro p h
  apply disc_anti k.yard_width
  rw [disc_prod]
  refine ⟨h.1,?_⟩
  show High _ (k.b.time p.1 + p.2 - _)
  rw [add_sub_add_comm]
  exact ((k.b.back_stable k.yard_width h.1).apply 3).add h.2

structure Rider where
  base : K4
  post : Here
  ride : K4 → Here
  shore : silver.shore (base 2)
  on : k.b.On post
  hol : Hol ride (disc breadth base)
  spot {q} : q ∈ disc breadth base → k.b.send (ride q).2 = ann.pocketChart q
  close : Set.MapsTo ride (disc breadth base) (disc yard post)

theorem rider {q z} (m : silver.shore (q 2))
    (h : k.b.On z) (e : k.b.send z.2 = ann.pocketChart q) :
    ∃ r : k.Rider, r.base = q := by
  obtain ⟨f, _, hf, f'⟩ := k.b.toBoat.section_of_send
    (by kbnd [h.bound] : mer z.2 ≤ 2.9) (k.yard_send.trans (show yard ≤ yard+yard by zprice []))
  rw [e] at hf f'
  have q' : q ∈ ann.pocketBand := k.home.weight.pocketBand m
  have c := D.Geo.Spring.chart k.reg_pocket
  have s : Set.MapsTo ann.pocketChart (disc breadth q) (disc (yard+yard) (ann.pocketChart q)) :=
    fun _ d => (c.high_diff q' (mem_disc.mp d) (by zprice [])).mono (by zprice [])
  refine ⟨⟨q,z,fun v => (z.1,f (ann.pocketChart v)),m,h,?_,fun d => (f' _ (s d)).1,?_⟩,rfl⟩
  · exact (Hol.const _).pair (hf.comp ((c.hol q q').mono (disc_anti (by zprice []))) s)
  · rw [disc_prod]
    exact fun _ d => ⟨mem_disc_self,disc_anti (by zprice [k.b.le,k.yard_send]) (f' _ (s d)).2⟩

namespace Rider

variable {k} (r : k.Rider) {q q' : K4} {t : K} {p : ℝ}

abbrev zone := disc breadth r.base
def move (t : K) (q : K4) := k.run (r.ride q) t

def wind (t : K) (q : K4) := k.b.send (r.move t q).2 - k.b.send (r.ride q).2

@[no_expose] def drift (t : K) (q : K4) :=
  D.Geo.Spring.patch ann (q,r.wind t q) - q

theorem low (h : q ∈ r.zone) : High pewter (q 2) :=
  (sub_add_cancel (q 2) _ ▸
    (((mem_disc.mp h).apply 2).mono (by zprice [])).add
      ((k.home.weight.priceZ r.shore).high (by zprice [])))

theorem active (h : q ∈ r.zone) : k.b.On (r.ride q) :=
  r.on.step (disc_anti k.yard_width (r.close h))

theorem near (ht : Price zVal t) :
    Set.MapsTo (r.move t) r.zone (disc yard r.post) :=
  fun _ h => k.run_disc k.yard_width (r.close h) (by
    rw [mem_disc,sub_zero]; exact ht.high (by zprice []))

theorem motion (ht : Price zVal t) : Hol (r.move t) r.zone := by
  refine (k.run_hol r.post).comp (r.hol.pair (Hol.const t)) ?_
  rw [disc_prod]
  exact fun _ h => ⟨r.close h,by show t ∈ disc yard 0; rw [mem_disc,sub_zero]; zprice [ht]⟩

theorem wind_hol (ht : Price zVal t) : Hol (r.wind t) r.zone := by
  have a := k.b.warm.port.hol r.post.2
  exact (a.comp (r.motion ht).snd (fun _ h =>
    disc_anti k.yard_send (mem_disc.mp (r.near ht h)).snd)).sub
    (a.comp r.hol.snd (fun _ h => disc_anti k.yard_send (mem_disc.mp (r.close h)).snd))

theorem wind_price (hp : zVal ≤ p) (ht : Price p t) (h : q ∈ r.zone) :
    High (p-yard) (r.wind t q) := by
  have e : yard ≤ p-yard := by zprice [hp]
  have a : r.move t q ∈ disc (p-yard) (r.ride q) :=
    k.run_disc (k.yard_width.trans e) mem_disc_self (by rw [mem_disc, sub_zero]; zprice [ht])
  exact (mem_disc.mp (k.b.toBoat.send_disc (r.active h).small (k.yard_send.trans e)
    (mem_disc.mp a).snd)).mono (by zprice [k.b.d_nonneg])

theorem drift_hol (ht : Price zVal t) : Hol (r.drift t) r.zone := by
  have b : r.base ∈ ann.pocketBand := k.home.weight.pocketBand r.shore
  have m := (D.Geo.Spring.patch_rate k.reg_pocket).hol (r.base,0) ⟨b,rfl⟩
  refine (m.comp (Hol.id.pair (r.wind_hol ht)) ?_).sub Hol.id
  rw [disc_prod]
  intro q h
  refine ⟨disc_anti (by zprice []) h,?_⟩
  show _ ∈ disc _ 0
  rw [mem_disc,sub_zero]
  exact (r.wind_price le_rfl ht h).mono (by zprice [])

theorem patch (hp : zVal ≤ p) (ht : Price p t) (h : q ∈ r.zone) :
    q + r.drift t q ∈ ann.pocketBand ∧
      ann.pocketChart (q + r.drift t q) = k.b.send (r.move t q).2 ∧
      Price (p-breadth) (r.drift t q) := by
  obtain ⟨m,e,d⟩ := D.Geo.Spring.patch_lifts k.reg_pocket (r.low h)
    (r.wind_price hp ht h) (by zprice [hp])
  rw [drift, add_sub_cancel]
  exact ⟨m,e.trans (by rw [wind,r.spot h,add_sub_cancel]),d.price.mono (by zprice [])⟩

theorem off (h : q ∈ r.zone) : ¬ Luma.Ring (k.b.Z (r.ride q).2) := by
  apply k.off (r.active h)
  show High pewter (ann.level (k.b.send _))
  rw [r.spot h,D.Geo.Cove.level k.reg_pocket (D.Geo.Cove.band k.reg_pocket (r.low h))]
  exact r.low h

theorem sail (ht : Price zVal t) (h : q ∈ r.zone) : k.b.On (r.move t q) :=
  r.on.step (disc_anti k.yard_width (r.near ht h))

theorem out (ht : Price zVal t) (h : q ∈ r.zone) :
    ¬ Luma.Ring (k.b.Z (r.move t q).2) := by
  apply k.off (r.sail ht h)
  show High pewter (ann.level (k.b.send _))
  obtain ⟨m,e,d⟩ := r.patch le_rfl ht h
  rw [← e,D.Geo.Cove.level k.reg_pocket m]
  exact (r.low h).add ((d.high (by zprice [])).apply _)

end Rider

/-! ## Roll: lift an entire shore arc

The shape is narrow in the meridian but free in time and comparatively
free in longitude. We freeze both, move, then undo the freeze. At
stage points these changes as well as changes of spectator phases
are handled by stitching.
-/

def slideTime (a : K) := a * ann.pocketUnit * ann.red
def spin (z : K) := z * ann.pocketUnit / 3

def roll (z : Here) (t s : K) (v : Param) : Here :=
  (v,z.2 + k.seat.translate (slideTime t) (spin s))

theorem rolled {z : Here} (n : ¬ Luma.Ring (k.b.Z z.2)) (t s v) :
    k.b.Stitch z (k.roll z t s v) :=
  ⟨(k.b.z_shift z.2 _ _).symm, fun r => (n r).elim⟩

theorem map_roll {z q} (h : k.b.On z) (m : q ∈ ann.pocketBand)
    (e : ann.pocketChart q = k.b.send z.2) (t s v) :
    ann.pocketChart (Glide.slide t s q) = k.b.send (k.roll z t s v).2 := by
  rw [D.Geo.Spring.slide_chart k.reg_pocket m, e, D.Geo.wheel, Rotate.Iso.pos_az,
    k.send (by kbnd [h.small])]
  show _ = k.b.send (z.2 + k.seat.translate _ _)
  rw [k.send, Seat.map_translate k.reg]
  · funext i; fin_cases i <;> rfl
  · rw [Seat.translate, Boat.mer_add]
    kbnd [h.small]

structure Roll extends k.Rider where
  u : K → K4
  sky : K → Param
  shape : silver.Shape u
  based : ∃ i ∈ delta, base = u i

theorem rolling {u : K → K4} (h : silver.Shape u) (v : K → Param) {i}
    (m : i ∈ delta) (g : k.Cast (v i,ann.pocketChart (u i))) :
    ∃ r : k.Roll, u = r.u ∧ v = r.sky := by
  obtain ⟨z,a,b⟩ := g
  obtain ⟨r,e⟩ := k.rider (k.home.weight.shore_at h m) a (congrArg Prod.snd b)
  exact ⟨⟨r,u,v,h,i,m,e⟩,rfl,rfl⟩

namespace Roll
variable {k} (r : k.Roll) {i j t : K}

def pin (i : K) : K4 := ![r.base 0, r.base 1, r.u i 2, r.u i 3]

theorem coast (h : i ∈ delta) : silver.shore (r.u i 2) :=
  k.home.weight.shore_at r.shape h

theorem arc_pin : Arc r.pin := by
  apply arc_pi_iff.mpr
  intro i; fin_cases i
  · exact Arc.const (r.base 0)
  · exact Arc.const (r.base 1)
  · exact r.shape.arc.apply 2
  · exact r.shape.arc.apply 3

theorem distance (hi : i ∈ delta) (hj : j ∈ delta) :
    High (silver.yWidth (r.u j 2)) (r.pin i - r.pin j) := by
  obtain ⟨a,b,_⟩ := k.home.weight.shape_at r.shape hi hj
  apply high_pi_iff.mpr
  intro l; fin_cases l
  · show High _ (r.base 0 - r.base 0); rw [sub_self]; exact High.zero
  · show High _ (r.base 1 - r.base 1); rw [sub_self]; exact High.zero
  · exact a.mono (k.home.weight.yWidth_le (r.coast hj))
  · exact b

theorem pin_in : Set.MapsTo r.pin delta r.zone := by
  obtain ⟨j,hj,e⟩ := r.based
  have n : r.pin j = r.base := by
    rw [pin, e]
    funext i; fin_cases i <;> rfl
  intro i hi
  rw [Rider.zone, ← n]
  exact (r.distance hi hj).mono ((show breadth ≤ brass by zprice []).trans
    (k.home.weight.brass_le _))

def time (i) := r.u i 0 - r.base 0
def az (i) := r.u i 1 - r.base 1

theorem slide_pin (i) : Glide.slide (r.time i) (r.az i) (r.pin i) = r.u i := by
  funext l
  fin_cases l
  · exact add_sub_cancel (r.base 0) _
  · exact add_sub_cancel (r.base 1) _
  · exact add_zero _
  · exact add_zero _

def still (i) := r.ride (r.pin i)
def root (i) := k.roll (r.still i) (r.time i) (r.az i) (r.sky i)

theorem tie (h : i ∈ delta) : k.b.Stitch (r.still i) (r.root i) :=
  k.rolled (r.off (r.pin_in h)) _ _ _

theorem primal (h : i ∈ delta) : k.b.On (r.still i) :=
  r.active (r.pin_in h)

theorem active_root (h : i ∈ delta) : k.b.On (r.root i) :=
  (r.tie h).next (r.primal h)

theorem air (h : i ∈ delta) :
    k.b.air (r.root i) = (r.sky i,ann.pocketChart (r.u i)) := by
  rw [← r.slide_pin i]
  exact Prod.ext rfl (k.map_roll (r.primal h)
    (k.home.weight.pocketBand (X := r.pin i) (r.coast h)) (r.spot (r.pin_in h)).symm _ _ _).symm

theorem level_root (h : i ∈ delta) : k.layer (r.root i) = r.u i 2 := by
  rw [layer, r.air h]
  exact k.home.weight.pocket_level (r.coast h)

def child (t i) := k.run (r.root i) t
def ahead (t i) := r.move t (r.pin i)
def destination (t i) := r.u i + r.drift t (r.pin i)

theorem twin (ht : Price zVal t) (h : i ∈ delta) :
    k.b.Stitch (r.ahead t i) (r.child t i) ∧
    r.child t i = k.roll (r.ahead t i) (r.time i) (r.az i) (r.sky i) := by
  obtain ⟨p,e⟩ := (r.tie h).child (r.primal h) (r.sail ht (r.pin_in h)) (r.out ht (r.pin_in h))
  rw [child, run, (r.tie h).clock (r.primal h)]
  refine ⟨p,Prod.ext rfl ?_⟩
  rw [root, roll, add_sub_cancel_left] at e
  exact sub_eq_iff_eq_add'.mp e

theorem active_ahead (ht : Price zVal t) (h : i ∈ delta) : k.b.On (r.ahead t i) :=
  r.sail ht (r.pin_in h)

theorem active_child (ht : Price zVal t) (h : i ∈ delta) : k.b.On (r.child t i) :=
  (r.twin ht h).1.next (r.active_ahead ht h)

theorem arrives (ht : Price zVal t) (h : i ∈ delta) :
    r.destination t i ∈ ann.pocketBand ∧
      k.b.air (r.child t i) = (r.sky i,ann.pocketChart (r.destination t i)) := by
  have d : r.destination t i = Glide.slide (r.time i) (r.az i)
      (r.pin i + r.drift t (r.pin i)) := by
    rw [destination,← r.slide_pin i]
    exact add_right_comm _ _ _
  obtain ⟨m,e,_⟩ := r.patch le_rfl ht (r.pin_in h)
  rw [d,(r.twin ht h).2]
  exact ⟨(D.Geo.Peer.of_slide _ _).mem m,
    Prod.ext rfl (k.map_roll (r.active_ahead ht h) m e _ _ _).symm⟩

theorem level_child (ht : Price zVal t) (h : i ∈ delta) :
    k.layer (r.child t i) = r.destination t i 2 := by
  rw [layer,(r.arrives ht h).2]
  exact D.Geo.Cove.level k.reg_pocket (r.arrives ht h).1

/-- Recovery of the precision needed for a new shore probe at the
child. It is crucial that the displacement gains from short travel
time even as a function of the position, not just pointwise. -/
theorem shape_child (h : i ∈ delta) (g : silver.shore (r.destination t i 2))
    (ht : Price (Silver.price (r.destination t i 2)) t)
    (l : Silver.price (r.destination t i 2) ≤ Silver.price (r.u i 2)) :
    silver.Shape (r.destination t) := by
  let x := r.u i 2
  let y := r.destination t i 2
  let w := k.home.weight
  change Silver.price y ≤ Silver.price x at l
  have z : zVal ≤ Silver.price y := w.z_le g
  have d := r.drift_hol (ht.mono z)
  have ay : silver.yWidth y ≤ silver.yWidth x := by
    unfold Silver.yWidth Silver.d
    gcongr
  have ax : silver.xWidth y ≤ silver.xWidth x := by unfold Silver.xWidth; gcongr
  have gain : silver.xWidth y ≤
      Silver.price y - breadth + silver.yWidth x - breadth := by
    have e : 100*breadth ≤ zVal := by zprice []
    have b : 0 ≤ breadth := by zprice []
    have eb : silver.fee ≤ silver.d x := le_max_left _ _
    have ex : Silver.price x ≤ silver.d x := le_max_right _ _
    unfold Silver.xWidth Silver.yWidth
    exact max_le (by linarith only [e,z,l,ex,b]) (by linarith only [e,z,eb,b])
  have m (j) (hj : j ∈ delta) : High (silver.xWidth y)
      (r.drift t (r.pin j) - r.drift t (r.pin i)) :=
    (d.high_sub_disc (fun _ e => (r.patch z ht e).2.2)
      (r.pin_in hj) (r.pin_in h) (r.distance hj h)).mono gain
  have eq (j a) : r.destination t j a - r.destination t i a =
      (r.u j a - r.u i a) + (r.drift t (r.pin j) - r.drift t (r.pin i)) a :=
    add_sub_add_comm _ _ _ _
  refine w.shape g (r.shape.arc.add (d.arc r.arc_pin r.pin_in)) ?_ ?_ ?_
  · intro j hj
    rw [eq]
    exact ((w.shape_at r.shape hj h).1.mono ax).add ((m j hj).apply _)
  · intro j hj
    rw [eq]
    exact ((w.shape_at r.shape hj h).2.1.mono ay).add
      (((m j hj).apply _).mono (w.yWidth_le g))
  · intro j hj
    rw [eq,mul_add]
    refine (w.shape_at r.shape hj h).2.2.add
      (((D.Geo.Spring.unit k.reg_pocket).val.mul_high ((m j hj).apply _)).mono ?_)
    have p : brass ≤ silver.xWidth y := (w.brass_le _).trans (w.yWidth_le g)
    zprice [p]

/-! ## Observe through the rolls -/

theorem arc_still : Arc r.still := r.hol.arc r.arc_pin r.pin_in

theorem room : Set.MapsTo r.still delta (disc k.b.width r.post) :=
  fun _ h => disc_anti k.yard_width (r.close (r.pin_in h))

theorem sees {f} (m : k.b.Gem f) : Temper arc (fun i => f (r.root i)) :=
  arc_temper (((m.hol r.on).arc r.arc_still r.room).congr
    (fun _ h => (m.lum.tie (r.primal h) ⟨r.tie h, by simp⟩).symm))
    (fun _ h => m.price (r.active_root h))

theorem sees_child (ht : Price zVal t) {f} (m : k.b.Gem f) :
    Temper arc (fun i => f (r.child t i)) := by
  have a : Arc (r.ahead t) := (r.motion ht).arc r.arc_pin r.pin_in
  refine arc_temper (((m.hol r.on).arc a (fun _ h =>
    disc_anti k.yard_width (r.near ht (r.pin_in h)))).congr ?_) (fun _ h =>
      m.price (r.active_child ht h))
  exact fun _ h => (m.lum.tie (r.active_ahead ht h) ⟨(r.twin ht h).1, by simp⟩).symm

theorem turns : Arc (fun i => AxK.rotM (spin (r.az i))) := by
  let z := fun i => spin (r.az i)
  have a : Arc z := by
    unfold z spin
    simp only [div_eq_mul_inv]
    exact (((r.shape.arc.apply 1).sub (Arc.const (r.base 1))).mul (Arc.const _)).mul
      (Arc.const _)
  have p (i) (h : i ∈ delta) : Price 0 (z i - z 0) := by
    have e : z i - z 0 = ann.pocketUnit * (r.u i 1 - r.u 0 1) / 3 := by
      rw [show z i = spin (r.az i) from rfl,show z 0 = spin (r.az 0) from rfl,
        spin,spin, ← sub_div, ← sub_mul, az, az, sub_sub_sub_cancel_right, mul_comm]
    rw [e]
    have d : Price 0 (ann.pocketUnit * (r.u i 1 - r.u 0 1)) := (r.shape.z h).price
    zprice [d]
  have s := a.sin p
  have c := a.cos p
  apply arc_matrix_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first | exact (Arc.const (0:K)) | exact (Arc.const (1:K)) | exact c | exact s | exact s.neg

theorem port (i j) : Temper arc (fun x => k.b.cfg.J (r.root x).2 i j) := by
  have a : Arc (fun x => k.b.cfg.J (r.still x).2) :=
    arc_matrix_iff.mpr (fun m n => (k.disc_port r.on r.arc_still r.room m n).ok)
  have b : Arc (fun x => k.b.cfg.J (r.root x).2) := by
    apply (r.turns.matMulZ a).congr
    intro x hx
    dsimp only
    rw [k.frame_eq (by kbnd [(r.primal hx).small]),
        k.frame_eq (by kbnd [(r.active_root hx).small])]
    exact (Seat.frame_translate k.reg _ _ _).symm
  exact arc_temper (arc_matrix_iff.mp b i j)
    (fun _ h => (k.port_price (r.active_root h)).entry i j)

end Roll

theorem walls {z : K → Here} {u} (h : silver.Shape u)
    (e : ∀ i ∈ delta, k.layer (z i) = u i 2) :
    Temper arc (fun i => (k.tack .cb).wall (z i)) ∧
    Temper arc (fun i => (k.tack .cb).canvas (z i)) := by
  have bounded {x : K} (m : x ∈ Set.Icc 0 1) : Price 0 x :=
    (show Price 0 (1:K) by zprice []).of_abs_le (by kbnd [m])
  suffices Arc (fun i => light .cb (k.b.air (z i))) ∧
      Arc (fun i => fabric .cb (k.b.air (z i))) by
    exact ⟨arc_temper this.1 (fun _ _ => bounded (k.wall_range _ _)),
      arc_temper this.2 (fun _ _ => bounded (k.canvas_range _ _))⟩
  have p : ExactPrice silver.fee Dheight := k.home.weight.fee_exact
  have d i (m : i ∈ delta) : ExactPrice (Silver.price (u 0 2)) (k.layer (z i)) := by
    rw [e _ m,← k.home.weight.price_at h m]
    exact k.home.weight.exact (k.home.weight.shore_at h m)
  rcases lt_or_ge (Silver.price (u 0 2)) silver.fee with n|n
  · have high i (m : i ∈ delta) : 0.5 ≤ k.layer (z i) / Dheight := by
      have w := (p.price.high n).abs_lt (d i m).low
      rw [e _ m] at w ⊢
      apply (le_div_iff₀ k.height_pos).mpr
      rw [abs_of_pos k.height_pos,abs_of_pos (k.home.weight.pos (k.home.weight.shore_at h m))] at w
      karith [w,k.height_pos]
    exact ⟨(Arc.const 1).congr (fun _ m => (wall_high _ _ (high _ m)).1.symm),
      (Arc.const 1).congr (fun _ m => (wall_high _ _ (high _ m)).2.symm)⟩
  have layerArc := (h.arc.apply 2).congr (g := fun i => k.layer (z i)) (fun _ m => (e _ m).symm)
  have rr {a b} (ha : Price 0 a) (dd : ExactPrice 0 (b-a)) :
      Arc (fun i => ramp ops a b (k.layer (z i)/Dheight)) := by
    have r i (m : i ∈ delta) : Price 0 ((k.layer (z i)/Dheight-a)/(b-a)) := by
      have v := (d i m).price.mono n
      zprice [v,p,ha,dd]
    refine Arc.smoothTransition ?_ (fun _ m => (r _ m).sub (r _ zero_mem_delta))
    simp only [div_eq_mul_inv]
    exact ((layerArc.mul (Arc.const _)).sub (Arc.const _)).mul (Arc.const _)
  have shutterArc {a b i j} (h₁ : Price 0 i) (h₂ : ExactPrice 0 (j-i)) :
      Arc (fun s => Function.uncurry (shutter a b i j .cb) (k.b.air (z s))) :=
    (Arc.const 1).sub ((Arc.const (ramp ops a b 1)).mul ((Arc.const 1).sub (rr h₁ h₂)))
  constructor
  · apply shutterArc (by zprice [])
    rw [show (0.3-0.2 : K) = 0.1 by kbnd []]
    zprice []
  · apply shutterArc (by zprice [])
    rw [show (0.5-0.4 : K) = 0.1 by kbnd []]
    zprice []

theorem shore_alert : k.ShoreAlert := by
  intro u h v i m a
  obtain ⟨U,o,e,_⟩ := (k.tack .cb).active a
  obtain ⟨r,rfl,rfl⟩ := k.rolling h v m ⟨_,o,Prod.ext rfl e⟩
  obtain ⟨w,c⟩ := k.walls r.shape (fun _ p => r.level_root p)
  exact ⟨⟨fun i => (r.root i).2, fair_arc, fun _ p => r.active_root p,
    fun _ p => congrArg Prod.snd (r.air p), fun h => r.sees h, r.port,w,c⟩⟩

/-! ## Short motions

A heard coastal source cut off before the deep interior. To test a
move back at the coast it is enough to integrate over a short affine
time window, and with that time fixed the edge kernel can be handled
without any frequency restriction beyond its default (`Legal 0`).
-/

variable (m : Travel) {f : Here → KC} {z : Here} {t : K}

theorem kernel_lift (h : k.b.On z) : LiftsOn (m.χ k.b z) slot := by
  have d (i) : LiftsOn (fun s => m.diff k.b z s i) slot :=
    (LiftsOn.const (m.sig k.b z i)).sub ((m.sig_gleam k.b i).slot_lift h)
  exact m.legal.kernel.uniform.lifts.comp
    (((LiftsOn.const (-m.σ)).mul (d 0)).pair ((LiftsOn.const (-m.σ)).mul (d 1)))
    (fun _ _ => trivial)

def band (f : Here → KC) (z : Here) (s : K) :=
  k.beacon m .cb z • k.strip m .cb f z s

def packet (f : Here → KC) (z : Here) (t : K) :=
  k.band m f z (k.b.time z+t)

theorem band_lift (l : Lifts f) (h : k.b.On z) : LiftsOn (k.band m f z) slot := by
  have w : Lifts (k.tack .cb).wall := (k.fit .cb).choose_spec.wallLight.lifts
  have a : LiftsOn (k.b.atTime z) slot :=
    k.b.at_uncurry.comp ((LiftsOn.const z).pair LiftsOn.id) (fun _ _ => trivial)
  have d := (m.density_lift (w.mono (Set.subset_univ _))).comp a (fun _ e => h.atTime e)
  have v := l.comp (k.b.air_lifts.comp a (fun _ _ => trivial)) (fun _ _ => trivial)
  exact (LiftsOn.const (k.beacon m .cb z)).smul ((d.ofK.mul v).mul (k.kernel_lift m h))

abbrev Cut (f : Here → KC) := ∀ x, 2 * Silver.Z ≤ level x → f x = 0
abbrev tick : K := 30 * Silver.Z

theorem support (g : Cut f) (x : 0 ≤ k.layer z) (a : k.band m f z t ≠ 0) :
    let y := k.layer (k.b.atTime z t)
    k.Reach m z t ∧ k.layer z ≤ y ∧ y < 2 * Silver.Z ∧ |k.b.time z-t| ≤ 10*y := by
  intro y
  have b : k.beacon m .cb z ≠ 0 := fun e => a (by rw [band,e,zero_smul])
  have c : k.strip m .cb f z t ≠ 0 := fun e => a (by rw [band,e,smul_zero])
  obtain ⟨r,_,v⟩ := k.reach_of m (k.beacon_lit m b) c
  have d : y < 2 * Silver.Z := lt_of_not_ge (fun e => v (g _ e))
  have w := r.way x (show y ≤ _ by karith [d,k.heights.2,Silver.Z_pos])
  change _ ≤ 10 * (y - _) at w
  exact ⟨r, by karith [w,abs_nonneg (k.b.time z-t)], d, by karith [x,w]⟩

omit k in
theorem tick_price (h : t ∈ Set.uIcc (-tick) tick) : Price zVal t :=
  (show Price zVal tick by unfold tick; zprice []).of_abs_le (by
    rcases Set.mem_uIcc.mp h with ⟨a,b⟩|⟨a,b⟩
    · exact (abs_le.mpr ⟨a,b⟩).trans (le_abs_self _)
    · exact (abs_le.mpr ⟨by rwa [neg_neg],b⟩).trans (neg_le_abs _))

theorem reset (h : k.b.On z) (w : Price zVal t) : k.b.time z + t ∈ slot :=
  slot_move h.time (by rw [add_sub_cancel_left]; zprice [w])

theorem packet_lift (l : Lifts f) (h : k.b.On z) :
    LiftsOn (k.packet m f z) (boxZ (-tick) tick).set := by
  rw [boxZ_set_k]
  exact (k.band_lift m l h).comp ((LiftsOn.const _).add LiftsOn.id)
    (fun _ e => k.reset h (tick_price e))

omit k in
private theorem slot_between {s t} (s' : s ∈ slot) (t' : t ∈ slot) :
    Set.uIcc s t ⊆ slot :=
  fun _ e => (Tower.abs_between _ e).elim (slot_shrink s') (slot_shrink t')

omit k in
private theorem ends {i j : K} {b : K → KC} (l : LiftsOn b slot)
    (p : i ∈ slot) (q : j ∈ slot)
    (s : ∀ x, b x ≠ 0 → |x| < hour ∧ i < x ∧ x < j) :
    integralZ dial b = integralZ (boxZ i j) b := by
  have a : integralZ (boxZ (-hour) i) b = 0 := by
    refine (integralZ_congr ?_).trans (integralZ_zero _)
    rw [boxZ_set_k]
    intro x h
    by_contra n
    obtain ⟨w,t,_⟩ := s x n
    exact (Set.mem_uIcc.mp h).elim (fun r => t.not_ge r.2)
      (fun r => (abs_lt.mp w).1.not_ge r.2)
  have c : integralZ (boxZ j hour) b = 0 := by
    refine (integralZ_congr ?_).trans (integralZ_zero _)
    rw [boxZ_set_k]
    intro x h
    by_contra n
    obtain ⟨w,_,t⟩ := s x n
    exact (Set.mem_uIcc.mp h).elim (fun r => t.not_ge r.1)
      (fun r => (abs_lt.mp w).2.not_ge r.1)
  rw [dial,
    ← boxZ_add_k (l.mono (Set.union_subset (slot_between lo p) (slot_between p hi))),
    ← boxZ_add_k (l.mono (Set.union_subset (slot_between p q) (slot_between q hi))),
    a,c,zero_add,add_zero]

theorem packet_eq (l : Lifts f) (g : Cut f) (h : k.b.On z) (x : 0 ≤ k.layer z) :
    (k.tack .cb).move m f (k.b.air z) =
      integralZ (boxZ (-tick) tick) (k.packet m f z) := by
  have p : -tick + k.b.time z ∈ slot := by
    rw [add_comm]; exact k.reset h (tick_price Set.left_mem_uIcc)
  have q : tick + k.b.time z ∈ slot := by
    rw [add_comm]; exact k.reset h (tick_price Set.right_mem_uIcc)
  calc
    _ = integralZ dial (k.band m f z) := by
      rw [k.formula m l h]; unfold band; rw [integralZ_smul,Algebra.smul_def]; rfl
    _ = integralZ (boxZ (-tick+k.b.time z) (tick+k.b.time z)) (k.band m f z) := by
      apply ends (k.band_lift m l h) p q
      intro s a
      obtain ⟨r,_,d,w⟩ := k.support m g x a
      unfold tick
      exact ⟨r.small.trans_lt hour_gt, by karith [(abs_le.mp w).2,d,Silver.Z_pos],
        by karith [(abs_le.mp w).1,d,Silver.Z_pos]⟩
    _ = _ := by
      rw [← boxZ_translate]
      · apply integralZ_congr; intro t _; dsimp only [packet]; rw [add_comm]
      · rw [boxZ_set_k]
        exact (k.band_lift m l h).mono (slot_between p q)

omit k in
theorem ignition {f} (n) (h : Temper arc f) : Arc (fun i => flash n (f i)) := by
  have b : Price 0 ((2:K)^(n+1)) := by zprice []
  exact ((((Temper.const fair_arc b).mul fair_arc h).sub fair_arc
    (Temper.one fair_arc)).smoothTransition fair_arc).ok

namespace Roll
variable {k} (r : k.Roll)

theorem beacon_arc : Arc (fun i => k.beacon m .cb (r.root i)) :=
  ignition _ ((r.sees k.b.glows_gem).mul fair_arc
    (k.walls r.shape (fun _ e => r.level_root e)).1)

theorem density_arc (ht : Price zVal t) (g : silver.Shape (r.destination t)) :
    Arc (fun i => m.density k.b (k.tack .cb).wall (r.child t i)) := by
  have w := (k.walls g (fun _ e => r.level_child ht e)).1
  have a : Arc (fun i => k.b.rate (r.child t i)) := (r.sees_child ht k.b.rate_gem).ok
  exact ((Arc.const _).mul a).mul
    ((ignition _ ((r.sees_child ht k.b.glows_gem).mul fair_arc w)).mul
      (ignition _ (r.sees_child ht (k.b.gate_gem _))))

def when (t i) := k.b.time (r.root i)+t
def deltaSig (t i) := m.diff k.b (r.root i) (r.when t i)

theorem sig_arc (ht : Price zVal t) (s) : Arc (fun i => r.deltaSig m t i s) := by
  suffices ∀ f, k.b.Gem f → Arc (fun i =>
      m.σ / m.scale * f (r.root i) - m.σ / m.scale * f (r.child t i)) by
    fin_cases s
    · exact this _ k.b.tilt_gem
    · exact this _ k.b.abscissa_gem
  intro f g
  have a : Arc (fun i => f (r.root i)) := (r.sees g).ok
  have b : Arc (fun i => f (r.child t i)) := (r.sees_child ht g).ok
  exact ((Arc.const _).mul a).sub ((Arc.const _).mul b)

theorem span_const (i j) :
    m.span k.b (r.root i) (r.when t i) = m.span k.b (r.root j) (r.when t j) := by
  simp only [Travel.span,when,mul_add,sub_add_eq_sub_sub,sub_self]

theorem kernel_arc (ht : Price zVal t) {i}
    (a : k.Reach m (r.root i) (r.when t i)) :
    Arc (fun j => m.χ k.b (r.root j) (r.when t j)) := by
  obtain ⟨lo,hi⟩ := m.near a.on a.slot a.kernel
  have temp (s) : Temper arc (fun j => r.deltaSig m t j s) := by
    apply arc_temper (r.sig_arc m ht s)
    intro j h
    have o := r.active_root h
    have w : r.when t j ∈ slot := k.reset o ht
    apply (show Price 0 (2000:K) by zprice []).of_abs_le
    fin_cases s
    · obtain ⟨c,b,e⟩ := m.diff_rate o w
      erw [deltaSig,e,r.span_const m j i]
      kbnd [b,lo,hi]
    · obtain ⟨c,b,e⟩ := m.diff_charge o w
      erw [deltaSig,e,r.span_const m j i]
      kbnd [b,lo,hi]
  have v s := (Temper.const fair_arc m.price.neg).mul fair_arc (temp s)
  have z (s) : Arc (fun j => -m.σ * r.deltaSig m t j s) := (v s).ok
  exact (m.legal.kernel.uniform.hol (m.read (r.deltaSig m t 0))).arc
    ((z 0).pair (z 1)) (fun j h => ((v 0).little.1 j h).pair ((v 1).little.1 j h))

theorem packet_arc (ht : Price zVal t) (w : silver.Hear f) (g : Cut f) :
    Arc (fun i => k.packet m f (r.root i) t) := by
  by_cases zero : ∀ i ∈ delta, k.packet m f (r.root i) t = 0
  · exact (Arc.const 0).congr (fun i h => (zero i h).symm)
  push Not at zero
  obtain ⟨i,h,n⟩ := zero
  let x := r.u i 2
  let y := r.destination t i 2
  have c : silver.shore x := r.coast h
  have p := k.home.weight.pos c
  obtain ⟨a,b,d,e⟩ := k.support m g (by rw [r.level_root h]; exact p.le)
    (t := r.when t i) n
  have e' : k.layer (k.b.atTime (r.root i) (r.when t i)) = y :=
    r.level_child ht h
  rw [e',r.level_root h] at b
  rw [e'] at d e
  change x ≤ y at b
  have cy : silver.shore y := by
    refine ⟨fun s v => (c.1 s v).trans b, fun s v =>
      d.le.trans (mul_le_mul_of_nonneg_right ?_ Silver.Z_pos.le)⟩
    have f' := Silver.realLT (show (2:ℝ) < s from lt_trans (by norm_num) v)
    rw [map_ofNat] at f'
    exact f'.le
  have py := (k.home.weight.exact cy).price
  have xy : Silver.price y ≤ Silver.price x := by
    by_contra! z
    have u := (py.high z).abs_lt (k.home.weight.exact c).low
    rw [abs_of_pos p,abs_of_pos (p.trans_le b)] at u
    exact u.not_ge b
  rw [when,sub_add_cancel_left,abs_neg] at e
  have st := (show Price (Silver.price y) (10*y) by zprice [py]).of_abs_le (e.trans (le_abs_self _))
  have q := r.shape_child h cy st xy
  have hop : Arc (fun j => f (k.b.air (r.child t j))) :=
    (w q r.sky).congr (fun _ v => congrArg f (r.arrives ht v).2.symm)
  exact (r.beacon_arc m).smul (((r.density_arc m ht q).ofK.mul hop).mul (r.kernel_arc m ht a))

end Roll

theorem short : k.Short m := by
  intro f l w g u e v
  by_cases n : ∀ i ∈ delta, ¬ k.Cast (v i,ann.pocketChart (u i))
  · exact (Arc.const 0).congr (fun i h => (k.blackout m .cb f (n i h)).symm)
  push Not at n
  obtain ⟨_,h,c⟩ := n
  obtain ⟨r,rfl,rfl⟩ := k.rolling e v h c
  have a : Arc (fun i => integralZ (boxZ (-tick) tick) (k.packet m f (r.root i))) := by
    apply arc_integralZ_finite
    · rw [boxZ_set_k]
      exact fun _ e => r.packet_arc m (tick_price e) w g
    · exact fun _ e => k.packet_lift m l (r.active_root e)
  apply a.congr
  intro i j; dsimp only
  erw [← r.air j]
  have p : 0 ≤ k.layer (r.root i) := by
    rw [r.level_root j]; exact (k.home.weight.pos (r.coast j)).le
  exact (k.packet_eq m l g (r.active_root j) p).symm

end

/-!
## Gauges of the camera

Use the probes on stage to verify the requested pose snapshots.

-/

open ZoomCalc Silo Silo.Tabs

open Luma Split Bow Duhamel Glide Stage Stage.Scenario Fill Fill.Birth Tower
open scoped Matrix

open Silver (zVal Z brass pewter)

-- Internal proofs in a fixed camera context.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
  [Script] [Ridge] [Loop] [Net] [Relay.Press] [Engine]
  [Desk] [Desk.Compact] [Scenario]
  [Keel] [GenericTheory] [ArcTheory]
  [ElemTheory] [FourierTheory] [Duhamel.Solver] [IntegrationTheory]
  [TransferTheory] [FilterTheory]
  [Relay.Lens.Theory] [DSL.ChartTheory]
  [Cap] [Echo] [Loop.Layout] [Forecast.Ready]

variable [Entry] [Warden.RepairTheory] [AxK.Theory] [Warden.LowTheory]

theorem toll_wide : toll.wide = 0 := zero_mul _

theorem root_tone (k : Captain) {p q} (h : q ∈ k.wx p) (i j) :
    Temper q.scale (fun t => Function.uncurry (nom k.R) (q.visit t) i j) where
  price := (k.home.nom_healthy _ _ _).price.entry _ _
  ok := (k.cup.solid k.home h).shape _ _
  little := (k.fair h).little (fun _ d => (k.cup.nom_high k.home h d).entry _ _)

variable (k : Post) {p : Pass} {q : Test}

def side (e : Bool) : Post := { k with e }

theorem mark_off (p) : (k.pick.mast p).mark = 0 :=
  ((k.lines p).mast.legal 0).untiled (k.tack p).plain

theorem flag_off (p v) : (k.pick.stave p v).sail.flag = 0 :=
  (((k.lines p).quality.legal v).sail.untiled (k.tack p).plain).1

theorem try_pad (h : q ∈ k.wx p) :
    Temper q.scale (fun i => (k.pick.wing p (sky q i) k.e).chart.pad (spot q i)) := by
  simp only [k.wing]
  exact (k.alert k.shore_alert h).pad (k.fair h)

theorem tempo (h : q ∈ k.wx p) :
    Tempo q.scale (spot q) (fun i => k.pick.wing p (sky q i) k.e) := by
  simp only [k.wing]
  exact (k.alert k.shore_alert h).tempo (k.fair h)

theorem solo (p) (r) :
    Solo (k.wx p) r toll.wide (nom k.R) (k.pick.stave p) (fun _ => k.pick.mast p) := by
  rw [toll_wide]
  intro q h
  have dim (x) : ¬ Stave.Bright ((k.pick.mast p).mark x) :=
    fun l => bright_ne l (by rw [k.mark_off]; rfl)
  refine ⟨k.cup.solid k.home h,?_,fun b => False.elim (dim _ b),
    fun b => False.elim (dim _ b),fun e => ((k.side e).try_pad h).gate,?_⟩
  · dsimp only; rw [k.mark_off]; exact (Temper.zero (k.fair h)).quiet
  · intro e
    let l := k.side e
    show Stave.Bright ((l.pick.wing p (sky q q.scale.o) l.e).chart.pad (spot q q.scale.o)) →
      ∃ a, Tabs.Lit q.scale (spot q) (fun i => (l.pick.wing p (sky q i) l.e).chart) a ∧
        Snap q.scale r 0 (fun i => l.pick.wing p (sky q i) l.e) a
    simp only [l.wing]
    exact (l.alert l.shore_alert h).see (k.fair h) r

def τ := today.leaflet.tau k.a

theorem τ_small : 0 < k.τ ∧ High 0 k.τ := by
  have l : today.leaflet.Good today.year := ⟨rfl, mon_pos _, ExactPrice.mon _⟩
  have d := ((k.lines .ca).quality.legal 0).valid
  refine ⟨l.knob_pos .., (l.knob k.a 20000).price.high ?_⟩
  exact (mul_nonneg (by norm_num) (d.cost_nonneg.trans d.cost_le)).trans_lt d.lt_pitch

open Pen.Glass (Ix Gate V)
open Pen.Glass.Recipe

/-- Glass gate velocity at an active point. -/
theorem speed_pos {z : Here} (lit : 0 < (k.tack p).lamp z) :
    Pen.Glass.V k.τ (nom k.R z.1) (k.pick.stave p z.1) (some k.e) (k.b.send z.2)
      = -(k.b.staff z).col 3 := by
  let a := k.tack p
  have he : (k.pick.stave p z.1).wing k.e = a.wing z.1 := k.wing p _
  have l := (k.lines p).quality
  rw [← a.position z,show a.chart z.1 = (a.wing z.1).chart from rfl,← he,
    Pen.Glass.V_pos, he, a.dif_pos]
  · rw [show sew (0,1) = Pi.single 3 1 from sew_unit 3, Matrix.mulVec_single_one]
  · exact ((l.legal _).wing _).chart
  · rw [he,a.light]; exact lit

def shade (p : Pass) (q : Test) (i : Ix) (s) :=
  Gate (k.pick.stave p (sky q s)) i (spot q s)

def speed (p : Pass) (q : Test) (i : Ix) (s) :=
  Pen.Glass.V k.τ (nom k.R (sky q s)) (k.pick.stave p (sky q s)) i (spot q s)

theorem speed_true (h : q ∈ k.wx p)
    (b : Stave.Bright (k.shade p q (some k.e) q.scale.o)) (j) :
    Temper q.scale (fun i => k.speed p q (some k.e) i j) := by
  change Stave.Bright ((k.pick.wing p _ k.e).chart.pad _) at b
  rw [k.wing] at b
  obtain ⟨w⟩ := (k.alert k.shore_alert h).watch (k.fair h) b
  apply ((w.staff j 3).neg (k.fair h)).congr (k.fair h)
  intro i e
  obtain ⟨c,l,d⟩ := w.bright b i e
  have t := (K.real_strictMono l)
  rw [map_zero] at t
  have a := k.speed_pos (t.trans_le d)
  rw [show k.b.send (w.loc i).2 = _ from w.send i e] at a
  exact congrFun a.symm j

theorem sight (h : q ∈ k.wx p) (i) :
    (∀ s ∈ q.scale.dom, k.shade p q i s ≤ 1/8) ∨
    (Temper q.scale (k.shade p q i) ∧
      ∀ j, Temper q.scale (fun s => k.speed p q i s j)) := by
  cases i with
  | none =>
    left
    intro s _
    rw [shade,Gate,k.flag_off]
    show (0:K) ≤ _
    kbnd []
  | some e =>
    have t : Temper q.scale (k.shade p q (some e)) := (k.side e).try_pad h
    by_cases n : ∀ s ∈ q.scale.dom, k.shade p q (some e) s ≤ 1/8
    · exact Or.inl n
    push Not at n
    obtain ⟨s,d,b⟩ := n
    have x : Stave.Bright (k.shade p q (some e) s) :=
      ⟨1/8,by norm_num,by rw [map_div₀,map_ofNat,map_one]; exact b.le⟩
    have y := (t.high d).neg
    rw [neg_sub] at y
    exact Or.inr ⟨t,(k.side e).speed_true h (bright_shift x y)⟩

theorem low_quad {x : K4} (a : Low 0 x) : Low 0 (x ⬝ᵥ x) := by
  obtain ⟨i,h⟩ : ∃ i, Low 0 (x i) := by
    by_contra! n
    exact a (high_pi_iff.mpr (fun j => not_low_iff.mp (n j)))
  have c := h.mul h
  rw [add_zero] at c
  refine c.of_abs_le ?_
  rw [abs_of_nonneg (mul_self_nonneg (x i))]
  exact (Finset.single_le_sum (f := fun j => x j * x j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans (le_abs_self _)

abbrev S := K.smoothTransition

theorem tap_ok {r : Scale} (l : Fair r) {a u Q : r.I → K}
    (p : Temper r Q) (v : Low 0 (Q r.o))
    (f : (∀ s ∈ r.dom, a s ≤ 1/8) ∨ (Temper r a ∧ Temper r u)) :
    Temper r (fun s => tap S (a s) (u s) (Q s)) ∧
    Temper r (fun s => invTap S (a s) (u s) (Q s)) := by
  rcases f with dark | ⟨g,h⟩
  · have off s (e : s ∈ r.dom) : mask S (a s) = 0 :=
      K.smoothTransition.zero_of_nonpos (by karith [dark s e])
    exact ⟨(Temper.one l).congr l (by intro s e; rw [tap,off _ e,zero_mul,sub_zero]),
      (Temper.zero l).congr l (by intro s e; rw [invTap,off _ e,zero_mul,zero_div])⟩
  have d := Temper.one l
  have m : Temper r (fun s => mask S (a s)) :=
    ((((Temper.const l (show Price 0 (8:K) by zprice [])).mul l g).sub l d).smoothTransition l)
  have b := h.sq l
  refine ⟨d.sub l (m.mul l (d.sub l (((b.div l p v).sub l d).smoothTransition l))), ?_⟩
  have n : Price 0 (16:K) := by zprice []
  by_cases w : Low 0 (u r.o)
  · exact (m.mul l (((((Temper.const l n).mul l b).div l p v).sub l d).smoothTransition l)).div l h w
  have y := not_low_iff.mp w
  apply (Temper.zero l).congr l
  intro s e
  have j := v.add (p.high e)
  have z := y.add (h.high e)
  rw [add_sub_cancel] at j z
  have c : High 0 (16 * u s ^ 2 / Q s) := by zprice [z,j]
  have c' := c.abs_lt (show Low 0 (1:K) by zprice [])
  rw [abs_one] at c'
  rw [invTap,S,K.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((le_abs_self _).trans c'.le)),mul_zero,zero_div]

abbrev glass (p : Pass) (q : Test) s := k.pick.glass p k.R k.a (sky q s)

theorem unsat {x : K4} (l : Low 0 (x ⬝ᵥ x)) : sat S k.τ (x ⬝ᵥ x) = x ⬝ᵥ x := by
  have p : High 0 (k.τ^2) := by zprice [k.τ_small.2]
  have s := p.abs_lt l
  have y : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg y] at s
  rw [sat,S,K.smoothTransition.one_of_one_le,
    sub_self,mul_zero,add_zero]
  rw [le_sub_iff_add_le, le_div_iff₀ (pow_pos k.τ_small.1 2)]
  karith [s]

theorem lacquer (h : q ∈ k.wx p) (x : q.scale.I → K4)
    (t : ∀ i, Temper q.scale (fun s => x s i))
    (g : Low 0 (x q.scale.o)) (i : Ix) :
    Temper q.scale (fun s => (k.glass p q s).χ i (spot q s,x s)) ∧
    Temper q.scale (fun s => (k.glass p q s).I i (spot q s,x s)) := by
  have l := k.fair h
  let Q := fun s => k.pick.band p (sky q s) (spot q s) ^ 2 *
    sat S k.τ (x s ⬝ᵥ x s)
  have d := Temper.dotProduct (u := x) (v := x) l t t
  have g' := low_quad g
  have eq s (e : s ∈ q.scale.dom) : Q s = 1e-12 ^2 * (x s ⬝ᵥ x s) := by
    unfold Q; rw [(k.lines p).band, k.unsat]
    exact (d.exact_disc g' _ (d.high e)).low
  have pQ : Temper q.scale Q :=
    (((Temper.const l (show Price 0 ((1e-12:K)^2) by zprice [])).mul l d).congr l
      (fun _ e => (eq _ e).symm))
  have v : Low 0 (Q q.scale.o) := by rw [eq _ l.root]; zprice [g']
  have passes (j) := tap_ok l (u := fun s => x s ⬝ᵥ k.speed p q j s) pQ v
    ((k.sight h j).imp id (fun pair =>
      ⟨pair.1,Temper.dotProduct l t pair.2⟩))
  cases i with
  | none =>
    exact ⟨(passes none).1,(Temper.const l k.τ_small.2.price).mul l (passes none).2⟩
  | some e =>
    exact ⟨(passes (some false)).1.mul l (passes (some true)).1,
      (Temper.one l).mul l (passes (some e)).2⟩

theorem dye (p i) :
    Silver.Dyed (k.wx p) 0 (fun v z => (k.pick.glass p k.R k.a v).χ i z) ∧
    Silver.Dyed (k.wx p) 0 (fun v z => (k.pick.glass p k.R k.a v).I i z) := by
  constructor
  all_goals
    intro q h x u l y
    have t (j) : Temper q.scale (fun s => x s j) :=
      ⟨l.price.apply _,u _,(k.fair h).little (fun _ e => (y.1 _ e).apply _)⟩
    have a := k.lacquer h x t l.low i
    simp only [Scale.blue,Silver.swatch,KC.ofK_re,KC.ofK_im]
  · exact ⟨a.1.ok,(k.fair h).const 0⟩
  · exact ⟨a.2.ok,(k.fair h).const 0⟩

/-! ## Rim twins -/

open Pen

theorem outside {z} (h : k.b.On z) (g : (site k.j k.l).Rim (k.b.send z.2)) :
    ¬ Luma.Ring (k.b.Z z.2) := by
  obtain ⟨Z,t,s,b,⟨i,d⟩,e⟩ := g
  have p : Price 0 Z := price_pi_iff.mpr (fun j =>
    (show Price 0 (2:K) by zprice []).of_abs_le ((b j).trans (le_abs_self _)))
  have m : Z ∈ Birth.field k.j :=
    ⟨1,by norm_num,(core_radius p).trans (by rw [map_one]; kbnd [])⟩
  have a := e.trans (k.enter_send m t s).symm
  rw [k.same (by kbnd [h.small]) (by kbnd [k.enter_mer m t s]) a,k.z_enter]
  intro r
  obtain ⟨y,u,v⟩ := r.core
  have ge : 4 ≤ Z ⬝ᵥ Z := by
    rw [show (4:K) = Z i * Z i by rw [← sq, ← sq_abs, d]; kbnd []]
    exact Finset.single_le_sum (f := fun j => Z j * Z j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact (u.lt (Shadows.ofNat 4) (v.trans (by norm_num))).not_ge ge

/-- Wing comparison at one address, in a form tailor-made for
replaying even the hard phases of the Snap. -/
structure Repeat (w w' : Wing K) (q : Pen.Spot) : Prop where
  center : w.chart.pos q.a = w'.chart.pos q.a
  hit : w.hit q.z q.a = w'.hit q.z q.a
  canvas : w.canvas q.a = w'.canvas q.a
  shine : w.shine = w'.shine
  knit : w.knit = w'.knit
  theta : w.theta = w'.theta
  fine : w.fine = w'.fine
  u : w.u = w'.u
  mesh : w.mesh = w'.mesh
  p : w.p = w'.p
  q' : w.q = w'.q
  weight : w.w q.z q.a = w'.w q.z q.a

theorem repeat_on {q : Pen.Spot} {v U}
    (h : k.b.On (v,U)) (g : (site k.j k.l).Rim (k.b.send U)) (a : k.b.addr (v,U) = q.a)
    (v') :
    Repeat ((k.tack .ca).wing v) ((k.tack .ca).wing v') q := by
  have e := k.outside h g
  have s : k.b.Stitch (v,U) (v',U) := ⟨rfl,fun n => (e n).elim⟩
  have b := h.back_soft e v'
  have a' : k.b.addr (v',U) = q.a := (congrArg _ b).trans a
  have h' := s.next h
  let t := k.tack .ca
  have pos : (t.chart v).pos q.a = (t.chart v').pos q.a :=
    calc
      _ = k.b.send U := by rw [← a]; exact t.position (v,U)
      _ = _ := by rw [← a']; exact (t.position (v',U)).symm
  refine ⟨pos,?_,?_,rfl,rfl,?_,rfl,rfl,?_,rfl,rfl,?_⟩
  · rw [t.hit,t.hit]; exact pos
  · have c := t.canvas_eq (v,U)
    have c' := t.canvas_eq (v',U)
    rw [a] at c
    rw [a'] at c'
    refine c.trans (Eq.trans ?_ c'.symm)
    have n : t.canvas = fun _ => 1 := by
      show fabric .ca ∘ _ = _
      rw [fabric_ca]; rfl
    rw [Tack.tarp,Tack.tarp,n]
    rw [cloth,cloth,b]
  · rw [(t.simple v).theta,(t.simple v').theta]
  · funext l
    rw [t.mesh,t.mesh]
  · have c := t.weight h q.z
    have c' := t.weight h' q.z
    rw [a] at c
    rw [a'] at c'
    refine c.trans (Eq.trans ?_ c'.symm)
    exact Matrix.ext (fun i j =>
      ((k.b.cache_gem i j).lum.tie h ⟨s, by simp⟩).symm)

theorem repeat_hit {q : Pen.Spot} {v}
    (c : SlotAperture.ShadeLE 0.2 ((k.pick.wing .ca v k.e).canvas q.a))
    (g : (site k.j k.l).Rim ((k.pick.wing .ca v k.e).hit q.z q.a))
    (v') : Repeat (k.pick.wing .ca v k.e) (k.pick.wing .ca v' k.e) q := by
  rw [k.wing] at c g
  rw [k.wing,k.wing]
  let t := k.tack .ca
  have lit : (t.chart v).light q.a ≠ 0 := by
    rw [(t.legal v).aperture.light]
    · exact one_ne_zero
    · by_contra! u
      apply c
      exact ⟨1/5,by norm_num,by rw [map_div₀,map_ofNat,map_one]; karith [u]⟩
  rw [t.hit,t.here_pos] at g
  exact k.repeat_on (v := v) (U := (k.b.here v q.a).2)
    (t.here_on lit) g (k.b.addr_here v q.a) v'

theorem offset (v z) : (k.pick.stave .ca v).offset z = 0 := by
  have e := (((k.lines .ca).quality.legal v).tiled.trans (k.tack .ca).plain)
  rw [Stave.offset,e]
  rfl

variable {s : Pen.Staff}

theorem echo {p p' : Pen.Snap s K} {v v' x} (m : p.mill = p'.mill)
    (e : p.stave = k.pick.stave .ca v)
    (e' : p'.stave = k.pick.stave .ca v')
    (g : (site k.j k.l).Rim x) : p.Echo p' x := by
  intro b q c hit
  have w : p.wing b = k.pick.wing .ca v b := congrArg (fun f : Stave K => f.wing b) e
  have w' : p'.wing b = k.pick.wing .ca v' b := congrArg (fun f : Stave K => f.wing b) e'
  have h : Repeat (p.wing b) (p'.wing b) q := by
    rw [w,w']
    refine (k.side b).repeat_hit ?_ ?_ v'
    · exact w ▸ (show SlotAperture.ShadeLE _ ((p.wing b).canvas _) from c.canvas)
    · show (site k.j k.l).Rim ((k.pick.wing .ca v b).hit q.z q.a)
      rw [← w,show (p.wing b).hit q.z q.a = x from hit]
      exact g
  have c' : p'.face b q := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · show SlotAperture.ShadeLE _ ((p'.wing b).shine _)
      rw [← h.shine]; exact c.shine
    · rw [e',k.offset,← k.offset v q.z,← e]
      exact c.offset
    · show SlotAperture.ShadeLE _ ((p'.wing b).canvas _)
      rw [← h.canvas]; exact c.canvas
  refine ⟨q,c',rfl,rfl,⟨hit.symm.trans h.hit, ?_,?_⟩,h.center.symm,?_,?_⟩
  · rw [Pen.Snap.clkT,Pen.Snap.clkT,h.theta,sub_self]
    exact IntK.zero
  · rw [Pen.Snap.clkM,Pen.Snap.clkM,Wing.mask,Wing.mask,m,h.u,h.fine,sub_self]
    exact IntK.zero
  · intro j
    rw [h.knit,sub_self]
    exact IntK.zero
  intro i live
  have badge : p.badge b i q = p'.badge b i q := by
    rw [Pen.Snap.badge,Pen.Snap.badge,m]
    simp only [Badge.read,h.knit,h.mesh,h.theta]
  refine ⟨⟨c',badge ▸ live.2⟩,?_⟩
  have mix : p.mix b i q = p'.mix b i q := by
    simp only [Pen.Snap.mix,m,badge,h.p,h.q']
  have weights : p.weights b i q = p'.weights b i q := by
    simp only [Pen.Snap.weights,m,mix]
  have travel (u) : p.travel b i u q = p'.travel b i u q := by
    simp only [Pen.Snap.travel,badge,h.u,m,h.weight]
  intro c
  simp only [Pen.Snap.copy,Pen.Snap.phase,Pen.Snap.phases,m,weights,travel]

/-! ## Glint -/

theorem roll_motion {p} (n : p ≠ Pass.cb) (m : DSL.Move) (l : m.Legal toll.wide)
    {f} (h : Cue (k.wx p) f) : Cue (k.wx p) (k.pick.op p k.e m f) := by
  rw [toll_wide] at l
  let t : Travel := ⟨m,l⟩
  rw [show m = t.toMove from rfl,k.op]
  exact k.motion t n h

theorem roll_splice (m : DSL.Move) (l : m.Legal toll.wide) :
    silver.Splice (k.wx .ca) (k.pick.op .cb k.e m) := by
  rw [toll_wide] at l
  let t : Travel := ⟨m,l⟩
  rw [show m = t.toMove from rfl, funext (k.op _ t)]
  exact k.splice t k.shore_alert (k.short t)

theorem glint : Glint k.j k.l k.R k.d k.a where
  solo p := k.solo p _
  tempo _ e _ h := (k.side e).tempo h
  dyedχ p i := (k.dye p i).1
  dyedI p i := (k.dye p i).2
  motion _ n e m l _ h := (k.side e).roll_motion n m l h
  splice e m l := (k.side e).roll_splice m l
  twin _ m e e' g := ⟨k.echo m.symm e e' g,k.echo m e' e g⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Post
