module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Post
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.ReelTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Sails

/-!
# Sharp disk partition in the birth pass, and camera assembly

The split setup was made flexible enough for this application.
For its extra sharpness requirements we use

* readout of meridian masks along core curves,
* luminosity of all string and frame broadcasts from a boat.

After checking these we apply the split with a porch truncation
permitting use on all required rooms.

Finally we assemble the full camera (`launch`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KBnd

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

namespace Post

/-! ## Sharpness of meridian masking -/

variable (k : Post)

/-- It suffices to check an inert field on curves. -/
structure Inert (f : Fn) : Prop where
  fixed (v w x) : f (v,x) = f (w,x)
  same {Z} : Z ∈ Birth.field k.j → ∀ t z, f (0,k.l.X Z t z) = f (0,k.l.X Z 0 0)

theorem inert_clear {f} (h : k.Inert f) (u : UniformZ brass f)
    (a : ∀ {Z}, Curve Z → Set.MapsTo Z delta (Birth.field k.j) →
      Arc (fun i => f (0,k.l.X (Z i) 0 0))) : k.Clear f := by
  refine ⟨u, ?_, fun _ => h.fixed _ _⟩
  intro w
  let F := fun x => f (Lamp.raise w x)
  have e {Z} (m : Z ∈ Birth.field k.j) (t z ψ) :
      k.l.profile F Z t z ψ = f (0,k.l.X Z 0 0) :=
    (h.fixed _ _ _).trans (h.same m t z)
  refine ⟨fun m t z ψ => (e m t z ψ).trans (e m _ z ψ).symm,
    fun m _ _ => (Hol.const _).congr (fun _ _ => (e m _ _ _).symm),
    fun z => ⟨?_,fun m _ _ => (e m _ _ _).trans (e m _ _ _).symm,fun c d _ =>
      (a c d).congr fun i h => (e (d h) _ _ _).symm⟩⟩
  intro Z m
  rw [funext (e m _ _)]
  exact Trig.const _

theorem range_enter (Z t z) : mer (k.enter Z t z) = krad (Birth.Y k.j Z) := by
  rw [← k.krad_eq,k.z_enter]

theorem small_enter {Z} (c : Core Z) (t z) : mer (k.enter Z t z) ≤ 0.01 := by
  have h := Tower.core_mer (b := k.b) (U := k.enter Z t z) (by rw [k.z_enter]; exact c)
  have g : k.b.l ≤ 0.001 := k.b.ready.radius
  exact h.le.trans (by kbnd [g,k.b.pos])

theorem inert {Y y} (p : k.b.Broadcast Y y)
    (e : ∀ v w U U', k.b.Z U = k.b.Z U' → Y (v,U) = Y (w,U')) : k.Inert y where
  fixed v w x := by
    by_cases h : k.b.Near x
    · obtain ⟨U,r,rfl⟩ := h
      have g : mer U ≤ 3 := by kbnd [r]
      rw [p.play _ g,p.play _ g]
      exact e _ _ _ _ rfl
    · rw [p.far h,p.far h]
  same {Z} m t z := by
    rw [← k.enter_send m,← k.enter_send m]
    by_cases r : krad (Birth.Y k.j Z) ≤ 3
    · have g t z : mer (k.enter Z t z) ≤ 3 := (k.range_enter ..).trans_le r
      rw [p.play _ (g ..),p.play _ (g ..)]
      apply e
      rw [k.z_enter,k.z_enter]
    have g t z : ¬ k.b.Near (k.b.send (k.enter Z t z)) := by
      rintro ⟨U,b,u⟩
      apply r
      rw [← k.range_enter Z t z, ← k.same_mer (by kbnd [b])
        (by kbnd [k.enter_mer m t z]) u]
      kbnd [b]
    rw [p.far (g _ _),p.far (g _ _)]

theorem r2 (U : K4) : Boat.r2 U = krad (Birth.Y k.j (k.b.Z U)) ^ 2 := by
  rw [k.krad_eq, Boat.mer_sq]
  rfl

end Post

namespace Captain

variable (k : Captain)

abbrev central := k.post none

theorem central_bot (U) : bot2 U = k.central.b.l • k.central.b.Z U := by
  rw [← k.central.b.radius, ← k.central.ring, k.central.y]
  exact k.crew.none_bot _

theorem central_mark (v U i) :
    Boat.mark i (v,U) =
      K.smoothTransition (5 - Boat.r2 U) * (k.central.b.l • k.central.b.Z U) i := by
  rw [← k.central_bot]
  fin_cases i <;> rfl

theorem central_inert (i) : k.central.Inert (fun z => k.crew.map.mer z i) :=
  k.central.inert (k.central.b.mark_signal i).broadcast fun v w U U' e => by
    rw [k.central_mark,k.central_mark,k.central.r2,k.central.r2 U',e]

theorem central_grain {Z} (h : Curve Z) :
    Grain k.crew.map.l 0 (fun i => k.central.b.l • Z i) := by
  show Grain k.central.b.l _ _
  refine ⟨le_rfl,(Arc.const _).smul h.arc,fun i => ?_,fun i t d => ?_⟩
  · rw [neg_zero,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ k.central.b.pos.ne']
    exact price_pi_iff.mp h.core.price i
  · rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,smul_eq_mul,
      mul_div_cancel_left₀ _ k.central.b.pos.ne']
    exact high_pi_iff.mp (h.close _ d) i

theorem sharp {f} (h : Sharp k.crew.map.l f)
    (u : UniformZ brass (fun z => f (k.crew.map.mer z))) :
    k.central.Clear (fun z => f (k.crew.map.mer z)) := by
  refine k.central.inert_clear
    ⟨fun v w x => congrArg f (funext fun i => (k.central_inert i).fixed v w x),
      fun m t z => congrArg f (funext fun i => (k.central_inert i).same m t z)⟩ u ?_
  intro Z c d
  refine (h.arc (k.central_grain c)).congr fun i hi => congrArg f ?_
  show _ = k.central.b.readout _
  rw [← k.central.enter_send (d hi), k.central.b.readout_send _
    (by kbnd [k.central.small_enter (c.core_at hi) 0 0]),k.central_bot,k.central.z_enter]

end Captain

namespace Post

/-! ## Broadcasts on each wing -/

variable (k : Post)

theorem staff (i j) : k.b.Brilliant false (fun z => k.b.staff z i j) := by
  apply (Brilliant.dot (k.port i)
    (fun m => (k.b.fore_gem m j).2.relax false)).congr
  rintro ⟨v,U⟩ _
  show _ = (k.b.cfg.J (k.b.trail v (k.b.astern (v,U))) * k.b.fore (v,U)) i j
  rw [show k.b.trail v (k.b.astern (v,U)) = U from k.b.right ..]
  rfl

theorem base (i j) : k.b.Brilliant false (fun z => k.b.base z i j) := by
  have d {z} (h : k.b.On z) : Low 0 (k.b.cfg.J z.2).det :=
    k.b.warm.det (by kbnd [h.bound])
  have inv i j : k.b.Brilliant false (fun z => (k.b.cfg.J z.2)⁻¹ i j) := fun _ _ h =>
    Temper.inverse h.fair (fun i j => k.port i j h) (d h.origin) i j
  apply (Brilliant.dot
    (fun r => Brilliant.dot (fun q => inv q i)
      (fun q => (k.b.metric_gem q r).2.relax false)) (fun r => inv r j)).congr
  intro z h
  let J := k.b.cfg.J z.2
  have a : J*J⁻¹=1 := Matrix.mul_nonsing_inv _ (d h).ne_zero.isUnit
  show (J⁻¹ᵀ * (Jᵀ * k.b.base z * J) * J⁻¹) i j = _
  rw [mul_assoc,mul_assoc _ J,a,mul_one,← mul_assoc,← Matrix.transpose_mul,a,
    Matrix.transpose_one,one_mul]

theorem note (n) : k.b.Brilliant false (k.b.note n) := by
  have vol : k.b.Brilliant false k.b.volume := fun _ _ h =>
    Temper.det h.fair (fun i j => k.staff i j h)
  have dens : k.b.Brilliant false k.b.density :=
    vol.inv fun _ h => (k.b.volume_price (by kbnd [h.bound])).low
  have pair i j : k.b.Brilliant false (fun z => k.b.toBoat.pair z i j) :=
    Brilliant.dot (fun r => k.staff r i) (fun r => k.base r j)
  cases n with
  | volume => exact vol
  | density => exact dens
  | entry r i =>
    cases r with
    | velocity => exact k.staff i 3
    | low j => exact vol.mul (pair j i)
    | high j =>
      exact dens.mul (show k.b.Brilliant false (fun z => (k.b.toBoat.pair z)⁻¹ i j) from fun _ _ h =>
        Temper.inverse h.fair (fun i j => pair i j h)
          (k.b.det_pair (by kbnd [h.origin.bound])).low i j)

theorem shutter_arc {u} (h : k.b.Live false arc u) :
    Arc (fun i => k.b.shutter (u i).2) := by
  let v : K → K4 := fun i => ![0,0,(u i).2 2,(u i).2 3]
  show Arc (fun i => k.b.shutter (v i))
  apply k.b.shutter_arc (g := v) _ (fun i d => (h.on i d).bound.trans (by kbnd []))
  · intro i d
    show Price _ ((u i).2 3 / _ - (u 0).2 3 / _)
    rw [← k.b.ypos, ← k.b.ypos]
    exact (y_close (h.wire.close _ d)).price
  · refine arc_pi_iff.mpr fun j => ?_
    fin_cases j
    · exact .const _
    · exact .const _
    · exact ((Arc.const _).mul (k.b.X_lum h.harden)).congr fun _ _ => k.b.x_mer _
    · exact ((Arc.const _).mul (k.b.Y_lum h.harden)).congr fun _ _ => k.b.y_mer _

theorem shutter_same {U U'} (e : k.b.Z U = k.b.Z U') :
    k.b.shutter U = k.b.shutter U' := by
  unfold Boat.shutter
  have t : U 3 = U' 3 := by
    rw [← k.b.y_mer U, ← k.b.y_mer U']
    unfold Tower.Y
    unfold Tower.Z at e
    rw [← k.b.c.b_mer U, ← k.b.c.b_mer U']
    rw [e]
  rw [t,k.r2,k.r2 U',e]

theorem shutter_lum : k.b.Luminous false (fun z => k.b.shutter z.2) := by
  intro S u h
  cases h.wire with
  | sharp | yaw => exact k.shutter_arc h
  | chord g =>
    exact h.fair.congr (h.fair.const _) fun _ _ => k.shutter_same (g.mer _)
  | eqn e => exact k.shutter_same e.mer.symm

theorem string {f} (h : k.Clear f) : k.b.Luminous false (k.b.string f) := by
  obtain ⟨p,pay⟩ := k.payment h
  have l := h.wide.lifts.comp k.b.air_lifts (fun _ _ => trivial)
  have c := (k.luminous h).primitive (l.mono (Set.subset_univ _)) (fun z g => pay z g.on)
  apply ((Luminous.const k.b.cfg.len).mul c).congr
  intro z _
  rw [primitive,Function.comp_def,boxZ_eq_unitZ ((l.comp (k.b.at_lifts z) (fun _ _ => trivial)).mono
    (Set.subset_univ _)),Cart.content_k,sub_zero,smul_eq_mul,← mul_assoc]
  have e (t) : Cart.boxMap 0 (k.b.time z) t = t * k.b.time z := by
    show 0 + (k.b.time z - 0) * t = _
    rw [zero_add,sub_zero,mul_comm]
  simp only [e]
  rfl

theorem wider {y i j o r o' r'}
    (b : k.b.m.Band i o r y) (w : i ≤ j ∧ o' ≤ o ∧ r ≤ r') :
    k.b.m.Band j o' r' y := by
  unfold Mount.Band at b ⊢
  split at b
  · rename_i e; rw [ite_eq_left e]
    exact b.trans (mul_le_mul_of_nonneg_right w.1 k.b.pos.le)
  · rename_i e; rw [ite_eq_right e]
    exact ⟨(mul_le_mul_of_nonneg_right w.2.1 k.b.pos.le).trans b.1, b.2.trans w.2.2⟩

theorem zone {U} (h : k.b.Zone U) (v) : k.b.On (v,U) := by
  have c := h.core v
  exact Mark.lineup ⟨k.wider c.band (by kbnd []), c.time.trans (by kbnd [])⟩

theorem loud {f} (u : UniformZ brass f) (p : k.Echoing f) : k.Clear f := by
  suffices h : Cue (k.wx .ca) (fun z => (f z : KC)) by simpa using (Lamp.cue_spectrum.mp h).re
  refine ⟨u.lifts.ofK,fun q m => ?_⟩
  rcases k.radio_cases m with i|r
  · exact (cue_iso.mpr ⟨u.lifts.ofK,fun z _ a b => (u.hol z a b).ofK⟩).passes _ i
  · simp only [Scale.blue,KC.ofK_re,KC.ofK_im]
    exact ⟨k.broadcast p m r,(k.fair m).const 0⟩

theorem clear_play {Y r q} (h : k.b.Payload r q Y) (rm : k.b.Room r)
    (l : k.b.Luminous false Y) (u : UniformZ brass (k.b.play Y)) :
    k.Clear (k.b.play Y) := by
  have p := (h.signal rm).broadcast
  refine k.loud u ⟨?_,(k.shutter_lum.mul l).congr
    (fun z a => (p.play z.1 a.small).symm)⟩
  rintro ⟨v,x⟩ no
  by_contra n
  obtain ⟨U,m,rfl⟩ := p.support n
  change k.b.radio _ _ ≠ _ at n
  rw [p.play v (by kbnd [m])] at n
  exact no ⟨_,k.zone (k.b.shutter_zone (left_ne_zero_of_mul n) mem_disc_self) v,rfl⟩

end Post

variable [HullTheory] [AxK.Theory] [RawTheory] [Entry] [Warden.RepairTheory]

theorem Post.fee (k : Post) : 1e100*k.b.w ≤ brass := by
  have f : 1000 * s 476.81 ≤ brass := k.fare .ca
  linarith only [f,k.room,k.b.nonneg]

theorem Post.space (k : Post) : k.b.Room brass :=
  ⟨by linarith only [k.fee,k.b.nonneg,k.b.le]⟩

namespace Captain
open scoped KArith

/-! ## Sharp weather admission -/

variable (k : Captain)

def climate : Climate where
  w := brass
  nonneg := k.central.b.nonneg.trans k.central.space.width
  clear := k.central.Clear
  const := Lamp.Spectrum.const
  add := Lamp.Spectrum.add
  mul := Lamp.Spectrum.mul
  diff h _ := h.dif_spacetime k.cup.good.lamp _
  uniform h := h.wide
  jump v v' i := v = v' ∧ Ward.Lattice hall.mz i

theorem admission : k.crew.Admission k.climate where
  fee := k.central.fee
  symmetry := by
    rintro v w i ⟨rfl,h⟩
    obtain ⟨t,z,e,_⟩ := h
    refine ⟨⟨t,z,e⟩, ?_⟩
    show ∀ x, k.f.g v _ = i.m * k.f.g v x * _
    rw [k.ready.nom]
    exact k.home.nom_period k.R v i ⟨_,_,e,by assumption⟩
  post := k.sharp
  note p n :=
    let l := k.post p
    l.clear_play (Boat.note_payload l.space n) l.space (l.note n).luminous
  string p {_ _} h :=
    let l := k.post p
    l.clear_play (Boat.string_payload (b := l.b.toBoat) l.space h.toPaid)
      l.space (l.string h.clear)

/-! ## Porch truncation -/

def ringlet : Fn := fun z => K.smoothTransition (105 + (-100) * Boat.r2 z.2)

theorem ringlet_support {v U} (n : ringlet (v,U) ≠ 0) : mer U ≤ 1.04 := by
  by_contra! h
  apply n
  apply K.smoothTransition.zero_of_nonpos
  rw [Boat.r2,← Boat.mer_sq]
  karith [h,sq_nonneg (mer U-1.04)]

theorem ringlet_add (v w U t z) : ringlet (v,U + shift t z) = ringlet (w,U) := by
  unfold ringlet
  dsimp
  rw [Boat.r2,← Boat.mer_sq,Boat.mer_add,Boat.mer_sq]
  rfl

theorem signal : k.central.b.Signal brass ringlet where
  support n := by kbnd [ringlet_support n]
  deck _ _ _ _ := ringlet_add ..
  lifts := ((LiftsOn.const _).add ((LiftsOn.const _).mul
    (((LiftsOn.id.snd.apply 2).pow _).add ((LiftsOn.id.snd.apply 3).pow _)))).smoothTransition
  hol {u} r {g} a d := by
    have p i (hi : i ∈ delta) : Price 0 (Boat.r2 (g i).2) :=
      Boat.r2_price ((Boat.mer_near (U := u.2) (by kbnd [r])
        (disc_anti k.central.space.nonneg (d hi).2)).trans (by kbnd [r]))
    exact Boat.arc_knob (Price.ofNat 100).neg
      (((a.snd.apply 2).pow _).add ((a.snd.apply 3).pow _)) (fun _ h => (p _ h).sub (p _ zero_mem_delta))

def rim := k.central.b.radio ringlet

theorem full (v) {U} (r : mer U ≤ 1.01) : k.rim (v,k.central.b.send U) = 1 := by
  rw [rim,k.signal.broadcast.play _ (by kbnd [r])]
  apply K.smoothTransition.one_of_one_le
  rw [Boat.r2,← Boat.mer_sq]
  have m : 0 ≤ mer U := (abs_nonneg _).trans (Boat.sides U).1
  kbnd [r,m]

theorem rim_clear : k.climate.clear k.rim := by
  refine k.central.inert_clear (k.central.inert k.signal.broadcast (by
    intro v w U U' e
    dsimp only [ringlet]
    rw [k.central.r2,k.central.r2 U',e]))
    (k.signal.radio_width k.central.space.width) ?_
  intro Z c d
  refine (Arc.const 1).congr fun i h => ?_
  rw [← k.central.enter_send (d h)]
  exact (k.full _ (by kbnd [k.central.small_enter (c.core_at h) 0 0])).symm

theorem range (z) : k.rim z ∈ Set.Icc 0 1 := by
  obtain ⟨v,x⟩ := z
  by_cases e : k.rim (v,x) = 0
  · rw [e]; exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨U,r,rfl⟩ := k.signal.broadcast.support e
  rw [rim,k.signal.broadcast.play _ (by kbnd [r])]
  exact ⟨K.smoothTransition.nonneg _,K.smoothTransition.le_one _⟩

theorem sealed : Seal k.climate k.crew.map k.rim where
  scalar := by
    refine ⟨⟨k.rim_clear,fun z => Price.one.of_le (k.range z).1 (k.range z).2⟩,?_⟩
    intro v w i j
    obtain ⟨_,_,h⟩ := (k.admission.band none).wind j
    exact h.scalar k.signal.broadcast fun _ _ => ringlet_add ..
  range := k.range
  zone := by
    rintro ⟨v,x⟩ n
    suffices h : k.crew.map.check (v,x) from ⟨k.crew.check_spot h,h⟩
    obtain ⟨U,r,rfl⟩ := k.signal.broadcast.support n
    rw [rim,k.signal.broadcast.play _ (by kbnd [r])] at n
    refine ⟨_,_,(k.crew.seat none).mer U,?_,(k.central.send (by kbnd [r])).symm⟩
    rw [← Crew.radius,k.crew.r_mer]
    exact ringlet_support n

theorem rim_one (v) {x} (h : x ∈ Birth.room 1) : k.rim (v,x) = 1 := by
  obtain ⟨Z,m,t,z,rfl⟩ := k.cup.contains (X := x) (by
    rw [show (-0.02 : K) = K.real (-(2/100)) by rw [map_neg,map_div₀,map_ofNat,map_ofNat]; kbnd []]
    exact h _ (by norm_num))
  have s : mer (k.central.enter Z t z) ≤ 1.002 :=
    (k.central.range_enter ..).trans_le (k.cup.bottom m)
  have d := k.central.field (U := k.central.enter Z t z) (by kbnd [s])
  rw [k.central.z_enter] at d
  change k.rim (v,k.central.l.X _ _ _) = _
  rw [← k.central.enter_send d]
  exact k.full v (by kbnd [s])

/-! ## Partition -/

def bin (p : Net.Pen) : ↥C := ⟨Net.cell p,k.pen p⟩

theorem there {p v x} (h : k.crew.map.live p (v,x)) :
    D.Studio.Rescue.There (k.d.booths (k.bin p) v) x := by
  let l := k.post p
  show D.Studio.Rescue.There (l.pick.wing .ca v l.e) x
  rw [l.wing]
  obtain ⟨U,g,e⟩ := k.crew.target h
  let z := (v,U)
  have a : l.b.Core (l.b.astern z) := g.zone.core v
  have w : l.b.cfg.awakeVal = 1 := by
    have n : l.b.cfg.awake = true := k.ready.awake l.member false
    simp [Bow.Setup.awakeVal,n]
  let t := l.tack .ca
  have f : t.canvas z = 1 := congrFun Post.fabric_ca _
  refine ⟨l.b.addr z, ((t.position z).trans e).symm, ?_,?_⟩
  · show _ ≤ (t.wing z.1).shine _
    rw [t.shine,Tower.shine,w,one_mul,Mount.shine,Shade.band_full l.b.pos (by kbnd [])
      (l.wider a.band (by kbnd []))]
    kbnd []
  · show _ ≤ (t.wing z.1).canvas _
    rw [t.canvas_eq,Tack.tarp,f,mul_one,Tower.cloth,w,one_mul,Mount.canvas,
      Shade.full l.b.pos (by kbnd [])
        ⟨l.wider a.band (by kbnd []),a.time.trans (by kbnd [])⟩]
    kbnd []

theorem calm {x} (h : x ∈ Birth.room 1) (v) : Split.grad k.rim (v,x) = 0 := by
  have r : HolAt k.rim (v,x) := ⟨_,(k.climate.uniform k.rim_clear).hol _⟩
  funext i
  exact still (r.comp ((HolAt.const v).pair HolAt.id)) (fun _ => k.range _)
    (.inr (k.rim_one v h)) _

variable {T : Split.Mat} {p : ℝ}

theorem smooth (g : Tensor k.climate p T) : (Fill.Birth.site k.j k.l).Regular (freeze T) where
  symm _ _ := g.symm _
  period _ _ h := g.jump ⟨rfl,h⟩
  sharp := Lamp.Spectrum.matrix (fun i j => (g.entry i j).clear)

theorem cost (g : Tensor k.climate p T) : Price p (freeze T) :=
  price_pi_iff.mpr fun _ => price_pi_iff.mpr fun _ =>
    price_matrix_iff.mpr fun i j => (g.entry i j).price _

theorem tensor {d} (h : (Fill.Birth.site k.j k.l).Regular d) (pd : Price p d) :
    Tensor k.climate p (Function.uncurry d) where
  entry i j := ⟨h.sharp.entry i j,fun _ =>
    price_matrix_iff.mp (price_pi_iff.mp (price_pi_iff.mp pd _) _) i j⟩
  jump := by rintro v w i ⟨rfl,l⟩; exact h.period v i l
  symm _ := h.symm _ _

theorem diverge (g : Tensor k.climate p T) (v x) : divergence k.crew.map.Γ T (v,x) =
    EE.Spot.divDen (nom k.R v) (freeze T v) x := by
  rw [← k.ready.nom]
  exact divergence_eq _ _ g.symm _

variable [Cal.ZoomTheory] [EE.Theory]

theorem partition : (Fill.Birth.site k.j k.l).Partition k.d.booths (Birth.room 1) (nom k.R) := by
  intro d q h pd
  have t := k.tensor h pd
  obtain ⟨f,S,r⟩ := k.admission.setup.split k.bin k.sealed t
  have cost : 66*k.climate.w ≤ Patch.Site.loss := by
    show _ ≤ 1e20*k.climate.w
    linarith only [k.climate.nonneg]
  refine ⟨fun i => freeze (S i),
    ⟨?_,fun i => k.smooth (r.tensor i),fun i =>
      (k.cost (r.tensor i)).mono (sub_le_sub_left cost _),?_,?_⟩⟩
  · intro v x m
    show ∑ i, S i (v,x) = _
    rw [r.sum_tensor,k.rim_one v m,one_smul]
    rfl
  · intro i v x n
    obtain ⟨live,p,rfl,a⟩ := r.support i (v,x) (.inr n)
    exact k.there ⟨(k.sealed.zone live).2,a⟩
  · intro i v x m p hd
    rw [← k.diverge (r.tensor i),r.div _ _ (k.calm m v),k.diverge t]
    exact (((r.scalar i).price _).smul hd).mono (by linarith only [cost,k.climate.nonneg])

end Captain

/-! ## Shimmer and camera assembly -/

variable [Cal.ZoomTheory] [EE.Theory] [Warden.LowTheory]

theorem Captain.shimmer (k : Captain) : Shimmer k.j k.l k.R k.d where
  temper _ _ h := Post.root_tone k h
  glint {a} m := Post.glint ⟨k,a,m,false⟩
  split := k.partition

variable [Radii.Spec] [Early] [Commodore] [ReelTheory]

omit [Desk] [Desk.Compact] [Scenario] in
theorem launch : Studio where
  camera_deck j h c := by
    have p := ReelTheory.plays j h c
    obtain ⟨d,f,b,accept⟩ := Commodore.assemble _ _ _ h c p
    exact ⟨d,accept (Captain.shimmer ⟨j,_,_,d,f,h,c,p,b⟩)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Disk.Admiralty.launch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty
