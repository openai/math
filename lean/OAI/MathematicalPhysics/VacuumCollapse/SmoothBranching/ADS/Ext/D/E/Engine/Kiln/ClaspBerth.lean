module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Seat criterion and axial tones

In this and subsequent files we prove the clasp laws, spelling out
the operations in the late-stage era cabin. We work under geometric
and calendar hypotheses, to be discharged later.

Here we characterize the cabin via its seats. For the purposes of
late ages we need neither the broader widths for the scene nor the
moving-label probes. It is enough to control ordinary day weather,
plus lifts, supports, periodicity and symmetry. We will usually
check these conditions on **seats**, not speeds nor summed fields.

Using this criterion, we prove cabin closure and cost laws for the
elementary operations as well as the axial acquisitions. In
particular, resolution into pure tones by a tablet index, with a
sharp offset bound on host channels (see below § Axial tones).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Place Aurora Rotate
open scoped ArrayFast ZoomCalc.Tablet Classical

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]

variable {m : Menu} {b : Book}

namespace ClaspDesk

abbrev screen (o : Office b) (e : Age) : Show o.toJar := e.showing o.toJar

/-- Allowed seats in the vault. -/
structure Spot (o : Office b) (e : Age) (d : PixelSite) (l : Label b.page) : Prop where
  int : CartInt l
  adm : (screen o e).Admits d l
  vault : Vault o d.2.2

abbrev scene (o : Office b) (e : Age) := (screen o e).canvas
abbrev zoom (o : Office b) (e : Age) := (screen o e).ZoomPose (screen o e).day

variable (o : Office b) (e : Age)

def partner (v : Air) (φ : Iso) (d : PixelSite) : PixelSite :=
  (v, d.2.1, φ.pos d.2.2)

/-- A good cabin tray. -/
structure Berth (s : Seats b.page) : Prop where
  lift : LiftsOn (Function.uncurry s) {z | CartInt z.2}
  spot {d l} : CartInt l → s d l ≠ 0 → Spot o e d l
  symm {l} : CartInt l → ∀ d, (s d l).IsSymm
  loop {l} : CartInt l → ∀ v X, PeriodicZ fun θ => s (v, θ, X) l
  move {l} : CartInt l → ∀ {d v φ}, Dance b d.1 v φ → s (partner v φ d) l = φ.mat (s d l)
  air {l} : CartInt l → ∀ {d}, zoom o e d →
    Arc (fun t => (screen o e).dye (d t) l • s (d t) l)

/-- Using position weather already controls raw holomorphy on the much
narrower discs used in Fourier printing. -/
structure Boarding : Prop where
  late : e.stage = .late
  canvas : (scene o e).Valid
  stable : (o.hearth e).space.Stable
  mean {f} : Cabin o e f → (o.hearth e).Has (center f)
  basic {f} : Cabin o e f → ∀ a, o.plan.Basic (Clock.osc (f a))
  wide : 0 ≤ o.wide
  entropy {X} : Vault o X → Clock.Weight (o.plan.here X) (10*o.wide)
  dc : 0 ∉ o.plan.range
  price {d l} : Spot o e d l → Price (-o.wide) l
  raw (f : PixelSite → KC) (l : Label b.page) : CartInt l →
    (∀ d, f d ≠ 0 → Spot o e d l) →
    Lifts f →
    (∀ d, zoom o e d → Arc (fun t => (screen o e).dye (d t) l * f (d t))) →
    UniformZ o.wide f

variable {o e}

omit [Request] [Design] [Forecast] [E.Size] [Place.Socket] in section

def act (φ : Iso) : KM →ₗ[KC] KM where
  toFun := φ.mat
  map_add' := φ.mat_add
  map_smul' _ _ := φ.mat_smul ..

theorem rot_move (φ : Iso) (v : KM) : Map.mat ⟨φ, false⟩ v = φ.mat v := by
  rw [Map.mat_apply]
  exact congrArg φ.mat (Matrix.ext fun _ _ => Map.scalar_apply ..)

end

end ClaspDesk

abbrev Packet.job (f : Packet m) := Function.uncurry f

variable {o : Office b} {e : Age}

namespace Cabin

open ClaspDesk

variable {f : Packet b.page} (h : Cabin o e f)
include h

theorem matrix : (scene o e).HasMatrix f.job :=
  fun i j => (h.has i j).1

theorem regular : Film.Regular o.wide f.job := h.matrix.regular
theorem lifts : Lifts f.job := h.regular.width.lifts

theorem vault_seat {d l} (hne : f.seats d l ≠ 0) : Vault o d.2.2 := by
  by_contra hv
  have e' : slice f.job d = fun _ => 0 := funext fun _ =>
    not_ne_iff.mp fun z => hv (h.vault z)
  apply hne
  rw [Packet.seats]
  change seat f.job d l = _
  rw [seat_slice, e', fourierCoeffZ_zero]

theorem spot {d l} (hl : CartInt l) (hne : f.seats d l ≠ 0) : Spot o e d l :=
  ⟨hl, h.matrix.carries hl hne, h.vault_seat hne⟩

theorem seats_symm (d l) : (f.seats d l).IsSymm := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.transpose_apply, Packet.seats, seat_entry, seat_entry]
  exact congrArg (seat · d l) (funext fun z => (h.symm z.1 z.2).apply i j)

theorem air {l} (hl : CartInt l) {d} (hz : zoom o e d) :
    Arc (fun t => (screen o e).dye (d t) l • f.seats (d t) l) :=
  arc_matrix_iff.mpr fun i j =>
    h.matrix.tunes (r := (screen o e).motion d) (.inl ⟨_, ⟨_, rfl, hz⟩, rfl⟩) i j l hl

theorem dance {d v φ} (hd : Dance b d.1 v φ) (l) :
    f.seats (partner v φ d) l = φ.mat (f.seats d l) := by
  let L := act φ
  have e' : slice f.job (partner v φ d) = fun z => L (slice f.job d z) :=
    funext fun _ => (h.move hd rfl (Set.mem_univ _)).trans (rot_move φ _)
  change seat f.job _ l = L (seat f.job d l)
  rw [seat_slice, e', seat_slice, map_fourierCoeffZ]

variable [FourierTheory]

theorem berth : Berth o e f.seats where
  lift := h.regular.seats.lift
  spot := h.spot
  symm _ _ := h.seats_symm ..
  loop := h.regular.seats.loop
  move _ := fun hd => h.dance hd _
  air := h.air

theorem publish_seats : publish f.seats = f :=
  funext fun a => funext fun z => congrFun h.regular.print_seat (a, z)

theorem seat_ext {g : Packet b.page} (hg : Cabin o e g)
    (he : ∀ d l, CartInt l → f.seats d l = g.seats d l) : f = g :=
  funext fun a => funext fun z => congrFun (h.regular.eq_of_seat hg.regular he) (a, z)

theorem here_seat {X p} (hp : Here X p f) (a θ l) : Price p (f.seats (a, θ, X) l) :=
  price_seat h.lifts (fun _ _ => hp _ _) l

end Cabin

namespace ClaspDesk

namespace Berth

variable {s : Seats b.page} (hs : Berth o e s)
include hs

section
omit [Place.Socket]

theorem zero_dry {d l} (hl : CartInt l) (hd : d.2.2 ∈ (scene o e).dry) : s d l = 0 :=
  not_ne_iff.mp fun hn => hd (hs.spot hl hn).vault.1

theorem zero_open (he : e.stage = .late) {d l} (hl : CartInt l)
    (hd : (screen o e).Open d.2.2) : s d l = 0 :=
  not_ne_iff.mp fun hn => (hs.spot hl hn).vault.2 (hd.resolve_left (not_not.mpr he))

end
variable (h : Boarding o e)
include h

theorem tray : Tray.Regular o.wide s where
  lift := hs.lift
  loop := hs.loop
  price hl hn := h.price (hs.spot hl hn)
  wide {l} hl := width_matrix.mpr fun i j => h.raw _ _ hl
    (fun _ hn => hs.spot hl fun e => hn (congrArg (fun y => y i j) e))
    ((hs.lift.entry i j).comp (.pair .id (.const l)) fun _ _ => hl)
    fun _ hz => (hs.air hl hz).entry i j

theorem tune (r : Scan b.page) (hr : r ∈ (scene o e).scans) (i j) :
    r.Tunes (fun _ d l => s d l i j) := by
  have valid := h.canvas.scans hr
  intro l hl
  rcases hr with ⟨d, ⟨_, rfl, hz⟩, rfl⟩ | ⟨_, q, d, hd, rfl⟩
  · exact (hs.air hl hz).entry i j
  refine (Wash.ok.const 0).congr fun t ht => ?_
  change 0 = _ * s d _ i j
  rw [hs.zero_open h.late ((valid.lat ht _).mpr hl) hd, Matrix.zero_apply, mul_zero]

theorem read [FourierTheory] (d) {l} (hl : CartInt l) : (publish s).seats d l = s d l :=
  (hs.tray h).seat_print _ hl

theorem cabin [FourierTheory] [ArcTheory] : Cabin o e (publish s) where
  has i j := by
    refine ⟨?_, fun hid => by cases h.late.symm.trans hid⟩
    exact Canvas.HasMatrix.prints (fun _ => h.canvas.scans) (hs.tray h)
      (fun _ _ hl hn => (hs.spot hl hn).adm) (hs.tune h)
      (fun _ hx _ _ _ _ hl => (hs.zero_dry hl hx).trans (hs.zero_dry hl hx).symm) i j
  symm a z := Matrix.ext fun i j => by
    rw [Matrix.transpose_apply, publish, printFilm_entry, printFilm_entry]
    exact congrFun (printFilm_congr (fun _ _ hl => (hs.symm hl _).apply i j)) _
  move := by
    rintro a v φ hd θ _ rfl x -
    rw [rot_move]
    let d := (a, chi θ, x)
    change synthZ (s (partner v φ d)) _ = act φ (synthZ (s d) _)
    rw [map_synthZ]
    exact congrFun (synthZ_congr fun _ hl => hs.move hl hd) _
  vault {a z} hn := by
    by_contra hv
    have eq : ∀ l, CartInt l → s (a, chi z.1, z.2) l = 0 := fun _ hl =>
      not_ne_iff.mp fun hn => hv (hs.spot hl hn).vault
    apply hn
    rw [publish, printFilm, synthZ_congr eq]
    exact synthZ_zero _

end Berth

section
variable {σ R : Type} [Reps σ R]

/-- Liftable family on the lattice. -/
abbrev LiftsSeats (s : σ → Seats m) : Prop :=
  LiftsOn (fun z : σ × PixelSite × Label m => s z.1 z.2.1 z.2.2)
    (Set.univ ×ˢ {q | CartInt q.2})

omit [Place.Socket] [E.Size] in
theorem LiftsSeats.at {s : σ → Seats m} (h : LiftsSeats s) (i : σ) :
    LiftsOn (Function.uncurry (s i)) {z | CartInt z.2} :=
  h.comp (.pair (.const i) .id) fun _ hz => ⟨trivial, hz⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.LiftsPacket.slots
    [FourierTheory] {f : σ → Packet m} (h : LiftsPacket f) :
    LiftsSeats (fun t => (f t).seats) :=
  (liftsOn_seat_joint (f := fun t => (f t).job) (U := Set.univ) (h.restrict _)).mono
    fun _ _ => ⟨trivial, trivial⟩

theorem LiftsSeats.publish [FourierTheory] {s : σ → Seats b.page}
    (hs : LiftsSeats s) (h : Boarding o e) (hr : ∀ i, Berth o e (s i)) :
    LiftsPacket (publish ∘ s) :=
  (liftsOn_printFilm_joint hs (fun i _ _ _ => ((hr i).tray h).price)).mono
    fun _ _ => ⟨trivial, trivial⟩

theorem out_tab [GenericTheory] [IntegrationTheory] [Tabular σ] {f : σ → Packet m}
    (h : LiftsPacket f) (d) (l) :
    (packetSum f).seats d l = ∫ᶻ t, (f t).seats d l ∂tabZ σ :=
  seat_integral (g := fun t => (f t).job) (h.restrict _) d l

end

/-! ## Basic stability -/

namespace Boarding

variable (h : Boarding o e)
include h

abbrev PacketColumn (f : Packet m) (i j : Fin 4) (_ : Unit) (z : Site (Fin (G.dim m))) :=
  f.job z i j

theorem zero : Cabin o e 0 where
  has _ _ := h.stable.zero
  symm _ _ := Matrix.isSymm_zero
  move := by
    rintro _ _ φ _ _ _ _ _ _
    exact (map_zero _).symm
  vault hn := absurd rfl hn

theorem add {f g} (hf : Cabin o e f) (hg : Cabin o e g) : Cabin o e (f + g) where
  has i j := h.stable.add (f := PacketColumn f i j) (g := PacketColumn g i j)
    (hf.has i j) (hg.has i j)
  symm _ _ := (hf.symm ..).add (hg.symm ..)
  move := by
    intro a v φ hd _ _ he _ hx
    simp only [Pi.add_apply, hf.move hd he hx, hg.move hd he hx, map_add]
  vault {a z} hn := by
    by_cases hz : f a z = 0
    · apply hg.vault (a := a)
      simpa only [Pi.add_apply, hz, zero_add] using hn
    · exact hf.vault hz

theorem smul {f} (hf : Cabin o e f) (c : KC) : Cabin o e (c • f) where
  has i j := h.stable.smul (f := PacketColumn f i j) c (hf.has i j)
  symm a z := (hf.symm a z).smul c
  move := by
    intro a v φ hd _ _ he _ hx
    simp only [Pi.smul_apply, hf.move hd he hx, rot_move, Iso.mat_smul]
  vault hn := hf.vault (fun z => hn (by rw [Pi.smul_apply, Pi.smul_apply, z, smul_zero]))

theorem sub {f g} (hf : Cabin o e f) (hg : Cabin o e g) : Cabin o e (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul KC]
  exact h.add hf (h.smul hg _)

open Filter

theorem closed {f : ℕ → Packet b.page} {g} (hf : ∀ i, Cabin o e (f i)) (hc : Convs f g) :
    Cabin o e g where
  has i j := h.stable.limNet (F := fun n => PacketColumn (f n) i j)
    (f := PacketColumn g i j)
    (fun _ p _ => (hc p).mono fun _ hp z _ => (hp z.1 z.2).entry i j)
    (fun n => (hf n).has i j)
  symm a z := by
    refine Matrix.ext fun i j => ?_
    have q (k l) := ((hc.limZ.apply a).apply z).linear (Matrix.entryLinearMap K KC k l)
    exact ((q j i).congr (Eventually.of_forall fun n => ((hf n).symm a z).apply i j)).uniq (q i j)
  move := by
    intro a v φ hd u u' he x hx
    refine ((hc.limZ.apply v).apply _).uniq
      ((((hc.limZ.apply a).apply (u, x)).linear (Map.mat ⟨φ, false⟩).toLinearMap).congr ?_)
    exact Eventually.of_forall fun n => ((hf n).move hd he hx).symm
  vault {a z} hn := by
    by_contra hv
    have he : ∀ n, f n a z = 0 := fun n => not_ne_iff.mp fun hz => hv ((hf n).vault hz)
    exact hn ((((hc.limZ.apply a).apply z).congr (Eventually.of_forall he)).uniq (.const _))

theorem tab [GenericTheory] {σ R : Type} [Reps σ R] [Tabular σ] {f : σ → Packet b.page}
    (hf : ∀ t, Cabin o e (f t)) (hl : LiftsPacket f) : Cabin o e (packetSum f) := by
  have col a z i j : packetSum f a z i j = ∫ᶻ t, f t a z i j ∂tabZ σ :=
    map_integralZ _ _ (Matrix.entryLinearMap K KC i j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [col]
    exact h.stable.integral (F := fun t => PacketColumn (f t) i j) (μ := tabZ σ)
      (fun _ => (hl.entry i j).restrict _) (fun t _ => (hf t).has i j)
  · exact fun a z => Matrix.ext fun i j => by
      rw [Matrix.transpose_apply, col, col]
      exact integralZ_congr' fun t _ => ((hf t).symm a z).apply i j
  · intro a v φ hd _ _ he _ hx
    change _ = (Map.mat ⟨φ, false⟩).toLinearMap _
    rw [packetSum, packetSum, map_integralZ]
    exact integralZ_congr' fun t _ => (hf t).move hd he hx
  · intro a z hn
    by_contra hv
    apply hn
    rw [packetSum, ← integralZ_zero (tabZ σ)]
    exact integralZ_congr' fun t _ => not_ne_iff.mp fun hz => hv ((hf t).vault hz)

end Boarding

/-! ## Mask lemma -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Mask.air
    {f : Packet b.page} {g : K4 → KC} (h : Mask o e f g) (hf : Berth o e f.seats)
    {l} (hl : CartInt l) {d} (hz : zoom o e d) {t} (ht : t ∈ delta)
    (hn : f.seats (d t) l ≠ 0) : Arc (fun u => g (d u).2.2) := by
  obtain ⟨v, ξ, p, h₁, h₂, h₃, ht'⟩ := hz
  have hp : (screen o e).Pose v ξ p := ⟨h₁, h₂, fun hu => h₃ hu⟩
  refine (h.arc hp ht hl ?_).congr fun u hu => congrArg g (ht' u hu).2.1.symm
  obtain ⟨ha, hx, hi⟩ := ht' t ht
  rw [Jar.field, ← ha, ← hx, Jar.ring]
  have z := hf.loop hl (d t).1 (d t).2.2 (ξ t - o.yaw (d t).1 (d t).2.2) _
    (cartInt_k.mpr hi)
  dsimp only at z
  rw [add_sub_cancel] at z
  exact z ▸ hn

omit [Request] [Design] [Forecast] [E.Size] [Place.Socket] in
theorem arcScalar {g : K → KC} {f : K → KM} (hg : Arc g) (hf : Arc f) :
    Arc (fun t => g t • f t) :=
  arc_matrix_iff.mpr fun i j => hg.mul (hf.entry i j)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Mask.berth
    {f : Packet b.page} {g : K4 → KC} (h : Mask o e f g)
    (hf : Berth o e f.seats) :
    Berth o e (fun d l => g d.2.2 • f.seats d l) where
  lift := liftsOn_kc_smul (LiftsOn.id.fst.snd.snd.post h.lift) hf.lift
  spot hl hn := hf.spot hl fun e => hn (by rw [e, smul_zero])
  symm hl d := (hf.symm hl d).smul (g d.2.2)
  loop hl v X := fun θ t ht => congrArg (g X • ·) (hf.loop hl v X θ t ht)
  move {l} hl {d v φ} hd := by
    rw [hf.move hl hd, Iso.mat_smul, partner]
    by_cases hn : f.seats d l = 0
    · rw [hn, Iso.mat_zero, smul_zero, smul_zero]
    · rw [← h.move hd hl rfl hn]
  air {l} hl {d} hz := by
    by_cases hn : ∀ t ∈ delta, f.seats (d t) l = 0
    · refine (Arc.const 0).congr fun t ht => ?_
      rw [hn t ht, smul_zero, smul_zero]
    push Not at hn
    obtain ⟨t, ht, hn⟩ := hn
    exact (arcScalar (h.air hf hl hz ht hn) (hf.air hl hz)).congr fun _ _ => smul_comm ..

theorem Boarding.mask [ArcTheory] [FourierTheory] (h : Boarding o e) {f} {g}
    (hf : Cabin o e f) (hm : Mask o e f g) :
    Cabin o e (fun a z => g z.2 • f a z) := by
  have eq : publish (fun d l => g d.2.2 • f.seats d l) =
      fun a z => g z.2 • publish f.seats a z :=
    funext fun _ => funext fun _ => synthZ_smul ..
  rw [hf.publish_seats] at eq
  exact eq ▸ (hm.berth hf.berth).cabin h

/-! ## Seat prices -/

omit [Place.Socket] in
theorem osc_mode [FourierTheory] (f : Packet m) (a : Air) {k : Spool m}
    (hk : CartInt k) (hne : k ≠ 0) (X) :
    Clock.mode (Clock.osc (f a)) k X = Clock.mode (f a) k X := by
  rw [Clock.osc, Clock.mode_sub, Pi.sub_apply, Pi.sub_apply]
  have z := fourierCoeffZ_const (Clock.mean (f a) X) hk
  rw [ite_eq_right hne] at z
  change _ - fourierCoeffZ (fun _ => Clock.mean (f a) X) k = _
  rw [z, sub_zero]

namespace Boarding

variable (h : Boarding o e)
include h

theorem here [FourierTheory] [ClockTheory] [IntegrationTheory] {f}
    (hf : Cabin o e f) (X p)
    (hp : ∀ a θ l, CartInt l → Price p (f.seats (a, θ, X) l)) :
    Here X (p - 10*o.wide) f := by
  intro a w
  by_cases hv : Vault o X
  · have hz : 0 ≤ 10*o.wide := mul_nonneg (by norm_num) h.wide
    have ent := Clock.weight_union (h.entropy hv) ((Clock.weight_singleton 0).mono hz)
    refine hf.regular.price_of_seat (a := a) ent ?_ (hp a) w
    intro k hk kn
    have z := (h.basic hf a).away hk (fun hk => kn (.inl hk))
    rw [osc_mode _ _ hk (fun he => kn (.inr he))] at z
    exact z
  · have z : f a (w, X) = 0 := not_ne_iff.mp fun hn => hv (hf.vault hn)
    rw [z]
    exact Price.zero

/-! ## Clock center -/

theorem centered [IntegrationTheory] {f} (hf : Cabin o e f) : Cabin o e (center f) where
  has := h.mean hf
  symm a z := Matrix.ext fun i j => by
    rw [Matrix.transpose_apply, center, inert, Clock.mean_apply_apply, Clock.mean_apply_apply]
    exact Clock.mean_congr fun _ => (hf.symm ..).apply i j
  move := by
    rintro a v φ hd _ _ rfl x hx
    change Clock.mean _ _ = (Map.mat ⟨φ, false⟩).toLinearMap (Clock.mean (f a) x)
    rw [← Clock.mean_map (fun _ => (Map.mat ⟨φ, false⟩).toLinearMap)]
    exact Clock.mean_congr fun _ => hf.move hd rfl hx
  vault {a z} hn := by
    by_contra hv
    apply hn
    change Clock.mean (f a) z.2 = 0
    exact (Clock.mean_congr (f := f a) (x := z.2) (g := 0) (y := z.2)
      fun k => not_ne_iff.mp fun hz => hv (hf.vault (z := (k, z.2)) hz)).trans
      (congrFun Clock.mean_zero _)

theorem met_center [IntegrationTheory] {f} (hf : Cabin o e f) :
    (center f).Met (o.hearth e) where
  has := h.mean hf
  symm := (h.centered hf).symm
  sliced a := by
    rw [center, Clock.osc, Clock.mean_inert, sub_self]
    exact .zero

variable [IntegrationTheory] [FourierTheory]

omit h in
theorem out_center {f} (hf : Cabin o e f) (d) {l} (hl : CartInt l) :
    (center f).seats d l =
      if l = 0 then (∫ᶻ θ, f.seats (d.1, θ, d.2.2) 0 ∂unitZ) else 0 := by
  change fourierCoeffZ (fun _ => Clock.mean (f d.1) d.2.2) l = _
  rw [fourierCoeffZ_const _ hl]
  split
  · have z := mode_seat hf.lifts d.1 0 d.2.2
    rw [Clock.mode_DC, eh_zero, gh_zero, chi_zero, fourierCoeffZ_apply] at z
    simp only [neg_zero, waveZ, pairZ_k, zero_mul, KC.wave_zero, one_smul] at z
    exact z
  · rfl

theorem center_law [GenericTheory] : Stop o e center where
  closed := h.centered
  met hf _ := h.met_center hf
  here {f X q} hf hp a z := by
    rw [center, inert, ← Clock.mode_DC, Clock.mode]
    have hl : LiftsOn (fun k => f a (k, X)) unitZ.set := (LiftsOn.pair (.const a)
      (.pair .id (.const _))).post hf.lifts
    exact (price_fourierCoeffZ hl (fun _ _ => hp a _) _).mono
      (by unfold handle; linarith only [h.wide])
  lift {σ R _ _ f} _ hl := by
    change Lifts (fun z : σ × Site (Fin (G.dim b.page)) => ∫ᶻ k, f z.1 z.2.1 (k, z.2.2.2) ∂unitZ)
    exact LiftsOn.integralZ_finite ((LiftsOn.id.fst.fst.pair
      (LiftsOn.id.fst.snd.fst.pair (LiftsOn.id.snd.pair LiftsOn.id.fst.snd.snd.snd))).post hl)
  tab {σ R _ _ f} _ hl := by
    funext a z
    exact integralZ_swap_finite (μ := unitZ) (ν := tabZ σ) (f := fun k t => f t a (k, z.2))
      ((LiftsOn.id.snd.pair (.pair (.const a) (LiftsOn.id.fst.pair (.const z.2)))).post hl)

end Boarding

omit [Place.Socket] in
theorem center_center (f : Packet m) : center (center f) = center f := by
  funext a
  rw [center, center, Clock.mean_inert]

/-! ## Mode criterion -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Cabin.mode
    [FourierTheory] [IntegrationTheory] {f} (hf : Cabin o e f) (a k X) :
    Clock.mode (f a) k X =
      fourierCoeffZ (fun θ => f.seats (a, θ, X) (eh k, gh k)) (chi k) :=
  mode_seat hf.lifts ..

theorem cart_label {k : Spool m} (hk : CartInt k) : CartInt (eh k, gh k) :=
  cartInt_prod.mpr ⟨(cartInt_decode.mp hk).1, (cartInt_decode.mp hk).2.1⟩

theorem Boarding.face [FourierTheory] (h : Boarding o e) {f} (hf : Cabin o e f) (a) {k}
    (hk : o.plan.Has k) : o.plan.OnFace k (Clock.mode (f a) k) := by
  rw [← funext (osc_mode f a hk.1 (fun eq => h.dc (eq ▸ hk.2)))]
  exact (h.basic hf a).face k hk

theorem Boarding.met [FourierTheory] (h : Boarding o e) {f} (hf : Cabin o e f) :
    f.Met (o.hearth e) ↔
      ∀ a k, o.plan.Has k → ∀ w ∈ o.plan.windows k, w.Sliced (Clock.mode (f a) k) := by
  have eq a k (hk : o.plan.Has k) : Clock.mode (Clock.osc (f a)) k = Clock.mode (f a) k :=
    funext (osc_mode f a hk.1 fun eq => h.dc (eq ▸ hk.2))
  constructor
  · intro hm a k hk w hw
    exact eq a k hk ▸ hm.sliced a k hk w hw
  · intro hm
    refine ⟨hf.has, hf.symm, fun a k hk w hw => ?_⟩
    exact (eq a k hk).symm ▸ hm a k hk w hw

/-! ## Cutting by channel or by label -/

abbrev Selector (P : Label m → Prop) := LiftsOn P {l | CartInt l}

omit [E.Size] [Place.Socket] in section

theorem select_pick (r : Label m) : Selector (· = r) := by
  by_cases hr : CartInt r
  · exact LiftsOn.id.eq_cartInt (.const r) (fun _ h => h) (fun _ _ => hr)
  · exact (LiftsOn.const False).congr fun l hl => (eq_false (fun h : l = r => hr (h ▸ hl))).symm

theorem select_channel [Wire] (k : Kin m) :
    LiftsOn (fun u => channel u ∈ k) {u | CartInt u} := by
  have hz : LiftsOn (fun u : Code m K => u = 0) {u | CartInt u} :=
    LiftsOn.id.eq_cartInt (.const 0) (fun _ h => h) (fun _ _ => .zero)
  have hr := Wire.law.lifts_point.standard fun r => Channel.ray r ∈ k
  refine (hz.if_then_else (.const (Channel.base ∈ k))
    (Wire.law.lifts_single.if_then_else hr (.const (Channel.other ∈ k)))).congr ?_
  intro u _
  dsimp only [channel]
  split
  · rfl
  · split <;> rfl

theorem select_keep [Wire] (k : Kin m) : Selector (fun l => channel l.1 ∈ k) :=
  (select_channel k).comp LiftsOn.id.fst fun _ hl => (cartInt_prod.mp hl).1

theorem channel_neg [Wire] (u : Code m K) : channel (-u) = channel u := by
  simp only [channel, neg_eq_zero, Wire.law.single_neg, Wire.law.point_neg]

end

section
variable {P : Label b.page → Prop} [DecidablePred P]

omit [Place.Socket] in
theorem Berth.filter {s} (hs : Berth o e s) (hp : Selector P) :
    Berth o e (fun d l => if P l then s d l else 0) where
  lift := (hp.comp LiftsOn.id.snd fun _ hz => hz).if_then_else hs.lift (.const 0)
  spot hl hn := hs.spot hl (by split at hn; exact hn; exact absurd rfl hn)
  symm hl d := by split; exact hs.symm hl d; exact Matrix.isSymm_zero
  loop hl v X := by
    intro θ z hz
    split
    · exact hs.loop hl v X θ z hz
    · rfl
  move hl _ _ _ hd := by split; exact hs.move hl hd; exact (Iso.mat_zero _).symm
  air {l} hl _ hz := by
    by_cases hp : P l
    · simpa only [ite_eq_left hp] using hs.air hl hz
    · simp only [ite_eq_right hp, smul_zero]
      exact Arc.const _

def filterSeat (P : Label m → Prop) [DecidablePred P] (f : Packet m) : Packet m :=
  publish fun d l => if P l then f.seats d l else 0

variable [FourierTheory]

namespace Boarding
variable (h : Boarding o e) (hp : Selector P) {f : Packet b.page} (hf : Cabin o e f)
include h hp hf

theorem out_filter (d) {l} (hl : CartInt l) :
    (filterSeat P f).seats d l = if P l then f.seats d l else 0 :=
  (hf.berth.filter hp).read h _ hl

variable [ArcTheory]

theorem cabin_filter : Cabin o e (filterSeat P f) :=
  (hf.berth.filter hp).cabin h

variable [IntegrationTheory]

theorem mode_filter (a) {w} (hw : CartInt w) (X) :
    Clock.mode (filterSeat P f a) w X =
      if P (eh w, gh w) then Clock.mode (f a) w X else 0 := by
  rw [(h.cabin_filter hp hf).mode, hf.mode]
  simp only [h.out_filter hp hf _ (cart_label hw)]
  split
  · rfl
  · exact fourierCoeffZ_zero _

omit hf
variable [ClockTheory] [GenericTheory]

theorem stop_filter : Stop o e (filterSeat P) := by
  have lift {σ R : Type} [Reps σ R] {f : σ → Packet b.page} (hf : ∀ t, Cabin o e (f t))
      (hl : LiftsPacket f) : LiftsPacket (filterSeat P ∘ f) :=
    LiftsSeats.publish
      ((hp.comp LiftsOn.id.snd.snd fun _ hz => hz.2).if_then_else hl.slots (.const 0)) h
      (fun t => (hf t).berth.filter hp)
  refine ⟨fun hf => h.cabin_filter hp hf, ?_, ?_, lift, ?_⟩
  · intro f hf hm
    apply (h.met (h.cabin_filter hp hf)).mpr
    intro a k hk w hw
    have eq : Clock.mode (filterSeat P f a) k =
        if P (eh k, gh k) then Clock.mode (f a) k else 0 := by
      funext X
      rw [h.mode_filter hp hf a hk.1]; split <;> rfl
    rw [eq]
    split
    · exact (h.met hf).mp hm a k hk w hw
    · exact .zero
  · intro f X q hf hq a z
    refine (h.here (h.cabin_filter hp hf) X q ?_ a z).mono ?_
    · intro v θ l hl
      rw [h.out_filter hp hf _ hl]
      split
      · exact hf.here_seat hq _ _ _
      · exact Price.zero
    · unfold handle; linarith only [h.wide]
  · intro σ R _ _ f hf hl
    apply Cabin.seat_ext (h.cabin_filter hp (h.tab hf hl))
      (h.tab (f := filterSeat P ∘ f) (fun t => h.cabin_filter hp (hf t)) (lift hf hl))
    intro d l hr
    rw [h.out_filter hp (h.tab hf hl) _ hr, out_tab (lift hf hl), out_tab hl]
    simp only [Function.comp_apply, h.out_filter hp (hf _) _ hr]
    split
    · rfl
    · exact (integralZ_zero _).symm

end Boarding

/-- Cache the choice of decision procedure used at labels in `pick`. -/
local instance labelDec (l r : Label m) : Decidable (l = r) := inferInstance

theorem Boarding.lift_pick (h : Boarding o e)
    {σ R : Type} [Reps σ R] {l : σ → Label b.page} {f : σ → Packet b.page}
    (hi : ∀ t, CartInt (l t)) (hl : Lifts l) (hf : ∀ t, Cabin o e (f t))
    (ht : LiftsPacket f) :
    LiftsPacket (fun t => pick (l t) (f t)) :=
  LiftsSeats.publish
    ((LiftsOn.id.snd.snd.eq_cartInt (.post LiftsOn.id.fst hl) (fun _ hz => hz.2)
      (fun _ _ => hi _)).if_then_else ht.slots (.const 0)) h
    (fun t => (hf t).berth.filter (P := (· = l t)) (select_pick _))

end

/-! ## Reflection -/

open scoped ComplexConjugate

omit [Request] [Design] [Forecast] [E.Size] [Place.Socket] in section

abbrev frost : KM →ₗ[K] KM := Map.real.mat.toLinearMap

theorem frost_eq (v : KM) : frost v = v.map star := Map.mat_real v

theorem frost_smul (c : KC) (v : KM) : frost (c • v) = conj c • frost v := by
  rw [← Map.scalar_real]
  exact Map.mat_smul Map.real c v

theorem frost_turn (φ : Iso) (v : KM) : frost (φ.mat v) = φ.mat (frost v) := by
  let ψ : Map := ⟨φ, false⟩
  rw [← rot_move, ← rot_move]
  change Map.real.mat (ψ.mat v) = ψ.mat (Map.real.mat v)
  rw [← Map.mat_trans, ← Map.mat_trans]
  congr 1
  simp [ψ, Map.real, Map.trans, Iso.trans, Iso.ident, Iso.pos]

theorem frost_coeff {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : A → KM) (k : A) :
    frost (fourierCoeffZ f k) = fourierCoeffZ (fun x => frost (f x)) (-k) := by
  refine Matrix.ext fun i j => ?_
  simp only [frost_eq, Matrix.map_apply]
  let L := Matrix.entryLinearMap KC KC i j
  change conj (L (fourierCoeffZ _ _)) = L (fourierCoeffZ _ _)
  rw [map_fourierCoeffZ, map_fourierCoeffZ, conj_fourierCoeffZ]
  rfl

end

def Face (o : Office b) (k : Spool b.page) (y : MF) : Prop :=
  ∀ w ∈ o.plan.windows k, w.Sliced y

structure Mirror (o : Office b) (e : Age) : Prop where
  neg {d l} : Spot o e d l → Spot o e d (-l)
  dye {d l} : Spot o e d l → (screen o e).dye d (-l) = conj ((screen o e).dye d l)
  polar {k y} : o.plan.Has k → o.plan.Has (-k) →
    o.plan.OnFace (-k) y → o.plan.OnFace k (frost ∘ y) → Face o (-k) y → Face o k (frost ∘ y)

omit [Place.Socket] in
theorem companion_apply' (f : Packet m) (a z) : companion f a z = frost (f a z) :=
  (frost_eq _).symm

theorem companion_seat (f : Packet m) (d l) :
    (companion f).seats d l = frost (f.seats d (-l)) := by
  unfold Packet.seats seat
  simp only [companion_apply', frost_coeff, neg_neg]

omit [Place.Socket] in
theorem companion_mode (f : Packet m) (a k) :
    Clock.mode (companion f a) k = frost ∘ Clock.mode (f a) (-k) := by
  funext X
  simp only [Function.comp_apply, Clock.mode, companion_apply', frost_coeff, neg_neg]

omit [Place.Socket] in
theorem Berth.frosted {s} (hs : Berth o e s) (g : Mirror o e) :
    Berth o e (fun d l => frost (s d (-l))) where
  lift := (hs.lift.comp (.pair LiftsOn.id.fst LiftsOn.id.snd.neg)
    (fun _ hl => CartInt.neg hl)).linear frost
  spot {d l} hl hn := neg_neg l ▸ g.neg (hs.spot hl.neg fun z => hn (by rw [z, map_zero]))
  symm hl d := frost_eq _ ▸ (hs.symm hl.neg d).map star
  loop hl v X := fun θ z hz => congrArg frost (hs.loop hl.neg v X θ z hz)
  move hl _ _ _ hd := by rw [hs.move hl.neg hd, frost_turn]
  air {l} hl {d} hz := by
    refine ((hs.air hl.neg hz).linear frost).congr fun t _ => ?_
    dsimp only
    rw [frost_smul]
    by_cases hn : s (d t) (-l) = 0
    · rw [hn, map_zero, smul_zero, smul_zero]
    rw [← g.dye (hs.spot hl.neg hn), neg_neg]

theorem Boarding.companion_law [RawTheory] [FourierTheory] [ArcTheory]
    (h : Boarding o e) (g : Mirror o e) :
    Stop o e companion := by
  have cabin {f} (hf : Cabin o e f) : Cabin o e (companion f) := by
    have hc : Film.Regular o.wide (companion f).job := by
      have eq : (companion f).job = fun z => frost (f.job z) :=
        funext fun _ => companion_apply' ..
      rw [eq]
      exact ⟨hf.regular.width.linear _, fun a x θ t ht =>
        congrArg frost (hf.regular.loop a x θ t ht)⟩
    have eq : publish (companion f).seats = companion f :=
      funext fun _ => funext fun _ => congrFun hc.print_seat _
    rw [← eq, funext fun d => funext (companion_seat f d)]
    exact (hf.berth.frosted g).cabin h
  refine ⟨cabin, ?_, ?_, ?_, ?_⟩
  · intro f hf hm
    apply (h.met (cabin hf)).mpr
    intro a k hk
    rw [companion_mode]
    by_cases hn : o.plan.Has (-k)
    · exact g.polar hk hn (h.face hf a hn)
        (companion_mode f a k ▸ h.face (cabin hf) a hk)
        ((h.met hf).mp hm a (-k) hn)
    have eq : frost ∘ Clock.mode (f a) (-k) = (0 : MF) := by
      have ne : -k ≠ 0 := neg_ne_zero.mpr fun eq => h.dc (eq ▸ hk.2)
      funext X
      rw [Function.comp_apply, ← osc_mode _ _ hk.1.neg ne,
        (h.basic hf a).away hk.1.neg, map_zero]
      · rfl
      · exact fun hi => hn hi.1
    rw [eq]
    exact fun _ _ => .zero
  · intro f X q hf hp a z
    exact fun i j => ((hp a z i j).conj).mono (by unfold handle; linarith only [h.wide])
  · intro σ R _ _ f _ hl
    exact (hl.linear frost).congr fun _ _ => (companion_apply' ..).symm
  · intro σ R _ _ f _ _
    funext a z
    simp only [packetSum, Function.comp_apply, companion_apply', map_integralZ]

/-! ## Axial covariance -/

theorem Boarding.out_keep [FourierTheory] [Wire] (h : Boarding o e) {f}
    (hf : Cabin o e f) (k d) {l} (hl : CartInt l) :
    (keep k f).seats d l = if channel l.1 ∈ k then f.seats d l else 0 :=
  h.out_filter (select_keep k) hf d hl

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Cabin.twirl
    {f} (hf : Cabin o e f) (a w X z) :
    f a (w, (Iso.az 0 z).pos X) = (Iso.az 0 z).mat (f (a + Pi.single 1 z) (w, X)) := by
  have hd : Dance b (a + Pi.single 1 z) a (Iso.az 0 z) :=
    .rest (by simp) (by simp [Sky.turn])
  exact (hf.move hd rfl (Set.mem_univ _)).trans (rot_move ..)

theorem Boarding.base_shift [FourierTheory] [Wire] (h : Boarding o e) {f}
    (hf : Cabin o e f) (hc : keep .core f = f) (ζ) : PureTone o f ζ ↔
    ∀ a w X z, f a (w, (Iso.az 0 z).pos X) =
      KC.phase ((ζ * b.mz)*z) • (Iso.az 0 z).mat (f a (w, X)) := by
  have coin {u} (hu : channel u ∈ (Kin.core : Kin b.page)) X : coin o X u = 0 := by
    rw [coin, show channel u = .base from hu]
  have dry {l : Label b.page} (hl : CartInt l) (hn : channel l.1 ∉ Kin.core) d :
      f.seats d l = 0 :=
    calc
      _ = (keep .core f).seats d l := by rw [hc]
      _ = 0 := (h.out_keep hf .core _ hl).trans (ite_eq_right hn)
  constructor
  · intro ht a w X z
    rw [hf.twirl, ← Iso.mat_smul, ← hf.publish_seats]
    congr 1
    unfold publish printFilm
    rw [← synthZ_smul]
    refine congrFun (synthZ_congr fun l hl => ?_) _
    change f.seats (north (a, chi w, X) z) l = _
    by_cases hr : channel l.1 ∈ Kin.core
    · rw [ht hl (.inl hr), coin hr, zero_add]
    · rw [dry hl hr, dry hl hr, smul_zero]
  · intro hs l hl _ d z
    by_cases hr : channel l.1 ∈ Kin.core
    · have eq a w X : f (a + Pi.single 1 z) (w, X) =
          KC.phase ((ζ*b.mz)*z) • f a (w, X) := by
        have hy := hs a w X z
        rw [hf.twirl, ← Iso.mat_smul] at hy
        exact Function.LeftInverse.injective (Iso.unmat_mat _) hy
      rw [coin hr, zero_add]
      simp only [Packet.seats, seat, north, eq, fourierCoeffZ_smul]
    · rw [dry hl hr, dry hl hr, smul_zero]

end ClaspDesk
end

/-!
# Axial tones

Here is the key axial resolution in the late cabin. This is a refined
version of the secular marked filter: keep track of the *integer*
axial offset and commute with centering, cuts etc., rather than simply
erasing a region of frequencies.

The resolution is needed on whole families, both directions: one can
cut by a pure tone, and can resolve into pure tones (summing over the
cash vault). No summability problem: both seat change and tonal
resolution are exact joint operations in the zoom field. For the cost
of the offset we can use the **pure** law (after the cut!) together
with pose regularity. We conclude using uniqueness of Fourier
coefficients. Cf. ADS F.D8–9.

We spell out geometry hypotheses here, essentially fee behavior under
axial sky shifts and availability of poses. The main width is at the
weather time; note we charge *net of the leg coin*.
-/

namespace ClaspDesk

open ZoomCalc Place Aurora Rotate
open scoped ArrayFast ZoomCalc.Tablet Classical

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]

variable {m : Menu} {b : Book}

variable (o : Office b) (e : Age)

/-- One axial period. -/
def period (b : Book) : K := 2*K.pi/b.mz

abbrev Kept (l : Label m) := channel l.1 ∈ Kin.ret

def InVault (b : Book) (ζ : K) := ∃ i : b.vault.set, i.val.val = ζ

structure Receipt (d : PixelSite) (l : Label b.page) (cash : K) : Prop where
  coin : IntK (Kiln.coin o d.2.2 l.1 / b.mz)
  dye_ne : (screen o e).dye d l ≠ 0
  dye (t) : (screen o e).dye (north d t) l = (screen o e).dye d l *
    KC.phase ((cash*b.mz - Kiln.coin o d.2.2 l.1)*t)
  vault {ζ} : IntK ζ → Price (-b.dayT e.t) ((ζ+cash) * b.cashUnit) → InVault b ζ
  host : channel l.1 ∈ Kin.host e.j → Price (-b.dayT e.t) (cash * b.cashUnit)

structure Dial : Prop where
  mz : b.mz ≠ 0
  loop (d n) : IntK n → Dance b d (d + Pi.single 1 (period b * n)) .ident
  north_spot {d l} : Spot o e d l → ∀ t, Spot o e (north d t) l
  receipt {d l} : Spot o e d l → Kept l → ∃ cash, Receipt o e d l cash
  lift_coin : LiftsOn (fun z : PixelSite × Label b.page => coin o z.1.2.2 z.2.1)
    {z | Spot o e z.1 z.2 ∧ Kept z.2}
  coin_neg {d l} : Spot o e d l → Kept l → coin o d.2.2 (-l.1) = -coin o d.2.2 l.1
  coin_dance {d l} : Spot o e d l → Kept l → ∀ {v φ}, Dance b d.1 v φ →
    coin o (φ.pos d.2.2) l.1 = coin o d.2.2 l.1
  tune {d l} : zoom o e d → Kept l → ∀ {t}, t ∈ delta → Spot o e (d t) l → ∀ z,
    zoom o e (fun t' => north (d t') z) ∧
    (∃ c : KC, ∀ u ∈ delta, coin o (d u).2.2 l.1 = coin o (d t).2.2 l.1 ∧
      (screen o e).dye (d u) l = c * (screen o e).dye (north (d u) z) l)
  axial {d} : Vault o d.2.2 →
    zoom o e (fun t => north d (b.ann.pocketUnit / 3 * mon (b.dayT e.t) * t))

variable {o e}

open scoped ComplexConjugate

omit [Request] [Design] [Forecast] [E.Size] [Place.Socket] in section

/-- Controlled by a liftable amplitude and liftable where the amplitude
is nonzero. -/
theorem lifts_dark {A R B S C T : Type} [Reps A R]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C] [Reps C T]
    [AddCommGroup T] [Module ℝ T] [RepsCart C T]
    {f : A → B} {g : A → C} {U : Set A}
    (hf : LiftsOn f U) (hp : ∀ p, ∃ q, ∀ x ∈ U, Price q (f x) → Price p (g x))
    (hg : LiftsOn g {x | x ∈ U ∧ f x ≠ 0}) : LiftsOn g U := by
  refine LiftsOn.glue_approx Bool fun p => ?_
  obtain ⟨q, hq⟩ := hp p
  refine ⟨fun | true, x => f x ≠ 0 | false, x => High q (f x), ?_, ?_, ?_⟩
  · rintro (_|_)
    · exact DetectOn.high hf _
    · exact DetectOn.ne hf (.const 0)
  · intro x _
    by_cases hz : f x = 0
    · exact ⟨false, show High q (f x) from hz ▸ High.zero⟩
    · exact ⟨true, hz⟩
  · rintro (_|_)
    · refine ⟨_, .const 0, fun x hx hz => ?_⟩
      rw [zero_sub]
      exact (hq _ hx (High.price hz)).neg
    · exact ⟨g, hg, fun _ _ _ => by rw [sub_self]; exact Price.zero⟩

theorem north_zero (d) : north d 0 = d := by simp [north]

theorem north_north (d s t) : north (north d s) t = north d (s + t) := by
  simp [north, Pi.single_add, add_assoc]

theorem lifts_north {A R : Type} [Reps A R] {U : Set A} {d : A → PixelSite} {t : A → K}
    (hd : LiftsOn d U) (ht : LiftsOn t U) : LiftsOn (fun a => north (d a) (t a)) U :=
  (hd.fst.add (ht.linear (LinearMap.single K (fun _ => K) 1))).pair hd.snd

end

omit [E.Size] [Place.Socket] in
theorem dance_north {a v φ} (hd : Dance b a v φ) (t) :
    Dance b (a + Pi.single 1 t) (v + Pi.single 1 t) φ := by
  cases hd with
  | beat h he => exact .beat (by rwa [add_sub_add_right_eq_sub]) he
  | rest h he => exact .rest (by rwa [add_sub_add_right_eq_sub]) (by rwa [add_sub_add_right_eq_sub])

variable {d : PixelSite} {l : Label b.page}
variable (h : Dial o e)

namespace Dial
include h

omit [Place.Socket]

theorem spot_back {t} (hs : Spot o e (north d t) l) : Spot o e d l := by
  simpa only [north_north, add_neg_cancel, north_zero] using h.north_spot hs (-t)

theorem pitch_spot {s : Seats b.page}
    (hs : ∀ d, s d l ≠ 0 → Spot o e d l)
    {ζ} (hne : pitch o ζ s d l ≠ 0) : Spot o e d l := by
  by_contra hn
  apply hne
  unfold pitch
  have hz t : s (north d t) l = 0 :=
    not_ne_iff.mp fun hz => hn (h.spot_back (hs _ hz))
  simp only [hz, fourierCoeffZ_zero, ite_self]

/-- Pitch lifts jointly on the lattice; the coin needn't be an
unconditionally liftable function. -/
theorem lift_pitch [Wire] [IntegrationTheory] [GenericTheory] {A R : Type} [Reps A R]
    {s : A → Seats b.page} {ζ : A → K} (hz : Lifts ζ) (hs : LiftsSeats s)
    (hr : ∀ i d l, CartInt l → s i d l ≠ 0 → Spot o e d l) :
    LiftsSeats (fun i => pitch o (ζ i) (s i)) := by
  unfold LiftsSeats pitch
  let U : Set (A × PixelSite × Label b.page) := Set.univ ×ˢ {z | CartInt z.2}
  refine ((select_keep (m := b.page) .ret).comp LiftsOn.id.snd.snd
    (U := U) (fun _ hz => hz.2)).split ?_ ?_
  · refine LiftsOn.congr (f := fun _ => fourierCoeffZ _ _) ?_ (fun _ hi => (ite_eq_left hi.2).symm)
    simp only [fourierCoeffZ_apply, waveZ, pairZ_k]
    apply LiftsOn.integralZ_finite
    have sl {V} := hs.comp (U := V)
      (LiftsOn.id.fst.fst.pair ((lifts_north LiftsOn.id.fst.snd.fst
        ((LiftsOn.const (period b)).mul LiftsOn.id.snd)).pair LiftsOn.id.fst.snd.snd))
    refine lifts_dark (sl (fun _ hi => ⟨trivial, hi.1.1.2⟩)) ?_ ?_
    · intro p
      exact ⟨p, fun _ _ hp => ((Price.wave _).smul hp).mono (zero_add _).ge⟩
    · refine liftsOn_kc_smul ((LiftsOn.mul ?_ LiftsOn.id.snd).wave)
        ((sl (fun _ hi => ⟨trivial, hi.1.1.2⟩)).mono fun _ hi => hi.1)
      refine LiftsOn.neg (LiftsOn.add ?_ (LiftsOn.id.fst.fst.post hz))
      simp only [div_eq_mul_inv]
      refine LiftsOn.mul (h.lift_coin.comp LiftsOn.id.fst.snd ?_) (.const _)
      exact fun z hi =>
        ⟨h.spot_back (hr _ _ _ hi.1.1.1.2 hi.2), hi.1.1.2⟩
  · exact (LiftsOn.const 0).congr fun _ hi => (ite_eq_right hi.2).symm

variable {s : Seats b.page} (hs : Berth o e s)
include hs

theorem pitch_dance (ζ) (hl : CartInt l) {v φ} (hd : Dance b d.1 v φ) :
    pitch o ζ s (partner v φ d) l = φ.mat (pitch o ζ s d l) := by
  have eq t : s (north (partner v φ d) t) l = act φ (s (north d t) l) :=
    hs.move (d := north d t) hl (dance_north hd t)
  unfold pitch
  split
  next hr =>
    simp only [eq]
    by_cases hd' : Spot o e d l
    · have ec : coin o (partner v φ d).2.2 l.1 = coin o d.2.2 l.1 :=
        h.coin_dance hd' hr hd
      rw [ec, ← map_fourierCoeffZ]
      rfl
    · have hz t : s (north d t) l = 0 :=
        not_ne_iff.mp fun hn => hd' (h.spot_back (hs.spot hl hn))
      simp only [hz, map_zero, fourierCoeffZ_zero, Iso.mat_zero]
  · exact (Iso.mat_zero _).symm

omit h in
theorem axis_lift (hl : CartInt l) (d) : Lifts (fun t => s (north d (period b * t)) l) :=
  hs.lift.comp ((lifts_north (.const d) ((LiftsOn.const _).mul .id)).pair (.const l))
    fun _ _ => hl

theorem axis_loop (hl : CartInt l) (d) : PeriodicZ (fun t => s (north d (period b * t)) l) := by
  intro t n hn
  let u := north d (period b * t)
  have hm := hs.move hl (d := u) (h.loop u.1 n (cartInt_k.mp hn))
  rw [partner, Iso.pos_ident, Iso.mat_ident] at hm
  dsimp only
  rw [mul_add, ← north_north]
  exact hm

variable [IntegrationTheory]

theorem pitch_air (ζ) (hl : CartInt l) {u} (hu : zoom o e u) :
    Arc (fun t => (screen o e).dye (u t) l • pitch o ζ s (u t) l) := by
  by_cases hd : ∃ t ∈ delta, Spot o e (u t) l
  swap
  · refine (Arc.const 0).congr fun t ht => ?_
    have he : pitch o ζ s (u t) l = 0 := not_ne_iff.mp fun hn =>
      hd ⟨_, ht, h.pitch_spot (fun _ => hs.spot hl) hn⟩
    rw [he, smul_zero]
  obtain ⟨v, hv, hs'⟩ := hd
  unfold pitch
  by_cases hr : channel l.1 ∈ Kin.ret
  swap
  · simp only [ite_eq_right hr, smul_zero]
    exact Arc.const _
  simp only [ite_eq_left hr, ← fourierCoeffZ_smul]
  simp only [fourierCoeffZ_apply]
  apply arc_integralZ_finite
  · intro z _
    obtain ⟨hz, c, hc⟩ := h.tune hu hr hv hs' (period b*z)
    refine (arcScalar (Arc.const (waveZ (-(coin o (u v).2.2 l.1/b.mz+ζ)) z * c))
      (hs.air hl hz)).congr fun t ht => ?_
    dsimp only
    rw [(hc t ht).1, (hc t ht).2, mul_smul, mul_smul]
    rfl
  · exact fun _ _ => liftsOn_kc_smul
      (LiftsOn.wave ((LiftsOn.const _).mul .id) |>.congr fun _ _ => by rw [waveZ, pairZ_k])
      (liftsOn_kc_smul (.const _) ((axis_lift hs hl _).restrict _))

theorem pitched [GenericTheory] [Wire] (ζ) : Berth o e (pitch o ζ s) where
  lift := by
    have hv : LiftsSeats (fun _ : K => s) := hs.lift.comp LiftsOn.id.snd fun _ hz => hz.2
    exact (h.lift_pitch (.const ζ) hv (fun _ _ _ hl => hs.spot hl)).at 0
  spot hl := h.pitch_spot (fun _ => hs.spot hl)
  symm hl d := by
    unfold pitch
    split
    · let L := Matrix.transposeLinearEquiv (Fin 4) (Fin 4) KC KC
      change L.toLinearMap _ = _
      rw [map_fourierCoeffZ]
      exact congrArg (fourierCoeffZ · _) (funext fun _ => hs.symm hl _)
    · exact Matrix.isSymm_zero
  loop hl v X := by
    intro θ z hz
    unfold pitch
    split
    · exact congrArg (fourierCoeffZ · _) (funext fun _ => hs.loop hl _ X θ z hz)
    · rfl
  move hl _ _ _ hd := h.pitch_dance hs _ hl hd
  air hl _ hd := h.pitch_air hs _ hl hd

end Dial

/-! ## Commuting the tone with the other angles -/

variable [IntegrationTheory] [GenericTheory]

omit [Request] [Design] [Forecast] [E.Size] [Place.Socket] in section

theorem coeff_integral {A R : Type} [Reps A R] (μ : MeasureZ A) [μ.Finite]
    (f : K → A → KM) (hf : Lifts (Function.uncurry f)) (z : K) :
    fourierCoeffZ (fun t => integralZ μ (f t)) z =
      ∫ᶻ i, fourierCoeffZ (fun t => f t i) z ∂μ := by
  simp only [fourierCoeffZ_apply, ← integralZ_csmul, waveZ, pairZ_k]
  exact integralZ_swap_finite
    (liftsOn_kc_smul (((LiftsOn.const _).mul LiftsOn.id.fst).wave) (hf.restrict _))

theorem coeff_swap (f : K → K → KM) (hf : Lifts (Function.uncurry f)) (z w : K) :
    fourierCoeffZ (fun x => fourierCoeffZ (f x) w) z =
      fourierCoeffZ (fun y => fourierCoeffZ (fun x => f x y) z) w := by
  simp only [fourierCoeffZ_apply (k := w)]
  rw [coeff_integral (A := K) unitZ]
  · simp only [fourierCoeffZ_smul]
  · simp only [waveZ, pairZ_k]
    exact liftsOn_kc_smul (((LiftsOn.const _).mul LiftsOn.id.snd).wave) hf

end

structure Chime (o : Office b) (e : Age) : Prop extends Boarding o e, Dial o e

namespace Chime

variable [Wire] [FourierTheory]
variable {f : Packet b.page} (hc : Chime o e)
include hc

theorem out (hf : Cabin o e f) (ζ d) (hl : CartInt l) :
    (tone o ζ f).seats d l = pitch o ζ f.seats d l :=
  (hc.pitched hf.berth ζ).read hc.toBoarding _ hl

theorem out_play (hf : Cabin o e f) (ζ d) (hl : CartInt l) (hk : Kept l) :
    (tone o ζ f).seats d l =
      fourierCoeffZ (fun t => f.seats (north d (period b*t)) l) (coin o d.2.2 l.1/b.mz+ζ) := by
  rw [hc.out hf _ _ hl, pitch, ite_eq_left hk]; rfl

theorem lift_tone {σ R : Type} [Reps σ R] {ζ : σ → K} {f : σ → Packet b.page}
    (hz : Lifts ζ) (hf : ∀ t, Cabin o e (f t)) (hl : LiftsPacket f) :
    LiftsPacket (fun t => tone o (ζ t) (f t)) :=
  (hc.lift_pitch hz hl.slots fun t _ _ => (hf t).spot).publish hc.toBoarding
    fun t => hc.pitched (hf t).berth _

variable [ArcTheory]

theorem cabin_tone (hf : Cabin o e f) (ζ) : Cabin o e (tone o ζ f) :=
  (hc.pitched hf.berth ζ).cabin hc.toBoarding

theorem tab_tone (ζ) {σ R : Type} [Reps σ R] [Tabular σ] {f : σ → Packet b.page}
    (hf : ∀ t, Cabin o e (f t)) (hl : LiftsPacket f) :
    tone o ζ (packetSum f) = packetSum (tone o ζ ∘ f) := by
  have hh : LiftsPacket (tone o ζ ∘ f) := hc.lift_tone (.const _) hf hl
  have hs := hc.tab hf hl
  refine (hc.cabin_tone hs ζ).seat_ext (hc.tab (f := tone o ζ ∘ f)
    (fun t => hc.cabin_tone (hf t) ζ) hh) fun d l hi => ?_
  rw [hc.out hs _ _ hi, out_tab hh]
  simp only [Function.comp_apply, hc.out (hf _) _ _ hi, pitch, out_tab hl]
  split
  · apply coeff_integral
    exact hl.slots.comp (LiftsOn.id.snd.pair ((lifts_north (.const d)
      ((LiftsOn.const _).mul LiftsOn.id.fst)).pair (.const l))) fun _ _ => ⟨trivial, hi⟩
  · exact (integralZ_zero _).symm

theorem clock_tone (hf : Cabin o e f) (ζ a) {w} (hw : CartInt w) (X) :
    Clock.mode (tone o ζ f a) w X =
      if channel (eh w) ∈ Kin.ret then
        fourierCoeffZ (fun t => Clock.mode (f (a + Pi.single 1 (2*K.pi/b.mz*t))) w X)
          (coin o X (eh w) / b.mz + ζ)
      else 0 := by
  simp only [(hc.cabin_tone hf ζ).mode, hf.mode, hc.out hf _ _ (cart_label hw), pitch]
  split
  · exact coeff_swap _ (hf.berth.lift.comp
      ((lifts_north ((LiftsOn.const a).pair (LiftsOn.id.fst.pair (.const X)))
        ((LiftsOn.const _).mul LiftsOn.id.snd)).pair (.const _))
      (fun _ _ => cart_label hw)) _ _
  · exact fourierCoeffZ_zero _

end Chime

omit [Request] [Design] [Forecast] [E.Size] [Place.Socket]
  [IntegrationTheory] [GenericTheory] in section

open scoped Matrix

def examine (w : Axis.Window) (z : K4) : KM →ₗ[KC] KM where
  toFun v := (w.e z)⁻¹ • w.scale • ((w.jac z)ᵀ * v * w.jac z)
  map_add' _ _ := by rw [mul_add, add_mul, smul_add, smul_add]
  map_smul' _ _ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm w.scale, smul_comm ((w.e z)⁻¹)]; rfl

theorem slice_coeff (v) (f : K → KM) (h : ∀ t, SW.Slice v (f t)) (k) :
    SW.Slice v (fourierCoeffZ f k) := by
  constructor
  · change (Matrix.transposeLinearEquiv _ _ KC KC).toLinearMap _ = _
    rw [map_fourierCoeffZ]
    exact congrArg (fourierCoeffZ · k) (funext fun t => (h t).1)
  · let L : KM →ₗ[KC] (Fin 4 → KC) :=
      ⟨⟨fun m => m *ᵥ v, fun _ _ => Matrix.add_mulVec ..⟩, fun c m => Matrix.smul_mulVec c m v⟩
    change L _ = _
    rw [map_fourierCoeffZ, show (fun t => L (f t)) = (fun _ => 0) from funext fun t => (h t).2,
      fourierCoeffZ_zero]

end

namespace Chime

variable [Wire] [FourierTheory] [ArcTheory]
variable {f : Packet b.page} (hc : Chime o e)
include hc

theorem tone_law [ClockTheory] (ζ) : Stop o e (tone o ζ) where
  closed hf := hc.cabin_tone hf ζ
  lift := hc.lift_tone (.const ζ)
  tab := hc.tab_tone ζ
  here {f X p} hf hp a w := by
    refine (hc.here (hc.cabin_tone hf ζ) X p ?_ a w).mono
      (by unfold handle; linarith only [hc.wide])
    intro v θ l hl
    rw [hc.out hf _ _ hl, pitch]
    split
    · exact price_fourierCoeffZ ((Dial.axis_lift hf.berth hl _).restrict _)
        (fun _ _ => hf.here_seat hp _ _ _) _
    · exact Price.zero
  met hf hm := by
    apply (hc.met (hc.cabin_tone hf ζ)).mpr
    intro a k hk w hw z hz
    change SW.Slice (w.v z) (examine w z (Clock.mode _ k (w.chart z)))
    rw [hc.clock_tone hf _ _ hk.1]
    split
    · rw [map_fourierCoeffZ]
      exact slice_coeff _ _ (fun _ => (hc.met hf).mp hm _ k hk w hw z hz) _
    · rw [map_zero]; exact SW.slice_zero _

omit [IntegrationTheory] [GenericTheory] [Wire] [FourierTheory] [ArcTheory] in
theorem pure_wave (d : PixelSite) (l : Label b.page) (ζ z : K) :
    KC.phase ((coin o d.2.2 l.1 + ζ*b.mz)*(period b*z)) =
    waveZ (coin o d.2.2 l.1/b.mz + ζ) z := by
  rw [waveZ, pairZ_k, KC.wave]
  apply congrArg KC.phase
  unfold period
  field_simp [hc.mz]

theorem pure_tone (hf : Cabin o e f) {ζ} (hz : IntK ζ) : PureTone o (tone o ζ f) ζ := by
  intro l hl hk d t
  have ht := hc.cabin_tone hf ζ
  by_cases hd : Spot o e d l
  · obtain ⟨_, hc'⟩ := hc.receipt hd hk
    obtain ⟨z, rfl⟩ : ∃ z, t = period b*z :=
      ⟨t / period b, by unfold period; field_simp [hc.mz, K.pi_ne_zero]⟩
    rw [hc.out_play hf _ _ hl hk, hc.out_play hf _ _ hl hk, hc.pure_wave]
    conv_lhs =>
      arg 1
      ext
      rw [north_north, add_comm, ← mul_add]
    exact fourierCoeffZ_translate (Dial.axis_lift hf.berth hl d)
      (hc.axis_loop hf.berth hl d) z (cartInt_k.mpr (hc'.coin.add hz))
  · have z d' (hd' : ¬ Spot o e d' l) : (tone o ζ f).seats d' l = 0 :=
      not_ne_iff.mp fun hn => hd' (ht.spot hl hn)
    rw [z _ (mt hc.spot_back hd), z _ hd, smul_zero]

omit [IntegrationTheory] [GenericTheory] in
theorem cabin_keep (hf : Cabin o e f) (k) : Cabin o e (keep k f) :=
  hc.cabin_filter (select_keep k) hf

theorem tone_of (hf : Cabin o e f) {ζ} (hz : IntK ζ) (hp : PureTone o f ζ)
    {η} (he : IntK η) : tone o η f = if η = ζ then keep .ret f else 0 := by
  suffices hs : ∀ d l, CartInt l → (tone o η f).seats d l =
      if η = ζ then (keep .ret f).seats d l else 0 by
    split
    next e =>
      exact (hc.cabin_tone hf η).seat_ext (hc.cabin_keep hf _)
        fun d l hl => (hs d l hl).trans (ite_eq_left e)
    next e =>
      exact (hc.cabin_tone hf η).seat_ext hc.zero
        fun d l hl => by rw [hs d l hl, ite_eq_right e, seats_zero]; rfl
  intro d l hl
  rw [hc.out_keep hf _ _ hl]
  by_cases hk : channel l.1 ∈ Kin.ret
  · rw [ite_eq_left hk]
    by_cases hd : Spot o e d l
    · obtain ⟨_, hc'⟩ := hc.receipt hd hk
      rw [hc.out_play hf _ _ hl hk]
      simp only [hp hl hk, hc.pure_wave, fourierCoeffZ_waveZ_smul _
        (cartInt_k.mpr (hc'.coin.add hz)) (cartInt_k.mpr (hc'.coin.add he)), add_right_inj]
    · have z {f} (hf : Cabin o e f) : f.seats d l = 0 :=
        not_ne_iff.mp fun hn => hd (hf.spot hl hn)
      rw [z (hc.cabin_tone hf η), z hf, ite_self]
  · rw [hc.out hf _ _ hl, pitch, ite_eq_right hk, ite_eq_right hk, ite_self]

theorem keep_tone (hf : Cabin o e f) (ζ k) (hh : keep k f = f) :
    keep k (tone o ζ f) = tone o ζ f := by
  have ht := hc.cabin_tone hf ζ
  apply (hc.cabin_keep ht _).seat_ext ht
  intro d l hl
  rw [hc.out_keep ht _ _ hl]
  split
  · rfl
  next h =>
    have z d : f.seats d l = 0 := hh ▸ (hc.out_keep hf k d hl).trans (ite_eq_right h)
    rw [hc.out hf _ _ hl]
    simp only [pitch, z, fourierCoeffZ_zero, ite_self]

/-! ## Cost from a pure tone -/

omit [IntegrationTheory] [GenericTheory] [Wire] [FourierTheory] in section

omit hc [Request] [Design] [Forecast] [E.Size] [Place.Socket] in
theorem axial_price {a : K} {v : KM} (hn : v ≠ 0)
    (ha : Arc (fun t => KC.phase (a*t) • v)) : Price 0 a := by
  obtain ⟨i, j, hv⟩ : ∃ i j, v i j ≠ 0 := by
    by_contra! hz
    exact hn (Matrix.ext hz)
  have hr : Arc (fun t => KC.phase (a*t)) :=
    ((ha.entry i j).mul (Arc.const (v i j)⁻¹)).congr fun t _ => mul_inv_cancel_right₀ hv _
  by_contra hp
  obtain ⟨q, hq, hv⟩ := not_price_iff.mp hp
  have ht : K.pi * a⁻¹ ∈ delta := (Price.pi_const.mul hv.inv).high (by linarith only [hq])
  have hd := hr.high_sub (fun _ _ => Price.phase _) ht zero_mem_delta
  rw [show a * (K.pi * a⁻¹) = K.pi by field_simp [hv.ne_zero], KC.phase_pi,
    mul_zero, KC.phase_zero] at hd
  have hf := hd.re.abs_lt_mon
  norm_num [mon_zero] at hf

theorem paid (hf : Cabin o e f) {ζ} (hz : IntK ζ)
    (hp : PureTone o f ζ)
    (hl : CartInt l) (hk : Kept l) (hn : f.seats d l ≠ 0) :
    InVault b ζ ∧ (channel l.1 ∈ Kin.host e.j → Price (-b.dayT e.t) (ζ*b.cashUnit)) := by
  have hd := hf.spot hl hn
  obtain ⟨cash, hc'⟩ := hc.receipt hd hk
  have hv : (screen o e).dye d l • f.seats d l ≠ 0 := smul_ne_zero hc'.dye_ne hn
  have e' : Price 0 ((ζ+cash) * b.cashUnit * mon (b.dayT e.t)) := by
    apply axial_price hv
    refine (hf.air hl (hc.axial hd.vault)).congr fun t _ => ?_
    dsimp only
    rw [hp hl hk, hc'.dye, ← mul_smul, ← mul_smul, mul_assoc, ← KC.phase_add]
    unfold Book.cashUnit
    rw [mul_comm ((screen o e).dye d l)]
    congr 3
    ring
  have net : Price (-b.dayT e.t) ((ζ+cash) * b.cashUnit) := by
    simpa only [zero_add, mon_neg, mul_inv_cancel_right₀ (mon_pos _).ne'] using
      e'.mul (Price.mon (-b.dayT e.t))
  exact ⟨hc'.vault hz net, fun hh => by
    simpa only [add_mul, add_sub_cancel_right] using net.sub (hc'.host hh)⟩

end

theorem keep_ret_tone (hf : Cabin o e f) (ζ) :
    keep .ret (tone o ζ f) = tone o ζ f := by
  have ht := hc.cabin_tone hf ζ
  apply (hc.cabin_keep ht _).seat_ext ht
  intro d l hl
  rw [hc.out_keep ht _ _ hl]
  split
  · rfl
  next h => rw [hc.out hf _ _ hl, pitch, ite_eq_right h]

omit [IntegrationTheory] [GenericTheory] [ArcTheory] in
theorem route {k} (hf : Cabin o e f) (hk : keep k f = f)
    (hl : CartInt l) (hn : f.seats d l ≠ 0) : channel l.1 ∈ k :=
  Classical.byContradiction fun h => hn (hk ▸ (hc.out_keep hf k d hl).trans (ite_eq_right h))

theorem paid_tone (hf : Cabin o e f) {ζ} (hz : IntK ζ) (hn : tone o ζ f ≠ 0) :
    InVault b ζ ∧ (keep (Kin.host e.j) f = f → Price (-b.dayT e.t) (ζ*b.cashUnit)) := by
  have ht := hc.cabin_tone hf ζ
  obtain ⟨d, l, hl, hn⟩ : ∃ d l, CartInt l ∧ (tone o ζ f).seats d l ≠ 0 := by
    by_contra! he
    exact hn (ht.seat_ext hc.zero fun d l hl => by rw [seats_zero]; exact he d l hl)
  obtain ⟨ha, hb⟩ := hc.paid ht hz (hc.pure_tone hf hz) hl
    (hc.route ht (hc.keep_ret_tone hf ζ) hl hn) hn
  exact ⟨ha, fun hh => hb (hc.route ht (hc.keep_tone hf _ _ hh) hl hn)⟩

/-! ## Completeness -/

theorem ret_eq (hf : Cabin o e f) {g} (hg : Cabin o e g)
    (hseat : ∀ d {l}, CartInt l → ¬ Kept l → g.seats d l = 0)
    (ht : ∀ {ζ}, IntK ζ → tone o ζ g = tone o ζ f) :
    g = keep .ret f := by
  refine hg.seat_ext (hc.cabin_keep hf _) fun d l hl => ?_
  rw [hc.out_keep hf _ _ hl]
  split
  swap
  · exact hseat d hl ‹_›
  rename_i hk
  let y := g - f
  have hy : Cabin o e y := hc.sub hg hf
  suffices he : y.seats d l = 0 by
    rw [linear_seats.map_sub, Pi.sub_apply, Pi.sub_apply] at he
    exact sub_eq_zero.mp he
  by_cases hd : Spot o e d l
  swap
  · exact not_ne_iff.mp fun hn => hd (hy.spot hl hn)
  obtain ⟨_, hc'⟩ := hc.receipt hd hk
  have hz (k : K) (hi : CartInt k) :
      fourierCoeffZ (fun t => y.seats (north d (period b * t)) l) k = 0 := by
    have h := hc.out_play hy (k - coin o d.2.2 l.1/b.mz) d hl hk
    rw [(linear_tone ..).map_sub, ht ((cartInt_k.mp hi).sub hc'.coin), sub_self,
      seats_zero, add_sub_cancel] at h
    exact h.symm
  have hu := congrFun (synthZ_fourierCoeffZ (Dial.axis_lift hy.berth hl d)
    (hc.axis_loop hy.berth hl d) ⟨0, fun k hi hn => absurd (hz k hi) hn⟩) 0
  rw [synthZ_congr hz, synthZ_zero, mul_zero, north_zero] at hu
  exact hu.symm

theorem tone_tone (hf : Cabin o e f) {ζ η} (hz : IntK ζ) (he : IntK η) :
    tone o ζ (tone o η f) = if ζ = η then tone o η f else 0 := by
  rw [hc.tone_of (hc.cabin_tone hf _) he (hc.pure_tone hf he) hz, hc.keep_ret_tone hf]

omit [ArcTheory] in
theorem dry_tone (hf : Cabin o e f) (ζ d) {l} (hl : CartInt l) (hk : ¬ Kept l) :
    (tone o ζ f).seats d l = 0 := by
  rw [hc.out hf _ _ hl, pitch, ite_eq_right hk]

abbrev tooth (ζ : b.vault.set) : K := ζ.val.val

def concert (o : Office b) (P : K → Prop) [DecidablePred P] (f : Packet b.page) (ζ : b.vault.set) :=
  if P (tooth ζ) then tone o (tooth ζ) f else 0

section

variable (hf : Cabin o e f) {P : K → Prop} [DecidablePred P]
variable (hl : Lifts (fun k : b.vault.set => P (tooth k)))
include hf

theorem cabin_concert (P : K → Prop) [DecidablePred P] (ζ) :
    Cabin o e (concert o P f ζ) := by
  rw [concert]
  split
  · exact hc.cabin_tone hf _
  · exact hc.zero

include hl

omit [ArcTheory] in
theorem lift_concert : LiftsPacket (concert o P f) := by
  have h := hc.lift_tone (ζ := tooth (b := b)) (J.Zed.lifts_val_iff.mpr LiftsOn.id.val)
    (fun _ => hf) (LiftsOn.id.snd.post hf.lifts)
  refine ((LiftsOn.id.fst.post hl).if_then_else h (.const 0)).congr fun _ _ => ?_
  dsimp only [concert]
  split <;> rfl

omit [ArcTheory] in
theorem dry_concert (d) {l} (hi : CartInt l) (hk : ¬ Kept l) :
    (packetSum (concert o P f)).seats d l = 0 := by
  rw [out_tab (hc.lift_concert hf hl), ← integralZ_zero (tabZ b.vault.set)]
  refine integralZ_congr' fun i _ => ?_
  rw [concert]
  split
  · exact hc.dry_tone hf _ d hi hk
  · rw [seats_zero]; rfl

theorem tone_concert {ζ} (hz : IntK ζ) :
    tone o ζ (packetSum (concert o P f)) = if P ζ then tone o ζ f else 0 := by
  rw [hc.tab_tone ζ (hc.cabin_concert hf P) (hc.lift_concert hf hl)]
  have away i (h : ζ ≠ tooth i) : (tone o ζ ∘ concert o P f) i = 0 := by
    rw [Function.comp_apply, concert]
    split
    · rw [hc.tone_tone hf hz i.val.int, ite_eq_right h]
    · rw [tone_zero]
  by_cases hv : InVault b ζ
  · obtain ⟨i, rfl⟩ := hv
    funext a z
    rw [packetSum, tabInt_single i _]
    · rw [Function.comp_apply, concert]
      split
      · rw [hc.tone_tone hf hz i.val.int, ite_eq_left rfl]
      · rw [tone_zero]
    · intro j hn
      rw [away _ (fun e => hn (Subtype.ext (J.Zed.ext e.symm)))]
      rfl
  · have zero : tone o ζ f = 0 := not_ne_iff.mp fun hn => hv (hc.paid_tone hf hz hn).1
    rw [zero, ite_self]
    funext a z
    simp only [packetSum, away _ (fun e => hv ⟨_, e.symm⟩), Pi.zero_apply, integralZ_zero]

theorem cabin_sum : Cabin o e (packetSum (concert o P f)) :=
  hc.tab (hc.cabin_concert hf P) (hc.lift_concert hf hl)

end

theorem tones (hf : Cabin o e f) :
    packetSum (fun k : b.vault.set => tone o k.val.val f) = keep .ret f := by
  have hl : Lifts (fun _ : b.vault.set => True) := .const True
  have eq : concert o (fun _ => True) f = (fun k => tone o k.val.val f) :=
    funext fun _ => ite_eq_left trivial
  rw [← eq]
  refine hc.ret_eq hf (hc.cabin_sum hf (P := fun _ => True) hl)
    (hc.dry_concert hf hl) ?_
  exact fun h => (hc.tone_concert hf (P := fun _ => True) hl h).trans (ite_eq_left trivial)

omit hc [Place.Socket] [E.Size] [Wire] [IntegrationTheory]
  [GenericTheory] [FourierTheory] [ArcTheory] in
theorem lift_pos : Lifts (fun k : b.vault.set => 0 < tooth k) :=
  J.Zed.lifts_lt (.const 0) LiftsOn.id.val

omit [ArcTheory] in
theorem cents_lift (hf : Cabin o e f) : LiftsPacket (cents o f) :=
  hc.lift_concert hf (P := (0 < ·)) lift_pos

/-! ## Positive acquisition (with companion symmetry) -/

variable [RawTheory] (g : Mirror o e)

include g

theorem tone_companion (hf : Cabin o e f) (ζ) :
    tone o ζ (companion f) = companion (tone o (-ζ) f) := by
  have reflect := hc.companion_law g
  have hr := reflect.closed hf
  refine (hc.cabin_tone hr ζ).seat_ext (reflect.closed (hc.cabin_tone hf _)) fun d l hi => ?_
  by_cases hd : Spot o e d l
  · rw [hc.out hr _ _ hi, companion_seat, hc.out hf _ _ hi.neg,
      pitch, pitch, Prod.fst_neg, channel_neg]
    split
    next hk =>
      rw [frost_coeff, hc.coin_neg hd hk, neg_div, ← neg_add, neg_neg]
      simp only [companion_seat]
    · exact (map_zero _).symm
  · have z {f} (hf : Cabin o e f) : f.seats d l = 0 :=
      not_ne_iff.mp fun hn => hd (hf.spot hi hn)
    rw [z (hc.cabin_tone hr ζ), z (reflect.closed (hc.cabin_tone hf _))]

theorem positive (hf : Cabin o e f) (hr : companion f = f) :
    packetSum (cents o f) + companion (packetSum (cents o f)) = off o f := by
  let v := packetSum (concert o (0 < ·) f)
  have hv : Cabin o e v := hc.cabin_sum hf lift_pos
  apply eq_sub_of_add_eq
  change v + companion v + tone o 0 f = _
  refine hc.ret_eq hf
    (hc.add (hc.add hv ((hc.companion_law g).closed hv)) (hc.cabin_tone hf 0)) ?_ ?_
  · intro d l hi hk
    have dry {l} (hi : CartInt l) (hk : ¬ Kept l) : v.seats d l = 0 :=
      hc.dry_concert hf lift_pos d hi hk
    simp only [linear_seats.map_add, Pi.add_apply, companion_seat, dry hi hk,
      dry hi.neg (show ¬ Kept (-l) from by simpa only [Kept, Prod.fst_neg, channel_neg] using hk),
      map_zero, hc.dry_tone hf _ d hi hk, add_zero]
  · intro ζ hz
    have able {ζ} (hz : IntK ζ) : tone o ζ v = if 0 < ζ then tone o ζ f else 0 :=
      hc.tone_concert hf lift_pos hz
    rw [(linear_tone ..).map_add, (linear_tone ..).map_add, hc.tone_companion g hv,
      able hz, able hz.neg, hc.tone_tone hf hz .zero]
    simp only [neg_pos]
    rcases lt_trichotomy ζ 0 with h|rfl|h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_right h.ne, ← hc.tone_companion g hf, hr, zero_add, add_zero]
    · rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), companion_zero, zero_add,
        ite_eq_left rfl, zero_add]
    · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_right h.ne', companion_zero, add_zero, add_zero]

end Chime

namespace Chime

variable [Wire] [FourierTheory] [ArcTheory]
variable {f : Packet b.page} (hc : Chime o e)
include hc

theorem center_tone (hf : Cabin o e f) (ζ) : center (tone o ζ f) = tone o ζ (center f) := by
  refine (hc.centered (hc.cabin_tone hf ζ)).seat_ext (hc.cabin_tone (hc.centered hf) ζ)
    fun d l hl => ?_
  rw [Boarding.out_center (hc.cabin_tone hf ζ) d hl, hc.out (hc.centered hf) _ _ hl]
  split
  next he =>
    subst l
    simp only [hc.out hf _ _ CartInt.zero, pitch, Boarding.out_center hf _ CartInt.zero,
      ite_true]
    split
    · rw [coeff_integral (A := K) unitZ]
      · rfl
      · exact hf.berth.lift.comp (.pair
          (.pair (lifts_north (.const d) ((LiftsOn.const _).mul LiftsOn.id.fst)).fst
            (LiftsOn.id.snd.pair (.const d.2.2))) (.const 0)) fun _ _ => CartInt.zero
    · exact integralZ_zero _
  next he =>
    simp only [pitch, Boarding.out_center hf _ hl, ite_eq_right he, fourierCoeffZ_zero, ite_self]

/-! ## Off (offset projection difference) -/

theorem off_law [ClockTheory] : Stop o e (off o) := by
  have k : Stop o e (keep .ret) := hc.stop_filter (select_keep .ret)
  have t := hc.tone_law 0
  have closed {f} (hf : Cabin o e f) : Cabin o e (off o f) :=
    hc.sub (k.closed hf) (t.closed hf)
  refine ⟨closed, ?_, ?_, ?_, ?_⟩
  · intro f hf hm
    refine ⟨(closed hf).has, (closed hf).symm, fun a => ?_⟩
    rw [off, Pi.sub_apply, Clock.osc_sub]
    exact ((k.met hf hm).sliced _).sub ((t.met hf hm).sliced _)
  · exact fun hf hp a z => (k.here hf hp a z).sub (t.here hf hp a z)
  · exact fun hf hl => (k.lift hf hl).sub (t.lift hf hl)
  · intro σ R _ _ f hf hl
    rw [off, k.tab hf hl, t.tab hf hl]
    exact funext fun a => funext fun z => (integralZ_sub ..).symm

end Chime

end ClaspDesk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
