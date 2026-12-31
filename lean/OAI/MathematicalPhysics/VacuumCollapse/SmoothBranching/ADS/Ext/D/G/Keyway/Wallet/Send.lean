module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Sill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.KeywayTxn

/-!
# Fabric

A field space on a set of the sills. It carries:

* liftability;
* width on weather motion;
* compatibility between partner labels.

These are independent of prices. In particular the economic size of
a field can be measured separately. This is useful for repeating the
physical transactions.

Here we develop fabric properties and the basic calculus (along the
rulings), including the longitudinal primitive in the cabin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc T.Glide Head Geo DSL Lyre Grade Grade.Therapy
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Flute] [E.Size]

variable {i : Issue} {o : Clinic i} {t : Order o}

variable (w : Wallet t)

abbrev Label := Sky × Launch K
abbrev Site := Label × K

abbrev sit (σ : Sky) (a : Coord K) : Site := ((σ,a.1),a.2)
abbrev air (x : Site) := x.1.1
abbrev seat (x : Site) := (x.1.2,x.2)
abbrev rul {X : Type} (f : Site → X) (l : Label) := fun s => f (l,s)

abbrev chairs (D : Coord K → Prop) := {x : Site | D (seat x)}

variable {X R Y S : Type} [Reps X R] [Arcs X] [Reps Y S] [Arcs Y]
variable {D : Coord K → Prop}

structure Wake (D : Coord K → Prop) (A : K → Sky) (a : K → Coord K) : Prop where
  trail : w.Trail A a
  all ⦃v⦄ : v ∈ delta → D (a v)

structure Fabric (D : Coord K → Prop) (f : Site → X) : Prop where
  lift : LiftsOn f (chairs D)
  calm {A a} : w.Wake D A a → Arc (fun v => f (sit (A v) (a v)))
  deck {φ σ ρ l k s} : Campaign.Dance i σ ρ φ → w.Partners φ l k →
    D (l,s) → D (k,s) → f ((σ,l),s) = f ((ρ,k),s)

structure Roomy (D : Coord K → Prop) : Prop where
  steady {a} : D a → ∀ {b}, b ∈ disc (room i.y) a → D b
  seed {a} : D a → ∀ σ, w.Trail (fun _ => σ) (fun _ => a)
  nudge {A a} : w.Wake D A a →
    ∀ {b}, Arc b → (∀ v ∈ delta, b v ∈ disc (room i.y) (a v)) → w.Trail A b

variable {w}

namespace Roomy

omit [Flute]

variable {A : K → Sky} {a b : K → Coord K}

theorem root (r : w.Roomy D) {a} (ha : D a) (σ) :
    w.Wake D (fun _ => σ) (fun _ => a) :=
  ⟨r.seed ha σ, fun _ _ => ha⟩

theorem shift (r : w.Roomy D) (h : w.Wake D A a)
    (hb : Arc b) (d : ∀ v ∈ delta, b v ∈ disc (room i.y) (a v)) :
    w.Wake D A b :=
  ⟨r.nudge h hb d, fun _ hv => r.steady (h.all hv) (d _ hv)⟩

end Roomy

theorem Rails.roomy (r : w.Rails) : w.Roomy w.Drop where
  steady ha _ hb := r.stable ha hb
  seed ha := (r.flare ha).seed
  nudge h _ hb := (r.stays h.trail ⟨_, zero_mem_delta,h.all zero_mem_delta⟩).nudge hb

theorem RailsLong.roomy (r : w.RailsLong) : w.Roomy w.Cabin where
  steady ha _ hb := r.steady ha hb
  seed ha := (r.place ha).seed
  nudge h _ hb := (r.carry h.trail ⟨_, zero_mem_delta,h.all zero_mem_delta⟩).nudge hb

namespace Fabric

variable {f : Site → X} {g : Site → Y}

theorem congr (h : w.Fabric D f) {f' : Site → X} (e : Set.EqOn f f' (chairs D)) :
    w.Fabric D f' where
  lift := h.lift.congr e
  calm t := (h.calm t).congr (fun _ hv => e (t.all hv))
  deck d p hx hy := (e hx).symm.trans ((h.deck d p hx hy).trans (e hy))

theorem mapOn (h : w.Fabric D f) {U : Set X} {g : X → Y} (m : Set.MapsTo f (chairs D) U)
    (l : LiftsOn g U) (a : Hol g U) : w.Fabric D (fun x => g (f x)) where
  lift := l.comp h.lift m
  calm t := a (h.calm t) (fun _ hv => m (t.all hv))
  deck d p hx hy := congrArg g (h.deck d p hx hy)

theorem map (h : w.Fabric D f) {g : X → Y} (l : Lifts g) (a : Hol g Set.univ) :
    w.Fabric D (fun x => g (f x)) :=
  h.mapOn (fun _ _ => Set.mem_univ _) l a

theorem const (x : X) : w.Fabric D (fun _ => x) where
  lift := .const x
  calm _ := .const x
  deck _ _ _ _ := rfl

theorem pair (h : w.Fabric D f) (k : w.Fabric D g) : w.Fabric D (fun x => (f x,g x)) where
  lift := h.lift.pair k.lift
  calm t := (h.calm t).pair (k.calm t)
  deck d p hx hy := Prod.ext (h.deck d p hx hy) (k.deck d p hx hy)

variable {α β : Type}

theorem matrix {f : Site → Matrix α β X}
    (h : ∀ i j, w.Fabric D (fun x => f x i j)) : w.Fabric D f where
  lift := .matrix fun i j => (h i j).lift
  calm t := fun i j => (h i j).calm t
  deck d p hx hy := Matrix.ext fun i j => (h i j).deck d p hx hy

theorem entry {f : Site → Matrix α β X} (h : w.Fabric D f) (i j) :
    w.Fabric D (fun x => f x i j) :=
  h.map (g := fun x => x i j) (.entry .id i j)
    (fun _ h _ => h.entry i j)

theorem hol (h : w.Fabric D f) (r : w.Roomy D) {a} (ha : D a) (σ) :
    Hol (fun b => f (sit σ b)) (disc (room i.y) a) :=
  fun _ b d => h.calm (r.shift (r.root ha σ) b (fun _ hv => d hv))

theorem mul {f g : Site → KC} (h : w.Fabric D f) (k : w.Fabric D g) :
    w.Fabric D (fun x => f x * g x) :=
  (h.pair k).map (g := fun x => x.1 * x.2)
    (.mul (.fst .id) (.snd .id)) (.mul (.fst .id) (.snd .id))

theorem add {f g : Site → KC} (h : w.Fabric D f) (k : w.Fabric D g) :
    w.Fabric D (fun x => f x + g x) :=
  (h.pair k).map (g := fun x => x.1 + x.2)
    (.add (.fst .id) (.snd .id)) (.add (.fst .id) (.snd .id))

end Fabric

/-! #### Ruling calculus -/

abbrev Accent := Site → KC

def dot [Sub X] [SMul K X] [Prices X] (f : Site → X) : Site → X :=
  fun x => difZ (rul f x.1) x.2 1

omit [Request] [Design] [Forecast] [Camera] [Flute] [E.Size] in
theorem reseat {r : ℝ} (a : Coord K) {s} (h : s ∈ disc r a.2) :
    (a.1,s) ∈ disc r a := by
  rw [disc_prod]
  exact ⟨by simp, h⟩

namespace Fabric

theorem line {f : Site → X} (h : w.Fabric D f) (r : w.Roomy D)
    {x} (hx : x ∈ chairs D) : Hol (rul f x.1) (disc (room i.y) x.2) :=
  fun _ a d => h.hol r hx (air x) ((Arc.const _).pair a) (fun _ hv => reseat _ (d hv))

variable [ArcTheory] [FilterTheory] [TransferTheory]

variable [AddCommGroup X] [Module K X] [Prices X] [Cart X]
variable [AddCommGroup R] [Module ℝ R] [RepsCart X R]

theorem slope {f : Site → X} (h : w.Fabric D f) (r : w.Roomy D) :
    w.Fabric D (dot f) where
  lift := by
    refine LiftsOn.difZ_family (r := room i.y) (a := Prod.snd) (v := fun _ => 1)
      (f := fun x : Site => rul f x.1) ?_
      (fun x hx => h.line r (x := x) hx) (.snd .id) (.const _)
    change LiftsOn (fun z : Site × K => f (z.1.1,z.2)) _
    refine h.lift.comp (show LiftsOn (fun z : Site × K => (z.1.1,z.2)) _ from
      .pair (.fst (.fst .id)) (.snd .id)) ?_
    exact fun z hz => (r.steady (a := seat z.1)) hz.1 (reseat (seat z.1) hz.2)
  calm {A a} t := by
    refine arc_of_hasDifZ (f := fun v => rul f (A v,(a v).1))
      (x := fun v => (a v).2) (v := fun _ => 1) (fun v hv => ?_) ?_
    · have hx : sit (A v) (a v) ∈ chairs D := t.all hv
      exact ((h.line r hx).atZ (.disc ..)).hasDifZ 1
    · filter_upwards [mem_nhdsZ.mpr (.disc (room i.y) _)] with s hs
      exact h.calm (r.shift t (t.trail.arc.fst.pair (t.trail.arc.snd.add (.const (s • (1 : K)))))
        (fun v _ => reseat (a v) (by simpa [mem_disc,smul_eq_mul] using hs)))
  deck d p hx hy := by
    unfold dot
    apply difZ_congr
    filter_upwards [mem_nhdsZ.mpr (.disc (room i.y) _)] with v hv
    exact h.deck d p (r.steady hx (reseat _ hv)) (r.steady hy (reseat _ hv))

end Fabric

namespace RailsLong

variable (r : w.RailsLong)
include r

theorem carries {A a} (h : w.Wake w.Cabin A a) : w.Carries A a :=
  r.carry h.trail ⟨_,zero_mem_delta,h.all zero_mem_delta⟩

theorem root {a} (ha : w.Cabin a) (σ) :
    w.Carries (fun _ => σ) (fun _ => a) :=
  r.carries (r.roomy.root ha σ)

theorem along {a} (ha : w.Cabin a) {e} (he : |e| ≤ w.edge)
    {s} (hs : s ∈ Set.uIcc e a.2) :
    w.Cabin (a.1,s) ∧ Fuzzy (w.depth a) (w.depth (a.1,s)) := by
  rw [← segment_eq_uIcc] at hs
  obtain ⟨u,v,hu,hv,eq,rfl⟩ := hs
  obtain rfl : v = 1-u := by rw [← eq]; abel
  rw [smul_eq_mul, smul_eq_mul, add_comm]
  exact ((r.root ha 0).taxi he ⟨hu, sub_nonneg.mp hv⟩).2

theorem zero : |(0 : K)| ≤ w.edge := by rw [abs_zero]; exact r.edge.le

theorem axis {a} (ha : w.Cabin a) {s} (hs : s ∈ (boxZ 0 a.2).set) :
    w.Cabin (a.1,s) ∧ Fuzzy (w.depth a) (w.depth (a.1,s)) := by
  rw [boxZ_set_k] at hs
  exact r.along ha r.zero hs

theorem box {A a} (h : w.Wake w.Cabin A a) {u : K} (hu : u ∈ unitZ.set) :
    w.Wake w.Cabin A (fun v => ((a v).1,Cart.boxMap 0 (a v).2 u)) := by
  have eq (b : Coord K) : (b.1,Cart.boxMap 0 b.2 u) = Wx.taxi 0 (1-u) b := by
    -- coord K trivial
    have f := Cart.coord_boxMap 0 b.2 u ()
    change Cart.boxMap _ _ _ = 0 + (b.2-0)*u at f
    rw [f]
    simp only [Wx.taxi, sub_zero, zero_add, sub_sub_cancel, mul_zero, add_zero]
    rw [mul_comm]
  refine ⟨?_, fun v hv => (r.axis (h.all hv) (Cart.mapsTo_boxMap _ _ hu)).1⟩
  simp_rw [eq]
  rw [unitZ_set_k] at hu
  exact ((r.carries h).taxi r.zero
    ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩).1

end RailsLong

def spool (f : Accent) : Accent :=
  fun x => integralZ (boxZ 0 x.2) (rul f x.1)

namespace Fabric

variable {f : Accent}

theorem ruling (h : w.Fabric D f) (l : Label) :
    LiftsOn (rul f l) {s | D (l.2,s)} :=
  h.lift.comp (.pair (.const l) .id) (fun _ hs => hs)

theorem portion (h : w.Fabric w.Cabin f) (r : w.RailsLong)
    {x} (hx : x ∈ chairs w.Cabin) :
    LiftsOn (rul f x.1) (boxZ 0 x.2).set :=
  (h.ruling _).mono fun _ hs => (r.axis (a := seat x) hx hs).1

variable [IntegrationTheory]

theorem wind (h : w.Fabric w.Cabin f) (r : w.RailsLong) :
    w.Fabric w.Cabin (spool f) where
  lift := by
    refine liftsOn_boxZ (f := fun x : Site => rul f x.1) (.const 0) (.snd .id) ?_
    change LiftsOn (fun z : Site × K => f (z.1.1,z.2)) _
    refine h.lift.comp (show LiftsOn (fun z : Site × K => (z.1.1,z.2)) _ from
      .pair (.fst (.fst .id)) (.snd .id)) ?_
    exact fun z hz => (r.axis (a := seat z.1) hz.1 hz.2).1
  calm {A a} t := arc_boxZ (f := fun v => rul f (A v,(a v).1)) (.const 0) t.trail.arc.snd
    (fun v hv => h.portion r (x := sit (A v) (a v)) (t.all hv))
    (fun _ hu => h.calm (r.box t hu))
  deck d p hx hy := by
    unfold spool
    exact integralZ_congr (fun _ hs => h.deck d p (r.axis hx hs).1 (r.axis hy hs).1)

theorem dot_spool (h : w.Fabric w.Cabin f) (r : w.RailsLong)
    {x} (hx : x ∈ chairs w.Cabin) :
    dot (spool f) x = f x := by
  apply (hasDifZ_primitive (a := 0) (b := x.2) (h.ruling x.1) ?_ ?_).difZ
  · exact fun _ hs => (r.along (a := seat x) hx r.zero hs).1
  · exact (NearZ.disc (room i.y) x.2).mono fun _ hs =>
      r.roomy.steady hx (reseat (seat x) hs)

theorem still [ArcTheory] (h : w.Fabric w.Cabin f) (r : w.RailsLong)
    (hs : ∀ x ∈ chairs w.Cabin, dot f x = 0) {x} (hx : x ∈ chairs w.Cabin) :
    f x = f (x.1,0) := by
  have l := h.portion r hx
  rw [boxZ_set_k] at l
  refine eq_of_hasDifZ_zero l fun s hd => ?_
  have hy : (x.1,s) ∈ chairs w.Cabin :=
    (r.along (a := seat x) hx r.zero (Set.uIoo_subset_uIcc_self hd)).1
  rw [← hs _ hy]
  exact ((h.line r.roomy hy).atZ (.disc ..)).hasDifZ _

theorem price_spool [GenericTheory] (h : w.Fabric w.Cabin f) (r : w.RailsLong)
    {p q} {x} (hx : x ∈ chairs w.Cabin) (px : Price (-q) x.2)
    (hf : ∀ y ∈ chairs w.Cabin, Fuzzy (w.depth (seat x)) (w.depth (seat y)) →
      Price p (f y)) :
    Price (p-q) (spool f x) := by
  rw [sub_eq_add_neg, add_comm]
  refine price_integralZ_finite ?_ (h.portion r hx) ?_
  · rwa [boxZ_mass_k, sub_zero]
  · intro s hs
    have e := r.axis (a := seat x) hx hs
    exact hf (x.1,s) e.1 e.2

end Fabric

/-! #### Narrow command space -/

structure Cloth (w : Wallet t) [Zero X] (f : Site → X) : Prop extends w.Fabric w.Cabin f where
  off {x} : x ∈ chairs w.Cabin → ¬ w.Inked x.1.2 → f x = 0

namespace Cloth

variable [Zero X]

theorem congr {f g : Site → X} (h : w.Cloth f) (e : Set.EqOn f g (chairs w.Cabin)) :
    w.Cloth g :=
  ⟨h.toFabric.congr e, fun hx d => (e hx).symm.trans (h.off hx d)⟩

theorem zero : w.Cloth (fun _ => (0 : X)) :=
  ⟨.const _, fun _ _ => rfl⟩

theorem matrix {α β : Type} {f : Site → Matrix α β X}
    (h : ∀ i j, w.Cloth (fun x => f x i j)) : w.Cloth f :=
  ⟨.matrix (fun i j => (h i j).toFabric),
    fun hx d => Matrix.ext fun i j => (h i j).off hx d⟩

theorem entry {α β : Type} {f : Site → Matrix α β X}
    (h : w.Cloth f) (i j) : w.Cloth (fun x => f x i j) :=
  ⟨h.toFabric.entry i j, fun hx d => by
    rw [h.off hx d]; rfl⟩

variable {f g : Accent}

theorem add (h : w.Cloth f) (k : w.Cloth g) : w.Cloth (f+g) :=
  ⟨h.toFabric.add k.toFabric, fun hx d => by
    rw [Pi.add_apply, h.off hx d, k.off hx d, add_zero]⟩

theorem act (h : w.Cloth f) (k : w.Fabric w.Cabin g) : w.Cloth (g*f) :=
  ⟨k.mul h.toFabric, fun hx d => by rw [Pi.mul_apply, h.off hx d, mul_zero]⟩

theorem slope [ArcTheory] [TransferTheory] [FilterTheory]
    (h : w.Cloth f) (r : w.RailsLong) : w.Cloth (dot f) := by
  refine ⟨h.toFabric.slope r.roomy, fun {x} hx d => ?_⟩
  unfold dot
  refine (difZ_congr (g := fun _ => 0) ?_ _).trans (by simp)
  filter_upwards [mem_nhdsZ.mpr (.disc (room i.y) _)] with s hs
  exact h.off (x := (x.1,s)) (r.steady (a := seat x) hx (reseat (seat x) hs)) d

theorem wind [IntegrationTheory] (h : w.Cloth f) (r : w.RailsLong) : w.Cloth (spool f) := by
  refine ⟨h.toFabric.wind r, fun {x} hx d => ?_⟩
  unfold spool
  refine (integralZ_congr ?_).trans (integralZ_zero _)
  exact fun s hs => h.off (x := (x.1,s)) (r.axis (a := seat x) hx hs).1 d

end Cloth

end

/-!
# Signal

Signal space for planting chirps.

Our feeds will first be made in **affine** coordinates, while a chirp
uses **slope** coordinates. A signal keeps track of the active paths
needed for either viewpoint, the depth and support requirements, and
deck agreement.

We show how to execute a slope recipe in affine coordinates. In
particular, a differentiation bills the inverse of the affine-to-slope
speed. Its compatibility comes from differentiating the geometry at
fabric width.
-/

section

open ZoomCalc T.Glide Head Geo DSL Lyre Grade Grade.Therapy
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Flute] [E.Size]

variable {i : Issue} {o : Clinic i} {t : Order o}

variable (w : Wallet t)

abbrev lucidFee (_ : Wallet t) := 2.01 * (i.y.f * t.band.scale)

structure Awake : Prop extends w.Rails where
  lucid : Lucid w.wing w.lucidFee

structure Signal (f : Accent) : Prop extends w.Fabric w.Drop f where
  lifts : Lifts f
  off {x} : ¬ w.Drop (seat x) → f x = 0

/-- The corresponding instruction in slope. -/
def feed (f : Accent) : SkyInk :=
  fun σ l v => f (sit σ (w.warp.unbend (l,v)))

def slope (x : Site) := w.warp.slope (seat x)

abbrev speed := dot w.slope

def speedInv (x) := ((w.speed x)⁻¹ : K)

def gain (x : Site) := difZ w.warp.g (x.1.2,w.slope x) (0,1)

def root (x : Site) := ((w.gain x).sqrt)⁻¹

variable {w}

section
omit [Request] [Design] [Forecast] [Camera] [Flute] [E.Size]

theorem lucid_slice {r : ℝ} {f : Coord K → K}
    (h : UniformZ r (fun z : Layer × Coord K => f z.2)) :
    UniformZ r f where
  lifts := h.lifts.comp (.pair (.const 0) .id) (fun _ _ => trivial)
  hol x _ ha d := h.hol (0,x) ((Arc.const 0).pair ha) fun _ hv => Lucid.embed (d hv)

theorem seat_lifts : Lifts seat :=
  .pair (.snd (.fst .id)) (.snd .id)

theorem last_at {r} {f : Coord K → K} (h : UniformZ r f) (l v) :
    HolAt (fun u => f (l,u)) v :=
  ⟨r, fun _ ha d => h.hol (l,v) ((Arc.const l).pair ha)
    (fun _ hv => reseat (l,v) (d hv))⟩

theorem dif_last [ArcTheory] {r} {f : Coord K → K} (h : UniformZ r f) (l v) :
    difZ f (l,v) (0,1) = difZ (fun u => f (l,u)) v 1 :=
  ((HasDifZ.pair (.const l) .id).comp
    ((h.hol (l,v)).atZ (.disc ..))).difZ.symm

theorem lift_last [TransferTheory] [FilterTheory] {r} {f : Coord K → K}
    (h : UniformZ r f) {a : Site → Coord K} (ha : Lifts a) :
    Lifts (fun x => difZ f (a x) (0,1)) :=
  LiftsOn.difZ_family (r := r) (f := fun _ => f) (v := fun _ => (0,1))
    (h.lifts.comp (.snd .id) (fun _ _ => trivial))
    (fun _ _ => h.hol _) ha (.const _)

end

namespace Awake

variable (r : w.Awake)
include r

theorem tuned : w.coil.Tuned := r.traction.tuned

theorem wing : w.coil.wing = w.wing :=
  congrArg (fun s : Spindle K => s.wing) (r.staging.spindle t.h).symm

theorem warp : w.warp = w.coil.wing.warp :=
  congrArg (fun x => x.warp) r.wing.symm

theorem legal : w.warp.Legal w.chart := by
  unfold Wallet.chart Wallet.warp
  rw [← r.wing]
  exact r.tuned.warp_legal

theorem slope : UniformZ w.lucidFee w.warp.slope := by
  obtain ⟨_,e,_,q,_⟩ := r.lucid.clear
  rw [e]
  exact lucid_slice q.warp.slope

theorem aff : UniformZ w.lucidFee w.warp.aff := by
  obtain ⟨_,e,_,q,_⟩ := r.lucid.clear
  rw [e]
  exact lucid_slice q.warp.aff

theorem g : UniformZ w.lucidFee w.warp.g := by
  obtain ⟨_,e,_,q,_⟩ := r.lucid.clear
  rw [e]
  exact lucid_slice q.warp.g

theorem lift_slope : Lifts w.slope :=
  r.slope.lifts.comp seat_lifts (fun _ _ => trivial)

theorem trace [Travel] {A a} (h : w.Trail A a) :
    Wx.Trace i.y w.coil (Wx.activeGauge i.y t.band) a :=
  (r.traction.route.view h).toTrace

theorem fabric_slope [Travel] : w.Fabric w.Drop w.slope where
  lift := r.lift_slope.mono (Set.subset_univ _)
  calm h := by
    unfold Wallet.slope
    rw [r.warp]
    exact (r.trace h.trail).slope.arc
  deck _ p hx _ := p.slope hx.pane

theorem gain_price (x) : 0 < w.gain x ∧ ExactPrice 0 (w.gain x) := by
  unfold gain
  rw [r.warp]
  exact r.tuned.fine.sensitive _

theorem sqrt_price (x) : ExactPrice 0 (w.gain x).sqrt := by
  obtain ⟨p,q⟩ := r.gain_price x
  simpa only [zero_div] using q.sqrt p.le

section

variable [TransferTheory] [FilterTheory]

theorem lift_gain : Lifts w.gain :=
  lift_last r.g (seat_lifts.fst.pair r.lift_slope)

theorem lift_root : Lifts w.root :=
  r.lift_gain.sqrt.inv (fun x _ => (r.sqrt_price x).ne_zero)

end

variable [ArcTheory]

theorem speed_eq (x) :
    w.speed x = difZ w.warp.slope (seat x) (0,1) :=
  (dif_last r.slope x.1.2 x.2).symm

theorem speed_price (x) : ExactPrice (-w.coil.fee) (w.speed x) := by
  rw [r.speed_eq,r.warp]
  exact r.tuned.fine.slope _

variable [TransferTheory] [FilterTheory]

theorem lift_inv : Lifts w.speedInv :=
  ((lift_last r.slope seat_lifts).congr (fun _ _ => (r.speed_eq _).symm)).inv
    (fun x _ => (r.speed_price x).ne_zero)

variable [Travel]

theorem fabric_gain : w.Fabric w.Drop w.gain where
  lift := r.lift_gain.mono (Set.subset_univ _)
  calm h := by
    unfold gain Wallet.slope
    rw [r.warp]
    exact (r.trace h.trail).gSlope.arc
  deck {_ σ ρ l k s} d p hx hy := by
    unfold gain
    rw [r.fabric_slope.deck d p hx hy]
    rw [dif_last r.g l, dif_last r.g k, funext p.g]

theorem fabric_inv : w.Fabric w.Drop w.speedInv := by
  have h := r.fabric_slope.slope r.toRails.roomy
  exact {
    lift := r.lift_inv.mono (Set.subset_univ _)
    calm t := (h.calm t).inv (fun _ _ => (r.speed_price _).price) (r.speed_price _).low
    deck d p hx hy := congrArg Inv.inv (h.deck d p hx hy)
  }

theorem fabric_root [ElemTheory] : w.Fabric w.Drop w.root where
  lift := r.lift_root.mono (Set.subset_univ _)
  calm t :=
    ((r.fabric_gain.calm t).sqrt (r.gain_price _).2.low
      (fun _ _ => (r.gain_price _).2.price.sub (r.gain_price _).2.price)).inv
      (fun _ _ => (r.sqrt_price _).price) (r.sqrt_price _).low
  deck d p hx hy := congrArg (fun x : K => x.sqrt⁻¹) (r.fabric_gain.deck d p hx hy)

end Awake

namespace Signal

variable {f g : Accent}

theorem add (h : w.Signal f) (k : w.Signal g) : w.Signal (f+g) where
  toFabric := h.toFabric.add k.toFabric
  lifts := h.lifts.add k.lifts
  off d := by rw [Pi.add_apply,h.off d,k.off d,add_zero]

theorem act (h : w.Signal f) (b : w.Fabric w.Drop g) (l : Lifts g) :
    w.Signal (fun x => g x * f x) where
  toFabric := b.mul h.toFabric
  lifts := l.mul h.lifts
  off d := by rw [h.off d, mul_zero]

theorem actK (h : w.Signal f) {g : Site → K} (b : w.Fabric w.Drop g) (l : Lifts g) :
    w.Signal (fun x => g x * f x) :=
  h.act (b.map (g := fun k => (k : KC)) (.ofK .id) (fun _ a _ => a.ofK)) l.ofK

variable (h : w.Signal f) (r : w.Awake)
include h r

theorem blank {x} (hx : ¬ w.Drop (seat x)) :
    Set.EqOn (rul f x.1) (fun _ => 0) (disc (room i.y) x.2) :=
  fun s hs => h.off (x := (x.1,s)) fun d =>
    hx (r.stable d (by rw [disc_eq (reseat (seat x) hs)]; exact mem_disc_self))

theorem hol (x : Site) : Hol (rul f x.1) (disc (room i.y) x.2) := by
  by_cases d : w.Drop (seat x)
  · exact h.toFabric.line r.toRails.roomy (x := x) d
  · exact (Hol.const _).congr (h.blank r d).symm

theorem atZ (l v) : HolAt (rul f l) v :=
  (h.hol r (l,v)).atZ (.disc ..)

theorem dot_mem [TransferTheory] [FilterTheory] [ArcTheory] :
    w.Signal (dot f) where
  toFabric := h.toFabric.slope r.toRails.roomy
  lifts := by
    refine LiftsOn.difZ_family (a := Prod.snd) (v := fun _ => 1)
      (f := fun x : Site => rul f x.1) ?_
      (fun x _ => h.hol r x) (.snd .id) (.const _)
    change LiftsOn (fun z : Site × K => f (z.1.1,z.2)) _
    exact h.lifts.comp (show LiftsOn (fun z : Site × K => (z.1.1,z.2)) _ from
      .pair (.fst (.fst .id)) (.snd .id)) (fun _ _ => trivial)
  off d := by
    unfold dot
    refine (difZ_congr (g := fun _ => 0) ?_ _).trans (by simp)
    filter_upwards [mem_nhdsZ.mpr (.disc (room i.y) _)] with _ hv
    exact h.blank r d hv

omit h in
theorem slope_feed (σ a) :
    w.feed f σ a.1 (w.warp.slope a) = f (sit σ a) :=
  congrArg (fun b => f (sit σ b)) (show w.warp.unbend _ = a from
    Prod.ext rfl (r.legal.aff_slope a.1 a.2))

theorem feed_at [ArcTheory] (σ l v) : HolAt (w.feed f σ l) v :=
  (h.atZ r (σ,l) _).comp (last_at r.aff l v)

/-- Ruling differentiation pays for a slope differentiation, after
dividing by the speed. -/
theorem feed_dif [ArcTheory] (σ l s) :
    difZ (w.feed f σ l) (w.warp.slope (l,s)) 1 =
      w.speedInv ((σ,l),s) * dot f ((σ,l),s) := by
  let z := w.warp.slope (l,s)
  let x := ((σ,l),s)
  have hd := last_at r.slope l s
  have ha := h.feed_at r σ l z
  have e : dot f x = w.speed x • difZ (w.feed f σ l) z 1 := by
    have e' := ha.difZ_comp (f := fun u => w.warp.slope (l,u)) (x := s) hd 1
    have ee : (fun v => w.feed f σ l (w.warp.slope (l,v))) = rul f (σ,l) :=
      funext fun v => slope_feed r σ (l,v)
    rw [ee,ha.difZ_eq_smul] at e'
    exact e'
  rw [e,← KC.smul_def]
  change _ = (w.speed x)⁻¹ • (w.speed x • difZ _ _ _)
  rw [inv_smul_smul₀ (r.speed_price x).ne_zero]

theorem recipe [Travel] [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory]
    (e : Dict.Synth.Recipe) :
    ∃ g, w.Signal g ∧ ∀ σ l,
      Txn.stamp i t.h e l (w.feed f σ l) = w.feed g σ l := by
  unfold Txn.stamp
  induction e with
  | input =>
    exact ⟨f,h,fun σ l => by rw [Dict.Synth.Recipe.run]⟩
  | add _ _ u v =>
    obtain ⟨_,hu,eu⟩ := u
    obtain ⟨_,hv,ev⟩ := v
    exact ⟨_, hu.add hv, fun σ l => by rw [Dict.Synth.Recipe.run, eu, ev]; rfl⟩
  | scale c _ u =>
    obtain ⟨_,hu,eu⟩ := u
    exact ⟨_, hu.act (.const c) (.const _),
      fun σ l => by rw [Dict.Synth.Recipe.run,eu]; rfl⟩
  | slope _ u =>
    obtain ⟨_,hu,eu⟩ := u
    refine ⟨_, hu.actK r.fabric_gain r.lift_gain, fun σ l => ?_⟩
    rw [Dict.Synth.Recipe.run,eu]
    funext v
    obtain ⟨s,rfl⟩ : ∃ s, w.warp.slope (l,s) = v := ⟨_,r.legal.slope_aff l v⟩
    rw [slope_feed r σ (l,s),slope_feed r σ (l,s)]
    rfl
  | root _ u =>
    obtain ⟨_,hu,eu⟩ := u
    refine ⟨_, hu.actK r.fabric_root r.lift_root, fun σ l => ?_⟩
    rw [Dict.Synth.Recipe.run,eu]
    funext v
    obtain ⟨s,rfl⟩ : ∃ s, w.warp.slope (l,s) = v := ⟨_,r.legal.slope_aff l v⟩
    rw [slope_feed r σ (l,s),slope_feed r σ (l,s)]
    rfl
  | dif _ u =>
    obtain ⟨_,hu,eu⟩ := u
    refine ⟨_, (hu.dot_mem r).actK r.fabric_inv r.lift_inv, fun σ l => ?_⟩
    rw [Dict.Synth.Recipe.run,eu]
    funext v
    obtain ⟨s,rfl⟩ : ∃ s, w.warp.slope (l,s) = v := ⟨_,r.legal.slope_aff l v⟩
    rw [slope_feed r σ (l,s)]
    exact hu.feed_dif r σ l s

omit r in
theorem active {σ l v} (ne : w.feed f σ l v ≠ 0) : w.Drop (w.warp.unbend (l,v)) :=
  Classical.byContradiction (fun d => ne (h.off (x := sit σ _) d))

theorem payee {φ σ ρ l k} (d : Campaign.Dance i σ ρ φ) (p : w.Partners φ l k) :
    w.feed f σ l = w.feed f ρ k := by
  funext v
  have ok : ∀ s, w.Drop (l,s) → w.warp.slope (l,s) = v →
      w.feed f σ l v = w.feed f ρ k v := by
    intro s hl e
    have e' := (p.slope hl.pane).symm.trans e
    nth_rw 1 [← e]
    rw [slope_feed r σ (l,s),← e',slope_feed r ρ (k,s)]
    exact h.deck d p hl ((p.drop s).mp hl)
  by_cases el : w.feed f σ l v = 0
  · by_cases ek : w.feed f ρ k v = 0
    · exact el.trans ek.symm
    · have hl := (p.drop (w.warp.aff (k,v))).mpr (h.active ek)
      exact ok _ hl ((p.slope hl.pane).trans (r.legal.slope_aff _ _))
  exact ok _ (h.active el) (r.legal.slope_aff _ _)

theorem through {A a} (t : w.Trail A a) :
    Arc (fun v => f (sit (A v) (a v))) := by
  by_cases d : ∃ v ∈ delta, w.Drop (a v)
  · exact h.calm ⟨t,fun _ hv => (r.stays t d).all hv⟩
  exact (Arc.const 0).congr fun v hv => (h.off (fun c => d ⟨v,hv,c⟩)).symm

theorem native :
    Wx.Native i.y w.coil t.band (K.real t.d.r) (w.feed f) where
  support {_ l v} ne := by
    have b := (r.flare (h.active ne)).bed
    rwa [show w.warp.slope (w.warp.unbend (l,v)) = v from r.legal.slope_aff _ _] at b
  lifts := by
    change Lifts (fun z : Sky × Coord K => f ((z.1,z.2.1), w.warp.aff z.2))
    refine h.lifts.comp ?_ (fun _ _ => trivial)
    exact .pair (.pair (.fst .id) (.fst (.snd .id)))
      (r.aff.lifts.comp (.snd .id) (fun _ _ => trivial))
  path t := (h.through r t).congr fun _ _ => by
    rw [← r.warp]
    exact (slope_feed r _ _).symm

end Signal

end

/-!
# Sending instructions

For chirps we use a priced signal and send via a successful
etching recipe. For solos we just send a label stamp.
-/

section

open ZoomCalc T.Glide Head Geo DSL Lyre Grade Grade.Therapy
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Flute] [E.Size]

variable {i : Issue} {o : Clinic i} {t : Order o}

variable (w : Wallet t)

/-- Request signal for the chirp case. -/
structure Tone (f : Accent) : Prop extends w.Signal f where
  price (x) : Price (-(Txn.fee i / 2)) (f x)

def ink (e : Dict.Synth.Recipe) (f : Accent) : SkyInk :=
  fun σ l => Txn.ink i t.h e l (w.feed f σ l)

/-- Request amplitude for solo. -/
abbrev Page := Sky → Launch K → KC

structure Note (f : Page) : Prop where
  support {σ l} : f σ l ≠ 0 → w.Inked l
  lifts : Lifts (Function.uncurry f)
  arc {A l} : w.Slipstream A l → Arc (fun v => f (A v) (l v))
  deck {φ σ ρ l k} : Campaign.Dance i σ ρ φ → w.Partners φ l k → f σ l = f ρ k
  price (σ l) : Price 0 (f σ l)

def plain (_ : Wallet t) (f : Page) : SkyInk :=
  fun σ l _ => Txn.soloInk i t.h (f σ l)

/-- In both cases we can buy. -/
structure RequestInk {n} (g : Ticket i.menu n) (J : SkyInk) : Prop extends w.Sent g J where
  zone {σ l v} : J σ l v ≠ 0 → w.Inked l

variable {w}

omit [Camera] [Flute] [E.Size] in
theorem link.dance {σ ρ a b} (h : link i σ ρ a b) :
    Campaign.Dance i σ ρ (.az a b) := by
  refine ⟨σ-ρ,(sub_add_cancel _ _).symm,?_⟩
  rcases h with ⟨d,rfl,rfl⟩ | ⟨d,rfl,rfl⟩
  · exact .inl ⟨d,Rotate.Iso.az_zero⟩
  · exact .inr ⟨d,rfl⟩

omit [Camera] [Flute] [E.Size] in
theorem dance_id (i : Issue) (σ) : Campaign.Dance i σ σ .ident :=
  ⟨0, (zero_add _).symm,.inr ⟨rfl,Rotate.Iso.az_zero.symm⟩⟩

omit [Camera] in
theorem pane_of {a x} (h : x ∈ w.y.patch t.h) (v : w.y.Witness t.h x a) :
    w.Pane a :=
  ⟨v.1,(show x = w.pos a from v.2.symm) ▸ h.2.1⟩

def Paired (w : Wallet t) (J : SkyInk) : Prop :=
  ∀ ⦃φ σ ρ l k⦄, Campaign.Dance i σ ρ φ → w.Partners φ l k → J σ l = J ρ k

theorem Paired.duplicates {J} (h : w.Paired J) (r : w.Rails) :
    Wx.Duplicates w.y t.h J :=
  fun σ v _ _ hx _ ha _ hb => congrFun (h (dance_id i σ)
    (r.duplicate (pane_of hx ha) (pane_of hx hb) (ha.2.trans hb.2.symm)).2) v

theorem Paired.request {n} {g : Ticket i.menu n} {J} (h : w.Paired J)
    (r : w.Rails) (send : w.g.Send (g.leaf t.h g.mark) J)
    (price : ∀ σ l v, Price (-(Txn.fee i)) (J σ l v))
    (z : ∀ σ l v, J σ l v ≠ 0 → w.Inked l) : w.RequestInk g J where
  send := send
  price σ l v _ := price σ l v
  deck d _ hx _ ha v _ := congrFun (h d.dance (r.slide (pane_of hx ha) _ _)).symm v
  support hx ha _ _ ne := ha.2 ▸ r.hot (pane_of hx ha) (z _ _ _ ne)
  zone := z _ _ _

omit [Flute] in
theorem still_air (w : Wallet t) (σ l) :
    w.Slipstream (fun _ => σ) (fun _ => l) where
  fair := {
    arc := .const σ
    time := by simp
    axis := by simp
    pass := by simp
  }
  arc := .const l
  move := fun _ _ => mem_box_self

variable [Pen.Press] {z : Slip}

theorem Good.depth (u : w.Good z) : K.real t.d.r ≤ 4 :=
  (K.real_strictMono.monotone (u.active.range.2.trans (by norm_num : (1.2:ℝ) ≤ 4))).trans
    (map_ofNat _ 4).le

namespace Tone

variable [Travel] {f} (h : w.Tone f)

include h

theorem wave (r : w.Awake) (u : w.Good z) (σ l) : Txn.Wave i t.h (w.feed f σ l) where
  band := by
    have n := h.toSignal.native r
    refine ⟨n.lifts.comp (show Lifts (fun v : K => (σ,l,v)) from
      .pair (.const _) (.pair (.const _) .id)) (fun _ _ => trivial), ?_, ?_⟩
    · intro x ne
      rw [neg_zero]
      exact (n.support ne).slope
    · intro x v hv d
      refine r.traction.handoff.air n u.depth (w.still_air σ l) ?_ (v := v) ⟨hv, ?_⟩
      · simp
      · intro a ha
        refine High.mono ?_ (show 4 * (i.y.f * t.band.gap) ≤ Txn.bandwidth i t.h from
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (show 0 ≤ i.y.f by
            unfold Slip.f; exact mul_nonneg i.y.pos.le (by positivity)) t.band.gap_pos.le))
        rw [← mem_disc, disc_eq (d zero_mem_delta)]
        exact d ha
  support {v} ne := by
    obtain ⟨_,_,_,_,_,z⟩ := r.lucid.clear
    have b := r.lucid.lit (h.toSignal.active ne).pane.1
    have c := z.aperture.slope b
    apply abs_le.mpr
    rwa [show w.wing.warp.slope (w.warp.unbend (l,v)) = v from
      r.legal.slope_aff l v] at c
  price _ := h.price _

theorem request [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    (r : w.Awake) (u : w.Good z) {e} (etch : Txn.Etches i t.h e)
    (g : Ticket i.menu 24) : w.RequestInk g (w.ink e f) := by
  obtain ⟨k,hk,eq⟩ := h.toSignal.recipe r e
  have p : w.Paired (w.feed k) := fun _ _ _ _ _ d s => hk.payee r d s
  have ewrap : w.ink e f = Wx.wrap i.roll t.h (w.feed k) := by
    funext σ l v
    unfold ink Txn.ink
    rw [eq]
    rfl
  rw [ewrap]
  have wrapped : w.Paired (Wx.wrap i.roll t.h (w.feed k)) := by
    intro φ σ ρ l n d s
    funext v
    unfold Wx.wrap
    rw [p d s]
    have z : (i.roll.wing t.h).leg (l,v) = (i.roll.wing t.h).leg (n,v) := s.leg v
    rw [z]
  refine wrapped.request r.toRails ?_ ?_ ?_
  · exact .wrap u.active (g.valid _ _) (by cases g <;> rfl) (hk.native r)
      (p.duplicates r.toRails)
  · rw [← ewrap]
    exact fun σ l => etch.price l (h.wave r u σ l)
  · intro σ l v ne
    exact (hk.active (right_ne_zero_of_mul ne)).inked

end Tone

namespace Note

theorem request [Txn.Theory] {f} (h : w.Note f) (r : w.Awake) (u : w.Good z)
    (g : Ticket i.menu 2) : w.RequestInk g (w.plain f) := by
  have p : w.Paired (w.plain f) := by
    intro φ σ ρ l k d s
    unfold plain
    rw [h.deck d s]
  let c := (-2 * (Tape.pairMass i.roll t.h i.post : KC))⁻¹
  let m := fun σ l => Txn.soloInk i t.h (f σ l)
  have eq : m = fun σ l => f σ l * c := by
    funext σ l
    exact div_eq_mul_inv _ _
  have zone {σ l} (x : m σ l ≠ 0) : w.Inked l := by
    rw [eq] at x
    exact h.support (left_ne_zero_of_mul x)
  have stamp : Wx.Stamp i.y w.coil t.band (K.real t.d.r) m := {
    support ne := (zone ne).toCrown
    lifts := by
      rw [eq]
      exact h.lifts.mul (.const c)
    path v := by rw [eq]; exact (h.arc v).mul (.const c)
  }
  exact p.request r.toRails (.stamp u.active ⟨g.valid _ _, by cases g; rfl⟩ stamp
      (p.duplicates r.toRails))
    (fun σ l _ => Txn.Theory.solo_price t.h u.valid.credible (h.price σ l))
    (fun _ _ _ ne => zone ne)

end Note

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet
