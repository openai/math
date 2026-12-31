module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Strategy

/-!
# The cap scene

Geometry as seen throughout any slot footprint. Comparisons and
coarse penetration estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section
open Ultra ZoomCalc Geod Silo
open ZoomCalc.Cart (size)
open scoped Matrix Short

/-- Common tools. -/
class Observatory : Prop where
  transfer : TransferTheory
  filter : FilterTheory
  arc : ArcTheory
  generic : GenericTheory
  integration : IntegrationTheory
  elem : ElemTheory
  meridian : D.Geo.MeridianTheory
  geod : Geod.Theory
  hammock : Hammock.Theory

theorem observatory [TransferTheory] [FilterTheory] [ArcTheory] [GenericTheory]
    [IntegrationTheory] [ElemTheory] [D.Geo.MeridianTheory]
    [Geod.Theory] [Hammock.Theory] : Observatory where
  transfer := inferInstance
  filter := inferInstance
  arc := inferInstance
  generic := inferInstance
  integration := inferInstance
  elem := inferInstance
  meridian := inferInstance
  geod := inferInstance
  hammock := inferInstance

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Rim.observatory

open scoped KSolve
open Ultra ZoomCalc Geod Silo
open ZoomCalc.Cart (size)
open scoped Matrix Short

namespace Short

attribute [scoped instance] Observatory.transfer Observatory.filter Observatory.arc
  Observatory.generic Observatory.integration Observatory.elem
  Observatory.meridian Observatory.geod Observatory.hammock

end Short

variable [Zoom]

/-! ## The slots of one cap -/

namespace Seat

structure Same (i j : Seat) : Prop where
  gate : i.gate = j.gate
  south : i.south = j.south

@[expose] section

def site (i : Seat) (u : K4) : Site K := ⟨i.gate,i.south,u⟩

def withBand (i : Seat) (a : Band) : Seat := { i with band := a }

/-- Center z. -/
def c (i : Seat) : K := i.band.bar

end

variable {i j k : Seat}

theorem bound (i : Seat) : |i.c| ≤ 0.5 := Park.bar_bound _

omit [Zoom] in
theorem with_same (i : Seat) (a) : i.Same (i.withBand a) := ⟨rfl,rfl⟩

omit [Zoom] in
theorem Same.refl (i : Seat) : i.Same i := ⟨rfl,rfl⟩

omit [Zoom] in
theorem Same.symm (h : i.Same j) : j.Same i := ⟨h.gate.symm,h.south.symm⟩

omit [Zoom] in
theorem Same.trans (h : i.Same j) (e : j.Same k) : i.Same k :=
  ⟨h.gate.trans e.gate,h.south.trans e.south⟩

theorem Same.sep (h : i.Same j) (e : i ≠ j) : 0.5 ≤ |i.c - j.c| := by
  have f : i.band ≠ j.band := fun u => e (Seat.ext h.gate h.south u)
  unfold c
  generalize i.band = x at *
  generalize j.band = y at *
  cases x <;> cases y <;> try exact False.elim (f rfl)
  all_goals norm_num [Band.bar]

omit [Zoom] in
theorem another (i : Seat) : ∃ j, i.Same j ∧ i ≠ j := by
  obtain ⟨b, e⟩ : ∃ b, i.band ≠ b := by
    cases i.band <;> first | exact ⟨.mid, by decide⟩ | exact ⟨.left, by decide⟩
  exact ⟨_,i.with_same b,fun f => e (congrArg band f)⟩

end Seat

namespace Ground
variable [Request] [Design] [Block] (p : Ground)

@[expose] section
abbrev ε := p.park.ε
abbrev M := p.park.M
abbrev L := p.park.L
abbrev level := p.hall.level
abbrev J (i : Seat) := p.park.m.chart i.south

/-- Normalized depth. -/
abbrev d := p.park.v

/-- Relative to slot. -/
abbrev z := p.park.z

/-- Relative to mouth. -/
def Z (i : Seat) (u : K4) := p.park.m.z pen (i.site u)
end

theorem L_pos : 0 < p.L := p.park.L_pos

theorem Z_eq (i u) : p.Z i u = p.z i u + i.c := Park.z_eq _ _

theorem z_eq (i u) : p.z i u = p.Z i u - i.c := eq_sub_of_add_eq (p.Z_eq ..).symm

theorem same_J {i j : Seat} (e : i.Same j) : p.J j = p.J i := by unfold J; rw [e.south]

theorem same_Z {i j : Seat} (e : i.Same j) (u) : p.Z j u = p.Z i u := by
  unfold Z Seat.site; rw [e.south,e.gate]

theorem same_z {i j : Seat} (e : i.Same j) (u) :
    p.z j u = p.z i u + (i.c - j.c) := by
  rw [z_eq,p.same_Z e,Z_eq]; ring

/-- Working scene for the whole cap. -/
structure Grid (i : Seat) (x u : K4) : Prop where
  pos : p.J i u = x
  depth : |p.d u| ≤ 5
  lat : |p.Z i u| ≤ 3.3

/-- Smaller, still covers the occupied footprints; again independent
of slot. -/
structure Here (i : Seat) (x u : K4) : Prop where
  pos : p.J i u = x
  depth : |p.d u| ≤ 1.05
  lat : |p.Z i u| ≤ 2.05

variable {p} {i j : Seat} {x y u a : K4}

namespace Grid
variable (g : p.Grid i x u)
include g

theorem z : |p.z i u| ≤ 3.8 := by rw [z_eq]; ksolve [g.lat,i.bound]

theorem patch : p.park.Patch i u :=
  ⟨lt_of_le_of_lt g.depth (by norm_num), lt_of_le_of_lt g.z (by norm_num)⟩

theorem low : |u 2| ≤ 5*p.L^2 := by
  simpa only [d, Park.v, abs_div, abs_of_pos (pow_pos p.park.L_pos _),
    div_le_iff₀ (pow_pos p.park.L_pos _)] using g.depth

theorem sea : p.park.Sea u := g.low.trans (by ks p.park [])

theorem near : p.park.Near (i.site u) := ⟨g.sea,g.lat.trans (by norm_num)⟩

theorem same (e : i.Same j) : p.Grid j x u :=
  ⟨by rw [p.same_J e,g.pos], g.depth, by rw [p.same_Z e]; exact g.lat⟩

variable (k : p.park.Coastline)
include k

theorem coast : p.park.Coast i.south u := k.sea _ g.sea

theorem tube : x ∈ p.hall.ann.tube := g.pos ▸ (g.coast k).tube

theorem level_eq : p.level x = u 2 := g.pos ▸ (g.coast k).level

theorem level : p.level x = p.d u * p.L^2 := by
  rw [g.level_eq k]
  exact (div_mul_cancel₀ _ (pow_pos p.L_pos _).ne').symm

theorem nonneg (h : 0 ≤ p.level x) : 0 ≤ p.d u :=
  nonneg_of_mul_nonneg_left (by rwa [← g.level k]) (pow_pos p.L_pos 2)

theorem both (f : p.Grid j x a) :
    i.Same j ∧ ∃ z, p.park.Deck z ∧ u = a + Pi.single 1 z :=
  let ⟨b,c,d⟩ := k.only g.near f.near (g.pos.trans f.pos.symm)
  ⟨⟨b,c⟩,d⟩

end Grid

namespace Here
variable (g : p.Here i x u)
include g

theorem grid : p.Grid i x u :=
  ⟨g.pos,g.depth.trans (by norm_num),g.lat.trans (by norm_num)⟩

theorem patch : Rim.Patch p.hall x (i.site u) :=
  ⟨g.pos,g.depth.trans (by norm_num),g.lat.trans (by norm_num)⟩

theorem same (e : i.Same j) : p.Here j x u :=
  ⟨(g.grid.same e).pos,g.depth,by rw [p.same_Z e]; exact g.lat⟩

end Here

section
variable [GenericTheory] (p : Ground)
open ZoomCalc.BigZ

theorem d_lip (u a) : |p.d u - p.d a| ≤ p.M 611 * size (u-a) := by
  unfold d Park.v
  rw [← sub_div]
  have t : |u 2 - a 2| ≤ size (u-a) := size_vector_le_iff.mp (le_refl (size (u-a))) 2
  ks p.park [t]

theorem z_lip (i u a) : |p.z i u - p.z i a| ≤ p.M 611 * size (u-a) := by
  unfold z Park.z
  rw [← sub_div, sub_sub_sub_cancel_right]
  have t : |u 3 - a 3| ≤ size (u-a) := size_vector_le_iff.mp (le_refl (size (u-a))) 3
  ks p.park [t]

theorem Z_lip (i u a) : |p.Z i u - p.Z i a| ≤ p.M 611 * size (u-a) := by
  rw [Z_eq,Z_eq,add_sub_add_right_eq_sub]
  exact p.z_lip i u a

variable {p}

theorem Here.expand (g : p.Here i x u) (h : size (a-u) ≤ p.ε 612) : p.Grid i (p.J i a) a :=
  ⟨rfl,
    by ks p.park [p.d_lip a u,g.depth,h],
    by ks p.park [p.Z_lip i a u,g.lat,h]⟩

theorem Here.move (g : p.Here i x u) (k : p.park.Coastline)
    (h : size (y-x) ≤ p.ε 613) :
    ∃ a, p.Grid i y a ∧ size (a-u) ≤ p.M 602 * size (y-x) := by
  obtain rfl := g.pos
  obtain ⟨a,rfl,f⟩ := k.onto _ g.grid.sea (h.trans (by ks p.park []))
  exact ⟨_,g.expand (f.trans (by ks p.park [h])),f⟩

end

variable [Forecast]

section
variable (p : Ground) (b : Brochure) (i : Seat)

@[expose] section

/-- Year-specific ruling parameterizations. -/
abbrev pos (v) := (p.pane b i v).pos

abbrev m (v) := (p.pane b i v).spool
abbrev halo (v) := (p.pane b i v).halo

/-- Shoulder distance. -/
def D (v x) := p.height i - p.m b i v x

abbrev value (k v) := (p.piece b i k v).value

/-- Tide reading. -/
abbrev ratio (k x) := p.level x / p.tide b k

end
end

variable [Desk] [Calendar] [Observatory]

namespace Live
variable {b w} (h : p.Live b w)
include h

theorem depth (i k v x) : (p.piece b i k v).depth x = p.D b i v x := by
  rw [Piece.depth, h.height]; rfl

theorem high (i) : |p.height i - 1| ≤ 0.002 := h.targets.height i

omit [Observatory] in
theorem bend (i) : |p.park.bend i - 0.5| ≤ 0.001 := (h.idle i).pilot.bend i

section
variable (g : p.Grid i x u)
include g

theorem read (v) : p.m b i v x = (p.ride b i v).level u := by
  obtain rfl := g.pos
  exact (h.safe i v).spool_patch h.coast (h.ok i v) g.patch (g.z.trans (by norm_num))

theorem model (v) :
    |p.m b i v x - (p.d u + p.park.bend i * p.z i u ^ 2)| ≤ 2*p.ε 601 := by
  rw [h.read g]
  exact (h.safe i v).level_model g.patch

theorem coarse (v) :
    |p.m b i v x - (p.d u + 0.5*p.z i u^2)| ≤
        0.001*p.z i u^2 + 2*p.ε 601 := by
  ksolve [h.model g v,h.bend i]

theorem tie {b' w'} (h' : p.Live b' w') (v v') :
    |p.m b i v x - p.m b' i v' x| ≤ p.ε 641 := by
  rw [h.read g,h'.read g]
  exact (h.safe i v).same (h'.safe i v').toSails g.patch g.patch rfl rfl

theorem spectator (v v') : |p.m b i v x - p.m b i v' x| ≤ |v-v'| := by
  rw [h.read g,h.read g]
  exact ((h.stable i v v').level g.patch g.patch (add_zero _).symm).trans (by ks p.park [])

variable (f : p.Grid i y a)
include f

/-- Secant estimate on the whole footprint. The sharp coefficient
on depth and the small additive tangent-errors will both be important. -/
theorem secant (v) :
    |p.m b i v x - p.m b i v y -
      ((p.d u - p.d a) + p.park.bend i * (p.z i u + p.z i a) * (p.z i u - p.z i a))| ≤
      p.ε 600 * (|p.d u - p.d a| + |p.z i u - p.z i a|) + p.ε 641 * size (u-a) := by
  rw [h.read g,h.read f, mul_assoc _ (_+_), ← sq_sub_sq, mul_sub, sub_add_sub_comm]
  exact (h.safe i v).level_sec g.patch f.patch

theorem scene_lip (v) : |p.m b i v x - p.m b i v y| ≤ p.M 612 * size (u-a) := by
  have t : |p.park.bend i * (p.z i u + p.z i a)| ≤ 4 := by
    ksolve [h.bend i,g.z,f.z]
  have m {x d z c r : K} (e : |x - (d + c*z)| ≤ p.ε 600 * (|d| + |z|) + p.ε 641 * r)
      (hc : |c| ≤ 4) (hd : |d| ≤ p.M 611 * r) (hz : |z| ≤ p.M 611 * r) : |x| ≤ p.M 612 * r := by
    have s : |x| ≤ 2*|d| + 5*|z| + r := by
      ks p.park [e,hc,show 0 ≤ r by ks p.park [hd]]
    ks p.park [s,hd,hz]
  exact m (h.secant g f v) t (p.d_lip ..) (p.z_lip ..)

end

theorem m_lip (g : p.Here i x u) (hx : size (y-x) ≤ p.ε 613) (v) :
    |p.m b i v y - p.m b i v x| ≤ p.M 613 * size (y-x) := by
  obtain ⟨_,f,m⟩ := g.move h.coast hx
  exact (h.scene_lip f g.grid v).trans (by kv p.park [m])

end Live

/-- A little larger than the occupied region (using launch
and final depth). -/
structure Inlet (p : Ground) (b : Brochure) (i : Seat) (v : K) (x u : K4) : Prop where
  grid : p.Grid i x u
  above : -0.01 ≤ p.d u
  top : p.m b i v x ≤ 1.02

abbrev coord (p : Ground) (b : Brochure) (i : Seat) (v : K) :=
  (p.ride b i v).chart

namespace Inlet
variable {b v w} (g : p.Inlet b i v x u) (h : p.Live b w)
include g h

theorem z : |p.z i u| ≤ 1.44 := by
  ks p.park [g.above,g.top,h.coarse g.grid v]

theorem here : p.Here i x u :=
  ⟨g.grid.pos,
    by ks p.park [g.above,g.top,h.coarse g.grid v],
    by rw [Z_eq]; ksolve [g.z h,i.bound]⟩

theorem m : |p.m b i v x| ≤ 1.02 := by
  ks p.park [g.above,g.top,h.coarse g.grid v]

theorem spot : (p.ride b i v).At (p.coord b i v u) u :=
  (h.safe i v).spot g.grid.patch

theorem depth : p.park.M₀ (p.coord b i v u) = p.m b i v x :=
  (h.read g.grid v).symm

theorem time : |p.park.σ (p.coord b i v u)| ≤ 1.46 := by
  have l := (h.safe i v).lat (g.spot h).box
  rw [(g.spot h).pos] at l
  ks p.park [l,(h.safe i v).pilot.vy i,g.z h]

theorem strip : p.park.Strip 2 2 (p.coord b i v u) :=
  ⟨by rw [g.depth h]; exact lt_of_le_of_lt (g.m h) (by norm_num),
    lt_of_le_of_lt (g.time h) (by norm_num)⟩

theorem Z : (p.ride b i v).f.Z (p.coord b i v u) = x := by
  rw [← (h.safe i v).point (g.spot h).box, Ride.here,(g.spot h).pos]
  exact g.grid.pos

theorem halo : p.halo b i v x = 1 :=
  (g.Z h).symm ▸ (h.safe i v).halo_one h.coast (h.ok i v) (g.strip h)

end Inlet

namespace Live
variable {b w} (h : p.Live b w)
include h

/-! ## Access from a launch -/

section
open DSL
variable {v : K} {c : Coord K}

omit h [Observatory] [Desk] [Calendar] in
theorem pos (p : Ground) (b i v) (r : p.park.Pad c) :
    p.pos b i v c = (p.ride b i v).f.Z c :=
  (p.ride b i v).pos_pad _ r

variable (i v) (r : p.park.Strip 40 4 c)
include r

theorem spool : p.m b i v (p.pos b i v c) = p.park.M₀ c := by
  rw [pos p b i v (r.mono (by norm_num) (by norm_num))]
  exact (h.safe i v).spool_eq h.coast (h.ok i v) r

omit [Forecast] [Desk] [Calendar] [Observatory] h in
private theorem wide : p.park.Pad c := r.mono (by norm_num) (by norm_num)

omit [Observatory] in
theorem x_pos : p.J i ((p.ride b i v).f.pos c) = p.pos b i v c := by
  rw [pos p b i v (wide r)]
  exact (h.safe i v).point (wide r).box

omit [Observatory] in
theorem x_level : p.level (p.pos b i v c) = (p.ride b i v).f.pos c 2 := by
  rw [pos p b i v (wide r)]
  exact (h.safe i v).level_Z (wide r).box h.coast

theorem launch (top : p.park.M₀ c ≤ 1.02) (low : 0 ≤ p.level (p.pos b i v c)) :
    p.Inlet b i v (p.pos b i v c) ((p.ride b i v).f.pos c) := by
  rw [h.x_level i v r] at low
  have e : 0 ≤ p.d ((p.ride b i v).f.pos c) :=
    div_nonneg low (sq_nonneg _)
  have f := (h.safe i v).depth_law (wide r).box
  rw [Park.model] at f
  exact {
    grid := ⟨h.x_pos i v r,
      by ks p.park [e,f,h.bend i,top],
      by rw [Z_eq]; ks p.park [e,f,h.bend i,top,i.bound]⟩
    above := le_trans (by norm_num) e
    top := by rwa [h.spool i v r] }

end

theorem inlet {v} (hx : 0 < p.halo b i v x) (low : 0 ≤ p.level x)
    (top : p.m b i v x ≤ 1.02) :
    ∃ u, p.Inlet b i v x u := by
  obtain ⟨c,r,e⟩ := (h.safe i v).halo_support h.coast (h.ok i v) hx
  have f : p.park.Strip 40 4 c := r.mono (by norm_num) (by norm_num)
  obtain rfl := (pos p b i v (wide f)).trans e
  exact ⟨_, h.launch i v f ((h.spool i v f) ▸ top) low⟩

end Live

theorem Inlet.reach {b w v} (g : p.Inlet b i v x u) (h : p.Live b w) :
    p.pos b i v (p.coord b i v u) = x :=
  (Live.pos p b i v ((g.strip h).mono (by norm_num) (by norm_num))).trans (g.Z h)

/-! ## Values and strategy readout -/

end Ground

section

@[expose] def clip (x : K) := min 30 (max (-70) x)

theorem clip_range (x) : clip x ∈ Set.Icc (-70 : K) 30 :=
  ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩

theorem clip_le {x} (h : -70 < clip x) : clip x ≤ x :=
  (min_le_right ..).trans (max_le (lt_max_iff.mp ((lt_min_iff.mp h).2)
    |>.resolve_left (lt_irrefl _) |>.le) le_rfl)

theorem clip_ge {x} (h : clip x < 30) : x ≤ clip x := by
  unfold clip at *
  rw [min_eq_right ((min_lt_iff.mp h).resolve_left (lt_irrefl _)).le]
  exact le_max_right ..

theorem clip_lower {x y} (hx : y ≤ x) (hy : y ≤ 30) : y ≤ clip x :=
  le_min hy (le_max_of_le_right hx)

theorem clip_min {x y} (hy : 30 ≤ y) : clip (min x y) = clip x := by
  unfold clip
  rw [max_min_distrib_left, min_left_comm, min_eq_left (le_max_of_le_right hy),
      min_comm]

end

namespace Ground
variable [Request] [Design] [Block] [Forecast] (p : Ground) (b : Brochure) (i : Seat)

@[expose] section

def U (v x) := p.D b i v x / b.slip.dial.Δ - 50

/-- Effective score on the footprint. -/
def raw (k v x) :=
  min (p.U b i v x)
    (min (1e6 * (p.m b i v x - 0.003)) (1e4 * (p.ratio b k x - 0.46)))

end

theorem range (k v x) : p.value b i k v x ∈ Set.Icc (-70 : K) 30 :=
  clip_range _

variable {p b i} {k : Crop} {v : K} {x u : K4}

theorem ratio_ge {α} (ht : 0 < p.tide b k) :
    α ≤ p.ratio b k x ↔ α * p.tide b k ≤ p.level x :=
  le_div_iff₀ ht

variable [Desk] [Calendar] [Observatory]

namespace Live
variable {w} (h : p.Live b w)
include h

omit [Observatory] in
theorem U_ge {α} :
    α ≤ p.U b i v x ↔ (α+50) * b.slip.dial.Δ ≤ p.D b i v x :=
  le_sub_iff_add_le.trans (le_div_iff₀ h.Δ.1)

omit [Observatory] in
theorem U_gt {α} :
    α < p.U b i v x ↔ (α+50) * b.slip.dial.Δ < p.D b i v x :=
  lt_sub_iff_add_lt.trans (lt_div_iff₀ h.Δ.1)

theorem top (hx : -0.01 ≤ p.D b i v x) : p.m b i v x ≤ 1.02 := by
  unfold D at hx
  ksolve [hx,h.high i]

theorem formula (i k v x) :
    p.value b i k v x = clip (min (p.raw b i k v x)
      (1e3 * (p.halo b i v x - 0.5))) := by
  rw [raw,min_assoc,min_assoc,min_comm (1e4 * _)]
  rw [value,Piece.value,Piece.score]
  rw [Piece.U,h.height]
  rfl

theorem simple (g : p.Inlet b i v x u) (k) :
    p.value b i k v x = clip (p.raw b i k v x) := by
  rw [h.formula,g.halo h, clip_min (by norm_num)]

theorem upper (g : p.Inlet b i v x u)
    (hm : 0.0031 ≤ p.m b i v x) (ht : 0.47 ≤ p.ratio b k x) :
    p.value b i k v x = clip (p.U b i v x) := by
  rw [h.simple g,raw]
  exact clip_min (le_min (by ksolve [hm]) (by ksolve [ht]))

end Live

/-- Access ticket. Used for weaker signals than flags; in particular
the clearance can be negative. -/
structure Access (p : Ground) (b : Brochure) (i : Seat) (k : Crop) (v : K) (x : K4) :
    Prop where
  halo : 0 < p.halo b i v x
  tide : 0.37 ≤ p.ratio b k x
  low : 0.0003 ≤ p.m b i v x
  depth : -20 * b.slip.dial.Δ ≤ p.D b i v x

namespace Access
variable (a : p.Access b i k v x) {w} (h : p.Live b w)
include a h

omit [Observatory] in
theorem positive : 0 ≤ p.level x :=
  le_trans (mul_nonneg (by norm_num) (h.tide_pos k).le)
    ((ratio_ge (h.tide_pos k)).mp a.tide)

omit [Observatory] in
theorem D : -p.ε 649 ≤ p.D b i v x := by ks p.park [a.depth,h.Δ]

theorem top : p.m b i v x ≤ 1.02 :=
  h.top (le_trans (by ks p.park []) (a.D h))

theorem inlet : ∃ u, p.Inlet b i v x u :=
  h.inlet a.halo (a.positive h) (a.top h)

end Access

namespace Live
variable {w} (h : p.Live b w)
include h

theorem flag_D (a : (p.piece b i k v).Flag x) :
    42 * b.slip.dial.Δ ≤ p.D b i v x := (h.depth i k v x) ▸ a.upper

theorem flag (a : (p.piece b i k v).Flag x) : p.Access b i k v x :=
  ⟨zero_lt_one.trans_eq a.halo.symm,a.tide,a.low,by ksolve [h.flag_D a,h.Δ.1]⟩

section
variable (a : -70 < p.value b i k v x)
include a

theorem scored_raw :
    p.value b i k v x ≤ p.raw b i k v x ∧ 0 < p.halo b i v x := by
  rw [h.formula] at a ⊢
  obtain ⟨t,m⟩ := le_min_iff.mp (clip_le a)
  exact ⟨t, by ksolve [a,m]⟩

theorem scored_U : p.value b i k v x ≤ p.U b i v x :=
  (h.scored_raw a).1.trans (min_le_left ..)

theorem score_depth {r} (hy : r ≤ p.value b i k v x) :
    (r+50) * b.slip.dial.Δ ≤ p.D b i v x :=
  h.U_ge.mp (hy.trans (h.scored_U a))

theorem score_low : 0.00293 ≤ p.m b i v x ∧ 0.453 ≤ p.ratio b k x := by
  obtain ⟨_,f⟩ := le_min_iff.mp (h.scored_raw a).1
  obtain ⟨q,r⟩ := le_min_iff.mp f
  exact ⟨by ksolve [q,a], by ksolve [r,a]⟩

theorem access : p.Access b i k v x :=
  ⟨(h.scored_raw a).2,
    le_trans (by norm_num) (h.score_low a).2,
    le_trans (by norm_num) (h.score_low a).1,
    by convert h.score_depth a a.le using 2; norm_num⟩

end

theorem inlet_grid (g : p.Grid i x u) (fx : 0 ≤ p.level x)
    (t : -0.01 ≤ p.D b i v x) : p.Inlet b i v x u :=
  ⟨g, le_trans (by norm_num) (g.nonneg h.coast fx), h.top t⟩

theorem ingress (g : p.Grid i x u) (ht : 0.47 ≤ p.ratio b k x)
    (hm : 0.0031 ≤ p.m b i v x) (hd : 100 * b.slip.dial.Δ ≤ p.D b i v x) :
    p.value b i k v x = 30 := by
  have fx : 0 ≤ p.level x := le_trans (by ksolve [h.tide_pos k]) ((ratio_ge (h.tide_pos k)).mp ht)
  rw [h.upper (h.inlet_grid g fx (le_trans (by ksolve [h.Δ.1]) hd)) hm ht]
  exact le_antisymm (clip_range _).2
    (clip_lower (h.U_ge.mpr (le_trans (by ksolve [h.Δ.1]) hd)) le_rfl)

theorem tie_D (g : p.Grid i x u) {b' w'} (h' : p.Live b' w') (v v') :
    |p.D b i v x - p.D b' i v' x| ≤ p.ε 641 := by
  unfold D
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact h.tie g h' v v'

end Live

@[expose] def Solid (p : Ground) (b : Brochure) (i : Seat) (v : K) (x : K4) :=
  (p.piece b i .full v).Interior (p.ε 640) x

namespace Solid
variable (a : p.Solid b i v x) {w} (h : p.Live b w)
include a h

theorem depth : p.ε 640 ≤ p.D b i v x := (h.depth ..) ▸ a.upper

theorem inlet (fx : 0 ≤ p.level x) : ∃ u, p.Inlet b i v x u :=
  h.inlet (zero_lt_one.trans_eq a.halo.symm) fx (h.top (le_trans (by ks p.park []) (a.depth h)))

theorem value {b' w'} (h' : p.Live b' w') (ht : 0.47 ≤ p.ratio b' k x) (v') :
    p.value b' i k v' x = 30 := by
  obtain ⟨u,f⟩ := a.inlet h (le_trans (by ksolve [h'.tide_pos k]) ((ratio_ge (h'.tide_pos k)).mp ht))
  apply h'.ingress f.grid ht
  · ks p.park [show 0.004 ≤ p.m b i v x from a.low,h.tie f.grid h' v v']
  · ks p.park [a.depth h,h.tie_D f.grid h' v v',h'.Δ]

end Solid

/-- Durable interior. -/
structure Safe (p : Ground) (b : Brochure) (i : Seat) (v : K) (x u : K4) : Prop where
  grid : p.Grid i x u
  level : 0 ≤ p.level x
  low : 0.005 ≤ p.m b i v x
  clear : p.ε 639 ≤ p.D b i v x

theorem Safe.solid (a : p.Safe b i v x u) {w} (h : p.Live b w) {b' w'} (h' : p.Live b' w')
    (v') : p.Solid b' i v' x :=
  have d : p.ε 640 ≤ p.D b' i v' x := by ks p.park [a.clear,h.tie_D a.grid h' v v']
  have f := h'.inlet_grid a.grid a.level (le_trans (by ks p.park []) d)
  ⟨f.halo h',
    show 0.004 ≤ p.m b' i v' x by ks p.park [a.low,h.tie a.grid h' v v'],
    by rw [h'.depth]; exact d⟩

namespace Live
variable {w} (h : p.Live b w) (g : p.Grid i x u) (fx : 0 ≤ p.level x)
include h g fx

/-- Where one launch depth is too low for use, the other slots reach. -/
theorem other {j} (e : i.Same j) (sep : i ≠ j) (low : p.m b i v x ≤ 0.005) :
    0.05 ≤ p.m b j v x ∧ p.m b j v x ≤ 0.7 := by
  have dn := g.nonneg h.coast fx
  have md : p.d u ≤ 0.006 := by ks p.park [h.coarse g v,low]
  have zl : |p.z i u| ≤ 0.11 := by ks p.park [h.coarse g v,low,dn]
  have r : 0.39 ≤ |p.z j u| := by rw [p.same_z e]; ksolve [zl,e.sep sep]
  have t : |p.z j u| ≤ 1.11 := by rw [p.same_z e]; ksolve [zl,i.bound,j.bound]
  constructor
  · ks p.park [r,dn,h.coarse (g.same e) v]
  · ks p.park [t,md,h.coarse (g.same e) v]

theorem restore (clear : p.ε 639 ≤ p.D b i v x) :
    ∃ j, i.Same j ∧ p.Safe b j v x u := by
  rcases le_total 0.005 (p.m b i v x) with low|low
  · exact ⟨_,.refl _,g,fx,low,clear⟩
  · obtain ⟨j,e,k⟩ := i.another
    obtain ⟨s,t⟩ := h.other g fx e k low
    exact ⟨j,e,g.same e,fx,le_trans (by norm_num) s,by unfold D; ks p.park [h.high j,t]⟩

end Live

/-! ## Corners and shallow edges -/

/-- Which two slots meet at this corner. -/
@[expose] def Meets (i : Seat) (r : Bool) :=
  i.band = Band.mid ∨ i.band = edge r

section
variable (p : Ground)

@[expose] section

def dv (i : Seat) (r) (u) := p.d u - (p.tip i.gate r).1
def dz (i : Seat) (r) (u) := p.Z i u - (p.tip i.gate r).2

end

omit [Forecast] [Desk] [Calendar] [Observatory] in
theorem delta_z (i u r) :
    p.z i u - p.z i (p.target i.gate r) = p.dz i r u := by
  rw [z_eq,z,Targets.tip_z]
  exact sub_sub_sub_cancel_right ..

end

namespace Live

variable {w} (h : p.Live b w) {r : Bool}
include h

section
variable (close : |p.dz i r u| ≤ 0.01)
include close

theorem near_notch : |p.Z i u - notch r| ≤ 0.013 := by
  unfold dz at close
  ksolve [close,h.targets.z_tip i.gate r]

theorem near_meets (a : Meets i r) :
    0.237 ≤ |p.z i u| ∧ |p.z i u| ≤ 0.263 := by
  have t : |notch r - i.c| = 0.25 := by
    rcases a with e|e <;> rw [Seat.c,e] <;> cases r <;> norm_num [notch,Band.bar,edge]
  rw [z_eq]
  constructor <;> ksolve [t,h.near_notch close]

theorem meets (hz : |p.z i u| ≤ 0.7) : Meets i r := by
  have t : |notch r - i.c| ≤ 0.72 := by ksolve [hz,h.near_notch close,p.Z_eq i u]
  unfold Seat.c at t
  unfold Meets
  cases r <;> generalize i.band = j at t ⊢ <;>
    cases j <;> first | decide | norm_num [notch,Band.bar] at t

/-- Slot with favorable sign. -/
theorem front :
    ∃ j, i.Same j ∧ Meets j r ∧ p.z j u * p.dz i r u ≤ 0 := by
  have e (f) : p.z (i.withBand f) u = p.Z i u - f.bar := by rw [z_eq]; rfl
  have k := h.near_notch close
  rcases le_or_gt (notch r * p.dz i r u) 0 with m | m
  · refine ⟨_,i.with_same .mid,Or.inl rfl,?_⟩
    rw [e,Band.bar,sub_zero]
    cases r <;> simp [notch] at k m <;> ksolve [k,m]
  · refine ⟨_,i.with_same (edge r),Or.inr rfl,?_⟩
    rw [e]
    cases r <;> simp [notch] at k m <;> simp only [edge, Bool.false_eq_true, ↓reduceIte, Band.bar]
    all_goals ksolve [k,m]

variable (g : p.Grid i x u)
include g

omit close in
private theorem compare (a : Meets i r) (v) :
    |p.D b i v x + (p.dv i r u +
        (p.park.bend i * (p.z i u + p.z i (p.target i.gate r))) * p.dz i r u)| ≤
      p.ε 600 * (|p.dv i r u| + |p.dz i r u|) + p.ε 639 := by
  have s := (h.safe i v).toSails
  have l := h.targets.locked_ride i r a s

  have f := s.remote g.patch (h.targets.patch i r)
  have m :
      p.park.model i u - p.park.model i (p.target i.gate r) =
      p.dv i r u +
        (p.park.bend i * (p.z i u + p.z i (p.target i.gate r))) * p.dz i r u := by
    rw [← delta_z, Park.model,Park.model,dv,← Targets.tip_v]
    ring
  erw [delta_z] at f
  rw [D,h.read g, ← m, ← sub_add_sub_cancel (p.height i)
    ((p.ride b i v).level (p.target i.gate r)), add_assoc]
  refine (abs_add_le ..).trans ?_
  rw [abs_sub_comm (p.height i), ← neg_sub ((p.ride b i v).level u),
      neg_add_eq_sub, abs_sub_comm (_ - _) ]
  exact (add_le_add l f).trans (by rw [add_left_comm]; exact add_le_add le_rfl (by ks p.park []))

/-- Sharp tracking relative to the extrapolated static corner.
There is no growth from longitudinal/time offsets. -/
theorem track (a : Meets i r) (v) :
    |p.D b i v x + (p.dv i r u + p.z i u * p.dz i r u)| ≤
      0.001 * |p.dv i r u| + 0.01 * |p.dz i r u| + p.ε 639 := by
  let c := p.park.bend i * (p.z i u + p.z i (p.target i.gate r))
  have t : |c - p.z i u| ≤ 0.009 := by
    unfold c
    ksolve [close,h.near_meets close a,h.bend i,p.delta_z i u r]
  have m := h.compare g a v
  change |_ + (_ + c * _)| ≤ _ at m
  ks p.park [m,t]

theorem corner_lower (wind : ∀ j, i.Same j → p.D b j v x ≤ p.ε 638) :
    0.22*|p.dz i r u| - p.ε 637 ≤ p.dv i r u := by
  obtain ⟨j,e,a,f⟩ := h.front close
  have z : p.dz i r u = p.dz j r u := by rw [dz,dz,p.same_Z e,e.gate]
  have d : p.dv i r u = p.dv j r u := by rw [dv,dv,e.gate]
  rw [z] at close f ⊢
  rw [d]
  have t : p.z j u * p.dz j r u ≤ -0.237*|p.dz j r u| := by
    ksolve [f,(h.near_meets close a).1]
  ks p.park [t,h.track close (g.same e) a v,wind j e]

end

/-- Both penetration criteria really are interior, in fact
in a durable slot. -/
theorem penetration (a : Wet p.hall x) (v) : ∃ i u, p.Safe b i v x u := by
  obtain ⟨⟨gate,south,u⟩,pos,de,k⟩ := a
  let i : Seat := ⟨gate,south,.mid⟩
  change 0 ≤ p.d u at de
  suffices ∃ j, p.Grid j x u ∧ p.ε 639 ≤ p.D b j v x by
    obtain ⟨_,g,r⟩ := this
    have t : 0 ≤ p.level x := by rw [g.level h.coast]; exact mul_nonneg de (sq_nonneg _)
    obtain ⟨j,-,f⟩ := h.restore g t r
    exact ⟨_,_,f⟩
  rcases k with (⟨d,z⟩|⟨r,e,z,d⟩)
  · change p.d u ≤ _ at d
    change |p.Z i u| ≤ _ at z
    have g : p.Grid i x u := ⟨pos,by ksolve [d,de],by ksolve [z]⟩
    obtain ⟨c,q⟩ : ∃ c : Band, |p.Z i u - c.bar| ≤ 0.5 := by
      rcases le_total (p.Z i u) 0 with m | m
      · exact ⟨.left,by rw [Band.bar]; ksolve [z,m]⟩
      · exact ⟨.right,by rw [Band.bar]; ksolve [z,m]⟩
    have qz : |p.z (i.withBand c) u| ≤ 0.5 := by rw [z_eq]; exact q
    have f := g.same (i.with_same c)
    exact ⟨_,f,by unfold D; ks p.park [h.high (i.withBand c),d,h.coarse f v,qz]⟩
  · change gate = _ at e
    subst gate
    change p.d u ≤ (p.tip i.gate r).1 - p.ε 630 at d
    change |p.dz i r u| ≤ _ at z
    have g : p.Grid i x u :=
      ⟨pos,
        by ks p.park [d,de,h.targets.depth_tip i.gate r],
        by
          have k := h.near_notch z
          rw [notch] at k
          split at k <;> ksolve [k]⟩
    by_contra! t
    have l := h.corner_lower (v := v) z g
      (fun j e => (t j (g.same e)).le.trans (by ks p.park []))
    unfold dv at l
    ks p.park [d,l]

end Live

/-- The geometry when the slot faces a test (on an exposed edge). -/
structure Edge (p : Ground) (b : Brochure) (i : Seat) (v : K) (x u : K4) : Prop where
  grid : p.Grid i x u
  level : 0 ≤ p.level x
  at_slot : -p.ε 638 ≤ p.D b i v x
  wind : ∀ j, i.Same j → p.D b j v x ≤ p.ε 638

namespace Edge
variable (e : p.Edge b i v x u) {w} (h : p.Live b w)
include e

omit [Desk] [Calendar] [Observatory] in
theorem D : |p.D b i v x| ≤ p.ε 638 := abs_le.mpr ⟨e.at_slot,e.wind _ (.refl _)⟩

include h

theorem inlet : p.Inlet b i v x u :=
  h.inlet_grid e.grid e.level (le_trans (by ks p.park []) e.at_slot)

theorem here : p.Here i x u := (e.inlet h).here h

theorem z : |p.z i u| ≤ 1.44 := (e.inlet h).z h

theorem m : |p.m b i v x - 1| ≤ 0.003 := by
  have t := e.D
  unfold Ground.D at t
  ks p.park [h.high i,t]

theorem shape : |p.d u + 0.5 * p.z i u ^ 2 - 1| ≤ 0.006 := by
  ks p.park [e.m h,e.z h,h.coarse e.grid v]

theorem shallow (d : p.d u ≤ 0.1) :
    1.3 ≤ |p.z i u| ∧ 0.8 ≤ |p.Z i u| := by
  have t : 1.3 ≤ |p.z i u| := by ksolve [e.shape h,d]
  exact ⟨t,by rw [Z_eq]; ksolve [t,i.bound]⟩

section
variable {r : Bool} (close : |p.dz i r u| ≤ 0.01)
include close

theorem lower : 0.22*|p.dz i r u| - p.ε 637 ≤ p.dv i r u :=
  h.corner_lower close e.grid e.wind

theorem meets : Meets i r := by
  have d : 0.96 ≤ p.d u := by
    have f := e.lower h close
    unfold dv at f
    ks p.park [h.targets.depth_tip i.gate r,f]
  exact h.meets close (by ksolve [d,e.shape h])

theorem upper : p.dv i r u ≤ 0.28*|p.dz i r u| + p.ε 637 := by
  have a := e.meets h close
  have t : |p.z i u * p.dz i r u| ≤ 0.263 * |p.dz i r u| := by
    ksolve [h.near_meets close a]
  ks p.park [t,e.D,h.track close e.grid a v]

theorem side (t : p.ε 630 ≤ |p.dz i r u|) :
    0.237 ≤ |p.z i u| ∧ p.z i u * p.dz i r u < 0 :=
  have a := e.meets h close
  ⟨(h.near_meets close a).1, by ks p.park [t,e.lower h close,h.track close e.grid a v,e.D]⟩

end

/-- Two distinct exposed facets: each looks a different way. -/
theorem cross {j} (f : p.Edge b j v x u) (a : i.Same j) (sep : i ≠ j) :
    0.2 ≤ |p.z i u| ∧ |p.z i u + p.z j u| ≤ 0.05 := by
  have s : 0.5 ≤ |p.z j u - p.z i u| := by
    rw [p.same_z a,add_sub_cancel_left]
    exact a.sep sep
  have t : |(p.z j u - p.z i u)*(p.z i u + p.z j u)| ≤ 0.024 := by
    rw [add_comm, mul_comm, ← sq_sub_sq]
    ksolve [e.shape h,f.shape h]
  have k : |p.z i u + p.z j u| ≤ 0.05 := by ksolve [t,s]
  exact ⟨by ksolve [k,s],k⟩

omit [Desk] [Calendar] [Observatory] h in
theorem again {a} (g : p.Grid i x a) : p.Edge b i v x a :=
  ⟨g,e.level,e.at_slot,e.wind⟩

end Edge

omit [Forecast] [Desk] [Calendar] [Observatory] in
theorem Grid.through (g : p.Grid i x u) (k : p.park.Coastline)
    {a} (f : Rim.Patch p.hall x a) : a = i.site a.u ∧ p.Grid i x a.u := by
  let j : Seat := ⟨a.gate,a.south,i.band⟩
  have m : p.Grid j x a.u := ⟨f.1,f.2.1.trans (by norm_num),f.2.2.trans (by norm_num)⟩
  have e := (g.both k m).1
  rw [show i = j from Seat.ext e.gate e.south rfl]
  exact ⟨rfl,m⟩

end Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
