module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Ground.Board
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Navigation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.Sidewall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.OrthPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Inlet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Placement and symmetries

Positioning and symmetry facts for the cap footprints,
in the relay, its scores, and the interactions with
short chords (ADS rgeo, rattach).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section
open scoped KSolve

/-!
## Placement and yearly operation

Putting cap footprints on location; in particular, guaranteeing
that we don't have to handle upper queries with them.
-/

section
open Ultra ZoomCalc Geod Silo
open ZoomCalc.Cart (size)
open scoped Matrix Short

open Zinc Room

namespace Boundary
variable [Grain]

private theorem gp : Grain.p ≤ 0.001 := Grain.tiny.trans (by norm_num)

private theorem ge : Grain.ep ≤ 0.001 :=
  calc
    _ = _ := rfl
    Real.sqrt Grain.p * Grain.p ≤ 1 * 0.001 := mul_le_mul
      (Real.sqrt_le_one.mpr (gp.trans (by norm_num))) gp Grain.pos.le zero_le_one
    _ = _ := one_mul _

variable [Zoom]
theorem p_pos : 0 < Zinc.p := by simpa using K.real_strictMono Grain.pos
theorem p_le : Zinc.p ≤ 0.001 :=
  (K.real_strictMono.monotone gp).trans_eq (by norm_num [map_div₀,map_ofNat])
theorem ep_pos : 0 < ep := by simpa using K.real_strictMono Grain.ep_pos
theorem ep_le : ep ≤ 0.001 :=
  (K.real_strictMono.monotone ge).trans_eq (by norm_num [map_div₀,map_ofNat])

private theorem inland {x} (h : 2 ≤ Hall.radius x) (g : |x 3| ≤ 0.1) :
    0.68 < u x := by
  by_contra! t
  change (K.sqrt (1 - ((Hall.radius x)⁻¹ * x 3)^2)) / Zinc.p ≤ 0.68 at t
  rw [div_le_iff₀ p_pos] at t
  have f : |(Hall.radius x)⁻¹ * x 3| ≤ 0.1 := by ksolve [h,g]
  have r : 0.8 ≤ 1 - ((Hall.radius x)⁻¹ * x 3)^2 := by ksolve [f]
  set y := 1 - ((Hall.radius x)⁻¹ * x 3)^2
  have e := K.sqrt_nonneg y
  have s := K.sq_sqrt (le_trans (by norm_num) r)
  ksolve [r,t,p_le,e,s]

variable [Peaks]

theorem peak_le (x) : 0.116 ≤ peak x := by
  refine le_trans ?_ (le_max_right _ (K.real (0.116 + 0.46 * Grain.ep)))
  norm_num [map_div₀,map_ofNat]
  ksolve [show 0 < K.real Grain.ep from ep_pos]

theorem cut_le (x) : 0.1 ≤ cut x := by
  suffices ∀ w : K, 0 ≤ w → w ≤ 1 →
      0.1 ≤ (0.116 - 0.32 * ep) * (1-w) + (peak x - Zinc.p^30)*w from
    this _ (le_max_left ..) (max_le zero_le_one (min_le_left ..))
  intro w hw he
  have m : Zinc.p^30 ≤ 0.001 := le_trans
    (pow_le_of_le_one p_pos.le (p_le.trans (by norm_num)) (by decide)) p_le
  calc
    _ = 0.1*(1-w) + 0.1*w := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right (by ksolve [ep_le]) (sub_nonneg.mpr he))
      (mul_le_mul_of_nonneg_right (by ksolve [peak_le x,m]) hw)

end Boundary

variable [Request] [Design] [Forecast] [Block]

namespace Ground
section
variable [Zoom] [Desk] [Calendar] {p : Ground} {b : Brochure}

namespace Bearings
variable (h : p.Bearings b)
include h

theorem placed {i x u} (g : p.Grid i x u) : p.Location x :=
  g.pos ▸ h.location g.near

variable [GenericTheory]

theorem close (k : p.park.Coastline) {i y u} (g : p.Grid i y u)
    {x} (t : size (x-y) ≤ p.ε 650) : p.Location x := by
  obtain rfl := g.pos
  obtain ⟨a,rfl,m⟩ := k.onto _ g.sea (t.trans (by ks p.park []))
  refine h.location (a := i.site a) ⟨?_,?_⟩
  · change |a 2| ≤ p.ε 603
    have f : |a 2-u 2| ≤ _ := BigZ.size_vector_le_iff.mp m 2
    ks p.park [t,g.low,f]
  · change |p.Z i a| ≤ 100
    ks p.park [p.Z_lip i a u,g.lat,t,m]

variable [Grain] [Peaks]

theorem low (k : p.park.Coastline) {c q} (v : c.y.hall = p.hall) (d : Domain c q)
    {y} (n : y ∈ nudge p.hall q) {i u} (g : p.Grid i y.2 u) : q.high = false := by
  have l := h.placed g
  have localize {x} (k : p.Location x) : p.hall.R x ≤ 0.01 ∧ |x 3| ≤ 0.02 :=
    ⟨k.radius.2.trans (by norm_num), k.axial.trans (by norm_num)⟩
  have t : p.hall.R q.x.2 ≤ 0.01 ∧ |q.x.2 3| ≤ 0.02 := by
    rcases n with rfl | ⟨-,a⟩ | ⟨-,a,b⟩
    · exact localize l
    · exact localize (h.close k g (by rw [BigZ.size_sub_rev]; exact a))
    · have f : |y.2 3 - q.x.2 3| ≤ p.ε 255 := BigZ.size_vector_le_iff.mp a 2
      change |_-_| ≤ p.ε 255 at b
      exact ⟨by ks p.park [b,l.radius.2],by ks p.park [f,l.axial]⟩
  apply Bool.eq_false_iff.mpr
  intro e
  rcases d.high e with ⟨-,z⟩ | ⟨-,z⟩
  · rw [v] at z
    change cut _ - 2*p.ε 272 ≤ p.hall.R q.x.2 at z
    ks p.park [z,Boundary.cut_le q.x.2,t.1]
  · exact z.2.not_gt (Boundary.inland (by ksolve [z.1]) (t.2.trans (by norm_num)))

end Bearings
end

omit [Forecast] in
theorem Location.settled [Zoom] [Grain] [Peaks] {p : Ground} {x} (h : p.Location x)
    (X) : Settled p.hall X x where
  annulus := ⟨le_trans (by norm_num) h.radius.1,h.radius.2.trans (by norm_num)⟩
  off := h.off.trans (by norm_num)
  top _ := lt_of_lt_of_le (lt_of_le_of_lt h.radius.2 (by norm_num : (0.006:K) < 0.116))
    ((Boundary.peak_le x).trans (le_add_of_nonneg_right (p.park.pos _).le))
  bridge _ := lt_of_le_of_lt h.radius.2 (by norm_num)

/-! ## Standard deployments -/

variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Zoom] [Desk] [Calendar]

structure Tour (p : Ground) (b : Brochure) (w : ℝ) : Prop extends p.Live b w where
  route : p.Bearings b
  capital : Capital b.slip
  province : p.OK
  event : ∃ i, Event p.toProvince i b w

theorem tour [Cash] [Navigation] [Environment]
    {p : Ground} (hp : p.OK) {i b w} (e : Event p.toProvince i b w) :
    p.Tour b w :=
  ⟨live hp e, Navigation.bearings hp e,(Cash.audit hp (s := ⟨i,b,w⟩) e).capital,hp,_,e⟩

theorem Tour.venue {p : Ground} {b w} (h : p.Tour b w) : b.hall = p.hall :=
  let ⟨_,e⟩ := h.event
  e.hall

variable [Grain] [Peaks] [PiecerAll] [Iron]

/-- Collected hypotheses for a pair (or degenerate, one year). -/
structure Crew (p : Ground) (c : Coupon) (w : Bool → ℝ) : Prop extends p.Board c w where
  tour (d) : p.Tour (c.day d) (w d)

variable [Show] [Cast] [Fit]

theorem crew [Policy] [Cash] [Navigation] [Environment] [Observatory]
    {p : Ground} (hp : p.OK) {e : Ensemble} (h : e.OK p.toProvince) :
    p.Crew e.coupon (fun d => (e.day d).w) := by
  have event (d) : Event p.toProvince (e.day d).i (e.coupon.day d) (e.day d).w := by
    cases d <;> exact h.day _
  have start (k : e.pair) : Event p.toProvince 0 e.y.b e.y.w := by
    rw [← (h.pair k).1]; exact h.y
  have t d := tour hp (event d)
  have b := (t false).route
  exact {
    tour := t
    post := posted (fun d => ⟨_,_,event d⟩)
    day := fun d => (t d).toLive
    valid := Seat.valid
    radius := fun g => (b.placed g).radius
    settled := fun g => (b.placed g).settled _
    low := fun d n g => b.low (t false).coast (t false).venue d n g
    solo := fun k => congrArg Stagebill.b (h.solo (by simp [show e.pair = false from k])).symm
    turns := by
      intro k
      have z : Event p.toProvince 1 e.z.b e.z.w := by rw [← (h.pair k).2.1]; exact h.z
      have j := Navigation.passage hp (start k) z (h.pair k).2.2
      exact ⟨(t false).toLive,(t true).toLive,(t false).capital.tailored.toCut,
        Cash.move hp h k,j.jet⟩ }

end Ground

variable [Grain] [Peaks] [PiecerAll] [Iron] [Show] [Cast] [Fit] [Observatory]

theorem Ground.Board.locality [Zoom] [Desk] [Calendar] {p : Ground} {c w}
    (h : p.Board c w) : Local c .rim where
  due x t := by
    obtain ⟨i,rfl⟩ := exists_seat x t.valid
    rw [h.venue]
    exact (h.response t).location.2
  score := by
    intro _ d _ x v a
    obtain ⟨i,rfl⟩ := exists_seat x v
    rw [h.value] at a
    obtain ⟨_,g⟩ := ((h.day d).access (lt_of_lt_of_le (by norm_num) a)).tight (h.day d)
    rw [h.venue]
    exact (h.radius g.grid).2

variable [Aperture] [Vista] [Bell] [Rider] [Environment] [Navigation] [Cash] [Policy]

theorem ripple : Ripple where
  spray hp e := (Ground.crew (p := ground hp) hp e).spray

theorem side : RimSide where
  position := fun hp e => (Ground.crew (p := ground hp) hp e).locality

end

/-!
## Reflecting a shot

Slot symmetries move launch labels at most by a fixed translation,
independent of crop or position. Retracing shots with common-germ
metric in this manner gives local and global symmetries of the
valuations.
-/

section
open Ultra ZoomCalc Geod Silo
open ZoomCalc.Cart (size)
open scoped Matrix Short

variable [Zoom]

namespace Ground
open DSL Rotate

private theorem det (d : Iso) : d.m.det ≠ 0 := by
  intro z
  have f := congrArg Matrix.det d.orth
  rw [Matrix.det_mul,z,mul_zero,Matrix.det_one] at f
  exact zero_ne_one f

private theorem reversal (e) (x : K4) : turn (!e) x = Iso.rev.pos (turn e x) := by
  cases e
  · rw [Iso.pos_rev]; funext i; fin_cases i <;> rfl
  · have t : turn true x = Iso.rev.pos x := by
      rw [Iso.pos_rev]; funext i; fin_cases i <;> rfl
    rw [t, ← Iso.pos_trans,Iso.rev_trans_rev,Iso.pos_ident]; rfl

variable [Request] [Design] [Block]

structure Mirror (p : Ground) (i j : Seat) (d : Iso) (e : Launch K) : Prop where
  slot : j = {i with south := j.south}
  depth : e 2 = 0
  chart {x} : p.park.Sea x → p.J j (x + pack e 0) = d.pos (p.J i x)

@[expose] def slideBy (p : Ground) (i : Seat) (t z : K) : Launch K :=
  Fin.init (p.park.slideBy i.south t z)

namespace Mirror
variable {p : Ground} {i j : Seat} {d : Iso} {e : Launch K} (m : p.Mirror i j d e)

theorem ident (p : Ground) (i) : p.Mirror i i .ident 0 :=
  ⟨rfl,rfl,fun _ => by
    rw [show pack (0:Launch K) 0 = 0 from funext fun i => by fin_cases i <;> rfl,
      add_zero,Iso.pos_ident]⟩

theorem rev (p : Ground) (i : Seat) :
    p.Mirror i {i with south := !i.south} .rev 0 :=
  ⟨rfl,rfl,fun _ => by
    rw [show pack (0:Launch K) 0 = 0 from funext fun i => by fin_cases i <;> rfl,add_zero]
    exact reversal ..⟩

theorem az [Forecast] [Desk] [Calendar] {b} (h : p.Bearings b) (i : Seat) (t z) :
    p.Mirror i i (.az t z) (p.slideBy i t z) := by
  refine ⟨rfl,rfl,fun hx => ?_⟩
  rw [Iso.pos_az_eq, show pack (p.slideBy i t z) 0 = p.park.slideBy i.south t z from
    funext fun i => by fin_cases i <;> rfl]
  exact h.slide _ _ _ (le_trans hx (by ks p.park []))

include m

theorem symm : p.Mirror j i d.symm (-e) := by
  have k : (-e) 2 = 0 := by simp [m.depth]
  refine ⟨by rw [m.slot],k,?_⟩
  intro x hx
  have s : p.park.Sea (x + pack (-e) 0) := by
    change |x 2 + (-e) 2| ≤ _
    rw [k,add_zero]
    exact hx
  have t := m.chart s
  rw [show x + pack (-e) 0 + pack e 0 = x by rw [show pack (-e) 0 = -(pack e 0) from funext fun i => by
    fin_cases i <;> simp [pack, Fin.snoc],neg_add_cancel_right]] at t
  rw [t, Iso.pos_symm_pos]

theorem height : p.height j = p.height i := by rw [m.slot]; rfl

theorem depth_coord (a) : p.park.M₀ (a+(e,0)) = p.park.M₀ a := by
  simp [Park.M₀,m.depth]

theorem strip {b c a} (k : p.park.Strip b c a) : p.park.Strip b c (a+(e,0)) :=
  ⟨by rw [m.depth_coord]; exact k.1,
   by simpa [Park.σ] using k.2⟩

variable [Forecast] [Observatory]
variable {b b' : Brochure} {v v' : K}

theorem launch (c : p.park.Coastline) (ticket : b.slip = b'.slip) (v v') (l) :
    let r := (p.ride b i v).f.train
    let r' := (p.ride b' j v').f.train
    r'.q (l+e) = d.pos (r.q l) ∧ r'.lead (l+e) = d.m *ᵥ r.lead l ∧ r'.j (l+e) = r.j l := by
  rw [m.slot]
  let t := {i with south := j.south}
  refine c.launch_shift (m := ⟨d.m,d.a⟩) (r := p.ride b i v) (r' := p.ride b' t v')
    m.depth (fun x hx => m.chart (hx.trans (by ks p.park []))) ?_ _
  change b'.slip.dial.Δ^2 = b.slip.dial.Δ^2
  rw [ticket]

end Mirror

variable [Forecast]

@[expose] def LocalMatch (p : Ground) (i : Seat) (d : Iso)
    (b b' : Brochure) (v v' : K) (a : Coord K) : Prop :=
  ∀ s ∈ Set.uIcc 0 a.2, ∀ᶠ x in nhdsZ ((p.ride b i v).f.Z (a.1,s)),
    b.nom v x = d.mᵀ * b'.nom v' (d.pos x) * d.m

variable {p : Ground} {i j : Seat} {d : Iso} {e : Launch K}
variable {b b' : Brochure} {v v' : K} {a : Coord K}

theorem localMatch (g : NomMatch d Set.univ (b.nom v) (b'.nom v')) :
    p.LocalMatch i d b b' v v' a :=
  fun _ _ => .of_forall fun x => by
    rw [g (Set.mem_univ x), ← mul_assoc, ← mul_assoc, d.orth,one_mul,mul_assoc,d.orth,mul_one]

variable [Desk] [Calendar] [Observatory]

namespace Mirror
variable (m : p.Mirror i j d e) {w w'} (h : p.Live b w) (h' : p.Live b' w')
include m h

omit [Observatory] in
theorem level (v) (g : p.park.Pad a) :
    p.level (d.pos (p.pos b i v a)) = p.level (p.pos b i v a) := by
  let s := h.safe i v
  let u := (p.ride b i v).f.pos a
  have t : p.J i u = p.pos b i v a :=
    (s.point g.box).trans (Live.pos p b i v g).symm
  have k : p.park.Sea u := s.sea_at g.box
  have n : (u + pack e 0) 2 = u 2 := by change u 2 + e 2 = _; rw [m.depth,add_zero]
  have l : p.park.Sea (u + pack e 0) := by unfold Park.Sea; rw [n]; exact k
  rw [← t, ← m.chart k]
  exact (h.coast.sea _ l).level.trans (n.trans (h.coast.sea _ k).level.symm)

variable (ticket : b.slip = b'.slip)
include h' ticket

theorem pos (g : p.park.Pad a) (nom : p.LocalMatch i d b b' v v' a) :
    p.pos b' j v' (a+(e,0)) = d.pos (p.pos b i v a) := by
  let W := max (fare w) (fare w')
  let D : Motion := ⟨d.m,d.a⟩
  have f : D.Match W (p.ride b i v).f.train (p.ride b' j v').f.train a e :=
    { det := det d
      price := d.price_m.mono (neg_nonpos.mpr (h.fare_nonneg.trans (le_max_left ..)))
      launch := ⟨0, fun _ _ => m.launch h.coast ticket ..⟩
      metric := fun t ht => mem_nhdsZ.mp (nom _ (by
        rw [Set.mem_uIcc]
        rcases le_total 0 a.2 with s|s
        · exact .inl ⟨mul_nonneg s ht.1, mul_le_of_le_one_right s ht.2⟩
        · exact .inr ⟨by simpa using mul_le_mul_of_nonpos_left ht.2 s,
            mul_nonpos_of_nonpos_of_nonneg s ht.1⟩)) }
  obtain ⟨_,u⟩ := (h.safe i v).ready g.box (le_max_left _ (fare w'))
  obtain ⟨_,u'⟩ := (h'.safe j v').ready (m.strip g).box (le_max_right (fare w) _)
  rw [Live.pos _ _ _ _ (m.strip g), Live.pos _ _ _ _ g]
  exact congrArg Prod.fst (f.ride u u' _ mem_disc_self)

end Mirror

/-- Clean score from launch dose and tide ratio. -/
@[expose] def cleanValue (p : Ground) (b : Brochure) (i : Seat) (M t : K) :=
  clip (min ((p.height i - M) / b.slip.dial.Δ - 50)
    (min (1e6 * (M - 0.003)) (1e4 * (t - 0.46))))

theorem Live.clean {w} (h : p.Live b w) (g : p.park.Strip 2 2 a) (i k v) :
    p.value b i k v (p.pos b i v a) =
      p.cleanValue b i (p.park.M₀ a) (p.ratio b k (p.pos b i v a)) := by
  have t : p.halo b i v (p.pos b i v a) = 1 := by
    rw [Live.pos _ _ _ _ (g.mono (by norm_num) (by norm_num))]
    exact (h.safe i v).halo_one h.coast (h.ok i v) g
  rw [h.formula,t,clip_min (by norm_num),raw,U,D,
    h.spool i v (g.mono (by norm_num) (by norm_num))]
  rfl

omit [Block] [Desk] [Calendar] [Observatory] in
private theorem reverse (nom : NomMatch d Set.univ (b.nom v) (b'.nom v')) :
    NomMatch d.symm Set.univ (b'.nom v') (b.nom v) := by
  intro x _
  have t := nom (Set.mem_univ (d.symm.pos x))
  rw [d.pos_pos_symm] at t
  rw [t,d.m_symm,Matrix.transpose_transpose,← mul_assoc,← mul_assoc,d.orth,one_mul,
    mul_assoc,d.orth,mul_one]

namespace Mirror
variable (m : p.Mirror i j d e) {w w'} (h : p.Live b w) (h' : p.Live b' w')
variable (ticket : b.slip = b'.slip)
include m h h' ticket

theorem impression (g : p.park.Strip 2 2 a) (nom : p.LocalMatch i d b b' v v' a) :
    p.value b' j .full v' (d.pos (p.pos b i v a)) = p.value b i .full v (p.pos b i v a) := by
  have r : p.park.Pad a := g.mono (by norm_num) (by norm_num)
  have t := m.pos h h' ticket r nom
  have tide : p.tide b .full = p.tide b' .full := congrArg (·.dial.Hdiam) ticket
  rw [h.clean g,← t,h'.clean (m.strip g),t,m.depth_coord,ratio,ratio,m.level h _ r,tide,
    cleanValue,cleanValue,m.height,ticket]

private theorem one_side (nom : NomMatch d Set.univ (b.nom v) (b'.nom v')) (x) :
    p.value b i .full v x ≤ p.value b' j .full v' (d.pos x) := by
  rcases le_or_gt (p.value b i .full v x) (-70) with t | t
  · exact t.trans (p.range ..).1
  obtain ⟨u,f⟩ := (h.access t).tight h
  rw [← (f.inlet h).reach h,m.impression h h' ticket ((f.inlet h).strip h) (localMatch nom)]

theorem value (nom : NomMatch d Set.univ (b.nom v) (b'.nom v')) (x) :
    p.value b' j .full v' (d.pos x) = p.value b i .full v x := by
  have t := m.symm.one_side h' h ticket.symm (reverse nom) (d.pos x)
  rw [d.pos_symm_pos] at t
  exact le_antisymm t (m.one_side h h' ticket nom x)

end Mirror
end Ground

/-! ## Wallet key -/

open Wallet Rotate
variable [Request] [Design] [Forecast]

private theorem blank (b) : Visible b (fun _ => .blank) where
  eye _ _ := ⟨le_rfl,zero_le_one⟩
  retreat _ _ := one_pos
  lifts_eye := .const 0
  lifts_retreat := .const 1
  lifts_depth := .const 0
  lifts_normal := .const 0
  echo_eye _ _ := rfl
  echo_retreat _ _ := rfl
  echo_depth _ _ := rfl
  echo_normal _ _ := rfl

variable [Block] [Aperture] [Vista] [Bell] [Rider]

namespace Ground.Tour
variable [AlmanacTables] [Desk] [Calendar]
variable {p : Ground} {b w} (h : p.Tour b w)
include h

open Room

theorem ratio_ge {x} (e : 0.97 * b.hall.d ^ s 630 ≤ b.hall.level x) :
    0.47 ≤ p.ratio b .full x := by
  rw [h.venue] at e
  exact (Ground.ratio_ge (h.tide_pos .full)).mpr
    (le_trans (by ks p.park [h.tide_le .full])
      (show 0.97 * p.ε 630 ≤ p.level x from e))

theorem wideW : 2*b.slip.dialPrices.W ≤ b.slip.x * c 99 := by
  price [Budget.W_x h.capital.tailored.toCut,b.slip.pos]

theorem jacket [Observatory] {x y : Pin} (g : jacket b .rim x y) (i) :
    High 0 (p.value b i .full y.1 y.2 - p.value b i .full x.1 x.2) := by
  rcases g with g | ⟨v,t,e,f⟩
  · exact h.tiny_blur i (g.mono h.wideW)
  · refine h.stable_value i (price_prod_iff.mpr ⟨?_,
      t.mono (Budget.awl h.capital.tailored.toCut)⟩) (.inr ⟨h.ratio_ge e,h.ratio_ge f⟩)
    rw [Prod.fst_sub,v,sub_self]; exact .zero

variable [PiecerAll] [Show] [Cast] [Fit]

theorem silk_eq (i v) :
    silk .rim b i.slot v = (p.piece b i .full v).sleeve := by
  rw [Wallet.silk,cast_piece]
  dsimp only [recipe]
  obtain ⟨_,e⟩ := h.event
  rw [Seat.ofSlot_slot,annual_ground e]
  rfl

theorem panel (i : Seat) (v P) : (silk .rim b i.slot v).panel P = .blank := by rw [h.silk_eq]; rfl

theorem val (i v a) : (silk .rim b i.slot v).val a = p.value b i .full v := by rw [h.silk_eq]; rfl

variable [Observatory]

theorem cached {v i j d e} (m : p.Mirror j i d e)
    (nom : NomMatch d Set.univ (b.nom v) (b.nom v)) (x) :
    cached .rim b v x ((silk .rim b i.slot v).val false (d.pos x)) := by
  refine ⟨_,j.valid,?_⟩
  change (silk .rim b j.slot v).val false x = _
  rw [h.val,h.val,m.value h.toLive h.toLive rfl nom]

theorem well (i : Seat) : Well .rim b i.slot where
  panel _ := by simp_rw [h.panel]; exact blank b
  lifts _ := by simp_rw [h.val]; exact h.lifts ..
  link_panel g _ := by
    rw [h.panel,cast_piece]
    exact ⟨.const .zero,.const .one,.const .zero,.const .zero⟩
  link_val g _ := by
    rw [h.val,cast_piece]
    dsimp only [recipe]
    simp_rw [Seat.ofSlot_slot]
    exact h.link_value i .full g.nom
  minor _ _ _ _ := by rw [h.panel]; change (0:K) < _; norm_num
  pole t := by contradiction
  echo := by
    intro _ _ t k _ x
    rw [h.val,h.val,← Iso.pos_az_shift]
    refine (Mirror.az h.route i t 0).value h.toLive h.toLive rfl ?_ _
    intro x _
    rw [Iso.pos_az_shift,k.nom,Iso.m_az,Iso.azMat_zero,Matrix.transpose_one,one_mul,mul_one]
  rot _ k v z x := by
    rw [← Iso.pos_az_rot]
    refine h.cached (Mirror.az h.route i 0 z) ?_ _
    intro x _
    rw [Iso.pos_az_rot,Iso.m_az,Iso.azMat_eq_rotM]
    exact (k.toric ..).axial _
  rev _ k v x := by
    have m := (Mirror.rev p i).symm
    rw [Iso.symm_rev] at m
    rw [← Iso.pos_rev]
    refine h.cached m ?_ _
    intro x _
    rw [Iso.pos_rev, ← Iso.m_symm,Iso.symm_rev,Iso.m_rev]
    exact k.rev ..
  width g _ := by
    rw [h.val,h.val]
    exact high_max (high_self _) (high_min (high_self _) (h.jacket g i))

end Ground.Tour

omit [Zoom] in
theorem key [Environment] [Navigation] [Cash] [PiecerAll] [Show] [Cast] [Fit] [Observatory] :
    RimKey where
  well := by
    intro _ _ _ _ p s hp e n hn
    rw [cast_piece] at hn
    rw [← Seat.slot_ofSlot hn]
    exact (Ground.tour (p := ground hp) hp e).well _

end

/-!
## The cap footprints within a harbor

Fitting into a door with lots of room at all needed dials;
stability even for a whole year of blur.
-/

section
open Ultra ZoomCalc Geod Silo
open ZoomCalc.Cart (size)
open scoped Matrix Short

variable [Zoom]

open D.Geo

theorem at_least_of_high {x y : K} (h : High 0 (y-x)) {a} (e : AtLeast x a) : AtLeast y a := by
  apply e.trans
  intro r hr
  have t := h.abs_lt (ExactPrice.real hr.ne').low
  have g : 0 < K.real r := by simpa using K.real_strictMono hr
  ksolve [t,g]

variable [Request] [Design] [Forecast] [Block] [Desk] [Calendar]

theorem Budget.sea {y : Slip} (h : y.Patterns Calendar.dw) :
    Calendar.dw * s 650 < y.dialPrices.Δ := by
  rcases h.d_cases with a|⟨-,k,f⟩
  · rw [a.1,zero_mul]
    exact y.room_pos
  have t := h.x_base
  rw [Δ_price,f]
  rw [k] at t
  eprice [t,y.pos,Calendar.dw_nonneg]

namespace Ground
open Zinc Gulf

variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables]
variable {p : Ground} {b : Brochure} {x : K4}

namespace Tour
variable {w} (h : p.Tour b w)
include h

theorem radius (l : p.Location x) : 3 ≤ Hall.radius x := by
  have hp := (p.park.pos _).trans_le h.route.s
  have f := l.radius.1
  rw [Hall.R,le_div_iff₀ hp] at f
  ksolve [f,hp]

theorem sequence : b.slip.Sequence :=
  ⟨h.capital.tailored.page,h.capital.tailored.old_pos,h.capital.tailored.rate⟩

theorem admits (l : p.Location x) {y : Slip} (f : y.Patterns Calendar.dw)
    {t} (ht : t ≤ 1e9) : y.dial.Admit p.hall.ann t x := by
  obtain ⟨q,g,r,i,j⟩ := l.chart
  refine ⟨_,g,r,.inr ⟨i,0,?_,?_⟩⟩
  · rw [T.Glide.Turn,zero_div]; exact IntK.zero
  intro r hr
  rw [add_zero, ← mul_sub,abs_mul]
  have k := h.route.door
  have a : 0 < p.hall.ann.a :=
    pos_of_mul_pos_left ((p.park.pos _).trans_le k) (by ksolve [j])
  have d := y.dial_Δ_pos
  have m := (y.dial_Δ.price.high (Budget.sea f)).abs_lt (h.stamp 650).low
  rw [abs_of_pos d,abs_of_pos (p.park.pos _)] at m
  rw [abs_of_pos a]
  refine (mul_le_mul_of_nonneg_left j a.le).trans ?_
  unfold D.Dial.edge
  have r' : 0 < K.real r := by simpa using K.real_strictMono hr
  rw [← mul_div_assoc]
  ks p.park [k,m,d,ht,r']

theorem admit (l : p.Location x) {t} (ht : t ≤ 1e9) :
    b.slip.dial.Admit p.hall.ann t x := h.admits l h.capital.patterns ht

theorem floor (l : p.Location x) : p.hall.floor x ≤ 0 := by
  have t := l.radius
  unfold Hall.R at t
  have v : 0 < p.hall.s := (p.park.pos _).trans_le h.route.s
  exact max_le (by ksolve [t.1,t.2,v,h.province.conditions.s_le_one]) (l.off.trans (by norm_num))

theorem short : b.slip.dial.lipDiam < b.slip.dial.Hdiam :=
  h.sequence.lip_lt_L.trans (b.slip.L_lt_O.trans
    (h.sequence.O_lt_W.trans_le b.slip.W_le_H))

variable [Forecast.Ready] [Observatory]

theorem sites {i v} (a : p.Access b i .full v x) {j} (t : 0 ≤ j) :
    Sites b 3 x (Calendar.slip j).dial := by
  obtain ⟨_,g⟩ := a.tight h.toLive
  have l := h.route.placed g.grid
  have d : 0.37 * b.slip.dial.Hdiam ≤ b.hall.level x := by
    rw [h.venue]
    exact (Ground.ratio_ge (h.tide_pos _)).mp a.tide
  have := h.province.compact
  exact {
    lower := by ksolve [show 20*b.slip.dial.a < _ from h.short,d,b.slip.dial_a_pos]
    floor := by rw [h.venue]; exact h.floor l
    deep := fun _ => by ksolve [d,h.Hdiam.1]
    pocket := fun _ => by
      rw [h.venue]
      exact h.admits l (Calendar.patterns h.province.main (Calendar.run t)) le_rfl
    high := fun k => False.elim (by omega) }

end Tour

variable [Grain] [Peaks] [PiecerAll] [Zinc.Iron]
variable {c : Coupon} {w : Bool → ℝ}
namespace Crew
variable (C : p.Crew c w)
include C

theorem allowance (h : c.pair) (d) :
    2*(c.day d).slip.dialPrices.W ≤ c.y.slip.x * Design.c 100 := by
  cases d
  · have g : 2*c.y.slip.dialPrices.W ≤ c.y.slip.x * Design.c 99 := (C.tour false).wideW
    exact g.trans (by price [c.y.slip.pos])
  · have g := (C.turns h).move.interlace
    change 2*c.z.slip.dialPrices.W ≤ _
    rw [Budget.W_after g.age_ne_zero,g.old]
    price [c.y.slip.pos]

variable [Observatory]

open Room

theorem layout {x : Pin} {i : Seat} {d}
    (l : (Iron.get c i.token).flag d x ∨ -60 ≤ Zinc.value c i.token d false x) :
    p.Access (c.day d) i .full x.1 x.2 := by
  rcases l with f|g
  · exact (C.day d).flag ((C.flag ..).mp f)
  rw [C.value] at g
  exact (C.day d).access (lt_of_lt_of_le (by norm_num) g)

theorem inland {x : Pin} {i : Seat} {d}
    (l : (Iron.get c i.token).flag d x ∨ -60 ≤ Zinc.value c i.token d false x) :
    0.67 < u x.2 ∧ c.y.hall.R x.2 < peak x.2 - c.y.hall.d ^ s 262 := by
  obtain ⟨_,g⟩ := (C.layout l).tight (C.day d)
  have k := (C.tour d).route.placed g.grid
  rw [C.venue]
  refine ⟨lt_trans (by norm_num) (Boundary.inland
    (le_trans (by norm_num) ((C.tour d).radius k)) (k.axial.trans (by norm_num))), ?_⟩
  change _ < _ - p.ε 262
  ks p.park [k.radius.2, Boundary.peak_le x.2]

theorem dock [Forecast.Ready] (d) (i : Seat) : Dock c d i.token where
  layout l _ t := (C.tour d).sites (C.layout (Or.imp_right
    (le_trans (by norm_num : (-60:K) ≤ -11)) l)) (by omega)
  blur h g _ _ _ := by
    rw [C.value,C.value]
    exact at_least_of_high ((C.day d).tiny_blur i
      ((mem_disc.mp g).price.mono (C.allowance h d)))

theorem edge (i : Seat) {x x' : K4} (e : c.y.hall.level x ∈ shoulder c.y)
    (f : c.y.hall.level x' ∈ shoulder c.y) (t : Price (2*c.y.slip.dialPrices.Δ) (x'-x))
    {v a} :
    AtLeast (Zinc.value c i.token false false (v,x)) a →
    AtLeast (Zinc.value c i.token false false (v,x')) a := by
  have h : p.Tour c.y _ := C.tour false
  have d {x} (g : c.y.hall.level x ∈ shoulder c.y) : 0.47 ≤ p.ratio c.y .full x := by
    refine le_trans (by norm_num : (0.47:K) ≤ 0.99) ?_
    rw [C.venue] at g
    exact (ratio_ge (h.tide_pos _)).mpr g.1
  rw [C.value,C.value]
  exact at_least_of_high (h.stable_value (x := (v,x)) (y := (v,x')) i
    (price_prod_iff.mpr ⟨by rw [Prod.fst_sub,sub_self]; exact .zero,t⟩) (.inr ⟨d e,d f⟩))

end Crew
end Ground

omit [Zoom] [Desk] [Calendar]

variable [Aperture] [Vista] [Bell] [Rider] [Grain] [Peaks] [PiecerAll] [Zinc.Iron]
variable [Show] [Cast] [Fit] [Environment] [Navigation] [Cash] [Policy] [Observatory]

theorem hail : Wallet.RimHail where
  hail := by
    intro _ _ _ _ p e hp h X r v
    obtain ⟨i,rfl⟩ := exists_seat r v
    have C := Ground.crew (p := ground hp) hp h
    exact ⟨fun _ ⟨_,g⟩ => (C.inland g).1, fun _ ⟨_,g⟩ => (C.inland g).2⟩

theorem port [Forecast.Ready] : Gulf.RimPort where
  docks := by
    intro _ _ _ _ p e hp h d X v r
    obtain ⟨i,rfl⟩ := exists_seat r v
    exact (Ground.crew (p := ground hp) hp h).dock d i

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Rim.ripple
  SmoothBranching.ADS.Ext.Relay.Rim.side
  SmoothBranching.ADS.Ext.Relay.Rim.key
  SmoothBranching.ADS.Ext.Relay.Rim.port
  SmoothBranching.ADS.Ext.Relay.Rim.hail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
