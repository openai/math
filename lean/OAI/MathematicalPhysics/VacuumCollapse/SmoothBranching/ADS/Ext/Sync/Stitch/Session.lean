module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Venue.OK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BDictMintLicense

/-!
# Schedule and fees

* Numeric widths and prices for use of the physical dictionary (Dict.Mint)
  within activation.
* The wing as a `Stage` over a workspace, using the given activation data.
* The admissibility predicate `P` for the shop, with its meaning of extension
  from the working area.
* Passing fields into this sleeve (`Good.record`) and out of it
  (`bond_good`, `bond_lin`).
* Entering a physical dye; interpreting the reply (assuming suitable brokerage).
  `Result.physical` averages the fit conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter ZoomCalc Credit Pass Rotate DSL Ribbon Stave Wing Dict.Mint
open scoped Matrix
set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Forecast] [Zoom]

variable [Pen.Press]

/-- Data for a Stitch request on one wing. -/
structure Session where
  r : Tray
  e : Venue
  i : Fin e.y.steps
  d : ℝ
  w : e.Wings
  F : Spool
  ok : e.OK
  tr : r.OK e
  floor : 52 * e.y.p e.j ≤ d
  spool : Spool.Works r e w F

  built (v) : (e.snap w.1 v).Built (e.y.key w.1) (e.gear w.1)
  latch {v v' t z} : e.group.Jump v v' t z →
    LatchLaw (e.gear w.1) (e.wing w v) (e.wing w v') (.az t z)
  rich (v) : Wing.Rich (e.gear w.1) (e.nom v) (e.wing w v)
  varies : Wing.Varies (e.gear w.1) (fun v : Unit → K => e.nom (v ())) (fun v => e.wing w (v ()))

namespace Session

def build [Pass.Theory] [Stave.Theory]
    {r : Tray} {e : Venue} (i : Fin e.y.steps) {d : ℝ} {w : e.Wings} {F : Spool}
    (tr : r.OK e) (ok : e.OK) (floor : 52 * e.y.p e.j ≤ d)
    (spool : F.Works r e w) : Session where
  r := r
  e := e
  i := i
  d := d
  w := w
  F := F
  ok := ok
  tr := tr
  floor := floor
  spool := spool
  built := ok.snap_built w
  latch j := Pass.Theory.latch ok w j
  rich v := ((ok.active w).quality.rich (fun _ => v)).pen _
  varies := (ok.active w).quality.varies _

variable (s : Session)

abbrev y := s.e.y

abbrev j := s.e.j

abbrev cell : Year.Cell := s.w.1

abbrev side : Bool := s.w.2

abbrev leaf := s.e.leaf

abbrev gear := s.e.gear s.cell

abbrev f := s.e.wing s.w

abbrev key := s.y.key s.cell

abbrev snap := s.e.snap s.cell

abbrev mill := s.e.mill s.cell

abbrev drum := s.e.drum s.cell

abbrev staff := Dict.Mint.staff s.y

abbrev pitch := s.gear.pitch

lemma rank : s.cell.rank = s.j := (Parcel.mem_active.mp s.w.1.property).2

lemma good : s.leaf.Good s.y := (s.ok.active s.w).leaflet

def stage : Stage where
  r := s.gear
  side := s.side
  f := s.f
  nom := s.e.nom
  rich := s.rich
  quality := (s.ok.active s.w).quality.wing s.side
  varies := s.varies

/-! ## Widths -/

abbrev erosion : ℝ := s.y.x / s.y.menu.v 244.73

abbrev base := radial s.y s.j s.i.val

abbrev radius (n : ℕ) := s.base + 0.54*s.y.step + n*s.erosion

abbrev slot (n : ℕ) := s.y.uThin + n*s.erosion

def lease (n : ℕ) : Lease :=
  ⟨s.slot n, s.radius n, s.i.val+1, fun _ => ∅⟩

def warm : Lease :=
  ⟨s.y.x / s.y.menu.v 244.65, s.base + 0.75*s.y.step, s.i.val+1, fun _ => ∅⟩

def issue : Lease :=
  ⟨s.y.uRich, radial s.y s.j (s.i.val+1), s.i.val+1, fun _ => ∅⟩

variable {n m : ℕ}

lemma erosion_pos : 0 < s.erosion := by yearprice []

lemma radius_mono (h : n ≤ m) : s.radius n ≤ s.radius m :=
  add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) s.erosion_pos.le) _

lemma slot_mono (h : n ≤ m) : s.slot n ≤ s.slot m :=
  add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) s.erosion_pos.le) _

lemma warm_issue : s.warm.Widens s.issue := by
  refine ⟨?_, ?_, le_rfl, fun _ => subset_rfl⟩
  · dsimp only [warm, issue]; yearprice []
  · simp only [warm, issue, base, radial, Nat.cast_add, Nat.cast_one]; yearprice []

lemma lease_warm (hn : n ≤ c 180) : (s.lease n).Widens s.warm := by
  refine ⟨(s.slot_mono hn).trans ?_, (s.radius_mono hn).trans ?_, le_rfl, fun _ => subset_rfl⟩
  all_goals dsimp only [warm]; yearprice []

lemma radius_min : s.base + 0.53*s.y.step ≤ s.radius n :=
  le_trans (by yearprice []) (s.radius_mono (Nat.zero_le n))

lemma slot_min : s.y.uThin ≤ s.slot n := by
  simpa [slot] using s.slot_mono (Nat.zero_le n)

lemma aim_radius : s.y.aim s.j 150000 ≤ s.radius n :=
  le_trans (by unfold base radial; yearprice [show (0:ℝ) ≤ s.i.val from Nat.cast_nonneg _]) s.radius_min

lemma issue_cap : s.issue.S ≤ s.y.aim s.j 150001 := by
  have i : ((s.i.val+1 : ℕ) : ℝ) ≤ s.y.steps := Nat.cast_le.mpr s.i.isLt
  dsimp only [issue]
  unfold radial
  yearprice [i]

lemma warm_good : s.warm.Good s.y s.j where
  u_lo := s.slot_min.trans (s.lease_warm (Nat.zero_le _)).u
  u_hi := s.warm_issue.u
  S_lo := s.aim_radius.trans (s.lease_warm (Nat.zero_le _)).S
  S_hi := s.warm_issue.S.trans s.issue_cap
  h := s.i.isLt
  open_compl _ _ _ := ⟨0, fun _ _ => id⟩

lemma lease_good (hn : n ≤ c 180) : (s.lease n).Good s.y s.j where
  u_lo := s.slot_min
  u_hi := (s.lease_warm hn).u.trans s.warm_good.u_hi
  S_lo := s.aim_radius
  S_hi := (s.lease_warm hn).S.trans s.warm_good.S_hi
  h := s.i.isLt
  open_compl _ _ _ := ⟨0, fun _ _ => id⟩

lemma gap : s.y.aim s.j 150001 < s.y.pen s.cell 0 :=
  s.y.page_lt (by rw [← s.rank]; exact Year.aim_lt_pen _) _ _

variable {R u : ℝ}

structure Scope (R u : ℝ) : Prop where
  u_lo : s.y.uThin ≤ u
  u_hi : u ≤ s.y.uRich
  S_lo : s.y.aim s.j 150000 ≤ R
  S_hi : R ≤ s.y.aim s.j 150001

lemma scope {l : Lease} (h : l.Good s.y s.j) : s.Scope l.S l.u :=
  ⟨h.u_lo, h.u_hi, h.S_lo, h.S_hi⟩

lemma lease_scope (hn : n ≤ c 180) : s.Scope (s.radius n) (s.slot n) :=
  s.scope (s.lease_good hn)

namespace Scope
variable {s : Session} (h : s.Scope R u)
include h

lemma rates : s.stage.Rates R u where
  big := le_trans (by change 200*s.y.charge ≤ _; yearprice []) h.S_lo
  small := (mul_le_mul_of_nonneg_left (h.S_hi.trans s.gap.le) (by norm_num)).trans (by
    change _ ≤ s.y.pen s.cell 20000; yearprice [])
  u_le := h.u_hi.trans (by yearprice [h.S_lo])
  offset := le_trans (by change s.y.η ≤ _; yearprice []) h.u_lo

lemma pen : 2*R ≤ s.y.pen s.cell 2 :=
  (mul_le_mul_of_nonneg_left (h.S_hi.trans s.gap.le) (by norm_num)).trans (by yearprice [])

lemma bed : s.stage.Bed R :=
  ⟨s.ok.nom.healthy, (s.ok.nom.mono (le_trans (by yearprice []) h.S_lo)).width⟩

end Scope

/-! ## Sleeve and admissibility -/

open SlotAperture

abbrev ViewK := View K

abbrev WorldK := World K

def pose (a : Ray K) (t : K) : Pos := (a.i, a.z, a.l, t)

def ray (p : Pos) : Ray K := ⟨p.1, p.2.1, p.2.2.1⟩

def wrap {A} (f : View K A) (p : Pos) := f (ray p) p.2.2.2

def unwrap {A} (f : Pos → A) (a : Ray K) (t : K) := f (pose a t)

def castWorld (F : Site → KM) : World K := fun v t x => F (v, t, x)

abbrev glow (p : Pos) : K := s.F p.1 p.2.1 p.2.2.1

abbrev canvas (p : Pos) := s.stage.canvas p

abbrev shade (p : Pos) := ShadeLE 0.3 (s.glow p)

abbrev zone (c : K) (p : Pos) := s.shade p ∧ ShadeLE c (s.canvas p)

abbrev V := s.zone 0.17

abbrev porch := s.zone 0.155

abbrev waste (p : Pos) := s.r.waste (p.1, actual s.f p)

def sleeve : Sleeve s.staff K where
  gear _ := s.gear
  snap := s.snap
  e _ := s.side
  shade a := s.shade (pose a 0)
  gloss _ _ := 1
  waste := unwrap s.waste

structure Fabric (R u : ℝ) (F : Pos → KC) : Prop where
  woven : Woven s.f R u F
  tile {v z z' : K} {a : Coord K} : s.stage.Tile z z' → F (v, z, a) = F (v, z', a)
  latch : Latched s.e.group s.f F
  support {p} : F p ≠ 0 → s.porch p

def Extends (f : ViewK) (F : Pos → KC) : Prop := ∀ p, s.V p → F p = wrap f p

abbrev Cloth (n) := s.Fabric (s.radius n) (s.slot n)

def P (n : ℕ) (f : ViewK) := ∃ F, s.Cloth n F ∧ s.Extends f F

open Classical in
def shutter {A} [Zero A] (F : Pos → A) (p : Pos) : A :=
  if s.V p then F p else 0

def dim {A} [Zero A] (f : View K A) : Pos → A :=
  s.shutter (wrap f)

abbrev boost := s.mill.α

def bond (M : View K KM) := s.stage.bond s.boost (s.dim M)

def task : Bool → Task
  | true => .iso
  | false => .vac

def addr (k : Bool) : Addr s.y := ⟨s.i, s.side, task k⟩

abbrev fare (k) := s.y.fare s.j false k

abbrev q := s.d - s.y.x*c 163

abbrev gain := s.y.x*c 172

abbrev cash := s.q + s.gain

abbrev rate (k : Bool) := (if k then 2 else 24) * s.fare k

abbrev floors (k) := s.q - toll s.y - s.rate k

/-- Rule assigning to paint the effect of the (single-sign) purchase,
as an Euler site field still depending on the tile shift. -/
abbrev Buyer := Bool → Paint s.y K → Site → KM

def shop (buy : s.Buyer) : Shop s.y K where
  toSleeve := s.sleeve
  cell := s.cell
  Λ := s.e.Λ
  venue := s.stage.g
  drum _ := s.drum
  useIso := true
  batch k := (s.addr k).batch.2
  p := s.fare
  q := s.q
  gain := s.gain
  P := s.P
  bond M := castWorld (s.bond M)
  buy k f := castWorld (buy k f)

/-! ## Charges of a shop -/

lemma ticket (b : s.Buyer) (k) : (s.shop b).ticket k = (s.addr k).batch := by
  cases k <;> rfl

lemma notMuted (b : s.Buyer) (k) : Pen.muted ((s.shop b).ticket k) = false := by
  cases k
  · exact (s.addr false).not_muted
  · exact (s.addr true).not_muted

lemma wages (b : s.Buyer) : (s.shop b).Wages := by
  refine Shop.wages_leaflet s.good (fun _ => rfl) (fun k _ => ?_)
  unfold Year.batchFare
  rw [s.notMuted]
  change s.fare k = s.y.fare s.cell.rank false _
  rw [s.rank]
  cases k <;> rfl

lemma licensed (b : s.Buyer) : (s.shop b).Licensed :=
  Shop.licensed_leaflet s.good s.built (fun _ => rfl) (fun _ => rfl) s.ok.lambda.ofK

lemma boost_ne : s.boost ≠ 0 := (s.built 0).fine.dials.α.1.low.ne_zero

lemma floor_gain : s.y.x * c 155 ≤ s.gain := by yearprice []

lemma gain_le : s.gain ≤ s.y.x * c 178 := by yearprice []

lemma target : s.d + 2*s.y.x ≤ s.cash := by yearprice []

lemma soft : s.d - s.y.x*c 164 ≤ s.q - 2*toll s.y := by
  unfold toll; yearprice []

lemma hard (k) : s.d - s.rate k - s.y.x*c 164 ≤ s.floors k := by
  unfold floors toll
  generalize s.rate k = r
  yearprice []

lemma reward_soft : softWage s.y s.d ≤ s.d - s.y.x*c 164 := by
  unfold softWage
  yearprice []

lemma reward (k) : wage s.y s.j s.d (task k) ≤ s.floors k := by
  apply le_trans _ (s.hard k)
  have p : s.y.x*c 164 ≤ s.y.x*c 166 := by yearprice []
  cases k <;> exact sub_le_sub_left p _

/-! ## Workspace -/

/-- A few geometry properties of the sleeve; here we use the small-wing
safety region via glow, and the null space workspace via waste. -/
structure Ports : Prop where
  lights {p} : s.shade p →
    p.2.1 ∈ s.gear.band 0.45 0.55 ∧ 0.92 ≤ (s.f p.1).shine p.2.2.1
  deck {v a a'} (z) : (s.f v).Mate a a' → s.glow (v, z, a) = s.glow (v, z, a')
  tile {v z z'} (a) : s.stage.Tile z z' → s.glow (v, z, a) = s.glow (v, z', a)
  high {R u : ℝ} : s.Scope R u → ∀ {p q : Pos},
    High (R/2) (q.1-p.1) → High u (q.2.1-p.2.1) → High (R/2) (q.2.2-p.2.2) →
    High 0 (s.glow q - s.glow p)
  safe {p} : s.V p → (p.1, actual s.f p) ∈ s.r.safe
  bare {p} : s.V p → Price (s.y.x*c 180) (Raw.E s.e.Λ (s.stage.g p.1) (actual s.f p))
  brim {p} : s.V p → s.waste p ≤ 0.1 → 0.9 ≤ s.canvas p
  waste p : s.waste p ∈ Icc 0 1
  width {R u : ℝ} : s.Scope R u → UniformZ R s.r.waste
  turns {v v' t z} : s.e.group.Jump v v' t z → ∀ x, s.r.waste (v', (Iso.az t z).pos x) = s.r.waste (v, x)

lemma ports [ArcTheory] : s.Ports := by
  have L {p} (h : s.shade p) : 0.01 ≤ s.glow p := (h.gt (.milli (by norm_num))).le
  have xy {R u} (k : s.Scope R u) : 1e9*s.e.y.B0 ≤ R/2 :=
    le_trans (b := s.y.aim s.j 1)
      (by rw [mul_comm]
          exact le_trans (mul_le_mul (s.y.width_bounds (Year.aimPage s.j) 0).1
            (by yearprice []) (by norm_num) (by yearprice [])) (s.y.width_gap _ 0 1))
      (by yearprice [k.S_lo])
  have A {p} (h : s.V p) := s.spool.aperture (v := p.1) (z := p.2.1) (a := p.2.2)
    (h.1.gt (.milli (by norm_num))).le (h.2.gt (.milli (by norm_num))).le
  refine {
    lights := fun h => s.spool.lights (L h)
    deck := fun z g => s.spool.mate g z
    tile := fun _ t => t.elim (s.spool.periodic _ _) (fun f => s.spool.untiled f ..)
    high := ?_
    safe := fun h => (s.spool.safe (L h.1) (h.2.gt (.milli (by norm_num))).le).2
    bare := fun h => (A h).bare
    brim := fun h l => (A h).clean (lt_of_le_of_lt l (by norm_num))
    waste := fun _ => s.tr.range _
    width := fun k => {
      lifts := s.tr.uniform.lifts
      hol := fun x => (s.tr.uniform.hol x).mono (fun _ h => (mem_disc.mp h).mono
        ((mul_le_mul_of_nonneg_right (by norm_num) (by yearprice [])).trans
          ((xy k).trans (by yearprice [k.S_lo])))) }
    turns := fun j => s.tr.jumps j
  }
  rintro R u k ⟨v, z, a⟩ ⟨v', z', a'⟩ x y w
  have h :
      Hol (fun t : K × Launch K => s.F t.1 z t.2) (disc (1e9*s.e.y.B0) (v, a.1)) :=
    (s.spool.hol v z a.1).comp
      (.pair Hol.id.fst (.pair (.const z) Hol.id.snd))
      (fun _ ht => ⟨(mem_disc.mp ht).fst, mem_disc_self, (mem_disc.mp ht).snd⟩)
  have h' : Hol (fun t => s.F v' t a'.1) (disc (s.e.y.uThin/100) z) :=
    (s.spool.hol v' z a'.1).comp
      (.pair (.const v') (.pair .id (.const a'.1)))
      (fun _ ht => ⟨mem_disc_self, ht, mem_disc_self⟩)
  exact High.sub_trans (b := s.F v' z a'.1)
    (h'.mapsTo_disc (fun _ _ => Stage.unit_price (s.spool.range ..)) (y.mono (by yearprice [k.u_lo])))
    (h.mapsTo_disc (fun _ _ => Stage.unit_price (s.spool.range ..))
      (show (v', a'.1) ∈ _ from (x.pair w.fst).mono (xy k)))

variable {s} {p q' : Pos}
section

lemma V_porch (h : s.V p) : s.porch p := ⟨h.1, (ShadeLE.of_le (by norm_num)).trans h.2⟩

variable [ArcTheory]

lemma porch_flash (h : s.porch p) : Flash (s.f p.1) p.2.2 :=
  ⟨le_trans (by norm_num) (s.ports.lights h.1).2, (h.2.gt (.milli (by norm_num))).le⟩

lemma porch_on (h : s.porch p) : s.stage.On p :=
  Stage.on (lt_of_lt_of_le (by norm_num) (porch_flash h).canvas)

lemma zone_near {c} (h : s.zone c p) (k : s.Scope R u) (g : Near s.f R u p q') :
    s.zone c q' := by
  refine ⟨h.1.of_high_right (s.ports.high k (g.v.mono k.rates.Rhalf) g.lam g.a), h.2.of_high_right ?_⟩
  have e := (k.rates.va g).mono k.rates.bhalf
  let a := (Stage.spectator p.1, p.2.2)
  have l := (s.stage.quality.canvas.hol a).high_sub_disc
    (fun _ _ => Stage.unit_price ((s.rich _).aperture.canvas _)) e
      (show High s.gear.b (a-a) by rw [sub_self]; exact High.zero) e
  rwa [zero_add, sub_self] at l

lemma Scope.atlas (h : s.Scope R u) : s.stage.Atlas R u s.V s.e.group where
  toBed := h.bed
  toRates := h.rates
  light p := lt_of_lt_of_le (by norm_num) (porch_flash (V_porch p)).canvas
  band p := s.stage.band_mono (by norm_num) (by norm_num) (s.ports.lights p.1).1
  near p := zone_near p h
  deck := by
    intro v z w a b p t e
    refine ⟨?_, ?_⟩
    · unfold shade
      rw [← s.ports.deck w e, ← s.ports.tile a (.inl t)]
      exact p.1
    · have k := (s.rich v).twins e
      change ShadeLE _ ((s.f v).canvas b)
      rw [← k.canvas]; exact p.2
  turns := s.ok.nom.turns
  law := s.latch
  flash p := porch_flash (V_porch p)

variable (s)
lemma shadeSound : s.sleeve.ShadeSound (s.y.pen s.cell 2) where
  shine h := le_trans (by norm_num) (s.ports.lights h).2
  band h := s.stage.band_mono (by norm_num) (by norm_num) (s.ports.lights h).1
  near := by
    intro r z l h a b
    refine h.of_high_right ?_
    have k := s.lease_scope (Nat.zero_le _)
    have rp : s.radius 0 ≤ s.y.pen s.cell 2 :=
      le_trans (by linarith only [k.rates.Rhalf]) k.pen
    exact s.ports.high k
      (by dsimp [pose]; rw [sub_self]; exact High.zero)
      (a.mono (k.rates.uR.trans rp))
      ((b.mono (k.rates.Rhalf.trans rp)).pair (by dsimp [pose]; rw [sub_self]; exact High.zero))
  deck := by
    intro r t a h g
    change ShadeLE _ (s.glow (r.i, r.z, a))
    rw [← s.ports.deck _ g]; exact h
  shift := by
    intro r z h g
    change ShadeLE _ (s.glow (r.i, z, r.l, 0))
    rw [s.ports.tile _ (.inl g)]; exact h

lemma sleeveLic : Sleeve.Licensed s.key s.sleeve := ⟨s.built, s.shadeSound⟩

namespace Scope
variable {s : Session} (k : s.Scope R u)
include k

lemma wide {A A'} [Reps A A'] [Arcs A] {f : View K A}
    (E : Pos → A) (l : Lifts E) (eq : ∀ p, s.V p → E p = wrap f p)
    (arc : ∀ γ, Probe s.f R u γ → s.V (γ 0) → Arc (fun t => E (γ t))) :
    s.sleeve.Wide (s.y.pen s.cell 2) f where
  lifts v := by
    refine (((LiftsOn.const v).pair LiftsOn.id).post l).congr ?_
    intro p hp
    exact eq (v, p) hp
  hol := by
    intro v p hp γ a b
    have V : s.V (v, p) := hp
    have n {t} (h : t ∈ delta) : Near s.f R u (v, p) (v, γ t) :=
      k.rates.near_of_high (k.atlas.on V)
        ((show High (2*R) (v-v) by rw [sub_self]; exact High.zero).pair (High.mono (b h) k.pen))
    have c := probe_of_packet ((Arc.const v).pair a) (fun _ h => n h)
    exact (arc _ c (zone_near V k (n zero_mem_delta))).congr fun _ h => eq _ (zone_near V k (n h))

lemma lifts_waste : Lifts s.waste :=
  (s.stage.lifts_place.fst.pair s.stage.lifts_place.snd.snd).post (s.ports.width k).lifts

lemma waste_arc {γ} (a : Probe s.f R u γ) (p : s.porch (γ 0)) :
    Arc (fun t => s.waste (γ t)) := by
  have c := k.rates.place_arc a
  refine (s.ports.width k).hol ((γ 0).1, actual s.f (γ 0)) (c.fst.pair c.snd.snd) ?_
  exact fun _ h => (a.v h).pair (k.rates.actual (porch_on p) (a.near h))

end Scope

lemma decor : s.sleeve.Decor (s.y.pen s.cell 2) := by
  have k := s.lease_scope (Nat.zero_le _)
  refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ => s.ports.waste _, ?_, ?_, fun _ p _ => p.2.2⟩
  · exact k.wide _ (.const 1) (fun _ _ => rfl) (fun _ _ _ => Arc.const _)
  · exact k.wide s.waste k.lifts_waste (fun _ _ => rfl) (fun _ a p => k.waste_arc a (V_porch p))

variable {s} {f : ViewK}

lemma P.wide (h : s.P n f) (hn : n ≤ c 180) : s.sleeve.Wide (s.y.pen s.cell 2) f :=
  let ⟨E, e, p⟩ := h
  (s.lease_scope hn).wide E e.woven.lifts p (fun _ a _ => e.woven.arc a)

end

/-! ## Fields on the sleeve -/

lemma dim_eq {A} [Zero A] {f : View K A} (hp : s.V p) : s.dim f p = wrap f p :=
  ite_eq_left hp

lemma dim_front {A} [Zero A] {f : View K A} (h : s.dim f p ≠ 0) : s.V p :=
  by_contra fun e => h (ite_eq_right e)

private def curtain (s : Session) (p : Pos) : K :=
  max 0 (min 1 (100 * (s.canvas p - 0.18)))

private lemma curtain_lifts (s : Session) : Lifts s.curtain := by
  have a : Lifts s.canvas :=
    ((LiftsOn.pi fun _ => LiftsOn.id.fst).pair LiftsOn.id.snd.snd).post s.stage.quality.canvas.lifts
  exact (LiftsOn.const _).max ((LiftsOn.const _).min ((LiftsOn.const _).mul (a.sub (.const _))))

variable {f : ViewK}

private lemma curtain_dim {E} (e : s.Fabric R u E) (x : s.Extends f E)
    (g : s.sleeve.Guarded f) (p : Pos) :
    s.curtain p • E p = s.dim f p := by
  by_cases a : s.V p
  · rw [dim_eq a, x p a]
    rcases lt_or_ge (s.canvas p) 0.22 with c|c
    · have z : wrap f p = 0 := g (r := ray p) (t := p.2.2.2) a c
      rw [z, smul_zero]
    rw [curtain, min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
  have z : s.dim f p = 0 := ite_eq_right a
  rw [z]
  by_cases h : E p = 0
  · rw [h, smul_zero]

  have c : s.canvas p < 0.17 := lt_of_not_ge (fun q => a ⟨(e.support h).1, .of_le q⟩)
  rw [curtain, max_eq_left ((min_le_right ..).trans (by linarith)), zero_smul]

/-- If also guarded, then one can extend by zero. -/
lemma P.cloth [ArcTheory] (h : s.P n f) (hn : n ≤ c 180) (g : s.sleeve.Guarded f) :
    s.Cloth n (s.dim f) := by
  obtain ⟨E, e, x⟩ := h
  have y (p) := curtain_dim e x g p
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun z => V_porch (dim_front z)⟩
  · rw [← funext y]
    exact s.curtain_lifts.smul e.woven.lifts
  · intro γ a
    have k := s.lease_scope hn
    by_cases p : s.V (γ 0)
    · exact (e.woven.arc a).congr fun _ t =>
        let v := zone_near p k (a.near t)
        (x _ v).trans (dim_eq v).symm
    exact (Arc.const 0).congr fun _ t => (not_ne_iff.mp fun z =>
      p (zone_near (dim_front z) k (a.near t).symm)).symm
  · intro v z z' a q
    rw [← y, ← y, e.tile q]
    rfl
  · intro v v' t z j a b d w
    have c : s.canvas (v', w, b) = s.canvas (v, w, a) := ((s.latch j).patch d).canvas
    rw [← y, ← y, e.latch j d w, curtain, curtain, c]

lemma P.mono (h : s.P n f) (hn : n ≤ m) : s.P m f :=
  let ⟨E, e, x⟩ := h
  ⟨E, { e with woven := Woven.mono e.woven (s.radius_mono hn) (s.slot_mono hn) }, x⟩

abbrev Good (s : Session) (n : ℕ) := s.stage.Marked (s.radius n) (s.slot n) s.V s.e.group

variable [ArcTheory]
variable {b : s.Buyer} {M : View K KM}

lemma Good.record [ElemTheory] {F : Site → KM} (h : s.Good n F) (hn : n ≤ c 180) (b : s.Buyer) :
    (s.shop b).Entries n (s.sleeve.charge (castWorld F)) := by
  have a := (s.lease_scope hn).atlas
  have g := h.wax a s.boost
  intro i j
  refine ⟨fun p => s.stage.bill s.boost F p i j, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨g.woven.lifts.entry i j, fun _ c => g.woven.arc c i j⟩
  · intro v z z' x t
    exact congrArg (fun m : KM => m i j) (g.tile t)
  · intro v v' t z e x x' d w
    exact congrArg (fun m : KM => m i j) (g.latch e d w)
  · intro p hp
    exact V_porch (g.support (fun e => hp (congrArg (fun m : KM => m i j) e)))
  · intro p hp
    exact congrArg (fun m : KM => m i j) (h.bill_eq s.boost a.toPort a.lamp (a.on hp))

section Bond

variable (hn : n ≤ c 180) (h : (s.shop b).Note n M)
include hn h

private lemma bond_wax : s.stage.Wax (s.radius n) (s.slot n) s.V s.e.group (s.dim M) := by
  have E (i j) : s.Cloth n (fun p => s.dim M p i j) := by
    let f := fun r t => M r t i j
    have g : s.sleeve.Guarded f := fun _ _ x y =>
      congrArg (fun m : KM => m i j) (h.guard x y)
    have eq : (fun p => s.dim M p i j) = s.dim f := by
      funext p; unfold dim shutter; split <;> rfl
    rw [eq]
    exact P.cloth (h.entries i j) hn g
  refine ⟨⟨LiftsOn.matrix (fun i j => (E i j).woven.lifts),
    fun _ g i j => (E i j).woven.arc g⟩, ?_, ?_, dim_front⟩
  · intro v z z' a d
    exact Matrix.ext fun i j => (E i j).tile d
  · intro v v' t z h a b g w
    exact Matrix.ext fun i j => (E i j).latch h g w

variable [DSL.ChartTheory] [ElemTheory]

lemma bond_good : s.Good n (s.bond M) :=
  (bond_wax hn h).marked (s.lease_scope hn).atlas _

lemma bond_symm (y) : (s.bond M y).IsSymm :=
  (bond_wax hn h).symm (s.lease_scope hn).atlas
    (fun p hp => by rw [dim_eq hp]; exact h.symm (r := ray p) (t := p.2.2.2) hp) _ y

lemma bond_metric {r t} (v : s.sleeve.V r t) :
    s.sleeve.metric ((s.shop b).bond M) r t = M r t := by
  let p := pose r t
  have x : s.V p := v
  have a := (s.lease_scope hn).atlas
  change (s.stage.loom s.boost p).metric
    (s.stage.bond s.boost (s.dim M) (s.stage.place p)) = wrap M p
  rw [(bond_wax hn h).bond_eq a (a.on x),
    (a.toPort.valid x s.boost_ne).metric_unmetric, dim_eq x]

variable [Cal.ZoomTheory] [RawTheory] [EE.Theory]

lemma bond_lin : s.Good n (s.stage.lin s.e.Λ (s.bond M)) :=
  (bond_good hn h).lin (s.lease_scope hn).atlas (bond_symm hn h) _

lemma bond_record :
    (s.shop b).Entries (n+1) (s.sleeve.charge ((s.shop b).lin ((s.shop b).bond M))) := by
  intro i j
  exact (P.mono ((bond_lin hn h).record hn b i j) (Nat.le_succ n) : _)

end Bond

lemma Good.nice {F : Site → KM} (h : s.Good n F) (hn : n ≤ c 180)
    (hs : ∀ y, (F y).IsSymm) : s.sleeve.Nice (castWorld F) := by
  intro r t _
  exact ⟨Stage.slice_nice (h.width (s.lease_scope hn).atlas.toPort)
    (s.stage.place (pose r t)) _, Eventually.of_forall (fun _ => hs _)⟩

end Session

namespace Session

/-! ## Entering a physical task -/

section
omit [Request] [Design] [Forecast] [Pen.Press]

def half : RM →ₗ[K] KM := (2⁻¹:K) • Stage.cast

lemma twin_half (a : RM) : half a + Stage.bar (half a) = Stage.cast a := by
  dsimp only [half, LinearMap.smul_apply]
  rw [map_smul, Stage.bar_cast, ← add_smul, show (2⁻¹:K) + 2⁻¹ = 1 by norm_num, one_smul]

lemma price_half : Price 0 (2⁻¹:K) :=
  by simpa only [map_inv₀, map_ofNat] using Price.real (2⁻¹:ℝ)

lemma half_price {a : RM} {w} (h : Price w a) : Price w (half a) := by
  exact zero_add w ▸ price_half.smul (show Price w (Stage.cast a) from fun i j => (h i j).ofK)

lemma half_mat (a : RM) (i : Iso) : half (i.m * a * i.mᵀ) = i.mat (half a) := by
  dsimp only [half, LinearMap.smul_apply, Iso.mat]
  rw [Stage.cast_mul, Stage.cast_mul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

def order (T : Dye) (y : Site) : KM := half (T y.1 y.2.1 y.2.2)

end

variable {s : Session}

abbrev Order (s : Session) := Dye.Good s.r s.e s.i s.d s.w s.F

namespace Order

variable {T : Dye} (h : s.Order T)
include h

lemma symmetric (y) : (order T y).IsSymm :=
  ((h.symm ..).map _).smul _

lemma good [ArcTheory] : s.Good 0 (order T) where
  lifts := h.uniform.lifts.linear half
  tile t := congrArg half (congrFun (t.elim (h.periodic _) (fun e => h.untiled e ..)) _)
  spins := by
    intro v v' t z g clk x
    dsimp only [order]
    exact (congrArg half (h.jumps clk g x)).trans (half_mat ..)
  front := by
    rintro ⟨v, t, x⟩ hy
    obtain ⟨z, a, pl, sp, lp⟩ := h.support v t x (fun e => hy (by dsimp [order]; rw [e, map_zero]))
    refine ⟨(v, z, a), ⟨.of_le ((by norm_num: (0.3:K) ≤ 0.8).trans sp),
      .of_le (le_trans (by norm_num) lp)⟩, Prod.ext rfl (Prod.ext ?_ pl.hit)⟩
    rw [← pl.leaf]
    change Wing.sign s.w.2 * ((s.e.wing s.w v).leaf s.w.2 t a.1 - (s.e.wing s.w v).theta a.1) = t
    cases s.w.2 <;> simp [Wing.leaf, Wing.sign]
  green := by
    obtain ⟨F, w, e⟩ := h.woven
    have a := (s.lease_scope (Nat.zero_le _)).atlas
    intro γ b v
    exact (((w.mono s.radius_min s.slot_min).arc b).linear half).congr fun _ t =>
      congrArg half (e _ _ _ (a.on (a.near v (b.near t))))

open Cal EE.Spot

variable [Cal.ZoomTheory] [RawTheory]

lemma compatible {v x} (w : s.r.waste (v, x) ≤ 0.8) (t) :
    Price (s.q+s.gain+toll s.y) (Raw.div (s.stage.g v) (castWorld (order T) v t) x) := by
  have ng : niceM (s.e.nom v) x := niceM_zoom.mpr ⟨_, (s.ok.nom.width.freeze v).hol x⟩
  have nh : niceM (T v t) x := niceM_zoom.mpr ⟨_, ((h.uniform.freeze v).freeze t).hol x⟩
  have e := scalarMap_algebraMap K KC
  have eq : castWorld (order T) v t =
      fun y => KC.ofK (2⁻¹) • (T v t y).map (algebraMap K KC) := funext fun y =>
    (algebraMap_smul KC (2⁻¹:K) (Stage.cast (T v t y))).symm
  let g := fun y => (s.e.nom v y).map (algebraMap K KC)
  rw [eq]
  change Price _ (divDen g _ _)
  rw [(divDen_linear g).smul _ (e.niceM_map nh)]
  suffices p : Price (s.d + s.y.x*c 173) (divDen g (fun y => (T v t y).map (algebraMap K KC)) x) from
    (price_half.ofK.smul p).mono (by unfold toll; yearprice [])
  intro i
  dsimp only [g]
  rw [e.divDen_map ng nh]
  exact (h.div w t i).ofK

lemma demand [ArcTheory] [ElemTheory] (b : s.Buyer) :
    (s.shop b).Demand (castWorld (order T)) where
  nice := h.good.nice (Nat.zero_le _) h.symmetric
  price _ _ _ := half_price (h.price _ _ _)
  entries := h.good.record (Nat.zero_le _) _
  compatible _ := fun w => h.compatible w _

end Order

/-! ## Tile averaging a reply -/

open Stitch.Stage

section
omit [Request] [Design] [Forecast] [Pen.Press]

def realMean (F : Site → KM) (v x) := avg (F + bar ∘ F) v x

lemma realMean_add (F G) (v x) : realMean (F+G) v x = realMean F v x + realMean G v x := by
  unfold realMean avg
  rw [← integralZ_add]
  simp only [Pi.add_apply, Function.comp_apply, map_add]
  simp only [add_add_add_comm (F _) (G _) (bar (F _))]

lemma realMean_sub (F G) (v x) : realMean (F-G) v x = realMean F v x - realMean G v x := by
  apply eq_sub_of_add_eq
  rw [←realMean_add, sub_add_cancel]

lemma realMean_order (T : Dye) (v x) : realMean (order T) v x = cast (T.mean v x) := by
  change _ = cast (∫ᶻ t : TileClock, T v (t 0) x ∂unitZ)
  rw [map_integralZ]
  simp only [realMean, avg, Pi.add_apply, Function.comp_apply, order, twin_half]

lemma realMean_price [RawTheory] {F : Site → KM} {v x w} (l : Lifts F)
    (h : ∀ t, Price w (F (v, t, x))) : Price w (realMean F v x) :=
  avg_price (l.add (l.linear bar)) (fun _ => (h _).add (bar_price (h _)))

end

abbrev Result (T : Dye) (b : s.Buyer) :=
  (shop s b).Reply (castWorld (order T))

namespace Result
variable {T : Dye} {b : s.Buyer} {n : ℕ} {M : View K KM} {f g : Paint s.y K}
variable [ArcTheory] [ElemTheory] [DSL.ChartTheory]
variable (r : Result T b n M f g)
include r

lemma marked : s.Good n (s.bond M) := bond_good r.budget.le r.note

lemma fee (y) : Price (s.q - 2*toll s.y) (s.bond M y) := by
  by_cases e : s.bond M y = 0
  · rw [e]; exact Price.zero
  obtain ⟨p, h, rfl⟩ := r.marked.front e
  exact r.price (r := ray p) (t := p.2.2.2) h

lemma safe {v x} (h : film (s.bond M) v x ≠ 0) : (v, x) ∈ s.r.safe := by
  obtain ⟨t, e⟩ := avg_support h
  obtain ⟨p, hp, a⟩ := r.marked.toClear.twice.front e
  exact (congrArg (fun y => (y.1, y.2.2)) a) ▸ s.ports.safe hp

variable [RawTheory]

lemma soft [IntegrationTheory] [GenericAPI.FubiniTheory] :
    Soft s.e.group s.issue.S (softWage s.y s.d) (film (s.bond M)) :=
  (r.marked.soft (s.lease_scope r.budget.le).atlas.toPort (bond_symm r.budget.le r.note)
    r.marked.spins r.fee).mono ((s.lease_warm r.budget.le).S.trans s.warm_issue.S)
    (s.reward_soft.trans s.soft)

variable [Cal.ZoomTheory] [EE.Theory]

lemma physical (h : s.Order T)
    (tx : s.Good (n+1) (b false f)) (iso : s.Good (n+1) (b true g))
    {v x} (l : s.r.waste (v, x) ≤ 0.1) :
    Price (s.d + 2*s.y.x)
      (realMean (b false f) v x + realMean (b true g) v x +
        Raw.L s.e.Λ (s.stage.g v) (Stage.cast ∘ film (s.bond M) v) x - cast (T.mean v x)) := by
  let F := s.stage.lin s.e.Λ (s.bond M)
  have a := (s.lease_scope r.budget.le).atlas
  rw [film_lin (r.marked.width a.toPort) a.toPort a.toBed]
  change Price _ (_ + realMean F v x - _)
  rw [add_comm _ (realMean F v x), ← add_assoc, ←realMean_add, ←realMean_add,
      ←realMean_order, ←realMean_sub]
  have k : s.Good n F := bond_lin r.budget.le r.note
  refine (realMean_price (((k.lifts.add tx.lifts).add iso.lifts).sub h.good.lifts) ?_).mono s.target
  intro t

  by_cases e : s.stage.Front s.V (v, t, x)
  · obtain ⟨p, hp, z⟩ := e
    rw [← z]
    have w : s.waste p ≤ 0.1 := by
      change s.r.waste ((s.stage.place p).1, (s.stage.place p).2.2) ≤ _
      simpa only [z]
    exact r.fit (r := ray p) (t := p.2.2.2) ⟨hp.1, le_trans (by norm_num) (s.ports.brim hp w),
      show _ ≤ (1:K) by norm_num⟩
  have d {i G} (u : s.Good i G) : G (v, t, x) = 0 := by_contra fun p => e (u.front p)
  rw [d k, d tx, d iso, d h.good, add_zero, add_zero, sub_zero]
  exact Price.zero

end Result

end Session

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch
