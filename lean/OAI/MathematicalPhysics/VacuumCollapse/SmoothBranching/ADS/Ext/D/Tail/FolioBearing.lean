module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.FolioRecord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Crown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerMigration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Broker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Agency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.FoyerFacing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Extra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Bearings of annual solves

Exact symmetry through formal series, using the pen and guest
criteria. Three transformations of interest:

* Unwinding any sky to the rest observer. This uses no symmetry
  assumptions on the original staves or ink. Thus `Spun` and we
  can read out the sharp vertical properties. We also apply this
  to Renewal (`Orbital`).
* Pulling along the period lattice. In Wax we inherit Facing to
  check the geometry; this gives actual periodicity.
* Holding everything fixed except for a program erasure: on
  a region where transactions are only sampled blank. Via this
  comparison the trim keeps exact agreement with the broad solve
  there.

This file also assembles licensing (`Ticketing`: terminal grammar
and booking of the guest) and the solve criteria (`Orbital` and
`Primer`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay

open Ultra ZoomCalc Silo Crown Rotate
open scoped Matrix

/-! ## Licensing -/

namespace Orbit
namespace Tickets

section
variable [Request] [Design] [Forecast] [Zoom] {o : Orbit}

/-- Clock and angle actions. -/
def zephyr (b : Cases) : K × K := (b.2 0, b.2 1)

theorem wind (o : Orbit) : o.issue.Wind zephyr where
  uniform _ := .pair (.apply .id _) (.apply .id _)
  move b _ _ hp := by
    have h : 0.1 * o.issue.probe ≤ o.issue.probe := by xpay o.issue.y.pos []
    exact (High.pair (hp.apply 0) (hp.apply 1)).mono h

theorem entry (h : o.Costs) : o.S ≤ o.issue.entry :=
  h.outWidth.trans (by xpay o.issue.y.pos [])

variable [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable [E.Size] [G.Office]
variable {P : Ledger} {σ : Type} [Finite σ] {d : Dispatch o σ}
variable (h : o.Weather P) (hd : d.Ready)
include h hd

theorem wallet {G : (d.agency P).Root} (r : d.Shelter P G) :
    o.issue.Wallet (d.agency P) rfl ((d.agency P).last G 0) where
  year := rfl
  long := h.mile
  charge := h.fee
  rent := h.outWidth.trans (by xpay o.issue.y.pos [])
  guest _ _ _ := rfl
  ether _ := takes_guest
  wax _ hf := by
    have w : o.issue.y.x * c 68 ≤ o.R :=
      le_trans (by xpay o.issue.y.pos []) (h.fee.trans h.charge_le)
    exact ⟨_, r.mem_zero _ ((hf.uniform.mono' w).pre_snd) (h.wage hf), rfl⟩
  basis _ := r.book_one h hd
  portrait j v hj := by
    change D.G.Portrait.On _ _ _
      ((o.terrain.reindex drop).palette o.t (j.seat.wing v)) (o.mist P)
    rw [Terrain.palette_reindex]
    exact (h.portrait j v hj).pull drop (fun p hp => ⟨_, hp, rfl⟩)
      (by xpay o.issue.y.pos []) Set.Subset.rfl (fun _ _ _ _ => Set.Subset.rfl) le_rfl

omit hd in
theorem clear [G.Broker] : o.Clear := by
  have w : G.Mic.width o.issue ≤ o.S :=
    le_trans (by xpay o.issue.y.pos []) (h.fee.trans (h.charge_le.trans h.widen))
  obtain ⟨_, hz, hz', _⟩ := h.credible.priceList.haze
  intro f hf
  rw [hz'] at hf
  rcases hf with (rfl | rfl)
  · exact hz.width_χ.mono' w
  · exact hz.width_s.mono' w

variable [ArcTheory] [CupTheory] [HullTheory] [TapeTheory]

/-- Terminal grammar. -/
theorem shelter : ∃ G, d.Shelter P G := by
  obtain ⟨G,g⟩ := (h.basic hd).cup h.globeAura h.cupLo h.cupHi
  let fixed : (d.agency P).Root := fun t n f => G t n f ∧ ∀ a b, f a = f b
  have p : (d.agency P).Porch fixed o.S :=
    ⟨g.ground.fixed (d.rule P), fun hn hf => g.width hn hf.1⟩
  have mem (t n) {f} (w : UniformZ o.R (f ())) : fixed t n (copies f) :=
    ⟨g.mem _ _ fun _ => w, fun _ _ => rfl⟩
  by_cases e : d.relax = false
  · exact ⟨_, {
      porch := p.sleeve (h.sound hd) (d.sleeve_moves P h.toCosts e)
      fixed hf := hf.1.2
      sleeve _ _ _ _ hf := hf.2
      mem _ _ _ w hf := ⟨mem _ _ w, fun _ => hf e⟩ }⟩
  · exact ⟨_, {
      porch := p
      fixed hf := hf.2
      sleeve e' := (e e').elim
      mem _ _ _ w _ := mem _ _ w }⟩

variable [TransferTheory] [FilterTheory] [G.Broker]

theorem visa : ∃ u : User (d.agency P), Visa u := by
  obtain ⟨G,r⟩ := shelter h hd
  let u : User (d.agency P) := {
    root := G
    book := (d.agency P).last G 0
    guest := o.issue.guest _ rfl zephyr
    tone t := (o.noTone t).elim }
  have w := wallet h hd r
  have licensed := h.licensed hd (clear h)
  have booked := r.booked h hd
  exact ⟨u, {
    weather := h
    ready := hd
    license := licensed
    booking := {
      terminal := r.terminal h.toCosts
      booked := booked
      holds _ := Score.Board.sub.refl
      guest := D.G.Broker.ready h.credible licensed booked w (wind o)
      tone t := (o.noTone t).elim
      guest_stays _ := r.porch.stays (entry h.toCosts)
      tone_stays t := (o.noTone t).elim
      pair _ t := (o.noTone t).elim }
    shelter := r
    book := rfl
    accepts hg _ b := hg.guestFee b.2
    single _ _ := rfl
    area _ _ := rfl
    protects := h.credible.priceList.protects w zephyr
    pilot _ _ _ := rfl }⟩

end
end Tickets
end Orbit

theorem ticketing [Request] [Design] [Forecast] [Block]
    [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] [E.Size] [G.Office]
    [ArcTheory] [CupTheory] [HullTheory] [TapeTheory] [TransferTheory] [FilterTheory]
    [G.Broker] : Orbit.Ticketing where
  issue h hd := Orbit.Tickets.visa h hd

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.ticketing

/-! ## Symmetry comparison -/

namespace Orbit

variable [Zoom]

/-- Every orthogonal momentum action preserves the precise band. -/
theorem exact_dir (i : Iso) {ξ} (h : ExactPrice 0 ξ) : ExactPrice 0 (i.m *ᵥ ξ) := by
  refine ⟨by simpa only [zero_add] using (price_matrix i).mulVec h.price, fun e => ?_⟩
  obtain ⟨b, hb, e⟩ := e
  have p := (price_matrix i.symm).mulVec e
  rw [Iso.m_symm, Matrix.mulVec_mulVec, i.orth, Matrix.one_mulVec, zero_add] at p
  exact h.low ⟨_, hb, p⟩

abbrev slide (a b : K) : Map := ⟨.az a b, false⟩

theorem scalar_slide (a b x) : (slide a b).scalar x = x := by
  rw [Map.scalar_apply]; rfl

theorem mat_slide (a b x) : (slide a b).mat x = (Iso.az a b).mat x := by
  have eq : x.map (slide a b).scalar = x := Matrix.ext fun _ _ => scalar_slide ..
  rw [Map.mat_apply, eq]

variable [Request] [Design] [Forecast]
variable [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable [E.Size] [G.Office]
variable {o : Orbit} {σ : Type}

/-- Year pen at sky. -/
abbrev lobby (o : Orbit) (z) (i : o.plan.Leaf) := (o.file i.stand).lobby z
abbrev shaft (o : Orbit) (i : o.plan.Leaf) := (i.year o.m).pen i.cell 20000

abbrev flag (o : Orbit) (z) (i : o.plan.Leaf) := (o.lobby z i).stave i.cell

abbrev Dispatch.Y (d : Dispatch o σ) (V : Set K4) :=
  d.Ω ∩ (Prod.fst ⁻¹' V)

/-- A synchronized comparison of recipe inputs. -/
structure Drift (d : Dispatch o σ) (a b : K) (V : Set K4)
    (r : Recipe o σ) (z : Sky) (r' : Recipe o σ) (z' : Sky) : Prop where
  wide : Avg.Wide o.issue.priceTag V
  safe (x y) : x ∈ V → G.Office.move o.issue x y → y ∈ V
  rotate : Set.MapsTo (Iso.az a b).pos d.U d.U
  time : IntK ((a + z' 0 - z 0) / (2 * K.pi))
  axis : IntK (o.issue.h.mz * (b + z' 1 - z 1) / (2 * K.pi))
  bed (n) : FieldMatch (slide a b) V (pose (r.bed n) z) (pose (r'.bed n) z')
  cell (i) : CellMatch (slide a b) V (d.Y V) 1
    (i.year o.m) (o.file i.stand).leaflet i.cell false true (o.lobby z i) (o.lobby z' i)
  ink (i θ θ') : InkMatch (slide a b) V (o.shaft i) false true
    (o.flag z i) (o.flag z' i) (i.staff o.m)
    ((r.plays (0,z)).pen i θ) ((r'.plays (0,z')).pen i θ')

namespace Drift

variable [Finite σ] {d : Dispatch o σ}
variable {a b : K} {V : Set K4}
variable {r r' : Recipe o σ} {z z' : Sky}
variable (h : Drift d a b V r z r' z')
include h

theorem domains (hd : d.Ready) (g : o.Costs) :
    Domains (slide a b) V (d.Y V) 1 d.Ω d.Ω where
  near _ hx := ⟨_, h.wide _ hx⟩
  phase := {
    ne_zero := one_ne_zero
    near := fun _ hx => NearZ.inter ⟨_, (hd.ports g).wide ((), z) _ hx.1⟩
      ⟨o.issue.priceTag, fun _ hy => h.wide _ hx.2 (High.fst hy)⟩
    sub := Set.inter_subset_left
    mapsTo := fun _ hx => by
      rw [Map.lift, one_smul]
      exact ⟨h.rotate hx.1.1, exact_dir _ hx.1.2⟩ }
  proj _ hx := hx.2

variable [G.Migration]
variable {P : Ledger} {u : User (d.agency P)} (c : Visa u)
include c

theorem aligned :
    CrownMatch (slide a b) V (d.Y V) 1 .off (fun _ => true) (.refl _) (.refl _) d.grades
      u r.plays (0,z) u r'.plays (0,z') where
  domains := h.domains c.ready c.weather.toCosts
  years := rfl
  leaflet _ := rfl
  cell := h.cell
  guest _ _ _ _ := by
    rw [c.pilot, c.pilot]
    exact G.Migration.pilot c.weather.credible _ _ _ _ _ _ _ _
      h.wide h.safe Set.inter_subset_left
      (h.domains c.ready c.weather.toCosts).phase.mapsTo (.inl rfl)
  tone w := (o.noTone w).elim
  coverage := ⟨c.ready.down, Set.Subset.rfl, fun _ hx => hx⟩
  token := ⟨fun _ _ => rfl, fun _ => rfl⟩
  lambda := (scalar_slide ..).symm
  bed _ _ := h.bed _
  pen i _ _ _ := h.ink i _ _
  guestSeed _ := by
    rw [c.single, c.single]
    exact (G.Migration.seed c.weather.credible _ _ _ _ _ _ _ h.time h.axis).mono (Set.subset_univ _)
  toneSeed w := (o.noTone w).elim

variable [ArcTheory] [ElemTheory] [Pen.Press] [Pen.Chief] [CrownTheory]

theorem sync (hr : r.Valid d P) (hr' : r'.Valid d P) {n} (hn : n ∈ d.grades) :
    let i := Iso.az a b
    (∀ x ∈ V, r'.skyE d.stamps n z' (i.pos x) = i.mat (r.skyE d.stamps n z x)) ∧
    (∀ y ∈ d.Y V, r'.skyH d.stamps n z' (i.pos y.1, i.m *ᵥ y.2) = r.skyH d.stamps n z y) := by
  have s := (h.aligned c).sync c.license c.booking (c.use hr) c.license c.booking (c.use hr')
  rw [c.score, c.score, c.ink, c.ink] at s
  have ht : Mirrors (Switch.off (p := o.plan)).note 0 0 := Mirrors.off_iff.mpr rfl
  exact ⟨fun _ hx => (s.e _ hn ht hx).trans (mat_slide ..), fun _ hy => by
    simpa only [Map.lift, one_smul, one_pow, scalar_slide] using! s.ham isLowerSet_univ hn ht hy⟩

end Drift

/-! ## Global rotations -/

abbrev Watches (o : Orbit) (a b : K) (z z' : Sky) (i : o.plan.Leaf) :=
  Passport.Facing (o.shaft i) ((o.file i.stand).leaflet.ratio i.cell) Set.univ
    (.az a b) false true (o.flag z i) (o.flag z' i)
    ((o.file i.stand).band i.cell z) ((o.file i.stand).band i.cell z')

namespace Weather
variable {P : Ledger} (h : o.Weather P)
include h

theorem legal (i) (z e) : ((o.flag z i).wing e).chart.Legal :=
  ((((h.solid.soil i).stave ()).legal z).wing e).chart

theorem cell [GlassTheory] (a b z z' i) (s : o.Watches a b z z' i)
    (n : NomMatch (.az a b) Set.univ ((o.file i.stand).base z) ((o.file i.stand).base z'))
    (Y) :
    CellMatch (slide a b) Set.univ Y 1 (i.year o.m) (o.file i.stand).leaflet i.cell
      false true (o.lobby z i) (o.lobby z' i) where
  nom := n
  stave := s.stave
  glass := by
    apply GlassTheory.glass _ (fun _ _ => Set.mem_univ _)
    exact s.bandMatch n (h.legal _ _) (h.legal _ _)

/-- For unwinding we use only geometric comparison by identity. -/
theorem watching [ArcTheory] (z i) :
    o.Watches (z 0) (z 1) z (Passport.calm (z 2)) i := by
  let p := Passport.wind z
  let q := Passport.wind (Passport.calm (z 2))
  let f := (o.side i.stand).stave (survey i.stand) i.cell (z 2)
  have m : Passport.Mobile f :=
    (Passport.mobile_breeze p).mp (Passport.mobile ((h.solid.soil i).stave ()) z)
  have g : ((p.trans .ident).trans q.symm) = Iso.az (z 0) (z 1) := by
    simp [q, Passport.wind_calm]
    simp only [p, Passport.wind, ← Iso.az_zero, ← Iso.az_add, add_zero]
  unfold Watches
  rw [← g]
  exact (Passport.Facing.refl _ _ _ f _).breeze p q m m

end Weather

variable [ArcTheory] [GlassTheory]

theorem unwind {P} (h : o.Weather P) (d : Dispatch o σ) (r : Recipe o σ) (z : Sky)
    (hs : Set.MapsTo (Passport.wind z).pos d.U d.U) :
    Drift d (z 0) (z 1) Set.univ r z r (Passport.calm (z 2)) where
  wide _ _ _ _ := trivial
  safe _ _ _ _ := trivial
  rotate := hs
  time := by rw [Passport.calm_zero, add_zero, sub_self, zero_div]; exact IntK.zero
  axis := by rw [Passport.calm_one, add_zero, sub_self, mul_zero, zero_div]; exact IntK.zero
  bed n x _ := by
    rw [pose_calm, pose_pull, mat_slide, Iso.pull]
    exact (Iso.mat_unmat ..).symm
  cell i := by
    refine h.cell _ _ _ _ i (h.watching z i) ?_ _
    change NomMatch (Passport.wind z) _
      (Passport.base (o.side i.stand).nom _) (Passport.base _ _)
    rw [Passport.base_calm]
    intro x _
    rw [Passport.base, Breeze.base, ← mul_assoc, ← mul_assoc, Iso.orth', one_mul,
      mul_assoc, Iso.orth', mul_one]
  ink i _ _ := by
    apply InkMatch.global
    intro l e b v x
    rw [scalar_slide]
    change r.ink i l (xor e false) (xor b false) _
      ((Passport.wind (Passport.calm (z 2))).pos _) = _
    rw [Bool.xor_false, Bool.xor_false, Passport.wind_calm, Iso.pos_ident]
    rfl

variable [ElemTheory] [Pen.Press] [Pen.Chief] [CrownTheory] [G.Migration]

theorem Visa.spun [Finite σ] {d : Dispatch o σ} {r : Recipe o σ} {P} {u : User (d.agency P)}
    (c : Visa u) (hr : r.Valid d P) (hs : ∀ z, Set.MapsTo (Passport.wind z).pos d.U d.U)
    (n) (hn : n ∈ d.grades) :
    Spun r d n where
  rotateE z := (Iso.pull_eq_iff .. |>.mpr fun _ =>
    ((unwind c.weather d r z (hs z)).sync c hr hr hn).1 _ trivial).symm
  rotateH z _ _ hx := (((unwind c.weather d r z (hs z)).sync c hr hr hn).2 _ ⟨hx,trivial⟩).symm

end Orbit

theorem orbital [Request] [Design] [Forecast] [Block]
    [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
    [Pen.Press] [Pen.Chief] [E.Size] [G.Maker] [G.Office]
    [Orbit.Ticketing] [ArcTheory] [ElemTheory] [CrownTheory] [G.Migration] [GlassTheory]
    [Crown.Theory] [Score.Theory] [Lucid.LucidTheory] [G.Head.Flute] [G.Company] :
    Orbital where
  blank {_} {o _ _} weather wear := by
    obtain ⟨_, c⟩ := Orbit.Ticketing.issue weather o.ready
    exact c.blank (G.Company.single weather.credible) wear
      (c.spun (wear.initial weather) fun _ _ _ => trivial)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.orbital

/-! ## Wax: the period and erasure comparisons -/

namespace Wax.Era

open Orbit

variable [Zoom]

private theorem shift_pos (a x) : (slide a 0).iso.pos x = AxK.shiftT a x :=
  Iso.pos_az_shift ..

private theorem shift_m (a) : (Iso.az a 0).m = 1 := Iso.azMat_zero

private theorem shift_mat (a x) : (Iso.az a 0).mat x = x := by
  have m : (Iso.az a 0).mc = Iso.ident.mc := by
    simp only [Iso.mc, shift_m, Iso.m_ident]
  rw [Iso.mat, m, ← Iso.mat, Iso.mat_ident]

private theorem slide_zero : slide 0 0 = .ident := Map.ext Iso.az_zero rfl

variable [Request] [Design] [Forecast] {e : Era}

private theorem Calibrated.maps (c : e.Calibrated) (a b : K) :
    Set.MapsTo (Iso.az a b).pos e.J e.J := by
  intro x hx
  rw [Iso.pos_az_eq, c.time_J, c.rot_J]
  exact hx

variable [Block] [Relay.Press] [T.Disk.Engine] [E.Size]

private theorem leaf_cases {motive : e.orbit.plan.Leaf → Prop} (i : e.orbit.plan.Leaf)
    (now : ∀ (a) (ha : a ∈ e.retained), motive ⟨.now,a,ha⟩) : motive i := by
  have hs := e.orbit_stand i
  rcases i with ⟨s,a,h⟩
  change s = .now at hs
  subst s
  exact now a h

variable [G.Office] [Geo.Widget] [Relay.Head] {P : Ledger} {h : K → Cloth K}

namespace Account
variable (q : e.Account P h)
variable {s t : K} (r : Round e.y.time.inherited e.y.time.slow s t)
include q r

theorem period_bed (n v x) :
    pose ((e.recipe h false).bed n) (Passport.calm (v+s)) (AxK.shiftT t x) =
    pose ((e.recipe h false).bed n) (Passport.calm v) x := by
  rw [pose_calm, pose_calm, silk, silk]
  congr 1
  by_cases hn : n = 0
  · rw [hn, recipe_head, q.anchor.gross.time r]
  by_cases hn' : n = e.header
  · simp only [hn', recipe_header, Pi.sub_apply, q.anchor.gross.time r, q.skin.gross.time r]
  rw [e.recipe_else hn hn']
  rfl

omit q [G.Office] in
theorem facing (f : e.Faces) (v i) :
    e.orbit.Watches t 0 (Passport.calm v) (Passport.calm (v+s)) i := by
  cases i using leaf_cases with
  | now a ha =>
    change Passport.Facing _ _ _ _ _ _
      (Passport.stave (e.b.stave .full a) (Passport.calm v)) (Passport.stave (e.b.stave .full a) (Passport.calm (v+s)))
      (Passport.band (e.b.band .full a) (Passport.calm v)) (Passport.band (e.b.band .full a) (Passport.calm (v+s)))
    rw [Passport.stave_calm, Passport.stave_calm, Passport.band_calm, Passport.band_calm]
    exact f a ha v (v+s) t 0 (by rwa [add_sub_cancel_left]) (by simp)

theorem period [GlassTheory] (f : e.Faces) (v) :
    Orbit.Drift e.broad t 0 Set.univ (e.recipe h false) (Passport.calm v)
      (e.recipe h false) (Passport.calm (v+s)) where
  wide _ _ _ _ := trivial
  safe _ _ _ _ := trivial
  rotate := q.anchor.maps t 0
  time := by
    have h := q.anchor.ytime
    have m := (r.coarsen h.inherited_pos (g := 1) (by rw [one_div]; exact h.inherited_int)).fast
    simpa only [Passport.calm_zero, add_zero, sub_zero, one_mul] using m
  axis := by simp [Passport.calm_one]
  bed n x _ := by rw [mat_slide, shift_mat, shift_pos, q.period_bed r]
  cell i := by
    refine q.weather.cell _ _ _ _ _ (facing r f v i) ?_ _
    cases i using leaf_cases
    change NomMatch _ _ (Passport.base e.nom _) (Passport.base e.nom _)
    rw [Passport.base_calm, Passport.base_calm]
    intro x _
    rw [Iso.pos_az_shift, q.anchor.gross.time r, shift_m, Matrix.transpose_one, one_mul, mul_one]
  ink i θ θ' := by
    apply InkMatch.global
    cases i using leaf_cases with
    | now a ha =>
      intro l b k y x
      rw [desk_pen e q.garb, desk_pen e q.garb, scalar_slide, shift_pos,
        show (slide t 0).star = false from rfl, Bool.xor_false, Bool.xor_false]
      exact q.garb.time r v a ha l b k y x

omit r

/-! ### Erasing on the comparison region -/

omit q [G.Office] in
private theorem flag_calm (v) {a} (ha : a ∈ e.retained) :
    e.orbit.flag (Passport.calm v) ⟨.now,a,ha⟩ = e.stave v a :=
  Passport.stave_calm ..

variable (l : e.PenLive)
include l

theorem erase (v) :
    Orbit.Drift e.broad 0 0 e.V (e.recipe h false) (Passport.calm v)
      (e.recipe h true) (Passport.calm v) where
  wide := l.room.mono (by xpay e.y.pos [])
  safe _ _ hx m := l.move m hx
  rotate := q.anchor.maps 0 0
  time := by simp
  axis := by simp
  bed n x _ := by
    rw [slide_zero, Map.iso_ident, Iso.pos_ident, Map.mat_ident]
    rfl
  cell i := by
    rw [slide_zero]
    refine .refl_of (show TrailSafe (e.orbit.flag (Passport.calm v) i) _ from ?_)
    cases i using leaf_cases with
    | now a ha => rw [flag_calm]; exact l.safe v a ha
  ink i θ θ' := by
    cases i using leaf_cases with
    | now a ha =>
      rw [flag_calm, desk_pen e q.garb, desk_pen e q.garb, ite_eq_left rfl, ite_eq_right (by decide)]
      constructor
      · intro k _ _ _ _ hk _ _
        rw [scalar_slide, show e.coat v _ _ = _ from q.garb.solo v a ha k hk]
        rfl
      · intro k _ _ _ _ _ hk hz hx
        rw [scalar_slide]
        exact (l.txn v a ha k _ _ hk _ hz _ hx).symm
      · intro _ _ _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h

theorem bearings [GlassTheory] [ArcTheory] [ElemTheory] [G.Migration] [Pen.Press] [Pen.Chief]
    [CrownTheory] [Ticketing] (f : e.Faces) (n) (hn : n ∈ e.broad.grades) : e.Bearings h n := by
  obtain ⟨_, c⟩ := Ticketing.issue q.weather q.anchor.broad_ready
  have hr := q.broad_valid false
  have p {s t} (r : Round e.y.time.inherited e.y.time.slow s t) (v) :=
    (q.period r f v).sync c hr hr hn
  have g (v) := (q.erase l v).sync c hr (q.broad_valid true) hn
  refine ⟨c.spun hr (fun _ => q.anchor.maps ..) n hn, ?_, ?_, ?_, ?_⟩
  · intro s t r v x
    simpa only [Iso.pos_az_shift, shift_mat] using! (p r v).1 x trivial
  · intro s t r v y hy
    simpa only [Iso.pos_az_shift, shift_m, Matrix.one_mulVec] using!
      (p r v).2 y ⟨⟨hy.2,hy.1⟩,trivial⟩
  · intro v x hx
    simpa only [Iso.az_zero, Iso.pos_ident, Iso.mat_ident] using! ((g v).1 x hx).symm
  · intro v y hy hx
    simpa only [Iso.az_zero, Iso.pos_ident, Iso.m_ident, Matrix.one_mulVec] using!
      ((g v).2 y ⟨⟨hy.2,hy.1⟩,hx⟩).symm

end Account

end Wax.Era

namespace Wax.Era

variable [Request] [Design] [Forecast] [Zoom] {e : Era}

theorem Calibrated.dues [Block] [Relay.Press] [T.Disk.Engine] (c : e.Calibrated) :
    e.z.year.netDues ≤ e.issue.salary := by
  have h : e.y.page.Next e.z.page := c.orbit_costs.mile.1
  change _ * (e.z.x * e.z.page.v 220) ≤ _
  xpay e.y.pos [h, c.step.x]

end Wax.Era

theorem primer [Request] [Design] [Forecast] [Block]
    [Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine] [Relay.Head]
    [Pen.Press] [Pen.Chief] [E.Size] [G.Maker] [G.Office]
    [Orbit.Ticketing] [ArcTheory] [ElemTheory] [CrownTheory] [G.Migration] [GlassTheory]
    [Crown.Theory] [Score.Theory] [Lucid.LucidTheory]
    [RawTheory] [Pay] [Crown.Performance] [Invoice.Theory]
    [G.Broker] : Primer where
  earn b q :=
    let l := q.weather.credible.priceList
    q.oracle
      (fun _ s => q.account b s (fun _ => (l.salary _ _ _).mono b.anchor.dues))
      (fun _ a => a.billing)
      (fun _ a => a.bearings b.live q.facing)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.primer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
