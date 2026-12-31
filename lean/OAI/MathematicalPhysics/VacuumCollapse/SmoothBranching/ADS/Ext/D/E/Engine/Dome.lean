module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Worlds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraWeatherPowder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.StripTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.EEngineYokeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArrayLicense
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.EngineCeremony
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GlideTrips
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Spectacle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Couple

/-!
# Running the Weather and the Show

Application of `Cube`: playing the EH actors, using pips for the
echoes, polar setup for yaw. Then the combined storm: calibration
of the engine on screened office spaces (World; see `Screen`)
and in moving scans (see `Ceremony`).

Cf. F D2–4; ADS dann.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Worlds

open ZoomCalc Place Aurora Horizontal Aurora.Weather Axis
open Horizontal renaming line → tone
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [Size] [Socket]
variable {b : Book} (o : Office b) (s : Show o.toJar) (τ : Season)

/-- Transfer for roles on the hard sector. -/
def Casting : Prop :=
  ∀ {f}, o.space s τ f → Confined groupE f → ∀ {r H}, Role s r H →
    LiftsOn (Function.uncurry (H.run (seat f))) {p | CartInt p.2} →
    (∀ L, CartInt L → ∀ a x, PeriodicZ fun θ => H.run (seat f) (a,θ,x) L) →
    ∃ g, o.space s τ g ∧ Ran H f g

def invite : Ceremony b.page → Prop := fun c =>
  ∃ f, Fuse.Ready f s ∧ c = f.party s

variable {o s τ}

theorem ran_zero {f : Film b.page} (hc : Confined groupE f)
    (H : Hop b.page) (d L) (hi : CartInt L) (he : L.1 = 0) :
    H.run (seat f) d L = 0 := by
  rw [Hop.run, not_ne_iff.mp (fun h => hc hi h he), mul_zero]

variable [FourierTheory]

theorem approves_step (h : Casting o s τ) {r} (p : Road b.page) (c e t)
    (actor : Actor s r (step p c e t)) :
    ApprovedPlus o s τ (invite o s) r (step p c e t) where
  carries := actor.carries
  back _ _ _ := rfl
  sky _ _ _ _ _ _ _ := rfl
  transfer hf hc :=
    h hf hc actor.toRole (step_lifts _ _ _ hf.1.regular.band _)
      (fun _ _ _ _ => step_loop _ _ _ hf.1.regular.band _ _ _ _)
  party := by
    rintro _ ⟨_,hi,rfl⟩ _ hp
    exact actor.party _ hi hp

theorem plays (h : Casting o s τ)
    (troupe : Troupe s o.ehDock)
    (knows : ∀ k, groupE (tag k) → Knows o.rig.dock o.ehDock k)
    (r j) :
    Playing o s τ (invite o s) (tagRet r j) (keyRaw o.rig.dock r j) := by
  have show_ : Touring s (tagRet r j) (keyRaw o.ehDock r j).row := by
    cases j
    · exact troupe.buzz r
    · exact troupe.C r
    · exact troupe.T r
  obtain ⟨I,fin,p,v,eq⟩ := show_
  refine ⟨I,fin,p,?_,fun i c e t => approves_step h _ c e t ((v i).2 _ _ _ _ _)⟩
  intro L hi he η hz F hf
  rw [(knows _ (by rwa [tag_enc])).raw, eq _ (int_enc hi hz) _ hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨a,b⟩ := (v i).1.level L.1 L.2 η
  funext x
  simp only [G.Lyre.Path.op, Kernel.path, a, b]
  rfl

theorem approves_hush (h : Casting o s τ)
    (focus : o.vignette.Focus) (flash : o.vignette.Flash s)
    {F} (hF : Hush o.a o.vignette.lightbox F) :
    Approved o s τ (.mac none) (Vignette.hushHop F) where
  carries := (flash.hush hF).carries
  back _ _ _ := rfl
  sky {f} hf hc := by
    rintro ⟨a,θ,x⟩ L hi hn u
    have he := hc hi hn
    have vue := (flash.seat L hi he f hf.1 a θ).support x hn
    obtain ⟨p,hp,rfl⟩ := focus.exposure.view _ _ vue
    have sky := (hF.clear p _ hp vue).sky
    simp only [Vignette.hushHop, PixelSite.shift, ite_eq_right he]
    exact (sky _).trans (sky a).symm
  transfer hf hc := by
    have band := hf.1.regular.band
    refine h hf hc (flash.hush hF) ?_ ?_
    · refine ((hF.lifts.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.snd.pair
        LiftsOn.id.snd.fst)) (fun _ h => (cartInt_prod.mp h).1)).mul
          (LiftsOn.id.post (lifts_seat band.lifts))).congr ?_
      rintro ⟨⟨a,θ,x⟩,L⟩ hi
      simp only [Function.uncurry, Hop.run, Vignette.hushHop]
      split
      · rw [not_ne_iff.mp (fun hn => hc hi hn ‹_›), mul_zero, mul_zero]
      · rfl
    exact fun L _ a x θ v hv => congrArg (_ * ·) (periodic_seat band.per a x L θ v hv)

variable [IntegrationTheory]

theorem radio (h : Casting o s τ)
    (focus : o.vignette.Focus) (flash : o.vignette.Flash s) (law : Law o.a)
    {G : Gate b.page} {l : Load} (tile : G.Tile s l) :
    Radio o s τ G o.vignette.lightbox where
  law := law
  exposure := focus.exposure
  grid := id
  fresh hf k hi he a := flash.mode k hi he _ hf.1 a
  hush hF _ hf hc :=
    (approves_hush h focus flash hF).hush tile hf hc _
      fun _ _ _ hn => ⟨rfl, ite_eq_right hn⟩

theorem lit_fine
    (illuminated : Illuminated o.ehDock s)
    (proc : Proscenium o.ehDock)
    {f} (hf : o.space s τ f) (hc : Confined groupE f) :
    Fine o.ehDock f := by
  intro a
  have modes (k) (hi : CartInt k) (he : eh k ≠ 0) :=
    illuminated.fine a k hi he f hf.1
  have reg := hf.1.regular
  have unif : UniformZ o.wide (fun z => f (a,z)) := by
    refine ⟨((LiftsOn.const a).pair .id).post reg.band.lifts, ?_⟩
    exact fun z p hp hg => reg.width.hol (a,z) ((Arc.const a).pair hp)
      (by rw [disc_prod]; exact fun _ ht => ⟨mem_disc_self,hg ht⟩)
  have van (k) (hi : CartInt k) (he : eh k = 0) :
      Clock.mode (fun z => f (a,z)) k = 0 :=
    reg.band.confined.mp hc k hi (fun h => h he) a
  have extra := illuminated.extra a hf.1
  rw [Clock.osc, ← Clock.mode_DC, van 0 CartInt.zero (by simp)] at extra ⊢
  simp only [show _ - inert 0 = _ from sub_zero (fun z => f (a,z))] at extra ⊢
  have on (k) (hk : o.ehDock.plan.Has k) := modes k hk.1 (proc.eh_only k hk)
  refine ⟨⟨unif.lifts,reg.loop a,?_⟩, fun k hk => (on k hk).2.1, ⟨_,unif⟩,
    fun k hk => (on k hk).2.2, extra⟩
  intro k hi ho
  by_cases he : eh k = 0
  · exact van k hi he
  exact not_ne_iff.mp fun hn => ho ((modes k hi he).1 hn).2

theorem book (h : Casting o s τ)
    (auth : Authentic o.toJar o.vignette o.seed o.ehDock) (hs : s.Valid)
    (safe : o.rig.dock.Safe) (disk : Disk o)
    (knows : ∀ k, groupE (tag k) → Knows o.rig.dock o.ehDock k)
    (sector : o.ehDock.Sector o.rig.dock) :
    Booking o s τ (invite o s) where
  disk := disk
  safe := safe
  play := plays h (auth.troupe hs) knows
  fine hf hc a := sector.fine (lit_fine (auth.illuminated hs) auth.proscenium hf hc a)
  point k j hi he := by
    cases j
    · exact point_buzz safe
    · refine (knows k he).point (fun _ x => ?_)
      obtain ⟨_,_,r⟩ := auth.proscenium.stationary k x hi
      exact ⟨_, fun _ ha hl => (r _ hl ha).1⟩
    · refine (knows k he).point (fun _ x => ?_)
      obtain ⟨_,_,r⟩ := auth.proscenium.stationary k x hi
      exact ⟨_, fun _ ha hl => (r _ hl ha).2⟩

end Worlds
end

section
namespace Worlds

open ZoomCalc Place Aurora Horizontal Aurora.Weather Axis
open Horizontal renaming line → tone
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [Size] [Socket]
variable {b : Book} {o : Office b} {s : Show o.toJar} {τ : Season}
  {G : Gate b.page} {l : Load} {offers : Facing → Prop}

/-! ## Echoes and single yaw harmonics -/

theorem receives [StripTheory] : Receives o s τ offers := by
  rintro G l chk l' E p m hr f hf ⟨_,_,_,beep⟩
  obtain ⟨_,_,_,_,_,q,b,i,w,cue⟩ := hr.pulse
  rw [hr.run]
  exact StripTheory.moves chk.full.stable (fun _ => chk.regular) (fun _ => chk.dx)
    q b i w (fun _ _ h => chk.full.mul (chk.cue (cue _ h))) hf
    beep.pace beep.grid beep.tests beep.send hr.legal

theorem polar (pow : o.Powder s τ G)
    (chk : Checked o s τ G offers l) :
    Polar o s τ G := by
  have wave η z (hz : o.coeff s τ G η (Function.uncurry z)) :
      o.booth s τ G (sound (pitch η) z) := by
    rw [Office.coeff, snowfall_eq, hail_eq] at hz
    exact hz
  have tone {f} (hf : o.booth s τ G f) {η} (hi : IntK η) :
      o.coeff s τ G η (Function.uncurry (tone f (pitch η))) := by
    have := pow.extract hf hi
    rw [hail_eq] at this
    exact this
  refine ⟨fun hf _ hi hn hv => pow.fresh hi hn (tone hf hi) ?_,
    fun hf _ hi hn _ st => wave _ _ (pow.still hi hn st (tone hf hi)), ?_⟩
  · exact fun h => hv (congrArg Function.curry h)
  intro _ hf _ hi hn _ _ _ _ hr
  obtain ⟨_,_,_,_,_,q,b,i,w,cue⟩ := hr.pulse
  rw [hr.action]
  exact wave _ _ (pow.echo hi hn (tone hf hi) hr.gust q b i w
    (fun _ h => chk.cue (cue _ h)) hr.legal)

theorem polar_of_covers [SnowTheory]
    (chk : Checked o s τ G offers l)
    (w : o.oracle.w = o.wide)
    (mint : o.Mint s τ)
    (dawn : Dawn o.a)
    (hs : s.Sound)
    (cov : D.G.Wx.Covers (D.G.Wx.warm b.yr) (o.scopes s τ)) :
    Polar o s τ G := by
  have full := chk.full
  rw [w] at full
  exact polar (SnowTheory.powder dawn hs mint cov chk.tile.toValid
    (fun _ _ _ => by rw [chk.tile.axis, chk.tile.axis]) full chk.dx) chk

omit [Size] [Socket] in
theorem dark {j : Jar b} (lens : Lens j) (x) (hx : ¬ lit b x) :
    NearZ x {z | ¬ lit b z} :=
  ⟨2.15*b.d, fun y hy h => hx (lens.wide h (by rw [← neg_sub y]; exact High.neg hy))⟩

end Worlds
end

section
namespace Worlds

/-! ## Transition sector -/

open ZoomCalc Place Aurora Horizontal Aurora.Weather Axis
open G.Lyre
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [Size]
variable {m : Menu} {s : Skin m}

/-- Pointwise calibration map after trimming. See also
`Yoke.Switch.point`, which works directly at field level. -/
theorem trim_point {a} (h : s.Armor a) {k} (hk : s.plan.Has k)
    {t} (ht : t ≠ .full) (x) (u : Use) :
    ∃ L : KM →ₗ[KC] KM, ∀ y, s.plan.OnFace k y → Lifts y →
      let f := s.kit.run k u y
      (f - s.dock.buzz t k f) x = L (y x) := by
  by_cases hx : x ∈ s.plan.face k
  · rw [Skin.dock_buzz, ite_eq_right ht]
    obtain ⟨w,hw,z,hz,rfl⟩ := h.issued.calibrated.cover k hk _ hx
    change w = _ at hw
    subst w
    let q := s.boost (score k) z
    change q ∈ s.patches (score k) (whistle k) at hz
    rw [show (s.window k).chart z = s.kit.atCoord k q from rfl]
    let spot : KM →ₗ[KC] KM := s.kit.unitCut k q •
      ((s.kit.linear_pulse (score k) (whistle k) q).point u).mk' _
    let p := s.kit.cell (score k) q
    cases hp : Kit.pure (score k) (whistle k)
    · exact ⟨spot, fun y _ hy => by
        dsimp only
        rw [Kit.buzz_zero _ _ hp, sub_zero]
        exact h.issued.run_local hk hp hz u hy⟩
    · exact ⟨spot - (p.linear_emit.mk' _).comp ((p.linear_label.mk' _).comp spot),
        fun _ _ hy => h.issued.pure_trim hk hp hz u hy⟩
  refine ⟨0,fun y hf hl => ?_⟩
  intro f
  have face : s.plan.OnFace k f := by
    obtain ⟨hc,ht'⟩ := h.issued.calibrated.respects k hk hf hl
    unfold f; cases u <;> assumption
  have e := face.eq_zero hx
  rw [Pi.sub_apply, h.safe.local_eq t k hk x f 0 e,
    ((h.safe.buzz t).linear k hk.1).map_zero, e, Pi.zero_apply, sub_self]
  rfl

variable [Socket]

theorem trim_g {a} (h : s.Armor a) {d : Pier m}
    (knows : ∀ k, groupG (tag k) → Knows d s.dock k) :
    PointG d := by
  intro t j ht k hg
  apply (knows k hg).point
  cases j
  · exact point_buzz h.safe
  · exact fun hk x => trim_point h hk ht x .C
  · exact fun hk x => trim_point h hk ht x .T

end Worlds
end

section
namespace Worlds

open ZoomCalc Place Aurora Horizontal Aurora.Weather Axis
open Horizontal renaming line → tone
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [Size] [Socket]
  [Geo.Camera] [G.Head.Flute] [G.Bank]
variable {i : G.Issue} {o : Office (Book.openSet i.y i.h)}
  {s : Show o.toJar} {τ : Season} {g : G.Wharf i}

open SectorMask

theorem image [FourierTheory] [IntegrationTheory] [ArcTheory] [YokeTheory]
    (h : Office.Alignment i o s τ g)
    (mint : o.Mint s τ) {y} (hy : o.space s τ y) :
    ∃ z, o.good s τ z ∧ ∀ a k, CartInt k → eh k = 0 → chi k = 0 →
      Clock.mode (fun p => z (a,p)) k = Clock.mode (fun p => y (a,p)) k := by
  have reg := hy.1.regular
  have hc : Confined (fun l => l.1 = 0) (blankE.project y) := by
    intro d l hl
    rw [blankE.seat_project reg _ hl]
    split
    · exact fun _ => (allows_blankE _).mp ‹_›
    · exact fun n => (n rfl).elim
  obtain ⟨z,hz,e⟩ := h.projection (mint.project hy _) hc
  rw [h.good]
  refine ⟨_,hz,fun a k hk he ha => ?_⟩
  exact (e a k hk he ha).trans ((blankE.mode_project reg a hk).trans
    (ite_eq_left ((allows_blankE _).mpr he)))

/-! ## Optical pass

Beacons have to pass tests assembled from all three sectors. The
echo, kernel, painting and fineness work doesn't need this pass:
it's available at `Ready`.
-/

open Microwave

abbrev Screened (o : Office (Book.openSet i.y i.h))
    (g : G.Wharf i) :=
  ∃ haze, Cavity.Done i g.skin o.a haze o.vignette.lightbox
    o.plan.range o.oracle.w o.rig.beacon

variable {offers : Facing → Prop}

theorem sold [YokeTheory]
    (screen : Screened o g)
    (align : Office.Alignment i o s τ g)
    (sector : g.skin.dock.Sector o.rig.dock)
    (mates : ∀ p, offers p → g.Mate p) :
    o.Sold s τ (s.program.stage ≠ .late) offers := by
  obtain ⟨_,done⟩ := screen
  refine align.sold sector done.lifts ?_ mates
  obtain ⟨_,bell,eq⟩ := done
  rw [eq]
  intro k _ he hg x
  exact congrArg _ (congrFun (bell.per_g _ he hg) _)

omit [Geo.Camera] [G.Bank] in
theorem per_pitch (screen : Screened o g) (η) :
    ∃ c, ∀ x, o.rig.beacon.per (pitch η) x = c := by
  obtain ⟨_,_,bell,eq⟩ := screen
  rw [eq]
  exact ⟨_, fun x => congrArg (fun y : K => (y : KC))
    (congrFun (bell.per_pure (pitch η) (eh_enc ..) (gh_enc ..)) x)⟩

omit [Geo.Camera] [G.Bank] in
theorem per_hush (screen : Screened o g) :
    ∃ F, Hush o.a o.vignette.lightbox F ∧
      ∀ k, CartInt k → groupE (tag k) → ∀ a x, o.rig.beacon.per k x = F a x (eh k) := by
  obtain ⟨_,_,bell,eq⟩ := screen
  obtain ⟨_,tempo,per⟩ := bell.per_eh
  rw [eq]
  exact ⟨_, tempo.hush,
    fun _ _ he _ x => congrArg _ (congrFun (per _ he) x)⟩

variable {inv : Ceremony (Book.openSet i.y i.h).page → Prop}
variable [ClockTheory] [FourierTheory] [IntegrationTheory] [GenericTheory]
  [ArcTheory] [Axis.Theory] [YokeTheory]

theorem pass (screen : Screened o g)
    (align : Office.Alignment i o s τ g)
    (exam : ∀ {f}, g.skin.plan.Fine f → (G.Mic.Glocal g.skin).Exam (Clock.mode f))
    (ready : Ready o s τ o.vignette.lightbox offers inv)
    {f} (hf : o.space s τ f) (a) :
    o.rig.beacon.scope.Pass o.oracle.Ω
      (fun k z => Clock.mode (fun t => f (a,t)) k z.1) := by
  have tile : Gate.blank.Tile s .bare := Gate.blank_tile
  have full : o.booth s τ Gate.blank f := ⟨hf,Gate.blank_holds _⟩
  obtain ⟨_,_,bell,eq⟩ := screen
  rw [eq]
  apply (bell.exam _).pass
  refine ⟨?_, ?_, fun hi he _ => (ready.radio tile).fresh hf _ hi he a, ?_⟩
  · intro k hi hn nz
    exact not_not.mp fun h => nz ((ready.fine hf).no hi hn (fun hk => h hk.2) a)
  · intro k hi he hg _
    obtain ⟨_,hy,c,e⟩ := (ready.split tile).transition_part full
    exact ⟨_, exam (align.fine hy.1 c a), e k hi ⟨he,hg⟩ a⟩
  intro k hi hn he hg nz
  obtain ⟨η,i,rfl⟩ := angle_pitch hi (Prod.ext he hg)
  have ne : η ≠ 0 := by rintro rfl; exact hn enc_zero
  obtain ⟨s,h⟩ := (ready.polar tile).fresh full _ i ne (fun h => nz (congrFun h a))
  rw [pitch,chi_enc]
  exact ⟨s,h _⟩

end Worlds
end

section
namespace Worlds

/-! ## Seeds via the warm spaces -/

open ZoomCalc Place Aurora Horizontal Axis
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [Size] [Socket]
  {b : Book} {o : Office b} {s : Show o.toJar} {τ : Season}
  [FourierTheory] [IntegrationTheory]

theorem plant [Axis.Theory]
    (auth : Authentic o.toJar o.vignette o.seed o.ehDock)
    (sector : o.ehDock.Sector o.rig.dock)
    (hs : s.Valid)
    (warm : o.climate .warm = G.Wx.warm b.yr)
    (mint : o.Mint s .warm)
    (widen : o.space s .warm ≤ o.space s τ)
    {F} (hf : s.Contract F) (offer : s.program.stage = .idle → s.Offers (.cool b) F) :
    (o.house s τ).Wave (o.seed F) := by
  have seed := auth.debut hs hf
  refine ⟨?_, seed.mean, fun a => sector.sliced ((seed.fine a).fineM_basic) (seed.sliced a)⟩
  intro i j
  have canvas := seed.canvas i j
  refine widen _ ⟨canvas, fun hi e he ξ => mint.good hi canvas he ?_ ξ ?_⟩
  · intro sc hm u hz
    rw [Office.scopes,ite_eq_left hi,warm] at hm
    simpa only [Matrix.smul_apply, seat_entry] using!
      (seed.cool hi (offer hi) hm hz (l := (e,0)) (cartInt_prod.mpr ⟨he,CartInt.zero⟩)).entry i j
  intro a x g hg hn
  have zero : seat (Function.uncurry (o.seed F)) (o.ring a ξ x) (e,g) = 0 :=
    not_ne_iff.mp fun nh => hn (seed.idle hi (l := (e,g)) (cartInt_prod.mpr ⟨he,hg⟩) nh)
  refine (seat_entry (Function.uncurry (o.seed F)) (o.ring a ξ x) (e,g) i j).symm.trans ?_
  rw [zero]; rfl

end Worlds
end

section

open ZoomCalc Place Aurora Worlds Elastic Elastic.Symbol G.Head
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Size]

/-! ## Booking on a calibrated year -/

-- `Cube` worked independently of voucher rigging. Identify the conditions.

private theorem Dock.Runs.knows [Zoom] {m : Menu} {d u : Pier m} {k} (r : Runs d u k) :
    Knows d u k := { r with }

variable [Socket] [Charter] [LicenseTheory]

namespace Office.Honest
variable [Zoom] {i : G.Issue} {z : Slip} {o : Office (.openSet i.y i.h)}
    {s : Show o.toJar} {τ : Season} (h : Honest i z o)
include h

private theorem casting (hs : s.Valid) (ht : τ.Valid) : Casting o s τ :=
  fun hf hc _ H r => h.licensed.role hs ht hf r (ran_zero hc H)

end Office.Honest

variable [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
  [Geo.Camera] [G.Bank] [Calder]
variable [GraftTheory]

namespace Office.Honest
variable [Zoom] {i : G.Issue} {z : Slip} {o : Office (.openSet i.y i.h)}
    {s : Show o.toJar} {τ : Season} (h : Honest i z o)
include h

omit [LicenseTheory] in
private theorem disk : Disk o where
  ice := h.package.ice
  hail := Weather.hail_eq _
  knows _ := (h.package.coupled.runsPure (eh_enc ..) (gh_enc ..)).knows
  sector := h.package.coupled.sectorPure

private theorem booking [FourierTheory] [IntegrationTheory] (hs : s.Valid) (ht : τ.Valid) :
    Booking o s τ (invite o s) :=
  book (h.casting hs ht) h.package.authentic hs h.package.coupled.safe h.disk
    (fun _ he => (h.package.coupled.runsE he).knows) h.package.coupled.sectorE

end Office.Honest

theorem world_fuse [ClockTheory] [FourierTheory] [IntegrationTheory]
    [GenericTheory] [ArcTheory] [RailTheory] : FuseTheory where
  angled h _ _ hs ht _ ready :=
    (h.booking hs ht).angled ((h.package.authentic.fireworks hs).party _ ready) ⟨_, ready, rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.world_fuse

end

open ZoomCalc Place Aurora Worlds Elastic Elastic.Symbol G.Head
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Size] [Socket] [Charter]
variable [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
  [Geo.Camera] [G.Bank] [Calder]

namespace Office.Honest
variable [Zoom] {i : G.Issue} {z : Slip} {o : Office (.openSet i.y i.h)}
    {s : Show o.toJar} {τ : Season} (h : Honest i z o)
include h

/-! ## The G sector: alignment -/

private theorem alignment [LicenseTheory] [ScanTheory] (hs : s.Valid) (ht : τ.Valid) :
    Alignment i o s τ (s.wharf i τ) where
  valid := h.package.valid_wharf hs ht
  sound := hs.sound
  field := h.package.dawn.field
  canvas := (h.licensed.slap hs ht).canvas
  stable := (h.licensed.slap hs ht).toMint.full.stable
  zero := (h.licensed.slap hs ht).dyeE
  good := h.package.good s τ
  roll := h.package.guide.roll
  width := h.package.guide.width
  idle := Show.wharf_idle
  time := rfl
  x := rfl
  mask := rfl
  limit := rfl
  fixed := rfl
  stamp := h.package.guide.stamp
  toll := h.package.guide.toll
  soft _ _ := h.package.guide.soft _ _ _
  hard X j := (h.package.guide.hard _ X j).trans
    ⟨fun g a ha => g a ha.1 ha.2, fun g a ha e => g a ⟨ha,e⟩⟩
  lit hx _ hy := h.package.authentic.lens.wide hx hy
  apron := id
  xi _ _ := rfl

private theorem screened : Screened o (s.wharf i τ) :=
  ⟨_, h.package.done⟩

private theorem gauge : o.oracle.w = o.wide :=
  h.package.guide.legacy.width.trans h.package.guide.width.symm

variable [G.Quay] [Geo.Pair] [DSL.ChartTheory] [Silo.Tabs.Theory]

private theorem companions [Pen.Press] [G.Heads] [Geo.Wind]
    (hs : s.Valid) (ht : τ.Valid) :
    ∀ p, offers i z p → (s.wharf i τ).Mate p := by
  rintro _ ⟨_,_,_,_,_,_,hr,rfl⟩
  have g := h.package.guide
  exact hr.mate g.legacy g.credible g.x g.page _ (h.package.valid_wharf hs ht).scene.plan

/-! ## Preliminary checks -/

variable [ArcTheory] [HullTheory] [RawTheory] [G.Fares]

private theorem aired (hs : s.Valid) (ht : τ.Valid) :
    Airing (.openSet i.y i.h) o.oracle (o.scopes s τ) o.wide (offers i z) := by
  have g := h.package.guide
  have cold : (s.wharf i τ).cold = o.scopes s τ := h.package.cold s τ
  rw [← cold, g.width]
  exact airing g.legacy (h.package.valid_wharf hs ht).scene.plan
    (Campaign.basis g.credible)

private theorem inspector [LicenseTheory] [ScanTheory] [GenericTheory]
    [FourierTheory] [IntegrationTheory] [TourTheory]
    (hs : s.Valid) (ht : τ.Valid) {G : Gate _} {l} (tile : G.Tile s l) :
    Checked o s τ G (offers i z) l :=
  let m := h.licensed.slap hs ht
  checked m.toMint h.package.sound h.tour tile (h.aired hs ht) h.gauge m.translating

end Office.Honest

/-! ## Turning on all systems -/

variable [FourierTheory] [IntegrationTheory] [ArcTheory] [GenericTheory]
  [HullTheory] [RawTheory] [ScanTheory] [GraftTheory]
  [Geo.Pair] [Geo.Wind] [DSL.ChartTheory] [Silo.Tabs.Theory]
  [Pen.Press] [G.Heads] [G.Quay] [G.Fares]
  [YokeTheory] [LicenseTheory] [TourTheory] [StripTheory]
  [SnowTheory] [AuroraWeatherTheory]

namespace Office.Honest
variable [Zoom] {i : G.Issue} {z : Slip} {o : Office (.openSet i.y i.h)}
    {s : Show o.toJar} {τ : Season} (h : Honest i z o)
include h

/-- All sectoral checks on screened operators available. -/
private theorem stations (hs : s.Valid) (ht : τ.Valid) :
    Worlds.Ready o s τ o.vignette.lightbox (offers i z) (invite o s) where
  mint := (h.licensed.slap hs ht).toMint
  checked tile := h.inspector hs ht tile
  receives := receives
  polar tile := by
    have m := h.licensed.slap hs ht
    exact polar_of_covers (h.inspector hs ht tile) h.gauge m.toMint
      h.package.dawn hs.sound m.warm
  dark := dark h.package.authentic.lens
  per := per_pitch (h.screened (s := s) (τ := τ))
  booking := h.booking hs ht
  radio := radio (h.casting hs ht) h.package.authentic.focus
    (h.package.authentic.flash hs) h.package.dawn.law
  hush := per_hush (h.screened (s := s) (τ := τ))
  sold := sold h.screened (h.alignment hs ht) h.package.coupled.sectorG
    (h.companions hs ht)
  point := trim_g h.package.armor (fun _ hg => (h.package.coupled.runsG hg.1 hg.2).knows)

end Office.Honest

variable [ClockTheory] [Axis.Theory] [G.Shell]

namespace Office.Honest
variable [Zoom] {i : G.Issue} {z : Slip} {o : Office (.openSet i.y i.h)}
    {s : Show o.toJar} {τ : Season} (h : Honest i z o)
include h

/-- Final optical pass. -/
private theorem onwards (hs : s.Valid) (ht : τ.Valid) :
    OnAir o s τ o.vignette.lightbox (offers i z) (invite o s) where
  toReady := h.stations hs ht
  optical := {
    fluid := h.package.fluid
    covers := h.package.toWireless.covers
    ether := h.package.previous
    clear := h.package.beacon_clear
    pass := by
      refine pass h.screened (h.alignment hs ht) ?_ (h.stations hs ht)
      have hf : 0 < i.y.f := by eprice [i.y.pos]
      have p := h.package.guide.credible.suite.piece _ h.package.usage
      exact fun _ => G.Mic.Glocal.exam hf h.package.armor.issued p.xi
  }

private theorem broadcast_era : Festival o o.vignette.lightbox (offers i z) (invite o) where
  program := h.onwards
  sound := h.package.sound
  disk := h.disk
  ether hc _ _ _ hx := h.package.sky hc _ _ (.trans hx (.of_le
    (mul_le_mul_of_nonneg_right (by norm_num) i.y.nextScale.Hdiam_pos.le))) _ _
  imports hs ht idle := by
    have al := h.alignment hs ht
    rw [al.good]
    exact fun _ hy => al.admits idle hy
  season_mono := h.licensed.season_mono
  projection hs ht _ hy :=
    image (h.alignment hs ht) (h.stations hs ht).mint hy

end Office.Honest

/-- World calibration (ERA). -/
theorem broadcast_world [CeremonyTheory] : World where
  hot h := h.broadcast_era.hot
  guarded h := h.broadcast_era.guarded
  sleet h := h.broadcast_era.disk.sleet
  shunt h _ _ hs ht := (h.stations hs ht).shunt
  valve h _ _ hs ht := CeremonyTheory.valve
    h.broadcast_era.hot h.broadcast_era.guarded hs ht (h.stations hs ht).shunt
  pins h _ _ hs ht := (h.booking hs ht).pins
  seed_wave h _ τ hs ht _ hf offer := by
    have warm : Season.warm.Valid := trivial
    have widens : Season.warm.Widens τ := by cases τ <;> trivial
    exact plant h.package.authentic h.package.coupled.sectorE hs (h.package.climate _)
      (h.stations hs warm).mint (h.licensed.season_mono hs warm ht widens) hf offer

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.broadcast_world

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
