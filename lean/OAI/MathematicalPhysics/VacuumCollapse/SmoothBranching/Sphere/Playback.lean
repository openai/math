module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cycles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteIntro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashSphereAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.ClearanceAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.API

/-!
# Building a crossing

Here we first describe the final geometric argument (ordinary,
one path). Then we derive the necessary conditions at some actual
period by geometric transfer from the effective cycles, assuming
successful realization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
@[expose] public section
open scoped VacuumCollapse.Extensions.Matrix

/-!
## Passage from vacuum paths to the raw crossing

This argument ends Xe, Ae. We now have an actual period. We want to
make the first path of calibration sites.

* Given the `Tuning.Crosses` geometry we have to turn the first
  (negative) portion of the path into genuine *access*, including
  the handover for the creased case.
* Combine this with formation of headers on the remaining portion of
  the path.

We specify the inputs to this argument separately. They are the
properties that will have to be verified for some period by running
through a sequence of improving approximations.
-/

section

open Set Filter Cal Cyl World Geometry
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

def Hall.zone (H : Hall) (b : Bool) (θ : Turf) : Zone :=
  { θ := θ, crease := b, K := H.cage b }

def Hall.farm (H : Hall) (b : Bool) (θ : Turf) (anchor : Fabric) : Farm :=
  ⟨H.zone b θ, ⟨anchor, center⟩, H.ρ, H.rule, H.locus⟩

lemma Hall.Valid.proper {H : Hall} (h : H.Valid) {b : Bool} {θ : Turf} (hv : θ.Valid) :
    (H.zone b θ).Proper := by
  refine ⟨hv, h.compact_cage b, h.annular b, ?_, by simp [Hall.zone]⟩
  change b = true → H.cage b = _
  rintro rfl
  rfl

/-- Vacuum route in the strong topology, through the access and
crossing. -/
structure Tape (n p : ℕ) (g : ℝ → Fabric) : Prop where
  reg (r) : Render.Reg (cut 0.202) p (g r)
  wards (r) : Wards (g r)
  cd (r) : IsCd n (g r)
  cont (r) : TendsCOn n (𝓝 r) g (g r) X

/-- Extra conditions for walking to the anchor. -/
structure Walkable (n : ℕ) (g : Fabric) : Prop where
  damp : Damping.Damped n g
  flash : Signal.HasFlash (ge g) 0.137 0.183
  room : Signal.HasRoom (ge g)

/-- I and sector conditions and sharp damping needed on the crossing. -/
structure Home (H : Hall) (θ : Turf) (p : ℕ) (g : Fabric) : Prop where
  ma : Damping.Ma (1.01 / θ.S) g
  rear : Damping.Freq (0.001 / θ.S) (gd g) Damping.coreD
  front : ∃ h src sink κ b k,
    Cadence.Voice θ.G θ.a θ.S p g h src sink κ b k ∧ H.Openings g h

namespace Tape

variable {m n p : ℕ} {g : ℝ → Fabric} (h : Tape n p g)
include h

theorem hp : 0 < p := (h.reg 0).hp

theorem base (r) : Base (g r) := (h.reg r).base

theorem of_le (hm : m ≤ n) : Tape m p g :=
  ⟨h.reg, h.wards, fun r => (h.cd r).of_le (Nat.cast_le.mpr hm),
    fun r z hz => (h.cont r z hz).of_le (Nat.cast_le.mpr hm)⟩

def play (r : ℝ) : Cyc p n (EAlg.Ten ℝ) :=
  .of h.hp (h.reg r).echo (h.cd r)

theorem play_val (r) : (h.play r).val = g r := Cyc.val_of ..

theorem continuous_play : Continuous h.play :=
  continuous_iff_continuousAt.mpr fun r => (Cyc.tendsto_iff h.hp).mpr (by
    simp only [play_val]
    exact h.cont r)

theorem floor {z : Zone} (hl : 101 * z.θ.M ≤ n) {r : ℝ} (hw : Walkable n (g r)) :
    Floor z p (g r) where
  reg := (h.reg r).mono
    (.inl ⟨⟨cut_pos _, cut_lt_one (by norm_num)⟩, cut_pos _, cut_lt_one (by norm_num)⟩)
    (cut_strictMonoOn.monotoneOn (by norm_num) (by norm_num) (by norm_num))
  cd := (h.cd r).of_le (Nat.cast_le.mpr (by omega))
  damp := hw.damp.of_le hl
  base := h.base r
  flash := hw.flash
  room := hw.room

end Tape

/-! ### Access

Extract a walk by traversing the portion of the parameter path from
the split down to -4.
-/

private lemma abs_arc {a b : ℝ} (h : a ≤ b) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, f t ∈ Icc a b) ∧ f 0 = a ∧ f 1 = b :=
  ⟨fun t => max a (min (a + t * (b - a)) b),
   continuous_const.max
    ((continuous_const.add (continuous_id'.mul continuous_const)).min continuous_const),
   fun _ => ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩,
   by simp,
   by simp [add_comm a, h]⟩

section
variable {z : Zone} {p : ℕ} {g : ℝ → Fabric}
    (hc : ∀ r, TendsCOn z.θ.M (𝓝 r) g (g r) X)
include hc

lemma walk_interval {a b : ℝ} (hab : a ≤ b) {y : ℝ → V 3}
    (hy : ContinuousOn y (Icc a b))
    (hs : ∀ r ∈ Icc a b, Handle z p ⟨g r, y r⟩) :
    Walk z p ⟨g b, y b⟩ ⟨g a, y a⟩ := by
  obtain ⟨f, cf, hf, hfa, hfb⟩ := abs_arc hab
  let q (t : ℝ) := f (1 - t)
  have cq : Continuous q := cf.comp (continuous_const.sub continuous_id')
  have w : Walk z p ⟨g (q 0), y (q 0)⟩ ⟨g (q 1), y (q 1)⟩ :=
    .path (fun t => ⟨g (q t), y (q t)⟩)
      (fun t _ => hs _ (hf _))
      (fun t _ x hx => (hc (q t) x hx).reindex ((cq.tendsto t).mono_left nhdsWithin_le_nhds))
      (fun _ => hy.comp cq.continuousOn (fun _ _ => hf _))
  simpa only [q, sub_zero, sub_self, hfb, hfa] using w

private lemma course_faces
    (hf : ∀ r ∈ Tuning.path, Floor z p (g r))
    {locus : Set (V 3)} {x : V 3} {δ : ℝ}
    (hd : δ ∈ Ioc (0 : ℝ) 1)
    (hcros : Tuning.Crosses z.crease z.θ.G z.K locus x (shift p) (fun r => ge (g r)) δ)
    {e : Bichar.Phase} (hs : Split z p (g (-δ)) e)
    (tw : TwinReach z ⟨g (-4), x⟩ p) :
    Faces z ⟨g (-4), x⟩ p (g (-δ)) e := by
  refine ⟨tw, ?_⟩
  have ha : (-4 : ℝ) ≤ -3 := by norm_num
  have hb : -3 ≤ -δ := (by norm_num : (-3 : ℝ) ≤ -1).trans (neg_le_neg hd.2)
  have hd' : -δ ≤ 1 := (neg_nonpos.mpr hd.1.le).trans zero_le_one
  cases h : z.crease with
  | false =>
    have hn : z.crease ≠ true := by simp [h]
    have hs' (r) (hr : r ∈ Icc (-4) (-δ)) (y) : Handle z p ⟨g r, y⟩ :=
      ⟨hf _ ⟨hr.1, hr.2.trans hd'⟩, fun _ => hcros.strict h r hr, fun ht => (hn ht).elim⟩
    have w := walk_interval hc (ha.trans hb) (continuousOn_const (c := x))
      (fun r hr => hs' r hr x)
    exact Eventually.of_forall fun _ =>
      .trans (.jump (hs' _ ⟨ha.trans hb, le_rfl⟩ _) w.left rfl (fun ht => (hn ht).elim)) w
  | true =>
    have hn : z.crease ≠ false := by simp [h]
    have first := walk_interval hc ha (continuousOn_const (c := x))
      (fun r hr => (show Handle z p ⟨g r, x⟩ from
        ⟨hf _ ⟨hr.1, hr.2.trans (hb.trans hd')⟩, fun ht => (hn ht).elim,
          fun _ => hcros.pilot h r hr⟩))
    filter_upwards [hcros.guide h e hs] with ε he
    obtain ⟨y, ey, cy, guide, hand⟩ := he
    have second := walk_interval hc hb cy (fun r hr =>
      (show Handle z p ⟨g r, y r⟩ from
        ⟨hf _ ⟨ha.trans hr.1, hr.2.trans hd'⟩, fun ht => (hn ht).elim, fun _ => guide r hr⟩))
    rw [← ey]
    exact .trans second (.trans (.jump second.right first.left rfl (fun _ => hand)) first)

end

namespace Tape

variable {n p : ℕ} {g : ℝ → Fabric} (h : Tape n p g)
include h

private lemma favorable {z : Zone} {δ : ℝ} {x : V 3} {locus : Set (V 3)}
    (hp : z.pinned = true)
    (hl : 101 * z.θ.M ≤ n)
    (hw : ∀ r ∈ Tuning.path, Walkable n (g r))
    (hd : δ ∈ Ioc (0 : ℝ) 1)
    (hc : Tuning.Crosses z.crease z.θ.G z.K locus x (shift p) (fun r => ge (g r)) δ)
    (tw : TwinReach z ⟨g (-4), x⟩ p) :
    Favorable z ⟨g (-4), x⟩ p (g (-δ)) := by
  have hf r (hr : r ∈ Tuning.path) := h.floor hl (hw r hr)
  have hcross : Icc (-δ) δ ⊆ Tuning.path :=
    Icc_subset_Icc ((by norm_num : (-4 : ℝ) ≤ -1).trans (neg_le_neg hd.2)) hd.2
  have hs : -δ ∈ Icc (-δ) δ :=
    left_mem_Icc.mpr ((neg_nonpos.mpr hd.1.le).trans hd.1.le)
  obtain ⟨e, split⟩ := hc.split
  have faces := course_faces (h.of_le (by omega : z.θ.M ≤ n)).cont hf hd hc split tw
  exact ⟨⟨e, split⟩, faces.access
    ⟨hf _ (hcross hs), (h.of_le (by unfold Zone.U; omega)).cd _, (hc.good _ hs).toHealthy,
      by simp [hp]⟩
    split⟩

/-! ### Making headers -/

variable [SiteCore] [HeaderIntro] [Damping.TransferAPI] {θ : Turf} {H : Hall} {b : Bool}

private lemma header {anchor : Fabric} (hl : 101 * θ.M ≤ n) (hv : (H.farm b θ anchor).Valid)
    {r} (hw : Walkable n (g r)) (ho : Home H θ p (g r))
    (he : EGood (ge (g r)) (shift p) rim stop b θ.G (H.cage b) H.locus) :
    Header (H.farm b θ anchor) 0.202 ⟨p, g r, g r⟩ := by
  obtain ⟨sheet, src, sink, κ, β, k, voice, hall⟩ := ho.front
  have rear := ho.rear.freq_e (h.base r) (fun x hx =>
    (h.floor (z := H.zone b θ) hl hw).cd₂.contDiffAt (isOpen_X.mem_nhds hx)) 0.202
  have cd := (h.of_le hl).cd r
  have echo := (h.reg r).echo
  exact Header.of_front hv (by norm_num) le_rfl h.hp
    ⟨echo, echo, cd, cd, by rw [Shell.dirty_empty (by rfl)]; exact empty_subset _⟩
    (h.base r) (h.base r) ⟨ho.ma, rear, h.wards r, hw.flash, hw.room, hall.release, he,
      fun hp => (by cases hp), fun hp => (by cases hp)⟩
    ⟨voice.arena.setting, voice.arena.only, voice.band, voice.reg, voice.pole, voice.planned,
     hall.wide, hall.wide, hall.round, hall.round, hall.sectors, hall.cone, hall.pin⟩

/-- Cut out the raw crossing from a vacuum route. -/
lemma crossing
    (dwell : ∀ {φ s}, Header φ 0.202 s → Render.Reg (cut 0.202) s.p s.g → Dwells φ 0.202 s)
    (hl : 101 * θ.M ≤ n) (hv : (H.farm b θ (g (-4))).Valid)
    (hw : ∀ r ∈ Tuning.path, Walkable n (g r))
    (ho : ∀ r ∈ Icc (-1) 1, Home H θ p (g r))
    {δ : ℝ} (hd : δ ∈ Ioc (0 : ℝ) 1)
    (hc : Tuning.Crosses b θ.G (H.cage b) H.locus center (shift p) (fun r => ge (g r)) δ)
    (tw : TwinReach (H.zone b θ) ⟨g (-4), center⟩ p) :
    Crossing n (H.farm b θ (g (-4))) := by
  obtain ⟨f, cf, hf, left, right⟩ := abs_arc ((neg_nonpos.mpr hd.1.le).trans hd.1.le)
  refine ⟨p, fun t => h.play (f t), h.continuous_play.comp cf, fun t => ?_, ?_, ?_⟩
  · have ht := Icc_subset_Icc (neg_le_neg hd.2) hd.2 (hf t)
    rw [play_val]
    exact dwell (h.header hl hv (hw _ (Icc_subset_Icc (by norm_num) le_rfl ht))
      (ho _ ht) (hc.good _ (hf t))) (h.reg _)
  · rw [play_val, left]
    exact (PlusAccess.iff_pins (z := H.zone b θ) rfl).mpr (h.favorable rfl hl hw hd hc tw)
  · rw [play_val, right]
    exact hc.clear

end Tape

end

/-!
## Playback of a slow cycle

We have a family realizing the vacuum and render conditions, in
which every point has a tracking cycle in weak geometry. All windows
are included, even as one varies the point near a limiting
parameter. This suffices for the geometric transfer arguments
of Xe, Ae:

* station conditions all along the access and crossing;
* sector conditions, pins, sharp damping during the crossing;
* E geometry across the whole route.

The anchor geometry (with realizing caps) will be addressed separately.
-/

section

open Set Filter Ultra Cyl World World.Signal Geometry Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

structure Playback (n : ℕ) (p : Hy ℕ) (g : Hy (ℝ → Fabric)) (c : Cycles) : Prop where
  tape : Ev (Tape n p g)
  rides (r₀ : ℝ) (r : Hy ℝ) : Near (𝓝 r₀) r →
    ∃ (gb : Hy Fabric) (d : Hy Corr), Ride n p (g r) gb d (c.g r₀)

theorem forall_compact {K : Set ℝ} (hK : IsCompact K) {P : Hy (ℝ → Prop)}
    (h : ∀ (a : ℝ) (r : Hy ℝ), a ∈ K → Near (𝓝 a) r → Ev (P r)) : Ev (∀ r ∈ K, P r) := by
  refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
  obtain ⟨a, ha, hnear⟩ := hK.ultrafilter_le_nhds' (ultra.map (@r)) hr
  exact h a r ha hnear

lemma Equipped.gate {g : Fabric} (h : Equipped g) : Sector.Gate 0.202 g :=
  h.base.gate h.live (by constructor <;> norm_num)

lemma Tape.equipped {n p : ℕ} {g : ℝ → Fabric} (h : Tape n p g) (hn : 3 ≤ n)
    (r) : Equipped (g r) :=
  .of_cd hn (h.base r) (h.cd r)

namespace Ride

variable {n : ℕ} {p : Hy ℕ} {g gb : Hy Fabric} {d : Hy Corr} {seed : ℝ → Fabric}
  (h : Ride n p g gb d seed)

include h

lemma equipped (hn : 3 ≤ n) : Ev (Equipped g) := by
  have hle : (3 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  filter_upwards [h.base, h.cd] with i hb hc
  exact ⟨hb, hc.1.of_le hle⟩

lemma sector_match {τ : Hy ℝ} {u : ℝ} (ht : Tick (Cyl.shift p) τ u)
    (hs : Equipped (seed u)) :
    Sector.Match 0.202 (dilate (Real.exp τ) g) (d.dilate (Real.exp τ)) (seed u) :=
  ⟨hs.gate, X, Sector.stage_subset, (h.plus ht).toWeak⟩

lemma room [ChangeAPI] (hn : 2 ≤ n) (hr : ∀ u, HasRoom (ge (seed u))) :
    Ev (HasRoom (ge g)) := by
  obtain ⟨D, hd, ev⟩ := HasRoom.track (G := ge g) fun τ => by
    obtain ⟨u, t⟩ := exists_tick (Cyl.shift p) τ
    exact ⟨_, hr u, _, _, ((h.swim_e hn).plus t).toWeak,
      fun _ hx => lt_of_lt_of_le (by norm_num) hx.1⟩
  exact ev.mono fun he => ⟨D, hd, he⟩

variable [ChangeAPI] [TubeAPI] [FlashAPI]

lemma flash (hn : 3 ≤ n) (hs : ∀ u, Equipped (seed u))
    (hf : ∀ u, HasFlash (ge (seed u)) 0.137 0.183) :
    Ev (HasFlash (ge g) 0.137 0.183) := by
  have swim := h.swim_e (by omega)
  have tube : Ev (TubeE (ge g) univ) := (h.equipped hn).mono fun he => he.e
  obtain ⟨D, hd, ev⟩ := HasFlash.track (low := 0.137) (high := 0.183)
      tube fun τ => by
    obtain ⟨u, ht⟩ := exists_tick (Cyl.shift p) τ
    exact ⟨_, (hs u).e, hf u, (swim.plus ht).metric.tendstoLocallyUniformlyOn.mono
      (fun _ hz => sub_areaE hz.2)⟩
  exact ev.mono fun he => ⟨D, hd, he⟩

lemma release (hn : 3 ≤ n) (hs : ∀ u, Equipped (seed u))
    (hf : ∀ u, HasRelease (gi (seed u))) : Ev (HasRelease (gi g)) := by
  have swim := h.swim_i (by omega)
  have tube : Ev (TubeI (gi g) univ) := (h.equipped hn).mono fun he => he.i
  obtain ⟨D, hd, ev⟩ := HasRelease.track tube fun τ => by
    obtain ⟨u, ht⟩ := exists_tick (Cyl.shift p) τ
    exact ⟨_, (hs u).i, hf u, (swim.plus ht).metric.tendstoLocallyUniformlyOn.mono
      (fun _ hz => (mem_disk.mp hz.2).trans_lt (by norm_num [rim]))⟩
  exact ev.mono fun he => ⟨D, hd, he⟩

end Ride

section Home

variable [ChangeAPI] [TubeAPI] [FlashAPI] [Sector.API]
variable {H : Hall} {n : ℕ} {p : Hy ℕ} {g gb : Hy Fabric} {d : Hy Corr} {seed : ℝ → Fabric}

/-- Sector transfer using I sheet tracking (including corrected
tracking). -/
lemma Ride.openings {s : Hy Sheet} {s₀ : ℝ → Sheet}
    (h : Ride n p g gb d seed) (hn : 3 ≤ n) (hv : H.Valid)
    (hs : ∀ u, Equipped (seed u))
    (ha : ∀ u, ∃ P ξ, (s₀ u).Arena (gi (seed u)) P Sector.R ξ)
    (ho : ∀ u, H.Openings (seed u) (s₀ u))
    (hb : Ev (Cal.IBand s ∧ ∃ ξ, s.Arena (gi g) (Cyl.shift p) Sector.R ξ))
    (ht : Cadence.Tracks p g (backCorr .i gb g d) s seed s₀) :
    Ev (H.Openings g s) := by
  let c : Hy Corr := backCorr .i gb g d
  have hn' : 2 ≤ n := by omega
  have base : Sector.Base H.ρ H.rule H.locus := hv
  have hr := base.small
  have eq := h.equipped hn
  have gate := eq.mono fun he => he.gate
  have arena : Ev (∃ P ξ, s.Arena (gi g) P Sector.R ξ ∧ c.shift P = c) := by
    filter_upwards [hb, (h.swim_i hn').periodic_corr] with i hsb per
    obtain ⟨ξ, hx⟩ := hsb.2
    exact ⟨_, ξ, hx, per⟩

  -- I chamber sectors
  have win (τ : Hy ℝ) (u) (tick : Tick (Cyl.shift p) τ u) :
      Sheet.ArenaWindow Sector.R s (gi g) c τ (s₀ u) (gi (seed u)) := by
    obtain ⟨_, _, ha⟩ := ha u
    exact (ht τ u tick).arenaWindow ha
  have i := Sector.transfer_I c base.width base arena fun τ => by
    obtain ⟨u, t⟩ := exists_tick (Cyl.shift p) τ
    exact ⟨_, _, win τ u t, (ho u).wide, (ho u).sectors⟩

  -- Physical-coordinate transfer
  have round := Sector.transfer_round hr h.base fun τ => by
    obtain ⟨u, t⟩ := exists_tick (Cyl.shift p) τ
    exact ⟨_, h.base_seed u, (ho u).round, (h.plus t).metric⟩
  have cone := Sector.transfer_cone hr base.cont base.compact gate fun τ => by
    obtain ⟨u, t⟩ := exists_tick (Cyl.shift p) τ
    exact ⟨_, d.dilate (Real.exp τ), h.sector_match t (hs u), (ho u).cone⟩

  -- Pin transfer interacting with I: opposite tick times in the two
  -- windows; corrections linked in the inner region.
  have pin : Ev (Sector.Pin H.ρ H.locus 0.202 g s (gi g)) := by
    refine Sector.transfer_pin c d hr base.compact ?_ arena ?_
    · filter_upwards [hb, gate, h.base, h.live hn'] with j hsb hg hb hl
      refine ⟨hg, hb, fun t x => ?_, Sector.linked_backCorr hl.2 hl.1 _⟩
      exact le_trans (by norm_num) (hsb.1 t x).1.le
    · intro τ
      obtain ⟨u, t⟩ := exists_tick (Cyl.shift p) (-τ)
      have t' : Tick (Cyl.shift p) τ (-u) := by simpa only [neg_neg] using t.neg
      have m := h.sector_match t' (hs _)
      rw [h.even] at m
      exact ⟨_, _, m, h.base_seed u, win _ u t, (ho u).pin⟩

  have rel := h.release hn hs fun u => (ho u).release
  filter_upwards [i, round, cone, pin, rel] with j i r a b rel
  exact ⟨r, i.1, i.2, a, b, rel⟩

end Home

lemma Cycles.Valid.walkable [ChangeAPI] [TubeAPI] [FlashAPI] [Damping.CycleAPI]
    {c : Cycles} {b : Bool} {k J a S n N : ℕ} (v : c.Valid b k J a S)
    (hn : 3 ≤ n) (hk : N ≤ k) {p : Hy ℕ} {g gb : Hy Fabric} {corr : Hy Corr}
    {w : ℝ → Steer.Par} (h : ∀ u, w u ∈ c.K)
    (r : Ride n p g gb corr (fun u => (c.seed (w u)).1)) : Ev (Walkable N g) := by
  have n2 : 2 ≤ n := by omega
  have d := r.damped n2 fun u => (v.gentle_of_mem (h u)).damped
  have f := r.flash hn (fun u => v.equipped_of_mem (h u)) (fun u => (v.fine _ (h u)).flash)
  have room := r.room n2 fun u => (v.fine _ (h u)).room
  filter_upwards [d, f, room] with i hd hf hr
  exact ⟨hd.of_le hk, hf, hr⟩

namespace Playback

variable {c : Cycles} {n k : ℕ} {p : Hy ℕ} {g : Hy (ℝ → Fabric)} {b : Bool} {θ : Turf}
    (h : Playback n p g c) (v : c.Valid b k θ.G θ.a θ.S)
    (hn : θ.G + 5 ≤ n)

include h v hn

variable [ChangeAPI]

lemma walk [TubeAPI] [FlashAPI] [Damping.CycleAPI] {N : ℕ} (hk : N ≤ k) :
    Ev (∀ r ∈ Tuning.path, Walkable N (g r)) := by
  refine forall_compact isCompact_Icc fun a r _ hr => ?_
  obtain ⟨_, _, ride⟩ := h.rides a r hr
  exact v.walkable (by omega) hk (v.mem a) ride

lemma home [TubeAPI] [FlashAPI] [Damping.CycleAPI] [Sector.API]
    [Sheet.PoleAPI] [Sheet.TransferAPI] [Sheet.GentleTransferAPI] :
    Ev (∀ r ∈ Icc (-1) 1, Home c.hall θ p (g r)) := by
  refine forall_compact isCompact_Icc fun a r ha hr => ?_
  obtain ⟨_, _, ride⟩ := h.rides a r hr
  have staff := v.stave ha
  obtain ⟨s, src, sink, κ, β, k', voice, tracks⟩ := staff.transfer ride (by omega)
  have openers := ride.openings (by omega) v.hall (v.equipped a)
    (fun u => ⟨_, _, staff.arena u⟩) (v.openings ha)
    (voice.mono fun h => ⟨h.band, κ, h.arena⟩) tracks
  have damp := Cadence.damping staff.cycle (fun u => (v.rates ha u).softI.freq)
    (fun u => (v.rates ha u).softD.freq) ride (by omega)
  filter_upwards [damp, voice, openers] with i d vh op
  exact ⟨d.1, d.2, s, src, sink, κ, β, k', vh, op⟩

lemma dive :
    Tuning.Dive b θ.G (c.hall.cage b) c.hall.locus center
      (fun r u => ge (c.g r u)) (Cyl.shift p) (fun r => ge (g r)) areaE where
  large := v.large
  cage := v.hall.zone b
  sub := sub_areaE
  periodic r _ u := congrArg (fun a => ge (c.seed a).1) (v.periodic r u)
  steady r u _ := steady_back .e (v.good r u).smooth.fst.css
  seed_setup r u _ := (v.equipped r u).e
  seed_cont r u _ := (v.good r u).smooth.continuous_e v.budget
    ((v.continuous.tendsto (r,u)).mono_left nhdsWithin_le_nhds)
  course _ u hr := v.course hr u
  periods := .of_forall ⟨p, by simp [Cyl.shift]⟩
  setup := h.tape.mono fun t r _ => (t.equipped (by omega) r).e
  cont := by
    filter_upwards [h.tape] with i t r _
    have tw : TendsCOn 2 (𝓝[Tuning.path] r) g (g r) X := fun x hx =>
      ((t.of_le (show 2 ≤ n by omega)).cont r x hx).filter_mono nhdsWithin_le_nhds
    exact fun z _ => tendsCOn_back (by decide) tw .e z trivial
  swim r a _ _ hr := by
    obtain ⟨_, _, ride⟩ := h.rides a r hr
    exact ⟨_, (ride.swim_e (by omega)).of_le hn⟩

open Cal

/-- Geometric transfer throughout access and crossing yields an
actual path with the raw crossing properties at this farm. -/
theorem crossing [TubeAPI] [FlashAPI] [Damping.CycleAPI] [Sector.API]
    [Sheet.PoleAPI] [Sheet.TransferAPI] [Sheet.GentleTransferAPI] [Tuning.DiveAPI]
    [Damping.TransferAPI] [SiteCore] [HeaderIntro]
    {N : ℕ} (hk : N ≤ k) (hN : N ≤ n) (hl : 101 * θ.M ≤ N)
    (farm : ∀ anchor, (c.hall.farm b θ anchor).Valid)
    (dwell : ∀ {φ s}, Header φ 0.202 s → Render.Reg (cut 0.202) s.p s.g → Dwells φ 0.202 s) :
    Ev (TwinReach (c.hall.zone b θ) ⟨g (-4), center⟩ p →
      Crossing N (c.hall.farm b θ (g (-4)))) := by
  obtain ⟨δ, hd, cross⟩ := (h.dive v hn).crosses
  filter_upwards [h.tape, h.walk v hn hk, h.home v hn, cross] with i t w home hc
  exact (t.of_le hN).crossing dwell hl (farm _) w home hd hc

end Playback

end

/-!
## The anchor edge under playback

At the anchor the model cycle is constant, a strict-edge geometry.
Here the strict repetition theorem is enough; we transfer clearance,
and record tracking for continuation of the caps in Rg.
-/

open Set Filter Ultra Cyl World Geometry Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

structure AnchorShadow (J : ℕ) (g : Hy Fabric) (g₀ : Fabric) : Prop where
  lite : Lite uf (fun _ => met g) (met g₀) X
  strict : Ev (StrictEdge (ge g) rim stop J)
  band : Ev ((horizon g).InShell 0.136 0.183)
  clear : Ev (Clearance (ge g) (horizon g).gap center)
  track : ∃ c : Hy Corr,
    Weak uf (fun _ => ge g) (@c) (ge g₀) areaE ∧
    Sheet.Tracks 1 ((horizon g).corrected c) 0 (horizon g₀)

private lemma all_times {k : ℕ∞ω} {s : Hy Sheet} {s₀ : Sheet} {P : ℝ}
    (hp : 0 < P) (hshift : ∀ a, 0 < a → s₀.shift a = s₀)
    (ht : ∀ i : Hy ℤ, Sheet.Tracks k s (i * P) s₀)
    (τ : Hy ℝ) : Sheet.Tracks k s τ s₀ := by
  obtain ⟨u, hu, i, hi⟩ := exists_tick_unit P τ
  have ha : Near (𝓝 (u * P)) (τ - i * P) := by
    simpa only [Near, sub_mul, div_mul_cancel₀ _ hp.ne'] using hi.tendsto.mul_const P
  have e : s₀.shift (u * P) = s₀ := by
    rcases (mul_nonneg hu.1 hp.le).eq_or_lt with he | hl
    · rw [← he, Sheet.shift_zero]
    · exact hshift _ hl
  simpa only [sub_add_cancel, e] using (ht i).shift ha

private lemma band_of_tracks {s : Hy Sheet} {s₀ : Sheet} {a b : ℝ}
    (hc : Ev s.Canonical)
    (ht : ∀ τ : Hy ℝ, Sheet.Tracks 0 s τ s₀)
    (h : s₀.InShell a b) :
    Ev (∀ t x, s.r t x ∈ Ioo a b) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun x => ?_
  have ha : Ev (angle x ∈ {y : V 3 | rad y = 1}) := .of_forall (rad_angle _)
  obtain ⟨y, hy, ny⟩ := (isCompact_rad_eq 1).ultrafilter_le_nhds'
    (ultra.map (fun _ : UIdx => angle x)) ha
  have st : Near (𝓝 (s₀.state (0, y))) (s.state (t, x)) := by
    refine ((ht t).near hy (s := 0) (s₀ := 0) (x := angle x) tendsto_const_nhds ny).tendsto.congr' ?_
    filter_upwards [hc] with i he
    rw [zero_add, he]
  exact st.tendsto.fst_nhds.eventually (Ioo_mem_nhds (h.bounds 0 y).1 (h.bounds 0 y).2)

namespace AnchorModel

variable {k J : ℕ} {y : Render.Seed} (a : AnchorModel k J y)
include a

lemma band' : (horizon y.1).InShell 0.136 0.183 :=
  ⟨fun s x => Ioo_subset_Ioo (by norm_num) (by norm_num) (a.band.bounds s x), a.band.face⟩

lemma inside : (horizon y.1).InRegion areaE := by
  intro s x hx
  show 0.112 < rad (sp _)
  have v : (horizon y.1).Valid (ge y.1) := a.strict.toValid
  rw [Sheet.sp_pt, v.rad_phase]
  exact lt_trans (by norm_num) (a.band.bounds s x).1

end AnchorModel

section Track

variable [EdgeFacts] [EdgeTransfer] [ClearanceAPI]
variable {k J : ℕ} {p : Hy ℕ} {g : Hy Fabric} {c : Hy Corr} {y : Render.Seed}

lemma anchorTrack
    (h : Swim (J+5) (Cyl.shift p) (ge g) c (fun _ => ge y.1) areaE)
    (lite : Lite uf (fun _ => met g) (met y.1) X)
    (setup : Ev (Geometry.Setup (ge g) rim stop))
    (seed : EdgeSetup (ge y.1) (Real.log 2) rim stop J)
    (steady : SteadyMetric (ge y.1))
    (a : AnchorModel k J y) :
    AnchorShadow J g y.1 := by
  have edge : (horizon y.1).Edge (ge y.1) rim stop := a.strict.toEdge
  have weak (τ : Hy ℝ) : Weak uf (fun _ => Bichar.shift τ (ge g))
      (fun _ => c.shift τ) (ge y.1) areaE := by
    obtain ⟨_, t⟩ := exists_tick (Cyl.shift p) τ
    exact (h.plus t).toWeak
  have rep : EdgeRepeat (ge g) (Cyl.shift p) c (ge y.1) (Real.log 2) rim stop J := by
    refine ⟨seed, ?_, .of_forall ⟨p, by simp [Cyl.shift]⟩, h.periodic_corr, ?_,
      fun _ => ⟨_, sub_areaE, weak _⟩⟩
    · filter_upwards [setup, h.pos, h.periodic, h.regular] with i hs hp per reg
      exact ⟨hp, per, seed.inner, hs, seed.large, fun _ hx => (reg _ (sub_areaE hx)).1⟩
    · exact (h.of_le (by omega : J+4 ≤ J+5)).regular.mono
        fun r _ hx => (r _ (sub_areaE hx)).2

  -- Strict-edge repetition, and tracking at arbitrary windows.
  obtain ⟨strict, tracking⟩ := rep.repeating.strict a.strict
  have shift (t) (ht : 0 < t) : (horizon y.1).shift t = horizon y.1 :=
    (edge.periodic ht (steady t)).sheet
  have ordinary := all_times seed.pos shift tracking.ordinary
  have tracks := all_times seed.pos shift tracking.tracks
  refine ⟨lite, strict, ?_, ?_, c, ?_, tracks 0⟩

  -- Band
  · have hr := band_of_tracks (strict.mono fun e => e.canonical) ordinary a.band'
    filter_upwards [hr, strict] with i hr he
    exact ⟨hr, he.face⟩
  -- Clearance windows
  · refine Clearance.tracks (P := Cyl.shift p) c setup (strict.mono fun e => e.toEdge) ?_ ?_
    · filter_upwards [strict, h.pos, h.periodic] with i he hp per
      exact he.toEdge.periodic hp per
    · intro τ
      exact ⟨_, _, _, ⟨edge.toValid, a.inside, weak τ⟩,
        (weak τ).metric.tendstoLocallyUniformlyOn.mono sub_areaE, tracks τ, seed.setup,
        edge.toInShell, ⟨_, edge.periodic seed.pos seed.period⟩,
        fun i hi => a.strict.strict i (by omega), a.clearance⟩
  -- Comparison at zero
  · simpa only [Bichar.shift_zero, Corr.shift_zero] using weak 0

end Track

lemma Playback.anchor [ChangeAPI] [EdgeFacts] [EdgeTransfer] [ClearanceAPI]
    {c : Cycles} {n k J a S : ℕ} {p : Hy ℕ} {g : Hy (ℝ → Fabric)} {b : Bool}
    (h : Playback n p g c) (v : c.Valid b k J a S)
    (hn : J + 5 ≤ n) :
    AnchorShadow J (g (-4)) (c.seed c.start).1 := by
  obtain ⟨_, _, ride⟩ := h.rides (-4) (-4) tendsto_const_nhds
  rw [funext v.at_start] at ride
  have eq := v.equipped (-4) 0
  rw [v.at_start] at eq
  have sm := (v.good (-4) 0).smooth
  rw [v.const] at sm
  have steady := steady_back .e sm.fst.css
  refine anchorTrack ((ride.of_le hn).swim_e (by omega)) ride.plus_zero.toLite
    ((ride.equipped (by omega)).mono fun e => e.e) ?_ steady v.anchor
  refine ⟨Real.log_pos (by norm_num), steady _, by norm_num [rim], eq.e, v.large, ?_⟩
  have cd := (sm.of_le v.budget).fst.isCd
  exact fun _ _ => (contDiff_back (WithTop.coe_le_coe.mpr le_top)
    (fun _ hx => (cd.contDiffAt hx).contDiffWithinAt) .e).contDiffAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
