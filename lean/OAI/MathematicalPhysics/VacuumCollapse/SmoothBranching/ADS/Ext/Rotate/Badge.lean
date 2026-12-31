module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Pen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Paired
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotTheory

/-!
# Pairing spots for symmetry

Starting from a matched pair of snapshots, we pair the spots on the two
sides, for points in the region of interest. This also gives compatibility
of phase charges and of nearby readings (including the badges).
Sample positions in a write lie in the prescribed sample sets.

We also give the algebra for relating actual emissions. The premise is
base-level waveform pairing, along with pairing program usage when active.
Eg., a transaction's program can select arbitrary places on the ruling; we
use slope matching and `InkMatch`, or both inks zero, for its samples.
Then we handle waveform and modulation factors and grading to pair the
total at one degree in the expansion (`emit_pair`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option backward.split false

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc
open DSL Stave
open scoped Matrix

variable [Zoom]

open Pen

variable {k : Key} {r : Gear} {s : Staff} {U : Set K4}
  {p : Snap s K} {e : Bool} {i : s.Lane} {q : Spot}

/-! ## Sample sets -/

theorem hasSpotAPI [SpotTheory] (h : p.Ready k) : ∃ r, p.SpotAPI k r := by
  rcases h with ⟨_, _, r, _, P, _, v, h, rfl⟩
  exact ⟨r, (SpotTheory.family h.aligned.badged h.mill h.good.stave).at_snap v⟩

theorem Flash.of_face {s : Stave K} {z a} (h : s.Face e z a) : Flash (s.wing e) a := by
  constructor
  · by_contra! hl
    apply h.shine
    refine ⟨1 / 10, by norm_num, ?_⟩
    rw [map_div₀, map_one, map_ofNat]
    linarith only [hl]
  · by_contra! hl
    apply h.canvas
    refine ⟨1 / 10, by norm_num, ?_⟩
    rw [map_div₀, map_one, map_ofNat]
    linarith only [hl]

theorem offsets_of_int {s : Stave K} {z z' : K}
    (h : z ∈ offsets s) (hI : IntK (z' - z)) : z' ∈ offsets s := by
  unfold offsets at *
  cases ht : s.tiled
  · exact Set.mem_univ _
  · rw [ht] at h
    obtain ⟨m, hm, hl⟩ := h
    exact ⟨_, hI.add hm, by rwa [show z' - (z' - z + m) = z - m by abel]⟩

omit [Zoom] in
theorem pay_pitch : k.w 20000 < k.w 44999 :=
  lt_of_lt_of_le (lt_mul_of_one_lt_left (k.pos _) (one_lt_pow₀ (by norm_num) (by decide)))
    (k.gap 20000 44999 (by decide) (by decide))

theorem offsets_of_face_high (api : p.SpotAPI k r) (hf : p.face e q) {z : K}
    (h : High (k.w 20000) (z - q.z)) : z ∈ offsets p.stave := by
  have hb := (api.face hf).band
  rw [offsets, api.rich.tiled, api.rich.port]
  unfold Gear.band at hb
  split at hb
  · rename_i ht
    rw [ht]
    obtain ⟨m, hm, hl, hr⟩ := hb
    have val := api.rich.valid
    have low := val.port_low.mono <|
      val.offset_le.trans <| api.badged.b.trans (k.mono (Nat.zero_le 20000))
    have h' := (h.add h).add (h.add h)
    have h'' := h'.abs_lt low
    rw [abs_of_pos val.port_pos, abs_lt] at h''
    refine ⟨m, hm, ?_, ?_⟩
    · linarith only [h''.1, hl]
    · linarith only [h''.2, hr]
  · rename_i ht
    rw [Bool.eq_false_iff.mpr ht]
    exact Set.mem_univ _

theorem offsets_of_face [SpotTheory] (h : p.Ready k) (hf : p.face e q) :
    q.z ∈ offsets p.stave := by
  obtain ⟨_, api⟩ := hasSpotAPI h
  exact offsets_of_face_high api hf (by rw [sub_self]; exact .zero)

theorem l0_high [SpotTheory] (h : p.Ready k) (hl : (p.wing e).Lit q.a) (i : s.Lane) :
    High (k.w 20000) ((p.badge e i q).l0 - q.l) := by
  obtain ⟨_, api⟩ := hasSpotAPI h
  exact (api.payment hl i).l0_sub.high pay_pitch

theorem sample_high (api : p.SpotAPI k r) (hf : p.face e q) (i : s.Lane) :
    High (k.w 20000) ((p.sample e i q).1 - q.z) ∧
    High (k.w 20000) ((p.sample e i q).2.1 - q.l) := by
  simp only [Snap.sample]
  split
  · simp only [Spot.l, sub_self]
    exact ⟨.zero, .zero⟩
  · have ha := api.payment (api.face hf).lit i
    exact ⟨ha.z0_sub.high pay_pitch, ha.l0_sub.high pay_pitch⟩

theorem offsets_record [SpotTheory] (h : p.Ready k) (hf : p.face e q) (i : s.Lane) :
    (p.record e i q).take.1 ∈ offsets p.stave := by
  obtain ⟨_, api⟩ := hasSpotAPI h
  exact offsets_of_face_high api hf (sample_high api hf i).1

theorem samples_record [SpotTheory] (h : p.Ready k) (hx : p.hit e q ∈ U)
    (hf : p.face e q) (hn : (p.record e i q).flare ≠ 0) :
    (p.record e i q).take.2 ∈ Samples (k.w 20000) (offsets p.stave) U (p.wing e) := by
  obtain ⟨_, api⟩ := hasSpotAPI h
  exact ⟨q.a, _, offsets_of_face h hf, .of_face hf, hx,
    _, (sample_high api hf i).2, (api.badge ..).lit hn, rfl⟩

theorem centers_record [SpotTheory] (h : p.Ready k) (hx : p.hit e q ∈ U)
    (hf : p.face e q) (hs : s.solo i = true) :
    (p.record e i q).take.2 ∈ Centers (offsets p.stave) U (p.wing e) :=
  ⟨q.a, _, offsets_of_face h hf, .of_face hf, hx, by simp [Snap.record, Snap.sample, hs]⟩

theorem samples_of_record [SpotTheory] {g : Glyph}
    (h : p.Ready k) (hx : p.hit e q ∈ U) (hf : p.face e q)
    (hm : g.Matches (p.record e i q)) (hn : g.flare ≠ 0) :
    g.take.1 ∈ offsets p.stave ∧
    g.take.2 ∈ Samples (k.w 20000) (offsets p.stave) U (p.wing e) := by
  rw [hm.pos hn]
  exact ⟨offsets_of_int (offsets_record h hf i) (hm.offset hn),
    samples_record h hx hf (hm.flare ▸ hn)⟩

/-! ## Pairing -/

variable {p' : Snap s K} {e' : Bool} {q' : Spot}
  {φ : Map} {flip full : Bool} {h : SnapMatch φ U flip full k p p'}

/-- Patch-level pairing, also used along the hinge movement. -/
structure SpotPair (h : SnapMatch φ U flip full k p p') (e e' : Bool)
    (q q' : Spot) : Prop where
  swap : e' = xor e flip
  z : q'.z = q.z
  t : q'.t = q.t
  mem : p.hit e q ∈ U
  halo : Paired (k.w 20000) p.mill.ratio φ.iso (p.wing e) (p'.wing e') q.a q'.a
  near (i : s.Lane) : High (k.w 20000) ((p.badge e i q).l0 - q.l)

/-- Pairing at roots. -/
structure RootPair (h : SnapMatch φ U flip full k p p') (e e' : Bool)
    (q q' : Spot) : Prop extends SpotPair h e e' q q' where
  face : p.face e q
  bridge : BridgePair (k.w 20000) p.mill.ratio U φ.iso full
    (p.wing e) (p'.wing e') q.z q.a q'.a

theorem SnapMatch.offset (h : SnapMatch φ U flip full k p p') (z) :
    p'.stave.offset z = p.stave.offset z := by
  simp only [Stave.offset, h.stave.tiled, h.stave.port]

private theorem face_iff_aux (h : SnapMatch φ U flip full k p p') (hz : q'.z = q.z)
    (m : Patch p.mill.ratio φ.iso (p.wing e) (p'.wing e') q.a q'.a) :
    p'.face e' q' ↔ p.face e q := by
  have eh : p'.stave.offset q'.z = p.stave.offset q.z := by rw [hz, h.offset]
  constructor
  · intro hf
    exact ⟨⟨m.shine ▸ hf.shine, eh ▸ hf.offset⟩, m.canvas ▸ hf.canvas⟩
  · intro hf
    exact ⟨⟨m.shine.symm ▸ hf.shine, eh.symm ▸ hf.offset⟩, m.canvas.symm ▸ hf.canvas⟩

theorem face_light [SpotTheory] (hp : p.Ready k) (hf : p.face e q) :
    (p.wing e).chart.light q.a = 1 := by
  obtain ⟨_, api⟩ := hasSpotAPI hp
  exact (api.face hf).light

theorem face_near [SpotTheory] (hp : p.Ready k) (hf : p.face e q) (i) :
    High (k.w 20000) ((p.badge e i q).l0 - q.l) := by
  obtain ⟨_, api⟩ := hasSpotAPI hp
  exact l0_high hp (api.face hf).lit i

theorem wing_smooth [SpotTheory] (hp : p.Ready k) (e) :
    ∃ r, (p.wing e).Smooth r := by
  obtain ⟨_, api⟩ := hasSpotAPI hp
  exact ⟨_, (api.rich.pen e).smooth⟩

namespace SnapMatch
variable [SpotTheory] (h) (swap : e' = xor e flip)
include swap

theorem root_left (hf : p.face e q) (hm : p.hit e q ∈ U) : ∃ q', RootPair h e e' q q' := by
  subst e'
  obtain ⟨b, g⟩ := (h.stave.wing e).left (offsets_of_face h.left hf) (.of_face hf) hm
  exact ⟨(q.z, b, q.t), ⟨rfl, rfl, rfl, hm, g.here, face_near h.left hf⟩, hf, g⟩

theorem root_right (hf : p'.face e' q') (hm : φ.iso.symm.pos (p'.hit e' q') ∈ U) :
    ∃ q, RootPair h e e' q q' := by
  subst e'
  obtain ⟨a, g⟩ := (h.stave.wing e).right (h.stave.offsets_eq ▸ offsets_of_face h.right hf)
    (.of_face hf) hm
  have hl : p.face e (q'.z, a, q'.t) :=
    (face_iff_aux (q := (q'.z, a, q'.t)) (q' := q') h rfl g.here.patch).mp hf
  exact ⟨(q'.z, a, q'.t), ⟨rfl, rfl, rfl, g.here.patch.mem_iff.mp hm,
    g.here, face_near h.left hl⟩, hl, g⟩

end SnapMatch

namespace SpotPair
variable (m : SpotPair h e e' q q')
include m

theorem patch : Patch p.mill.ratio φ.iso (p.wing e) (p'.wing e') q.a q'.a := m.halo.patch

theorem face_iff : p'.face e' q' ↔ p.face e q := face_iff_aux h m.z m.patch

theorem ruling : q'.r = q.r := m.patch.ruling

theorem hit : p'.hit e' q' = φ.iso.pos (p.hit e q) := by
  rw [Snap.hit, m.z, m.patch.hit]; rfl

theorem hinge : (p'.wing e').hinge q'.a = (p.wing e).hinge q.a := m.patch.hinge

theorem fringe : (p'.wing e').fringe q'.a = (p.wing e).fringe q.a := by
  simp only [Wing.fringe, m.patch.canvas]

theorem shine : (p'.stave.wing e').shine q'.l = (p.stave.wing e).shine q.l := m.patch.shine

theorem shutter :
    p'.stave.shutter e' q'.z q'.l = p.stave.shutter e q.z q.l := by
  simp only [Stave.shutter, m.z, h.offset, m.shine]

theorem glow :
    p'.stave.glow e' q'.z q'.l = p.stave.glow e q.z q.l := by
  simp only [Stave.glow, m.z, h.offset, m.shine]

theorem taper :
    p'.stave.taper e' q'.z q'.a = p.stave.taper e q.z q.a :=
  congrArg₂ _ m.shutter m.fringe

section
variable [SpotTheory] [ArcTheory]

theorem mesh : (p'.wing e').mesh q'.l = (p.wing e).mesh q.l := by
  obtain ⟨_, he⟩ := wing_smooth h.left e
  exact m.halo.mesh he

theorem frame (δ) :
    (p'.wing e').frame δ q'.z q'.a = φ.iso.m * (p.wing e).frame δ q.z q.a := by
  obtain ⟨_, he⟩ := wing_smooth h.left e
  rw [m.z, m.halo.frame he]

theorem screen (δ) :
    (p'.wing e').screen p'.nom δ q'.z q'.a = (p.wing e).screen p.nom δ q.z q.a := by
  obtain ⟨_, he⟩ := wing_smooth h.left e
  rw [m.z, m.halo.screen he h.nom δ m.mem]

end

end SpotPair

theorem hinge_mem [SpotTheory] (hp : p.Ready k) (e) (a) :
    (p.wing e).hinge a ∈ Set.Icc 0 1 := by
  obtain ⟨_, api⟩ := hasSpotAPI hp
  exact (api.rich.wing e).aperture.hinge a

namespace RootPair
variable (m : RootPair h e e' q q')
include m

theorem face' : p'.face e' q' := m.face_iff.mpr m.face

theorem slide {ruling} (hr : Trail (p.wing e) q.a ruling ∨ Trail (p'.wing e') q'.a ruling) :
    SpotPair h e e' (q.slide ruling) (q'.slide ruling) :=
  let g := m.bridge.trail hr
  ⟨m.swap, m.z, m.t, g.1, g.2, m.near⟩

theorem hinge_slide [SpotTheory] (ruling) :
    (p'.wing e').hinge (q'.slide ruling).a = (p.wing e).hinge (q.slide ruling).a := by
  -- Even off trail if hinges in [0,1].
  by_cases g : Trail (p.wing e) q.a ruling ∨ Trail (p'.wing e') q'.a ruling
  · exact (m.slide g).hinge
  obtain ⟨g₁, g₂⟩ := not_or.mp g
  have h₁ := hinge_mem h.left e (q.slide ruling).a
  have h₂ := hinge_mem h.right e' (q'.slide ruling).a
  rcases le_total q.r ruling with hr | hr
  · have hr' : q'.r ≤ ruling := m.ruling.symm ▸ hr
    exact (h₂.2.eq_or_lt.resolve_right fun a => g₂ (.inl ⟨hr', a⟩)).trans
      (h₁.2.eq_or_lt.resolve_right fun a => g₁ (.inl ⟨hr, a⟩)).symm
  · have hr' : ruling ≤ q'.r := m.ruling.symm ▸ hr
    exact (h₂.1.eq_or_lt.resolve_right fun a => g₂ (.inr ⟨hr', a⟩)).symm.trans
      (h₁.1.eq_or_lt.resolve_right fun a => g₁ (.inr ⟨hr, a⟩))

end RootPair

/-! ## Clocks -/

theorem wing_sign_int (e : Bool) : IntK (Wing.sign e) := by
  cases e
  · exact .one
  · exact IntK.one.neg

theorem wing_sign_xor (a b : Bool) :
    Wing.sign (xor a b) = Wing.sign a * (Wing.sign b : K) := by
  cases a <;> cases b <;> simp [Wing.sign]

theorem Shift.int {t t'} (s : Shift flip t t') :
    IntK (t' - Wing.sign flip * t) := by
  cases flip
  · have he : t' = t := congrFun (mirror_false.mp s) 0
    simp [he, Wing.sign]
  · rcases mirror_true.mp s with h | h
    · have he : t' = -t := congrFun h 0
      simp [he, Wing.sign]
    · have he : t' = 1 - t := congrFun h 0
      simp [he, Wing.sign]

theorem int_sign_iff (flip) {x : K} :
    IntK (Wing.sign flip * x) ↔ IntK x := by
  cases flip <;> simp [Wing.sign]
  exact ⟨fun h => by simpa only [neg_neg] using h.neg, IntK.neg⟩

theorem int_shift {x y : K} (h : IntK (x - y)) : IntK x ↔ IntK y :=
  ⟨fun hx => by simpa only [sub_sub_cancel] using hx.sub h,
    fun hy => by simpa only [sub_add_cancel] using h.add hy⟩

namespace SpotPair
variable (m : SpotPair h e e' q q') {ct ct' : K}
include m

theorem clkT : IntK (p'.clkT e' q' - Wing.sign flip * p.clkT e q) := by
  have he : (Wing.sign e' : K) = Wing.sign e * (Wing.sign flip : K) := by
    rw [m.swap, wing_sign_xor]
  simp only [Snap.clkT, Spot.l, m.z]
  convert ((wing_sign_int e').mul m.patch.theta).neg using 1
  rw [he]
  ring

theorem clkM : IntK (p'.clkM e' q' - p.clkM e q) := by
  simp only [Snap.clkM, Spot.l, m.z, m.t, h.mill]
  convert (m.patch.mask q.z).neg using 1
  abel

theorem clkT_iff (s : Shift flip ct ct') :
    IntK (ct' - p'.clkT e' q') ↔ IntK (ct - p.clkT e q) := by
  refine (int_shift ?_).trans (int_sign_iff flip)
  rw [mul_sub]
  convert s.int.sub m.clkT using 1
  abel

theorem clkM_iff (cm) : IntK (cm - p'.clkM e' q') ↔ IntK (cm - p.clkM e q) := by
  apply int_shift
  convert m.clkM.neg using 1
  abel

theorem hit_iff (x) : φ.iso.pos x = p'.hit e' q' ↔ x = p.hit e q := by
  rw [m.hit]
  exact ⟨fun e => by rw [← φ.iso.pos_symm_pos x, e, Iso.pos_symm_pos], congrArg _⟩

theorem fit_iff (s : Shift flip ct ct') (x cm) :
    p'.fit e' (φ.iso.pos x) ct' cm q' ↔ p.fit e x ct cm q := by
  rw [Snap.fit, Snap.fit, m.hit_iff, m.clkT_iff s, m.clkM_iff]

end SpotPair

/-! ## Badges -/

open SlotAperture

theorem cfrac_add_eq (x : K) {y : K} (hy : IntK y) : cfrac (x + y) = cfrac x := by
  have floor (a : K) : (a + y).floor = a.floor + y := by
    apply le_antisymm
    · rw [← sub_le_iff_le_add, ((IntK.floor _).sub hy).le_floor_iff,
        sub_le_iff_le_add]
      exact K.floor_le _
    · exact ((IntK.floor _).add hy).le_floor_iff.mpr (add_le_add_left (K.floor_le _) _)
  rw [cfrac, add_right_comm, floor, cfrac, add_sub_add_right_eq_sub]

theorem cfrac_add_eq_of {x y : K} (hx : IntK (x - y)) (c) :
    cfrac (x + c) = cfrac (y + c) := by
  rw [show x + c = (y + c) + (x - y) by abel, cfrac_add_eq _ hx]

namespace SpotPair
variable (m : SpotPair h e e' q q') (i : s.Lane)
include m

theorem frac (j c) : cfrac ((p'.wing e').knit q'.l j + c) = cfrac ((p.wing e).knit q.l j + c) :=
  cfrac_add_eq_of (m.patch.knit j) c

theorem v : (p'.badge e' i q').v = (p.badge e i q).v := by
  simp only [Snap.badge, Badge.read, m.t, h.mill]

theorem v0 : (p'.badge e' i q').v0 = (p.badge e i q).v0 := by
  simp only [Snap.badge, Badge.read, m.t, h.mill]

theorem psi : (p'.badge e' i q').psi = (p.badge e i q).psi := by
  simp only [Snap.badge, Badge.read, m.t, h.mill]

theorem trust : (p'.badge e' i q').trust = (p.badge e i q).trust := by
  simp only [Snap.badge, Badge.read, m.t, h.mill, SlotAperture.trust, m.frac]

theorem badge_r : (p'.badge e' i q').r = (p.badge e i q).r := by
  simp only [Snap.badge, Badge.read, m.t, h.mill, trim, m.frac]

theorem ok_iff : (p'.badge e' i q').OK ↔ (p.badge e i q).OK := by
  constructor
  · intro h
    exact ⟨m.trust i ▸ h.trust, m.v i ▸ h.v, m.badge_r i ▸ h.r⟩
  · intro h
    exact ⟨(m.trust i).symm ▸ h.trust, (m.v i).symm ▸ h.v, (m.badge_r i).symm ▸ h.r⟩

theorem live_iff : p'.live e' i q' ↔ p.live e i q := and_congr m.face_iff (m.ok_iff i)

theorem badge_taper : (p'.badge e' i q').taper = (p.badge e i q).taper := by
  simp only [Badge.taper, m.trust, m.v, m.badge_r]

theorem badge_glow : (p'.badge e' i q').glow = (p.badge e i q).glow := by
  simp only [Badge.glow, m.trust, m.v, m.badge_r]

variable [SpotTheory] [ArcTheory]

theorem l0_sub : (p'.badge e' i q').l0 - q'.l = (p.badge e i q).l0 - q.l := by
  have e (l v : Launch K) : l - v - l = -v := by abel
  simp only [Snap.badge, Badge.read, m.t, h.mill, trim, m.frac, m.mesh, e]

theorem l0_add :
    q'.a.1 + ((p.badge e i q).l0 - q.l) = (p'.badge e' i q').l0 := by
  rw [← m.l0_sub, Spot.l, add_sub_cancel]

theorem l0_patch :
    Patch p.mill.ratio φ.iso (p.wing e) (p'.wing e')
      ((p.badge e i q).l0, q.r) ((p'.badge e' i q').l0, q'.r) := by
  have hm := m.halo.halo ((m.near i).pair High.zero)
  have he (a : Coord K) (l : Launch K) : a + (l, 0) = (a.1 + l, a.2 + 0) := rfl
  rw [he, he, m.l0_add, Spot.l, add_sub_cancel, add_zero, add_zero] at hm
  exact hm

omit m [SpotTheory] [ArcTheory] in
private theorem z0_def (p : Snap s K) (e i q) :
    (p.badge e i q).z0 =
      q.z + ((p.wing e).theta (p.badge e i q).l0 - (p.wing e).theta q.l) := rfl

theorem z0 : (p'.badge e' i q').z0 = (p.badge e i q).z0 := by
  rw [z0_def, z0_def, m.z]
  have hm := m.halo.theta_shift (m.near i)
  rw [m.l0_add, Spot.l, add_sub_cancel] at hm
  exact congrArg (_ + ·) hm

theorem mix : p'.mix e' i q' = p.mix e i q := by
  have hp := (m.l0_patch i).p
  have hq := (m.l0_patch i).q
  dsimp only at hp hq
  simp only [Snap.mix, h.mill, m.v0, hp, hq]

theorem weights : p'.weights e' i q' = p.weights e i q := by
  simp only [Snap.weights, h.mill, m.mix]

theorem u_sub (z) :
    (p'.wing e').u q.z q'.l - (p'.wing e').u z (p'.badge e' i q').l0 =
    (p.wing e).u q.z q.l - (p.wing e).u z (p.badge e i q).l0 := by
  have hm := m.halo.u_shift (m.near i) z
  rw [m.l0_add, Spot.l, add_sub_cancel] at hm
  have hc := m.halo.u_shift High.zero q.z
  rw [add_zero, add_zero] at hc
  have hr := congrArg₂ (· - ·) hc hm
  simpa only [sub_sub_sub_cancel_right, Spot.l] using hr

theorem travel (v) : p'.travel e' i v q' = p.travel e i v q := by
  have hl (j) : q'.l j - (p'.badge e' i q').l0 j = q.l j - (p.badge e i q).l0 j := by
    simpa only [Pi.sub_apply, neg_sub] using congrArg Neg.neg (congrFun (m.l0_sub i) j)
  simp only [Snap.travel, h.mill, m.z, m.z0, m.u_sub, hl, m.patch.w]

theorem phases : p'.phases e' i q' = p.phases e i q := by
  funext j
  simp only [Snap.phases, h.mill, m.weights, m.travel]

theorem phase (c) : p'.phase e' i c q' = p.phase e i c q := by
  simp only [Snap.phase, m.phases]

theorem copy (c) : p'.copy e' i c q' = p.copy e i c q := by
  rw [Snap.copy, Snap.copy, m.phase]

theorem rep (j) : p'.rep e' i j q' = p.rep e i j q := m.copy i _

theorem sample_offset : (p'.sample e' i q').1 = (p.sample e i q).1 := by
  simp only [Snap.sample]
  split
  · exact m.z
  · exact m.z0 i

end SpotPair

/-! ## Footprints -/

namespace SnapMatch
variable [SpotTheory] (h) (swap : e' = xor e flip) {x : K4} (hx : x ∈ U) {ct ct' : K}
  (sh : Shift flip ct ct')
include h hx sh

include swap in
theorem maskFoot :
    p'.maskFoot e' (φ.iso.pos x) ct' ↔ p.maskFoot e x ct := by
  constructor
  · rintro ⟨q', he, ht, hf⟩
    obtain ⟨q, m⟩ := h.root_right swap hf (by rwa [← he, Iso.pos_symm_pos])
    exact ⟨q, (m.hit_iff _).mp he, (m.clkT_iff sh).mp ht, m.face⟩
  · rintro ⟨q, rfl, ht, hf⟩
    obtain ⟨q', m⟩ := h.root_left swap hf hx
    exact ⟨q', m.hit.symm, (m.clkT_iff sh).mpr ht, m.face'⟩

include swap in
theorem hardFoot (i cm) :
    p'.hardFoot e' i (φ.iso.pos x) ct' cm ↔ p.hardFoot e i x ct cm := by
  constructor
  · rintro ⟨q', he, hl⟩
    obtain ⟨q, m⟩ := h.root_right swap hl.1 (by rwa [← he.1, Iso.pos_symm_pos])
    exact ⟨q, (m.fit_iff sh ..).mp he, (m.live_iff _).mp hl⟩
  · rintro ⟨q, he, hl⟩
    obtain ⟨q', m⟩ := h.root_left swap hl.1 (by rwa [← he.1])
    exact ⟨q', (m.fit_iff sh ..).mpr he, (m.live_iff _).mpr hl⟩

theorem maskFace :
    p'.maskFace (φ.iso.pos x) ct' ↔ p.maskFace x ct := by
  constructor
  · rintro ⟨e', he⟩
    exact ⟨xor e' flip, (h.maskFoot (by simp) hx sh).mp he⟩
  · rintro ⟨e, he⟩
    exact ⟨_, (h.maskFoot rfl hx sh).mpr he⟩

theorem hardFace (j cm) :
    p'.hardFace j (φ.iso.pos x) ct' cm ↔ p.hardFace j x ct cm := by
  constructor
  · rintro ⟨e', i, hi, he⟩
    exact ⟨xor e' flip, i, hi, (h.hardFoot (by simp) hx sh ..).mp he⟩
  · rintro ⟨e, i, hi, he⟩
    exact ⟨_, i, hi, (h.hardFoot rfl hx sh ..).mpr he⟩

end SnapMatch

/-! ## Comparing sample values -/

/-- Pairing on active writes. -/
structure SampleHit (φ : Map) (f f' : Ink K KC) (e e' : Bool)
    (i : s.Lane) (g g' : Glyph) : Prop where
  flare : g'.flare = g.flare
  ne : g.flare ≠ 0
  leg : s.solo i = false → g'.leg = g.leg
  ink (b) : f' i e' (xor b φ.star) g'.take = φ.scalar (f i e b g.take)

def Dull (f : Ink K KC) (e : Bool) (i : s.Lane) (g : Glyph) : Prop :=
  g.flare ≠ 0 → ∀ b, f i e b g.take = 0

/-- Only the angle matters even when flare is off; we don't need pairing
of the remaining factors if both glyphs are dull. This applies for empty
transaction programs even in cases where the leg phases cannot be paired. -/
structure SamplePair (φ : Map) (f f' : Ink K KC) (e e' : Bool)
    (i : s.Lane) (g g' : Glyph) : Prop where
  psi : g'.psi = g.psi
  hit : SampleHit φ f f' e e' i g g' ∨ (Dull f e i g ∧ Dull f' e' i g')

variable {f f' : Ink K KC} {g g' r₀ r₁ : Glyph}

theorem take_eq (hp : p.Periodic f) (hm : g.Matches r₀) (hg : g.flare ≠ 0) (e i b) :
    f (i : s.Lane) e b g.take = f i e b r₀.take :=
  calc
    _ = f i e b (g.take.1, r₀.take.2) := by rw [← hm.pos hg]
    _ = _ := hp.eq i _ _ _ (hm.offset hg)

theorem Dull.congr (h : Dull f e i r₀) (hp : p.Periodic f)
    (hm : g.Matches r₀) : Dull f e i g := by
  intro hg b
  rw [take_eq hp hm hg]
  exact h (hm.flare ▸ hg) b

theorem SamplePair.congr (h : SamplePair φ f f' e e' i r₀ r₁)
    (hp : p.Periodic f) (hp' : p'.Periodic f')
    (hm : g.Matches r₀) (hm' : g'.Matches r₁) :
    SamplePair φ f f' e e' i g g' where
  psi := by rw [hm.psi, hm'.psi, h.psi]
  hit := by
    rcases h.hit with h | ⟨h, h'⟩
    · left
      have ef : g'.flare = g.flare := by rw [hm.flare, hm'.flare, h.flare]
      have hn : g.flare ≠ 0 := hm.flare.symm ▸ h.ne
      refine ⟨ef, hn, fun hs => ?_, fun b => ?_⟩
      · rw [hm.leg, hm'.leg, h.leg hs]
      · rw [take_eq hp' hm' (ef.symm ▸ hn), take_eq hp hm hn, h.ink]
    · exact .inr ⟨h.congr hp hm, h'.congr hp' hm'⟩

/-- Match of readings at a nonblank sample. -/
structure MatchAt (φ : Map) (p p' : Snap s K) (e e' : Bool) (i : s.Lane) (q q' : Spot) : Prop where
  light :
    (p'.wing e').chart.light (p'.sample e' i q').2 =
    (p.wing e).chart.light (p.sample e i q).2
  pos :
    (p'.wing e').chart.pos (p'.sample e' i q').2 =
    φ.iso.pos ((p.wing e).chart.pos (p.sample e i q).2)
  leg : s.solo i = false →
    (p'.wing e').leg ((p'.badge e' i q').l0, (p'.badge e' i q').v0) =
    (p.wing e).leg ((p.badge e i q).l0, (p.badge e i q).v0)

theorem record_lit [SpotTheory] (hp : p.Ready k) (hn : (p.record e i q).flare ≠ 0) :
    Bright ((p.wing e).chart.light (p.sample e i q).2) := by
  obtain ⟨_, api⟩ := hasSpotAPI hp
  exact (api.badge ..).lit hn

namespace RootPair
variable [SpotTheory] [ArcTheory] (m : RootPair h e e' q q')
include m

theorem matchAt
    (useSample : s.solo i = false → full = true)
    (hn : (p.record e i q).flare ≠ 0 ∨ (p'.record e' i q').flare ≠ 0) :
    MatchAt φ p p' e e' i q q' := by
  by_cases hs : s.solo i
  · constructor
    · simp only [Snap.sample, ite_eq_left hs, face_light h.left m.face, face_light h.right m.face']
    · simp only [Snap.sample, ite_eq_left hs, m.patch.pos]
    · intro h
      simp [hs] at h
  · have sp := m.bridge.slope (useSample (Bool.eq_false_iff.mpr hs)) (m.near i)
    rw [m.l0_add, Spot.l, add_sub_cancel] at sp
    have hl := hn.imp (record_lit h.left) (record_lit h.right)
    simp only [Snap.sample, ite_eq_right hs, m.v0] at hl
    obtain ⟨hl, hp, hg⟩ := sp _ hl
    constructor <;> simp only [Snap.sample, ite_eq_right hs, m.v0]
    · exact hl
    · exact hp
    · exact fun _ => hg

variable (hi : InkMatch φ U (k.w 20000) flip full p.stave p'.stave s f f')
include hi

theorem record_hit
    (useSample : s.solo i = false → full = true)
    (hn : (p.record e i q).flare ≠ 0 ∨ (p'.record e' i q').flare ≠ 0) :
    SampleHit φ f f' e e' i (p.record e i q) (p'.record e' i q') := by
  have ha := m.matchAt useSample hn
  have ef : (p'.record e' i q').flare = (p.record e i q).flare := by
    simp only [Snap.record, ha.light]
  rw [ef, or_self] at hn
  refine ⟨ef, hn, fun hs => ?_, fun b => ?_⟩
  · simp only [Snap.record, ha.leg hs, h.mill]
  · have et : (p'.record e' i q').take =
        ((p.record e i q).take.1, φ.iso.pos (p.record e i q).take.2) :=
      Prod.ext (m.sample_offset i) ha.pos
    rw [et, m.swap]
    have hz := offsets_record h.left m.face i
    cases hs : s.solo i
    · exact hi.txn _ _ _ (useSample hs) hs hz (samples_record h.left m.mem m.face hn)
    · exact hi.solo _ _ _ hs hz (centers_record h.left m.mem m.face hs)

theorem record_pair (i) : SamplePair φ f f' e e' i (p.record e i q) (p'.record e' i q') where
  psi := m.psi i
  hit := by
    by_cases useSample : s.solo i = false → full = true
    · by_cases hn : (p.record e i q).flare ≠ 0 ∨ (p'.record e' i q').flare ≠ 0
      · exact .inl (m.record_hit hi useSample hn)
      · exact .inr ⟨fun hg => (hn (.inl hg)).elim, fun hg => (hn (.inr hg)).elim⟩
    · obtain ⟨hs, hf⟩ := Classical.not_imp.mp useSample
      have hf := Bool.eq_false_iff.mpr hf
      have hu : p'.hit e' q' ∈ φ.iso.symm.pos ⁻¹' U := by
        rw [Set.mem_preimage, m.hit, Iso.pos_symm_pos]
        exact m.mem
      refine .inr ⟨fun hg b => ?_, fun hg b => ?_⟩
      · exact hi.left _ _ _ hf hs (offsets_record h.left m.face i)
          (samples_record h.left m.mem m.face hg)
      · have hz := offsets_record h.right m.face' i
        have hx := samples_record h.right hu m.face' hg
        rw [h.stave.offsets_eq] at hz hx
        exact hi.right _ _ _ hf hs hz hx

end RootPair

end

open ZoomCalc Pen

/-! ## Emission from sampled data -/

variable {s : Staff} {σ : Type} {π : Equiv.Perm σ}

def mirrorBit (a : Bool) : Equiv.Perm Bool where
  toFun b := xor b a
  invFun b := xor b a
  left_inv b := by simp
  right_inv b := by simp

variable [Zoom]

def nib (φ : Map) (flip : Bool) (n : Nib s) : Nib s :=
  ⟨n.lane, xor n.wing flip, n.i, xor n.neg φ.star⟩

variable {φ : Map} {flip : Bool}

theorem nib_nib (n : Nib s) : nib φ flip (nib φ flip n) = n := by simp [nib]

def nibEquiv (φ : Map) (flip : Bool) : Equiv.Perm (Nib s) where
  toFun := nib φ flip
  invFun := nib φ flip
  left_inv := nib_nib
  right_inv := nib_nib

theorem nib_takes (n : Nib s) (j) :
    (nib φ flip n).Takes (perm (mirrorBit φ.star) j) ↔ n.Takes j := by
  rw [Nib.Takes, Nib.Takes, perm_eq_zero]
  have hb : MI.basis (nib φ flip n).neg = perm (mirrorBit φ.star) (MI.basis n.neg) :=
    (perm_basis (mirrorBit φ.star) _).symm
  rw [hb, perm_inj]
  rfl

namespace StampMatch
variable {w w' : Coin s.size → σ} (h : StampMatch φ π w w') (flip) (n : Nib s)
include h

theorem leaf : w' (nib φ flip n).leaf = π (w n.leaf) := by
  rw [← h]
  change w' (Coin.leaf n.batch n.i (xor n.neg φ.star)) = _
  rw [Nib.leaf]
  rcases n.batch with ⟨_ | _, _⟩ <;> cases φ.star <;> simp [Coin.leaf, Coin.flip]

theorem marker (t) :
    w' ((nib φ flip n).marker (mirrorBit φ.star t)) = π (w (n.marker t)) := by
  rw [← h]
  change w' (Coin.marker n.batch (xor t φ.star)) = _
  rw [Nib.marker]
  rcases n.batch with ⟨_ | _, _⟩ <;> cases φ.star <;> simp [Coin.marker, Coin.flip]

theorem counts (d) :
    (nib φ flip n).counts w' (perm π d) = perm (mirrorBit φ.star) (n.counts w d) := by
  funext u
  obtain ⟨t, rfl⟩ := (mirrorBit φ.star).surjective u
  rw [Nib.counts, h.marker, perm_apply_apply, perm_apply_apply]
  rfl

theorem degree (j) :
    (nib φ flip n).degree w' (perm (mirrorBit φ.star) j) = perm π (n.degree w j) := by
  let P : MI σ →+ MI σ := ⟨⟨perm π, perm_zero π⟩, fun _ _ => rfl⟩
  have hb (c) : P (MI.basis c) = MI.basis (π c) := perm_basis π c
  change _ = P (n.degree w j)
  rw [Nib.degree, Nib.degree, map_add, hb, h.leaf, map_sum,
    ← Equiv.sum_comp (mirrorBit φ.star)]
  simp only [perm_apply_apply, h.marker, map_nsmul, hb]

theorem on_iff (d) : (nib φ flip n).On w' (perm π d) ↔ n.On w d := by
  rw [Nib.On, Nib.On, h.counts, h.degree, perm_inj, nib_takes]

end StampMatch

theorem wave_sign (φ : Map) (b : Bool) (x : K) :
    KC.wave ((sign (xor b φ.star) : K) * x) = φ.scalar (KC.wave ((sign b : K) * x)) := by
  rw [Map.scalar_apply]
  cases b <;> cases φ.star <;> simp [sign]

theorem phase_sign (φ : Map) (b : Bool) (x : K) :
    KC.phase ((sign (xor b φ.star) : K) * x) = φ.scalar (KC.phase ((sign b : K) * x)) := by
  rw [Map.scalar_apply]
  cases b <;> cases φ.star <;> simp [sign]

theorem neg_wave_sign (φ : Map) (b : Bool) (x : K) :
    KC.wave ((-(sign (xor b φ.star) : K)) * x) =
      φ.scalar (KC.wave ((-(sign b : K)) * x)) := by
  rw [Map.scalar_apply]
  cases b <;> cases φ.star <;> simp [sign]

theorem sign_pair (φ : Map) (a b : Bool) :
    (sign (xor a φ.star) : KC) * (sign (xor b φ.star) : KC) =
      (sign a : KC) * (sign b : KC) := by
  cases a <;> cases b <;> cases φ.star <;> simp [sign]

private theorem angle_zero (i : s.Lane) (x : K) : (0 : Fog s).angle i x = x :=
  add_zero _

private theorem char_zero (i : s.Lane) (j) : (0 : Fog s).char i j = 1 := by
  have he : (0 : Fog s).γ = 0 := rfl
  simp [Fog.char, he]

private theorem trial_zero (g : Glyph) (i : s.Lane) (e) : g.trial 0 i e = 1 := by
  have he : (0 : Fog s).trial = 0 := rfl
  simp [Glyph.trial, Glyph.mark, he]

private theorem twist_zero (g : Glyph) (i : s.Lane) (e j) : g.twist 0 i e j = 1 := by
  simp [Glyph.twist, char_zero, trial_zero]

variable {g g' : Glyph} {f f' : Ink K KC} {d d' : Drum KC} {n : Nib s}

theorem Dull.zeroSpot (h : Dull f n.wing n.lane g) (b) : g.spot 0 n f b = 0 := by
  by_cases hn : g.flare = 0
  · simp [Glyph.spot, Glyph.mark, hn]
  · simp [Glyph.spot, Glyph.mark, h hn]

namespace SamplePair
variable (h : SamplePair φ f f' n.wing (xor n.wing flip) n.lane g g')
include h

theorem dial (hd : DrumMatch φ flip d d') :
    g'.dial 0 (nib φ flip n) d' = φ.scalar (g.dial 0 n d) := by
  unfold DrumMatch at hd
  simp only [Glyph.dial, nib, Nib.solo, twist_zero, angle_zero, h.psi, wave_sign, hd,
    mul_one, map_mul]
  split
  · rfl
  · rw [map_one]

theorem spot (b) :
    g'.spot 0 (nib φ flip n) f' (xor b φ.star) = φ.scalar (g.spot 0 n f b) := by
  rcases h.hit with hh | ⟨h₁, h₂⟩
  · simp only [Glyph.spot, nib, Nib.solo]
    split
    · rw [hh.flare, hh.ink, map_mul, Map.scalar_ofK]
    · rename_i hs
      simp only [Glyph.mark, angle_zero, hh.leg (Bool.eq_false_iff.mpr hs), h.psi, hh.flare,
        hh.ink, phase_sign, neg_wave_sign, map_mul, Map.scalar_ofK, map_intCast, ← mul_assoc,
        sign_pair]
  · rw [h₁.zeroSpot, h₂.zeroSpot (n := nib φ flip n), map_zero]

theorem extra (j) :
    g'.extra 0 (nib φ flip n) f' (perm (mirrorBit φ.star) j) =
      φ.scalar (g.extra 0 n f j) := by
  rw [Glyph.extra, Glyph.extra, map_prod, ← Equiv.prod_comp (mirrorBit φ.star)]
  apply Finset.prod_congr rfl
  intro b _
  rw [perm_apply_apply, map_div₀, map_pow, map_natCast,
    show mirrorBit φ.star b = xor b φ.star from rfl, h.spot]

theorem write (base : g'.base = φ.mat g.base) (hd : DrumMatch φ flip d d') (j) :
    g'.write 0 (nib φ flip n) d' f' (perm (mirrorBit φ.star) j) =
      φ.mat (g.write 0 n d f j) := by
  rw [Glyph.write, Glyph.write, h.dial hd, h.extra, base, Map.mat_smul, map_mul]

end SamplePair

/-- Paired emissions from a matched pair of pages. -/
theorem emit_pair {a a' : Page s} {w w' : Coin s.size → σ}
    (hs : StampMatch φ π w w') (hd : DrumMatch φ flip d d')
    (hb : ∀ n : Nib s, n.Active → (a' (nib φ flip n)).base = φ.mat (a n).base)
    (hp : ∀ n : Nib s, n.Active → (a n).base ≠ 0 →
      SamplePair φ f f' n.wing (xor n.wing flip) n.lane (a n) (a' (nib φ flip n)))
    (j) :
    a'.emit 0 d' f' w' (perm π j) = φ.mat (a.emit 0 d f w j) := by
  rw [Page.emit, Page.emit, map_sum, ← Equiv.sum_comp (nibEquiv φ flip)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show nibEquiv φ flip n = nib φ flip n from rfl]
  by_cases h : n.On w j
  · rw [ite_eq_left h, ite_eq_left ((hs.on_iff flip n j).mpr h)]
    have hn := h.2.1
    by_cases hzero : (a n).base = 0
    · simp only [Glyph.write, hb n hn, hzero, smul_zero, map_zero]
    · rw [hs.counts]
      exact (hp n hn hzero).write (hb n hn) hd _
  · rw [ite_eq_right h, ite_eq_right ((hs.on_iff flip n j).not.mpr h), map_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
