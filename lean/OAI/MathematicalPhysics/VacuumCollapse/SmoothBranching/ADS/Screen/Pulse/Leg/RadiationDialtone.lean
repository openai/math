module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wrap.RadiationPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg.RadiationSerial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseDetuneSlide

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The exact one-leg operation

Putting the pulse step together will use locality and linearity,
but for the long solver we really use more: the residual calculated
on a single leg is again of the same type. Moreover in the broad region,
since the actual state satisfies the bulk equation there, the leg
residual satisfies the exact Ward identity. This file gives the
operations without yet asking for any estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped KArith
open ZoomCalc Wave Wave.Lab Kin
open Echo.Rays (Dir)
open scoped FastAdd

abbrev M [Zoom] := KMat 4 4

-- Files internal to Shuttle; throughout assume convenient instance groups.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Block] [Loom]
variable {T : BandSpec}

/-! ## Shell coordinates -/

def Main (x : K) := x ∈ Set.Icc (bodyAngle 3) wallAngle

lemma margin_shell : gate = massUnit * 3 / 2 := by
  change 3/2 * massUnit = _; karith

lemma main_iff {u} : Main (angleAt u) ↔ u ∈ shell gate 1 := by
  rw [Main,angleAt_mem_Icc,margin_shell]

lemma live_main {x} (ht : T.OK) (hx : x ∈ track T.r)
    (h : ∀ d, 1 ≤ T.short d x) : Main x := by
  have hs := track_sector (r₀ ht) hx
  have h1 : 1 ≤ T.N * rho x := h .center
  have h2 : 1 ≤ T.N * depth x := h .wall
  have hpos : 0 < x := (rho_pos hs).mp (by zprice +sign [h1,Npos T])
  constructor
  · zprice +sign [h1,val_rho hs,exact_gate,hpos,pN T,margin ht]
  · exact sub_nonneg.mp (show 0 ≤ depth x by zprice +sign [h2,Npos T])

lemma Broad.main {x} (h : Broad T x) : Main x := h.closed

namespace Main

variable {x : K} (h : Main x)
include h

lemma pos : 0 < x := gate_pos.trans_le h.1
lemma track {r} : x ∈ track r := track_eq r ▸ icc_ribbon ⟨h.pos.le,h.2⟩
lemma voyage {w r} : x ∈ voyage w r := voyage_eq ▸ icc_ribbon h
lemma glass : x ∈ WGeo.Glass.band := ⟨h.pos.le,h.2⟩

lemma sector : x ∈ sector := track_sector le_rfl h.track

lemma short (T : BandSpec) (d) : 0 ≤ T.short d x :=
  match d with
  | .center => (mul_pos (Npos T) ((rho_pos h.sector).mpr h.pos)).le
  | .wall => mul_nonneg (Npos T).le (sub_nonneg.mpr h.2)

lemma shell (t n) : pt t x n ∈ shell gate 1 := by
  rw [margin_shell]; exact pt_mem_shell (by norm_num) h t n

lemma rhoP (t n) : rhoAt (pt t x n) = rho x := rhoAt_pt t n h.sector h.pos
lemma ang (t n) : angleAt (pt t x n) = x := angleAt_pt t n h.sector h.pos
lemma dir (t n) : dirAt (pt t x n) = n := dirAt_pt t n h.sector h.pos
lemma z (t n) : kZ (pt t x n) = K.cos x := kZ_pt _ _ h.sector

end Main

/-! ## Polar parity, symmetry -/

structure Fair (f : KS2 → M) : Prop where
  symm (n) : (f n).IsSymm
  even (n) : f (-n) = rev (f n)

namespace Fair

variable {f g : KS2 → M}

lemma zero : Fair (fun _ => 0) :=
  ⟨fun _ => Matrix.isSymm_zero, fun _ => lin_rev.map_zero.symm⟩

lemma add (hf : Fair f) (hg : Fair g) : Fair (fun n => f n + g n) :=
  ⟨fun n => (hf.symm n).add (hg.symm n), fun n => by rw [hf.even,hg.even,lin_rev.map_add]⟩

lemma sub (hf : Fair f) (hg : Fair g) : Fair (fun n => f n - g n) :=
  ⟨fun n => (hf.symm n).sub (hg.symm n), fun n => by rw [hf.even,hg.even,lin_rev.map_sub]⟩

lemma smul (hf : Fair f) (c : K) : Fair (fun n => c • f n) :=
  ⟨fun n => (hf.symm n).smul c, fun n => by rw [hf.even,lin_rev.map_smul]⟩

lemma curve {F : K → KS2 → M} (hf : ∀ q, Fair (F q)) (q : KS2 → K)
    (e : ∀ n, q (-n) = q n) : Fair (fun n => F (q n) n) :=
  ⟨fun n => (hf _).symm n, fun n => by rw [e n, (hf _).even]⟩

end Fair

def Lovely (f : LabTen) : Prop :=
  ∀ θ t, ∀ {x}, Main x → Fair (fun n => f θ (pt t x n))

namespace Lovely

variable {f : LabTen}

lemma make (sym : ∀ θ p, p ∈ shell gate 1 → (f θ p).IsSymm)
    (inv : InvtT f (shell gate 1)) : Lovely f := by
  intro θ t x hx
  refine ⟨fun n => sym θ _ (hx.shell t n), fun n => ?_⟩
  change f θ (ktx t (_ • -n.val)) = _
  rw [smul_neg]
  exact inv _ _ _ (hx.shell t n)

lemma «on» (h : Lovely f) (S : Stage) (θ t) {x} (hx : Main x) :
    Fair (S.on f θ t x) := h (θ + t • S.ν) t hx

lemma boxed {b : Burden} {S} (hb : Boxed S T b) : Lovely b.1 :=
  make hb.neat.symm hb.neat.invt

lemma sym (h : Lovely f) (θ p) (hp : p ∈ shell gate 1) : (f θ p).IsSymm := by
  rw [← pt_at p]; exact (h _ _ (main_iff.mpr hp)).symm _

lemma invt (h : Lovely f) : InvtT f (shell gate 1) := by
  intro θ t y hp
  let n := dirAt (ktx t y)
  let x := angleAt (ktx t y)
  have e : pt t x n = ktx t y := pt_at (ktx t y)
  have e' : (rho x / 2) • n.val = y := by rw [← pt_space t,e]; exact ksp_ktx ..
  have a := (h θ t (main_iff.mpr hp)).even n
  change f θ (ktx t ((rho x / 2) • -n.val)) = rev (f θ (pt t x n)) at a
  rw [smul_neg,e',e] at a
  exact a

end Lovely

lemma box {S} (H : Handling S T) {f} (hf : Parcel S T f) (h : Lovely f) :
    Boxed S T (f,0) :=
  H.make hf H.zero.compact h.sym h.invt H.zero.neat.evenK

/-! ## Settings and response -/

variable [Tidy] [Solo] [Kiosk.Feedback]
variable {R : Radio} {σ : Dir} {f g : Rail M}

structure SetUp (R : Radio) (T : BandSpec) : Prop where
  ok : R.OK
  ht : T.OK
  lower : T.lower

structure Wire (S : Stage) (T : BandSpec) (σ : Dir) (f : Rail M) : Prop where
  long : Long S T σ f
  fair (q θ) {x} : Main x → Fair (f q θ x)

/-- Lay a wire. -/
abbrev send (R : Radio) (T : BandSpec) := lay R.stage T (A := M)

abbrev reply (R : Radio) := linRes R.σ.ν R.g

def back (R : Radio) (T : BandSpec) (σ : Dir) (f : Rail M) : Rail M :=
  follow R.stage T σ (reply R (send R T σ f))

def outside (R : Radio) (T : BandSpec) (σ : Dir) (f : Rail M) : Burden :=
  (send R T σ f,0)

variable [BoxTheory]

namespace SetUp

variable (B : SetUp R T)
include B

lemma test : R.Tested := B.ok.tested
lemma hs : R.stage.OK := B.test.stage
lemma service : R.Service T := B.ok.service B.ht B.lower
lemma pack : Handling R.stage T := B.ok.handling B.ht
lemma fit : FitG R.σ gate R.g := B.test.quiet.fit
lemma stock : Wrap.Stock R := .from_test B.ok B.test

lemma face (σ θ) {x} (hx : Main x) (n) :
    R.stage.G.face σ θ x (-n) = R.stage.G.face σ θ x n :=
  B.ok.era.even _ _ _ _ hx.glass

lemma cabin {u} (hu : u ∈ cabinShell ftn) :
    T.short .center (angleAt u) < 1 := by
  rw [BandSpec.short,rho_angleAt]
  zprice +sign [Wrap.Cup.cabin_radius hu,pN T,margin B.ht]

abbrev edge : K := 1 - mon (s 840)

omit B in
lemma edge_ok : gate < edge ∧ edge < 1 := by
  constructor
  · unfold edge gate; zprice +sign []
  · exact sub_lt_self _ (mon_pos _)

omit B in
lemma tip {u} (hu : u ∈ shell edge 1) :
    u ∈ shell gate 1 ∧ Price (s 840) (depth (angleAt u)) := by
  have h : edge ≤ krad (space u) ∧ krad (space u) ≤ 1 := hu
  unfold edge at h
  have d : Price (s 840) (2 - rhoAt u) := by
    have a : 0 ≤ 2 - rhoAt u := by unfold rhoAt; karith [h]
    have b : 2 - rhoAt u ≤ 2 * mon (s 840) := by unfold rhoAt; karith [h]
    zprice +sign [a,b]
  refine ⟨⟨edge_ok.1.le.trans hu.1,hu.2⟩,?_⟩
  rw [depth,← angle_two,angleAt]
  zprice [d,val_angle_sub 2 (rhoAt u)]

lemma edge_short {u} (hu : u ∈ shell edge 1) : T.short .wall (angleAt u) < 1 := by
  rw [BandSpec.short]
  zprice +sign [(tip hu).2,pN T,margin B.ht]

lemma seat : Seating ftn R.Q := ⟨Wrap.mass_pos,B.test.quiet.axes⟩

lemma fixed_off {h} (hb : Boxed R.stage T h) (hf : R.Fits h)
    (z : ∀ θ u, u ∈ shell edge 1 → h.1 θ u = 0) : R.Fixed h := by
  obtain ⟨a,b,c⟩ := B.service.tangent_off hb hf edge_ok.2 z
  refine ⟨a, fun θ u hu => ?_, b,c⟩
  simp [FG.RadialVar,z θ u hu]

lemma hold [BridgeTheory] {h k : Burden} (hs : h.2 = k.2)
    (he : ∀ u, u ∈ cabinShell ftn → h.1 0 u = k.1 0 u) :
    Same (Kiosk.here R.Q h) (Kiosk.here R.Q k) := by
  refine ⟨fun u hu => ?_,hs⟩
  simp only [Kiosk.here,dome,Kin.inner,he _ (((transfer B.seat).lab_mem u).mpr hu)]

omit B in
lemma fits [WidthTheory] {h k} (hk : R.Fits k)
    (e : Same (Kiosk.here R.Q h) (Kiosk.here R.Q k)) :
    R.Fits h := by
  intro t n; rw [e.1 (WidthTheory.face_mem _ _),e.2,hk]

lemma pass [WidthTheory] [BridgeTheory] {h : LabTen}
    (he : ∀ u, u ∈ cabinShell ftn → h 0 u = 0) :
    R.Fits (h,0) :=
  fits (k := 0) B.test.fixed_zero.tangent.fits (B.hold rfl he)

lemma vacuum {x} (hx : Broad T x) (t n θ) :
    res R.σ.ν R.g θ (pt t x n) = 0 := by
  have h := B.test.quiet.van.1 θ _ (hx.shell t n)
  have ne : ¬AxK.srad (pt t x n) ≤ 2 * ftn := by
    intro e
    rw [Wrap.kspr] at e
    have l := B.cabin (u := pt t x n) ⟨(hx.shell t n).1,e⟩
    rw [hx.ang] at l
    exact (not_lt_of_ge ((by norm_num : (1:K) ≤ 2).trans (hx.short_two _))) l
  rw [Kiosk.load,Kiosk.feed,Prod.fst_add,Prod.smul_fst,
    Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply] at h
  dsimp only [outerB,outerF] at h
  rw [ite_eq_right ne,smul_zero,add_zero] at h
  exact h

end SetUp

namespace Wire

variable {S : Stage}

lemma add [ParcelTheory] (hf : Wire S T σ f) (hg : Wire S T σ g) (hs : S.OK) (ht : T.OK) :
    Wire S T σ (f + g) :=
  ⟨hf.long.add hg.long hs ht,
    fun q θ _ hx => (hf.fair q θ hx).add (hg.fair q θ hx)⟩

lemma sub [ParcelTheory] (hf : Wire S T σ f) (hg : Wire S T σ g) (hs : S.OK) (ht : T.OK) :
    Wire S T σ (f - g) :=
  ⟨hf.long.sub hg.long hs ht,
    fun q θ _ hx => (hf.fair q θ hx).sub (hg.fair q θ hx)⟩

variable (hf : Wire R.stage T σ f)
include hf

omit hf in lemma run {A} (S : Stage) (T : BandSpec) (σ) (f : Rail A) (θ t) {x} (hx : Main x)
    (n) :
    let j := clockTurn (t - σ.val * x)
    let φ := θ - t • S.ν + j • (K.pi • S.ν + Phase.deck)
    lay S T σ f θ (pt t x n) =
      f (T.N * (t - K.pi*j - S.G.face σ φ x n)) φ x n := by
  simp only [lay,reel,unstamp,pt_time,hx.ang,hx.dir]

lemma support (θ u) (hu : angleAt u ∈ track T.r)
    (hne : send R T σ f θ u ≠ 0) :
    ∀ d, 1 ≤ T.short d (angleAt u) :=
  hf.long.support _ _ _ hu _ hne

lemma edge (B : SetUp R T) (θ u) (hu : u ∈ shell SetUp.edge 1) :
    send R T σ f θ u = 0 := by
  by_contra h
  exact not_lt_of_ge (hf.support _ _ (main_iff.mpr (SetUp.tip hu).1).track h .wall)
    (B.edge_short hu)

lemma cabin (B : SetUp R T) (θ u) (hu : u ∈ cabinShell ftn) :
    send R T σ f θ u = 0 := by
  by_contra h
  exact not_lt_of_ge (hf.support _ _ (main_iff.mpr (Wrap.Cup.sub hu)).track h .center)
    (B.cabin hu)

variable (B : SetUp R T)
include B

lemma lovely : Lovely (send R T σ f) := by
  intro θ t x hx
  simp only [send,run _ _ _ _ _ _ hx]
  refine Fair.curve (fun q => hf.fair q _ hx) _ (fun n => ?_)
  rw [B.face _ _ hx]

variable [ParcelTheory]

omit hf in lemma readback {h} (hh : Loaf R.stage T σ h) (hl : Lovely h) :
    Wire R.stage T σ (follow R.stage T σ h) := by
  refine ⟨hh.long B.hs B.ht, fun q θ x hx => ?_⟩
  unfold follow
  split
  · refine Fair.curve (fun t => hl.on R.stage θ t hx) _ (fun n => ?_)
    rw [B.face _ _ hx]
  · exact Fair.zero

lemma boxed : Boxed R.stage T (outside R T σ f) :=
  box B.pack (hf.long.parcel B.hs B.ht) (hf.lovely B)

lemma smooth : SmoothT (send R T σ f) (shell gate 1) :=
  (hf.boxed B).neat.smooth

variable [WidthTheory] [BridgeTheory]

lemma fix : R.Fixed (outside R T σ f) :=
  B.fixed_off (hf.boxed B) (B.pass (hf.cabin B 0)) (hf.edge B)

lemma box_reply : Boxed R.stage T (R.bare (outside R T σ f)) :=
  B.service.boxed_bare (hf.boxed B) (hf.fix B).tangent

lemma reply_div [DetuneTheory] {x} (hx : Broad T x) (t n θ) :
    divB R.stage.ν R.g (reply R (send R T σ f)) θ (pt t x n) = 0 :=
  DetuneTheory.div_linRes B.fit (hf.fix B).tangent.fit B.test.quiet.cleanG
    (hf.fix B).tangent.cleanH θ _ (hx.shell t n) (B.vacuum hx t n θ)

variable [ArcTheory] [Portal] [HearTheory] [PayloadTheory]

lemma loaf : Loaf R.stage T σ (reply R (send R T σ f)) :=
  (B.stock.res B.ht hf.long.loaf (hf.box_reply B).neat.smooth).2

lemma return_wire : Wire R.stage T σ (back R T σ f) :=
  readback B (hf.loaf B) (Lovely.boxed (hf.box_reply B))

lemma recover (θ) : Set.EqOn (send R T σ (back R T σ f) θ)
    (reply R (send R T σ f) θ) (sea R.stage.w T.r) :=
  (hf.loaf B).recover B.hs B.ht θ

end Wire

/-! ## Local vanishing -/

lemma SetUp.reply_zero [LinearTheory] (B : SetUp R T)
    (θ u) (hu : u ∈ shell gate 1) : reply R 0 θ u = 0 :=
  (linRes_linear B.fit θ hu).zero

lemma match_self (ν θ u) (f : LabTen) : MatchAt ν θ u ν θ u f f :=
  MatchAt.iff.mpr ⟨rfl, .of_forall fun _ => rfl⟩

lemma match_disc (ν θ u) {f g : LabTen} (r : ℝ)
    (e : ∀ θ' y, y ∈ disc r u → f θ' y = g θ' y) :
    MatchAt ν θ u ν θ u f g := by
  refine MatchAt.iff.mpr ⟨rfl, ?_⟩
  filter_upwards [disc_mem_nhdsZ r] with v hv
  change High _ (v - 0) at hv
  exact e _ _ (add_mem_disc (by simpa using hv))

lemma reply_congr (R : Radio) (θ u) {f g} (r)
    (e : ∀ θ' y, y ∈ disc r u → f θ' y = g θ' y) :
    reply R f θ u = reply R g θ u :=
  ((match_self _ _ _ _).linRes (match_disc _ _ _ r e)).eq

lemma short_move (T : BandSpec) (d) {u y} (hy : y ∈ disc T.r u) :
    High 0 (T.short d (angleAt y) - T.short d (angleAt u)) := by
  cases d
  · rw [BandSpec.short,BandSpec.short,rho_angleAt,rho_angleAt,← mul_sub]
    zprice [hy,val_rhoAt_sub y u,pN T]
  · rw [BandSpec.short,BandSpec.short,← mul_sub,depth,depth,sub_sub_sub_cancel_left,
        ← neg_sub]
    zprice [hy,val_angleAt_sub y u,pN T]

def Mute {A} [Zero A] (T : BandSpec) (d : Dock) (f : Rail A) : Prop :=
  ∀ ⦃x⦄, x ∈ track T.r → Price (-rim) (T.short d x) → ∀ q θ n, f q θ x n = 0

variable {d : Dock}

lemma Mute.add {A} [AddCommGroup A] {f g : Rail A} (hf : Mute T d f) (hg : Mute T d g) :
    Mute T d (f+g) := by
  intro x hx hs q θ n
  change f q θ x n + g q θ x n = _
  rw [hf hx hs,hg hx hs,add_zero]

lemma Mute.sub {A} [AddCommGroup A] {f g : Rail A} (hf : Mute T d f) (hg : Mute T d g) :
    Mute T d (f-g) := by
  intro x hx hs q θ n
  change f q θ x n - g q θ x n = _
  rw [hf hx hs,hg hx hs,sub_self]

lemma Mute.sent (hf : Mute T d f) (R : Radio) (σ θ) {u}
    (hu : angleAt u ∈ track T.r) (hp : Price (-rim) (T.short d (angleAt u))) :
    send R T σ f θ u = 0 :=
  hf hu hp _ _ _

variable [LinearTheory]

lemma Mute.reply (hf : Mute T d f) (B : SetUp R T) (σ θ) {u}
    (hu : u ∈ shell gate 1) (hp : Price (-rim) (T.short d (angleAt u))) :
    reply R (send R T σ f) θ u = 0 := by
  have h := main_iff.mpr hu
  refine (reply_congr _ _ _ T.r ?_).trans (B.reply_zero θ u hu)
  intro θ' y hy
  refine hf.sent _ _ _ ⟨_,⟨h.pos.le,h.2⟩, ?_⟩ ?_
  · change High T.r (angleAt y - angleAt u)
    zprice [hy,val_angleAt_sub y u]
  · zprice [hp,short_move T d hy]

lemma Mute.returned (hf : Mute T d f) (B : SetUp R T) (σ) :
    Mute T d (back R T σ f) := by
  intro x hx hp q θ n
  unfold back follow
  split
  · rename_i h; have m := live_main B.ht hx h.2
    exact hf.reply B σ _ (m.shell _ _) (by rwa [m.ang])
  · rfl

/-! ## Linearity on wires -/

lemma sent_add (R : Radio) (T : BandSpec) (σ) (f g : Rail M) :
    send R T σ (f + g) = send R T σ f + send R T σ g := rfl

variable [ParcelTheory]

lemma back_add (B : SetUp R T)
    (hf : Wire R.stage T σ f) (hg : Wire R.stage T σ g)
    {x} (hx : x ∈ track T.r) (q θ n) :
    back R T σ (f + g) q θ x n = back R T σ f q θ x n + back R T σ g q θ x n := by
  simp only [back,sent_add,follow]
  split
  · rename_i h
    exact (linRes_linear B.fit _ ((live_main B.ht hx h.2).shell _ _)).add
      (hf.smooth B) (hg.smooth B)
  · rw [add_zero]

/-! ## Price arithmetic -/

variable {S : Stage} {v w : ℝ}

lemma Amp.zero : Amp T v 0 := by
  intro _ _ _ _ _
  simp only [Pi.zero_apply,smul_zero]
  exact Price.zero

lemma Amp.mono (hf : Amp T v f) (h : w ≤ v) : Amp T w f :=
  fun _ hx q θ n => (hf hx q θ n).mono h

lemma Amp.add (hf : Amp T v f) (hg : Amp T v g) : Amp T v (f + g) := by
  intro x hx q θ n
  simp only [Pi.add_apply,smul_add]
  exact (hf hx q θ n).add (hg hx q θ n)

lemma Amp.sub (hf : Amp T v f) (hg : Amp T v g) : Amp T v (f - g) := by
  intro x hx q θ n
  simp only [Pi.sub_apply,smul_sub]
  exact (hf hx q θ n).sub (hg hx q θ n)

lemma Amp.sent (hf : Amp T v f) (S : Stage) (σ : Dir) {x} (hx : Broad T x) (θ t n) :
    Price v (F x • lay S T σ f θ (pt t x n)) := by
  rw [Wire.run _ _ _ _ _ _ hx.main]
  exact hf hx _ _ _

lemma Load.mono (hf : Load T v f) (h : w ≤ v) : Load T w f :=
  fun _ hx q θ n => (hf hx q θ n).mono h

lemma Load.add (hf : Load T v f) (hg : Load T v g) : Load T v (f + g) := by
  intro x hx q θ n
  simp only [Pi.add_apply,smul_add]
  exact (hf hx q θ n).add (hg hx q θ n)

lemma Load.sub (hf : Load T v f) (hg : Load T v g) : Load T v (f - g) := by
  intro x hx q θ n
  simp only [Pi.sub_apply,smul_sub]
  exact (hf hx q θ n).sub (hg hx q θ n)

lemma Load.sent (hf : Load T v f) (S : Stage) (σ : Dir) {x} (hx : Broad T x) (θ t n) :
    Price v (key T x • lay S T σ f θ (pt t x n)) := by
  rw [Wire.run _ _ _ _ _ _ hx.main]
  exact hf hx _ _ _

/-- Value of the natural source read at a spot. -/
def Spot.keyed (r : Spot S T σ) (f : Rail M) := key T r.x • r.read f

lemma of_spots (hf : Wire S T σ f) (hs : S.OK)
    (p : ∀ r : Spot S T σ, Price v (r.keyed f)) :
    Load T v f := by
  intro x hx q θ n
  by_cases h : f q θ x n = 0
  · rw [h,smul_zero]; exact Price.zero
  exact p ⟨q,θ,x,n,hs,hx,(hf.long.string _ _ hx.track _).support _ h⟩

lemma Spot.keyed_sub (r : Spot S T σ) (f g : Rail M) :
    r.keyed (f-g) = r.keyed f - r.keyed g :=
  smul_sub _ (r.read f) (r.read g)

lemma Spot.sym (r : Spot S T σ) (hf : Wire S T σ f) :
    (r.keyed f).IsSymm :=
  ((hf.fair _ _ r.here.main).symm _).smul _

lemma Load.point (hf : Load T v f) (r : Spot S T σ) : Price v (r.keyed f) :=
  hf r.here _ _ _

lemma Spot.answer (r : Spot R.stage T σ) (f : Rail M) :
    r.keyed (back R T σ f) = key T r.x • r.val (reply R (send R T σ f)) := by
  rw [keyed, back, r.follow]

/-! ## Compatibility -/

abbrev wardLab (R : Radio) := divB R.stage.ν R.g

def Spot.den (r : Spot S T σ) := T.weight r.u / T.fee r.u

def Consistent (R : Radio) (T : BandSpec) (σ : Dir) (f : Rail M) :=
  ∀ r : Spot R.stage T σ, Price gem (r.den • r.val (wardLab R (send R T σ f)))

namespace Spot
variable (r : Spot R.stage T σ)

lemma ward_sub {f g : LabTen} (hf : SmoothT f (Lab.shell gate 1)) (hg : SmoothT g (Lab.shell gate 1)) :
    r.val (wardLab R (f-g)) = r.val (wardLab R f) - r.val (wardLab R g) :=
  (divB_linear _ _ (r.θ + r.u 0 • R.stage.ν) r.shell).sub hf hg

lemma ward_congr {f g : LabTen} (p)
    (e : Set.EqOn (r.line f) (r.line g) (disc p r.u)) :
    r.val (wardLab R f) = r.val (wardLab R g) := by
  let φ := r.θ + r.u 0 • R.stage.ν
  suffices h : MatchAt R.stage.ν φ r.u R.stage.ν φ r.u f g from
    ((match_self _ _ _ R.g).divB h).eq
  refine ⟨rfl,?_⟩
  dsimp only [φ]
  rw [add_sub_cancel_right]
  filter_upwards [disc_mem_nhdsZ p] with v hv
  change High _ (v - 0) at hv
  exact e (add_mem_disc (by simpa using hv))

end Spot

lemma Consistent.sub (B : SetUp R T) (hf : Wire R.stage T σ f) (hg : Wire R.stage T σ g)
    (cf : Consistent R T σ f) (cg : Consistent R T σ g) :
    Consistent R T σ (f-g) := by
  intro r
  rw [show send R T σ (f-g) = send R T σ f - send R T σ g from rfl,
    r.ward_sub (hf.smooth B) (hg.smooth B), smul_sub]
  exact (cf r).sub (cg r)

variable [WidthTheory] [BridgeTheory] [ArcTheory] [Portal] [HearTheory] [PayloadTheory]

lemma Wire.consistent [DetuneTheory] (hf : Wire R.stage T σ f) (B : SetUp R T) :
    Consistent R T σ (back R T σ f) := by
  intro r
  have e : r.val (wardLab R (send R T σ (back R T σ f))) =
      r.val (wardLab R (reply R (send R T σ f))) := by
    refine r.ward_congr (pad r.x) fun y hy => ?_
    exact hf.recover B _ (gate_sub_sea (r.stands hy).1)
  have z : r.val (wardLab R (reply R (send R T σ f))) = 0 :=
    hf.reply_div B r.here _ _ _
  rw [e,z,smul_zero]
  exact Price.zero

/-! ## Lab interpretation of leg source estimates -/

def Holds (R : Radio) (T : BandSpec) (σ : Dir) (h f : Rail M) :=
  Load T eps (f - back R T σ h)

lemma Holds.lab {h} (B : SetUp R T) (hh : Wire R.stage T σ h)
    (solve : Holds R T σ h f)
    (θ u) (hu : Broad T (angleAt u)) :
    Price eps (T.weight u • (send R T σ f θ u - reply R (send R T σ h) θ u)) := by
  have a := Load.sent solve R.stage σ hu θ (u 0) (dirAt u)
  rw [pt_at] at a
  have w := hu.weight (u 0) (dirAt u)
  rw [pt_at] at w
  rw [← hh.recover B _ (gate_sub_sea (main_iff.mp hu.main))]
  change Price _ (_ • (send R T σ f θ u - send R T σ (back R T σ h) θ u)) at a
  zprice [a,w,hu.pkey]

lemma combine {h k} (B : SetUp R T)
    (hh : Wire R.stage T σ h) (hk : Wire R.stage T σ k) :
    Holds R T σ k (f - back R T σ h) → Holds R T σ (h + k) f := by
  intro a x hx q θ n
  simp only [Pi.sub_apply, back_add B hh hk hx.track, ← sub_sub]
  exact a hx q θ n

end

/-!
# Slow operations

Linear maps in the transport calculus depending only on angle fields
of channel class. Their action preserves long packet type.
-/

open ZoomCalc Wave Wave.Lab Ext
open Echo.Rays (Dir)
open scoped Matrix FastAdd

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom]

structure Lamp (S : Stage) (T : BandSpec) (_σ : Dir) : Prop where
  hs : S.OK
  ht : T.OK

lemma SetUp.lamp [Tidy] [Solo] [Kiosk.Feedback] [BoxTheory] {R : Radio} {T}
    (B : SetUp R T) (σ) : Lamp R.stage T σ :=
  ⟨B.hs,B.ht⟩

namespace Lamp

variable {S : Stage} {T : BandSpec} {σ : Dir} (l : Lamp S T σ)

variable {A B D : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]

/-- Abbreviate slow coefficient rules, to give them their own arithmetic. -/
def C (_ : Lamp S T σ) (f : Channel.Field A) :=
  Channel.Cool S.P σ T.r f

include l

lemma wide : Channel.Wide S.P T.r := by
  obtain ⟨k,hk,v⟩ := l.hs.good.valid
  exact ⟨l.hs.good.good,k,v,by price [hk,l.ht.high]⟩

variable [Channel.Theory]

lemma ready : Channel.Ready S.P (Channel.halo S.P T.r) := l.wide.ready

open Channel

lemma const (a : A) : l.C (fun _ _ _ => a) := Color.const σ l.ready a

namespace C

variable {l}

section
variable {f g : Channel.Field A} {h : Channel.Field B} {p q : Channel.Field K}

lemma congr (hf : l.C f) (e : ∀ θ, ∀ x ∈ track T.r, ∀ n, f θ x n = g θ x n) : l.C g :=
  Color.congr hf l.ready e

lemma linear (hf : l.C f) (L : A →ₗ[K] B) : l.C (fun θ x n => L (f θ x n)) :=
  Color.linear hf l.ready L

lemma bi (hf : l.C f) (hh : l.C h) (L : A →ₗ[K] B →ₗ[K] D) :
    l.C (fun θ x n => L (f θ x n) (h θ x n)) :=
  Color.bilinear hf hh l.ready L

lemma add (hf : l.C f) (hg : l.C g) : l.C (fun θ x n => f θ x n + g θ x n) :=
  Color.add hf hg l.ready

lemma sub (hf : l.C f) (hg : l.C g) : l.C (fun θ x n => f θ x n - g θ x n) :=
  Color.sub hf hg l.ready

lemma neg (hf : l.C f) : l.C (fun θ x n => -f θ x n) :=
  Color.neg hf l.ready

lemma smul (hp : l.C p) (hf : l.C f) : l.C (fun θ x n => p θ x n • f θ x n) :=
  Color.smul hp hf l.ready

lemma mul (hp : l.C p) (hq : l.C q) : l.C (fun θ x n => p θ x n * q θ x n) :=
  hp.smul hq

lemma pow (hp : l.C p) (i : ℕ) : l.C (fun θ x n => p θ x n ^ i) := by
  induction i with
  | zero => simp only [pow_zero]; exact l.const 1
  | succ i ih => simp only [pow_succ]; exact ih.mul hp

end

variable {g h : Channel.Field M} {p v : Channel.Field (KV 4)}

lemma outer (hp : l.C p) (hv : l.C v) :
    l.C (fun θ x n => Matrix.vecMulVec (p θ x n) (v θ x n)) :=
  hp.bi hv (LinearMap.mk₂ K Matrix.vecMulVec Matrix.add_vecMulVec Matrix.smul_vecMulVec
    Matrix.vecMulVec_add Matrix.vecMulVec_smul)

lemma sym (hp : l.C p) (hv : l.C v) :
    l.C (fun θ x n => EE.sym (p θ x n) (v θ x n)) :=
  (hp.outer hv).add (hv.outer hp)

lemma transp (hg : l.C g) : l.C (fun θ x n => (g θ x n)ᵀ) :=
  hg.linear (Matrix.transposeLinearEquiv _ _ K _).toLinearMap

lemma mm (hg : l.C g) (hh : l.C h) : l.C (fun θ x n => g θ x n * h θ x n) :=
  hg.bi hh (LinearMap.mul K M)

lemma mv (hg : l.C g) (hv : l.C v) : l.C (fun θ x n => g θ x n *ᵥ v θ x n) :=
  hg.bi hv (Matrix.mulVecBilin K K)

lemma pair (hg : l.C g) (hh : l.C h) : l.C (fun θ x n => EE.pair (g θ x n) (h θ x n)) :=
  hg.bi hh (LinearMap.mk₂ K EE.pair
    (by simp [EE.pair,add_mul,Finset.sum_add_distrib])
    (by simp [EE.pair,mul_assoc,Finset.mul_sum])
    (fun y => (SW.lin_pair y).map_add)
    (fun c y => (SW.lin_pair y).map_smul c))

lemma sq (hg : l.C g) (hp : l.C p) :
    l.C (fun θ x n => SW.sq (g θ x n) (p θ x n)) :=
  hp.bi (hg.mv hp) (dotProductBilin K K)

lemma proj (hp : l.C p) (hv : l.C v) :
    l.C (fun θ x n => SW.proj (p θ x n) (v θ x n)) :=
  (l.const 1).sub (hv.outer hp)

lemma symm (hh : l.C h) :
    l.C (fun θ x n => SW.symm (h θ x n)) :=
  (l.const EE.half).smul (hh.add hh.transp)

lemma test (hp : l.C p) (hv : l.C v) (hh : l.C h) :
    l.C (fun θ x n => SW.test (p θ x n) (v θ x n) (h θ x n)) :=
  let P := hp.proj hv
  (P.mm hh.symm).mm P.transp

lemma cut (hp : l.C p) (hv : l.C v) (hh : l.C h) :
    l.C (fun θ x n => SW.cut (p θ x n) (v θ x n) (h θ x n)) :=
  let P := hp.proj hv
  (P.transp.mm hh.symm).mm P

lemma partner (hg : l.C g) (hp : l.C p) (hv : l.C v) :
    l.C (fun θ x n => SW.partner (g θ x n) (p θ x n) (v θ x n)) :=
  (hg.mv hv).sub (((l.const EE.half).mul (hg.sq hv)).smul hp)

lemma screen (hg : l.C g) (hp : l.C p) (hv : l.C v) :
    l.C (fun θ x n => SW.screen (g θ x n) (p θ x n) (v θ x n)) :=
  hg.sub (hp.sym (hg.partner hp hv))

lemma virtualTop (hg : l.C g) (hp : l.C p) (hv : l.C v) (hh : l.C h) :
    l.C (fun θ x n => SW.virtualTop (g θ x n) (p θ x n) (v θ x n) (h θ x n)) :=
  let z := hp.test hv hh
  hp.cut hv (((hg.mm z).mm hg).sub (((l.const EE.half).mul (hg.pair z)).smul hg))

lemma complement (hg : l.C g) (hp : l.C p) (hv : l.C v) (hh : l.C h) :
    l.C (fun θ x n => SW.complement (g θ x n) (p θ x n) (v θ x n) (h θ x n)) :=
  let r := hg.partner hp hv
  let s := hg.screen hp hv
  let z := hp.test hv hh
  let half := l.const (EE.half : K)
  hp.cut hv ((((half.mul (s.pair z)).smul (r.outer r)).sub
    (r.sym (s.mv (z.mv r)))).add ((half.mul (z.sq r)).smul s))

lemma block (hh : l.C h) : l.C (fun θ x n => block (h θ x n)) :=
  Color.matrix (fun i j => Color.entry hh i.succ j.succ)

lemma tx {q : Channel.Field K} {v : Channel.Field (KV 3)}
    (hq : l.C q) (hv : l.C v) : l.C (fun θ x n => ktx (q θ x n) (v θ x n)) := by
  apply Color.pi; intro i
  cases i using Fin.cases with
  | zero => exact hq
  | succ j =>
    simp
    exact Color.apply hv j

lemma diagonal (hv : l.C v) : l.C (fun θ x n => Matrix.diagonal (v θ x n)) :=
  hv.linear ⟨⟨Matrix.diagonal,fun a b => (Matrix.diagonal_add a b).symm⟩,
    fun _ _ => Matrix.diagonal_smul _ _⟩

end C

lemma dir : l.C (fun _ _ n => n.val) := Color.dir _ l.ready
lemma sin : l.C (fun _ x _ => K.sin x) := Color.sin _ l.ready
lemma cos : l.C (fun _ x _ => K.cos x) := Color.cos _ l.ready
lemma aa : l.C (fun _ x _ => a x) := (l.const 1).add l.cos

lemma bb : l.C (fun _ x _ => b x) := l.sin.mul l.cos

lemma key : l.C (fun _ x _ => key T x) := by
  simp only [Leg.key,div_eq_mul_inv]
  exact (l.bb.pow 2).mul (l.const _)

lemma stereo : l.C (fun _ x _ => g x) := by
  refine ((l.const _).tx ?_).diagonal
  exact Color.pi (fun _ => l.aa.pow 2)

lemma pp : l.C (fun _ x n => p σ x n) :=
  (l.const 1).tx (((l.const _).mul l.aa).smul l.dir)

section
variable {l}
lemma C.project {h} (hh : l.C h) :
    l.C (fun θ x n => project n (h θ x n)) :=
  ((l.const _).virtualTop ((l.const 1).tx ((l.const _).smul l.dir)) (l.const _) hh).block
end

variable [ParcelTheory]

lemma rad : l.C (fun _ x _ => rho x) :=
  ParcelAPI.Staves.cool_rho l.hs l.ht _

lemma ai : l.C (fun _ x _ => (a x)⁻¹) := by
  have h := l.const (2⁻¹ : K)
  refine (((l.const 1).add ((l.rad.mul h).pow 2)).mul h).congr fun _ x hx _ => ?_
  rw [a, factor_eq (track_sector (r₀ l.ht) hx), inv_div]
  simp only [div_eq_mul_inv]

/-- A slow linear operation on long fields. -/
lemma apply {f : Rail A} (hf : Long S T σ f)
    (H : Channel.Field (A → B)) (lin : ∀ θ x n, IsLinearMap K (H θ x n))
    (ok : ∀ a, l.C (fun θ x n => H θ x n a)) :
    Long S T σ (fun q θ x n => H θ x n (f q θ x n)) := by
  let := Fintype.ofFinite (Cart.Index A)
  refine (Long.sum (I := Finset.univ) l.hs l.ht fun i _ =>
    (hf.coord l.hs l.ht i).bilinear (ok (Cart.unit i)) l.hs l.ht
      (LinearMap.lsmul K B)).congr l.hs l.ht (fun q θ x _ n => ?_)
  simpa only [map_sum,map_smul] using!
    congrArg ((lin θ x n).mk' _) (Cart.sum_coord (f q θ x n))

lemma scale {f : Rail A} (hf : Long S T σ f) {a : Channel.Field K} (ha : l.C a) :
    Long S T σ (fun q θ x n => a θ x n • f q θ x n) :=
  hf.smul ha l.hs l.ht

lemma shrink {f : Rail A} (hf : Long S T σ f) :
    Long S T σ (fun q θ x n => (F x)⁻¹ • f q θ x n) := by
  simpa only [F,mul_inv_rev,inv_inv,div_eq_mul_inv,mul_smul] using
    l.scale (hf.sin_inv l.hs l.ht) l.cos

end Lamp

/-! ## Primitive and fast derivative -/

variable {S : Stage} {T : BandSpec} {σ : Dir} {f g : Rail M}
variable [ParcelTheory] [ArcTheory]

lemma Fair.pre {f : K → KS2 → M} (h : ∀ q, Fair (f q)) (q) :
    Fair (fun n => lop (-21) (fun r => f r n) q) := by
  constructor
  · intro n
    let L := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap
    change L (lop (-21) (fun r => f r n) q) = _
    rw [← congrFun (lop_map _ L _) q]
    exact congrArg (fun g => lop (-21) g q) (funext fun r => (h r).symm n)
  · intro n
    exact (congrArg (fun g => lop (-21) g q) (funext fun r => (h r).even n)).trans
      (congrFun (lop_map _ (lin_rev.mk' _) _) q)

lemma Wire.pre (hf : Wire S T σ f) (hs : S.OK) (ht : T.OK) :
    Wire S T σ f.pre :=
  ⟨hf.long.pre hs ht,fun q θ _ hx => Fair.pre (fun r => hf.fair r θ hx) q⟩

lemma Wire.dq (hf : Wire S T σ f) (hs : S.OK) (ht : T.OK) :
    Wire S T σ f.dq := by
  refine ⟨hf.long.dq hs ht, ?_⟩
  intro q θ x hx
  have hol n := (rail_time hf.long.toStave ht hx.track θ n q).at_disc mem_disc_self
  constructor
  · intro n
    let L := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap
    have e : (fun r => L (f r θ x n)) = (fun r => f r θ x n) :=
      funext fun r => (hf.fair r θ hx).symm n
    exact ((hol n).difZ_linear L 1).symm.trans (congrArg (fun g => difZ g q 1) e)
  · intro n
    rw [Rail.dq, show (fun r => f r θ x (-n)) = fun r => rev (f r θ x n)
      from funext fun r => (hf.fair r θ hx).even n]
    exact (hol n).difZ_linear (lin_rev.mk' _) _

lemma Mute.pre {d} (hf : Mute T d f) : Mute T d f.pre :=
  fun _ hx hp _ _ _ => lop_eq_zero (fun _ _ => hf hx hp ..)

variable [TimeTheory] [IntegrationTheory] [GenericTheory] {v : ℝ}

lemma Load.pre (hf : Stave S T σ f) (p : Load T v f) :
    Load T (-21 + v) f.pre := by
  intro x hx q θ n
  rw [Rail.pre, ← Pi.smul_apply, ← lop_smul]
  exact lop_price ((LiftsOn.const _).smul (hf.lifts_q θ x hx.track n))
    (fun r _ => p hx r θ n)

lemma pre_dq (hf : Stave S T σ f) (ht : T.OK) (l : T.lower)
    (q θ x) (hx : x ∈ track T.r) (n) :
    f.dq.pre q θ x n = f q θ x n :=
  (difZ_lop (-21) (hf.string θ x hx n).band.hol (hf.lifts_q θ x hx n) q 1).symm.trans
    (hf.dq_pre ht l q θ x hx n)

lemma Load.dq (hf : Stave S T σ f) (p : Load T v f) : Load T v f.dq := by
  intro x hx q θ n
  have a := rail_time hf hx.band hx.track θ n q
  have l := a.at_disc mem_disc_self
  change Price v (key T x • difZ (fun u => f u θ x n) q 1)
  rw [← l.difZ_const_smul]
  exact (((Hol.const _).smul a).price_difZ_disc (fun u _ => p hx u θ n)
    mem_disc_self Price.one).mono (by simp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg
