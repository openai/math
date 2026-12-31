module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SweepWinder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveScreenKinScrew
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Pure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Purse

/-!
# Brace and charge rules in families

Here we prove the family rule for the local screen fit-correction
and its linearization. The bulk and the screen are on equal footing
for these estimates via the radial unfolding of the screen. We
compose with the local functions of the jet (`purse`), then integrate;
for the linearization we compose with their partial derivatives so
as to propagate packet cancellation as well.

This file also gives the exact parity, agreement, and linearity rules
and a path-derivative calculation before specialization/costing.
Together these give the brace theory, with short cost estimates
derived via amplification on local reels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Piano

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK Kin Kiosk Ext SS Filter Set
open scoped Matrix FastAdd
open Spy (Wallet Jet Pt jet purse put dput vault openVault Tender)

variable [Zoom]

variable {p : Pilot} {P T : K} {v w : ℝ}

/-! ## Pilot and stationary data -/

theorem cabin_exterior : cabin ⊆ extAF w :=
  fun _ h => Or.inl h.1

theorem station_slice {g : Inn} (hs : ∀ x ∈ extAF w, StationaryAt g x)
    {y} (hy : ktx T y ∈ cabin) (t) :
    g (ktx t y) = g (ktx T y) :=
  (congrArg g (Rock.clock_eq t (ktx T y))).trans (hs _ (cabin_exterior hy) _)

section

variable [AFTheory]

theorem reg_cabin (hw : 0 ≤ w) {g : Inn} (hg : RegAF w g) :
    RegularZ w g cabin where
  lifts := hg.lifts.mono fun _ ⟨_, hx, hy⟩ =>
    discAF_subset hw (cabin_exterior hx) (Spy.disc_sub hw (cabin_exterior hx) hy)
  hol _ hx := (hg.hol _ (cabin_exterior hx)).mono (Spy.disc_sub hw (cabin_exterior hx))

theorem wideStation {g : Inn} {a : Knob} (P) (hw : 0 ≤ w) (hg : RegAF w g)
    (hs : ∀ x ∈ extAF w, StationaryAt g x) (hsym : ∀ x ∈ extAF w, (g x).IsSymm)
    (ha : RegularZ w a.1 univ) : Wide P w (g, fun _ => a) where
  bulk := ⟨reg_cabin hw hg, fun x hx _ _ => hs x (cabin_exterior hx) _,
    fun _ _ hy => (Hol.const _).congr (fun t _ => (station_slice hs hy t).symm)⟩
  screen := ⟨(ha.comp (r := w) RegularZ.id'.snd (mapsTo_univ ..)
    (fun _ _ => by rw [kBall_prod]; exact fun _ h => h.2)).pair (.const a.2),
    fun _ _ _ => rfl, fun _ n => .const (a.point n)⟩
  sym _ hx := hsym _ (cabin_exterior hx)

theorem pilot_high (hp : p.Shape) {x} (hx : x ∈ cabin) : High 0 (p.g x - schwarz 1 x) :=
  let ⟨_, hv, h⟩ := hp.close
  let ⟨_, hs, he⟩ := AFTheory.exists_cost hp.width (cabin_exterior hx)
  ⟨_, by rw [one_mul]; exact add_pos_of_pos_of_nonneg hv hs, h.val (cabin_exterior hx) he⟩

variable [ToolsTheory]

theorem pilot_cost (hp : p.Shape) : CostF 0 p.g := by
  intro x hx
  rw [← sub_add_cancel (p.g x) (schwarz 1 x)]
  exact (pilot_high hp hx).price.add
    (Spy.Sound.pilot_crisp (schwarz_okay hp.width) (cabin_exterior hx)).price

theorem rest (hp : p.Shape) (P) : Reliable p P (restPair p) where
  wide := wideStation P hp.width hp.reg (fun _ h => (hp.toric _ h).time) hp.symm (.const 0)
  cost := ⟨pilot_cost hp, fun _ => ⟨.zero, .one, .zero⟩⟩
  close x _ := show High 0 (p.g x - _) by rw [sub_self]; exact High.zero

variable [AxK.Theory] [ArcTheory]

theorem pilotTender (hp : p.Shape) (T n) : Tender n.val (p.g (face T n)) :=
  (Spy.Tender.schwarz T n).near (by rw [sub_self]; exact High.zero)
    (pilot_high hp (face_mem_cabin ..))

end

theorem pilotYaw [AxK.Theory] (hp : p.Shape) (hv : 0 ≤ v) : YawF v p.g := by
  intro y hy
  have r := hol_rotM 0
  have m : Hol (fun φ => (rotM φ)ᵀ) (disc 0 0) :=
    fun _ h a i j => r h a j i
  exact (((r.mul (.const (p.g y))).mul m).congr
    (fun _ _ => ((hp.toric _ (cabin_exterior hy)).axial _).symm)).mono
      (fun _ h => High.mono h hv)

theorem pilot_jet [AFTheory] [ArcTheory] [Cal.ZoomTheory] (hp : p.Shape) (T n) :
    jet p.g (face T n) = jet p.g (face 0 n) := by
  have a t : face t n ∈ extAF p.width := cabin_exterior (face_mem_cabin ..)
  have e (d) (h : face 0 n + d ∈ extAF p.width) :
      p.g (face T n + d) = p.g (face 0 n + d) := by
    rw [← (hp.toric _ h).time T]
    congr 1; funext i
    cases i using Fin.cases with
    | zero =>
      change T + d 0 = 0 + d 0 + T
      rw [zero_add, add_comm]
    | succ => rfl
  have m t := Cal.niceM_zoom.mpr (hp.reg.holAt (a t))
  unfold jet
  refine congrArg₂ Prod.mk (by simpa using e 0 (by rw [add_zero]; exact a _)) ?_
  funext i
  rw [Spy.dm_eq (m _), Spy.dm_eq (m _)]
  apply difZ_congr_line
  let v : KV 4 := Pi.single i 1
  have ht := (Spy.at_line (face 0 n) v).contAtZ.tendsto
  rw [zero_smul, add_zero] at ht
  have b : ∀ᶠ x in nhdsZ (face 0 n), x ∈ extAF p.width := extAF_mem hp.width (a 0)
  exact (ht.eventually b).mono (fun _ => e _)

/-! ## Raw reel composition -/

def mismatch (p : Pilot) (c : Pair) (T : K) : KS2 → KMat 4 4 :=
  gap p c.1 (c.2 T) T

def stress (p : Pilot) (c : Pair) (b : Knob) (T : K) : KS2 → K :=
  field p c.1 (c.2 T) b T

def dMismatch (p : Pilot) (c h : Pair) (T : K) (n : KS2) :=
  cut n (h.1 (face T n)) - dpin p (c.2 T) (h.2 T) n

def dStress (p : Pilot) (c h : Pair) (b : Knob) (T : K) (n : KS2) :=
  dfield p c.1 h.1 (c.2 T) (h.2 T) b T n

section Reel

variable {X RX : Type} [Reps X RX] {R : Reel X} {b : Weight}

theorem reel_pilot [AFTheory] [ToolsTheory] [AxK.Theory]
    (hp : p.Shape) (hw : R.w = p.width) : R.F .base 0 (fun _ => p.g) where
  reg x := hw.symm ▸ ((reg_cabin hp.width hp.reg).mono (show R.set x ⊆ _ from fun _ h => h.1))
  price _ y hy := pilot_cost hp y hy.1
  joint := hp.reg.lifts.comp LiftsOn.id.snd (fun _ h => cabin_exterior h.1)
  yaw _ y hy := pilotYaw hp (R.hp hy.2) y hy.1
  arc _ _ _ _ _ _ hy := (Arc.const _).congr (fun _ _ =>
    (station_slice (fun _ h => (hp.toric _ h).time) hy _).symm)
  eq _ _ _ _ _ _ _ _ hy :=
    let e := station_slice (fun _ h => (hp.toric _ h).time) hy
    (e _).trans (e _).symm
  probe _ _ _ _ _ _ hy := (Hol.const _).congr (fun _ _ =>
    (station_slice (fun _ h => (hp.toric _ h).time) hy _).symm)

variable {A A' B B' : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A A']
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B B']

theorem reel_comp [AxK.Theory] {f : X → KV 4 → A} {g : A → B} {U}
    (hg : Hol g U) (hl : LiftsOn g U) (hf : R.F .base v f)
    (hm : ∀ x, MapsTo (f x) (R.halo x) U)
    (hp : ∀ x y, y ∈ R.set x → Price w (g (f x y))) :
    R.F .base w (fun x y => g (f x y)) := by
  have m (x) : MapsTo (f x) (R.set x) U :=
    fun _ h => hm x (subset_kThick h)
  exact {
    reg := fun x => ⟨hl.comp (hf.reg x).lifts (hm x),
      fun _ h => hg.comp ((hf.reg x).hol _ h) (fun _ a => hm x ⟨_, h, a⟩)⟩
    price := hp
    joint := hl.comp hf.joint (fun _ h => m _ h)
    yaw := fun x _ h => hg.comp (hf.yaw _ _ h) (fun _ _ => m x
      ⟨by change srad _ ∈ Icc 3 4; rw [srad_rot]; exact h.1, h.2⟩)
    arc := fun _ _ h _ d _ hy => hg (hf.arc _ _ h _ d _ hy) (fun z hz => m _
      ⟨hy, R.add_era (R.legs_era h z hz) d⟩)
    eq := fun _ _ _ _ h _ d _ hy => congrArg g (hf.eq _ _ _ _ h _ d _ hy)
    probe := fun _ _ _ h t _ hy => hg.comp (hf.probe _ _ _ h t _ hy) (fun _ _ =>
      m _ ⟨hy, R.probe_era h _⟩) }

/-- Composition of the linearization keeps packet tests. The price bound
is locally on a disc of width zero around each closed-domain value. -/
theorem reel_derivative [AxK.Theory] [WidthTheory] [ArcTheory] [KCartDiff]
    [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
    [AddCommGroup B'] [Module ℝ B'] [RepsCart B B']
    {f h : X → KV 4 → A} {g : A → B} {U u}
    (hg : Hol g U) (hl : LiftsOn g U) (ht : ∀ a ∈ U, disc 0 a ⊆ U)
    (hf : R.F .base u f) (hm : ∀ x, MapsTo (f x) (R.halo x) U)
    (hp : ∀ x y, y ∈ R.set x → ∀ a ∈ disc 0 (f x y), Price w (g a))
    (hh : R.F b v h) :
    R.F b (v+w) (fun x y => difZ g (f x y) (h x y)) := by
  have reg : RegularZ 0 g U :=
    ⟨hl.mono (fun _ ⟨_, ha, hb⟩ => ht _ ha hb), fun _ ha => hg.mono (ht _ ha)⟩
  have d (i) : R.F .base w (fun x y => difZ g (f x y) (Cart.unit i)) := by
    refine reel_comp (hg.hol_difZ_const ⟨0, ht⟩ (Cart.unit i))
      (reg.difZ_self (.const _)).liftsOn hf hm (fun x y hy => ?_)
    simpa using (reg.hol _ (hm x (subset_kThick hy))).price_difZ_disc
      (hp x y hy) mem_disc_self (Cart.price_unit i)
  let := Fintype.ofFinite (Cart.Index A)
  refine (Reel.F.sum_all (fun i => (Reel.F.coord_iff.mp hh i).smul' (d i))).congr
    (fun x _ h => ?_)
  exact (HolAt.difZ_eq_sum ⟨0, reg.hol _ (hm x h)⟩ _).symm

/-! ## The wallet on a reel -/

def button (b : Pt) : Knob := (fun _ => b.1, b.2)

def wallets (p : Pilot) (c : X → Pair) (a : Pt) (x : X) (y : KV 4) : Wallet :=
  put p (c x).1 ((c x).2 (y 0)) (button a) (y 0) (pointer y)

def dWallets (h : X → Pair) (x : X) (y : KV 4) : Wallet :=
  dput (h x).1 ((h x).2 (y 0)) (y 0) (pointer y)

structure Setup (p : Pilot) (R : Reel X) (c : X → Pair) : Prop where
  pilot : p.Shape
  width : R.w = p.width
  base : R.PairF .base 0 c
  close : ∀ x y, y ∈ R.set x → High 0 ((c x).1 y - p.g y)

/-- Screen density unfolded to the cabin. -/
abbrev Tape (R : Reel X) (b : Weight) (v : ℝ) (f : X → K → KS2 → A) : Prop :=
  R.F b v (fun x y => f x (y 0) (pointer y))

variable {a : Pt} {c h : X → Pair} [WidthTheory]

theorem tape_mean [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
    {f : X → K → KS2 → A} (hf : Tape R b v f) :
    R.F b v (fun x y => integralZ kArea2 (f x (y 0))) := by
  simpa only [Rock.face_zero, pointer_face] using Reel.F.mean_face hf

omit [WidthTheory] in
theorem nice_face {g : X → Inn} (hg : R.F b v g) {x} (ht : T ∈ R.era x) (n) :
    Cal.niceM (g x) (face T n) :=
  Cal.niceM_zoom.mpr ⟨_, (hg.reg x).hol _ ⟨face_mem_cabin .., ht⟩⟩

variable [Cal.ZoomTheory]

theorem jet_face {g : X → Inn} (hg : R.F b v g) :
    Tape R b (v - R.w) (fun x T n => jet (g x) (face T n)) :=
  (hg.trace_face.mono (sub_le_self _ R.hw)).pair (Reel.F.pi fun i =>
    (hg.deriv i).trace_face.congr (fun _ _ h =>
      (Spy.dm_eq (nice_face hg (halo_iff.mp h).2 _) i).symm))

theorem reel_dWallets (hh : R.PairF b v h) : R.F b (v - R.w) (dWallets h) :=
  Reel.F.zero.pair <| (Reel.F.zero.pair (jet_face hh.bulk)).pair
    ((hh.screen.mono (sub_le_self _ R.hw)).pair Reel.F.zero)

variable [AFTheory] [ToolsTheory] [AxK.Theory] [ArcTheory]

namespace Setup
variable (s : Setup p R c)
include s

theorem reel_wallets (ha : Price 0 a) : R.F .base (-R.w) (wallets p c a) := by
  rw [← zero_sub]
  have j := jet_face (reel_pilot s.pilot s.width)
  exact (Reel.F.direction.mono (sub_le_self _ R.hw)).pair
    (((j.congr (fun _ _ _ => pilot_jet s.pilot _ _)).pair (jet_face s.base.bulk)).pair
      ((s.base.screen.pair (.const ha)).mono (sub_le_self _ R.hw)))

omit [Cal.ZoomTheory] in
theorem vault_map (a x) : MapsTo (wallets p c a x) (R.halo x) vault :=
  fun _ h => ⟨pilotTender s.pilot .., (pilotTender s.pilot ..).near
    (show High 0 (_ - (pointer _).val) by erw [sub_self]; exact High.zero)
    (s.close _ _ ⟨face_mem .., (halo_iff.mp h).2⟩)⟩

variable [ElemTheory]

theorem purse_price (ha : Price 0 a) (x y) (hy : y ∈ R.set x)
    (u) (hu : u ∈ disc 0 (wallets p c a x y)) : Price (-R.w) (purse u) := by
  refine Spy.purse_price (Spy.vault_near (s.vault_map _ x (subset_kThick hy)) hu) R.hw ?_ ?_
  · have e := (((High.price hu).mono (neg_nonpos.mpr R.hw))).add
      ((s.reel_wallets ha).price x y hy)
    rw [sub_add_cancel] at e
    exact e.snd.fst
  · have m : Price 0 (wallets p c a x y).2.2 := ⟨s.base.screen.price x y hy, ha⟩
    rw [← sub_add_cancel u (wallets p c a x y)]
    exact (High.price hu).snd.snd.add m

theorem both (ha : Price 0 a) :
    Tape R .base (-R.w) (fun x T n =>
      (mismatch p (c x) T n, stress p (c x) (button a) T n)) :=
  (reel_comp Spy.purse_hol Spy.purse_lifts (s.reel_wallets ha) (s.vault_map a)
    (fun x y hy => s.purse_price ha x y hy _ mem_disc_self)).congr (fun _ _ _ => Spy.purse_face ..)

theorem dboth [KmanTheory] (hh : R.PairF b v h) (ha : Price 0 a) :
    Tape R b (v - R.w + -R.w) (fun x T n =>
      (dMismatch p (c x) (h x) T n, dStress p (c x) (h x) (button a) T n)) :=
  (reel_derivative Spy.purse_hol Spy.purse_lifts (fun _ hu _ => Spy.vault_near hu)
    (s.reel_wallets ha) (s.vault_map a) (s.purse_price ha) (reel_dWallets hh)).congr
      (fun x _ hy => Spy.purse_linear _ _ _ _ _ _ _ _
        (nice_face s.base.bulk (halo_iff.mp hy).2 _) (nice_face hh.bulk (halo_iff.mp hy).2 _)
        (Spy.vault_subset (s.vault_map a x hy)))

theorem gap : Tape R .base (-R.w) (fun x => mismatch p (c x)) :=
  (s.both Price.zero).fst

theorem work (ha : Price 0 a) : Tape R .base (-R.w) (fun x => stress p (c x) (button a)) :=
  (s.both ha).snd

end Setup
end Reel

/-! ## Winding -/

def keyA : Pt := (1, 0, 0)
def keyB : Pt := (0, 1, 0)
def keyC : Pt := (0, 0, 1)
theorem priceA : Price 0 keyA := ⟨.one, .zero, .zero⟩
theorem priceB : Price 0 keyB := ⟨.zero, .one, .zero⟩
theorem priceC : Price 0 keyC := ⟨.zero, .zero, .one⟩

def flag (x : KV 4) := -K.smoothTransition (7 - 2 * srad x)

theorem flap (f) (x) :
    (-wing f) x = flag x • f (x 0) (pointer x) :=
  (neg_smul ..).symm

section

variable {X RX : Type} [Reps X RX] {R : Reel X} {b : Weight} {c h : X → Pair}
variable [WidthTheory]

theorem reel_flag : R.F .base 0 (fun _ => flag) :=
  ((Reel.F.const (.ofNat 7)).sub (((Reel.F.const (.ofNat 2)).mul Reel.F.radius).mono
    (by rw [zero_add]))).smoothTransition.neg

theorem tape_flap {f : X → K → KS2 → KMat 4 4} (hf : Tape R b v f) :
    R.F b v (fun x => -wing (f x)) :=
  ((reel_flag.smul hf).congr (fun _ _ _ => (flap ..).symm)).mono (by rw [zero_add])

theorem tape_collect {f : X → K → Knob → KS2 → K}
    (hf : ∀ {a}, Price 0 a → Tape R b v (fun x T => f x T (button a))) :
    R.ScreenF b v (fun x T => collect (f x T)) :=
  (hf priceA).pair ((tape_mean (hf priceB)).pair (tape_mean (hf priceC)))

variable [AFTheory] [ToolsTheory] [AxK.Theory]

theorem rest_setup (hp : p.Shape) (hw : R.w = p.width) :
    Setup p R (fun _ => restPair p) :=
  ⟨hp, hw, ⟨reel_pilot hp hw, Reel.F.const priceB⟩,
    fun _ y _ => show High 0 (p.g y - p.g y) by rw [sub_self]; exact High.zero⟩

variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory]

namespace Setup

variable (s : Setup p R c)
include s

theorem postcard :
    R.ScreenF .base (-R.w) (fun x T => draft p (c x).1 ((c x).2 T) T) :=
  tape_collect (fun ha => s.work ha)

theorem wind [CovTheory] :
    R.PairF .base (-braceFee p) (fun x => brace p (c x)) := by
  have m : -braceFee p ≤ -R.w := by rw [s.width]; unfold braceFee; linarith [s.pilot.width]
  have d := (rest_setup s.pilot s.width).postcard
  have e (T) : draft p p.g stand T = draft p p.g stand 0 :=
    sub_eq_zero.mp ((atPilot s.pilot).msg_self T)
  have q : R.ScreenF .base (-R.w) (fun _ _ => draft p p.g stand 0) :=
    d.congr (fun _ y _ => congrArg (Knob.point (pointer y)) (e (y 0)))
  exact ⟨(tape_flap s.gap).mono m, (s.postcard.sub q).mono m⟩

theorem fold [KmanTheory] (hh : R.PairF b v h) :
    R.PairF b (v - braceFee p) (fun x => dBrace p (c x) (h x)) := by
  have m : v - braceFee p ≤ v - R.w + -R.w := by
    rw [s.width]; unfold braceFee; linarith [s.pilot.width]
  exact ⟨(tape_flap (s.dboth hh priceA).fst).mono m,
    (tape_collect (f := fun x T a => dStress p (c x) (h x) a T)
      (fun ha => (s.dboth hh ha).snd)).mono m⟩

end Setup
end

omit [Zoom] in
public theorem winder [AFTheory] [ToolsTheory] [AxK.Theory] [ArcTheory] [ElemTheory]
    [Cal.ZoomTheory] [CovTheory] [WidthTheory] : WinderTheory where
  wind hp hw hc hk := Setup.wind ⟨hp, hw, hc, hk⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Piano.winder

/-! ## Charges -/

section
variable {X RX : Type} [Reps X RX] {R : Reel X} {b : Weight} {c h : X → Pair}

abbrev Tone (R : Reel X) (b : Weight) (v : ℝ) (f : X → K → K) :=
  R.F b v (fun x y => f x (y 0))

variable [WidthTheory]

theorem tone_deriv {f : X → K → K} (hf : Tone R b v f) :
    Tone R b (v - R.w) (fun x T => difZ (f x) T 1) :=
  (hf.deriv 0).congr (fun _ _ _ => Loop.kD_time ..)

theorem tone_pair {f g : X → Dials} (hf : R.ScreenF b v f) (hg : R.ScreenF .base w g) :
    Tone R b (v+w) (fun x T => pair (f x T) (g x T)) :=
  let a : Tape R b (v+w) (fun x T n => (f x T).1 n * (g x T).1 n) := hf.fst.mul' hg.fst
  ((tape_mean a).add (hf.snd.fst.mul' hg.snd.fst)).add (hf.snd.snd.mul' hg.snd.snd)

theorem Setup.flow (s : Setup p R c) (hh : R.PairF b v h) {f : KV 4 → KV 4}
    (hf : R.F .base 0 (fun _ => f)) :
    Tone R b (v - R.w) (fun x => flux (c x).1 (h x).1 f) :=
  ((Reel.F.const (.ofNat 18)).mul
    (Reel.F.radial_form.neg.dot (hh.bulk.mulVec' (s.base.bulk.mulVec hf))).mean_face).mono
      (by simp [R.hw])

theorem Setup.tones [AxK.Theory] (s : Setup p R c) (hh : R.PairF b v h) :
    Tone R b (v - braceFee p) (fun x => timeCharge (c x) (h x)) ∧
    Tone R b (v - braceFee p) (fun x => axisCharge (c x) (h x)) := by
  have e : v - R.w ≤ v + (0 - R.w) := by simp [sub_eq_add_neg]
  have m : v - braceFee p ≤ v - R.w := by
    rw [s.width]; unfold braceFee; linarith [s.pilot.width]
  constructor
  · have g : R.ScreenF .base 0 (fun x T => lev ((c x).2 T)) := Reel.F.zero.pair s.base.screen.snd
    exact (((s.flow hh (.const price_dt)).add
      ((tone_pair hh.screen s.base.screen.time_knob).mono e)).sub
        ((tone_deriv (tone_pair hh.screen g)).mono (by rw [add_zero]))).mono m
  · have g : Tone R b v (fun x T => ((h x).2 T).2.2) := hh.screen.snd.snd
    exact (((s.flow hh Reel.F.axial).add
      ((tone_pair hh.screen s.base.screen.angular_knob).mono e)).sub (tone_deriv g)).mono m

end

/-! ## Exact fit -/

open Kin.Rock

variable {n : KS2} {A B G : KMat 4 4}

theorem wingShort (f) : ShortF (7/2) (wing f) := by
  intro x _ h
  rw [wing, K.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

theorem cut_both (a : A * tang n = A) (b : B * tang n = B) (G) :
    cut n (Aᵀ * G * B) = Aᵀ * G * B := by
  have e := congrArg Matrix.transpose a
  rw [Matrix.transpose_mul, transpose_tang] at e
  rw [cut, ← mul_assoc (tang n), ← mul_assoc (tang n), e, mul_assoc, b]

theorem cut_sq (n G) : cut n (cut n G) = cut n G := by
  simpa only [transpose_tang] using! cut_both (tang_sq n) (tang_sq n) G

theorem cut_add (n A B) : cut n (A+B) = cut n A + cut n B := by
  rw [cut, mul_add, add_mul]; rfl

theorem cut_sub (n A B) : cut n (A-B) = cut n A - cut n B := by
  rw [cut, mul_sub, sub_mul]; rfl

theorem cut_smul (n) (z : K) (A) : cut n (z • A) = z • cut n A := by
  rw [cut, mul_smul_comm, smul_mul_assoc]; rfl

section

variable [AxK.Theory] [WidthTheory] (p)

theorem wingFace (f T n) : wing f (face T n) = f T n := by
  change _ • f T (pointer _) = _
  rw [Spy.face_srad, pointer_face, K.smoothTransition.one_of_one_le (by norm_num), one_smul]

theorem fits (c) : Fits p (c.1 + (brace p c).1, c.2) := by
  intro T n
  change cut n (c.1 _ + -wing (mismatch p c) _) - pin p (c.2 T) n = 0
  rw [wingFace, mismatch, gap, ← sub_eq_add_neg, cut_sub, cut_sub, cut_sq, pin, cut_smul,
    cut_both (frame_tang ..) (frame_tang ..), sub_sub_cancel, sub_self]

theorem dfits (c h) : dFits p c (h.1 + (dBrace p c h).1, h.2) := by
  intro T n
  change cut n (h.1 _ + -wing (dMismatch p c h) _) = dpin p (c.2 T) (h.2 T) n
  rw [wingFace, dMismatch, ← sub_eq_add_neg, cut_sub, cut_sub, cut_sq, sub_sub_cancel]
  dsimp only [dpin]
  rw [cut_add, cut_smul, cut_smul, cut_add,
    cut_both (frame_tang ..) (frame_tang ..),
    cut_both (dframe_tang ..) (frame_tang ..),
    cut_both (frame_tang ..) (dframe_tang ..)]

end

theorem zero [CovTheory] (hp : p.Shape) : brace p (restPair p) = 0 := by
  refine Prod.ext (funext fun x => ?_) (funext (atPilot hp).msg_self)
  change -(_ • gap p p.g stand _ _) = 0
  rw [(atPilot hp).gap_self, smul_zero, neg_zero]

theorem both_sym (h : G.IsSymm) (A : KMat 4 4) : (Aᵀ * G * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, h,
    Matrix.transpose_transpose, mul_assoc]

theorem cut_sym (h : G.IsSymm) (n) : (cut n G).IsSymm :=
  by simpa only [transpose_tang] using! both_sym h (tang n)

variable {c d h k : Pair}

theorem braceSym (hp : p.Shape) (hc : SymF c.1) : SymF (brace p c).1 :=
  fun _ _ => (((cut_sym (hc _ (face_mem_cabin ..)) _).sub
    ((both_sym (hp.symm _ (cabin_exterior (face_mem_cabin ..))) _).smul _)).smul _).neg

theorem dboth_sym (h : G.IsSymm) (A B : KMat 4 4) :
    (Bᵀ * G * A + Aᵀ * G * B).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, h.eq, mul_assoc]
  exact add_comm ..

theorem dpinSym (hp : p.Shape) (a b n) : (dpin p a b n).IsSymm :=
  let m := hp.symm _ (cabin_exterior (face_mem_cabin 0 n))
  ((both_sym m _).smul _).add ((dboth_sym m _ _).smul _)

theorem dBraceSym (hp : p.Shape) (hh : SymF h.1) : SymF (dBrace p c h).1 :=
  fun _ _ => (((cut_sym (hh _ (face_mem_cabin ..)) _).sub (dpinSym hp ..)).smul _).neg

/-! ## The face germ -/

theorem dialNice (hc : Neat P c) (T) : (c.2 T).Nice := by
  obtain ⟨r, m⟩ := hc.screen.smooth
  refine ⟨r, m.fst.comp ((RegularZ.const T).pair .id') (mapsTo_univ ..) (fun _ _ => ?_)⟩
  rw [kBall_prod]
  exact fun _ h => ⟨mem_disc_self, h⟩

section

variable [KShellTheory]

theorem gentle (hc : Neat P c) (T) : Gentle T c.1 where
  smooth := hc.bulk.smooth.mono (by rintro _ ⟨_, rfl⟩; exact face_mem_cabin ..)
  symm _ := (hc.bulk.symmAt hc.sym (face_mem_cabin ..)).eventually_isSymm

theorem skin [AFTheory] [ToolsTheory] [AxK.Theory] [ArcTheory]
    (hp : p.Shape) (hc : Reliable p P c) (T) : SkinOK T c.1 :=
  have h (n) : Spy.Tender n.val (c.1 (face T n)) :=
    (pilotTender hp T n).near (by rw [sub_self]; exact High.zero)
      (hc.close _ (face_mem_cabin ..))
  ⟨gentle hc.wide.neat T, fun n => (h n).live.1,
    fun n => by rw [Spy.normSq_face]; exact (h n).pos⟩

/-- Agreement on the closed cabin implies agreement of the message. -/
theorem same_germ (hc : Neat P c) {g} (hg : Gentle T g) (e : EqOn c.1 g cabin) (n) :
    c.1 =ᶠ[nhdsZ (face T n)] g :=
  let ⟨_, r⟩ := hg.smooth
  cabin_spread (face_mem_cabin ..) (hc.bulk.holAt (face_mem_cabin ..))
    ⟨_, r.hol _ ⟨_, rfl⟩⟩ e

variable [CovTheory]

theorem dBrace_congr (p) (hc : Neat P c) (hd : Neat P d)
    (hh : Neat P h) (hk : Neat P k) (e : Same c d) (f : Same h k) :
    dBrace p c h = dBrace p d k := by
  have g : dMismatch p c h = dMismatch p d k := by
    funext T n
    rw [dMismatch, dMismatch, f.1 (face_mem_cabin T n), e.2, f.2]
  refine Prod.ext (congrArg (fun a => -wing a) g) (funext fun T => ?_)
  dsimp only [dBrace]
  rw [e.2, f.2]
  exact dmsg_germ _ (same_germ hc (gentle hd T) e.1) (same_germ hh (gentle hk T) f.1) ..

variable [Cal.ZoomTheory]

theorem msg_eq (hp : p.Shape) (hc : Neat P c) {g} (hg : Gentle T g)
    (e : EqOn c.1 g cabin) (a) : msg p c.1 a T = msg p g a T := by
  refine (atPilot hp).msg_congr ⟨?_, ?_⟩ a
  · rintro _ ⟨_, rfl⟩
    exact e (face_mem_cabin ..)
  · rintro _ ⟨_, rfl⟩
    exact EE.Spot.dm_congr (hc.bulk.niceM (face_mem_cabin ..)) (same_germ hc hg e _)

theorem brace_congr (hp : p.Shape) (hc : Neat P c) (hd : Neat P d) (e : Same c d) :
    brace p c = brace p d := by
  have g : mismatch p c = mismatch p d := by
    funext T n
    rw [mismatch, gap, mismatch, gap, e.1 (face_mem_cabin T n), e.2]
  refine Prod.ext (congrArg (fun a => -wing a) g) (funext fun T => ?_)
  dsimp only [brace]
  rw [e.2]
  exact msg_eq hp hc (gentle hd T) e.1 _

end

/-! ## Linearity -/

theorem df_add (a b n) :
    dframe (a+b) n = dframe a n + dframe b n := by
  simp only [dframe, Prod.snd_add, Prod.fst_add, add_smul]
  rw [add_add_add_comm, Matrix.add_vecMulVec]

theorem df_smul (z : K) (a n) : dframe (z • a) n = z • dframe a n := by
  simp only [dframe, Prod.smul_snd, Prod.smul_fst, smul_assoc, ← smul_add,
    Matrix.smul_vecMulVec]

theorem dpin_add (p a b c n) : dpin p a (b+c) n = dpin p a b n + dpin p a c n := by
  simp only [dpin, Prod.fst_add, Pi.add_apply, df_add, Matrix.transpose_add, add_mul,
    mul_add, smul_add, add_smul]
  abel

theorem dpin_smul (p a b n) (z : K) : dpin p a (z • b) n = z • dpin p a b n := by
  simp only [dpin, Prod.smul_fst, Pi.smul_apply, smul_assoc, df_smul, Matrix.transpose_smul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_comm z (1 + a.1 n)]

theorem dMismatch_add (p c h k T n) :
    dMismatch p c (h+k) T n = dMismatch p c h T n + dMismatch p c k T n := by
  simp only [dMismatch, Prod.fst_add, Prod.snd_add, Pi.add_apply, cut_add, dpin_add]
  abel

theorem dMismatch_smul (p c h T n) (z : K) :
    dMismatch p c (z • h) T n = z • dMismatch p c h T n := by
  simp only [dMismatch, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, cut_smul, dpin_smul, smul_sub]

theorem brace_fst (p c x) : (brace p c).1 x = flag x • mismatch p c (x 0) (pointer x) :=
  flap ..

theorem dBrace_fst (p c h x) :
    (dBrace p c h).1 x = flag x • dMismatch p c h (x 0) (pointer x) :=
  flap ..

section
variable [AFTheory] [ToolsTheory] [AxK.Theory] [ArcTheory] [KShellTheory] [CovTheory]

theorem dBrace_add (hp : p.Shape) (hc : Reliable p P c) (hh : Neat P h) (hk : Neat P k) :
    dBrace p c (h+k) = dBrace p c h + dBrace p c k := by
  refine Prod.ext (funext fun _ => ?_) (funext fun T => ?_)
  · rw [Prod.fst_add, Pi.add_apply, dBrace_fst, dBrace_fst, dBrace_fst, dMismatch_add, smul_add]
  · exact (atPilot hp).dmsg_add (skin hp hc T) (gentle hh T) (gentle hk T)
      (dialNice hc.wide.neat T) (dialNice hh T) (dialNice hk T)

theorem dBrace_smul (hp : p.Shape) (hc : Reliable p P c) (hh : Neat P h) (z : K) :
    dBrace p c (z • h) = z • dBrace p c h := by
  refine Prod.ext (funext fun _ => ?_) (funext fun T => ?_)
  · rw [Prod.smul_fst, Pi.smul_apply, dBrace_fst, dBrace_fst, dMismatch_smul, smul_comm]
  · exact (atPilot hp).dmsg_smul (skin hp hc T) (gentle hh T)
      (dialNice hc.wide.neat T) (dialNice hh T) _

end

/-! ## Parity by screw covariance -/

section

def flip (T : K) : Screw := ⟨T, T, true, 0, 1, 0⟩

theorem flip_angle (T x) : (flip T).angle x = 0 := by
  change 0 + 0 * _ = _
  rw [zero_mul, add_zero]

variable [AxK.Theory]

theorem flip_map (T x) : (flip T).map x = parity x := by
  rw [Screw.map, flip_angle]
  change ktx (T + 1 * (x 0 - T)) (ksp (moveM true 0 *ᵥ x)) = _
  rw [one_mul, add_sub_cancel, moveM_parity, parityM_mulVec]
  exact ktx_ksp (parity x)

theorem flip_jac (T x) : (flip T).jac x = parityM := by
  rw [Screw.jac, flip_angle]
  change moveM true 0 * kick 1 0 x = _
  rw [moveM_parity, kick_one, mul_one]

theorem flip_turn (T n) : (flip T).turn n = -n :=
  move_parity n

theorem flip_knob (hc : EvenPair c) (T) : (flip T).knob (c.2 T) = c.2 T := by
  refine Prod.ext (funext fun n => ?_) ?_
  · change (c.2 T).1 ((flip T).turn n) = _
    rw [flip_turn, hc.screen]
  · change (1 * _, 1 * _ + 0) = _
    rw [one_mul, add_zero, one_mul]

theorem flip_dknob (hc : EvenPair c) (T) : (flip T).dknob (c.2 T) = c.2 T := by
  simpa only [Screw.knob, flip, add_zero] using! flip_knob hc T

theorem dual_neg {a : Knob} (h : a = (flip T).dual a) (n) : a.1 (-n) = a.1 n :=
  calc a.1 (-n) = ((flip T).dual a).1 n := by
          change _ = 1 * a.1 ((flip T).turn n)
          rw [flip_turn, one_mul]
       _ = a.1 n := congrArg (fun b : Knob => b.1 n) h.symm

theorem flip_pull (hc : EvenPair c) (T) : EqOn c.1 ((flip T).pull c.1) cabin := by
  intro x hx
  rw [Screw.pull, flip_map,
    flip_jac, transpose_parityM, hc.bulk x hx, mul_assoc parityM _ parityM,
    mul_assoc _ parityM parityM, parityM_mul_self, mul_one, ← mul_assoc, parityM_mul_self, one_mul]

theorem pointer_flip {x} (hx : x ∈ cabin) : pointer (parity x) = -pointer x := by
  have hr : 0 < srad x := lt_of_lt_of_le (by norm_num) hx.1
  have hr' : 0 < srad (parity x) := srad_parity x ▸ hr
  apply normal_inj
  rw [← dr_eq_normal hr'.ne', dr_parity, dr_eq_normal hr.ne',
    ← move_parity, ← moveM_normal, moveM_parity, parityM_mulVec]

theorem flap_flip {f} (hf : ∀ T n, f T (-n) = parityM * f T n * parityM) :
    EvenF (-wing f) := by
  intro x hx
  rw [EvenAt, flap, flap, pointer_flip hx, hf, flag, srad_parity, mul_smul_comm, smul_mul_assoc]
  rfl

variable [CovTheory]

theorem mismatch_flip (hp : p.Shape) (hc : EvenPair c) (T n) :
    mismatch p c T (-n) = parityM * mismatch p c T n * parityM := by
  obtain ⟨a, b, _⟩ := (atPilot hp).screw_cuts (flip T) (c.2 T) 0 (-n)
  specialize a c.1
  rw [← flip_pull hc T (face_mem_cabin ..)] at a
  rw [flip_knob hc] at b
  rw [flip_turn, show - -n = n by exact Subtype.ext (neg_neg n.val),
    flip_jac, transpose_parityM] at a b
  unfold mismatch gap
  erw [a, b, mul_sub, sub_mul]
  rfl

theorem dMismatch_flip (hp : p.Shape) (hc : EvenPair c) (hh : EvenPair h) (T n) :
    dMismatch p c h T (-n) = parityM * dMismatch p c h T n * parityM := by
  obtain ⟨a, _, b⟩ := (atPilot hp).screw_cuts (flip T) (c.2 T) (h.2 T) (-n)
  specialize a h.1
  rw [← flip_pull hh T (face_mem_cabin ..)] at a
  rw [flip_knob hc, flip_dknob hh] at b
  rw [flip_turn, show - -n = n by exact Subtype.ext (neg_neg n.val),
    flip_jac, transpose_parityM] at a b
  unfold dMismatch
  erw [a, b, mul_sub, sub_mul]
  rfl

variable [AFTheory] [ToolsTheory] [ArcTheory] [KShellTheory]

theorem even [Cal.ZoomTheory] (hp : p.Shape) (hc : Reliable p P c) (ec : EvenPair c) :
    EvenPair (brace p c) where
  bulk := flap_flip (mismatch_flip hp ec)
  screen T :=
    have q := hc.wide.neat
    have a := (atPilot hp).screw_msg (flip T) zero_lt_one (skin hp hc T) (dialNice q T)
    have g := regularity.screw_gentle (flip T) (gentle q T)
    dual_neg <| (msg_eq hp q g (flip_pull ec T) (c.2 T)).trans (by rwa [flip_knob ec] at a)

theorem dEven (hp : p.Shape) (hc : Reliable p P c) (hh : Neat P h)
    (ec : EvenPair c) (eh : EvenPair h) : EvenPair (dBrace p c h) where
  bulk := flap_flip (dMismatch_flip hp ec eh)
  screen T :=
    have q := hc.wide.neat
    have a := (atPilot hp).screw_dmsg (flip T) zero_lt_one
      (skin hp hc T) (gentle hh T) (dialNice q T) (dialNice hh T)
    have g := regularity.screw_gentle (flip T) (gentle q T)
    have g' := regularity.screw_gentle (flip T) (gentle hh T)
    dual_neg <| (dmsg_germ p (same_germ q g (flip_pull ec T))
      (same_germ hh g' (flip_pull eh T)) (c.2 T) (h.2 T)).trans
      (by rwa [flip_knob ec, flip_dknob eh] at a)

end

/-! ## Testing on a leg and differentiating -/

section

variable {R : Reel K} {b : Weight}

def Stroke (R : Reel K) (T : K) : Prop :=
  (id, fun _ => T) ∈ R.legs

variable {A RA : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A RA]

structure Ink (v : ℝ) (f : K → A) : Prop where
  arc : Arc f
  price : ∀ z ∈ delta, Price v (f z)

namespace Stroke

variable (s : Stroke R T)
include s

theorem era {z} (hz : z ∈ delta) : T ∈ R.era z :=
  R.legs_era s z hz

theorem ink {f : K → KV 4 → A} (hf : R.F b v f) {x} (hx : x ∈ cabin) (ht : x 0 = T) :
    Ink v (fun z => f z x) where
  arc := by
    subst T
    have hy : ktx 0 (ksp x) ∈ cabin := hx
    simpa only [add_zero, ktx_ksp] using! hf.arc _ _ s _ High.zero _ hy
  price z hz := hf.price _ _ ⟨hx, ht.symm ▸ s.era hz⟩

theorem tone {f} (hf : Tone R b v f) : Ink v (fun z => f z T) :=
  s.ink hf (face_mem_cabin T (KSph.toSph 0)) rfl

variable [WidthTheory]

theorem screen {a} (ha : R.ScreenF b v a) (n) :
    Ink v (fun z => readK (a z) (T, n)) := by
  simpa only [display, face_zero, pointer_face] using s.ink ha (face_mem_cabin T n) rfl

theorem tape {f : K → K → KS2 → A} (hf : Tape R b v f) (n) :
    Arc (fun z => f z T n) := by
  simpa only [face_zero, pointer_face] using (s.ink hf (face_mem_cabin T n) rfl).arc

theorem lifts_tape {f : K → K → KS2 → K} (hf : Tape R b v f) {z} (hz : z ∈ delta) :
    Lifts (f z T) :=
  (Slab.lifts_spoke (hf.reg z).liftsOn (.const T) (.const 3) .id
    (fun _ _ => ⟨face_mem_cabin .., s.era hz⟩)).congr
    (fun n _ => congrArg (f z T) (pointer_face T n))

end Stroke

namespace Setup

variable [WidthTheory] [AFTheory] [ToolsTheory] [AxK.Theory] [ArcTheory] [ElemTheory]
  [Cal.ZoomTheory]
variable (s : Setup p R (fun z => c + z • h))
include s

theorem shoots_bulk (st : Stroke R T) (x) (ht : x 0 = T) :
    Shoots (fun z => (brace p (c + z • h)).1 x) ((dBrace p c h).1 x) := by
  simp only [brace_fst, dBrace_fst, ht]
  have a := Shoots.of_arc (st.tape s.gap (pointer x))
  have d : difZ (fun z : K => mismatch p (c + z • h) T (pointer x)) 0 1 = _ :=
    Spy.dif_gap p c.1 h.1 (c.2 T) (h.2 T) T (pointer x)
  rw [d] at a
  simpa only [zero_smul, zero_add] using! (Shoots.const (flag x)).smul a

theorem shoots_screen [IntegrationTheory] [KAreaRender] (st : Stroke R T) (n) :
    Shoots (fun z => readK (brace p (c + z • h)).2 (T, n)) (readK (dBrace p c h).2 (T, n)) := by
  have pt {a} (ha : Price 0 a) (n) :
      Shoots (fun z => stress p (c + z • h) (button a) T n) (dStress p c h (button a) T n) :=
    .of_arc (st.tape (s.work ha) n)
  have avg {a} (ha : Price 0 a) :=
    Shoots.integral (μ := kArea2) (f := fun z => stress p (c + z • h) (button a) T)
      (fun n _ => pt ha n)
      (fun _ hz => (st.lifts_tape (s.work ha) hz).mono (subset_univ _))
  have all := (pt priceA n).pair ((avg priceB).pair (avg priceC))
  simpa only [sub_zero] using! all.sub (Shoots.const ((draft p p.g stand 0).point n))

end Setup
end

/-! ## Constant specialization

A single probe profile lets us extract normal, yaw and hollow
statements at once. For improved scan at a single time, include
it in this profile.
-/

structure Pitch (p : Pilot) (P : K) (c : Pair) : Prop where
  pilot : p.Shape
  pos : 0 < P
  data : Reliable p P c

namespace Pitch

variable (m : Pitch p P c)

def profile {q : K → ℝ} (hw : 0 ≤ w) (hq : ∀ t, q t ≤ p.width) : Plain where
  P := P
  w := p.width
  p := w
  probes := {q}
  pos := m.pos
  hw := m.pilot.width
  hp := hw
  le := by rintro _ rfl; exact hq

variable [WidthTheory]
variable {q : K → ℝ}

theorem setup (hw : 0 ≤ w) (hq : ∀ t, q t ≤ p.width)
    (hy : Yaw w c) (hs : ∀ t, Scan t (q t) c) :
    Setup p (m.profile hw hq).reel (fun _ => c) :=
  ⟨m.pilot, rfl, (m.profile hw hq).const_pair.mpr
    (.base m.data.wide m.data.cost hy (by intro r hr; rw [show r = q from hr]; exact hs)),
    fun _ _ h => m.data.close _ h.1⟩

theorem tone_base {σ : Plain} {f : K → K} (hf : Tone σ.reel .base v (fun _ => f))
    (hq : q ∈ σ.probes) : Loop σ.P f ∧ ∀ t, Hol f (disc (q t) t) :=
  let b := (σ.bulk_iff.mp hf).2 0 High.zero
  ⟨Loop.of_field b.wide.neat, fun t => b.probe q hq t _ (face_mem_cabin t (KSph.toSph 0))⟩

theorem tone_packet {σ : Plain} {f : K → K} (hf : Tone σ.reel .packet v (fun _ => f))
    (hq : q ∈ σ.probes) : Hollow σ.P q f :=
  ((σ.bulk_iff.mp hf).2 0 High.zero).probe q hq _ (face_mem_cabin 0 (KSph.toSph 0))

structure ShowBase (p : Pilot) (P : K) (c : Pair) (w : ℝ) (q : K → ℝ) : Prop where
  wide : Wide P p.width (brace p c)
  cost : Cost (-braceFee p) (brace p c)
  yaw : Yaw w (brace p c)
  scan : ∀ t, Scan t (q t) (brace p c)

structure ShowLin (p : Pilot) (P : K) (c h : Pair) (w : ℝ) (q : K → ℝ) : Prop where
  wide : Wide P p.width (dBrace p c h)
  yaw : Yaw w (dBrace p c h)
  scan : ∀ t, Scan t (q t) (dBrace p c h)
  time : Loop P (timeCharge c h) ∧ ∀ t, Hol (timeCharge c h) (disc (q t) t)
  spin : Loop P (axisCharge c h) ∧ ∀ t, Hol (axisCharge c h) (disc (q t) t)

open Classical in
def test (T : K) (v : ℝ) (t : K) : ℝ := if t = T then min v 0 else 0

omit [WidthTheory] in
theorem test_scan (hh : Wide P w h) (hs : Scan T v h) (t) :
    Scan t (test T v t) h := by
  unfold test
  split
  · subst t
    rcases le_total v 0 with a|a
    · rwa [min_eq_left a]
    · rw [min_eq_right a]; exact hh.scan _
  · exact hh.scan _

omit [WidthTheory] in
theorem test_le : test T v T ≤ v := by rw [test, ite_eq_left rfl]; exact min_le_left ..

include m

theorem y : Yaw p.width c := m.data.wide.yaw m.pilot.width

omit [WidthTheory] in
theorem test_bound (t) : test T v t ≤ p.width := by
  apply le_trans _ m.pilot.width
  unfold test
  split
  · exact min_le_right ..
  · exact le_rfl

variable [AFTheory] [ToolsTheory] [AxK.Theory] [Cal.ZoomTheory] [ArcTheory] [ElemTheory]

section
variable [CovTheory]

theorem baseShow (hw : 0 ≤ w) (hq : ∀ t, q t ≤ p.width)
    (hy : Yaw w c) (hs : ∀ t, Scan t (q t) c) :
    ShowBase p P c w q :=
  let b := (m.profile hw hq).const_pair.mp (m.setup hw hq hy hs).wind
  ⟨b.wide (braceSym m.pilot m.data.wide.sym), b.cost, b.yaw, b.scan rfl⟩

theorem baseYaw (hw : 0 ≤ w) (hy : Yaw w c) : ShowBase p P c w (fun _ => 0) :=
  m.baseShow hw (fun _ => m.pilot.width) hy m.data.wide.scan

theorem base : ShowBase p P c p.width (fun _ => 0) :=
  m.baseYaw m.pilot.width m.y

theorem baseScan (hs : Scan T v c) : Scan T v (brace p c) :=
  ((m.baseShow m.pilot.width m.test_bound m.y (test_scan m.data.wide hs)).scan T).mono test_le

end

variable [KmanTheory]

theorem linShow (hh : Wide P p.width h) (hw : 0 ≤ w) (hq : ∀ t, q t ≤ p.width)
    (hy : Yaw w c) (hy' : Yaw w h) (hs : ∀ t, Scan t (q t) c) (hs' : ∀ t, Scan t (q t) h) :
    ShowLin p P c h w q := by
  have s := m.setup hw hq hy hs
  obtain ⟨u, k⟩ := Kiosk.exists_cost hh.neat m.pos
  have a := (m.profile hw hq).const_pair.mpr (.base hh k hy'
    (by intro r hr; rw [show r = q from hr]; exact hs'))
  have b := (m.profile hw hq).const_pair.mp (s.fold a)
  obtain ⟨d, e⟩ := s.tones a
  exact ⟨b.wide (dBraceSym m.pilot hh.sym), b.yaw, b.scan rfl, tone_base d rfl, tone_base e rfl⟩

theorem linYaw (hh : Wide P p.width h) (hw : 0 ≤ w) (hy : Yaw w c) (hy' : Yaw w h) :
    ShowLin p P c h w (fun _ => 0) :=
  m.linShow hh hw (fun _ => m.pilot.width) hy hy' m.data.wide.scan hh.scan

theorem lin (hh : Wide P p.width h) : ShowLin p P c h p.width (fun _ => 0) :=
  m.linYaw hh m.pilot.width m.y (hh.yaw m.pilot.width)

theorem linScan (hh : Wide P p.width h) (hs : Scan T v c) (hs' : Scan T v h) :
    Scan T v (dBrace p c h) ∧
      Hol (timeCharge c h) (disc v T) ∧ Hol (axisCharge c h) (disc v T) :=
  let b := m.linShow hh m.pilot.width m.test_bound m.y (hh.yaw m.pilot.width)
    (test_scan m.data.wide hs) (test_scan hh hs')
  ⟨(b.scan T).mono test_le, (b.time.2 T).mono (disc_anti test_le),
    (b.spin.2 T).mono (disc_anti test_le)⟩

theorem packet (hh : Wide P p.width h) (hq : ∀ t, q t ≤ p.width)
    (hs : ∀ t, Scan t (q t) c) (hp : HollowPair P q h) :
    HollowPair P q (dBrace p c h) ∧ Hollow P q (timeCharge c h) ∧ Hollow P q (axisCharge c h) := by
  have s := m.setup m.pilot.width hq m.y hs
  obtain ⟨u, k⟩ := Kiosk.exists_cost hh.neat m.pos
  have a := (m.profile m.pilot.width hq).const_pair.mpr (.packet hh k (hh.yaw m.pilot.width)
    (by intro r hr; rw [show r = q from hr]; exact hp))
  obtain ⟨d, e⟩ := s.tones a
  exact ⟨((m.profile m.pilot.width hq).const_pair.mp (s.fold a)).hollow rfl,
    tone_packet d rfl, tone_packet e rfl⟩

end Pitch

/-! ## Short curves

For a small difference we amplify it first, forming a priced arc.
Inclusion in all analytic and nonsingular loci need hold only
locally in time. In particular the amplified variation may not be
small elsewhere.
-/

namespace Ink

variable [ArcTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : K → A}

theorem lip (hf : Ink v f) (hw : 0 < w) :
    Price (w + v) (f (mon w) - f 0) := by
  obtain ⟨ha, hp⟩ := hf
  have g := ha.hol
  have m : mon w ∈ delta := (Price.mon w).high hw
  rw [delta_eq_disc] at g m hp
  rw [add_comm]
  simpa only [sub_zero] using
    g.price_sub_disc hp m mem_disc_self (by rw [sub_zero]; exact Price.mon w)

theorem quad (hf : Ink v f) {a} (hs : Shoots f a) (hw : 0 < w) :
    Price (2*w + v) (f (mon w) - f 0 - mon w • a) := by
  obtain ⟨ha, hp⟩ := hf
  have g := ha.hol
  have m : mon w ∈ delta := (Price.mon w).high hw
  rw [delta_eq_disc] at g m hp
  have e := g.price_sub_difZ_disc hp m (by rw [sub_zero]; exact Price.mon w)
  rw [sub_zero, sub_zero, (ha.atZ zero_mem_delta).difZ_eq_smul, hs.val] at e
  rwa [add_comm]

end Ink

structure Dash (T : K) (v : ℝ) (f : K → Pair) : Prop where
  bulk (x) : x ∈ cabin → Price 0 (x 0 - T) → Ink v (fun z => (f z).1 x)
  screen (u) : Price 0 (u - T) → ∀ n, Ink v (fun z => readK (f z).2 (u, n))

namespace Dash

variable {f : K → Pair}

theorem start (hf : Dash T v f) : Short T v (f 0) :=
  ⟨fun _ hx ht => (hf.bulk _ hx ht).price 0 High.zero,
    fun _ ht n => (hf.screen _ ht n).price 0 High.zero⟩

theorem lip [ArcTheory] (hf : Dash T v f) (hw : 0 < w) :
    Short T (w + v) (f (mon w) - f 0) :=
  ⟨fun x hx ht => (hf.bulk x hx ht).lip hw, fun _ ht n => (hf.screen _ ht n).lip hw⟩

end Dash

def slope (w : ℝ) (c d : Pair) : Pair := mon (-w) • (d - c)

theorem hit (w c d) : mon w • slope w c d = d - c := by
  rw [slope, mon_neg, smul_inv_smul₀ (mon_pos w).ne']

theorem hit_end (w c d) : c + mon w • slope w c d = d := by rw [hit, add_sub_cancel]

theorem shortSlope (hs : Short T (v+w) (d-c)) : Short T v (slope w c d) :=
  (hs.smul (.mon _)).mono (by linarith)

theorem wideSlope (hc : Wide P v c) (hd : Wide P v d) (w) : Wide P v (slope w c d) :=
  (hd.sub hc).smul _

namespace Pitch

variable (m : Pitch p P c)

abbrev rail (T : K) : Reel K := (Plain.simple m.pos m.pilot.width).reel.tray T

theorem stroke {u} (ht : Price 0 (u - T)) : Stroke (m.rail T) u :=
  (Plain.simple m.pos m.pilot.width).tray_leg ht

theorem center (T) : Stroke (m.rail T) T :=
  m.stroke (by rw [sub_self]; exact Price.zero)

variable [WidthTheory]

theorem dash {f} (hf : (m.rail T).PairF .base v f) : Dash T v f :=
  ⟨fun _ hx ht => (m.stroke ht).ink hf.bulk hx rfl, fun _ ht => (m.stroke ht).screen hf.screen⟩

theorem rail_fixed (hh : Wide P p.width h) (hs : Short T v h) :
    (m.rail T).PairF .base v (fun _ => h) := by
  obtain ⟨u, k⟩ := Kiosk.exists_cost hh.neat m.pos
  have b := (Plain.simple m.pos m.pilot.width).const_pair.mpr (Plain.simple_pair _ _ hh k)
  exact ⟨(b.bulk.tray T).reprice (fun _ _ hx => hs.bulk _ hx.1 hx.2.2),
    (b.screen.tray T).reprice (fun _ _ hx => hs.screen _ hx.2.2 _)⟩

theorem rail_rest (T) : Setup p (m.rail T) (fun _ => c) :=
  ⟨m.pilot, rfl, m.rail_fixed m.data.wide (.of_cost m.data.cost T), fun _ _ hx =>
    m.data.close _ hx.1⟩

theorem rail_id (T) : (m.rail T).F .base 0 (fun z _ => z) := by
  let σ := Plain.simple m.pos m.pilot.width
  have k (z : K) (hz : z ∈ delta) : σ.Bulk .base 0 (fun _ => z) :=
    (σ.bulk_iff.mp (Reel.F.const (High.price hz))).2 z hz
  exact (σ.bulk_iff.mpr ⟨fun _ _ => Arc.id, k⟩).tray T

theorem rail_line (hh : Wide P p.width h) (hk : Wide P p.width k)
    (hs : Short T v h) (hs' : Short T v k) :
    (m.rail T).PairF .base v (fun z => h + z • k) :=
  let a := m.rail_fixed hh hs
  let b := m.rail_fixed hk hs'
  ⟨a.bulk.add (((m.rail_id T).smul b.bulk).mono (by rw [zero_add])),
    a.screen.add (((m.rail_id T).smul b.screen).mono (by rw [zero_add]))⟩

theorem rail_setup (hh : Wide P p.width h) (hs : Short T 0 h) :
    Setup p (m.rail T) (fun z => c + z • h) where
  pilot := m.pilot
  width := rfl
  base := m.rail_line m.data.wide hh (.of_cost m.data.cost T) hs
  close z x hx := by
    change High 0 (c.1 x + z • h.1 x - _)
    rw [add_sub_right_comm]
    exact (m.data.close _ hx.1).add (by zprice [show High 0 z from hx.2.1, hs.bulk x hx.1 hx.2.2])

theorem rail_slope (hd : Reliable p P d) (hs : Short T w (d-c)) :
    Setup p (m.rail T) (fun z => c + z • slope w c d) :=
  m.rail_setup (wideSlope m.data.wide hd.wide _) (shortSlope (hs.mono (by rw [zero_add])))

variable [AFTheory] [ToolsTheory] [AxK.Theory] [ArcTheory] [ElemTheory] [Cal.ZoomTheory]

section
variable [CovTheory]

include m

theorem baseLip (hd : Reliable p P d) (hs : Short T w (d-c)) :
    Short T (w - braceFee p) (brace p d - brace p c) := by
  rcases le_or_gt w 0 with hw|hw
  · have md : Pitch p P d := ⟨m.pilot, m.pos, hd⟩
    exact .of_cost ((md.base.cost.sub m.base.cost).mono (by linarith)) T
  · simpa only [hit_end, zero_smul, add_zero] using!
      (m.dash (m.rail_slope hd hs).wind).lip hw

variable [IntegrationTheory] [KBridgeTheory]

theorem taylor {h : Pair} (s : Setup p (m.rail T) (fun z => c + z • h)) (hw : 0 < w) :
    Short T (2*w - braceFee p)
      (brace p (c + mon w • h) - brace p c - mon w • dBrace p c h) := by
  have f := m.dash s.wind
  constructor
  · intro x hx ht
    simpa only [zero_smul, add_zero] using!
      (f.bulk x hx ht).quad (s.shoots_bulk (m.stroke ht) x rfl) hw
  · intro u ht n
    simpa only [zero_smul, add_zero] using!
      (f.screen u ht n).quad (s.shoots_screen (m.stroke ht) n) hw

end

variable [KmanTheory]
include m

theorem linCost (hh : Wide P p.width h) (hs : Short T v h) :
    Short T (v - braceFee p) (dBrace p c h) ∧
    Price (v - braceFee p) (timeCharge c h T) ∧
    Price (v - braceFee p) (axisCharge c h T) :=
  let s := m.rail_rest T
  let f := m.rail_fixed hh hs
  ⟨(m.dash (s.fold f)).start, ((m.center T).tone (s.tones f).1).price 0 High.zero,
    ((m.center T).tone (s.tones f).2).price 0 High.zero⟩

theorem linLip (hh : Wide P p.width h) (hd : Reliable p P d) (hk : Wide P p.width k)
    (hw : 0 ≤ w) (hs : Short T w (c-d)) (hi : Short T v h) (hj : Short T (v+w) (h-k)) :
    Short T (v+w - braceFee p) (dBrace p c h - dBrace p d k) ∧
    Price (v+w - braceFee p) (timeCharge c h T - timeCharge d k T) ∧
    Price (v+w - braceFee p) (axisCharge c h T - axisCharge d k T) := by
  rcases hw.eq_or_lt with rfl|hw
  · rw [add_zero] at hj ⊢
    have hk' : Short T v k := by simpa using hi.sub hj
    have md : Pitch p P d := ⟨m.pilot, m.pos, hd⟩
    obtain ⟨a, b, g⟩ := m.linCost hh hi
    obtain ⟨a', b', g'⟩ := md.linCost hk hk'
    exact ⟨a.sub a', b.sub b', g.sub g'⟩
  · have s := m.rail_slope hd hs.sub_symm
    have f := m.rail_line hh (wideSlope hh hk w) hi (shortSlope hj.sub_symm)
    obtain ⟨a, b⟩ := s.tones f
    rw [add_comm v w, add_sub_assoc]
    simpa only [hit_end, zero_smul, add_zero] using
      And.intro ((m.dash (s.fold f)).lip hw).sub_symm
        (And.intro (((m.center T).tone a).lip hw).sub_symm
          (((m.center T).tone b).lip hw).sub_symm)

variable [CovTheory] [KShellTheory]

theorem linAt (hh : Wide P p.width h) : DBraceAt p P c h where
  wide := (m.lin hh).wide
  even := dEven m.pilot m.data hh.neat
  yaw hw a b := (m.linYaw hh hw a b).yaw
  scan a b := (m.linScan hh a b).1
  hollow a b d := (m.packet hh a b d).1
  lifts_charge := ⟨(m.lin hh).time.1.lifts, (m.lin hh).spin.1.lifts⟩
  per_charge := ⟨(m.lin hh).time.1.per, (m.lin hh).spin.1.per⟩
  scan_charge a b := (m.linScan hh a b).2
  hollow_charge a b d := (m.packet hh a b d).2
  cost := m.linCost hh
  lip := m.linLip hh
  congr hd hk e f := by
    rw [dBrace_congr p m.data.wide.neat hd.wide.neat hh.neat hk.neat e f]
    exact Same.refl _
  add hk := dBrace_add m.pilot m.data hh.neat hk.neat
  smul := dBrace_smul m.pilot m.data hh.neat

variable [IntegrationTheory] [KBridgeTheory]

theorem baseAt : BraceAt p P c where
  wide := m.base.wide
  even := even m.pilot m.data
  yaw hw hy := (m.baseYaw hw hy).yaw
  scan := m.baseScan
  cost := m.base.cost
  congr hd e := by
    rw [brace_congr m.pilot m.data.wide.neat hd.wide.neat e]; exact Same.refl _
  lip hd hs := (m.baseLip hd hs.sub_symm).sub_symm
  quad {d T w} hd hw hs := by
    rcases hw.eq_or_lt with rfl|hw
    · rw [mul_zero]
      exact (m.baseLip hd hs).sub (m.linCost (hd.wide.sub m.data.wide) hs).1
    · have t := m.taylor (m.rail_slope hd hs) hw
      rwa [hit_end, ← (m.linAt (wideSlope m.data.wide hd.wide w)).smul, hit] at t

end Pitch

omit [Zoom] in
public theorem braceRules [AFTheory] [ToolsTheory] [AxK.Theory] [ArcTheory] [ElemTheory]
    [Cal.ZoomTheory] [CovTheory] [WidthTheory] [KmanTheory] [KShellTheory]
    [KBridgeTheory] [IntegrationTheory] : BraceTheory where
  wing_face := wingFace
  wing_short := wingShort
  wide_station := wideStation
  ops hp hP :=
    ⟨rest hp _, zero hp, fits _, dfits _,
      fun hc => Pitch.baseAt ⟨hp, hP, hc⟩,
      fun hc => Pitch.linAt ⟨hp, hP, hc⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Piano.braceRules

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Piano
