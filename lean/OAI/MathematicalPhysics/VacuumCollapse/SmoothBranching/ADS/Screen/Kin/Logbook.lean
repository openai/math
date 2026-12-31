module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.CabinDR

/-!
# Ledger

Return the kinematic work and compatibility identities to lab units
and put together the fixed-axis part of CollarTheory.

* `booked`: state and tangent algebra; loads; bare and full Green.
* `aligned`: at zero load we can linearize compatibility; `balance`:
  torque identity. Also `force_balance` preparing for ForceTheory.
* `fixed`, `varyLoad`: variation along a path in fixed axes.
* Also prepare for varying axes: `Walk.Proposed` gives sufficient
  hypotheses on a tangent for trimming; `Walk.variation` further
  assumes the state path in fixed axes or with residual zero,
  and the tangent transparent on the exterior linearized residual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Logbook

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Ext Filter
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/- Uniform implementation sections with full contract context. -/

set_option linter.unusedSectionVars false

open Cal Ext.EE.Spot Surf AxK
open Bridge hiding srad
open Work BaseWork Face Rock Kiosk

variable [GenericTheory] [ElemTheory] [ArcTheory] [KmanTheory] [Cal.ZoomTheory]
  [AxK.Theory] [WAction.Skin.Theory] [IntegrationTheory] [KBridgeTheory]
  [TorusAPI.SpaceTheory] [TorusAPI.HaarTheory]
  [LinearTheory] [EE.Theory] [WAction.Theory] [ADS.Collar.Theory]
  [AFTheory] [SS.ToolsTheory] [WidthTheory] [KShellTheory]
  [Feedback] [RelayTheory]
variable [DetuneTheory]

open CabinDR

variable {N : Panel} {σ : Speed} {Q : KMat 3 3} {b h j : Burden} {κ χ : Signal}

/-! ## Regions -/

lemma tiny {p} (hp : 0 < p) {c : K} (hc : Price 0 c) : c * mon p < 1 := by
  have h := (hc.mul (Price.mon p)).high (by simpa : 0 < 0+p)
  have i := h.abs_lt ExactPrice.one.low
  rw [abs_one] at i
  exact (le_abs_self _).trans_lt i

lemma lifePos : 0 < life := Nat.cast_pos.mpr (s_pos (by decide))

lemma room : 2*ftn < 1 := tiny lifePos (.ofNat _)

lemma pos : 0 < ftn := mon_pos _

lemma period : 0 < cycle := div_pos K.pi_pos pos

lemma gate_nn : 0 ≤ gate := (bounds pos room).1

lemma gate_middle : gate < 2*ftn := (bounds pos room).2.1

lemma gate_one : gate < 1 := gate_middle.trans room

abbrev middle := 2*ftn
abbrev innerShell := cabinShell ftn
abbrev band := fieldShell ftn
abbrev exterior := shell middle 1

lemma sub : innerShell ⊆ band := cabin_sub room

lemma beyond : exterior ⊆ band :=
  fun _ hx => ⟨gate_middle.le.trans hx.1, hx.2⟩

lemma widthPos (w : N.q.Worthy) : 0 < N.q.width :=
  lt_of_lt_of_le (Nat.cast_pos.mpr (c_pos (by decide))) w.width_lo

def edge (N : Panel) (u : K) := 3 + u * mon N.q.width

lemma edge_lt (w : N.q.Worthy) {u : K} (h : u ≤ 6) : edge N u < 4 :=
  lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (mon_pos _).le))
    (by linarith only [tiny (widthPos w) (Price.ofNat 6)])

lemma edge_one (N : Panel) : edge N 1 = 3 + mon N.q.width := by rw [edge, one_mul]

lemma rim_eq (N : Panel) (u) : rim N u = edge N u * ftn / 2 := by
  rw [rim, edge, mul_comm]

lemma rim_lt (w : N.q.Worthy) {u : K} (h : u ≤ 6) : rim N u < middle := by
  rw [rim_eq, middle]
  linarith only [mul_lt_mul_of_pos_right (edge_lt w h) pos]

lemma rim_mono (N : Panel) : StrictMono (rim N) := by
  intro u v h
  rw [rim, rim]
  gcongr
  · exact pos
  · exact mon_pos _

lemma rim_zero (N : Panel) : rim N 0 = gate := by rw [rim, zero_mul, add_zero, gate]; ring

lemma gate_le (N : Panel) {u} (h : 0 ≤ u) : gate ≤ rim N u :=
  rim_zero N ▸ (rim_mono N).monotone h

lemma rim_sub (N : Panel) {u} (h : 0 ≤ u) : shell (rim N u) 1 ⊆ band :=
  fun _ hx => ⟨(gate_le N h).trans hx.1, hx.2⟩

lemma outer_band (w : N.q.Worthy) {u} (h : u ≤ 6) : exterior ⊆ shell (rim N u) 1 :=
  fun _ hx => ⟨(rim_lt w h).le.trans hx.1, hx.2⟩

/-! ## Linear conversions -/

abbrev importLoad (Q) := outerB ftn Q

lemma import_add (Q f g) :
    importLoad Q (f+g) = importLoad Q f + importLoad Q g := by
  refine Prod.ext ?_ rfl; funext θ x
  simp only [importLoad, outerB, outerF, Prod.fst_add, Pi.add_apply]
  split
  · rw [mul_add, add_mul, smul_add]
  · rw [add_zero]

lemma import_scale (Q f) (k : K) :
    importLoad Q (k • f) = k • importLoad Q f := by
  refine Prod.ext ?_ rfl; funext θ x
  simp only [importLoad, outerB, outerF, Prod.smul_fst, Pi.smul_apply]
  split
  · rw [mul_smul_comm, smul_mul_assoc, smul_comm]
  · rw [smul_zero]

lemma import_zero (Q) : importLoad Q 0 = 0 := by simpa using import_scale Q 0 0

lemma here_add (Q f g) : here Q (f+g) = here Q f + here Q g := by
  refine Prod.ext ?_ rfl; funext y
  simp [here, dome, inner, mul_add, add_mul, smul_add]

lemma here_scale (Q f) (k : K) : here Q (k • f) = k • here Q f := by
  refine Prod.ext ?_ rfl; funext y
  simp only [here, dome, inner, Prod.smul_fst, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]
  exact smul_comm ..

lemma here_zero (Q) : here Q 0 = 0 := by simpa using here_scale Q 0 0

/-! ## Inside and tangent -/

variable (i : Inside N σ Q b)

lemma dfit_add {p f g k} (h : dFits p f g) (j : dFits p f k) :
    dFits p f (g+k) := by
  intro t n
  rw [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.add_apply, Bend.cut_add, h, j, dpin_add]

lemma dfit_scale {p f g} (h : dFits p f g) (k : K) :
    dFits p f (k • g) := by
  intro t n
  rw [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.smul_apply, Bend.cut_smul, h, dpin_smul]

lemma dfit_zero (p f) : dFits p f 0 := by
  intro t n
  have e := dpin_smul p (f.2 t) 0 0 n
  simp only [zero_smul] at e
  simp [cut, e]

lemma add (x : Tangent N σ Q b h) (y : Tangent N σ Q b j) :
    Tangent N σ Q b (h+j) :=
  ⟨x.fit.add y.fit, x.cleanH.add y.cleanH x.fit y.fit, neat_add x.neat y.neat,
    by rw [here_add]; exact dfit_add x.fits y.fits,
    by rw [here_add]; exact x.wide.add y.wide⟩

lemma mul (x : Tangent N σ Q b h) (k : K) :
    Tangent N σ Q b (k • h) :=
  ⟨x.fit.smul k, x.cleanH.smul x.fit k, neat_smul x.neat k,
    by rw [here_scale]; exact dfit_scale x.fits k,
    by rw [here_scale]; exact x.wide.smul k⟩

lemma neg (x : Tangent N σ Q b h) : Tangent N σ Q b (-h) := by simpa using mul x (-1)

include i

lemma zero : Tangent N σ Q b 0 :=
  ⟨FitH.zero i.fit.pos gate_nn gate_one, clean_zero _ _, neat_zero _,
    by rw [here_zero]; exact dfit_zero _ _,
    by rw [here_zero]; exact Wide.zero⟩

lemma seat : Seating ftn Q := ⟨pos, i.axes⟩

lemma ops : CabinOps ftn Q := Bridge.cabin_ops (seat i) room

lemma here_even {g} (x : NeatB ftn g) : EvenPair (here Q g) :=
  ((ops i).dome x).2

lemma lock : Locked N (here Q b) :=
  ⟨⟨i.worthy.toShape, period, i.wide.neat, holds (seat i) room i.fit⟩, i.fits, i.ready⟩

lemma det : ∀ x ∈ innerShell, (b.1 0 x).det ≠ 0 := Work.det (seat i) room i.fit

lemma clear (t) : Clear t (here Q b).1 := (lock i).active.clear t

lemma calm {g} (x : NeatB ftn g) {z} (hz : z ∈ innerShell) :
    Calm σ.ν z g.1 :=
  neat_calm (seat i) room x _ hz

/-! ## Clean work -/

abbrev tab (N : Panel) (σ : Speed) (Q) (b : Burden) :=
  clean N.q σ.ν ftn Q b.1 b.2

abbrev dtab (N : Panel) (σ : Speed) (Q) (b h : Burden) :=
  dClean N.q σ.ν ftn Q b.1 b.2 h.1 h.2

lemma output : Output gate (res σ.ν b.1) :=
  DetuneTheory.output_res i.fit i.cleanG

lemma tab_neat : NeatB ftn (tab N σ Q b) :=
  let o := output i
  let l := (lock i).active
  ⟨o.toSmoothT, o.symm, o.deck, o.invt,
    fun θ _ hx => (calm i i.neat hx).neutral_res (z_ne room hx) (det i _ hx) θ,
    l.sent_neat, l.sent_even (here_even i i.neat)⟩

lemma tab_in : Same (innerB ftn Q (tab N σ Q b)) (bare N.q constantΛ (here Q b)) := by
  refine ⟨fun y hy => ?_, rfl⟩
  have m := ((seat i).lab_mem y).mpr hy
  exact (seat i).res_eq (calm i i.neat m) (z_ne room m) (det i _ m)

/-- Given either presentation of the cabin load, we are free to test
compatibility in the weak sense. -/
lemma from_weak {f g} (n : NeatB ftn f) (e : Same (innerB ftn Q f) g)
    (k : Faith cycle (here Q b) g) :
    Compat (here Q b) (innerB ftn Q f) :=
  (faith_iff period i.wide.neat ((ops i).inward n).1 (lock i).active.hold.1).mp
    (k.congr e.symm)

lemma tab_aligned : Compatible σ Q b (tab N σ Q b) :=
  ⟨DetuneTheory.div_res i.fit i.cleanG,
    from_weak i (tab_neat i) (tab_in i) ((lock i).active.faith i.fits _)⟩

section
variable (x : Tangent N σ Q b h) (y : Tangent N σ Q b j)
include x

lemma response : Output gate (linRes σ.ν b.1 h.1) :=
  DetuneTheory.output_linRes i.fit x.fit i.cleanG x.cleanH

lemma dtab_neat : NeatB ftn (dtab N σ Q b h) :=
  let o := response i x
  let l := (lock i).active
  ⟨o.toSmoothT, o.symm, o.deck, o.invt,
    fun θ _ hx => (calm i i.neat hx).neutral_lin (calm i x.neat hx) (z_ne room hx) (det i _ hx) θ,
    tidy l x.wide.neat constantΛ,
    CabinDR.even l x.wide.neat constantΛ (here_even i i.neat) (here_even i x.neat)⟩

lemma dtab_in :
    Same (innerB ftn Q (dtab N σ Q b h)) (dBare N.q constantΛ (here Q b) (here Q h)) := by
  refine ⟨fun y hy => ?_, rfl⟩
  have m := ((seat i).lab_mem y).mpr hy
  exact (seat i).linRes_eq (calm i i.neat m) (calm i x.neat m) (z_ne room m) (det i _ m)

def replyAt (N : Panel) (f g : Pair) (t) :=
  dmsg N.q f.1 g.1 (f.2 t) (g.2 t) t

lemma dtab_scale (k : K) :
    SameB ftn (dtab N σ Q b (k • h)) (k • dtab N σ Q b h) := by
  refine ⟨fun θ _ hz => (linRes_linear i.fit θ hz).smul x.neat.smooth k, ?_⟩
  change replyAt N (here Q b) (here Q (k • h)) = _
  rw [here_scale]
  exact funext fun t => dmsg_smul (pilot_clear i.worthy.toShape _) (clear i t)
    (mild x.wide.neat t) (b.2 t) (h.2 t) k

include y

lemma dtab_add :
    SameB ftn (dtab N σ Q b (h+j)) (dtab N σ Q b h + dtab N σ Q b j) := by
  refine ⟨fun θ _ hz => (linRes_linear i.fit θ hz).add x.neat.smooth y.neat.smooth, ?_⟩
  change replyAt N (here Q b) (here Q (h+j)) = _
  rw [here_add]
  exact funext fun t => dmsg_add (pilot_clear i.worthy.toShape _) (clear i t)
    (mild x.wide.neat t) (mild y.wide.neat t) (b.2 t) (h.2 t) (j.2 t)

lemma green_bare :
    weigh ftn (dtab N σ Q b h) j - weigh ftn (dtab N σ Q b j) h =
      dWork gate 1 σ.ν b.1 h.1 j.1 - dWork gate 1 σ.ν b.1 j.1 h.1 := by
  rw [weigh, weigh, dWork, dWork, gate,
    skin_work (seat i) room i.neat i.fit x.neat y.neat,
    skin_work (seat i) room i.neat i.fit y.neat x.neat,
    add_sub_add_comm]
  conv_rhs => rw [add_sub_add_comm]
  refine congrArg₂ (· + ·) rfl ?_
  rw [← mul_sub, ← mul_sub, ← integralZ_sub, ← integralZ_sub]
  exact congrArg₂ (· * ·) rfl (integralZ_congr fun t _ =>
    msg_skew (clear i t) (mild x.wide.neat t) (mild y.wide.neat t) (x.fits t) (y.fits t))
end

/-! ## Feedback -/

omit i

abbrev liftFeed (σ : Speed) (Q) (f : Pair) :=
  scale σ • importLoad Q f

lemma lift_zero (σ : Speed) Q : liftFeed σ Q 0 = 0 := by rw [liftFeed, import_zero, smul_zero]

lemma lift_add (σ : Speed) (Q f g) :
    liftFeed σ Q (f+g) = liftFeed σ Q f + liftFeed σ Q g := by
  rw [liftFeed, import_add, smul_add]

lemma lift_scale (σ : Speed) (Q f) (k : K) :
    liftFeed σ Q (k • f) = k • liftFeed σ Q f := by
  rw [liftFeed, import_scale, smul_comm]

include i

lemma lift_congr {f g} (e : Same f g) :
    SameB ftn (liftFeed σ Q f) (liftFeed σ Q g) :=
  ((ops i).outer_congr e).smul _

lemma lift_in (f) :
    Same (innerB ftn Q (liftFeed σ Q f)) (scale σ • f) := by
  rw [liftFeed, inner_smul]
  exact ((ops i).inner_outer f).smul _

omit i in
lemma weight_factor (σ : Speed) (x : K) :
    scale σ * (2*ftn^2*x) = 3*(1+σ.d0)*x := by
  rw [Kiosk.scale]; field_simp [pos.ne']

structure Flash (N : Panel) (f : Pair) : Prop where
  neat : Neat cycle f
  even : EvenPair f
  short : ShortF (edge N 1) f.1

lemma low : edge N 1 < 4 := edge_lt i.worthy (by norm_num)

variable {f : Pair}

lemma lifted (m : Flash N f) : NeatB ftn (importLoad Q f) :=
  (ops i).outward m.neat m.even m.short (low i)

lemma lift_neat (m : Flash N f) : NeatB ftn (liftFeed σ Q f) :=
  neat_smul (lifted i m) _

lemma lift_outer (m : Flash N f) (θ) {x} (hx : x ∈ shell (rim N 1) 1) :
    (liftFeed σ Q f).1 θ x = 0 := by
  simp only [liftFeed, importLoad, Prod.smul_fst, Pi.smul_apply]
  rw [(ops i).outer_short m.short _ (rim_sub N zero_le_one hx) ?_, smul_zero]
  rw [← rim_eq]
  exact (shell_iff.mp hx).1

omit i in
lemma rules : BurdenOps ftn := Bridge.burden_ops pos room

lemma lift_work (m : Flash N f) (x : NeatB ftn h) :
    weigh ftn (liftFeed σ Q f) h = 3*(1+σ.d0)*work cycle f (here Q h) := by
  rw [liftFeed, rules.weigh_smul]
  have e := (ops i).weigh_outer m.neat m.even m.short (low i) x
  rw [Prod.eta] at e
  rw [importLoad, e, weight_factor];rfl

lemma lift_aligned (m : Flash N f) (s : Compat (here Q b) f) :
    Compatible σ Q b (liftFeed σ Q f) :=
  (ops i).aligned_smul i.neat (lifted i m)
    ((ops i).aligned i.neat (det i) m.neat m.even m.short (low i) s _) _

lemma panel : Console N (here Q b) := console i.ready

abbrev tapped (N : Panel) Q b κ := impulse N (here Q b) κ
abbrev dtap (N : Panel) Q b κ h := dImpulse N (here Q b) κ (here Q h)

lemma bill_in (κ) :
    Same (innerB ftn Q (load N σ Q b κ)) (bill N σ (here Q b) κ) := by
  rw [load, inner_add]
  exact (tab_in i).add (lift_in i _)

lemma changeBill_in (x : Tangent N σ Q b h) (κ) :
    Same (innerB ftn Q (dLoad N σ Q b κ h)) (changeBill N σ (here Q b) κ (here Q h)) := by
  rw [dLoad, inner_add]
  exact (dtab_in i x).add (lift_in i _)

lemma feed_zero : SameB ftn (feed N σ Q b 0) 0 := by
  rw [← lift_zero σ Q]
  exact lift_congr i (panel i).impulse_zero

lemma off : SameB ftn (load N σ Q b 0) (tab N σ Q b) := by
  have e := (SameB.refl _ (tab N σ Q b)).add (feed_zero i)
  rw [add_zero] at e
  exact e

lemma d_off (x : Tangent N σ Q b h) :
    SameB ftn (dLoad N σ Q b 0 h) (dtab N σ Q b h) := by
  have e := (SameB.refl _ (dtab N σ Q b h)).add
    (lift_congr i ((panel i).dImpulse_tone_zero x.wide))
  rw [lift_zero, add_zero] at e
  exact e

section
variable (t : Tone N κ)
include t

lemma tap : Flash N (tapped N Q b κ) :=
  let r := (panel i).output t
  ⟨r.wide.neat, r.even (here_even i i.neat), edge_one N ▸ r.short⟩

lemma derivative (x : Tangent N σ Q b h) : Flash N (dtap N Q b κ h) :=
  let r := (panel i).differential t x.wide
  ⟨r.wide.neat, r.even (here_even i i.neat) (here_even i x.neat), edge_one N ▸ r.short⟩

lemma feed_neat : NeatB ftn (feed N σ Q b κ) := lift_neat i (tap i t)

lemma feed_aligned : Compatible σ Q b (feed N σ Q b κ) :=
  lift_aligned i (tap i t) ((panel i).output t).compat

lemma feed_outer (θ x) (hx : x ∈ shell (rim N 1) 1) : (feed N σ Q b κ).1 θ x = 0 :=
  lift_outer i (tap i t) θ hx

lemma feed_add (s : Tone N χ) :
    SameB ftn (feed N σ Q b (κ+χ)) (feed N σ Q b κ + feed N σ Q b χ) := by
  have j := lift_congr i ((panel i).impulse_add t s)
  rw [lift_add] at j; exact j

lemma res_outer (θ x) (hx : x ∈ shell (rim N 1) 1) :
    (load N σ Q b κ).1 θ x = res σ.ν b.1 θ x := by
  rw [load, Prod.fst_add, Pi.add_apply, Pi.add_apply, feed_outer i t _ _ hx, add_zero];rfl

lemma d_eq (h) :
    dLoad N σ Q b κ h = dtab N σ Q b h + liftFeed σ Q (dtap N Q b κ h) := rfl

section
variable (x : Tangent N σ Q b h) (y : Tangent N σ Q b j)
include x

lemma d_neat : NeatB ftn (dLoad N σ Q b κ h) :=
  neat_add (dtab_neat i x) (lift_neat i (derivative i t x))

lemma d_outer (θ z) (hz : z ∈ shell (rim N 1) 1) :
    (dLoad N σ Q b κ h).1 θ z = linRes σ.ν b.1 h.1 θ z := by
  rw [d_eq i t, Prod.fst_add, Pi.add_apply, Pi.add_apply, lift_outer i (derivative i t x) θ hz, add_zero]
  rfl

lemma d_scale (k : K) :
    SameB ftn (dLoad N σ Q b κ (k • h)) (k • dLoad N σ Q b κ h) := by
  rw [d_eq i t, d_eq i t, smul_add, ← lift_scale]
  apply (dtab_scale i x k).add
  apply lift_congr i
  rw [dtap, here_scale]
  exact (panel i).dImpulse_smul t x.wide k

include y

lemma d_add :
    SameB ftn (dLoad N σ Q b κ (h+j)) (dLoad N σ Q b κ h + dLoad N σ Q b κ j) := by
  rw [d_eq i t, d_eq i t, d_eq i t, add_add_add_comm (dtab _ _ _ _ h), ← lift_add]
  apply (dtab_add i x y).add
  apply lift_congr i
  rw [dtap, here_add]
  exact (panel i).dImpulse_add t x.wide y.wide

lemma d_sub :
    SameB ftn (dLoad N σ Q b κ (h-j)) (dLoad N σ Q b κ h - dLoad N σ Q b κ j) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply (d_add i t x (neg y)).trans
  apply (SameB.refl ..).add
  simpa using d_scale i t y (-1)

lemma green :
    weigh ftn (dLoad N σ Q b κ h) j - weigh ftn (dLoad N σ Q b κ j) h =
      dWork gate 1 σ.ν b.1 h.1 j.1 - dWork gate 1 σ.ν b.1 j.1 h.1 := by
  rw [d_eq i t, d_eq i t, rules.weigh_add, rules.weigh_add,
    lift_work i (derivative i t x) y.neat,
    lift_work i (derivative i t y) x.neat,
    dtap, dtap, ((panel i).differential t x.wide).sym y.wide,
    add_sub_add_right_eq_sub, green_bare i x y]
end

lemma resid : Residual N σ Q b κ where
  neat := neat_add (tab_neat i) (feed_neat i t)
  aligned := (ops i).aligned_add i.neat (tab_neat i) (feed_neat i t)
    (tab_aligned i) (feed_aligned i t)
  outer := res_outer i t
  change m := by rw [load, load, add_assoc]; exact (SameB.refl ..).add (feed_add i t m)
  feed_neat := feed_neat i t
  feed_aligned := feed_aligned i t
  feed_outer := feed_outer i t
  feed_add := feed_add i t
  feed_smul k := by
    have j := lift_congr i ((panel i).impulse_smul t k)
    rw [lift_scale] at j; exact j
  weigh_feed x := by
    rw [← ((panel i).output t).gradient x.wide]
    exact lift_work i (tap i t) x.neat
  dLoad_neat := d_neat i t
  dLoad_outer := d_outer i t
  dLoad_add := d_add i t
  dLoad_sub := d_sub i t
  dLoad_smul := d_scale i t
  dLoad_zero := by simpa using d_scale i t (zero i) 0
  green x y := (green i t x y).trans
    (DetuneTheory.green i.fit x.fit y.fit i.cleanG x.cleanH y.cleanH)

end

lemma booked : Ledger N σ Q b where
  seating := seat i
  even := here_even i i.neat
  tangent_zero := zero i
  tangent_add := add
  tangent_sub h k := by rw [sub_eq_add_neg]; exact add h (neg k)
  tangent_neg := neg
  tangent_smul := mul
  feed_zero := feed_zero i
  load_off := off i
  dLoad_off := d_off i
  residual := resid i

/-! ## Quiet: compatibility -/

lemma split {F : Burden} {g : LabTen} (n : NeatB ftn F)
    (c : Compat (here Q b) (innerB ftn Q F))
    (s : SmoothT g exterior) (e : ∀ θ x, x ∈ exterior → F.1 θ x = g θ x)
    (v : ∀ θ x, x ∈ exterior → divB σ.ν b.1 g θ x = 0) :
    Compatible σ Q b F := by
  apply split_aligned (seat i) room i.neat (det i) n c
  intro θ x hx
  rw [div_congr (gate_nn.trans gate_middle.le) room (n.smooth.mono beyond) s e _ _ _ hx, v θ x hx]

omit i

variable (q : Quiet N σ Q b κ)
include q

lemma silent : Same (bill N σ (here Q b) κ) 0 := by
  have i := q.toInside
  rw [← inner_zero ftn Q]
  exact (bill_in i κ).symm.trans ((ops i).inner_congr q.van)

lemma vacant (θ x) (hx : x ∈ exterior) : res σ.ν b.1 θ x = 0 := by
  rw [← res_outer q.toInside q.tone _ _ (outer_band q.worthy (by norm_num) hx)]
  exact q.van.1 θ x (beyond hx)

lemma aligned (x : Tangent N σ Q b h) :
    Compatible σ Q b (dLoad N σ Q b κ h) := by
  have i := q.toInside
  have v := linearized (lock i) q.tone (silent q) x.wide x.fits
  have n := d_neat i q.tone x
  apply split i n (from_weak i n (changeBill_in i x κ) v)
    ((response i x).toSmoothT.mono beyond)
  · exact fun θ z hz => d_outer i q.tone x θ z (outer_band i.worthy (by norm_num) hz)
  · exact fun θ z hz => DetuneTheory.div_linRes i.fit x.fit i.cleanG x.cleanH θ z (beyond hz)
      (vacant q θ z hz)

/-! ## Quiet: torque -/

lemma dry : Dry (res σ.ν b.1) :=
  fun θ z hz => vacant q θ z ⟨room.le.trans hz.1, hz.2⟩

omit q

lemma phase (x : NeatB ftn h) (φ θ) {z} (hz : z ∈ innerShell) :
    dPhase φ h.1 θ z = 0 := by
  rw [dPhase, funext (fun α => x.neutral α z hz), difZ_const]

lemma neutral (x : NeatB ftn h) (φ) : Neutral gate φ h.1 :=
  fun _ θ _ hz => phase x φ θ ⟨hz.1, hz.2.trans gate_middle.le⟩

lemma replacePhase (x : NeatB ftn h) (φ) {R f g}
    (l : gate ≤ R) (r : R ≤ middle)
    (s : SmoothT f band) (t : SmoothT g (shell R 1))
    (e : ∀ θ, Set.EqOn (f θ) (g θ) exterior) :
    phasePair gate h.1 f φ = phasePair R h.1 g φ :=
  phasePair_rim gate_nn l r room.le s t x.smooth e (fun θ _ => phase x φ θ)

include q

lemma phase_vacant (x : NeatB ftn h) (φ) :
    phasePair gate h.1 (res σ.ν b.1) φ = 0 := by
  rw [replacePhase x φ le_rfl gate_middle.le (output q.toInside).toSmoothT .zero
    (fun θ z => vacant q θ z)]
  exact (phasePair_linear_right gate_nn gate_one.le x.smooth φ).zero

lemma factor : (3*(1+σ.d0)) ≠ 0 := mul_ne_zero (by norm_num) q.fit.pos.ne'

lemma phase_torque (φ) :
    pairW (dPhase φ (mom σ b.1)) (drive σ b.1) = 0 := by
  have e := DetuneTheory.ward q.fit q.cleanG (neutral q.neat φ)
  rwa [phase_vacant q q.neat φ, neg_zero, mul_eq_zero, or_iff_right (factor q)] at e

lemma balance : Balance σ (mom σ b.1) (drive σ b.1) where
  phase := phase_torque q
  time := by
    have e := DetuneTheory.wardTime q.fit q.cleanG (dry q)
    rwa [phase_torque q, add_zero] at e
  axle _ := DetuneTheory.wardAxle q.fit q.cleanG (dry q)

/-- Linearized torque when wall momentum is held fixed.
Sufficient conditions on the bulk residual variation may be checked
using just its exterior part. -/
lemma force_balance (x : Tangent N σ Q b h) (m : dmom σ b.1 h.1 = 0)
    (w : Dry (linRes σ.ν b.1 h.1))
    (n : ∀ φ, phasePair gate b.1 (linRes σ.ν b.1 h.1) φ = 0) :
    Balance σ (mom σ b.1) (dDrive σ h.1) := by
  have p φ := DetuneTheory.ward_var q.fit x.fit q.cleanG x.cleanH m
    (neutral q.neat φ) (neutral x.neat φ)
  simp only [phase_vacant q x.neat, n, zero_add, neg_zero,
    mul_eq_zero_iff_left (factor q)] at p
  have e := DetuneTheory.wardTime_var q.fit x.fit q.cleanG x.cleanH m (dry q) w
  rw [p, add_zero] at e
  exact ⟨e, p, fun _ => DetuneTheory.wardAxle_var q.fit x.fit q.cleanG x.cleanH m (dry q) w⟩

omit q

/-! ## Through the cabin -/

lemma span : 5*ftn < 1 := tiny lifePos (.ofNat _)

lemma halo_radius {w} (hw : 0 ≤ w) {y} (hy : y ∈ kThick w cabin) : srad y < 5 := by
  obtain ⟨x, hx, d⟩ := hy
  obtain ⟨v, p, r⟩ := (mem_disc.mp d).mono hw
  have u : High 0 (ksp y-ksp x) := ⟨v, p, fun k => r k.succ⟩
  have l := (high_krad_iff.mpr u).abs_lt ExactPrice.one.low
  rw [abs_one, abs_of_nonneg (krad_nonneg _)] at l
  rw [Bridge.srad, ← sub_add_cancel (ksp y) (ksp x)]
  exact lt_of_le_of_lt (krad_add_le ..) (by
    have h := hx.2
    rw [Bridge.srad] at h
    linarith only [l, h])

lemma halo_z (H : Seating ftn Q) {w} (hw : 0 ≤ w) {y} (hy : y ∈ kThick w cabin) :
    kZ (toLab ftn Q y) ≠ 0 := by
  apply z_ne (a := 0) span
  rw [shell_iff, H.lab_srad]
  have nn : 0 ≤ srad y := Bridge.srad y ▸ krad_nonneg _
  exact ⟨mul_nonneg (half_pos pos).le nn,
    by linarith only [pos, mul_lt_mul_of_pos_left (halo_radius hw hy) pos]⟩

abbrev Moment := KMat 4 4

def wedge (t : K) (A B : Moment) : Moment →ₗ[K] Moment where
  toFun X := t • (A * X * B)
  map_add' X Y := by rw [mul_add, add_mul, smul_add]
  map_smul' r X := by rw [mul_smul_comm, smul_mul_assoc, smul_comm];rfl

lemma wedge_cancel (t u : K) (A B C D X : Moment) (tu : t*u = 1)
    (left : A*C = 1) (right : D*B = 1) :
    wedge t A B (wedge u C D X) = X := by
  change t • (A * (u • _) * B) = _
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, tu, one_smul]
  rw [← mul_assoc, ← mul_assoc, left, one_mul, mul_assoc, right, mul_one]

def pack (Q x) := wedge (kZ x ^ 2)⁻¹ (cabinMat Q)ᵀ (cabinMat Q)
def unpack (Q x) := wedge (kZ x ^ 2) (cabinMat Q)⁻¹ᵀ (cabinMat Q)⁻¹
def unpackF (Q x) := wedge ((ftn ^ 2 / 8) * kZ x ^ 2)⁻¹ (cabinMat Q) (cabinMat Q)ᵀ

open Matrix

lemma read (H : Seating ftn Q) {y} (nz : kZ (toLab ftn Q y) ≠ 0) (g : LabTen) :
    unpack Q (toLab ftn Q y) (inner ftn Q g y) = g 0 (toLab ftn Q y) :=
  wedge_cancel _ _ _ _ (cabinMat Q)ᵀ (cabinMat Q) _
    (mul_inv_cancel₀ (pow_ne_zero _ nz))
    (by rw [← transpose_mul, mul_nonsing_inv _ H.unit, transpose_one]) (mul_nonsing_inv _ H.unit)

lemma enc (Q y g) :
    inner ftn Q g y = pack Q (toLab ftn Q y) (g 0 (toLab ftn Q y)) := rfl

lemma readF (H : Seating ftn Q) (n : NeatB ftn b) {y} (hy : y ∈ cabin) (θ) :
    unpackF Q (toLab ftn Q y) ((innerB ftn Q b).1 y) = b.1 θ (toLab ftn Q y) := by
  have j := (H.lab_mem y).mpr hy
  have k := mul_nonsing_inv _ H.unit
  rw [n.neutral θ _ j]
  exact wedge_cancel _ _ _ _ (cabinMat Q)⁻¹ (cabinMat Q)⁻¹ᵀ _
    (inv_mul_cancel₀ (mul_ne_zero (div_ne_zero (pow_ne_zero _ pos.ne') (by norm_num))
      (pow_ne_zero _ (z_ne room j)))) k (by rw [← transpose_mul, k, transpose_one])

structure Move (f : K → Burden) (j : Burden) : Prop where
  bulk (θ z) (hz : z ∈ band) : HasDifZ (fun t => (f t).1 θ z) 0 1 (j.1 θ z)
  screen (t) : Dial (fun z => (f z).2 t) 0 (j.2 t)

section
variable {f : K → Burden}

lemma Move.var (m : Move f j) : SameB ftn (varB f) j :=
  ⟨fun θ x hx => (m.bulk θ x hx).difZ,
    funext fun t =>
      Prod.ext (funext fun n => (m.screen t n).fst.difZ)
        (Prod.ext (m.screen t (KSph.toSph 0)).snd.fst.difZ
          (m.screen t (KSph.toSph 0)).snd.snd.difZ)⟩

lemma Move.silent (m : Move f j) (k : ∀ z ∈ delta, SameB ftn (f z) 0) :
    SameB ftn j 0 := by
  constructor
  · intro θ x hx
    have e := (m.bulk θ x hx).congr (g := fun _ => (0 : Burden).1 θ x)
      (Belt.deltaNear.mono fun _ hz => (k _ hz).1 θ x hx)
    rw [← e.difZ, difZ_const];rfl
  · refine funext fun t => Shelf.knob_ext fun n => ?_
    have e := (m.screen t n).congr (g := fun _ => Knob.point n ((0 : Burden).2 t))
      (Belt.deltaNear.mono fun _ hz => congrArg (fun a => Knob.point n (a t)) (k _ hz).2)
    rw [← e.difZ, difZ_const];rfl

lemma join (H : Seating ftn Q) (n : ∀ z ∈ delta, NeatB ftn (f z)) (t : NeatB ftn j)
    (s : Step (fun z => innerB ftn Q (f z)) (innerB ftn Q j))
    (e : ∀ θ x, x ∈ exterior → HasDifZ (fun z => (f z).1 θ x) 0 1 (j.1 θ x)) :
    Move f j := by
  refine ⟨fun θ x hx => ?_, s.screen⟩
  rcases le_total middle (krad (space x)) with l|l
  · exact e θ x ⟨l, hx.2⟩
  obtain ⟨y, rfl⟩ := show ∃ y, toLab ftn Q y = x from ⟨_, H.lab_cabin _⟩
  have hy := (H.lab_mem y).mp ⟨hx.1, l⟩
  rw [← readF H t hy]
  exact ((s.bulk hy).linear _).congr (Belt.deltaNear.mono fun _ hz => readF H (n _ hz) hy θ)

end

lemma cabinPrice :
    ∃ v, ∀ x ∈ innerShell, Price v ((kZ x ^ 2)⁻¹) := by
  have hc := belt_compact (b := middle) gate_nn
  have m := ((factor_smooth gate_nn).pow 2).inv hc (fun _ hx => pow_ne_zero _ (factor_ne room hx))
  obtain ⟨v, k⟩ := (hc.image m.liftsOn).exists_price
  exact ⟨v, fun x hx => k _ ⟨space x, hx, rfl⟩⟩

/-! ## Tracking paths -/

section

variable {R : K → KMat 3 3} {F : K → Burden}

/-- Fixed-frame evaluation. -/
lemma path_static (H : Seating ftn Q) (h : PathB ftn F) :
    PathPair (fun z => here Q (F z)) where
  bulk y hy := (h.bulk 0 _ (sub ((H.lab_mem y).mpr hy))).linear (pack Q _)
  screen := h.screen

lemma cost (h : Trail N σ R F) :
    ∃ v, ∀ z ∈ delta, Cost v (here (R z) (F z)) := by
  obtain ⟨u, m⟩ := h.price
  obtain ⟨r, k⟩ := cabinPrice
  refine ⟨min (r+u) u, fun z hz => ⟨fun y hy => ?_, fun p => ((m z hz).2 p).mono (min_le_right ..)⟩⟩
  have H := seat (h.inside _ hz)
  have l := (H.lab_mem y).mpr hy
  unfold here dome
  simp only [inner]
  apply Price.mono _ (min_le_left ..)
  zprice [k _ l, (m z hz).1 0 _ (sub l), H.price.1]

def path (R : K → KMat 3 3) (F : K → Burden) := fun z => here (R z) (F z)

structure Walk (N : Panel) (σ : Speed) (R : K → KMat 3 3) (F : K → Burden) : Prop
    extends Trail N σ R F where
  herePath : PathPair (Logbook.path R F)

lemma staticWalk (h : Trail N σ (fun _ => Q) F) :
    Walk N σ (fun _ => Q) F :=
  ⟨h, path_static (seat (h.inside _ zero_mem_delta)) h.path⟩

namespace Walk
variable (m : Walk N σ R F)
include m

lemma current : Inside N σ (R 0) (F 0) := m.inside _ zero_mem_delta

lemma lockstep : LockedPath N (Logbook.path R F) where
  toPathPair := m.herePath
  pos := period
  width := m.current.worthy.width
  wide z hz := (m.inside z hz).wide
  cost := cost m.toTrail
  locked z hz := lock (m.inside z hz)

lemma pencil : ∃ u, PencilLaws σ gate u (fun z => (F z).1) := by
  obtain ⟨u, r, g⟩ := m.collar
  exact ⟨u, DetuneTheory.track
    ⟨r, fun hz => (m.inside _ hz).fit, fun hz => g _ hz,
      fun hz => (m.inside _ hz).cleanG, m.width,
      let ⟨v, j⟩ := m.price; ⟨v, fun z hz => (j z hz).1⟩,
      m.path.bulk⟩⟩

lemma neutral (θ z) (hz : z ∈ innerShell) :
    (varB F).1 θ z = (varB F).1 0 z :=
  let r := Shoots.of_arc (m.path.bulk θ z (sub hz))
  (r.congr (fun s hs => (m.inside s hs).neat.neutral θ z hz)).val.symm

lemma varies_even : EvenK (varB F).2 :=
  (run_step m.herePath.runs).reflection
    (Belt.deltaNear.mono fun _ hz => (m.inside _ hz).neat.evenK)

omit m in
/-- Enough conditions on a proposed lab tangent for the path. -/
structure Proposed (N : Panel) (σ : Speed) (R : K → KMat 3 3) (F : K → Burden) (h : Burden) :
    Prop where
  fit : FitH σ gate h.1
  clean : CleanVar σ.ν (F 0).1 h.1
  drive : dDrive σ h.1 = dDrive σ (varB F).1
  mom : dmom σ (F 0).1 h.1 = dmom σ (F 0).1 (varB F).1
  neutral (θ z) (hz : z ∈ innerShell) : h.1 θ z = h.1 0 z
  cabin : Set.EqOn (vary (Logbook.path R F)).1 (here (R 0) h).1 (kThick N.q.width cabin)
  knob : h.2 = (varB F).2

lemma trimmed (p : Proposed N σ R F h) : Trim N σ R F h := by
  obtain ⟨_, l⟩ := m.pencil
  obtain ⟨e, w⟩ := agree_wide m.lockstep.toBelt.var p.cabin p.knob.symm
  have n : NeatB ftn h := ⟨p.fit.toSmoothT, p.fit.symm, p.fit.deck, p.fit.invt, p.neutral,
    w.neat.screen, p.knob.symm ▸ m.varies_even⟩
  exact ⟨⟨p.fit, p.clean, n, dFits_agree m.lockstep.fits e, w⟩,
    e.symm, fun θ z => by rw [p.drive]; exact (l.drive θ z).difZ,
    fun θ z => by rw [p.mom]; exact (l.mom θ z).difZ,
    fun t => m.lockstep.record_step w e t⟩

omit m in
lemma adapt {f g f' g'} (d : Step f f') (e : Same g' f') (k : ∀ z ∈ delta, Same (f z) (g z)) :
    Step g g' :=
  let j := d.congr (d := g) (Belt.deltaNear.mono k)
  ⟨fun hx => by rw [e.1 hx]; exact j.bulk hx, fun t => by rw [e.2]; exact j.screen t⟩

lemma variation {χ} (t : PathTone N χ) (a : Trim N σ R F h)
    (station : ∀ z ∈ delta, R z = R 0 ∨ SameB ftn (load N σ (R z) (F z) (χ z)) 0)
    (outside : ∀ θ x, x ∈ exterior →
      linRes σ.ν (F 0).1 (varB F).1 θ x = linRes σ.ν (F 0).1 h.1 θ x) :
    Move (fun z => load N σ (R z) (F z) (χ z))
      (dLoad N σ (R 0) (F 0) (χ 0) h + feed N σ (R 0) (F 0) (Kiosk.variation χ)) := by
  have n := m.current
  have H := seat n
  have κ := t.tone 0 zero_mem_delta
  have v := RelayTheory.tone_variation t
  apply join H (fun z hz => (resid (m.inside z hz) (t.tone _ hz)).neat)
    (neat_add (d_neat n κ a.tangent) (feed_neat n v))
  · apply adapt (m.lockstep.weight (σ := σ) a.tangent.wide a.cabin.symm t)
    · rw [inner_add]
      exact (changeBill_in n a.tangent _).add (lift_in n _)
    intro z hz
    have i := m.inside z hz
    exact (bill_in i _).symm.trans (by
      rcases station z hz with e|e
      · rw [e]; exact .refl _
      · refine ((ops i).inner_congr e).trans (.trans ?_ ((ops n).inner_congr e.symm))
        rw [inner_zero, inner_zero]; exact .refl _)
  · intro θ x hx
    have l := outer_band n.worthy (show (1 : K) ≤ 6 by norm_num) hx
    rw [Prod.fst_add, Pi.add_apply, Pi.add_apply, d_outer n κ a.tangent θ x l,
      feed_outer n v θ x l, add_zero, ← outside θ x hx]
    obtain ⟨_, e⟩ := m.pencil
    exact (e.res _ _ (beyond hx)).congr (Belt.deltaNear.mono fun z hz =>
      (res_outer (m.inside _ hz) (t.tone _ hz) _ _ l).symm)
end Walk

/-- If the fields pulled back in fixed axes are wide (bulk regularity part),
then the variation also commutes with this pullback through the edges,
not just in the cabin. -/
lemma static_through (H : Seating ftn Q) (h : PathB ftn F) {w} (hw : 0 ≤ w)
    (r : ∀ z ∈ delta, RegularZ w (here Q (F z)).1 cabin)
    {y} (hy : y ∈ kThick w cabin) :
    (let x := toLab ftn Q y; Arc (fun z => (F z).1 0 x)) ∧
    Shoots (fun z => (here Q (F z)).1 y) ((here Q (varB F)).1 y) := by
  have nz := halo_z H hw hy
  obtain ⟨y', hy', d⟩ := hy
  have c := (path_static H h).bulk.through hw hy' (fun z hz => (r z hz).hol _ hy') y d
  have a : Arc (fun z => (F z).1 0 (toLab ftn Q y)) :=
    (c.linear (unpack Q (toLab ftn Q y))).congr fun z _ => read H nz _
  exact ⟨a, c, (Shoots.of_arc a).dif.linear (pack Q (toLab ftn Q y))⟩

variable (t : Trail N σ (fun _ => Q) F)
include t

lemma fixed : Trim N σ (fun _ => Q) F (varB F) := by
  have m := staticWalk t
  obtain ⟨_, l⟩ := m.pencil
  exact m.trimmed ⟨l.fit, l.clean, rfl, rfl, m.neutral,
    fun _ hy => (static_through (seat m.current) t.path m.current.worthy.width
      (fun z hz => (t.inside z hz).wide.bulk.reg) hy).2.val, rfl⟩

lemma varyLoad {χ} (s : PathTone N χ) :
    SameB ftn (varB fun z => load N σ Q (F z) (χ z))
      (dLoad N σ Q (F 0) (χ 0) (varB F) + feed N σ Q (F 0) (variation χ)) :=
  ((staticWalk t).variation s (fixed t) (fun _ _ => Or.inl rfl) (fun _ _ _ => rfl)).var

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Logbook
