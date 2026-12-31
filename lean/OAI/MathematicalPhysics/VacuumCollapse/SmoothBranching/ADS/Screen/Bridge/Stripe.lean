module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Stern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Family
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Match across the belt

The moving chart agrees with the shelf view (`fleet`) on the open annulus,
so we still have `Both` matching. We work in reciprocal inner radius $y$.
The sentinel estimate `err` compares the reading to the live sheet plus
pilot tail. This gives a uniform blend, nondegeneracy, then vacuum on the
entire yard (including halos).

A second sentinel estimate `smear_price` follows a smaller difference,
dividing the error from empty-cylinder + pilot by radius squared; the
estimate gains a factor $y$ until a high price threshold is reached.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Wave Wave.Lab Echo
open scoped Matrix
open Cal KCanvas Ext.EE.Spot Filter

namespace Shuttle
open scoped RealArith
open Neck

variable [Request] [Design] [Block] [Loom] [Tidy]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory]
variable [SS.ToolsTheory]
variable [Kin.BridgeTheory]
variable [KmanTheory] [PaletteTheory] [Transit]
variable [SecNorm] [SolverOps] [SolverTheory]
variable [WAction.Theory] [Collar.Theory] [EE.Theory]
variable [PictureTheory] [Kin.CovTheory]
variable [Hyp.API] [Hyp.ZoomAPI] [Collar.ShiftAPI]
variable [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory]

variable {R : Shuttle} {d : ℝ} {x y : KV 4}

/-! ## Yard and belt -/

lemma squish_rad (x : KV 4) : srad (ftn • x) = chi x :=
  by rw [rad_smul,abs_of_pos (mon_pos _)]; rfl

lemma lab_jac (R : Range) (x) : Jac (Roof.lab R) x = ftn • Kin.cabinMat R.Q := by
  simpa only [zero_add, Matrix.smul_mulVec] using! affine_jac (ftn • Kin.cabinMat R.Q) 0 x

lemma squish_jac (m : K) (x : KV 4) : Jac (fun y => m • y) x = m • 1 := by
  simpa only [zero_add,Matrix.smul_mulVec,Matrix.one_mulVec] using
    affine_jac (m • (1 : KMat 4 4)) 0 x

namespace Hoop

variable (H : R.Hoop d x)
include H

lemma squish : ftn • x ∈ glow := by
  change High 0 _
  rw [squish_rad]; exact H.tiny

lemma hall0 {p} : ftn • x ∈ hall p := hall_of_high H.squish

lemma large (hd : 0 < d) {v : K} (h : Price 0 v) : v < srad x :=
  lt_of_le_of_lt (le_abs_self _) ((abs_of_pos H.pos) ▸
    (h.high (neg_neg_of_pos hd)).abs_lt H.rad.low)

lemma big (hd : 0 < d) : x ∈ extAF R.w := Or.inl (H.large hd (by zprice [])).le

lemma scale_far (hd : 0 < d) :
    scale x = 2 * (diskR (chi x) / chi x) := by
  rw [scale,Radius.rho, Radius.far, ← mul_div_assoc]
  · rfl
  rw [chi, mul_div_cancel_left₀ _ (mon_pos _).ne', abs_of_pos H.pos]
  exact (H.large hd (by zprice [])).le

lemma tip_far (hd : 0 < d) (i) :
    R.tip i x = R.tiltAt (plus i (ftn • x)) := by
  rw [tip,latch_one,one_smul]
  · rfl
  rw [← H.pose_rad i]
  exact ((H.pose_hoop i).large hd (by zprice [])).le

lemma lab_pose (hd : 0 < d) (i) :
    Roof.lab R.range (R.pose i x) = (R.fleet i).view (ftn • x) := by
  have h := H.pose_roof (H.big hd) i
  have g := R.good_fleet i
  refine event (by rw [h.lab_time,stamp]; rfl) ?_
  rw [Frame.view,disk_space (hall_of_high (by rw [g.rad]; exact H.squish)),g.rad,squish_rad,
    Frame.map,ksp_ktx,ksp_smul,h.lab_space,pose,ksp_ktx,mount,H.scale_far hd,H.tip_far hd,
    Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, smul_smul, smul_smul]
  rw [show ftn / 2 * (2 * (diskR (chi x) / chi x)) = diskR (chi x) / chi x * ftn by ring]
  rfl

lemma lab_pose_jac (hd : 0 < d) (i) :
    Kin.cabinMat R.range.Q * R.stile i x = Jac (R.fleet i).view (ftn • x) := by
  have a : HolAt (Roof.lab R.range) (R.pose i x) := ⟨0,Roof.lab_hol _⟩
  have e : (fun y => Roof.lab R.range (R.pose i y)) =ᶠ[hood x]
      fun y => (R.fleet i).view (ftn • y) :=
    ⟨_,fun _ h => (H.box_hoop (H.box0 h)).lab_pose hd i⟩
  have b := matrix_eq (a.comp (H.pose_at i)) e
  rw [jac_comp a (H.pose_at i), jac_comp ((R.good_fleet i).view_at H.hall0) (squash_at ftn x),
      lab_jac,squish_jac, smul_mul_assoc,mul_smul_comm,mul_one] at b
  exact smul_right_injective _ (mon_pos life).ne' b

lemma reading_open (hd : 0 < d) (i) :
    R.reading i x =
      dye (Jac (R.fleet i).view (ftn • x))
        ((kZ ((R.fleet i).view (ftn • x)) ^ 2)⁻¹ • R.sound 0 ((R.fleet i).view (ftn • x))) := by
  rw [reading_eq, ← H.lab_pose_jac hd, ← H.lab_pose hd, ← dye_dye,dye_smul]
  rfl

lemma live_open (i) :
    R.live i (ftn • x) =
      dye (Jac (R.fleet i).view (ftn • x))
        ((kZ ((R.fleet i).view (ftn • x)) ^ 2)⁻¹ • R.g₀ 0 ((R.fleet i).view (ftn • x))) := by
  have r : High R.k (srad (ftn • x)) := by rw [squish_rad]; exact H.high.mono (by fare)
  have g := R.good_fleet i
  have m : High R.k (srad ((R.fleet i).map (ftn • x))) := by rwa [g.rad]
  have b := hall_of_high (p := 0) (m.mono R.kpos.le)
  rw [live,g.physical,dye_pull,R.canvas_phys b,dye_pull,dye_dye,Frame.view,
    ← jac_comp (disk_at b) (g.at_hall H.hall0),R.velvet_neutral (disk_high R.kpos.le m)]
  rfl

lemma exterior (hd : life - d ≤ 3*R.rim) (i) :
    Price (life - R.fee) (R.reading i x - R.live i (ftn • x)) := by
  have d0 : 0 < d := by rarith [R.size,hd]
  rw [H.reading_open d0,H.live_open, ← H.lab_pose_jac d0, ← H.lab_pose d0,
    ← dye_sub, ← smul_sub]
  have r := H.pose_roof (H.big d0) i
  refine dye_price (pmatl r.transfer.cabin_price.left (H.stile_price i)) (psmulr
    (by zprice [r.z]) (R.bands.outer 0 _ ⟨r.tube,r.pos,?_⟩))
  exact r.ex.inv.price.mono (by rarith [hd])

end Hoop

def chord (T : K) (n : KS2) (y : K) := ktx T (y⁻¹ • n.1)
def dir (x : KV 4) : KS2 := KSph.toSph (ksp x)

lemma chord_self (x : KV 4) : chord (x 0) (dir x) (srad x)⁻¹ = x := by
  refine event rfl ?_
  rw [chord,ksp_ktx, inv_inv,srad_krad, dir, KSph.krad_smul_toSph]

lemma chord_rad {z : K} (hz : 0 < z) (T n) : srad (chord T n z) = z⁻¹ := by
  rw [srad_krad,chord,ksp_ktx,krad_smul,arm,mul_one,abs_of_pos (inv_pos.mpr hz)]

variable (R)

/-- Belt parameter in the `y` (reciprocal inner radius) convention. -/
def step := ftn / mon R.rim

lemma step_pos : 0 < R.step := div_pos (mon_pos _) (mon_pos _)

lemma step_ex : ExactPrice (life - R.rim) R.step := (ExactPrice.mon _).div (ExactPrice.mon _)

lemma gap : Gap R.step := ⟨R.step_pos.le,R.step_ex.price.high (by fare)⟩

structure Bead (d : ℝ) (z : K) : Prop where
  pos : 0 < z
  exact : ExactPrice d z
  lo : 0 < d
  hi : R.rim < life - d

variable {R} {z : K}

lemma bead (hz : z ∈ belt R.step) : ∃ d, R.Bead d z := by
  obtain ⟨d,h⟩ := exists_exact hz.1.ne'
  have q := (R.step_ex.div h).high_iff.mp hz.2.2
  exact ⟨d,hz.1,h,h.high_iff.mp hz.2.1,by rarith [q]⟩

lemma Hoop.bead (H : R.Hoop d x) (hd : 0 < d) : R.Bead d (srad x)⁻¹ :=
  ⟨inv_pos.mpr H.pos,by simpa using H.rad.inv,hd,H.small⟩

lemma Bead.mem (h : R.Bead d z) : z ∈ belt R.step :=
  ⟨h.pos,h.exact.price.high h.lo,(R.step_ex.div h.exact).price.high (by rarith [h.hi])⟩

lemma Bead.hoop (h : R.Bead d z) (T n) : R.Hoop d (chord T n z) :=
  ⟨h.lo.le,h.hi,by rw [chord_rad h.pos]; exact h.exact.inv⟩

lemma chord_yard (hz : z ∈ belt R.step) (T n) : chord T n z ∈ R.yard :=
  let ⟨_,h⟩ := bead hz
  ⟨(h.hoop T n).big h.lo,(h.hoop T n).high⟩

section Sentinel
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {p q : ℝ} {f : K → A}

/-- Check near pilot. -/
def Inner (R : Shuttle) (p : ℝ) (f : K → A) : Prop :=
  ∀ {d z}, R.Bead d z → d ≤ 3*R.rim → Price p (f z)

/-- Check near macro region. -/
def Outer (R : Shuttle) (p : ℝ) (f : K → A) : Prop :=
  ∀ {d z}, R.Bead d z → life-d ≤ 3*R.rim → Price p (f z)

lemma Inner.check (h : R.Inner p f) : OuterCheck R.step p f :=
  fun _ hq => ⟨R.rim,R.rpos,fun _ hx hl =>
    let ⟨_,b⟩ := bead hx
    (h b (by rarith [not_le.mp (b.exact.price_iff.not.mp hl),R.rpos])).mono hq.le⟩

lemma Outer.check (h : R.Outer p f) : InnerCheck R.step p f :=
  fun _ hq => ⟨R.rim,R.rpos,fun _ hx hl =>
    let ⟨_,b⟩ := bead hx
    (h b (by rarith [not_le.mp ((R.step_ex.div b.exact).price_iff.not.mp hl),R.rpos])).mono hq.le⟩

lemma sentry (hf : Both R.step f) (hi : R.Inner p f) (ho : R.Outer p f) :
    ∀ z ∈ belt R.step, Price p (f z) :=
  hf.sentinel hi.check ho.check

lemma sentry_strong (hf : Both R.step f) (hi : R.Inner p f) (ho : R.Outer q f)
    (hpq : p ≤ q) (b : R.Bead d z) :
    Price (min q (p+d)) (f z) := by
  have h := hf.reflect R.step_pos
  have r := belt_reflect R.step_pos b.mem
  have e : R.step / (R.step/z) = z := div_div_cancel₀ R.step_pos.ne'
  have cheap := h.price_sub_outer
    (fun _ hx => sentry hf hi (fun h l => (ho h l).mono hpq)
      _ (belt_reflect R.step_pos hx)) r.1 r.2.2 (by rw [e]; exact b.exact.price)
  have check : OuterCheck R.step q (fun x => f (R.step/x)) := by
    intro k hk
    obtain ⟨r,r0,price⟩ := ho.check k hk
    exact ⟨r,r0,fun _ hx hl => price _ (belt_reflect R.step_pos hx)
      (by rwa [div_div_cancel₀ R.step_pos.ne'])⟩
  rw [e] at cheap
  exact recover (cheap.mono (min_le_right _ _)) ((h.price_outer check _
    (belt_subset_zero _ r)).mono (min_le_left _ _))

end Sentinel

/-! ## Both sides -/

variable (R)

lemma chord_both (T n) : Both R.step (chord T n) := by
  refine Both.pi R.gap (fun i => ?_)
  induction i using Fin.cases with
  | zero => exact Both.const R.gap _
  | succ j =>
    simpa only [chord,ktx,Fin.cons_succ] using!
      (((Both.inv_id R.gap R.step_pos.ne').smul_const n.val).apply j)

lemma spun {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : KV 4 → A}
    (hh : ∀ x ∈ glow, Hol f (disc (2*R.k) x))
    (hp : ∀ x ∈ glow, Price 0 (f x)) (T n) :
    Both R.step (fun z => f (ftn • chord T n z)) := by
  refine ((R.chord_both T n).const_smul ftn).hol_comp
    (hh _ (axis_glow (ftn*T))) (fun z hz => ?_)
    ⟨0, fun _ h => hp _ ((axis_disc h).mono (by fare))⟩
  obtain ⟨_,b⟩ := bead hz
  exact line_disc (by rw [squish_rad]; exact (b.hoop T n).high.mono (by fare))

variable {R}

lemma Good.raw_both {W} (g : R.Good W) (T n) :
    Both R.step (fun z => R.raw W (ftn • chord T n z)) :=
  R.spun g.raw_regular.hol (fun _ => g.raw_cost) T n

lemma Good.view_reg {W} (g : R.Good W) : RegularZ (2*R.k) W.view (hall (2*R.k)) :=
  (Transit.regular_toDisk.weaken (by fare)).comp g.wide
    (fun _ h => band_anti (by fare) (g.maps h)) (fun _ => g.move)

lemma Good.view_cost {W} (g : R.Good W) (h : x ∈ hall (2*R.k)) :
    Price 0 (Jac W.view x) := by
  have m : W.map x ∈ hall 0 := band_anti (by fare) (g.maps h)
  unfold Frame.view
  rw [jac_comp (disk_at m) (g.at_hall h)]
  exact pmatl (Transit.price_jac m) (g.jac_cost h)

lemma Good.view_factor {W} (g : R.Good W) (h : x ∈ hall (2*R.k)) :
    kZ (W.view x) = factor x := by
  rw [Frame.view,wall_factor (band_anti (by fare) (g.maps h)),g.factor_eq]

lemma Good.view_both {W} (g : R.Good W) (T n) :
    Both R.step (fun z => Jac W.view (ftn • chord T n z)) :=
  R.spun (fun _ h => (regular_jac g.view_reg).hol _ (hall_of_high h))
    (fun _ h => g.view_cost (hall_of_high h)) T n

lemma dye_both {e J g} (h : Both e J) (v : Both e g) :
    Both e (fun z => dye (J z) (g z)) := by
  have ht : Both e (fun z => (J z)ᵀ) := Both.matrix h.gap (fun i j => h.entry j i)
  exact (ht.mul v).mul h

variable (R)

lemma straight (t) (n : KS2) :
    Both R.step (fun z => R.sound 0 (ktx t ((mon R.rim * z / 2) • n.1))) := by
  have h : Both (ftn * 1 / Hear.b R.P.s 13 t)
      (fun z => R.sound 0 (ktx t ((Hear.b R.P.s 13 t * z / 2) • n.1))) :=
    R.full.mantle.neck t n
  have p : 0 < Hear.b R.P.s 13 t := mul_pos (mon_pos _) (R.valid.strip.pos _)
  have q : Price 0 (mon R.rim / Hear.b R.P.s 13 t) := by
    rw [Hear.b, div_eq_mul_inv,mul_inv]
    exact ((Price.mon _).mul ((ExactPrice.mon _).inv.price.mul
      (R.valid.strip.floor _))).mono (by fare)
  have e : ftn * 1 / Hear.b R.P.s 13 t = mon R.rim / Hear.b R.P.s 13 t * 1 * R.step := by
    rw [step]; field_simp [(mon_pos _).ne']
  refine (h.scale R.gap e (div_pos (mon_pos _) p) q .one).congr (fun z _ => ?_)
  dsimp only
  rw [←mul_assoc,mul_div_cancel₀ _ p.ne']

def skew (z : K) :=
  Radius.stere (mon R.rim * z) / (mon R.rim * z) - 1

lemma wheel_gap {x : K} (h : High 0 x) (h0 : x ≠ 0) :
    High 0 (Radius.stere x / x - 1) := by
  obtain ⟨_,ex⟩ := exists_exact h0
  have p := atan_price (Radius.stere_price h ex.price)
  rw [Radius.down_stere h] at p
  rw [← div_self h0, ← sub_div]
  exact (p.sub_symm.div ex.low).high (by rarith [h.lt ex.low])

lemma rim_high (h : High 0 z) : High 0 (mon R.rim * z) :=
  ((Price.mon _).mul h.price).high (by fare)

lemma skew_small : Set.MapsTo R.skew (belt R.step) delta :=
  fun _ h => wheel_gap (R.rim_high h.2.1) (mul_pos (mon_pos _) h.1).ne'

lemma skew_both : Both R.step R.skew := by
  have s := ((Both.const R.gap (mon R.rim)).mul (Both.id R.gap)).arc_comp
    (fun _ h => R.rim_high h.2.1) (Radius.hol_stere .id (fun _ h => h))
    ⟨0, fun _ h => Radius.stere_price h (High.price h)⟩
  refine ((s.mul ((Both.const R.gap (mon R.rim)⁻¹).mul (Both.inv_id R.gap R.step_pos.ne'))).sub
    (Both.const R.gap 1)).congr (fun z _ => ?_)
  rw [skew,div_eq_mul_inv,mul_inv]

lemma disk_both (t) (n : KS2) :
    Both R.step (fun z => R.sound 0 (ktx t (diskR (mon R.rim * z) • n.1))) := by
  refine ((R.straight t n).comp_mul R.skew_both R.skew_small).congr (fun z h => ?_)
  dsimp only
  rw [←mul_assoc,skew,add_sub_cancel, mul_div_cancel₀ _ (mul_pos (mon_pos _) h.1).ne',
    Radius.stere,mul_div_cancel_left₀ _ two_ne_zero]
  rfl

lemma heard_both (i T n) :
    Both R.step (fun z => R.sound 0 ((R.fleet i).view (ftn • chord T n z))) := by
  let x := axis (ftn*T)
  let W := R.fleet i
  have g : R.Good W := R.good_fleet i
  let u : KS2 := ⟨W.basis x *ᵥ n.1,
    by rw [←krad_sq,krad_orth (g.orth _),arm,one_pow]⟩
  refine ((R.disk_both (W.time x) u).reflect R.step_pos).congr (fun z h => ?_)
  obtain ⟨_,b⟩ := bead h
  have hh := b.hoop T n
  let y := ftn • chord T n z
  have r : srad (W.map y) = ftn*z⁻¹ := by rw [g.rad,squish_rad,chi,chord_rad h.1]
  have a : W.map y ∈ hall 0 := hall_same hh.hall0 (g.rad y)
  have s : ksp (W.map y) = (ftn * z⁻¹) • u.val := by
    rw [Frame.map,ksp_ktx,ksp_smul,chord,ksp_ktx,smul_smul,Matrix.mulVec_smul]
    rfl
  refine congrArg (R.sound 0) (event rfl ?_)
  change _ = ksp (toDisk (W.map y))
  rw [disk_space a,r,s,smul_smul, div_mul_cancel₀ _ (mul_pos (mon_pos _) (inv_pos.mpr h.1)).ne',
    ksp_ktx,step, ← mul_div_assoc,mul_div_cancel₀ _ (mon_pos _).ne', ← div_eq_mul_inv]

lemma reading_both (i T n) : Both R.step (fun z => R.reading i (chord T n z)) := by
  have w := R.spun (glow_regular.weaken (by fare)).hol
    (fun _ h => by zprice [factor_high h]) T n
  have g := R.good_fleet i
  refine (dye_both (g.view_both T n) (w.smul (R.heard_both i T n))).congr (fun z h => ?_)
  obtain ⟨_,b⟩ := bead h
  rw [(b.hoop T n).reading_open b.lo,g.view_factor (b.hoop T n).hall0]

variable [SS.EarOpsTheory]

lemma chord_shift (t T n z) : shiftT t (chord T n z) = chord (T+t) n z := by
  rw [shiftT,chord,ksp_ktx]
  rfl

lemma pilot_both (T n) : Both R.step (fun z => R.q.g (chord T n z)) := by
  let f := R.q.g - fun _ => keta 4
  have e : Ear R.w R.w 1 (-1) f :=
    (SS.EarOpsTheory.ops ⟨R.worthy.toGood,le_rfl⟩ R.wpos.le le_rfl le_rfl).metric
  refine (((Both.id R.gap).smul ((e.neck n).restrict_end R.gap)).add
    (Both.const R.gap (keta 4))).congr (fun z h => ?_)
  dsimp only
  rw [Ear.ray, neg_neg,zpow_one,one_div,smul_smul,mul_inv_cancel₀ h.1.ne',one_smul,
    ← chord, ← e.sta _ (chord_yard h 0 n).1 T,chord_shift,zero_add]
  exact sub_add_cancel _ _

/-! ## Uniform estimates -/

variable {R} {p : ℝ}

lemma price_axis (h : Price p (srad x)) : Price p (x - axis (x 0)) := by
  rw [← ktx_ksp (x-_), ksp_sub,axis_space,sub_zero, Pi.sub_apply]
  exact (by rw [show axis (x 0) 0 = x 0 from rfl,sub_self]; exact Price.zero :
    Price _ (x 0 - axis (x 0) 0)).ktx (price_srad_iff.mp h)

lemma Good.on_axis {W} (g : R.Good W) (hp : 2*R.k < p) (h : Price p (srad x)) :
    Price (p - 2*R.k) (R.raw W x - R.raw W (axis (x 0))) :=
  ((g.raw_regular.hol _ (axis_glow _)).price_sub_disc
    (fun _ h => g.raw_cost ((axis_disc h).mono (by fare)))
    ((price_axis h).high hp) mem_disc_self (price_axis h)).mono (by rarith)

lemma ref_eta (hp : 2*R.k < p) (h : Price p (srad x)) (i) :
    Price (p - 2*R.k) (R.refPane i x - keta 4) :=
  (R.ref_axis i (x 0)) ▸ (R.good_spring i).on_axis hp h

lemma live_eta (hp : 2*R.k < p) (h : Price p (srad x)) (i) {q : ℝ}
    (hi : q ≤ life - R.fee) (lo : q ≤ p - 2*R.k) :
    Price q (R.live i x - keta 4) :=
  (((R.good_fleet i).on_axis hp h).mono lo).sub_trans ((R.live_axis i _).mono hi)

/-- Subtract the two profiles. -/
def error (R : Shuttle) (i : Mark) (W : Frame) (x : KV 4) :=
  (R.reading i x - R.raw W (ftn • x)) - (R.q.g x - keta 4)

lemma Good.error_both {W} (g : R.Good W) (i T n) :
    Both R.step (fun z => R.error i W (chord T n z)) :=
  ((R.reading_both _ _ _).sub (g.raw_both _ _)).sub
    ((R.pilot_both _ _).sub (Both.const R.gap _))

namespace Hoop
variable (H : R.Hoop d x)
include H

lemma squish_price : Price (life-d) (srad (ftn • x)) :=
  by rw [squish_rad]; exact H.ex.price

lemma tail (hx : x ∈ extAF R.w) : Price d (R.q.g x - keta 4) := by
  simpa using R.facts.g_flat.val hx H.rad

lemma err_inner (hx : x ∈ extAF R.w) (hd : d ≤ 3*R.rim) (i) :
    Price (life - R.fee) (R.error i (R.fleet i) x) := by
  rw [error,sub_sub_sub_comm]
  refine ((H.gap hd hx i).mono (by fare)).sub
    (live_eta ?_ H.squish_price i le_rfl ?_) <;> rarith [R.size,hd]

lemma err_outer (hx : x ∈ extAF R.w) (hd : life-d ≤ 3*R.rim) (i) :
    Price (life - R.fee) (R.error i (R.fleet i) x) :=
  (H.exterior hd i).sub ((H.tail hx).mono (by rarith [R.size,hd]))

end Hoop

lemma err (hx : x ∈ R.yard) (i) :
    Price (life - R.fee) (R.error i (R.fleet i) x) := by
  obtain ⟨d,H⟩ := hoop hx
  rcases le_or_gt d 0 with hd | hd
  · exact H.err_inner hx.1 (hd.trans (by fare)) _
  rw [← chord_self x]
  exact sentry ((R.good_fleet i).error_both _ _ _)
    (fun b h => (b.hoop ..).err_inner (chord_yard b.mem _ _).1 h _)
    (fun b h => (b.hoop ..).err_outer (chord_yard b.mem _ _).1 h _)
    _ (H.bead hd).mem

lemma close (hx : x ∈ R.yard) (i) :
    Price R.k (R.reading i x - R.q.g x) := by
  obtain ⟨d,H⟩ := hoop hx
  have h := err hx i
  rw [error,sub_sub_sub_comm] at h
  have s := H.squish_price.mono H.small.le
  exact recover (h.mono (by fare)) (live_eta (by fare) s i (by fare) (by fare))

lemma reading_det (hx : x ∈ R.yard) (i) : ExactPrice 0 (R.reading i x).det :=
  exact_move (R.facts.det hx.1).2
    ((det_gap R.kpos (R.pilot_price hx.1) (close hx i)).high R.kpos)

/-! ## In compact gauge -/

def veil (x : KV 4) := factor x ^ 2

lemma veil_price (x) : Price 0 (veil x) := by rw [veil,factor]; zprice []

lemma veil_gap (h : Price p (srad x)) : Price (2*p) (veil x - 1) := by
  rw [veil,factor,← show (1:K)^2 = 1 from one_pow _,sq_sub_sq]
  exact pmulr ((Price.cos _).add Price.one) (cos_price h)

lemma bend_gap (h : Price p (srad x)) (hx : x ∈ hall 0) :
    Price (2*p) (bend x) := by
  obtain ⟨C,hC⟩ := Transit.bend_bound
  intro i j
  have b := hC x hx 0 (by decide) Fin.elim0 i j
  rw [iterZ_zero] at b
  have q : Price (2*p) (srad x ^ 2) := by zprice [h]
  exact (pmulr (Price.natCast C) q).of_abs_le (b.trans (le_abs_self _))

lemma unveil (R : Shuttle) (W) (hx : x ∈ glow) :
    veil x • R.raw W x = R.sheet W x := by
  rw [veil,raw,KCanvas.phys,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ (factor_high hx).ne_zero),
    one_smul]

def ink (R : Shuttle) (i : Mark) (x : KV 4) :=
  veil (ftn • x) • R.reading i x
lemma veil_id (c : K) (g : KMat 4 4) : c • g - g = (c-1) • g := by rw [sub_smul,one_smul]

lemma leading (hx : x ∈ R.yard) (i) :
    Price (life - R.fee) (R.ink i x - R.sheet (R.fleet i) (ftn • x) -
      (R.q.g x - keta 4)) := by
  obtain ⟨d,H⟩ := hoop hx
  rw [ink,← R.unveil _ H.squish, ← smul_sub]
  refine Price.sub_trans (b := veil (ftn • x) • (R.q.g x - keta 4)) ?_ ?_
  · rw [←smul_sub]
    exact psmulr (veil_price _) (err hx i)
  · rw [veil_id]
    exact ((veil_gap H.squish_price).smul (H.tail hx.1)).mono (by rarith [H.small,R.size])

def smear (R : Shuttle) (i : Mark) (x : KV 4) :=
  ((chi x)^2)⁻¹ • (R.ink i x - R.q.g x - bend (ftn • x))

lemma smear_both (R : Shuttle) (i T n) :
    Both R.step (fun z => R.smear i (chord T n z)) := by
  have v := R.spun (f := veil)
    (fun _ h => ((Transit.regular_factor.weaken (by fare)).hol _ (hall_of_high h)).pow 2)
    (fun _ _ => veil_price _) T n
  have b := R.spun (f := bend)
    (fun _ h => ((Transit.regular_empty.weaken (by fare)).hol _ (hall_of_high h)).sub (.const _))
    (fun _ h => (bend_gap (High.price h) (hall_of_high h)).mono (by rarith)) T n
  have k : Both R.step (fun z => (chi (chord T n z)^2)⁻¹) := by
    refine (((Both.const R.gap ftn⁻¹).mul (Both.id R.gap)).pow 2).congr
      (fun z h => ?_)
    rw [chi,chord_rad h.1, ← inv_pow,mul_inv,inv_inv]
  exact k.smul (((v.smul (R.reading_both i T n)).sub (R.pilot_both T n)).sub b)

namespace Hoop
variable (H : R.Hoop d x)
include H

lemma weight : Price (-(2*(life-d))) ((chi x ^ 2)⁻¹) := by zprice [H.ex]

lemma smear_inner (hx : x ∈ extAF R.w) (hd : d ≤ 3*R.rim) (i) :
    Price (-4*R.fee) (R.smear i x) := by
  have j := H.gap hd hx i
  have a : Price (2*life - 4*R.fee) (R.ink i x - R.q.g x) := by
    refine Price.sub_trans ?_ j
    rw [ink,veil_id]
    exact (psmull (veil_gap H.squish_price) (H.cost hx i)).mono (by rarith [R.size,hd])
  exact (H.weight.smul (a.sub ((bend_gap H.squish_price H.hall0).mono
    (by rarith [R.size,hd])))).mono (by rarith [H.nonneg])

lemma smear_outer (hx : x ∈ extAF R.w) (hd : life-d ≤ 3*R.rim) (i) :
    Price (43*lumen/100) (R.smear i x) := by
  have a := leading (show x ∈ R.yard from ⟨hx,H.high⟩) i
  have b := (R.good_fleet i).gap H.hall0
  rw [sub_sub_sub_comm] at a
  rw [smear,bend]
  refine (H.weight.smul ((a.mono (show 44*lumen/100 ≤ _ by fare)).sub_trans ?_)).mono ?_
  · rw [sub_sub_sub_cancel_right]; exact b
  · rarith [R.size,hd]

lemma smear_price (hd : 0 < d) (i) :
    Price (min (43*lumen/100) (-4*R.fee + d)) (R.smear i x) := by
  rw [← chord_self x]
  exact sentry_strong (R.smear_both _ _ _)
    (fun b h => (b.hoop ..).smear_inner (chord_yard b.mem _ _).1 h _)
    (fun b h => (b.hoop ..).smear_outer (chord_yard b.mem _ _).1 h _)
    (by fare) (H.bead hd)

end Hoop

end Shuttle

/-! ## Vacuum on full yard -/

section
variable [Zoom] [ArcTheory]
variable {U : Set (KV 4)} {g : Field4}

def walks (U : Set (KV 4)) : EE.Rel K (KV 4 → K) where
  r _ _ f := Hol f U
  mono h _ := h
  add h q := h.add q
  neg h := h.neg
  mul h q := h.mul q
  zero := Hol.const _
  one := Hol.const _
  half := Hol.const _

lemma hol_dm (h : Hol g U) (w : WideZ U) (i) :
    Hol (fun x => dm g x i) U :=
  fun _ a m u v => ((h.apply u).apply v).hol_difZ_const w (Pi.single i 1) a m

lemma hol_einstein (h : Hol g U) (w : WideZ U)
    (det : ∀ x ∈ U, ExactPrice 0 (g x).det) (Λ) :
    Hol (einstein Λ g) U := by
  have k : (walks U).mat_pi (6*0) _ (einstein Λ g) :=
    (walks U).einstein_pi (Λ := 0) (g := 0) (u := 0) (dg := 0) (ddg := 0)
      (Λ' := fun _ => Λ) (g' := g) (u' := fun x => (g x)⁻¹)
      (dg' := dm g) (ddg' := ddm g)
      (.const _) (fun _ _ => (h.apply _).apply _)
      (fun _ _ => ((h.matrix_invZ det).apply _).apply _)
      (fun i _ _ => ((hol_dm h w i).apply _).apply _)
      (fun i j _ _ => ((hol_dm (hol_dm h w j) w i).apply _).apply _)
  exact fun _ a m i j => k i j a m

end

namespace Shuttle
variable [Request] [Design] [Block] [Loom] [Tidy]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory]
variable [SS.ToolsTheory]
variable [Kin.BridgeTheory]
variable [KmanTheory] [PaletteTheory] [Transit]
variable [SecNorm] [SolverOps] [SolverTheory]
variable [WAction.Theory] [Collar.Theory] [EE.Theory]
variable [PictureTheory] [Kin.CovTheory]
variable [Hyp.API] [Hyp.ZoomAPI] [Collar.ShiftAPI]
variable [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory]
variable [SS.EarOpsTheory]

variable {R : Shuttle} {d : ℝ} {x y : KV 4}

lemma cabin_air (r : Roof R.range 13 d y) (ge : 3 ≤ srad y)
    (det : (R.cabin y).det ≠ 0) :
    Air (-3*ftn^2) R.cabin y := by
  have sy := R.picture.symm 0
  have a := mem_of_superset (discAF_mem ..) r.disc_room
  have m : IsMetricAt R.cabin y :=
    ⟨niceM_zoom.mpr ((r.hol R.full).atZ a),mem_of_superset a
      (fun _ hy => (r.move hy).symm R.full sy),det⟩
  have d : (R.sound 0 (Roof.lab R.range y)).det ≠ 0 := by
    intro e
    apply det
    rw [show R.cabin = Kin.inner ftn R.range.Q R.sound from rfl,r.transfer.det_inner]
    dsimp [Roof.lab] at e
    rw [e,mul_zero,zero_div]
  have e := r.transfer.res_eq (r.calm R.full sy R.σ.ν) r.z.ne_zero d
  have z : Lab.res R.σ.ν R.sound 0 (Kin.toLab ftn R.range.Q y) = 0 :=
    R.clean.1 0 _ (r.shell ge)
  refine ⟨m,(m.isMetric.density_zero_iff _ (isUnit_iff_ne_zero.mpr m.vol_ne) _ _).mp
    (e.symm.trans ?_)⟩
  dsimp only [Kin.innerF]
  rw [z,mul_zero,zero_mul,smul_zero]

lemma air_real (hx : x ∈ R.yard) (ge : 3 ≤ srad x) (i) :
    Air (-3*ftn^2) (R.reading i) x := by
  obtain ⟨_,H⟩ := hoop hx
  have a := (reading_det hx i).ne_zero
  rw [reading_eq,dye_det] at a
  have b : 3 ≤ srad (R.pose i x) := by rw [H.pose_rad]; exact H.range_lo ge
  exact (cabin_air (H.pose_roof hx.1 i) b (right_ne_zero_of_mul a)).pull
    (H.pose_at i) (exact_one (H.stile_det i)).ne_zero

lemma reading_air (hx : x ∈ R.yard) (i) : Air (-3*ftn^2) (R.reading i) x := by
  obtain ⟨_,H⟩ := hoop hx
  have a := reading_analytic hx i
  have s := H.af_yard hx.1
  have m := discAF_mem x R.w
  refine ⟨⟨niceM_zoom.mpr (a.atZ m), mem_of_superset m (fun _ h =>
    (hoop (s h)).choose_spec.symmetric (s h).1 i), (reading_det hx i).ne_zero⟩, ?_⟩
  have w : WideZ (discAF R.w x) := by
    rw [discAF_eq H.rad]
    exact .disc ..
  exact clip_eq R.wpos.le hx.1 (hol_einstein a w (fun _ h => reading_det (s h) i) _)
    (Hol.const 0) (fun _ h ge => (air_real (s h) ge i).eqn)

end Shuttle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
