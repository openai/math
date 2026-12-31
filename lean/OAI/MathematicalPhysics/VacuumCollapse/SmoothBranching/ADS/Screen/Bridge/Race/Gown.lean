module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Race.Warp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# On the actual solution

We check the body-gauge expansions on the final station. This is the
controlled solution, very close to the free one used in extracting
the fog.

As well as the estimates we need widths. In particular the new body
time (including at tiny radius) has a good width. In this gauge
spatial rotation about the axis can also vary with good width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Race

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped RealArith
open ZoomCalc AxK Ext Wave Wave.Lab Echo
open scoped Matrix
open Cal KCanvas Ext.G Wave.Pr Ext.G.Weave
open Shuttle

variable [Request] [Design] [Block] [Loom] [Tidy]
variable [Beacon] [Dress] [Draw] [Portal] [Solo] [Kiosk.Feedback]
variable [DressBasic] [DrawOK] [SoloTheory] [CollarTheory]
variable [ArcTheory]
variable [ElemTheory] [AxK.Theory] [AFTheory]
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
variable [BraceTheory]
variable [HearTheory]

variable {x y : KV 4} {d : ℝ}

/-! ## Received field -/

def costume := Dress.g Dress.z₀
def gown := Launch.central Dress.z₀
def metric := loom.weft gown

lemma dressed : costume =
    (solo R.q R.P.s R.σ R.p (some Draw.marks) Draw.χ).sound.1 := by
  rw [costume,DrawOK.eq_grow,SoloTheory.grow_eq]; rfl

lemma actual : R.range.Full 13 0 costume := by
  rw [dressed]
  exact controlled.cast.picture.full

lemma sister : R.range.Full 13 (100*life) (costume - R.sound) := by
  rw [dressed]; exact controlled.close.1

open Hear

lemma book : R.range.Valid 13 := R.picture.valid

abbrev spot := R.range.spot ftn 13

lemma veil (h : x ∈ spot) : gown x = costume 0 x := actual.mantle.neutral x h _

/-! ## Compactifier -/

open Radius (bend)

abbrev tint (x : KV 4) := K.cos (srad x)
abbrev tone (x : KV 4) := K.cos (bend (srad x))

lemma cos_disk {u : K} (h : K.cos (u/2) ≠ 0) :
    2 / (1 + diskR u ^ 2) - 1 = K.cos u := by
  rw [diskR, div_pow,one_add_div (pow_ne_zero _ h),
    add_comm (K.cos _ ^ 2),K.sin_sq_add_cos_sq,one_div,div_inv_eq_mul]
  have e := K.cos_two_mul (u/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at e
  linear_combination K.sin_sq_add_cos_sq (u/2) - e

lemma kZ_place (l : Lane (srad x)) : kZ (place x) = tone x := by
  rw [kZ_eq,l.place_radius];exact cos_disk l.den.ne_zero

lemma pale (l : Lane (srad x)) (h : srad x ≤ 0.4) : 0 < tone x := by
  have a := Radius.mono.monotone h
  rw [bend_of_low (χ := 0.4) (by zprice [])] at a
  generalize e : bend (srad x) / 2 = u
  have b : |K.sin u| ≤ 0.2 := by
    apply (K.abs_sin_le_abs _).trans
    rw [←e,abs_of_pos l.half.1]
    exact (div_le_iff₀ zero_lt_two).mpr (a.trans (by norm_num))
  rw [tone,show bend (srad x) = 2*u by rw [←e,mul_div_cancel₀ _ two_ne_zero],K.cos_two_mul']
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr (b.trans (le_abs_self _))) zero_le_two).trans_lt (by norm_num))

lemma tint_ratio (l : Lane (srad x)) :
    loom.ratio x = if srad x ≤ 0.2 then tint x / tone x else 1 := by
  rw [Weave.ratio,←kZ_place l]; rfl

lemma past_ratio (l : Lane (srad x)) (h : bend (srad x) = srad x) : loom.ratio x = 1 := by
  rw [tint_ratio l]
  split
  next e =>
    rw [show tint x = tone x by rw [tone,h]]
    exact div_self (pale l (e.trans (by norm_num))).ne'
  rfl

lemma tint_glow (h : x ∈ glow) : srad x ≤ 0.2 :=
  (high_lt h (by zprice []) (by norm_num)).le

def fuse (x : KV 4) := tone x + 2 * (1-mask x)^2

lemma fuse_pos (l : Lane (srad x)) : 0 < fuse x := by
  rcases le_total (srad x) 0.4 with h|h
  · exact add_pos_of_pos_of_nonneg (pale l h) (by positivity)
  rw [fuse, mask, cut_far h, tone]
  exact (add_le_add_left (K.neg_one_le_cos _) _).trans_lt' (by norm_num)

lemma can_fuse (l : Lane (srad x)) :
    1 + (tint x - tone x) / fuse x = loom.ratio x := by
  by_cases h : x ∈ glow
  · have e := tint_glow h
    rw [tint_ratio l,ite_eq_left e,fuse,cut_glow h,sub_self,zero_pow two_ne_zero,mul_zero,add_zero,
      one_add_div (pale l (e.trans (by norm_num))).ne',add_sub_cancel]
  · rw [past_ratio l (bend_of_low h),tone,bend_of_low h,tint,sub_self,zero_div,add_zero]

lemma factor_lifts {S : Set (KV 4)} (h : ∀ x ∈ S, Lane (srad x)) :
    LiftsOn loom.factor S := by
  have r := model_srad.lifts.mono (Set.subset_univ S)
  have t := (Radius.lifts.comp r (fun _ _ => trivial)).cos
  have f : LiftsOn fuse S := t.add ((LiftsOn.const _).mul (((LiftsOn.const _).sub
    (mask_lifts.mono (Set.subset_univ S))).pow 2))
  exact (((LiftsOn.const _).add ((r.cos.sub t).div f
    (fun _ e => (fuse_pos (h _ e)).ne'))).congr (fun _ e => can_fuse (h _ e))).pow 2

lemma Pod.tint_hol (H : Pod d x) : Hol tint (roam d x) :=
  fun _ a m => (H.rad_hol a m).cos (fun _ h => (H.move (m h)).cost.sub
    (H.move (m zero_mem_delta)).cost)

/-! ## Regions

We use the body domain through its halo. While moving along discs,
we will also work in larger regions.
-/

structure Deep (d : ℝ) (x : KV 4) : Prop extends Pod d x where
  deep : R.rim < d

structure Outer (d : ℝ) (x : KV 4) : Prop extends Pod d x where
  upper : x ∈ hall pause
  outer : d ≤ R.rim

lemma regions (hx : x ∈ body6) : ∃ d, Deep d x ∨ Outer d x := by
  obtain ⟨d,H⟩ := pod_body (widen hx)
  exact ⟨d,(lt_or_ge R.rim d).imp (fun h => ⟨H,h⟩) (fun h => ⟨H,body_hall (widen hx),h⟩)⟩

abbrev shrink (x : KV 4) := ftn⁻¹ • x
abbrev ran := Weave.r

lemma shrink_radius (x) : srad (shrink x) = ran x := by
  rw [srad_krad,shrink,ksp_smul,krad_smul,abs_of_pos (inv_pos.mpr (mon_pos _)),
    ← srad_krad, ← div_eq_inv_mul]
  rfl

lemma zoom_shrink (x) : ftn • shrink x = x := smul_inv_smul₀ (mon_pos _).ne' _

lemma shrink_dir (x) : sdir (shrink x) = sdir x := by
  rw [sdir,shrink_radius,show ran x = srad x / ftn from rfl,
    shrink,ksp_smul,smul_smul,div_eq_mul_inv,mul_inv, inv_inv,
    mul_assoc,mul_inv_cancel₀ (mon_pos _).ne', mul_one]; rfl

lemma shrink_lower (hx : x ∈ body6) : 3 ≤ srad (shrink x) := by
  rw [shrink_radius]
  exact hem_lo.trans ((le_div_iff₀' (mon_pos _)).mpr hx.1)

lemma shrink_ext (hx : x ∈ body6) : shrink x ∈ extAF R.w := .inl (shrink_lower hx)

namespace Pod

variable (H : Pod d x)
include H

lemma span : ExactPrice (d-life) (ran x) := H.rad.div (ExactPrice.mon _)
lemma span_pos : 0 < ran x := div_pos H.pos (mon_pos _)

lemma distant_space (h : y ∈ Voice.distantDisc x) :
    High (d+distant) (ksp y - ksp x) := by
  have e := H.rad.price.smul_high h.2
  rwa [smul_inv_smul₀ H.rad.ne_zero] at e

lemma distant_roam : Voice.distantDisc x ⊆ roam d x :=
  fun _ h => ⟨(show High distant _ from h.1).mono (by tariff),(H.distant_space h).mono (by tariff)⟩

lemma distant_disc : Voice.distantDisc x ⊆ disc distant x := by
  intro y h
  rw [mem_disc,←ktx_ksp (y-x),Pi.sub_apply,ksp_sub]
  exact h.1.ktx ((H.distant_space h).mono (le_add_of_nonneg_left H.nonneg))

lemma fine_disc : disc fine x ⊆ Voice.distantDisc x := by
  intro y h
  refine ⟨(High.apply h 0).mono (show distant ≤ fine by tariff),?_⟩
  rw [←ksp_sub]
  exact (H.rad.low.inv.smul_high (High.ksp h)).mono
    (show distant ≤ _ from (by tariff : distant ≤ -life+fine).trans
      (add_le_add_left (neg_le_neg H.small) _))

lemma compact (h : ran x ≤ 2*rc) : life-d ≤ limit :=
  neg_le_neg_iff.mp (by rw [neg_sub]
                        exact ((pmulr two.price (Price.mon _)).of_le H.span_pos.le h).le H.span.low)

lemma away (h : rc/3 ≤ ran x) : limit ≤ life-d :=
  neg_le_neg_iff.mp (by
    rw [neg_sub]
    exact H.span.price.le (low_le
      (by simpa only [sub_zero] using ((ExactPrice.mon (-limit)).div (show ExactPrice 0 3 by zprice [])).low)
      (div_nonneg (mon_pos _).le (by norm_num)) h))

end Pod

/-! ## Deep region

Here we can use all the estimates from the cabin reading. We give
an exact chart identification.
-/

def read (u) := dye (R.stile 0 u) (Roof.cabin R.range costume (R.pose 0 u))

namespace Deep
variable (H : Deep d x)
include H

lemma move (h : y ∈ roam d x) : Deep d y := ⟨H.toPod.move h,H.deep⟩

lemma hoop : R.Hoop (life-d) (shrink x) where
  nonneg := sub_nonneg.mpr H.small
  small := by rw [sub_sub_cancel]; exact H.deep
  rad := by rw [shrink_radius,neg_sub]; exact H.span

lemma glow : x ∈ Bridge.glow :=
  H.rad.price.high ((by tariff : 0 ≤ R.rim).trans_lt H.deep)

lemma mask_one : Race.mask x = 1 := cut_glow H.glow

lemma lane : Lane (srad x) := H.toPod.lane (hall_of_high H.glow)
lemma place_at : HolAt place x := ⟨_,(H.place_hol (hall_of_high H.glow)).mono H.roam_fine⟩

lemma chi : Shuttle.chi (shrink x) = srad x := by rw [← squish_rad,zoom_shrink]

lemma now : R.now 0 (shrink x) = old x := by
  rw [Shuttle.now,old,H.mask_one,Prod.fst_zero,zero_add,
    show ftn*shrink x 0 = (ftn • shrink x) 0 from rfl,zoom_shrink]

lemma vane : Race.vane x =
    R.range.Q * (R.tip 0 (shrink x) * turntable (R.phi 0 (shrink x))) := by
  rw [Race.vane,H.mask_one,wing,warp_one,tip,phi,H.now,latchArg,one_mul,rangeR,H.chi,
    rho_eq,Prod.snd_zero,zero_sub]
  rfl

lemma place_pose : place x = Roof.lab R.range (R.pose 0 (shrink x)) := by
  rw [Roof.lab,(Kin.transfer (Roof.seat book)).toLab_eq,Shuttle.stamp,H.now,place,H.vane,pose,
    ksp_ktx,mount,Shuttle.scale,H.chi,rho_eq,shrink,ksp_smul,sdir,
    Matrix.smul_mulVec]
  simp only [Matrix.mulVec_smul,smul_smul,Matrix.mulVec_mulVec]
  congr 2
  field_simp [(mon_pos life).ne',H.pos.ne']

lemma jac_pose : Jac place x = Kin.cabinMat R.range.Q * R.stile 0 (shrink x) := by
  have a : HolAt (Roof.lab R.range) (R.pose 0 (shrink x)) := ⟨0,Roof.lab_hol _⟩
  have b := H.hoop.pose_at 0
  have c : HolAt shrink x := squash_at _ _
  rw [matrix_eq (h := fun y => Roof.lab R.range (R.pose 0 (shrink y))) H.place_at
      ⟨fine,fun _ h => (H.move (H.roam_fine h)).place_pose⟩,
    jac_comp (f := fun y => R.pose 0 (shrink y)) a (b.comp c),jac_comp b c,shrink,squish_jac,lab_jac,
    mul_smul_comm,mul_one,smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ (mon_pos _).ne']

variable (he : shrink x ∈ extAF R.w)
include he

lemma spot_mem : place x ∈ spot :=
  H.place_pose ▸ (H.hoop.pose_roof he 0).spot

lemma receive :
    metric x = tint x ^ 2 • read (shrink x) := by
  change loom.ratio x ^ 2 • dye (Jac place x) (gown (place x)) = _
  rw [veil (H.spot_mem he),tint_ratio H.lane,ite_eq_left (tint_glow H.glow),← kZ_place H.lane,
    H.jac_pose,H.place_pose,div_pow,div_eq_mul_inv,mul_smul,← dye_dye,← dye_smul]
  rfl

lemma close :
    Price (100*life) (metric x - tint x ^ 2 • R.reading 0 (shrink x)) := by
  rw [H.receive he,←smul_sub,read,reading_eq,←dye_sub]
  have p : Price 0 (tint x ^ 2) := by unfold tint; zprice []
  apply psmulr p
  apply dye_price (H.hoop.stile_price 0)
  convert (H.hoop.pose_roof he 0).cost sister using 1
  unfold Shuttle.cabin Roof.cabin Kin.inner
  simp only [Pi.sub_apply,smul_sub,sub_mul,mul_sub]
  rfl

/-! ### Widths and local screw -/

lemma screw {j} (hj : IntK j) :
    metric (twist j x) = rotM (j*yaw) * metric x * (rotM (j*yaw))ᵀ := by
  let y := twist j x
  have r : srad y = srad x := twist_rad ..
  have Y : Deep d y := ⟨⟨H.nonneg,H.small,r.symm ▸ H.rad⟩,H.deep⟩
  have ey : shrink y ∈ extAF R.w := by
    simpa only [extAF,shrink_radius,Set.mem_ofPred_eq,ran,Weave.r,r] using he
  have ep : gown (place y) = gown (place x) := by
    rw [veil (H.spot_mem he),veil (Y.spot_mem ey)]
    simp only [y,place_twist hj, shiftT]
    rw [actual.mantle.period _ _ (by rw [ktx_ksp]; exact H.spot_mem he) j hj,ktx_ksp]
  have f : loom.factor y = loom.factor x := by
    simp only [Weave.factor,tint_ratio H.lane,tint_ratio Y.lane,tint,tone,r]
  have a := jac_comp (f := twist j) (x := x) Y.place_at (aim_at (j*beat) (j*yaw) x)
  rw [funext (place_twist hj), jac_comp (shift_at ..) H.place_at,jac_shiftT,one_mul,
    show Jac (twist j) x = _ from aim_jac (j*beat) (j*yaw) x] at a
  let A := rotM (j*yaw)
  trans dye Aᵀ (metric x)
  · change loom.factor y • dye (Jac place y) (gown (place y)) =
      dye _ (loom.factor x • dye (Jac place x) (gown (place x)))
    rw [ep,f,dye_smul,dye_dye,a,mul_assoc,
      show _ * Aᵀ = 1 by dsimp [A]; rw [transpose_rotM,←rotM_add,add_neg_cancel,rotM_zero],
      mul_one]
  · rw [dye,Matrix.transpose_transpose]

end Deep

lemma read_yaw (H : R.Hoop d x) (hx : x ∈ extAF R.w)
    {y : K → KV 4} (ay : Arc y) (my : Set.MapsTo y delta (R.box d R.w x))
    {β : K → K} (a : Arc β) (m : Set.MapsTo β delta (disc (2*R.k) 0)) :
    Arc (fun z => read (rot (β z) (y z))) := by
  have b := m.mono_right (disc_anti (show 0 ≤ 2*R.k by tariff))
  have v := arc_rot a ay b
  have mv := fun z (hz : z ∈ delta) => H.yaw_mem (b hz) (box_mono R.wpos.le (my hz))
  have j := H.stile_hol 0 v (fun z => mv z)
  have r := H.pose_hol 0 v (fun z => mv z)
  have t : Arc (fun z => rot (-β z) (R.pose 0 (rot (β z) (y z)))) :=
    arc_rot a.neg r (t := 0) (fun z hz => by
      have e := mem_disc.mp (b hz); simpa only [mem_disc,sub_zero] using e.neg)
  have g := (H.pose_roof hx 0).yaw_room actual t
    (fun _ hz => H.yaw_pose_mem 0 (b hz) (my hz)) a
    (m.mono_right (disc_anti (by
      change R.P.p ≤ _
      exact (H.roof hx).size.2.2.2.trans (by tariff))))
  simp only [rot_rot_neg] at g
  exact (j.transposeZ.mul g).mul j

lemma shrink_box (ht : High pause (y 0-x 0))
    (hp : High (d + R.w) (ksp y-ksp x)) :
    shrink y ∈ R.box (life-d) R.w (shrink x) := by
  constructor
  · change High _ (ftn⁻¹ * y 0 - ftn⁻¹ * x 0)
    rw [←mul_sub]; zprice [ht,ExactPrice.mon life]
  rw [shrink,shrink,ksp_smul,ksp_smul,←smul_sub]
  exact ((ExactPrice.mon _).low.inv.smul_high hp).mono (by rarith)

lemma shrink_arc {f} (a : Arc f) : Arc (fun z => shrink (f z)) :=
  (Arc.const _).smul a

namespace Deep
variable (H : Deep d x) (he : shrink x ∈ extAF R.w)
include H he

omit H he in
lemma path (x) (a : Bump) : shrink (Voice.path x a) = rot a.2.1 (shrink (skid x a)) := by
  change shrink (rot _ (skid x a)) = _
  rw [← rotM_mulVec,← rotM_mulVec,shrink,shrink,Matrix.mulVec_smul]

omit he in
lemma skid {a} (ha : a ∈ Voice.band) :
    shrink (Race.skid x a) ∈ R.box (life-d) R.w (shrink x) :=
  shrink_box (skid_time x ha) (H.skid_space ha)

lemma wide : Hol (fun a => metric (Voice.path x a)) Voice.band := by
  intro f a m
  have c := H.tint_hol (path_hol x a m) (fun _ h => H.path_move (m h))
  have b := read_yaw H.hoop he (shrink_arc (skid_hol x a m))
    (fun _ h => H.skid (m h)) a.snd.fst (fun _ h => by rw [mem_disc,sub_zero]; exact bump_yaw (m h))
  refine ((c.pow 2).smul b).congr fun _ h => ?_
  beta_reduce
  rw [(H.move (H.path_move (m h))).receive,path]
  rw [path]
  exact (yard_same (H.hoop.box_yard he (H.skid (m h))) (srad_rot ..)).1

omit he in
lemma to_box (h : y ∈ Voice.distantDisc x) :
    shrink y ∈ R.box (life-d) R.w (shrink x) :=
  shrink_box (H.distant_roam h).1 ((H.distant_space h).mono (by tariff))

lemma hol : Hol metric (Voice.distantDisc x) := by
  intro f a m
  have c := H.tint_hol a (fun _ h => H.distant_roam (m h))
  have b := read_yaw H.hoop he (shrink_arc a) (fun _ h => H.to_box (m h)) (.const 0)
    (fun _ _ => mem_disc_self)
  simp only [rot_zero] at b
  exact ((c.pow 2).smul b).congr fun _ h => ((H.move (H.distant_roam (m h))).receive
    (H.hoop.box_yard he (H.to_box (m h))).1).symm

lemma thru (h : y ∈ disc fine x) : place y ∈ R.range.thru ftn := by
  have k := H.fine_disc h
  exact book.spot_subset _ ((H.move (H.roam_fine h)).spot_mem
    (H.hoop.box_yard he (H.to_box k)).1)

end Deep

/-! ## Outer region -/

structure Ball (d : ℝ) (x : KV 4) : Prop where
  small : d ≤ R.rim
  rad : ExactPrice d (srad x)
  tube : x ∈ kThick pause kTube

namespace Ball

abbrev slim := 4 * R.rim
lemma slim_ok : pause ≤ slim := by unfold slim; tariff

variable (H : Ball d x)
include H

lemma rho : ExactPrice d (rhoDisk x) := by
  unfold rhoDisk
  change ExactPrice d (2*krad (ksp x))
  rw [←srad_krad]
  simpa only [zero_add] using two.mul H.rad

lemma rho_pos : 0 < rhoDisk x :=
  mul_pos zero_lt_two (by change 0 < krad (ksp x); rw [←srad_krad]; exact (srad_nonneg x).lt_of_ne H.rad.ne_zero.symm)

lemma past : 3*ftn ≤ rhoDisk x :=
  (high_lt ((pmulr (Price.ofNat _) (Price.mon _)).high (H.small.trans_lt (by tariff)))
    H.rho.low H.rho_pos.le).le

lemma thru : x ∈ R.range.thru ftn := ⟨⟨H.rho_pos,Or.inl H.past⟩,H.tube⟩

lemma space_move (h : y ∈ disc slim x) : High slim (ksp y-ksp x) := by
  rw [←ksp_sub];exact High.ksp h

lemma move (h : y ∈ disc slim x) : Ball d y where
  small := H.small
  rad := exact_move H.rad ((srad_space (H.space_move h)).mono
    (H.small.trans (by unfold slim; tariff)))
  tube := let ⟨_,u,v⟩ := H.tube
          ⟨_,u,(High.mono h slim_ok).sub_trans v⟩

lemma ear (h : y ∈ disc slim x) : ksp y ∈ earDisc R.w x :=
  (H.rho.low.inv.smul_high (H.space_move h)).mono (by unfold slim; rarith [H.small,R.size])

lemma time (h : y ∈ disc slim x) : y 0 ∈ timeDisc R.P (x 0) := by
  change High _ (_ / _)
  rw [div_eq_mul_inv]
  exact ((High.apply h 0).mul_price (R.valid.strip.floor _)).mono
    ((R.valid.tier.2.trans (by norm_num : (1.1:ℝ) ≤ 2)).trans (by unfold slim; tariff))

lemma turn (s : x ∈ spot) (h : y ∈ disc slim x) : y ∈ spot := by
  have a := book.spot_near (Or.inl rfl) _ s _ (H.ear h)
  have b : ktx (y 0) (ksp (ktx (x 0) (ksp y))) ∈ spot :=
    book.spot_time _ a _ (H.time h)
  rwa [ksp_ktx,ktx_ksp] at b

lemma hol_spot (s : x ∈ spot) : Hol gown (disc slim x) := by
  intro f a m
  have cross {z t} (h : z ∈ delta) (e : t ∈ delta) : f z ∈ disc slim (f t) :=
    High.sub_trans (m h) (High.sub_symm (m e))
  apply Arc.congr (arc_diag (fun t z => costume 0 (ktx (f t 0) (ksp (f z)))) ?_ ?_)
  · intro z h; beta_reduce; rw [ktx_ksp, veil (H.turn s (m h))]
  · intro t h
    exact actual.mantle.annulus _ (H.turn s (m h)) a.ksp
      (fun _ e => (H.move (m h)).ear (cross e h))
  · intro z h
    exact actual.mantle.time _ (H.turn s (m h)) (a.apply 0)
      (fun _ e => (H.move (m h)).time (cross e h))

lemma mask (s : x ∉ spot) : Hear.mask R.P.s 13 x = 1 := by
  have h : 1 ≤ xRat R.P.s 13 x := by
    by_contra! h
    exact s ⟨H.thru.1, Price.one.of_le (div_nonneg H.rho_pos.le (book.b_pos _).le) h.le⟩
  exact K.smoothTransition.one_of_one_le (by linear_combination 2*h)

lemma hol : Hol gown (disc slim x) := by
  by_cases s : x ∈ spot
  · exact H.hol_spot s
  have b := R.stamp_regular _ actual.bulk.regularZ
  apply ((b.thick.hol x H.tube).mono (disc_anti slim_ok)).congr
  intro y h
  have Y := H.move h
  have k : y ∉ spot := fun a => s (Y.turn a (High.sub_symm h))
  rw [Lab.stamp,crop, show R.range.P = R.P from rfl,Y.mask k,one_smul]
  rfl

lemma gap (t : x ∈ kTube) : Price (life-R.fee) (gown x - R.velvet x) := by
  have p := R.bands.outer (0+x 0 • R.σ.ν) x ⟨t,H.rho_pos,H.rho.low.inv.mono (by rarith [H.small,R.size])⟩
  exact Price.sub_trans ((sister.price _ _ ⟨H.rho_pos,H.past,t⟩).mono (by tariff)) p

end Ball

namespace Outer

variable (H : Outer d x)
include H

lemma less : d < life := H.outer.trans_lt (by tariff)

lemma radius_raw : bend (srad x) = srad x := by
  unfold Radius.bend
  rw [Radius.low_shift,add_zero]
  exact fun g => H.rad.low (g.high H.less)

lemma lane : Lane (srad x) := H.toPod.lane (hall_base H.upper)

lemma bit : Race.bit (radius (srad x)) = 1 :=
  bit_one H.less H.lane.radius_pos (H.lane.radius_exact H.rad)

lemma same : place x = glass.view x := by
  refine event rfl ?_
  rw [place,ksp_ktx,vane,H.bit,radius,H.radius_raw,sdir,Matrix.mulVec_smul,smul_smul,
    Shuttle.Frame.view,disk_space (hall_base (clear.maps H.upper)),clear.rad,
    Shuttle.Frame.map,ksp_ktx, div_eq_mul_inv]
  rfl

lemma move (h : y ∈ Voice.distantDisc x) : Outer d y where
  toPod := H.toPod.move (H.distant_roam h)
  upper := disc_band H.upper (disc_anti (by tariff) (H.distant_disc h))
  outer := H.outer

lemma receive : metric x = dye (Jac glass.view x) (gown (glass.view x)) := by
  have e := matrix_eq (clear.view_at H.upper) (h := place)
    ⟨fine,fun _ h => (H.move (H.fine_disc h)).same.symm⟩
  change loom.ratio x ^ 2 • dye (Jac place x) (gown (place x)) = _
  rw [past_ratio H.lane H.radius_raw,one_pow,one_smul,e,H.same]

lemma ball : Ball d (glass.view x) where
  small := H.outer
  rad := by rw [←H.same,H.lane.place_radius]; exact H.lane.radius_exact H.rad
  tube := tube_hall (by tariff) (clear.maps H.upper)

lemma thru (h : y ∈ disc fine x) : place y ∈ R.range.thru ftn := by
  have Y := H.move (H.fine_disc h)
  rw [Y.same];exact Y.ball.thru

lemma gap (hx : x ∈ body6) : Price (life-R.fee) (metric x - fill x) := by
  have t : glass.view x ∈ kTube := by
    rw [tube,←exp_mono.le_iff_le,←H.same,H.lane.place_radius,H.lane.exp_radius,H.radius_raw,
      expR,K.arctan_one,show 2 * (K.pi/4) = K.pi/2 by ring]
    exact hx.2
  have e : fill x = dye (Jac glass.view x) (R.velvet (glass.view x)) := by
    rw [fill,Shuttle.sheet,dye_pull,canvas,dye_pull,dye_dye,Shuttle.Frame.view,
      ←jac_comp (disk_at (hall_base (clear.maps H.upper))) (clear.at_hall H.upper)]
    rfl
  rw [H.receive,e,←dye_sub]
  exact dye_price (clear.view_cost H.upper) (H.ball.gap t)

lemma slide : Set.MapsTo glass.view (Voice.distantDisc x) (disc Ball.slim (glass.view x)) := by
  have v {z} (h : z ∈ disc pause x) : glass.view z ∈ disc pause (glass.view x) :=
    Transit.maps_disc (by tariff) (hall_base (clear.maps H.upper)) (clear.move H.upper h)
  intro y h
  have yh := H.distant_disc h
  have j := ((clear.view_reg.hol _ H.upper).sub (.const (glass.view x))).price_sub_disc
    (fun _ k => High.price (v k)) (disc_anti (by tariff) yh) mem_disc_self (High.price yh)
  rw [sub_self, sub_zero] at j
  exact j.high (by unfold Ball.slim; tariff)

lemma hol : Hol metric (Voice.distantDisc x) :=
  let u := H.distant_disc.trans (disc_anti (by tariff : pause ≤ distant))
  (dye_hol (((regular_jac clear.view_reg).hol _ H.upper).mono u)
    (H.ball.hol.comp ((clear.view_reg.hol _ H.upper).mono u) H.slide)).congr
    (fun _ h => (H.move h).receive.symm)

end Outer

/-! ## Regularity -/

lemma hol (hx : x ∈ body6) : Hol metric (Voice.distantDisc x) := by
  rcases regions hx with ⟨d,H|H⟩
  · exact H.hol (shrink_ext hx)
  · exact H.hol

lemma thru (h : y ∈ kThick fine body6) : place y ∈ R.range.thru ftn := by
  obtain ⟨x,hx,k⟩ := h
  rcases regions hx with ⟨d,H|H⟩
  · exact H.thru (shrink_ext hx) k
  · exact H.thru k

lemma reg : RegularZ fine metric body6 where
  hol _ hx := (hol hx).mono (pod_body (widen hx)).choose_spec.fine_disc
  lifts := by
    have p : RegularZ fine place body6 := place_reg.mono (fun _ => widen)
    refine (factor_lifts ?_).smul (dye_lifts (regular_jac p).lifts
      ((actual.lifts book (Or.inl rfl)).comp
        (((LiftsOn.const 0).add ((p.lifts.apply 0).smul (.const Dress.speed.ν))).pair p.lifts)
        (fun _ h => ⟨trivial,thru h⟩)))
    rintro _ ⟨x,hx,k⟩
    obtain ⟨d,H⟩ := pod_body (widen hx)
    exact (H.move (H.roam_fine k)).lane
      (H.hall_move (hall_base (body_hall (widen hx))) (H.roam_fine k))

/-! ## Through two orders -/

abbrev shadow (x) := R.q.g (shrink x) - keta 4
def defect (x) := metric x - fill x - shadow x

lemma defect_cost (hx : x ∈ body6) : Price (life-R.fee) (defect x) := by
  have he := shrink_ext hx
  rcases regions hx with ⟨d,H|H⟩
  · have a := Shuttle.leading (show shrink x ∈ R.yard from ⟨he,H.hoop.high⟩) 0
    rw [ink,zoom_shrink,←fill_live H.glow,sub_sub] at a
    rw [defect,sub_sub]
    exact ((H.close he).mono (by tariff : life-R.fee ≤ _)).sub_trans a
  · have b : Price (life-d) (shadow x) := by
      simpa using R.facts.g_flat.val he
        (show ExactPrice (-(life-d)) _ by rw [shrink_radius,neg_sub]; exact H.span)
    exact (H.gap hx).sub (b.mono (by rarith [R.size,H.outer]))

lemma spinTerm_price {n} (p : Price 0 n) : Price 0 (spinTerm n) := by
  have u := Price.zero.ktx p
  have a : Price 0 (AxK.axis (ktx 0 n)) := by
    intro i
    fin_cases i
    · exact .zero
    · exact (u 2).neg
    · exact u 1
    · exact .zero
  have b : Price 0 dt := by
    intro i
    fin_cases i
    · exact .one
    all_goals exact .zero
  exact psmull two.price.neg (fun i j => (pmull (b i) (a j)).add (pmull (a i) (b j)))

lemma schwarz_gap {m z n} {p : ℝ} (hm : Price 0 m) (hz : Price p z) (hn : Price 0 n) (hp : 0 < p) :
    Price (2*p) (schwarzFar m z n - keta 4 - (m*z) • monopole n) := by
  have a := pmulr (pmulr two.price hm) hz
  have e : ExactPrice 0 (1 - 2*m*z) :=
    exact_one (by rw [sub_right_comm,sub_self,zero_sub]; exact a.neg.high hp)
  rw [schwarzFar,monopole,smul_smul,mul_comm (m*z),←mul_assoc,smul_add,
    add_assoc,add_sub_cancel_left,add_sub_add_left_eq_sub,← sub_smul,div_sub' e.ne_zero,
    sub_mul,one_mul,sub_sub_cancel,two_mul p]
  exact psmull (pdivl (a.mul a) e.low)
    (fun i j => pmull ((Price.zero.ktx hn) i) ((Price.zero.ktx hn) j))

lemma Pod.mass (H : Pod d x) (hx : x ∈ body6) (hd : 0 < life-d) :
    Price (2*(life-d)) (shadow x - Voice.massDiag x) := by
  have a : Price (life-d) (ran x)⁻¹ := neg_sub d life ▸ H.span.low.inv
  have b := a.high hd
  obtain ⟨e,_,p,h⟩ := R.worthy.tail
  have pe := (p ((ran x)⁻¹,sdir x)
    ⟨b,show High 0 (sdir x ⬝ᵥ sdir x - 1) by
      rw [←krad_sq,krad_dir H.pos,one_pow,sub_self]; exact .zero⟩).2

  have v := h _ (shrink_ext hx) (by rwa [shrink_radius])
  dsimp only [schwarz] at v
  rw [shadow,v,shrink_radius,shrink_dir,Voice.massDiag,div_eq_mul_inv,
    add_assoc,add_sub_right_comm,add_sub_right_comm]
  refine (schwarz_gap (exact_one R.worthy.mass).price a H.dir_price hd).add ?_
  exact ((psmull (pmull (a.pow 2) R.worthy.spin.price) (spinTerm_price H.dir_price)).mono
    (by norm_num)).add ((psmull (a.pow 3) pe).mono (by push_cast; rarith [hd]))

lemma leading (hx : x ∈ body6) (h : rc/3 ≤ ran x) :
    Price (-distant)
      ((ftn + (ran x ^ 2)⁻¹)⁻¹ • (metric x - fill x - Voice.massDiag x)) := by
  obtain ⟨d,H⟩ := pod_body (widen hx)
  have a := H.mass hx ((by tariff : 0 < limit).trans_le (H.away h))
  rw [← sub_add_sub_cancel (metric x - fill x) (shadow x),smul_add]
  have p := ExactPrice.mon life
  have q : ExactPrice (2*(life-d)) (ran x ^ 2)⁻¹ := by zprice [H.span]
  have u := (low_le p.low (mon_pos _).le (le_add_of_nonneg_right (inv_nonneg.mpr (sq_nonneg (ran x))))).inv
  have v := (low_le q.low (by positivity) (le_add_of_nonneg_left (mon_pos life).le)).inv
  exact ((u.smul (defect_cost hx)).mono (by tariff)).add ((v.smul a).mono (by tariff))

lemma Pod.weight (H : Pod d x) : Price (-(2*d)) ((srad x)^2)⁻¹ := by zprice [H.rad]

lemma far (hx : x ∈ body6) (h : rc/3 ≤ ran x) :
    Price bendFee
      (((srad x)^2)⁻¹ • (metric x - Voice.station x - Voice.bend x)) := by
  have p := body_hall (widen hx)
  rcases regions hx with ⟨d,H|H⟩
  · have g := H.away h
    have a := H.hoop.smear_price ((by tariff : 0 < limit).trans_le g) 0
    have b := H.close (shrink_ext hx)
    have e : KCanvas.bend x = Voice.bend x :=
      sub_eq_of_eq_add' (Transit.formula (hall_base p) H.rad.ne_zero)
    rw [smear,H.chi,ink,zoom_shrink,e,sub_sub] at a
    rw [sub_sub, ← sub_add_sub_cancel (metric x) (tint x ^ 2 • R.reading 0 (shrink x)),smul_add]
    exact ((H.weight.smul b).mono ((by tariff : bendFee ≤ -(2*life)+100*life).trans
      (by rarith [H.small]))).add (a.mono (le_min (by tariff)
        ((by tariff : bendFee ≤ -4*R.fee + limit).trans (by rarith [g]))))
  · have a := defect_cost hx
    have b := fill_gap p H.rad.ne_zero
    rw [defect,shadow,sub_sub_sub_comm] at a
    exact (H.weight.smul ((a.mono (by tariff : blue ≤ _)).sub_trans b)).mono
      ((by tariff : bendFee ≤ -(2*R.rim)+blue).trans (by rarith [H.outer]))

lemma core (hx : x ∈ body6) (h : ran x ≤ 2*rc) : ∃ d, Deep d x :=
  let ⟨_,H⟩ := pod_body (widen hx)
  ⟨_,H,(by tariff : R.rim < life-limit).trans_le (by rarith [H.compact h])⟩

lemma tide (hx : x ∈ body6) (h : ran x ≤ 2*rc) :
    Price (2.5*life)
      (((tint x)^2)⁻¹ • metric x - Voice.station x - ftn^2 • mist (x 0) (shrink x)) := by
  obtain ⟨_,H⟩ := core hx h
  have he := shrink_ext hx
  have a := H.hoop.active ⟨he,H.hoop.high⟩ ((H.compact h).trans (by tariff)) 0
  have e : ExactPrice 0 (tint x ^ 2) := by
    zprice [show ExactPrice 0 (tint x) from factor_high H.glow]
  have b := e.low.inv.smul (H.close he)
  rw [smul_sub,inv_smul_smul₀ e.ne_zero] at b
  rw [Hoop.afloat, zero_add,
    show ftn*shrink x 0 = x 0 from congrFun (zoom_shrink x) 0,sub_sub] at a
  rw [sub_sub,show (2.5:ℝ) = 5/2 by norm_num]
  exact ((b.mono (by tariff : 3*life-10*lumen ≤ _)).sub_trans a).mono (by tariff)

/-! ## Delivery -/

@[instance_reducible]
def voice : Voice where
  chart := loom
  radius := radius
  fill := fill
  fog := mist
  ray := ray

attribute [local instance] voice

lemma performance : Voice.Performance where
  yaw := yaw_blue
  lam := lam_blue
  spin := spin_blue
  rate := rate_blue
  closure := closed
  pull := place_reg
  push := send_reg
  pull_push _ := pull_push
  push_pull _ := push_pull
  radius_eq _ := radius_body
  injective := radius_inj
  near _ := near
  away _ := away
  wall _ := wall
  antipode x _ := antipode x
  deck x _ _ := deck x
  time _ := clock_wall
  place _ := place_wall
  jac _ := jac
  time_only _ _ _ _ := time_only
  pull_wide _ hx _ := pull_wide (widen hx)
  reg := reg
  screw_eq _ hx h _ := (core hx h).choose_spec.screw (shrink_ext hx)
  compact _ hx h := (core hx h).choose_spec.wide (shrink_ext hx)
  distant _ hx _ := hol hx
  tide _ := tide
  far _ := far
  fill_reg := (clear.regular.weaken (by tariff : pause ≤ distant)).mono (fun _ hx =>
    body_hall (widen hx))
  fill_gap _ hx := fill_gap (body_hall (widen hx)) (lo_pos.trans_le hx.1).ne'
  leading _ := leading

lemma okay [Seat] [Stamp] [SpanTheory] : Voice.OK where
  chart_and_metric := performance
  seat := seat
  foggy := foggy
  fog_lift := mist_lifts
  fog_screw := mist_cycle
  fog_hol := mist_hol
  ray_reg := ray_reg
  ray_repeat := ray_repeat
  ray_low := ray_low

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Bridge.Race.voice SmoothBranching.ADS.Screen.Bridge.Race.okay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Race
