module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Horn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Extracting the second-order response

Match the *frozen* sheet to the reading at time-zero. First subtract
the pilot (also keeping the flat metric); then the discrepancy is
of second order in mass at bounded inner radii. After division by
mass squared it contributes an order-*one* tail for the inner expansion.
This splitting uses the same neck both to define the coefficient across
the full pilot end and to extend accuracy across the overlap.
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
open Cal KCanvas Ext.EE.Spot Neck Ext.G

/-! ## Naturality of the split -/

section
variable [Zoom] [ArcTheory] [ExpansionTheory] [NeckTheory]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {e : K} {f g : K → A}

lemma outer_small (hf : Both e f) (hg : Both e g)
    (L : A →ₗ[K] A) (r : Set.EqOn f (fun y => L (g y)) (belt e))
    {y : K} (h : 0 < y) (s : High 0 y) :
    outer e f y = L (outer e g y) := by
  have a := hf.end_outer
  have b := hg.end_outer.linear L
  have hy : y ∈ belt 0 := ⟨h,s,by rw [zero_div]; exact High.zero⟩
  rw [← a.synth_coeff hy]
  refine Eq.trans ?_ (b.synth_coeff hy)
  congr 1
  funext j z
  rcases le_or_gt 0 j with p | p
  · rw [hg.end_outer.coeff_linear,hf.coeff_outer p,hg.coeff_outer p,hf.coeff_congr r,hg.coeff_linear]
  · rw [coeff_neg_zero p, coeff_neg_zero p]

lemma outer_relate (hf : Both e f) (hg : Both e g) (pos : 0 < e)
    (L : A →ₗ[K] A) (r : Set.EqOn f (fun y => L (g y)) (belt e))
    {y : K} (h : 0 < y) (s : High 0 (e/y) → f y = L (g y)) :
    outer e f y = L (outer e g y) := by
  by_cases b : High 0 y
  · exact outer_small hf hg L r h b
  have a : High 0 (e/y) := by simpa using hf.gap.2.div (show Low 0 y from b)
  have t := outer_small (hf.reflect pos) (hg.reflect pos) L
    (fun _ hz => r (belt_reflect pos hz)) (div_pos pos h) a
  have d := s a
  rw [hf.split pos h,hg.split pos h,t,hf.coeff_congr r,hg.coeff_linear,map_sub,map_add] at d
  exact add_right_cancel (sub_left_inj.mp d)

end

namespace Shuttle
open scoped RealArith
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

variable {R : Shuttle} {d : ℝ} {x : KV 4}

/-! ## Time-zero section -/

def rest (x : KV 4) := ktx 0 (ksp x)
abbrev back (x : KV 4) := (srad x)⁻¹

lemma chord_zero (x : KV 4) : chord 0 (dir x) (back x) = rest x := by
  refine event rfl ?_
  simpa only [rest,ksp_ktx,chord] using! congrArg ksp (chord_self x)

lemma rest_rad (x) : srad (rest x) = srad x := by rw [srad,rest,ksp_ktx]; rfl

lemma rest_price (h : Price d (srad x)) : Price d (rest x) := .ktx .zero (price_srad_iff.mp h)

lemma back_price (e : ExactPrice (-d) (srad x)) : ExactPrice d (back x) :=
  by simpa using e.inv

lemma back_pos (hx : x ∈ extAF R.w) : 0 < back x := by
  obtain ⟨_,_,e⟩ := exists_cost R.wpos.le hx
  exact inv_pos.mpr ((srad_nonneg _).lt_of_ne e.ne_zero.symm)

lemma yard_limit (hx : x ∈ extAF R.w) (h : High 0 (R.step / back x)) : x ∈ R.yard := by
  obtain ⟨_,_,e⟩ := exists_cost R.wpos.le hx
  exact ⟨hx, ((ExactPrice.mon life).mul e).price.high (by
    rarith [h.lt (R.step_ex.div (back_price e)).low])⟩

lemma rest_limit (hx : x ∈ extAF R.w) (h : High 0 (R.step / back x)) :
    chord 0 (dir x) (back x) ∈ R.yard :=
  chord_zero x ▸ yard_same (yard_limit hx h) (rest_rad x)

/-! ## Extracted profile -/

variable (R)

abbrev mote (i) := R.error i (R.spring i)

def smoke (i n) (z : K) :=
  z • (ftn^2)⁻¹ • R.mote i (chord 0 n z)

def drift (i n) := Neck.outer R.step (R.smoke i n)

def wisp (i) (x : KV 4) := srad x • R.drift i (dir x) (back x)

def fog (i) := R.horn i + R.wisp i

lemma smoke_both (i n) : Both R.step (R.smoke i n) :=
  (Both.id R.gap).smul (((R.good_spring i).error_both _ _ _).const_smul _)

lemma drift_end (i n) : End (R.drift i n) :=
  (R.smoke_both i n).end_outer

variable {R} {z : K}

lemma inv_mass_price : Price (-(2*life)) ((ftn^2)⁻¹) := by zprice []

namespace Hoop
variable (H : R.Hoop d x)
include H

lemma foot_price (h : x 0 = 0) : Price (life-d) (ftn • x) := by
  have p := rest_price H.rad.price
  simpa [rest,← h] using! (Price.mon life).smul p

lemma mote_low (h : x 0 = 0) (hx : x ∈ extAF R.w) (hd : d ≤ 3*R.rim) (i) :
    Price (2*life-4*R.fee) (R.mote i x) := by
  rw [mote,error,sub_sub_sub_comm]
  refine (H.gap hd hx i).sub ((R.spring_near ?_ i (H.foot_price h)).mono ?_)
  all_goals rarith [R.size,hd]

lemma mote_high (h : x 0 = 0) (hx : x ∈ R.yard) (i) :
    Price (life-2*lumen) (R.mote i x) := by
  have e := err hx i
  rw [error,sub_sub_sub_comm] at e
  rw [mote,error,sub_sub_sub_comm]
  refine (e.mono (by fare)).sub_trans ?_
  rw [sub_sub_sub_cancel_right]
  exact R.frame_gap H.squish (by rw [Pi.smul_apply,h,smul_zero]; exact Price.zero) i

end Hoop

variable (R)

lemma smoke_low (i n) (hz : ExactPrice d z) (h : R.Hoop d (chord 0 n z))
    (hx : chord 0 n z ∈ extAF R.w) (hd : d ≤ 3*R.rim) :
    Price (-4*R.fee) (R.smoke i n z) :=
  (hz.price.smul (inv_mass_price.smul (h.mote_low rfl hx hd i))).mono (by rarith [h.nonneg])

lemma smoke_in (i n) : R.Inner (-4*R.fee) (R.smoke i n) :=
  fun b => R.smoke_low i n b.exact (b.hoop _ _) (chord_yard b.mem 0 n).1

lemma smoke_price (i n) : ∀ z ∈ belt R.step, Price (-3*lumen) (R.smoke i n z) :=
  sentry (R.smoke_both i n)
    (fun b d => (R.smoke_in i n b d).mono (by fare))
    (fun b d => (b.exact.price.smul (inv_mass_price.smul
      ((b.hoop ..).mote_high rfl (chord_yard b.mem 0 n) i))).mono (by rarith [R.size,d]))

variable {R}

lemma Hoop.split (H : R.Hoop d x) (i n) :
    Price (life-d-4*lumen) (R.smoke i n (back x) - R.drift i n (back x)) := by
  have e := R.step_ex.div (back_price H.rad)
  exact ((R.smoke_both i n).price_sub_outer (R.smoke_price i n)
    (inv_pos.mpr H.pos) (e.price.high (by rarith [H.small])) e.price).mono (by fare)

lemma drift_price (hx : x ∈ extAF R.w) (i) :
    Price (-4*R.fee) (R.drift i (dir x) (back x)) := by
  obtain ⟨d,lo,e⟩ := exists_cost R.wpos.le hx
  rcases lo.eq_or_lt with hd | hd
  · subst d
    have H : R.Hoop 0 x := ⟨le_rfl,by fare,e⟩
    have g : chord 0 (dir x) (back x) ∈ R.yard :=
      chord_zero x ▸ yard_same ⟨hx,H.high⟩ (rest_rad _)
    exact recover ((H.split i _).sub_symm.mono (by fare))
      (R.smoke_low i _ (back_price e) (H.same (by rw [chord_zero,rest_rad])) g.1 (by fare))
  · exact (R.smoke_both i _).price_outer (Inner.check (R.smoke_in i _)) _
      ⟨back_pos hx,(back_price e).price.high hd, by rw [zero_div]; exact High.zero⟩

lemma wisp_price (hx : x ∈ extAF R.w) (e : ExactPrice (-d) (srad x)) (i) :
    Price (-d + -4*R.fee) (R.wisp i x) :=
  e.price.smul (drift_price hx i)

variable (R)

lemma horn_rad (i x) :
    R.horn i x = srad x ^ 2 • R.horn i (floatV (dir x)) := by
  rw [← R.horn_scale]
  apply R.horn_space
  rw [ksp_smul, floatV,ksp_ktx,dir,srad_krad, KSph.krad_smul_toSph]

variable {R}

lemma fog_price (hx : x ∈ extAF R.w) (e : ExactPrice (-d) (srad x)) (i) :
    Price (-4*R.fee - 2*d) (R.fog i x) := by
  have n : 0 ≤ d := by
    obtain ⟨_,lo,a⟩ := exists_cost R.wpos.le hx
    rarith [a.price.le e.low,e.price.le a.low,lo]
  rw [fog,Pi.add_apply,R.horn_rad]
  exact ((e.price.pow 2).smul (R.horn_unit i _)).mono (by norm_num; fare) |>.add
    ((wisp_price hx e i).mono (by rarith [n]))

/-! ## Angle and symmetry -/

variable (R)

lemma wisp_relate {i j : Mark} {u : KV 4}
    (hx : x ∈ extAF R.w) (r : srad u = srad x)
    (L : KMat 4 4 →ₗ[K] KMat 4 4)
    (s : ∀ z, chord 0 (dir x) z ∈ R.yard →
      R.mote i (chord 0 (dir u) z) = L (R.mote j (chord 0 (dir x) z))) :
    R.wisp i u = L (R.wisp j x) := by
  have h (z) (hz : chord 0 (dir x) z ∈ R.yard) :
      R.smoke i (dir u) z = L (R.smoke j (dir x) z) := by
    rw [smoke,smoke,s z hz,map_smul,map_smul]
  rw [wisp,wisp,map_smul,r,show back u = back x from congrArg Inv.inv r]
  exact congrArg _ (outer_relate (R.smoke_both _ _) (R.smoke_both _ _) R.step_pos L
    (fun _ hz => h _ (chord_yard hz ..)) (back_pos hx)
    (fun ht => h _ (rest_limit hx ht)))

lemma mote_eq (i x) :
    R.mote i x = (R.reading i x - R.refPane i (ftn • x)) - (R.q.g x - keta 4) := rfl
lemma fog_cycle {z} (hz : IntK z) (hx : x ∈ extAF R.w) (i) :
    R.fog (i+R.cycle z) x = R.fog i x := by
  rw [fog,fog,Pi.add_apply,Pi.add_apply,R.horn_cycle hz]
  refine congrArg _ (R.wisp_relate hx rfl LinearMap.id (fun _ h => ?_))
  rw [LinearMap.id_apply,mote_eq,mote_eq,R.reading_cycle h hz,
    R.ref_cycle hz (by rw [squish_rad]; exact High.mono h.2 (by fare))]

lemma pilot_angle (hx : x ∈ extAF R.w) (z) :
    dye (rotM z) (R.q.g (rot z x)) = R.q.g x := by
  rw [dye,(R.worthy.toric x hx).axial, transpose_rotM, mul_assoc, mul_assoc,
    ← rotM_add, neg_add_cancel, rotM_zero, mul_one, ← mul_assoc,
    ← rotM_add, neg_add_cancel, rotM_zero, one_mul]

lemma mote_angle (hx : x ∈ R.yard) (i β) :
    R.mote (i+(0,β)) x = dye (rotM β) (R.mote i (rot β x)) := by
  have a := R.reading_aim hx i 0 β
  rw [mul_zero,aim,shiftT_zero] at a
  have e := R.ref_angle i β glow_zero
  rw [←rotM_mulVec,Matrix.mulVec_zero,(R.poise _).center,(R.poise _).center] at e
  rw [mote_eq,mote_eq,a,R.ref_angle i β (hoop hx).choose_spec.squish,
    dye_sub,dye_sub,dye_sub,R.pilot_angle hx.1,←e,
    ←rotM_mulVec,←rotM_mulVec,Matrix.mulVec_smul]

lemma dir_eq (h : srad x ≠ 0) : (dir x).val = (srad x)⁻¹ • ksp x := by
  refine (eq_inv_smul_iff₀ h).mpr ?_
  rw [dir,srad_krad,KSph.krad_smul_toSph]

lemma dye_add (z g h) : dye z (g+h) = dye z g + dye z h := map_add (dyeLinear z) g h

lemma fog_angle (hx : x ∈ extAF R.w) (i β) :
    R.fog (i+(0,β)) x = Tide.swirl β (R.fog i) x := by
  change _ = dye (rotM β) (R.fog i (rot β x))
  rw [fog,fog,Pi.add_apply,Pi.add_apply,dye_add,R.horn_angle]
  have s : srad x ≠ 0 := (inv_pos.mp (back_pos hx)).ne'
  have t : rot β x ∈ extAF R.w := by simpa only [extAF,Set.mem_ofPred_eq,srad_rot] using hx
  refine congrArg _ (R.wisp_relate t (srad_rot ..).symm (dyeLinear _) (fun z h => ?_))
  have c : chord 0 (dir (rot β x)) z = rot β (chord 0 (dir x) z) := by
    refine event rfl ?_
    rw [chord,ksp_ktx,dir_eq (by rwa [srad_rot]),srad_rot,ksp_rot,ksp_rot,
      chord,ksp_ktx,dir_eq s,Matrix.mulVec_smul,Matrix.mulVec_smul]
  rw [c] at h ⊢
  exact R.mote_angle (yard_same h (srad_rot ..).symm) _ _

lemma dye_mirror (g) : dye parityM g = parityM * g * parityM := by rw [dye_parity,mir]

lemma pilot_mirror (hx : x ∈ extAF R.w) : R.q.g (parity x) = dye parityM (R.q.g x) := by
  rw [dye_mirror]
  exact R.worthy.even x hx

lemma mote_mirror (hx : x ∈ R.yard) (i) :
    R.mote i (parity x) = dye parityM (R.mote i x) := by
  have e := R.ref_mirror i glow_zero
  rw [←parityM_mulVec,Matrix.mulVec_zero,(R.poise _).center] at e
  rw [mote_eq,mote_eq,reading_mirror hx,R.pilot_mirror hx.1,
    dye_sub,dye_sub,dye_sub,←e,← R.ref_mirror i (hoop hx).choose_spec.squish,
    ←parityM_mulVec,←parityM_mulVec,Matrix.mulVec_smul]

lemma fog_even (hx : x ∈ extAF R.w) (i) : EvenAt (R.fog i) x := by
  have s : srad x ≠ 0 := (inv_pos.mp (back_pos hx)).ne'
  have m : R.horn i (parity x) = dye parityM (R.horn i x) := by
    rw [dye_mirror]
    exact (R.poise i).even _
  rw [EvenAt,fog,Pi.add_apply,Pi.add_apply,←dye_mirror,dye_add,m]
  refine congrArg _ (R.wisp_relate hx (srad_parity _) (dyeLinear _) (fun z h => ?_))
  have c : chord 0 (dir (parity x)) z = parity (chord 0 (dir x) z) := by
    refine event rfl ?_
    rw [chord,ksp_ktx,dir_eq (by rwa [srad_parity]),srad_parity]
    simp only [parity,ksp_ktx,chord,dir_eq s,smul_neg]
  rw [c]
  exact R.mote_mirror h i

lemma mote_symm (hx : x ∈ R.yard) (i) : (R.mote i x).IsSymm :=
  let h := (hoop hx).choose_spec
  (h.symmetric hx.1 i |>.sub (((R.good_spring i).air (glow_lt h.squish)).metric.isSymm)).sub
    ((R.facts.metric hx.1).isSymm.sub ((R.poise i).center ▸ (R.poise i).air.metric.isSymm))

lemma fog_symm (hx : x ∈ extAF R.w) (i) : (R.fog i x).IsSymm :=
  ((R.poise i).symm x).add
    (R.wisp_relate hx rfl (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
      (fun _ h => (R.mote_symm h i).symm)).symm

lemma wisp_space (i) {x y} (h : ksp x = ksp y) : R.wisp i x = R.wisp i y := by
  simp only [wisp,back,srad,dir,h]

lemma fog_space (i) {x y} (h : ksp x = ksp y) : R.fog i x = R.fog i y :=
  congrArg₂ (· + ·) (R.horn_space i h) (R.wisp_space i h)

/-! ## Joint regularity -/

lemma mote_lifts : LiftsOn (Function.uncurry R.mote) (Set.univ ×ˢ R.yard) :=
  (R.reading_joint.sub (R.ref_joint.liftsOn.comp
    (LiftsOn.id.fst.pair ((LiftsOn.const _).smul LiftsOn.id.snd))
    (fun _ h => ⟨h.1,(hoop h.2).choose_spec.squish⟩))).sub
    ((R.facts.reg.lifts.comp LiftsOn.id.snd (fun _ h => h.2.1)).sub (.const _))

lemma compose_mote {A B} [Reps A B] {S : Set A} {f : Mark → Field4} {V : Set (KV 4)}
    (h : LiftsOn (Function.uncurry f) (Set.univ ×ˢ V))
    {i : A → Mark} {x : A → KV 4} (hi : LiftsOn i S) (hx : LiftsOn x S)
    (m : Set.MapsTo x S V) : LiftsOn (fun u => f (i u) (x u)) S :=
  h.comp (hi.pair hx) (fun _ hu => ⟨Set.mem_univ _,m hu⟩)
lemma smoke_lifts {A B : Type} [Reps A B] {S : Set A} {i : A → Mark}
    {n : A → KS2} {z : A → K}
    (hi : LiftsOn i S) (hn : LiftsOn (fun u => (n u).1) S)
    (hz : LiftsOn z S) (pos : ∀ u ∈ S, 0 < z u)
    (m : ∀ u ∈ S, chord 0 (n u) (z u) ∈ R.yard) :
    LiftsOn (fun u => R.smoke (i u) (n u) (z u)) S :=
  by
    apply hz.smul
    apply (LiftsOn.const _).smul
    have c : LiftsOn (fun u => chord 0 (n u) (z u)) S :=
      lifts_ktx (.const _) ((hz.inv (fun _ h => (pos _ h).ne')).smul hn)
    exact compose_mote R.mote_lifts hi c (fun _ => m _)

lemma wisp_lifts : LiftsOn (Function.uncurry R.wisp) (Set.univ ×ˢ extAF R.w) := by
  let U := (Set.univ : Set Mark) ×ˢ extAF R.w
  have r : LiftsOn (fun u => srad u.2) U :=
    model_srad.lifts.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _)
  have p : ∀ u ∈ U, srad u.2 ≠ 0 := fun _ h => (inv_pos.mp (back_pos h.2)).ne'
  have n : LiftsOn (fun u => (dir u.2).val) U :=
    ((r.inv p).smul (LiftsOn.pi fun _ => LiftsOn.id.snd.apply _)).congr
      (fun _ h => (dir_eq (p _ h)).symm)
  refine r.smul (lifts_outer (.const _) (fun _ _ => R.smoke_both _ _) ?_
    (fun _ _ => R.step_pos) ⟨_,fun _ _ => R.smoke_price _ _⟩
    (r.inv p) (fun _ h => back_pos h.2) ?_)
  · exact R.smoke_lifts LiftsOn.id.fst.fst (n.comp LiftsOn.id.fst (fun _ h => h.1))
      LiftsOn.id.snd (fun _ h => h.2.1) (fun _ h => chord_yard h.2 ..)
  · exact R.smoke_lifts LiftsOn.id.fst (n.mono (fun _ h => h.1))
      ((r.inv p).mono (fun _ h => h.1)) (fun _ h => back_pos h.1.2)
      (fun _ h => rest_limit h.1.2 h.2)

lemma fog_lifts : LiftsOn (Function.uncurry R.fog) (Set.univ ×ˢ extAF R.w) :=
  (R.horn_lifts.mono (Set.subset_univ _)).add R.wisp_lifts

variable {R}

lemma arc_uncurry {f : Mark → Field4} {U}
    (h : Hol (Function.uncurry f) U) {j : K → Mark} {y : K → KV 4}
    (a : Arc (fun t => (j t,y t))) (m : Set.MapsTo (fun t => (j t,y t)) delta U) :
    Arc (fun t => f (j t) (y t)) := h a m

lemma mote_arc (hx : x ∈ R.yard) (i)
    {j : K → Mark} (aj : Arc j) (mj : Set.MapsTo j delta (disc (2*R.k) i))
    {y} (ay : Arc y) (my : Set.MapsTo y delta (discAF R.w x)) :
    Arc (fun t => R.mote (j t) (y t)) := by
  obtain ⟨_,h⟩ := hoop hx
  have a := R.reading_motion hx h i aj mj ay
    (my.mono_right (h.af_box R.wpos.le))
  have b : Arc (fun t => R.refPane (j t) (ftn • y t)) := by
    refine arc_uncurry (R.ref_joint.hol (i,ftn • x) ⟨Set.mem_univ _,h.squish⟩)
      (aj.pair ((Arc.const ftn).smul ay))
      (fun _ ht => mem_kBall_prod.mpr ⟨mj ht,?_⟩)
    rw [discAF_eq h.rad] at my
    change High _ (ftn • y _ - ftn • x)
    rw [← smul_sub]
    exact ((Price.mon life).smul_high (mem_disc.mp (my ht))).mono (by rarith [h.small,R.size])
  exact (a.sub b).sub ((R.pilot_hol hx.1 ay my).sub (.const _))

lemma dir_move {y} (e : ExactPrice (-d) (srad x)) (hy : y ∈ disc (R.w - d) x) :
    ExactPrice (-d) (srad y) ∧ High R.w ((dir y).1 - (dir x).1) := by
  have s : High (R.w-d) (ksp y - ksp x) := High.ksp hy
  have r := srad_space s
  have z := exact_move e (r.mono (by fare))
  refine ⟨z,?_⟩
  have a := (back_price z).price.smul_high
    (s.sub ((r.smul_price (show Price 0 (dir x).val from KSph.price_zero _)).mono (by rarith)))
  have b : srad x • (dir x).1 = ksp x := by rw [dir,srad_krad,KSph.krad_smul_toSph]
  rw [sub_smul,b,sub_sub_sub_cancel_right,smul_sub,back,
    inv_smul_smul₀ z.ne_zero,← dir_eq z.ne_zero] at a
  exact a.mono (by rarith)

lemma wisp_arc (hx : x ∈ extAF R.w) (i)
    {j : K → Mark} (aj : Arc j) (mj : Set.MapsTo j delta (disc (2*R.k) i))
    {y} (ay : Arc y) (my : Set.MapsTo y delta (discAF R.w x)) :
    Arc (fun t => R.wisp (j t) (y t)) := by
  obtain ⟨d,_,e⟩ := exists_cost R.wpos.le hx
  rw [discAF_eq e] at my
  have r := hol_srad e.low ay (my.mono_right (disc_anti (by fare)))
  have p (t) (ht : t ∈ delta) := (dir_move e (my ht)).1
  have q := p 0 zero_mem_delta
  have rb : Arc (fun t => back (y t)) := r.inv (fun _ h => (p _ h).price) q.low
  have n : Arc (fun t => (dir (y t)).1) :=
    (rb.smul ay.ksp).congr (fun _ h => (dir_eq (p _ h).ne_zero).symm)
  refine r.smul (arc_outer (fun _ _ => R.smoke_both _ _) ?_ R.step_pos rb
    (inv_pos.mpr ((srad_nonneg _).lt_of_ne q.ne_zero.symm))
    (fun _ h => ((back_price (p _ h)).price.div (back_price q).low).mono (by rarith)) ?_)
  · intro z hz
    obtain ⟨_,b⟩ := bead hz
    refine (Arc.const z).smul ((Arc.const _).smul
      (mote_arc (chord_yard hz 0 (dir x)) i aj mj
        ((Arc.const 0).ktx ((Arc.const z⁻¹).smul n)) (fun _ ht => ?_)))
    rw [discAF_eq (b.hoop ..).rad,mem_disc,chord,chord,← ktx_sub,sub_self,←smul_sub]
    exact .ktx .zero ((b.exact.inv.price.smul_high (dir_move e (my ht)).2).mono (by rarith))
  · intro h
    have a := h.lt (R.step_ex.div (back_price q)).low
    have v := yard_limit hx ((R.step_ex.div (back_price e)).price.high a)
    refine rb.smul ((Arc.const _).smul (mote_arc (yard_same v (rest_rad _)) i aj mj ?_ ?_))
    · simpa only [chord_zero] using! (Arc.const 0).ktx ay.ksp
    · intro t ht
      dsimp only
      rw [discAF_eq ((rest_rad x).symm ▸ e),mem_disc,chord_zero,
        rest,rest,← ktx_sub,sub_self]
      exact .ktx .zero (High.ksp (my ht))

lemma fog_arc (hx : x ∈ extAF R.w) (i)
    {j : K → Mark} (aj : Arc j) (mj : Set.MapsTo j delta (disc (2*R.k) i))
    {y} (ay : Arc y) (my : Set.MapsTo y delta (discAF R.w x)) :
    Arc (fun t => R.fog (j t) (y t)) :=
  (arc_uncurry (R.horn_hol i) (aj.pair ay) (fun _ h => ⟨mj h,Set.mem_univ _⟩)).add
    (wisp_arc hx i aj mj ay my)

lemma fog_hol (hx : x ∈ extAF R.w) (i) :
    Hol (fun j => R.fog j x) (disc (2*R.k) i) :=
  fun _ a m => fog_arc hx i a m (.const _) (fun _ _ => by change High _ _; rw [sub_self,smul_zero]; exact High.zero)

variable (R)

lemma fog_reg (i) : RegAF R.w (R.fog i) where
  lifts := compose_mote R.fog_lifts (.const i) .id (fun _ h => h)
  hol _ hx _ a m := fog_arc hx i (.const _) (fun _ _ => mem_disc_self) a m

lemma wisp_reg (i) : RegAF R.w (R.wisp i) where
  lifts := compose_mote R.wisp_lifts (.const i) .id (fun _ h => h)
  hol _ hx _ a m := wisp_arc hx i (.const _) (fun _ _ => mem_disc_self) a m

/-! ## Profiles -/

lemma chord_dir {z : K} (h : 0 < z) (n) : dir (chord 0 n z) = n := by
  apply Subtype.ext
  have p := chord_rad h 0 n
  have a := (inv_pos.mpr h).ne'
  rw [dir_eq (p.symm ▸ a),p,chord,ksp_ktx,inv_smul_smul₀ a]

lemma wisp_ray (i n) : End (Ear.ray 1 1 (R.wisp i) n) := by
  refine (R.drift_end i n).congr (fun z h => ?_)
  rw [Ear.ray,zpow_neg,zpow_one,one_div, ← chord,wisp,back,chord_rad h.1,chord_dir h.1,
    inv_smul_smul₀ (inv_pos.mpr h.1).ne',inv_inv]

lemma fog_ray (i n) : End (Ear.ray 1 2 (R.fog i) n) := by
  refine ((Both.const Gap.zero (R.horn i (floatV n))).add
    ((Both.id Gap.zero).smul (R.wisp_ray i n))).congr (fun z h => ?_)
  have p : (z⁻¹)^2 ≠ 0 := pow_ne_zero _ (inv_pos.mpr h.1).ne'
  dsimp only
  rw [Ear.ray,Ear.ray,zpow_neg,zpow_neg,zpow_one,zpow_ofNat,one_div,
    fog,Pi.add_apply,←chord,R.horn_rad _ (chord _ _ _),chord_rad h.1,chord_dir h.1,
    smul_add,inv_smul_smul₀ p,smul_smul, ← inv_pow,inv_inv,sq]

lemma wisp_ear (i) : Ear R.w R.w 1 1 (R.wisp i) where
  reg := R.wisp_reg i
  sta _ _ _ := R.wisp_space i (by rw [shiftT,ksp_ktx])
  bounded := by
    refine ⟨-4*R.fee,fun _ hx _ e n hn v _ => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hn
    rw [iterZ_zero]
    exact (wisp_price hx e i).mono (by push_cast; rarith)
  neck := R.wisp_ray i
  wide _ hx _ := (R.wisp_reg i).hol _ hx

lemma fog_bound {p} (hp : p ≤ -4*R.fee) (i) : BoundAF R.w 0 (-2) p (R.fog i) := by
  intro _ hx _ e _ hn _ _
  obtain rfl := Nat.eq_zero_of_le_zero hn
  rw [iterZ_zero]
  exact (fog_price hx e i).mono (by push_cast; rarith [hp])

lemma fog_ear (i) : Ear R.w R.w 1 2 (R.fog i) where
  reg := R.fog_reg i
  sta _ _ _ := R.fog_space i (by rw [shiftT,ksp_ktx])
  bounded := ⟨_,by push_cast; exact R.fog_bound le_rfl i⟩
  neck := R.fog_ray i
  wide _ hx _ := (R.fog_reg i).hol _ hx

/-! ## Fit in active time -/

variable {R}

lemma Hoop.fixed (H : R.Hoop d x) (h : x 0 = 0) (hd : d ≤ lumen) (i) :
    Price (3*life-10*lumen)
      (R.reading i x - R.q.g x - ftn^2 • R.fog i x) := by
  have a := H.rad.price.smul (H.split i (dir x))
  rw [smul_sub,smoke,chord_zero,show rest x = x by rw [rest,←h,ktx_ksp],
    back, smul_inv_smul₀ H.rad.ne_zero, ← wisp] at a
  have b := ((Price.mon life).pow 2).smul a
  rw [smul_sub,smul_inv_smul₀ (pow_ne_zero _ (mon_pos _).ne'),
    mote_eq,sub_sub_sub_comm] at b
  have c := R.horn_approx (by rarith [R.size,hd]) i (H.foot_price h)
  rw [R.horn_scale] at c
  rw [fog,Pi.add_apply,smul_add,←sub_sub]
  rw [sub_right_comm _ _ (ftn^2 • R.wisp i x)] at b ⊢
  exact (b.mono (by push_cast; rarith [R.size,hd])).sub_trans (c.mono (by rarith [R.size,hd]))

namespace Hoop
variable (H : R.Hoop d x)
include H

def afloat (i : Mark) (t : K) := i + (ftn*t,(0:K))

/-- Moving macro mark. -/
lemma active (hx : x ∈ R.yard) (hd : d ≤ lumen) (i) :
    Price (3*life-10*lumen)
      (R.reading i x - R.q.g x - ftn^2 • R.fog (afloat i (x 0)) x) := by
  have h := (H.same (rest_rad x)).fixed rfl hd (afloat i (x 0))
  have m := yard_same hx (rest_rad x)
  have s : shiftT (x 0) (rest x) = x := by
    rw [shiftT, show rest x 0 = 0 from rfl,zero_add,rest,ksp_ktx,ktx_ksp]
  rwa [afloat,R.reading_aim m, aim,rot_zero,rotM_zero,dye,
    ← (R.worthy.toric _ m.1).time (x 0),
    ← (R.fog_ear _).sta _ m.1 (x 0),
    s,Matrix.transpose_one,one_mul,mul_one] at h

/-- Fixed macro mark on a short time slab. -/
lemma fit (hx : x ∈ R.yard) (hd : d ≤ lumen) (t : Price (-lumen) (x 0)) (i) :
    Price (3*life-10*lumen)
      (R.reading i x - R.q.g x - ftn^2 • R.fog i x) := by
  have m : Price (life-lumen) (afloat i (x 0) - i) := by
    rw [afloat,add_sub_cancel_left]
    exact ⟨(Price.mon life).mul t,.zero⟩
  have a := (fog_hol hx.1 i).price_sub_disc (fun j _ => fog_price hx.1 H.rad j)
    (m.high (by fare)) mem_disc_self m
  refine (H.active hx hd i).sub_trans ?_
  rw [←smul_sub]
  exact (((Price.mon life).pow 2).smul a).mono (by push_cast; rarith [R.size,hd])
end Hoop

end Shuttle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
