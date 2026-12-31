module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary.Tape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary.Reflow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Extension of the response from the wall
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {a : Bobbin} {x : X}

open Screen.Pulse
variable [Cal.ZoomTheory] [GlyphTheory] [Channel.Theory]
open Capsule
variable [Capsule] [Hertz] [OK] [Capsule.Theory] [Pin]

open Drums (FrameTheory)
variable [FrameTheory]
variable {b : Peg} {p q : ℝ}

/-- Smooth cutoff in a small rim. -/
def cuff (χ : K) := K.smoothTransition (1 - ((depth χ) * mon (-(c 180 : ℝ)))^2)

def sash (x : X) := cuff (chi x)

theorem cuff_full {χ} (h : High (c 180) (depth χ)) : cuff χ = 1 := by
  apply K.smoothTransition.one_of_small
  rw [sub_sub_cancel]; zprice [h]

theorem cuff_on {χ} (h : cuff χ ≠ 0) : Price (c 180) (depth χ) := by
  have ht : ((depth χ) * mon (-(c 180 : ℝ)))^2 < 1 :=
    lt_of_not_ge fun e => h (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr e))
  have hp := Price.one.of_le (sq_nonneg _) ht.le
  zprice [hp]

theorem cuff_hol (χ : K) : Hol cuff (Channel.window χ (mon (c 180) + |depth χ|)) := by
  by_cases hp : Price (c 180) (depth χ)
  · let m := mon (-(c 180 : ℝ))
    refine (hol_smoothTransition (1-(depth χ*m)^2)).comp
      (.sub (.const _) (((Hol.const _).sub .id |>.mul (.const _)).pow 2)) ?_
    intro y hy
    have hd := mem_disc.mp (Channel.window_sub_disc ((Price.mon _).add hp.abs) hy)
    have he : High (c 180) (depth y - depth χ) := by
      rw [depth,depth,sub_sub_sub_cancel_left]; exact hd.sub_symm
    have hp' : Price (c 180) (depth y) := by zprice [hp,he]
    apply mem_disc.mpr
    rw [sub_sub_sub_cancel_left, sq_sub_sq, ← sub_mul]
    unfold m; zprice [he.sub_symm,hp,hp']
  · refine (Hol.const 0).congr ?_
    rintro y ⟨t,ht,rfl⟩
    symm
    by_contra hu
    have h := cuff_on hu
    rw [depth,sub_add_eq_sub_sub] at h
    change Price (c 180) (depth χ - _) at h
    apply hp
    zprice [h,mem_delta.mp ht]

theorem sash_crop : (leg σ).Crop 0 (fun _ => sash) := by
  refine from_cell (f:=fun _ _ => sash) (Strung.simple (fun _ χ _ => cuff χ) ?_ ?_)
    (fun _ _ _ _ _ => .smoothTransition _)
  · intro _ hv _ hr
    let ho := glyphOK hv hr
    exact Glyph.edge ho
      (.smoothTransition (.sub (.const _) (.pow
        (.mul (.sub (.const _) LiftsOn.id.fst) (.const _)) _)))
      (fun _ _ _ => .smoothTransition _)
      (fun _ _ hn _ => by_contra fun h => hn (ho.wide180.edge_of_price (cuff_on h)))
      (fun _ _ _ _ => (cuff_hol _).comp Hol.id.fst (fun _ hx => hx.1))
  · intro _ _ _ _ _ _ hχ _
    exact congrArg cuff (StrandTheory.chi_pack _ _ _ _ _ _ _ hχ)

theorem Spot.disk_depth (hx : Spot b x) (σ) : depth (chi (disk σ x)) = z x := by
  rw [depth,(hx.match_disk σ).chi]; rfl

theorem Spot.sash (hx : Spot b x) (σ) : sash (disk σ x) = 1 := by
  apply cuff_full; rw [hx.disk_depth]; exact hx.wallThin.mono (by zprice [])

theorem sash_on (h : sash x ≠ 0) : High (c 176) (chi x - K.pi/2) :=
  (cuff_on h).sub_symm.high (by zprice [])

theorem Garden.patch.sash_rim (hx : (leg σ).patch a x) (hs : sash x ≠ 0) :
    High (c 176) (kZ x) := by
  have h : High (c 176) (chi x - wallAngle) := sash_on hs
  zprice [h,hx.depth_val]

theorem Garden.patch.sash_vanish (hx : (leg σ).patch a x) (h : 0.001 ≤ kZ x) :
    sash x = 0 := by
  by_contra hs
  have e := (hx.sash_rim hs).abs_lt (b:=0.001) (by zprice [])
  rw [abs_of_pos (by norm_num : (0:K)<0.001)] at e
  exact (e.not_ge (h.trans (le_abs_self _)))

theorem depth_leg : (leg σ).Crop 0 (fun _ x => depth (chi x)) :=
  (Crop.const exactPrice_wallAngle.price).sub chi_crop

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

abbrev Grounded (p : ℝ) (f : Plant Peg A) := Garden.Seed fallow p f

abbrev Carried (σ : Bool) (p : ℝ) (f : Plant Bobbin A) := Garden.Seed (distant σ) p f

end

/-! ## Extension matching any finite order -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
include T

private theorem peel {f : Plant Peg A} (hf : Garden.Seed fallow p f) (σ) :
    ∃ g : Plant Peg A, Garden.Seed fallow (p-s 860) g ∧ ∀ {b x}, Spot b x →
      f b x = fasten σ (carry σ f) b x + z x • g b x := by
  have hh := hf.sub (hf.carry σ).fasten
  refine ⟨_,hh.dip.spool,fun {b x} hx => ?_⟩
  rw [← windup,windup_dip hh.toCrop hx]
  simp only [Pi.sub_apply,fasten_carry _ (hx.drawn High.zero) (hx.draw_z High.zero) σ,
    sub_self,sub_zero,add_sub_cancel]

private theorem extend {f : Plant Peg A} (hf : Grounded p f) (σ) (n : ℕ) :
    ∃ (h : Plant Bobbin A) (g : Plant Peg A),
      Carried σ (p - n * (s 860 : ℝ)) h ∧ Grounded (p - n * (s 860 : ℝ)) g ∧
        ∀ {b x}, Spot b x → fasten σ h b x - f b x = z x ^ n • g b x := by
  induction n generalizing f p with
  | zero =>
    rw [Nat.cast_zero,zero_mul,sub_zero]
    refine ⟨_,_,Garden.Seed.zero, hf.neg, fun hx => ?_⟩
    rw [pow_zero,one_smul,fasten,Pi.zero_apply,Pi.zero_apply,zero_sub]
  | succ n ih =>
    obtain ⟨f',hf',ef⟩ := peel hf σ
    obtain ⟨h,g,hh,hg,e⟩ := ih hf'
    rw [Nat.cast_succ,add_mul,one_mul]
    have hp : 0 ≤ (n : ℝ) * (s 860 : ℝ) := mul_nonneg (by positivity) (by zprice [])
    refine ⟨_,_,((hf.carry σ).mono (by zprice [hp])).add
      ((hh.smul depth_leg).mono (by zprice [])),hg.mono (by zprice []), fun {b x} hx => ?_⟩
    rw [fasten,hx.disk_depth,ef hx]
    change fasten σ (carry σ f) b x + z x • fasten σ h b x - _ = _
    rw [add_sub_add_left_eq_sub, ← smul_sub,e hx,smul_smul,pow_succ']

end

abbrev Sheet := Sq 4 K
def jacobian (σ : Bool) := Cal.Jac (disk σ)
def returnJac (σ : Bool) (x : X) := Cal.Jac (enter σ) (disk σ x)

theorem jacobian_tape (σ) : tape.Crop 0 (fun _ => jacobian σ) :=
  satin (Theory.jac_satin σ)

theorem returnJac_tape (σ) : tape.Crop 0 (fun _ => returnJac σ) :=
  satin (Theory.inv_satin σ)

/-- Write the matrix in core coordinates. -/
def unwrap (σ : Bool) (x : X) (m : Sheet) :=
  (returnJac σ x)ᵀ * m * returnJac σ x

theorem unwrap_crop {f : Plant Peg Sheet} (hf : Grounded p f) (σ) :
    Grounded p (fun b x => unwrap σ x (f b x)) :=
  ⟨(((returnJac_tape σ).transpose.mm hf.toCrop).mm (returnJac_tape σ)).mono (by simp),
    fun hx ho => by rw [unwrap,hf.off hx ho,mul_zero,zero_mul]⟩

/-- Symmetrization. -/
def both (m : Sheet) := (2:K)⁻¹ • (m + mᵀ)

theorem both_symm (m : Sheet) : (both m).IsSymm := by
  unfold Matrix.IsSymm both
  rw [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose,add_comm m]

theorem both_of {m : Sheet} (hm : m.IsSymm) : both m = m := by
  rw [both,hm, ← two_smul K m,inv_smul_smul₀ two_ne_zero]

theorem both_delta (m n : Sheet) (q : K) :
    both (m + q • n) = both m + q • both n := by
  rw [both,Matrix.transpose_add,Matrix.transpose_smul,add_add_add_comm,← smul_add,smul_add,
    smul_comm _ q]; rfl

theorem both_crop {Z : Type} {D : Garden Z} {f : Plant Z Sheet} (hf : D.Crop p f) :
    D.Crop p (fun b x => both (f b x)) :=
  ((Crop.const half_price).smul (hf.add hf.transpose)).mono (zero_add _).ge

theorem Spot.back_both (hx : Spot b x) {m : Sheet} (hm : m.IsSymm) (σ) :
    (jacobian σ x)ᵀ * both (unwrap σ x m) * jacobian σ x = m := by
  have e : returnJac σ x * jacobian σ x = 1 := (hx.match_disk σ).jac
  rw [both_of,unwrap, mul_assoc, mul_assoc, e, mul_one, ← mul_assoc, ← Matrix.transpose_mul,
    e,Matrix.transpose_one,one_mul]
  rw [Matrix.IsSymm,unwrap,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    hm,mul_assoc]

/-- A lift of a response, matching through order five. -/
structure Border (σ : Bool) (p : ℝ) (f : Plant Peg Sheet) (h : Plant Bobbin Sheet) : Prop where
  crop : (leg σ).Crop p h
  symm {a : Bobbin} {x : X} (hx : (leg σ).patch a x) : (h a x).IsSymm
  support {a : Bobbin} {x : X} (hx : (leg σ).patch a x) :
    h a x ≠ 0 → |off σ true a.dial a.angle x| ≤ 0.45 ∧ High (c 176) (kZ x)
  lift {b : Peg} {x : X} (hx : Spot b x) :
    ∃ e : X → Sheet, HolAt e x ∧ ∀ᶠ y in nhdsZ x,
      wrap σ (h b.zero) y - f b y = z y ^ 6 • e y

theorem border {f : Plant Peg Sheet} (hf : Grounded p f)
    (hs : ∀ {b x}, Spot b x → (f b x).IsSymm) (σ) :
    ∃ h, Border σ (p - 6 * (s 860 : ℝ)) f h := by
  obtain ⟨h,g,hh,hg,e⟩ := extend (unwrap_crop hf σ) σ 6
  norm_num only [Nat.cast_ofNat] at hh hg
  refine ⟨fun a x => both (sash x • h a x), ?_, fun _ => both_symm _, ?_, ?_⟩
  · exact both_crop ((sash_crop.smul hh.toCrop).mono (zero_add _).ge)
  · intro a x hx hn
    have hu : sash x • h a x ≠ 0 :=
      fun u => hn (by rw [u,both_of]; exact Matrix.isSymm_zero)
    refine ⟨le_of_not_gt (fun gt => hu ?_),
      hx.sash_rim (fun v => hu (by rw [v,zero_smul]))⟩
    rw [hh.off hx ((Out.of_gt (lt_trans (by norm_num) gt)).move hx.nick_shift),smul_zero]
  · intro b x hx
    let J := jacobian_tape σ
    refine ⟨_,((J.transpose.mm (both_crop hg.toCrop)).mm J).holAt hx,
      (patch_near (D:=tape) hx).mono fun y hy => ?_⟩
    change (jacobian σ y)ᵀ * both (sash (disk σ y) • fasten σ h b y) * jacobian σ y -
      f b y = _
    rw [hy.spot.sash,one_smul,sub_eq_iff_eq_add'.mp (e hy), both_delta,mul_add,add_mul,
      Matrix.mul_smul,Matrix.smul_mul,hy.spot.back_both (hs hy),add_sub_cancel_left]

end

/-!
# Phases on the tape
-/

section

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {a : Bobbin} {x : X}

open Screen.Pulse
variable [Cal.ZoomTheory] [GlyphTheory] [Channel.Theory]
open Capsule
variable [Capsule] [Hertz] [OK] [Capsule.Theory] [Pin]

open Drums (FrameTheory)
variable [FrameTheory]

variable [Drums.Theory]
variable {b : Peg} {p q : ℝ}

abbrev i4 := Fin 4
theorem dot_unit (w : X) (i) : w ⬝ᵥ unitX i = w i :=
  by simp [unitX]

theorem dif_jac {f : X → X} (hf : HolAt f x) (v) :
    difZ f x v = Cal.Jac f x *ᵥ v := by
  funext i; exact (hf.difZ_apply i v).symm.trans (dif_dot (hf.apply i) v)

theorem pdot {u v : X} (hu : Price p u) (hv : Price q v) : Price (p+q) (u ⬝ᵥ v) :=
  Price.sum (fun i _ => (hu i).mul (hv i))

theorem has_chi (hr : 0 < srad x) (v) :
    HasDifZ chi x v (KSph.factor (ksp x) * (dr x ⬝ᵥ v)) := by
  have hd : HasDifZ ksp x v (ksp v) :=
    HasDifZ.id.linear (show X →ₗ[K] KV 3 from ⟨⟨ksp,ksp_add⟩,ksp_smul⟩)
  have hs : HasDifZ srad x v (dr x ⬝ᵥ v) := by
    have hss : HasDifZ (fun t => ksp t ⬝ᵥ ksp t) x v
        (ksp v ⬝ᵥ ksp x + ksp x ⬝ᵥ ksp v) := hd.bilinear hd (dotProductBilin K K)
    refine (hss.sqrt (Silk.sq_radius _ ▸ pow_pos hr 2)).congr_value ?_
    change _ / (2 * srad x) = _
    rw [dotProduct_comm (ksp v),Silk.dr_dot]; field_simp; ring
  have he : chi = (fun t => (2:K)*K.arctan (srad t)) := by
    funext t; rw [chi,angle,mul_div_cancel_left₀ _ two_ne_zero,root_eq]
  rw [he]
  refine ((HasDifZ.const _).mul hs.arctan).congr_value ?_
  rw [KSph.factor,Silk.sq_radius]; ring

theorem disk_tape (σ) : tape.Crop 0 (fun _ => disk σ) :=
  satin (Theory.disk_satin σ)

namespace Spot

variable (hx : Spot b x)
include hx

theorem disk_jac (σ v) : HasDifZ (disk σ) x v (jacobian σ x *ᵥ v) :=
  let h := (disk_tape σ).holAt hx
  (h.hasDifZ v).congr_value (dif_jac h v)

theorem disk_chi (σ v) :
    KSph.factor (ksp (disk σ x)) * (dr (disk σ x) ⬝ᵥ (jacobian σ x *ᵥ v)) =
      dr x ⬝ᵥ v := by
  let hy := hx.leg σ
  have h := ((hx.disk_jac σ v).comp (chi_crop.holAt hy)).congr
    ((patch_near (D:=tape) hx).mono fun y hy => (hy.spot.match_disk σ).chi)
  exact (has_chi hy.pos _).difZ.symm.trans (h.uniq (Silk.hasDifZ_srad hx.around v))

theorem disk_time (σ v) : (jacobian σ x *ᵥ v) 0 = lam⁻¹ * v 0 := by
  apply ((hx.disk_jac σ v).apply 0).uniq
  have h := ((HasDifZ.id (x:=x) (v:=v)).apply 0).mul (.const lam⁻¹)
  rw [mul_zero,add_zero,mul_comm (v 0)] at h
  refine ((h.sub (.const (branch σ))).congr_value (sub_zero _)).congr ?_
  exact Eventually.of_forall fun y => by change _ = disk σ y 0; rw [disk,ktx_zero,t,div_eq_mul_inv]

theorem disk_radius (σ) : ExactPrice 0 (srad (disk σ x)) := by
  have h := (hx.leg σ).val_rad; rw [(hx.match_disk σ).chi] at h
  have e := hx.wallThin
  unfold z at e
  zprice [h,e]

theorem disk_slope (σ) {v} (hv : Price 0 v) :
    High 0 (slope σ b.zero (disk σ x) ⬝ᵥ (jacobian σ x *ᵥ v) -
      (lam⁻¹ * v 0 + KSph.sign σ * (inward x ⬝ᵥ v))) := by
  have hu := ((jacobian_tape σ).price hx).mulVec hv
  let y := disk σ x
  have he : Price 1000 (slope σ b.zero y - Passage.approx σ y) :=
    (hx.leg σ).iris.gradient (hx.leg σ).mem
  have hd := pdot he hu
  rw [sub_dotProduct,Passage.approx,sub_dotProduct,dot_dt,hx.disk_time,
    smul_dotProduct,smul_eq_mul] at hd
  refine (hd.high (by norm_num : (0:ℝ) < 1000+(0+0))).sub_trans ?_
  rw [sub_eq_add_neg (lam⁻¹ * v 0),add_sub_add_left_eq_sub,inward,neg_dotProduct]
  dsimp only [y]
  rw [div_mul_eq_mul_div,mul_assoc,hx.disk_chi]
  have hw := pdot (FrameTheory.velvet.dr.price hx.around) hv
  have hr := hx.disk_radius σ
  let m := mon (s 800) / srad (disk σ x)
  have hp : ExactPrice 0 (1-m) := by unfold m; zprice [hr]
  rw [show ∀ a d, -(a*d / (1-m)) - a * -d = -(a*d*m/(1-m)) from by
    intro a d; field_simp [hp.ne_zero]; ring]
  unfold m at *
  zprice [hp,sign_price σ,hw,hx.disk_radius σ]

end Spot

def phrase (σ : Bool) := fasten σ (tune σ)
def intervalPhase := phrase true - phrase false

theorem phrase_crop (σ) : tape.Crop (-J) (phrase σ) := tune_crop.fasten

theorem interval_crop : tape.Crop (-J) intervalPhase := (phrase_crop _).sub (phrase_crop _)

namespace Spot

variable (hx : Spot b x)
include hx

theorem freqExact : ExactPrice (-J) (freq b.recp) := freq_price hx.boll

theorem phrase_wall (he : z x = 0) (σ) :
    phrase σ b x = focal J b.recp x := by
  rw [phrase,fasten,(hx.leg σ).tune_wall (hx.disk_angle he σ),(hx.match_disk σ).aim]
  dsimp only [Peg.zero,Peg.atAngle]
  rw [Theory.off_wall hx.volume σ 0 hx.yard he]
  rfl

theorem interval_wall (he : z x = 0) : intervalPhase b x = 0 :=
  sub_eq_zero.mpr ((hx.phrase_wall he _).trans (hx.phrase_wall he _).symm)

theorem phrase_slope (σ) {v} (hv : Price 0 v) :
    High 0 ((freq b.recp)⁻¹ * difZ (phrase σ b) x v -
      (lam⁻¹ * v 0 + KSph.sign σ * (inward x ⬝ᵥ v))) := by
  refine High.sub_trans ?_ (hx.disk_slope σ hv)
  let hy := hx.leg σ
  let hd := tune_crop.holAt hy
  have e : difZ (phrase σ b) x v =
      ds (tune σ b.zero) (disk σ x) ⬝ᵥ (jacobian σ x *ᵥ v) :=
    ((hx.disk_jac σ v).comp hd).difZ.trans (dif_dot hd _)
  have h := pdot (drift_crop.ds.price hy) (((jacobian_tape σ).price hx).mulVec hv)
  rw [e,hy.ds_tune,add_dotProduct,smul_dotProduct,smul_eq_mul,
    show b.zero.recp = b.recp from rfl,mul_add,inv_mul_cancel_left₀ hx.freqExact.ne_zero,
    add_sub_cancel_left]
  exact (hx.freqExact.inv.price.mul h).high (by rw [row_rate]; zprice [Hertz.high])

theorem interval_slope {v} (hv : Price 0 v) :
    High 0 ((freq b.recp)⁻¹ * difZ (intervalPhase b) x v - 2 * (inward x ⬝ᵥ v)) := by
  have h := (hx.phrase_slope true hv).sub (hx.phrase_slope false hv)
  rw [sub_sub_sub_comm,← mul_sub,← HolAt.difZ_sub
    ((phrase_crop true).holAt hx) ((phrase_crop false).holAt hx),add_sub_add_left_eq_sub,
    ← sub_mul,show KSph.sign true - KSph.sign false = (2:K) by norm_num [KSph.sign]] at h
  exact h

theorem interval_normal : ExactPrice (-J) (dip intervalPhase b x) := by
  have h := hx.interval_slope (inward_tape.price hx)
  rw [inward_unit hx.around,mul_one] at h
  unfold dip
  zprice [hx.freqExact,h]

theorem interval_delta :
    High 0 ((freq b.recp)⁻¹ • ds (intervalPhase b) x - (2:K) • inward x) :=
  high_pi_iff.mpr fun i => by
    have h := hx.interval_slope (unit_price i)
    rw [dot_unit] at h
    exact h

theorem interval_gradient : Price (-J) (ds (intervalPhase b) x) := by
  have hp := ((show Price 0 (2:K) from .ofNat 2).smul (inward_tape.price hx))
  rw [add_zero] at hp
  have h := hx.freqExact.price.smul (hx.interval_delta.price.add hp)
  rwa [add_zero,sub_add_cancel,smul_inv_smul₀ hx.freqExact.ne_zero] at h

theorem calm : Capsule.Calm b.dial := OK.calm hx.volume

theorem sound : (kit b.dial).SoundAt x := hx.calm.sound hx.yard

end Spot

def baton : Plant Peg Sheet := fun b => (kit b.dial).u

theorem baton_crop : tape.Crop 0 baton := satin OK.u_slow

def weightN : Plant Peg K := fun b x => inward x ⬝ᵥ (baton b x *ᵥ inward x)

theorem weightN_crop : tape.Crop 0 weightN :=
  (inward_tape.dot (baton_crop.mulVec inward_tape)).mono (by simp)

theorem Spot.weight_wall (hx : Spot b x) (he : z x = 0) : weightN b x = 1 := by
  let u := kit b.dial
  have hg : u.g x *ᵥ inward x = inward x := by
    rw [(Drums.Theory.wall (hx.calm.wall hx.yard he)).g,inward,Matrix.mulVec_neg,
      hx.sound.loc.frame.blank_dr]
  have hi : baton b x *ᵥ inward x = inward x := by
    nth_rw 1 [← hg]
    rw [Matrix.mulVec_mulVec]
    change ((u.g x)⁻¹ * u.g x) *ᵥ _ = _
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx.sound.det),Matrix.one_mulVec]
  rw [weightN,hi,inward_unit hx.around]

theorem Spot.weight_exact (hx : Spot b x) : ExactPrice 0 (weightN b x) := by
  have h := weightN_crop.nearby hx (draw_disc hx.loc High.zero)
  rw [(hx.drawn High.zero).weight_wall (hx.draw_z High.zero)] at h
  zprice [h]

def gradGap : Plant Peg X := fun b => ds (intervalPhase b)

def sqGap : Plant Peg K := fun b x => gradGap b x ⬝ᵥ (baton b x *ᵥ gradGap b x)

theorem gradGap_crop : tape.Crop (-J) gradGap :=
  ⟨interval_crop.ds.rich, fun hx => hx.spot.interval_gradient⟩

theorem sqGap_crop : tape.Crop (-2 * J) sqGap :=
  (gradGap_crop.dot (baton_crop.mulVec gradGap_crop)).mono (by zprice [])

private theorem gram_high {m : Sheet} (hm : Price 0 m) {u v : X}
    (hv : Price 0 v) (he : High 0 (u-v)) :
    High 0 (u ⬝ᵥ (m *ᵥ u) - v ⬝ᵥ (m *ᵥ v)) := by
  have hu := he.price.add hv
  rw [sub_add_cancel] at hu
  refine High.sub_trans (b:=v ⬝ᵥ (m *ᵥ u)) ?_ ?_
  · rw [← sub_dotProduct]; zprice [he,hm,hu]
  · rw [← dotProduct_sub,← Matrix.mulVec_sub]; zprice [hv,hm,he]

theorem Spot.sq_exact (hx : Spot b x) : ExactPrice (-2 * J) (sqGap b x) := by
  have h := gram_high (baton_crop.price hx)
    (((show Price 0 (2:K) from .ofNat 2).smul (inward_tape.price hx)).mono (by simp))
    hx.interval_delta
  simp only [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at h
  change High 0 (_ * (_ * sqGap b x) - _ * (_ * weightN b x)) at h
  zprice [hx.weight_exact,hx.freqExact,h]

theorem sqGap_inv : tape.Crop (2 * J) (fun b x => (sqGap b x)⁻¹) :=
  (sqGap_crop.invert (fun hx => hx.sq_exact)).mono (by zprice [])

theorem weight_inv : tape.Crop 0 (fun b x => (weightN b x)⁻¹) :=
  (weightN_crop.invert (fun hx => hx.weight_exact)).mono (by simp)

end

/-!
# Cauchy source at the wall
-/

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {a : Bobbin} {x : X}

open Screen.Pulse
variable [Cal.ZoomTheory] [GlyphTheory] [Channel.Theory]
open Capsule
variable [Capsule] [Hertz] [OK] [Capsule.Theory] [Pin]

open Drums (FrameTheory)
variable [FrameTheory]

variable [Drums.Theory]
variable [Silk.Ward]
variable {b : Peg} {p q : ℝ}

theorem Garden.Crop.analytic {f : Plant Peg K} (hf : tape.Crop 0 f)
    (g : K → K)
    (gl : LiftsOn g {u | Price 0 u})
    (ga : Hol g {u | Price 0 u})
    (gp : ∀ u, Price 0 u → Price p (g u)) :
    tape.Crop p (fun b x => g (f b x)) :=
  Panel.crop {
    lifts hv _ := gl.comp (hf.slow.lifts hv) fun _ hw => hf.price ⟨hv,hw.1,hw.2⟩
    wide hv hb _ hr _ hx := ga.comp (hf.panel.wide hv hb hr hx)
      fun _ hy => hf.price ⟨hv,hb,hy.1⟩
    hol hv _ hb _ hx := ga.comp (hf.panel.hol hv hb hx)
      fun _ hy => hf.price ⟨hv,Recipe.disc_subset hb hy,hx⟩
    line hl _ hb _ hx := ga.arc (hf.panel.line hl hb hx)
      fun _ ht => hf.price ⟨hl.vol _ ht,hb,hx⟩
    twist hv hv' hφ _ hb _ hx := congrArg g (hf.panel.twist hv hv' hφ hb hx) }
    (fun hx => gp _ (hf.price hx))

theorem bump_tape : Grounded 0 (fun _ x => smallBump (offset x)) := by
  have h : tape.Crop 0 (fun _ x => (2:K)-16*(offset x)^2) := by
    simp only [sq]
    exact (Crop.const (.ofNat 2)).sub
      (((Crop.const (.ofNat 16)).mul (offset_tape.mul offset_tape)).mono (by simp))
  refine ⟨h.analytic _ (.smoothTransition .id)
    (fun _ hc d => hc.smoothTransition fun _ ht => Price.sub (d ht) (d (by simp)))
    (fun _ _ => .smoothTransition _), fun {b x} hx ho => ?_⟩
  apply K.smoothTransition.zero_of_nonpos
  have hq := sq_lt_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:K) < 0.4)]; exact Out.far ho : |(0.4:K)| < |offset x|)
  linarith only [hq]

theorem capsule_time_crop : tape.Crop 0 (fun _ => t) := by
  refine ((disk_tape true).node 0).congr fun _ => ?_
  rw [disk,ktx_zero,branch]; simp

def vane (b : Peg) (x : X) :=
  ksp (AxK.rot (Capsule.yaw * t x) (ktx 0 b.recp.v))

theorem vane_crop : tape.Crop 0 vane := by
  have hp := OK.yaw_price.mono (by norm_num : (0:ℝ) ≤ 100)
  have hr := ((Crop.const hp).mul capsule_time_crop).mono (by simp : (0:ℝ) ≤ _)
  have hc := hr.analytic _ (.cos .id)
    (fun _ hc d => hc.cos fun _ ht => Price.sub (d ht) (d (by simp))) (fun _ _ => .cos _)
  have hs := hr.analytic _ (.sin .id)
    (fun _ hc d => hc.sin fun _ ht => Price.sub (d ht) (d (by simp))) (fun _ _ => .sin _)
  have hv := tape_recipe.snd
  refine Crop.pi ?_
  intro i; fin_cases i
  · exact ((hc.mul (hv.node 0)).sub (hs.mul (hv.node 1))).mono (by simp)
  · exact ((hs.mul (hv.node 0)).add (hc.mul (hv.node 1))).mono (by simp)
  · exact hv.node 2

open Tint (wash)

def waferB (b : Peg) (x : X) : Sq 3 KC :=
  wash (smallBump (offset x) • Matrix.vecMulVec (vane b x) (vane b x))

theorem waferB_tape : Grounded 0 waferB := by
  constructor
  · refine Crop.matrix fun i j => ?_
    exact ((bump_tape.toCrop.mul ((vane_crop.node i).mul (vane_crop.node j))).wash).mono
      (by simp : (0:ℝ) ≤ _)
  · intro b x hx ho
    rw [waferB,bump_tape.off hx ho,zero_smul]
    apply Tint.ext <;> simp

theorem aim_crop : tape.Crop 0 (fun _ x => (aim x).1) :=
  (direction_crop (σ:=true)).fasten.congr fun hx => congrArg Subtype.val (hx.spot.match_disk true).aim

def peal (b : Peg) := focal J b.recp
def keyField (b : Peg) := key J b.recp

theorem peal_crop : tape.Crop (-J) peal :=
  let h := (Crop.const (Hertz.normal.price.mul pitch_free)).mul offset_tape
  ((((Crop.const (Price.mon _)).mul tape_recipe.fst.fst).mul h).addm
    ((Crop.const (Price.mon _)).mul (tape_recipe.fst.snd.dot aim_crop))).mono (by zprice [Hertz.high])

theorem Spot.key_hol (hx : Spot b x) : HolAt (keyField b) x :=
  .pair (.const _) ((wave_hol (peal_crop.holAt hx)).bilinear (waferB_tape.holAt hx)
    ((LinearMap.lsmul KC (Sq 3 KC)).restrictScalars₁₂ K K))

theorem framed : drum.Framed := by
  have h := Spoke.speed
  have hp : ExactPrice 0 drum.rate := by
    change ExactPrice _ ((1 + Dress.speed.d0) / lam)
    zprice [show Price _ Dress.speed.d0 from h.1,Hertz.normal]
  refine ⟨hp.ne_zero,hp.price,hp.inv.price.mono (by simp),?_⟩
  change Price _ (-(Dress.speed.Ω 2 + Capsule.yaw) / lam)
  zprice [show Price _ (Dress.speed.Ω 2) from h.2.1 2,OK.yaw_price,Hertz.normal]

open Silk (Stroke Letter Leaf word)

theorem letter_tape (a : Letter) : tape.Crop 0 (fun _ => a.dir drum) := by
  cases a with
  | time => exact velvet_tape framed.velvet.tick
  | angle i => exact (velvet_tape FrameTheory.velvet.tangent).node i

/-- One more differentiation of a field with controlled stripped wave. -/
theorem lower_note {φ : Plant Peg K} (hφ : tape.Crop (-J) φ) {v} (hv : tape.Crop 0 v)
    {f : Plant Peg KC} (hf : Grounded p (fun b x => (KC.wave (φ b x))⁻¹ * f b x)) :
    Grounded (p - 2 * J) (fun b x =>
      (KC.wave (φ b x))⁻¹ * difZ (f b) x (v b x)) := by
  constructor
  · have hi : Price 0 (KC.I * (twopi : KC)) := by
      simpa using Price.I.mul twopi_price.price.ofK
    let g := hf.toCrop
    refine ((((Crop.const hi).mul (hφ.along hv).ofK).mul g).addm (g.along hv)).congr
      (fun {b x} hx => ?_) |>.mono (by rw [tape_rate]; zprice [Hertz.high])
    let e y := KC.wave (φ b y)
    let u y := (e y)⁻¹ * f b y
    have eq : (fun y => e y * u y) = f b :=
      funext fun _ => mul_inv_cancel_left₀ (KC.wave_ne_zero _) _
    have d := (wave_hol (hφ.holAt hx)).difZ_mul (show HolAt u x from g.holAt hx) (v b x)
    rw [eq,wave_dif (hφ.holAt hx)] at d
    rw [d,mul_assoc (KC.wave _),← mul_add]
    exact (inv_mul_cancel_left₀ (KC.wave_ne_zero _) _).symm
  · intro b x hx ho
    have he : f b =ᶠ[nhdsZ x] 0 := (hf.off_near hx ho).mono
      fun _ hy => (mul_eq_zero.mp hy).resolve_left (inv_ne_zero (KC.wave_ne_zero _))
    rw [difZ_congr he,show (0 : X → KC) = (fun _ => 0) from rfl,difZ_const,mul_zero]

private theorem key_leaf (i : Leaf) :
    Grounded 0 (fun b x => (KC.wave (peal b x))⁻¹ * i.read 0 (keyField b x)) := by
  cases i with
  | hard i j =>
    have h : Grounded 0 (fun b x => waferB b x i j) :=
      ⟨waferB_tape.toCrop.at₂ i j, fun hx ho => by rw [waferB_tape.off hx ho]; rfl⟩
    exact h.congr fun _ => (inv_mul_cancel_left₀ (KC.wave_ne_zero _) _).symm
  | _ =>
    refine (Garden.Seed.zero (W:=fallow) (p:=0) (A:=KC)).congr fun _ => ?_
    exact (mul_zero _).symm

private theorem key_word (i : Leaf) (l : List Letter) :
    Grounded (-l.length * (2*J)) (fun b x => (KC.wave (peal b x))⁻¹ *
      word drum l (fun y => i.read 0 (keyField b y)) x) := by
  induction l with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,neg_zero,zero_mul]
    exact key_leaf i
  | cons a l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,neg_add_rev,add_mul,neg_one_mul,
      add_comm,← sub_eq_add_neg]
    exact lower_note peal_crop (letter_tape a) ih

def startKey (b : Peg) (x : X) : Paint KC :=
  tint (fun f => drum.initial 0 f x) (keyField b)

/-- Initial derivative input with its phase removed. -/
def hammer : Plant Peg (Paint KC) :=
  fun b x => (KC.wave (peal b x))⁻¹ • startKey b x

theorem hammer_tape : Grounded (-8*J) hammer := by
  obtain ⟨s,h,_⟩ := Silk.Ward.initial framed
  let m i b x := (KC.wave (peal b x))⁻¹ * (s.stroke i).eval drum 0 (keyField b) x
  have hm i : Grounded (-8*J) (m i) := by
    apply (key_word (s.stroke i).leaf (s.stroke i).letters).mono
    have hi : (s.stroke i).letters.length ≤ 4 :=
      (Nat.le_add_right _ _).trans (h.order i)
    have hi' : ((s.stroke i).letters.length : ℝ) ≤ 4 := by exact_mod_cast hi
    have hh := mul_le_mul_of_nonneg_right (neg_le_neg hi')
      (show 0 ≤ 2*J by zprice [Hertz.high])
    zprice [hh]
  have ht : Grounded (-8*J) (fun b x => ∑ i, m i b x • wash (s.coeff i x)) :=
    ⟨Crop.total (fun i => ((hm i).toCrop.csmul (velvet_tape
      (h.cheap i).toVelvet).wash).mono (by simp)),
      fun hx ho => Finset.sum_eq_zero fun i _ => by rw [(hm i).off hx ho,zero_smul]⟩
  refine ht.congr fun hx => ?_
  rw [hammer,startKey,h.expand_tint hx.spot.around hx.spot.key_hol,Finset.smul_sum]
  simp only [smul_smul,m]

theorem Spot.hammer_wall (hx : Spot b x) (he : z x = 0) (σ) :
    KC.wave (phrase σ b x) • hammer b x = startKey b x := by
  rw [hammer,hx.phrase_wall he]
  exact smul_inv_smul₀ (KC.wave_ne_zero _) _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary
