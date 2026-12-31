module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Race.Race
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Body chart

Here we build the actual chart of the weave.
The far-region chart is determined by the fill frame. Very close
to the body we change the tilt and radius.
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

variable {x y : KV 4} {χ : K} {d : ℝ}

/-! ## Radii -/

open Radius (bend unbend)

def radius (χ : K) := diskR (bend χ)
def expR (r : K) := 2 * K.arctan r
def chi (y : KV 4) := unbend (coreChi y)

lemma rho_eq (z : K) : Radius.rho z = 2 * radius z := rfl
lemma exp_mono : StrictMono expR := fun _ _ h => mul_lt_mul_of_pos_left (K.arctan_strictMono h) zero_lt_two

lemma core_chi (y : KV 4) : coreChi y = bend (chi y) := (Radius.bend_unbend _).symm
lemma radius_chi (y : KV 4) : radius (chi y) = srad y := by
  rw [radius, ←core_chi, coreChi,diskR,mul_div_cancel_left₀ _ two_ne_zero,K.tan_arctan]

structure Lane (χ : K) : Prop where
  pos : 0 < χ
  lt : χ < 3 * K.pi / 4

lemma high_lt {p : ℝ} {x y : K} (a : High p x) (b : Low p y) (hy : 0 ≤ y) : x < y :=
  (le_abs_self x).trans_lt ((a.abs_lt b).trans_le (abs_of_nonneg hy).le)

lemma low_le {p : ℝ} {x y : K} (a : Low p x) (h : 0 ≤ x) (e : x ≤ y) : Low p y :=
  fun g => not_lt_of_ge e (high_lt g a h)

lemma high_four {x} (h : High 0 x) : x < K.pi / 4 :=
  high_lt h (by zprice []) (by have := K.pi_pos; positivity)

lemma bend_of_low (h : Low 0 χ) : bend χ = χ := by
  rw [Radius.bend, Radius.low_shift (fun e => h (e.high (by price []))),add_zero]

lemma pi_four : 0 < K.pi / 4 := by have := K.pi_pos; positivity

lemma small_lane {χ} (h : χ-K.pi/2 < K.pi/4) : χ < 3*K.pi/4 := by linear_combination h

namespace Lane
variable (h : Lane χ)
include h

lemma bend_pos : 0 < bend χ := Radius.pos h.pos

lemma bend_lt : bend χ < 3*K.pi/4 := (Radius.mono h.lt).trans_eq (bend_of_low (by zprice []))

lemma half : 0 < bend χ/2 ∧ bend χ/2 < K.pi/2 := by
  refine ⟨half_pos h.bend_pos, div_lt_div_of_pos_right ?_ zero_lt_two⟩
  linear_combination h.bend_lt + pi_four

lemma exp_radius : expR (radius χ) = bend χ := by
  unfold expR radius diskR
  rw [K.arctan_tan,mul_div_cancel₀ _ two_ne_zero]
  rw [abs_of_pos h.half.1]
  exact h.half.2

lemma radius_pos : 0 < radius χ :=
  exp_mono.lt_iff_lt.mp (by rw [h.exp_radius,expR,K.arctan_zero,mul_zero]; exact h.bend_pos)

lemma den : Low 0 (K.cos (bend χ / 2)) := by
  rw [← K.sin_pi_div_two_sub]
  rintro ⟨p,hp,h'⟩
  have b := h.half
  have e := Price.of_sin (by
    rw [abs_of_pos (sub_pos.mpr b.2)]
    exact sub_le_self _ b.1.le) h'
  have c : K.pi/8 ≤ K.pi/2 - bend χ/2 := by
    linear_combination h.bend_lt.le / 2
  exact not_lt_of_ge c (high_lt (e.high hp) (by zprice []) (by have := K.pi_pos; positivity))

lemma radius_price (p : Price d χ) : Price d (radius χ) :=
  pdivl ((pdivl (Radius.bend_price p) two.low).of_abs_le (K.abs_sin_le_abs _)) h.den

lemma radius_exact (p : ExactPrice d χ) : ExactPrice d (radius χ) := by
  refine ⟨h.radius_price p.price,?_⟩
  rintro ⟨a,ha,b⟩
  have b' : Price a (expR (radius χ)) :=
    pmulr two.price (b.of_abs_le (K.abs_arctan_le_abs _))
  rw [h.exp_radius] at b'
  exact ha.not_ge (b'.le (Radius.bend_exact p).low)

end Lane

/-! ### Endpoints -/

lemma high_hi : High fine (hi - K.pi/2) := by
  rw [hi,add_sub_cancel_left]
  exact (Price.mon _).high (by price [])

lemma hi_price : ExactPrice 0 hi := exact_move (by zprice []) (high_hi.mono (by tariff))

lemma bend_hi : bend hi = hi := bend_of_low hi_price.low

lemma hi_ge : K.pi/2 ≤ hi := le_add_of_nonneg_right (mon_pos _).le

lemma hi_lt : hi < 3*K.pi/4 := by
  exact small_lane (high_four (high_hi.mono (by tariff)))

abbrev hem := 3 + 6 * mon R.w

lemma hem_high : High 0 (hem - 3) := by
  rw [hem,add_sub_cancel_left]
  exact (pmulr (Price.ofNat _) (Price.mon _)).high R.wpos

lemma hem_price : ExactPrice 0 hem := exact_move (by zprice []) hem_high

lemma hem_lo : 3 ≤ hem := le_add_of_nonneg_right (mul_nonneg (by norm_num) (mon_pos _).le)

lemma hem_hi : hem ≤ 4 := by
  linarith only [high_lt hem_high ExactPrice.one.low zero_le_one]

lemma lo_price : ExactPrice life (lo 6) := by
  change ExactPrice life (ftn*hem)
  simpa only [add_zero] using (ExactPrice.mon life).mul hem_price

lemma lo_pos : 0 < lo 6 := mul_pos (mon_pos _) ((by norm_num : (0:K)<3).trans_le hem_lo)

lemma bend_lo : bend (lo 6) = expR (Launch.edge 6) := by
  apply Radius.near
  rw [show lo 6 = ftn*hem from rfl,mul_div_cancel_left₀ _ (mon_pos _).ne']
  exact abs_le.mpr ⟨(by norm_num : (-5:K) ≤ 3).trans hem_lo,hem_hi.trans (by norm_num)⟩

lemma core_iff : y ∈ coreWide ↔ chi y ∈ Set.Icc (lo 6) hi := by
  rw [Set.mem_Icc, ← Radius.mono.le_iff_le, ← Radius.mono.le_iff_le (a := chi y),
    bend_lo,bend_hi,←core_chi]
  exact and_congr exp_mono.le_iff_le.symm Iff.rfl

lemma body_hall (hx : x ∈ bodyWide) : x ∈ hall pause := by
  rcases le_or_gt (srad x) (K.pi/2) with h|h
  · exact Or.inl h
  refine Or.inr ((high_hi.of_abs_le ?_).mono (by tariff))
  rw [abs_of_pos (sub_pos.mpr h)]
  exact (sub_le_sub_right hx.2 _).trans (le_abs_self _)

lemma widen (hx : x ∈ body6) : x ∈ bodyWide := ⟨hx.1,hx.2.trans hi_ge⟩

/-! ## Pod and widths

`d` is the **macro** order of radius. We prove chart regularity
through the entire relative spatial disc.
-/

structure Pod (d : ℝ) (x : KV 4) : Prop where
  nonneg : 0 ≤ d
  small : d ≤ life
  rad : ExactPrice d (srad x)

def roam (d : ℝ) (x : KV 4) :=
  {y : KV 4 | High pause (y 0-x 0) ∧ High d (ksp y - ksp x)}

lemma roam_self : x ∈ roam d x :=
  ⟨by rw [sub_self]; exact .zero,by rw [sub_self]; exact .zero⟩

lemma roam_move (h : y ∈ roam d x) : roam d y ⊆ roam d x :=
  fun _ g => ⟨g.1.sub_trans h.1,g.2.sub_trans h.2⟩

lemma rad_move (h : y ∈ roam d x) : High d (srad y - srad x) := srad_space h.2

lemma lane_band (h : x ∈ hall 0) (p : 0 < srad x) : Lane (srad x) :=
  ⟨p, small_lane (Or.elim h (fun h => (sub_nonpos.mpr h).trans_lt pi_four) high_four)⟩

lemma roam_disc {p} (hp : p ≤ pause) (hd : p ≤ d) : roam d x ⊆ disc p x := by
  intro y h
  rw [mem_disc,←ktx_ksp (y-x),Pi.sub_apply,ksp_sub]
  exact (h.1.mono hp).ktx (h.2.mono hd)

lemma disc_roam {p} (hp : pause ≤ p) (hd : d ≤ p) : disc p x ⊆ roam d x :=
  fun _ h => ⟨(High.apply h 0).mono hp,(High.ksp h).mono hd⟩

lemma price_range (h : χ ∈ Set.Icc (lo 6) hi) :
    ∃ d, 0 ≤ d ∧ d ≤ life ∧ ExactPrice d χ :=
  let p := lo_pos.trans_le h.1
  let ⟨_,h'⟩ := exists_exact p.ne'
  ⟨_,(hi_price.price.of_le p.le h.2).le h'.low,
    h'.price.le (low_le lo_price.low lo_pos.le h.1),h'⟩

lemma lane_range (h : χ ∈ Set.Icc (lo 6) hi) : Lane χ :=
  ⟨lo_pos.trans_le h.1,h.2.trans_lt hi_lt⟩

lemma pod_body (hx : x ∈ bodyWide) : ∃ d, Pod d x :=
  let ⟨_,a,b,c⟩ := price_range hx
  ⟨_,a,b,c⟩

lemma pod_core (hy : y ∈ coreWide) : ∃ d, Pod d y :=
  let h := core_iff.mp hy
  let ⟨_,a,b,c⟩ := price_range h
  ⟨_,a,b, radius_chi y ▸ (lane_range h).radius_exact c⟩

namespace Pod
variable (H : Pod d x)
include H

lemma pos : 0 < srad x := (srad_nonneg x).lt_of_ne H.rad.ne_zero.symm

lemma cost : Price 0 (srad x) := H.rad.price.mono H.nonneg

lemma lane (h : x ∈ hall 0) : Lane (srad x) := lane_band h H.pos

lemma move (h : y ∈ roam d x) : Pod d y :=
  ⟨H.nonneg,H.small,exact_move H.rad (rad_move h)⟩

lemma hall_move (h : x ∈ hall 0) : roam d x ⊆ hall 0 :=
  (roam_disc (by tariff) H.nonneg).trans (disc_band h)

lemma roam_fine : disc fine x ⊆ roam d x :=
  disc_roam (by tariff) (H.small.trans (by tariff))

lemma rad_hol : Hol srad (roam d x) := by
  intro f a m
  have b := hol_srad H.rad.low ((Arc.const (x 0)).ktx a.ksp)
    (fun z hz => by
      rw [mem_disc]
      conv => rhs; rhs; rw [← ktx_ksp x]
      rw [← ktx_sub, sub_self]
      exact High.zero.ktx (m hz).2)
  simpa only [srad,ksp_ktx] using b

lemma dir_hol : Hol sdir (roam d x) :=
  (H.rad_hol.inv (fun _ h => (H.move h).rad)).smul (fun _ a _ => a.ksp)

lemma dir_price : Price 0 (sdir x) :=
  (H.rad.low.inv.smul (price_srad_iff.mp H.rad.price)).mono (by rarith)

lemma pos_core : 0 < coreChi x := mul_pos zero_lt_two (K.arctan_pos.mpr H.pos)
lemma pos_chi : 0 < chi x :=
  Radius.mono.lt_iff_lt.mp (by rw [Radius.at_zero,←core_chi]; exact H.pos_core)

lemma price_chi : Price d (chi x) := by
  have a : Price d (coreChi x) := pmulr two.price (H.rad.price.of_abs_le (K.abs_arctan_le_abs _))
  exact recover ((Radius.unbend_cost _).mono (H.small.trans (by tariff))) a

lemma exact_chi : ExactPrice d (chi x) := by
  refine ⟨H.price_chi,?_⟩
  intro h
  have l : Lane (chi x) := ⟨H.pos_chi, by
    linarith only [high_four (h.mono H.nonneg),K.pi_pos]⟩
  obtain ⟨_,ha,b⟩ := h
  have c := l.radius_price b
  rw [radius_chi] at c
  exact H.rad.low (c.high ha)

lemma exact_core : ExactPrice d (coreChi x) :=
  core_chi x ▸ Radius.bend_exact H.exact_chi

lemma core_move (h : y ∈ roam d x) : coreChi y ∈ disc d (coreChi x) := by
  rw [mem_disc,coreChi,coreChi,←mul_sub]
  obtain ⟨_,ha,b⟩ := rad_move h
  exact (pmulr two.price b.arctan_sub).high ha

lemma core_hol : Hol coreChi (roam d x) :=
  (Hol.const 2).mul ((hol_arctan_width (.inl H.nonneg)).comp H.rad_hol (fun _ => rad_move))

lemma chi_hol : Hol chi (roam d x) :=
  (Radius.unbend_hol H.exact_core).comp H.core_hol fun _ => H.core_move

lemma radius_hol (h : x ∈ hall 0) : Hol (fun x => radius (srad x)) (roam d x) := by
  intro f a m
  have b := arc_div (Radius.hol H.rad (H.rad_hol a m) (fun _ h => rad_move (m h))) 2
  have p z hz := pdivl (Radius.bend_price (H.move (@m z hz)).cost) two.low
  have v z hz := (p z hz).sub (p _ zero_mem_delta)
  exact (b.sin v).div (b.cos v) (fun _ _ => Price.cos _)
    ((H.move (m zero_mem_delta)).lane (H.hall_move h (m zero_mem_delta))).den

end Pod

/-! ## Chart formulas -/

def bit (r : K) := latch (2*r/ftn)
def vane (x : KV 4) :=
  wing (mask x) (bit (radius (srad x))) (old x)

def back (y : KV 4) :=
  wing (cut (chi y)) (bit (srad y)) (y 0)

def place (x : KV 4) :=
  ktx (old x) (radius (srad x) • (vane x *ᵥ sdir x))

def send (y : KV 4) :=
  ktx (R.clock (cut (chi y)) (y 0)) (chi y • ((back y)ᵀ *ᵥ sdir y))

def loom : Weave where
  pull := place
  push := send
  yaw := R.yaw
  lam := R.lam

lemma vane_orth (x) : (vane x)ᵀ * vane x = 1 := wing_orth (mask_price _) _ _
lemma back_orth (x) : (back x)ᵀ * back x = 1 := wing_orth (cut_price _) _ _

lemma krad_dir (h : 0 < srad x) : krad (sdir x) = 1 := by
  rw [sdir,krad_smul,←srad_krad, abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

namespace Lane
variable (h : Lane (srad x))
include h

lemma place_radius : srad (place x) = radius (srad x) := by
  rw [srad_krad,place,ksp_ktx,krad_smul,krad_orth (vane_orth _),krad_dir h.pos,mul_one,
    abs_of_pos h.radius_pos]

lemma place_exp : coreChi (place x) = bend (srad x) := by
  rw [coreChi,h.place_radius]; exact h.exp_radius

lemma place_chi : chi (place x) = srad x := by
  rw [chi,h.place_exp,Radius.unbend_bend]

lemma place_dir : sdir (place x) = vane x *ᵥ sdir x := by
  rw [sdir,h.place_radius,place,ksp_ktx,inv_smul_smul₀ h.radius_pos.ne']

lemma back_place : back (place x) = vane x := by
  rw [back,h.place_chi,h.place_radius]; rfl

lemma send_place : send (place x) = x := by
  rw [send,h.place_chi,h.place_dir,h.back_place,Matrix.mulVec_mulVec,vane_orth,
    Matrix.one_mulVec,rad_dir,place,ktx_zero,old,mask,R.clock_lab (cut_price _),ktx_ksp]

end Lane

namespace Pod
variable (H : Pod d y)
include H

lemma send_radius : srad (send y) = chi y := by
  rw [srad_krad,send,ksp_ktx,krad_smul,krad_orth,krad_dir H.pos,mul_one,
    abs_of_pos H.pos_chi]
  rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp (back_orth y)

lemma send_dir : sdir (send y) = (back y)ᵀ *ᵥ sdir y := by
  rw [sdir,H.send_radius,send,ksp_ktx,inv_smul_smul₀ H.pos_chi.ne']

lemma old_send : old (send y) = y 0 := by
  rw [old,mask,H.send_radius,send,ktx_zero,R.lab_clock (cut_price _)]

lemma vane_send : vane (send y) = back y := by
  rw [vane,mask,H.send_radius,radius_chi,H.old_send]; rfl

lemma place_send : place (send y) = y := by
  rw [place,H.old_send,H.send_radius,radius_chi,H.vane_send,H.send_dir,
    Matrix.mulVec_mulVec,mul_eq_one_comm.mp (back_orth y),Matrix.one_mulVec,rad_dir,ktx_ksp]

end Pod

lemma push_pull (hx : x ∈ bodyWide) : place x ∈ coreWide ∧ send (place x) = x :=
  let h := lane_range hx
  ⟨core_iff.mpr (by rw [h.place_chi]; exact hx),h.send_place⟩

lemma pull_push (hy : y ∈ coreWide) : send y ∈ bodyWide ∧ place (send y) = y := by
  obtain ⟨_,H⟩ := pod_core hy
  exact ⟨show srad (send y) ∈ _ from H.send_radius ▸ core_iff.mp hy,H.place_send⟩

lemma radius_inj : (Set.Icc (lo 6) hi).InjOn radius :=
  fun _ a _ b e => Radius.mono.injective (by
    rw [←(lane_range a).exp_radius,←(lane_range b).exp_radius,e])

lemma radius_body (hx : x ∈ bodyWide) : srad (place x) = radius (srad x) :=
  (lane_range hx).place_radius

lemma near (hx : x ∈ bodyWide) (h : Weave.r x ≤ 5) : srad x = 2 * srad (place x) := by
  rw [radius_body hx,← rho_eq,Radius.rho_near]
  rwa [abs_of_nonneg (div_nonneg (srad_nonneg _) (mon_pos _).le)]

lemma away (hx : x ∈ bodyWide) (h : 10 ≤ Weave.r x) : srad x = coreChi (place x) := by
  rw [(lane_range hx).place_exp,Radius.far]
  exact le_trans (le_trans (by norm_num) h) (le_abs_self _)

/-! ## Regularity -/

lemma bit_price (r) : Price 0 (bit r) := latch_price _

lemma bit_lifts : Lifts bit :=
  ((((LiftsOn.const _).mul .id).div (.const _) (fun _ _ => (mon_pos _).ne')).sub
    (.const _)).smoothTransition

lemma bit_one (hd : d < life) (p : 0 < χ) (e : ExactPrice d χ) : bit χ = 1 :=
  latch_one (by
    have a := high_lt ((pmulr (Price.ofNat 8) (Price.mon life)).high hd) e.low p.le
    exact (le_div_iff₀ (mon_pos _)).mpr (a.le.trans (by linarith only [p])))

lemma bit_arc {f} (a : Arc f) (p : ∀ z ∈ delta, 0 < f z)
    (e : ∀ z ∈ delta, ExactPrice d (f z)) : Arc (fun z => bit (f z)) := by
  rcases lt_or_ge d life with hd|hd
  · exact (Arc.const 1).congr fun _ h => (bit_one hd (p _ h) (e _ h)).symm
  apply ((arc_div ((Arc.const 2).mul a) ftn).sub (.const _)).smoothTransition
  have b z h := ((pmulr two.price (e z h).price).div (ExactPrice.mon life).low).mono (sub_nonneg.mpr hd)
  intro z h
  rw [sub_sub_sub_cancel_right]; exact (b z h).sub (b _ zero_mem_delta)

lemma radius_lifts : LiftsOn radius {χ | Lane χ} := by
  have l := (Radius.lifts.mono (Set.subset_univ {χ | Lane χ})).div
    (.const _) (fun _ _ => two_ne_zero)
  exact l.sin.div l.cos fun _ h => (Lane.den h).ne_zero

lemma chi_lifts : Lifts chi :=
  Radius.unbend_lifts.comp ((LiftsOn.const _).mul model_srad.lifts.arctan) (fun _ _ => trivial)

variable {S : Set (KV 4)}

lemma dir_lifts (h : ∀ x ∈ S, 0 < srad x) : LiftsOn sdir S :=
  ((model_srad.lifts.mono (Set.subset_univ S)).inv (fun _ g => (h _ g).ne')).smul
    (lifts_space LiftsOn.id)

lemma place_lifts (h : ∀ x ∈ S, Lane (srad x)) : LiftsOn place S := by
  have u := Set.subset_univ S
  have r := radius_lifts.comp (model_srad.lifts.mono u) (@h)
  have o := old_lifts.mono u
  have l := wing_lifts (mask_lifts.mono u) (bit_lifts.comp r (fun _ _ => trivial)) o
    (fun _ _ => mask_price _)
  exact lifts_ktx o (r.smul (l.mulVec (dir_lifts (fun _ g => (h _ g).pos))))

lemma send_lifts (h : ∀ x ∈ S, 0 < srad x) : LiftsOn send S := by
  have u := Set.subset_univ S
  have c := chi_lifts.mono u
  have k := cut_lifts.comp c (fun _ _ => trivial)
  have t : LiftsOn (fun x => x 0) S := LiftsOn.id.apply 0
  have l : LiftsOn back S := wing_lifts k
    (bit_lifts.comp (model_srad.lifts.mono u) (fun _ _ => trivial)) t (fun _ _ => cut_price _)
  have l' : LiftsOn (fun x => (back x)ᵀ) S :=
    let ⟨f,g⟩ := l
    ⟨fun x => (f x)ᵀ,fun _ e _ r i j => g e r j i⟩
  exact lifts_ktx (((LiftsOn.const _).mul t).add (k.mul (R.bob_bell.lifts.comp t
    (fun _ _ => trivial)))) (c.smul (l'.mulVec (dir_lifts h)))

namespace Pod
variable (H : Pod d x)
include H

lemma place_hol (h : x ∈ hall 0) : Hol place (roam d x) := by
  intro f a m
  have l z hz := (H.move (@m z hz)).lane (H.hall_move h (m hz))
  have v := H.radius_hol h a m
  have b := bit_arc v (fun _ hz => (l _ hz).radius_pos)
    (fun _ hz => (l _ hz).radius_exact (H.move (m hz)).rad)
  have o := old_arc a (fun _ hz => H.hall_move h (m hz)) (fun _ hz => (m hz).1)
  have w := wing_arc (mask_hol a (fun _ hz => H.hall_move h (m hz))) b o
    (fun _ _ => mask_price _) (fun _ _ => bit_price _) (fun _ hz => old_disc (m hz).1)
  exact o.ktx (v.smul (w.mulVecZ (H.dir_hol a m)))

lemma send_hol : Hol send (roam d x) := by
  intro f a m
  have c := H.chi_hol a m
  have k := arc_cut_sq (c.pow 2) (fun _ h => (H.move (m h)).price_chi.mono H.nonneg)
  have b := bit_arc (H.rad_hol a m) (fun _ h => (H.move (m h)).pos) (fun _ h => (H.move (m h)).rad)
  have t := a.apply 0
  have w := wing_arc k b t (fun _ _ => cut_price _) (fun _ _ => bit_price _) (fun _ h => (m h).1)
  exact (((Arc.const _).mul t).add (k.mul (R.bob_hol _ t (fun _ h => (m h).1)))).ktx
    (c.smul (w.transposeZ.mulVecZ (H.dir_hol a m)))

end Pod

lemma place_reg : RegularZ fine place bodyWide where
  hol _ hx :=
    let ⟨_,H⟩ := pod_body hx
    (H.place_hol (hall_base (body_hall hx))).mono H.roam_fine
  lifts := place_lifts (by
    rintro _ ⟨_,hx,h⟩
    obtain ⟨_,H⟩ := pod_body hx
    exact (H.move (H.roam_fine h)).lane (H.hall_move (hall_base (body_hall hx)) (H.roam_fine h)))

lemma send_reg : RegularZ fine send coreWide where
  hol _ hx :=
    let ⟨_,H⟩ := pod_core hx
    H.send_hol.mono H.roam_fine
  lifts := send_lifts (by
    rintro _ ⟨_,hx,h⟩
    obtain ⟨_,H⟩ := pod_core hx
    exact (H.move (H.roam_fine h)).pos)

abbrev Bump := K × K × KV 3
def skid (x : KV 4) (a : Bump) := ktx (x 0 + a.1) (ksp x + srad x • a.2.2)

variable {a : Bump}

lemma bump_time (ha : a ∈ Voice.band) : High pause a.1 :=
  (show High bandTime a.1 from ha.1).mono (by tariff)

lemma bump_yaw (ha : a ∈ Voice.band) : High pause a.2.1 :=
  (show High bandYaw a.2.1 from ha.2.1).mono (by tariff)

lemma bump_space (ha : a ∈ Voice.band) : High R.w a.2.2 := ha.2.2

lemma bump_delta (ha : a ∈ Voice.band) : a.2.1 ∈ disc 0 0 := by
  rw [mem_disc,sub_zero]; exact (bump_yaw ha).mono (by tariff)

lemma skid_hol (x) : Hol (skid x) Voice.band :=
  fun _ e _ => ((Arc.const _).add e.fst).ktx ((Arc.const _).add ((Arc.const _).smul e.snd.snd))

lemma path_hol (x) : Hol (Voice.path x) Voice.band :=
  fun _ e m => arc_rot e.snd.fst (skid_hol x e m) (fun _ h => bump_delta (m h))

lemma Pod.skid_space (H : Pod d x) (ha : a ∈ Voice.band) :
    High (d + R.w) (ksp (skid x a) - ksp x) := by
  rw [skid,ksp_ktx,add_sub_cancel_left]; exact H.rad.price.smul_high (bump_space ha)

lemma skid_time (x) (ha : a ∈ Voice.band) : High pause (skid x a 0 - x 0) := by
  rw [skid,ktx_zero,add_sub_cancel_left]; exact bump_time ha

lemma Pod.skid_move (H : Pod d x) (ha : a ∈ Voice.band) : skid x a ∈ roam d x :=
  ⟨skid_time x ha,(H.skid_space ha).mono (by tariff)⟩

lemma Pod.path_move (H : Pod d x) (ha : a ∈ Voice.band) : Voice.path x a ∈ roam d x := by
  apply roam_move (H.skid_move ha)
  change rot _ (skid x a) ∈ _
  refine ⟨by rw [time_rot,sub_self]; exact .zero,?_⟩
  have p : Price pause (turntable a.2.1 - 1) := by
    rw [← turn_zero];exact turn_sub (by tariff) (by rw [sub_zero];exact (bump_yaw ha).price)
  have e := (p.mulVec (price_srad_iff.mp (H.move (H.skid_move ha)).rad.price)).high
    (by tariff : d < _)
  rwa [Matrix.sub_mulVec,Matrix.one_mulVec,←ksp_rot] at e

lemma pull_wide (hx : x ∈ bodyWide) : Hol (fun a => place (Voice.path x a)) Voice.band :=
  let ⟨_,H⟩ := pod_body hx
  (H.place_hol (hall_base (body_hall hx))).comp (path_hol x) (fun _ => H.path_move)

/-! ## Time, screw symmetry and deck -/

lemma early (h : Weave.r x ≤ 5) : mask x = 1 := by
  apply cut_glow
  exact (pmulr (Price.ofNat 5) (Price.mon life)).of_le (srad_nonneg x)
    ((div_le_iff₀ (mon_pos _)).mp h) |>.high (by tariff)

lemma time_only (h : Weave.r x ≤ 5) (g : Weave.r y ≤ 5) (e : x 0 = y 0) :
    place x 0 = place y 0 := by
  rw [place,ktx_zero,place,ktx_zero,old,early h,old,early g,e]

lemma antipode (x) : place (parity x) = parity (place x) := by
  simp only [place,vane,old,mask,sdir,srad_parity]
  rw [parity,ksp_ktx,smul_neg,Matrix.mulVec_neg,smul_neg,parity,ksp_ktx]
  rfl

def twist (j : K) (x : KV 4) := rot (j*yaw) (shiftT (j*beat) x)

lemma twist_rad (j x) : srad (twist j x) = srad x := by
  rw [twist,srad_rot,srad_shiftT]

lemma twist_dir (j x) : sdir (twist j x) = turntable (j*yaw) *ᵥ sdir x := by
  rw [sdir,sdir,twist_rad,twist,ksp_rot,shiftT,ksp_ktx,Matrix.mulVec_smul]

lemma old_twist {j} (h : IntK j) (x) : old (twist j x) = old x + K.pi*j := by
  rw [old,mask,twist_rad,twist,time_rot,shiftT,ktx_zero, mul_comm j beat,beat,mul_assoc,
    R.lab_period (cut_price _) _ _ h]; rfl

lemma place_twist {j} (h : IntK j) (x) :
    place (twist j x) = shiftT (K.pi*j) (place x) := by
  rw [place,vane,mask,twist_rad,old_twist h,twist_dir,wing_cycle h,mul_comm j yaw,yaw,mul_assoc R.yaw,
    Matrix.mulVec_mulVec,mul_assoc,←turn_add,neg_add_cancel,turn_zero,mul_one,
    shiftT,place,ksp_ktx]
  rfl

lemma deck (x) {j} (h : IntK j) :
    place (shiftT (j * loom.period) x) = shiftT (j * Launch.loop) (place x) := by
  have f := closure.full h
  simp only [cycle_eq] at f
  have e := place_twist (closure.int.mul h) x
  rw [twist, ←rotM_mulVec, f, Matrix.one_mulVec] at e
  rw [show j*loom.period = Dress.D*j*beat from
    show j*(R.lam*(Dress.D*K.pi)) = _ by unfold beat;ring,
    e, show K.pi*(Dress.D*j) = j*Launch.loop by unfold Launch.loop;ring]

/-! ## Comparison with the pure wall motion -/

lemma wall_eq (y) : loom.wall y =
    ktx (R.lam*y 0) (coreChi y • ((yawRev (y 0))ᵀ *ᵥ sdir y)) := by
  rw [Weave.wall]
  refine ktx_ext rfl ?_
  rw [ksp_rot,ksp_ktx,Matrix.mulVec_smul,ksp_ktx,yawRev,turn_transpose,neg_neg]
  rfl

lemma wall_send (h : (0.4 : K) ≤ chi y) : loom.wall y = send y := by
  have l : Low 0 (chi y) := low_le (by zprice []) (by norm_num) h
  rw [send,back,cut_far h,wing_zero,Shuttle.clock,zero_mul,add_zero,wall_eq,core_chi,bend_of_low l]

lemma wall (hx : x ∈ bodyWide) (h : 0.4 ≤ srad x) : loom.wall (place x) = x := by
  have l := lane_range hx
  rw [wall_send (by rwa [l.place_chi]),l.send_place]

lemma time_gap (y) : Price (life-R.fee) (send y 0 - loom.wall y 0) := by
  rw [wall_eq]; exact R.clock_err (cut_price _) _

lemma back_err (y) : Price silver ((back y)ᵀ - (yawRev (y 0))ᵀ) := by
  rw [back,← Matrix.transpose_sub]
  exact (wing_err (cut_price _) (bit_price _) (y 0)).transposeZ

namespace Pod
variable (H : Pod d x)
include H

lemma space_gap : Price (d+silver) (ksp (send x - loom.wall x)) := by
  rw [ksp_sub, send,wall_eq,ksp_ktx,ksp_ktx]
  apply Price.sub_trans (b := chi x • ((yawRev (x 0))ᵀ *ᵥ sdir x))
  · rw [←smul_sub,←Matrix.sub_mulVec]
    exact H.price_chi.smul (((back_err x).mulVec H.dir_price).mono (by rarith))
  · rw [←sub_smul,yawRev,turn_transpose]
    exact ((Radius.unbend_cost _).smul ((turn_price _).mulVec H.dir_price)).mono
      (by rarith [H.small, R.size,(show silver = 45*lumen/100 from rfl)])

lemma wall_hol : Hol loom.wall (roam d x) := by
  intro f a m
  have t := a.apply 0
  apply arc_rot ((Arc.const R.yaw).mul t)
    (((Arc.const _).mul t).ktx ((H.core_hol a m).smul (H.dir_hol a m))) (t := R.yaw*x 0)
  intro z h
  rw [mem_disc,←mul_sub]
  exact (pmull R.yaw_price ((m h).1.price.mono (by tariff))).high (by tariff)

lemma close_disc : disc (d+pause) x ⊆ roam d x :=
  disc_roam (by rarith [H.nonneg]) (by tariff)

lemma time_bob : Price (d+silver) (send x 0 - loom.wall x 0 - R.bob (x 0)) := by
  rcases eq_or_lt_of_le H.nonneg with e|e
  · rw [←e]; exact ((time_gap _).sub (R.bob_bell.price _)).mono (by tariff)
  have a := cut_near (high_lt (High.abs (H.price_chi.high e)) (by zprice []) (by norm_num)).le
  rw [send,a,wall_eq,ktx_zero,ktx_zero,Shuttle.clock,one_mul,add_sub_cancel_left,sub_self]
  exact .zero

lemma bob_move (h : y ∈ disc (d+pause) x) : Price (d+silver) (R.bob (y 0) - R.bob (x 0)) :=
  ((R.bob_hol (x 0)).price_sub_disc (fun _ _ => R.bob_bell.price _)
    (H.close_disc h).1 mem_disc_self (High.apply h 0).price).mono (by tariff)

lemma jac_price : Price white (Jac send x - Jac loom.wall x) := by
  let v := ktx (R.bob (x 0)) (0 : KV 3)
  have g := H.wall_hol.mono H.close_disc
  have e : Jac loom.wall x = Jac (fun y => loom.wall y + v) x := by
    ext i j
    have l : HolAt loom.wall x := ⟨_,g⟩
    rw [jac_apply l,jac_apply (l.add (.const v))]
    rw [((l.hasDifZ _).add (.const v)).difZ,add_zero]
  rw [e]
  refine (jac_gap (H.send_hol.mono H.close_disc) (g.add (.const v))
    (q := d+silver) ?_).mono (by tariff)
  intro y h
  have Y := H.move (H.close_disc h)
  rw [← sub_sub,←ktx_ksp (_-v), Pi.sub_apply,Pi.sub_apply,ksp_sub (_ - _)]
  dsimp only [v]
  rw [ksp_ktx, sub_zero]
  exact (Y.time_bob.sub_trans (H.bob_move h)).ktx Y.space_gap

end Pod

lemma white_good : 0.4*lumen ≤ white := by price []

lemma jac (h : y ∈ coreWide) : Price (0.4*lumen) (Jac send y - Jac loom.wall y) :=
  let ⟨_,H⟩ := pod_core h
  H.jac_price.mono white_good

lemma clock_wall (h : x ∈ bodyWide) : Price (0.4*lumen) (x 0 - loom.wall (place x) 0) := by
  have a := time_gap (place x)
  rw [(push_pull h).2] at a
  exact a.mono (white_good.trans (by tariff))

lemma place_wall (h : x ∈ bodyWide) :
    Price (0.4*lumen) ((srad x)⁻¹ • ksp (x - loom.wall (place x))) := by
  obtain ⟨_,H⟩ := pod_core (push_pull h).1
  have a := H.exact_chi.low.inv.smul H.space_gap
  rw [(lane_range h).place_chi,(push_pull h).2] at a
  exact a.mono (white_good.trans (by tariff))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Race
