module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Isolated root and slope

Univariate calculus on the reed. We locate the nearest root by
a contracting Newton-like iteration (fixed denominator; ADS
jfabric). The two-keyboard comparison is carried through with
the root determination and slope-normalization as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped XPay ZoomCalc.KRing KArith
open ZoomCalc Filter
open scoped Matrix ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

-- Use a common list of background assumptions for these proofs.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
variable [ProfileTheory] [PlaneTheory] [LightTheory]
variable [EnergyTheory]

variable [Request] [Design] [Forecast] {s : Stage}

variable {w e : ℝ} {t t' : Piano s} {r v : Reed} {z z' : K}

/-! ## One-variable calculus on a reed -/

/-- Holomorphic family on the closed price ball with given price bound. -/
structure Scale {A : Type} [Prices A] [Arcs A] (R p : ℝ) (f : K → A) : Prop where
  hol : Hol f {z | Price R z}
  price {z : K} : Price R z → Price p (f z)

section

variable {A : Type} [Prices A] [Arcs A] {f g : K → A}
variable {R p q : ℝ}

def slopeZ {A : Type} [Sub A] [SMul K A] [Prices A] (f : K → A) (z : K) :=
  difZ f z 1

theorem zone (hz : Price R z) : disc R z ⊆ {x | Price R x} := by
  intro x hx
  rw [← sub_add_cancel x z]
  exact (mem_disc.mp hx).price.add hz

theorem zone_wide (R : ℝ) : WideZ {z : K | Price R z} :=
  ⟨_,fun _ hz => zone hz⟩

theorem hol_zone (h : Hol f {z | Price R z}) (hz : Price R z) :
    HolAt f z :=
  ⟨_,h.mono (zone hz)⟩

theorem hol_shift (h : Hol f {z | Price R z}) (hz : Price R z) :
    Hol (fun x => f (z+x)) {z | Price R z} :=
  h.comp ((Hol.const z).add Hol.id) (fun _ hx => hz.add hx)

namespace Scale

variable (h : Scale R p f)
include h

theorem mono (le : q ≤ p) : Scale R q f :=
  ⟨h.hol,fun hz => (h.price hz).mono le⟩

theorem shift (hz : Price R z) : Scale R p (fun x => f (z+x)) :=
  ⟨hol_shift h.hol hz,fun hx => h.price (hz.add hx)⟩

theorem discHol (hz : Price R z) : Hol f (disc R z) :=
  h.hol.mono (zone hz)

theorem discPrice (hz : Price R z) : ∀ x ∈ disc R z, Price p (f x) :=
  fun _ hx => h.price (zone hz hx)

theorem holAt (hz : Price R z) : HolAt f z := hol_zone h.hol hz

variable [AddCommGroup A] [Module K A] [Cart A]

theorem has (hz : Price R z) : HasDifZ f z 1 (slopeZ f z) :=
  (h.holAt hz).hasDifZ 1

theorem slope : Scale R (p-R) (slopeZ f) :=
  ⟨h.hol.hol_difZ_const (zone_wide R) 1, fun hz =>
   ((h.discHol hz).price_difZ_disc (h.discPrice hz) mem_disc_self Price.one).mono (by karith)⟩

theorem lip (hz : Price R z) (hz' : Price R z') (he : Price e (z-z')) :
    Price (p+e-R) (f z-f z') := by
  rcases le_or_gt e R with le|gt
  · exact ((h.price hz).sub (h.price hz')).mono (by karith [le])
  · exact (h.discHol hz').price_sub_disc (h.discPrice hz')
      (mem_disc.mpr (he.high gt)) mem_disc_self he

theorem taylor (hz : Price R z) (hz' : Price R z') (he : Price e (z-z')) :
    Price (p+2*(e-R)) (f z-f z' - (z-z') • slopeZ f z') := by
  rcases le_or_gt e R with le|gt
  · exact ((h.lip hz hz' he).mono (by karith [le])).sub
      ((he.smul (h.slope.price hz')).mono (by karith [le]))
  · rw [slopeZ, ← (h.holAt hz').difZ_dir_smul,smul_eq_mul,mul_one]
    exact (h.discHol hz').price_sub_difZ_disc (h.discPrice hz')
      (mem_disc.mpr (he.high gt)) he

end Scale

variable [AddCommGroup A] [Module K A] [Cart A]

theorem has_shift (h : HolAt f z) :
    HasDifZ (fun x => f (z+x)) 0 1 (slopeZ f z) := by
  simpa only [slopeZ,smul_eq_mul,mul_one] using hasDifZ_line_iff.mpr (h.hasDifZ 1)

theorem has_flip (h : HolAt f z) :
    HasDifZ (fun x => f (z + -x)) 0 1 (-(slopeZ f z)) := by
  rw [slopeZ,← h.difZ_dir_neg]
  simpa only [smul_eq_mul,mul_neg,mul_one] using hasDifZ_line_iff.mpr (h.hasDifZ (-1))

theorem germ_zone {B : Type} {f g : K → B}
    (e' : ∀ x, Price R x → f x = g x) :
    f =ᶠ[nhdsZ 0] g := mem_nhdsZ.mpr ⟨R,fun x hx => e' x (zone .zero hx)⟩

theorem slope_flip (hf : HolAt f z) (hg : HolAt g z')
    (he : ∀ x, Price R x → f (z + -x) = g (z'+x)) :
    slopeZ f z = -slopeZ g z' := by
  rw [← ((has_flip hf).congr (germ_zone he)).uniq (has_shift hg),neg_neg]

theorem slope_compare (hf : Hol f {z | Price R z}) (hg : Hol g {z | Price R z})
    (hz : Price R z) (hz' : Price R z')
    (he : ∀ x, Price R x → Price e (f (z+x) - g (z'+x))) :
    Price (e-R) (slopeZ f z - slopeZ g z') := by
  have s : Scale R e (fun x => f (z+x) - g (z'+x)) :=
    ⟨(hol_shift hf hz).sub (hol_shift hg hz'), fun h => he _ h⟩
  rw [← ((has_shift (hol_zone hf hz)).sub (has_shift (hol_zone hg hz'))).difZ]
  exact s.slope.price .zero

end

namespace Scale

variable {R p : ℝ} {f : K → K} (h : Scale R p f) (hp : R < p)
include h hp

theorem maps (hz : Price R z) : Price R (f z) :=
  (h.price hz).mono hp.le

theorem iter (n : ℕ) : Price R (f^[n] 0) := by
  induction n with
  | zero => exact Price.zero
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.maps hp ih

theorem steps (n : ℕ) :
    Price (R+n*(p-R)) (f^[n+1] 0-f^[n] 0) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply,sub_zero,Nat.cast_zero,zero_mul,add_zero]
    exact h.iter hp _
  | succ n ih =>
    have k := h.lip (h.iter hp (n+1)) (h.iter hp n) ih
    rw [← Function.iterate_succ_apply' f, ← Function.iterate_succ_apply' f] at k
    exact k.mono (by push_cast; karith)

theorem fixed : ∃ z, Price R z ∧ f z = z := by
  obtain ⟨z,hz⟩ := complete_steps (x:=fun n => f^[n] 0)
    (sub_pos.mpr hp) (h.steps hp)
  have u : Price R z := by simpa using hz 0
  refine ⟨z,u,eq_of_price fun a => ?_⟩
  obtain ⟨n,hn⟩ := (grows (sub_pos.mpr hp) R a).exists
  have k := h.lip u (h.iter hp n) (hz n)
  rw [← Function.iterate_succ_apply' f] at k
  exact (k.mono (by karith [hn,hp.le])).sub_trans
    ((hz (n+1)).sub_symm.mono (by push_cast; karith [hn,hp.le]))

variable (hz : Price R z) (fix : f z = z)
include hz fix

/-- A posteriori estimate. -/
theorem bound (hz' : Price R z') (he : Price e (f z'-z')) :
    Price e (z-z') := by
  by_cases u : z-z' = 0
  · rw [u]; exact .zero
  obtain ⟨a,k⟩ := exists_exact u
  apply k.price_iff.mpr
  by_contra! bad
  have t := h.lip hz hz' k.price
  rw [fix] at t
  have v := (t.mono (min_le_left _ e)).sub_trans (he.mono (min_le_right ..))
  exact (k.price_iff.mp v).not_gt (lt_min (by karith [hp]) bad)

theorem unique (hz' : Price R z') (fix' : f z' = z') :
    z = z' :=
  eq_of_price fun _ => h.bound hp hz fix hz' (by rw [fix',sub_self]; exact .zero)

theorem iter_bound (n : ℕ) :
    Price (R+n*(p-R)) (z-f^[n] 0) :=
  h.bound hp hz fix (h.iter hp n) (by rw [← Function.iterate_succ_apply' f]; exact h.steps hp _)

end Scale

theorem Stand.scale_D (h : Stand t w r) : Scale (range s) 0 (t.D r) :=
  ⟨h.D_hol,fun p => (h.hit p).D_price⟩

theorem Stand.scale_U (h : Stand t w r) : Scale (range s) (-5*s.bandR) (t.U r) :=
  ⟨h.U_hol,fun p => (h.hit p).U_price⟩

theorem Stand.scale_B (h : Stand t w r) : Scale (range s) (-252*s.bandR) (t.B r) :=
  ⟨h.B_hol,fun p => (h.hit p).B_price⟩

theorem Chord.compare_slope (m : Chord t t' w e r v z z') :
    Price (e-2*range s) (slopeZ (t.D r) z - slopeZ (t'.D v) z') :=
  (slope_compare m.fst.D_hol m.snd.D_hol m.price m.price'
    (fun _ p => (m.plus p).raw.2)).mono (by eprice [s.weight_pos])

/-! ## Root determination -/

/-- Solve on this ball, image much smaller. -/
abbrev hull (s : Stage) := s.fy 0.25

theorem hull_lt (s : Stage) : hull s < s.fy 0.48 := by xpay s.weight_pos []

namespace Piano

variable (t : Piano s)

def step (r : Reed) (z : K) := z - t.D r z / (2*r.q*s.τ)

/-- Root in offset coordinates. -/
def loc (r : Reed) := (t.keys.root r - s.baseKey r)/s.τ

end Piano

namespace Stand

variable (h : Stand t w r)
include h

theorem inner (p : Price (hull s) z) : Hit t w r z :=
  h.hit (p.mono (by xpay s.weight_pos []))

theorem scale_step : Scale (hull s) (s.fy 0.48) (t.step r) := by
  constructor
  · have a : Hol (t.D r) {z | Price (hull s) z} :=
      h.D_hol.mono fun _ p => (h.inner p).price
    unfold Piano.step
    simp only [div_eq_mul_inv]
    exact Hol.id.sub (a.mul (.const _))
  · intro z p
    have u := h.inner p
    have e := (h.compare.unison u.price).raw.2
    have f := (u.plain.pure_linear p).2
    have q : Price (s.fy 0.489) (t.D r z - 2*r.q*s.τ*z) :=
      (e.mono (by xpay s.weight_pos [])).sub_trans (f.mono (by xpay s.weight_pos []))
    have k := q.sub_symm.div h.model.2
    rw [sub_div,mul_div_cancel_left₀ _ h.model.2.ne_zero] at k
    exact k.mono (by xpay s.weight_pos [])

theorem fixed_iff : t.step r z = z ↔ t.D r z = 0 := by
  rw [Piano.step,sub_eq_self,div_eq_zero_iff]
  exact or_iff_left h.model.2.ne_zero

theorem D_unique (pz : Price (hull s) z) (hz : t.D r z = 0)
    (pz' : Price (hull s) z') (hz' : t.D r z' = 0) :
    z = z' :=
  h.scale_step.unique (hull_lt s) pz (h.fixed_iff.mpr hz) pz' (h.fixed_iff.mpr hz')

private theorem nearest (pz : Price (hull s) z) (hz : t.D r z = 0) {j}
    (hj : t.keys.rawD (t.keys.play r j) = 0)
    (near : |j-s.baseKey r| ≤ |key s r z-s.baseKey r|) :
    j = key s r z := by
  let y := (j-s.baseKey r)/s.τ
  have ky : key s r y = j := by rw [key]; unfold y; rw [mul_div_cancel₀ _ h.τ_ne,add_sub_cancel]
  have py : Price (hull s) y := by
    rw [← ky,key,key,add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_mul] at near
    exact pz.of_abs_le ((mul_le_mul_iff_right₀ (abs_pos.mpr h.τ_ne)).mp near)
  have hy : t.D r y = 0 := by rw [Piano.D,Piano.tap,ky]; exact hj
  rw [← h.D_unique py hy pz hz, ky]

private theorem loc_eq (pz : Price (hull s) z) (hz : t.D r z = 0) :
    t.loc r = z := by
  let m := s.baseKey r
  let P k := t.keys.rawD (t.keys.play r k) = 0 ∧
    ∀ j, t.keys.rawD (t.keys.play r j) = 0 → |k-m| ≤ |j-m|
  have pk : P (key s r z) := by
    refine ⟨hz,fun j hj => ?_⟩
    rcases le_total |key s r z-m| |j-m| with a|b
    · exact a
    · rw [h.nearest pz hz hj b]
  have rp : P (t.keys.root r) := Classical.epsilon_spec ⟨_,pk⟩
  rw [Piano.loc,h.nearest pz hz rp.1 (rp.2 _ pk.1),key,add_sub_cancel_left,
     mul_div_cancel_left₀ _ h.τ_ne]

private theorem loc_spec :
    Price (s.fy 0.48) (t.loc r) ∧ t.step r (t.loc r) = t.loc r := by
  obtain ⟨x,p,fix⟩ := h.scale_step.fixed (hull_lt s)
  rw [h.loc_eq p (h.fixed_iff.mp fix)]
  exact ⟨by rw [← fix]; exact h.scale_step.price p,fix⟩

theorem loc_price : Price (s.fy 0.48) (t.loc r) := h.loc_spec.1

theorem loc_hull : Price (hull s) (t.loc r) := h.loc_price.mono (hull_lt s).le

theorem fixed : t.step r (t.loc r) = t.loc r := h.loc_spec.2

theorem root : t.keys.root r = key s r (t.loc r) := by
  rw [key,Piano.loc,mul_div_cancel₀ _ h.τ_ne,add_sub_cancel]

theorem center : t.keys.center r = t.tap r (t.loc r) := by
  rw [Keyboard.center,h.root]
  rfl

theorem tuned : s.Tuned (t.keys.center r) := by
  rw [Keyboard.center,h.tuned_play h.test,h.root,key,add_sub_cancel_left]
  exact (h.time.1.mul h.loc_price).mono (by xpay s.weight_pos [])

theorem target : Hit t w r (t.loc r) := h.inner h.loc_hull

theorem D_root : t.D r (t.loc r) = 0 := h.fixed_iff.mp h.fixed

theorem loc_opp : t.loc r.opp = -t.loc r :=
  h.opp.loc_eq h.loc_hull.neg (by rw [h.target.D_opp,h.D_root])

theorem root_opp : t.keys.root r.opp = -t.keys.root r := by
  rw [h.opp.root,h.root,h.loc_opp,key,key,baseKey_opp,mul_neg,neg_add]

theorem center_opp : t.keys.center r.opp = (t.keys.center r).opp := by
  rw [h.opp.center,h.center,h.loc_opp,t.tap_opp]

theorem bias (z) : t.keys.bias (t.tap r z) = z-t.loc r := by
  rw [Keyboard.bias,t.reed_tap,h.root]
  change (_+s.τ*z-(_+s.τ*t.loc r))/_ = _
  rw [add_sub_add_left_eq_sub,← mul_sub]
  exact mul_div_cancel_left₀ _ h.τ_ne

theorem slope : t.keys.slope r = slopeZ (t.D r) (t.loc r) := by
  rw [Keyboard.slope,h.center]
  simp only [h.slide_tap]
  exact (has_shift (h.scale_D.holAt h.target.price)).difZ

theorem slope_opp : t.keys.slope r.opp = -t.keys.slope r := by
  rw [h.opp.slope,h.slope]
  exact slope_flip (R:=range s) (h.opp.scale_D.holAt h.opp.target.price)
    (h.scale_D.holAt h.target.price) fun x p => by
      rw [h.loc_opp,← neg_add,(h.target.plus p).D_opp]

theorem r₀_opp : t.keys.r₀ r.opp = t.keys.r₀ r := by
  rw [Keyboard.r₀,Keyboard.r₀,h.slope_opp,abs_neg]

end Stand

namespace Stand

variable (h : Stand (ideal s) w r)
include h

theorem pure_loc : (ideal s).loc r = 0 :=
  h.loc_eq .zero h.pure_D.1

theorem pure_root : (ideal s).keys.root r = s.baseKey r := by
  rw [h.root,h.pure_loc,key,mul_zero,add_zero]

theorem pure_center : (ideal s).keys.center r = s.baseNote r := by
  rw [h.center,h.pure_loc,Piano.ideal_tap_zero]

theorem pure_slope : (ideal s).keys.slope r = 2*r.q*s.τ := by
  rw [h.slope,h.pure_loc,slopeZ,h.pure_D.2.difZ]

end Stand

namespace Couple

variable (m : Couple t t' w e r v)
include m

theorem loc : Price (e-3*fee s) (t.loc r - t'.loc v) := by
  refine m.fst.scale_step.bound (hull_lt s) m.fst.loc_hull m.fst.fixed m.snd.loc_hull ?_
  have k := (m.unison m.snd.target.price).raw.2
  rw [m.snd.D_root,sub_zero] at k
  rw [Piano.step,sub_right_comm,sub_self,zero_sub]
  exact (k.div m.fst.model.2).neg.mono (by eprice [s.weight_pos])

theorem target : Chord t t' w (e-3*fee s) r v (t.loc r) (t'.loc v) :=
  ⟨m.mono (by eprice [s.weight_pos]),m.fst.target.price,m.snd.target.price,m.loc⟩

theorem root : Price (e-4*fee s) (t.keys.root r - t'.keys.root v) := by
  rw [m.fst.root,m.snd.root]
  exact m.target.key_diff.mono (by eprice [s.weight_pos])

theorem slope : Price (e-3*range s) (t.keys.slope r - t'.keys.slope v) := by
  rw [m.fst.slope,m.snd.slope]
  exact m.target.compare_slope.mono (by eprice [s.weight_pos])

end Couple

theorem Chord.bias (m : Chord t t' w e r v z z') :
    Price (e-3*fee s) (t.keys.bias (t.tap r z) - t'.keys.bias (t'.tap v z')) := by
  rw [m.fst.bias,m.snd.bias,sub_sub_sub_comm]
  exact (m.diff.mono (by eprice [s.weight_pos])).sub m.loc

/-! ## Slope normalization -/

def polarity (r : Reed) := r.q/|r.q|

def half (r : Reed) := -((2*polarity r)⁻¹)

theorem polarity_opp (r : Reed) : polarity r.opp = -polarity r := by
  change -r.q / |-r.q| = -(r.q/|r.q|)
  rw [abs_neg,neg_div]

theorem half_opp (r : Reed) : half r.opp = -half r := by
  rw [half,half,polarity_opp,mul_neg,inv_neg]

theorem Twin.polarity_eq (h : Twin s r v e) : polarity v = polarity r := by
  rw [polarity,polarity,h.charge]

theorem Twin.half_eq (h : Twin s r v e) : half v = half r := by
  rw [half,half,h.polarity_eq]

namespace Stand

variable (h : Stand t w r)
include h

theorem slope_close :
    Price (s.fy 0.48) (t.keys.slope r - 2*r.q*s.τ) := by
  rw [← h.plain.pure_slope]
  exact h.compare.slope.mono (by xpay s.weight_pos [])

theorem slope_size : Price (-s.bandR) (t.keys.slope r) ∧ Low s.bandR (t.keys.slope r) := by
  rw [← add_sub_cancel (2*r.q*s.τ) (t.keys.slope r)]
  exact ⟨h.model.1.add (h.slope_close.mono (by xpay s.weight_pos [])),
   h.model.2.add (h.slope_close.high (by xpay s.weight_pos []))⟩

theorem slope_ne : t.keys.slope r ≠ 0 := h.slope_size.2.ne_zero

theorem model_sign : (2*r.q*s.τ)/|2*r.q*s.τ| = polarity r := by
  have ht := h.drift.τ_pos
  rw [polarity, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0:K)<2)]
  rw [mul_div_mul_right _ _ ht.ne',mul_div_mul_left _ _ (by norm_num)]

omit h in
private theorem same_sign {x y : K} (ne : y ≠ 0) (lt : |x-y| < |y|) :
    x/|x| = y/|y| := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [abs_of_neg h] at *
    have q : x < 0 := by karith [(abs_lt.mp lt).2]
    rw [abs_of_neg q,div_neg,div_neg,div_self ne,div_self q.ne]
  · rw [abs_of_pos h] at *
    have q : 0 < x := by karith [(abs_lt.mp lt).1]
    rw [abs_of_pos q,div_self ne,div_self q.ne']

theorem sign : t.keys.slope r/|t.keys.slope r| = polarity r :=
  (same_sign h.model.2.ne_zero
    ((h.slope_close.high (by xpay s.weight_pos [])).abs_lt h.model.2)).trans h.model_sign

theorem pol_size : ExactPrice 0 (polarity r) := by
  unfold polarity
  obtain ⟨a,ha⟩ := exists_exact h.low_q.ne_zero
  simpa using ha.div ha.abs

theorem pol_ne : polarity r ≠ 0 := h.pol_size.ne_zero

theorem half_price : Price 0 (half r) := by
  unfold half; zprice [h.pol_size]

theorem half_id : 2*half r*polarity r = -1 := by
  unfold half; kring [h.pol_ne]

theorem r_pos : 0 < t.keys.r₀ r :=
  inv_pos.mpr (K.sqrt_pos.mpr (abs_pos.mpr h.slope_ne))

theorem r_ne : t.keys.r₀ r ≠ 0 := h.r_pos.ne'

theorem r_inv_eq : (t.keys.r₀ r)⁻¹ = K.sqrt |t.keys.slope r| :=
  inv_inv _

theorem r_sq : (t.keys.r₀ r)^2 = |t.keys.slope r|⁻¹ := by
  rw [Keyboard.r₀,inv_pow,K.sq_sqrt (abs_nonneg _)]

theorem r_mul : (t.keys.r₀ r)^2 * t.keys.slope r = polarity r := by
  rw [h.r_sq,mul_comm,← div_eq_mul_inv,h.sign]

theorem r_price : Price (-s.bandR) (t.keys.r₀ r) :=
  (h.slope_size.2.abs.sqrt (abs_nonneg _)).inv.mono (by karith [h.nonneg])

theorem r_inv_price : Price (-s.bandR) (t.keys.r₀ r)⁻¹ := by
  rw [h.r_inv_eq]
  exact h.slope_size.1.abs.sqrt.mono (by karith [h.nonneg])

theorem r_sq_price : Price (-s.bandR) ((t.keys.r₀ r)^2) := by
  rw [h.r_sq]; exact h.slope_size.2.abs.inv

end Stand

namespace Couple

variable (m : Couple t t' w e r v)
include m

omit m in
private theorem sqrt_lip {x y : K} {a b : ℝ} (low : Low a x) (p : Price b (x-y)) :
    Price (b-a/2) (K.sqrt |x| - K.sqrt |y|) := by
  have px := K.sqrt_nonneg |x|
  have py := K.sqrt_nonneg |y|
  have l : Low (a/2) (K.sqrt |x| + K.sqrt |y|) :=
    (low.abs.sqrt (abs_nonneg _)).of_abs_le (by
      rw [abs_of_nonneg px,abs_of_nonneg (add_nonneg px py)]; exact le_add_of_nonneg_right py)
  have q := (p.of_abs_le (abs_abs_sub_abs_le_abs_sub x y)).div l
  have id' : |x|-|y| = (K.sqrt |x| + K.sqrt |y|)*(K.sqrt |x|-K.sqrt |y|) := by
    rw [← sq_sub_sq,K.sq_sqrt (abs_nonneg _),K.sq_sqrt (abs_nonneg _)]
  rw [id',mul_div_cancel_left₀ _ l.ne_zero] at q
  exact q

theorem r_inv : Price (e-4*range s) ((t.keys.r₀ r)⁻¹ - (t'.keys.r₀ v)⁻¹) := by
  rw [m.fst.r_inv_eq,m.snd.r_inv_eq]
  exact (sqrt_lip m.fst.slope_size.2 m.slope).mono (by eprice [s.weight_pos])

theorem r_diff : Price (e-5*range s) (t.keys.r₀ r - t'.keys.r₀ v) := by
  rw [show t.keys.r₀ r - t'.keys.r₀ v =
    t.keys.r₀ r * t'.keys.r₀ v * ((t'.keys.r₀ v)⁻¹ - (t.keys.r₀ r)⁻¹) by
      kring [m.fst.r_ne,m.snd.r_ne]]
  exact ((m.fst.r_price.mul m.snd.r_price).mul m.r_inv.sub_symm).mono
    (by eprice [s.weight_pos])

theorem r_along : Along (e-5*range s) (-s.bandR) (t.keys.r₀ r) (t'.keys.r₀ v) :=
  ⟨m.fst.r_price,m.snd.r_price,m.r_diff.mono (by karith [m.nonneg])⟩

theorem r_inv_along :
    Along (e-5*range s) (-s.bandR) (t.keys.r₀ r)⁻¹ (t'.keys.r₀ v)⁻¹ :=
  ⟨m.fst.r_inv_price,m.snd.r_inv_price,m.r_inv.mono (by eprice [s.weight_pos])⟩

end Couple

/-! ## Playing the normalized column -/

namespace Piano

variable (t : Piano s)

def d (r : Reed) (z : K) := t.keys.d (t.tap r z)

theorem pin (r z) : t.keys.pin (t.tap r z) = (t.keys.r₀ r)⁻¹ • t.Y r z := by
  rw [Keyboard.pin,t.reed_tap,Y]

end Piano

theorem Scale.coord {R p} {f : K → MF} (h : Scale R p f) (X) :
    Scale R p (fun z => f z X) :=
  ⟨h.hol.apply X,fun hz => (h.price hz).apply X⟩

def slideDisc (s : Stage) := disc s.slideR (0 : K)

theorem slideScope : slideDisc s ⊆ scopeK s :=
  fun x p => (show Price s.slideR x from zone .zero p).mono (show range s ≤ _ by xpay s.weight_pos [])

namespace Hit

variable (h : Hit t w r z)
include h

theorem pin_ne : t.keys.pin (t.tap r z) ≠ 0 := by
  rw [t.pin]
  exact smul_ne_zero (inv_ne_zero h.r_ne) h.Y_ne

theorem retained {l} (syn : (t.tap r z).lab.Syn l) :
    Retained s t.keys w l (t.tap r z) :=
  h.toSetup.retained h.test h.price h.r_ne h.r_price syn

theorem pin_route :
    Route t.G s.bandR s.bandR (t.tap r z).lab (t.keys.pin (t.tap r z)) s.pinLoss :=
  ⟨(h.retained (.refl _)).pass,h.valid⟩

theorem sec :
    (t.G.answer (t.keys.pin (t.tap r z)) 0 1).2 = (t.d r z : KC) :=
  h.pin_route.impedance h.pin_ne

theorem X_clean :
    t.G.Clean (t.tap r z).lab (t.keys.pin (t.tap r z)) 0 1
      (t.keys.X (t.tap r z)) (t.d r z : KC) := by
  rw [← h.sec]
  exact h.pin_route.colClean h.pin_ne

theorem X_wide : Wide s.bandR (t.tap r z).lab (t.keys.X (t.tap r z)) :=
  (h.pin_route.col h.pin_ne).w

private theorem normalized :
    t.G.answer (t.keys.pin (t.tap r z)) 0 1 =
      (t.keys.r₀ r • t.C r z, (((t.keys.r₀ r)^2 * t.D r z : K) : KC)) := by
  have k := h.plays.amplitude h.valid h.r_ne
  rw [← t.pin] at k
  exact h.pin_route.identify k .zero

theorem X_eq : t.keys.X (t.tap r z) = t.keys.r₀ r • t.C r z :=
  congrArg Prod.fst h.normalized

theorem d_eq : t.d r z = (t.keys.r₀ r)^2 * t.D r z := by
  apply (KC.ofK_inj ..).mp
  rw [← h.sec,h.normalized]

theorem pin_small : Small s (t.keys.pin (t.tap r z)) := by
  rw [t.pin]; exact h.Y_small.scale _

theorem X_small : Small s (t.keys.X (t.tap r z)) := by
  rw [h.X_eq]; exact h.C_small.scale _

theorem pin_price : Price (-s.overhead) (t.keys.pin (t.tap r z)) := by
  rw [t.pin]
  exact (h.r_inv_price.smul h.Y_price).mono (by xpay s.weight_pos [])

theorem X_price : Price (-s.overhead) (t.keys.X (t.tap r z)) := by
  rw [h.X_eq]
  exact (h.r_price.smul h.C_price).mono (by xpay s.weight_pos [])

theorem d_price : Price (-s.bandR) (t.d r z) := by
  rw [h.d_eq]; exact (h.r_sq_price.mul h.D_price).mono (by karith)

theorem d_opp : t.keys.d (t.tap r z).opp = t.keys.d (t.tap r z) := by
  rw [← t.tap_opp]
  change t.d _ _ = t.d _ _
  rw [h.opp.d_eq,h.d_eq,h.r₀_opp,h.D_opp]

theorem pin_opp : t.keys.pin (t.tap r z).opp = bar (t.keys.pin (t.tap r z)) := by
  rw [← t.tap_opp,t.pin,t.pin,h.r₀_opp,h.Y_opp,bar_smul_K]

theorem X_opp : t.keys.X (t.tap r z).opp = bar (t.keys.X (t.tap r z)) := by
  rw [← t.tap_opp,h.opp.X_eq,h.X_eq,h.r₀_opp,h.C_opp,bar_smul_K]

theorem rev_pin : revF (t.keys.pin (t.tap r z)) = bar (t.keys.pin (t.tap r z)) := by
  rw [t.pin,revF_smul,bar_smul_K,h.rev_Y]

theorem rev_X (g : t.G.Reversible) :
    revF (t.keys.X (t.tap r z)) = bar (t.keys.X (t.tap r z)) := by
  rw [h.X_eq,revF_smul,bar_smul_K,h.rev_C g]

theorem pin_slide (δ) :
    t.keys.pin (t.keys.slide δ (t.tap r z)) = t.keys.modulate δ (t.keys.pin (t.tap r z)) := by
  rw [h.slide_tap,t.pin,t.pin,h.Y_add,modulate_eq,carry_scale]

theorem demod {δ} (p : Price (range s) δ) :
    t.keys.modulate (-δ) (t.keys.X (t.keys.slide δ (t.tap r z))) =
      carry (t.shift r z) (t.keys.r₀ r • t.U r (z+δ)) := by
  rw [h.slide_tap,(h.plus p).X_eq, ← t.carry_U,h.shift_add,modulate_eq,
    show (-δ,0) = -((δ,0) : K × K) by simp,Frame.lab_neg,carry_scale,carry_scale,
    carry_carry,neg_add_cancel_left]

theorem hol_X (X) :
    Hol (fun δ => t.keys.modulate (-δ) (t.keys.X (t.keys.slide δ (t.tap r z))) X)
      (scopeK s) := by
  let m : KM →ₗ[K] KM := {
    toFun := fun a => (t.shift r z).carrier X • a
    map_add' := fun _ _ => smul_add ..
    map_smul' := fun _ _ => smul_comm ..
  }
  exact (((Hol.const (t.keys.r₀ r)).smul
    (((h.scale_U.coord X).shift h.price).hol)).linear m).congr
      (fun _ p => congrFun (h.demod p).symm X)

end Hit

namespace Stand

variable (h : Stand t w r)
include h

theorem scale_d : Scale (range s) (-s.bandR) (t.d r) :=
  ⟨((Hol.const _).mul h.D_hol).congr (fun _ p => (h.hit p).d_eq.symm),
    fun p => (h.hit p).d_price⟩

theorem d_root : t.d r (t.loc r) = 0 := by
  rw [h.target.d_eq,h.D_root,mul_zero]

theorem slope_d (p : Price (range s) z) :
    slopeZ (t.d r) z = (t.keys.r₀ r)^2 * slopeZ (t.D r) z := by
  apply HasDifZ.difZ
  refine ((h.scale_D.has p).const_smul ((t.keys.r₀ r)^2)).congr ?_
  exact mem_nhdsZ.mpr ⟨_,fun _ hx => (h.hit (zone p hx)).d_eq.symm⟩

theorem slope_root : slopeZ (t.d r) (t.loc r) = polarity r := by
  rw [h.slope_d h.target.price, ← h.slope,h.r_mul]

omit h in
theorem pure_r (g : Stand (ideal s) w r) :
    (ideal s).keys.r₀ r = (K.sqrt |2*r.q*s.τ|)⁻¹ := by
  rw [Keyboard.r₀,g.pure_slope]

end Stand

namespace Hit

variable (h : Hit t w r z)
include h

theorem d' : t.keys.d' (t.tap r z) = slopeZ (t.d r) z := by
  simp only [Keyboard.d', h.slide_tap]
  exact (has_shift (h.scale_d.holAt h.price)).difZ

theorem hol_d : Hol (fun δ => t.keys.d (t.keys.slide δ (t.tap r z))) (scopeK s) := by
  simp only [h.slide_tap]
  exact (h.scale_d.shift h.price).hol

theorem slide_price {δ} (p : Price (range s) δ) :
    Price (-s.overhead) (t.keys.d (t.keys.slide δ (t.tap r z))) ∧
      Price (-s.overhead) (t.keys.X (t.keys.slide δ (t.tap r z))) := by
  rw [h.slide_tap]
  exact ⟨(h.plus p).d_price.mono (by xpay s.weight_pos []), (h.plus p).X_price⟩

variable {a : ℝ} (p : Price a (t.keys.bias (t.tap r z)))
include p

theorem d_linear :
    Price (2*a-3*range s) (t.d r z - polarity r * t.keys.bias (t.tap r z)) := by
  rw [h.bias] at p ⊢
  have q := h.scale_d.taylor h.price h.target.price p
  rw [h.d_root,h.slope_root,sub_zero,smul_eq_mul,mul_comm _ (polarity r)] at q
  exact q.mono (by eprice [s.weight_pos])

theorem d'_near :
    Price (a-3*range s) (t.keys.d' (t.tap r z) - polarity r) := by
  rw [h.d', ← h.slope_root]
  rw [h.bias] at p
  exact (h.scale_d.slope.lip h.price h.target.price p).mono (by eprice [s.weight_pos])

end Hit

theorem Stand.calibration (h : Stand t w r) :
    Calibration s t.keys r where
  play_iff _ := h.tuned_play h.test
  center := h.tuned
  root := by
    rw [← h.plain.pure_root]
    exact h.compare.root.mono (by xpay s.weight_pos [])
  slope := h.slope_close.mono (by xpay s.weight_pos [])
  slope_ne := h.slope_ne
  sign := h.sign
  d := by rw [h.center]; exact h.d_root
  deriv := by rw [h.center,h.target.d',h.slope_root]; rfl
  pos := h.r_pos
  factor := by
    rw [← h.plain.pure_r]
    exact h.compare.r_diff.mono (by xpay s.weight_pos [])
  opp := h.opp.test
  root_opp := h.root_opp
  slope_opp := h.slope_opp

theorem Setup.inversions (h : Setup t w) : Inversions s t.keys w where
  vacant hl _ hg cheap gap := h.vacant hl hg cheap gap
  retained {l} {i} hi ht := by
    rw [← h.tap_off (l.note i)]
    exact (h.note ht).retained (by rw [h.tap_off]; exact ⟨rfl,hi.twist⟩)

private theorem meter_rescale (u v : MF) {c : K} (ne : c ≠ 0) :
    meter (c⁻¹ • u) (c • v) = meter u v := by
  unfold meter
  rw [bar_smul_K]
  apply congrArg nint
  funext X
  simp only [Pi.smul_apply,EE.pair,Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,mul_smul_comm,inv_smul_smul₀ ne]

def Speed (t : Piano s) (n : Note) : Prop :=
  let it (u : MF) : MF := fun X => (KC.I * t.keys.t X) • u X
  listen (t.keys.X n) (t.G.L (it (t.keys.X n)) - it (t.G.L (t.keys.X n))) =
    (t.keys.d' n : KC)

namespace Hit

variable (h : Hit t w r z)
include h

theorem meter_close {b} (p : Price b z) (cap : b ≤ s.fy 0.49) (u) :
    Price (b-3*fee s) (meter (t.keys.pin (t.tap r z)) (t.keys.X (t.tap r z)) u -
      (s.clockRate u : KC)) := by
  have g := h.tapTone
  have k := h.Y_wide.sub g.dual
  have e := (price_pairings k.reg h.C_wide.reg (g.support k.within) (h.Y_close p cap)
    h.C_price).2.apply u
  have f := (price_pairings g.dual.reg (h.C_wide.reg.sub g.wave.reg)
    (g.support g.dual.within) g.price_dual (h.C_close p cap)).2.apply u
  rw [meter_sub_left,Pi.sub_apply] at e
  rw [meter_sub_right,Pi.sub_apply] at f
  rw [← g.analysis.meter]
  rw [t.pin,h.X_eq,meter_rescale _ _ h.r_ne]
  exact (e.mono (by eprice [s.weight_pos])).sub_trans (f.mono (by eprice [s.weight_pos]))

theorem playing (hn : s.Tuned (t.tap r z)) (speed : Speed t (t.tap r z)) :
    Playing s t.keys (t.tap r z) := by
  have p := h.off_price h.probeTap hn.near (by xpay s.weight_pos [])
  rw [h.off_tap] at p
  have cap : s.pinR-s.bandN ≤ s.fy 0.49 := by xpay s.weight_pos []
  exact {
    reed := by rw [t.reed_tap]; exact h.test
    bias := by
      rw [h.bias]
      exact (p.mono (by xpay s.weight_pos [])).sub (h.loc_price.mono (by xpay s.weight_pos []))
    pin_ne := h.pin_ne
    sec := h.sec
    clean := h.X_clean
    pin_wide := h.pin_route.slot
    X_wide := h.X_wide
    supported := fun X ne => ne.elim (h.pin_small X) (h.X_small X)
    pin_price := h.pin_price
    X_price := h.X_price
    pin_close := by
      rw [t.reed_tap,t.pin,← smul_sub]
      exact (h.r_inv_price.smul (h.Y_close p cap)).mono (by xpay s.weight_pos [])
    X_close := by
      rw [t.reed_tap,h.X_eq,← smul_sub]
      exact (h.r_price.smul (h.C_close p cap)).mono (by xpay s.weight_pos [])
    meter := fun u => (h.meter_close p cap u).mono (by xpay s.weight_pos [])
    taylor := fun hb => (h.d_linear hb).mono (by eprice [s.weight_pos])
    derivative := fun hb => (h.d'_near hb).mono (by eprice [s.weight_pos])
    speed := speed
    opp := tuned_opp hn
    d_opp := h.d_opp
    pin_opp := h.pin_opp
    X_opp := h.X_opp
    rev_pin := h.rev_pin
    rev_X := h.rev_X
    pin_slide := h.pin_slide
    hol_d := h.hol_d.mono slideScope
    hol_X := fun X => (h.hol_X X).mono slideScope
    hol_price := fun p => h.slide_price (slideScope p)
  }

end Hit

theorem pure_pin :
    (ideal s).keys.pin (s.baseNote r) = ((ideal s).keys.r₀ r)⁻¹ • s.dual (s.baseNote r) := by
  simpa only [pure_Y,Piano.ideal_tap_zero] using (ideal s).pin r 0

theorem Stand.pure_X (h : Stand (ideal s) w r) :
    (ideal s).keys.X (s.baseNote r) = (ideal s).keys.r₀ r • s.wave (s.baseNote r) := by
  simpa only [funext (fun X => (h.pure_C X).1),Piano.ideal_tap_zero] using h.zero.X_eq

def launch (n j : Note) (u : MF) : MF :=
  fun X => KC.phase ((n.b-j.b)*X 0 + (n.key-j.key)*X 3) • u X

theorem Piano.launch_eq (t : Piano s) (r z u) :
    launch (t.tap r z) (s.baseNote r) u = carry (t.shift r z) u := by
  rw [← t.shift_lab]
  funext X
  unfold launch carry
  congr 1
  symm
  change KC.phase (_ + (r.q-r.q)*_ + _) = _
  rw [sub_self,zero_mul,add_zero]
  rfl

theorem Hit.base_X (h : Hit t w r z) {b} (pz : Price (b-s.bandN) z) (cap : b ≤ s.fy 0.4) :
    Price (b-s.pinLoss) (t.keys.X (t.tap r z) -
      launch (t.tap r z) (s.baseNote r) ((ideal s).keys.X (s.baseNote r))) := by
  rw [t.launch_eq,h.plain.pure_X,h.X_eq, ← t.carry_U, ← carry_scale, ← carry_sub]
  have g := (h.base pz (by eprice [s.weight_pos,cap])).1
  apply price_carry
  apply Price.sub_trans (b:=t.keys.r₀ r • s.wave (s.baseNote r))
  · rw [← smul_sub]
    exact (h.r_price.smul g).mono (by eprice [s.weight_pos])
  · rw [← sub_smul]
    exact (h.toStand.compare.r_diff.smul h.tone.price_wave).mono
      ((sub_le_sub_right cap _).trans (by xpay s.weight_pos []))

theorem Setup.base_X (h : Setup t w) {n} (hn : s.Tuned n)
    {b} (p : Price b (s.Λ n)) (cap : b ≤ s.fy 0.4) :
    let j := s.baseNote (t.keys.reed n)
    Price (b-s.pinLoss) (t.keys.X n - launch n j ((ideal s).keys.X j)) := by
  have k := (h.note hn).base_X (h.off_price (probe hn) p
    (cap.trans (by xpay s.weight_pos []))) cap
  rw [h.tap_off] at k
  exact k

/-! ## Comparing normalized columns -/

namespace Chord

variable (m : Chord t t' w e r v z z')
include m

theorem pin :
    Price (e-6*range s) (t.keys.pin (t.tap r z) -
      carry (-((t'.tap v z').lab - (t.tap r z).lab)) (t'.keys.pin (t'.tap v z'))) := by
  rw [t.pin,t'.pin,carry_scale]
  exact (m.r_inv_along.smul ⟨m.one.Y_price,price_carry _ m.two.Y_price,
    m.slot.mono (by eprice [s.weight_pos])⟩).diff.mono (by eprice [s.weight_pos])

theorem X :
    Price (e-6*range s) (t.keys.X (t.tap r z) -
      carry (-((t'.tap v z').lab - (t.tap r z).lab)) (t'.keys.X (t'.tap v z'))) := by
  rw [m.one.X_eq,m.two.X_eq,carry_scale]
  exact (m.r_along.smul ⟨m.one.C_price,price_carry _ m.two.C_price,
    m.raw.1.mono (by eprice [s.weight_pos])⟩).diff.mono (by eprice [s.weight_pos])

theorem d :
    Price (e-6*range s) (t.keys.d (t.tap r z) - t'.keys.d (t'.tap v z')) := by
  change Price _ (t.d r z - t'.d v z')
  rw [m.one.d_eq,m.two.d_eq]
  exact (m.r_along.sq.mul ⟨m.one.D_price,m.two.D_price,
    m.raw.2.mono (by eprice [s.weight_pos])⟩).diff.mono (by eprice [s.weight_pos])

end Chord

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build
