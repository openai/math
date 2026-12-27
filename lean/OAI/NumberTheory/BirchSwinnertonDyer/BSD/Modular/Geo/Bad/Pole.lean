module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Scales
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects
import Mathlib.FieldTheory.RatFunc.Valuation

/-!
# Adding poles: projection, its Gauss test and chart parameters

For the resulting tame inertia relations on full-level Kummer classes,
see [`Bad.singer_geoF`](../Results.lean).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

namespace Pole

open scoped LocalIntAlgebra

variable {q : Nat.Primes} (S : Finset (kq q))

section Coordinate
variable {L : Type} [CommRing L] [Algebra ℂ L] {t : L}

def ac (x : kq q) : ℂ := (atPlace q).symm (teich x)

/-- Add poles at a finite set of residue centers. -/
def proj (t : L) : L :=
  t + ∑ x ∈ S, q.val^q.val * Ring.inverse (t - algebraMap ℂ L (ac x))^(q.val+1)

variable {M : Type} [CommRing M] [Algebra ℂ M]

omit [Algebra ℂ L] [Algebra ℂ M] in
lemma map_inverse {H : Type} [FunLike H L M] [RingHomClass H L M]
    (f : H) {x} (h : IsUnit x) : f (Ring.inverse x) = Ring.inverse (f x) := by
  apply (h.map f).mul_left_inj.mp
  rw [Ring.inverse_mul_cancel _ (h.map f), ← map_mul, Ring.inverse_mul_cancel _ h, map_one]

lemma proj_semi {H : Type} [FunLike H L M] [RingHomClass H L M]
    {f : H} {σ : Gq q} (hf : Above σ f) (hσ : σ ∈ Iq q) (ht : Projects t) :
    f (proj S t) = proj S (f t) := by
  rw [proj,map_add,map_sum,proj]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => ?_)
  have hx : atGal q σ (ac x) = ac x := by
    apply (atPlace q).injective
    rw [atPlace_atGal,ac,RingEquiv.apply_symm_apply,← teich_gq,kq.smul_Iq hσ]
  rw [map_mul,map_pow,map_natCast,map_pow,map_inverse f (ht.unit _),map_sub,hf _,hx]

lemma proj_map (f : L →ₐ[ℂ] M) (ht : Projects t) :
    f (proj S t) = proj S (f t) :=
  proj_semi S ((above_one q).mpr f.commutes) (Iq q).one_mem ht

open RatFunc in
private lemma proj_ne (c) : proj S X ≠ algebraMap ℂ (RatFunc ℂ) c := by
  classical
  let v := inftyValuation ℂ
  have hx : X ∉ v.integer := by
    rw [Valuation.mem_integer_iff,not_le]
    dsimp only [v]
    rw [inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact zero_lt_one
  have hc (a) : algebraMap ℂ (RatFunc ℂ) a ∈ v.integer := by
    by_cases h : a = 0
    · simp [h]
    · rw [Valuation.mem_integer_iff, Valuation.IsTrivialOn.eq_one a h]
  have hw (a) : Ring.inverse (X-algebraMap ℂ (RatFunc ℂ) a) ∈ v.integer := by
    have : X-algebraMap ℂ (RatFunc ℂ) a ∉ v.integer :=
      fun h => hx (by simpa using add_mem h (hc a))
    rw [Valuation.mem_integer_iff, not_le] at this
    rw [Ring.inverse_eq_inv,Valuation.mem_integer_iff,map_inv₀]
    exact inv_le_one_of_one_le₀ this.le
  rw [proj]
  intro h
  apply hx
  rw [eq_sub_of_add_eq h]
  exact v.integer.sub_mem (hc _) (v.integer.sum_mem (fun _ _ =>
    mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (hw _) _)))

lemma projects (ht : Projects t) : Projects (proj S t) := by
  apply ht.change
  obtain ⟨f,rfl,-⟩ := ht.2
  intro c
  have hX : Projects (RatFunc.X : RatFunc ℂ) := Projects.of
  rw [← proj_map S f hX,← f.commutes, ← map_sub]
  exact (sub_ne_zero.mpr (proj_ne S c)).isUnit.map f

end Coordinate

section Distance
variable {K : Type} [NormedField K] [NormedAlgebra (Cp q) K]

/-- Zoomed coordinate in the inner region. -/
@[expose] def zoom (x : kq q) (t : K) : K := (t - tl K x) / delta q K

@[expose] def Remote (t : K) : Prop := ∀ x ∈ S, 1 ≤ ‖t - tl K x‖
@[expose] def Far (t : K) : Prop := ∀ x ∈ S, ‖delta q K‖ < ‖t - tl K x‖

variable {S} {t : K} {x : kq q}

lemma Remote.far (h : Remote S t) : Far S t :=
  fun x hx => (delta_lt q K).trans_le (h x hx)

lemma zoom_le : ‖zoom x t‖ ≤ 1 ↔ ‖t - tl K x‖ ≤ ‖delta q K‖ := by
  rw [zoom,norm_div,div_le_one (norm_pos_iff.mpr (delta_ne q K))]

lemma not_far : ¬ Far S t ↔ ∃ x ∈ S, ‖zoom x t‖ ≤ 1 := by simp [Far,zoom_le]

variable [IsUltrametricDist K]

lemma remote_fresh (h : Fresh q t) (S : Finset (kq q)) : Remote S t :=
  fun _ _ => by rw [tl_teich]; exact h.sub_ge _

lemma remote_near (hx : ‖t - tl K x‖ < 1) (h : x ∉ S) : Remote S t := by
  have ht := (tl_red K x).congr (by rw [norm_sub_rev]; exact hx)
  intro y hy
  rw [← not_lt, ht.close (tl_red K y), (algebraMap (kq q) (Res K)).injective.eq_iff]
  exact ne_of_mem_of_not_mem hy h |>.symm

lemma fresh_inv : Fresh q t⁻¹ ↔ Fresh q t :=
  ⟨fun h => inv_inv t ▸ h.inv, Fresh.inv⟩

lemma fresh_pow {n : ℕ} (hn : 0 < n) : Fresh q (t^n) ↔ Fresh q t := by
  constructor
  · intro h
    have ht : ‖t‖ ≤ 1 := le_of_not_gt fun ht =>
      h.norm.not_gt (by rw [norm_pow]; exact one_lt_pow₀ ht hn.ne')
    rw [((red_self ht).pow n).fresh_iff q] at h
    exact fun e => h (e.pow _)
  · intro h
    rw [((red_self h.norm.le).pow n).fresh_iff q]
    exact h.res.pow hn

lemma fresh_translate {a : K} (hx : ‖a - tl K x‖ < 1) :
    Fresh q (a + t) ↔ Fresh q t := by
  have hpos := (teich_red x).le
  rw [tl_teich] at hx
  constructor
  · intro h
    apply (h.add (-teich x) (by rwa [norm_neg])).congr
    rw [map_neg]
    exact (show a + t + (-algebraMap _ K (teich x)) - t =
      a - algebraMap _ K (teich x) by abel) ▸ hx
  · intro h
    apply (h.add _ hpos).congr
    rw [norm_sub_rev, add_comm a t, add_sub_add_left_eq_sub]
    exact hx

end Distance

section Analysis
variable {K : Type} [NormedField K] [NormedAlgebra (Cp q) K]
  [Algebra ℂ K] [IsScalarTower ℂ (Cp q) K]

lemma ac_tl (x : kq q) : algebraMap ℂ K (ac x) = tl K x := by
  rw [← from_arch q K,ac,RingEquiv.apply_symm_apply,tl_teich]

lemma proj_formula (t : K) :
    proj S t = t + ∑ x ∈ S, (delta q K / (t - tl K x))^(q.val+1) := by
  rw [proj]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [ac_tl,Ring.inverse_eq_inv, div_eq_mul_inv,mul_pow,delta_pow]

variable {S} {t : K} {x : kq q}

lemma proj_erase [DecidableEq (kq q)] (hx : x ∈ S) :
    proj S t = proj (S.erase x) t + (zoom x t)⁻¹^(q.val+1) := by
  rw [proj_formula,proj_formula,zoom,inv_div,add_assoc,Finset.sum_erase_add _ _ hx]

variable [IsUltrametricDist K]

lemma Far.lt (h : Far S t) : ‖proj S t - t‖ < 1 := by
  rw [proj_formula,add_sub_cancel_left]
  refine Finset.sum_induction _ (fun x => ‖x‖ < 1) (fun _ _ => NA.add_lt) (by simp) ?_
  intro x hx
  rw [norm_pow]
  refine pow_lt_one₀ (norm_nonneg _) ?_ (Nat.succ_ne_zero _)
  rw [norm_div, div_lt_one ((norm_nonneg _).trans_lt (h x hx))]
  exact h x hx

lemma Far.fresh (h : Far S t) : Fresh q (proj S t) ↔ Fresh q t :=
  ⟨fun hf => hf.congr h.lt, fun hf => hf.congr (by rw [norm_sub_rev]; exact h.lt)⟩

lemma fresh_proj (ht : Fresh q t) : Fresh q (proj S t) :=
  (remote_fresh ht S).far.fresh.mpr ht

lemma erase_near [DecidableEq (kq q)] (h : ‖t - tl K x‖ < 1) :
    ‖proj (S.erase x) t - tl K x‖ < 1 := by
  have hr : Remote (S.erase x) t := remote_near h (Finset.notMem_erase _ _)
  rw [← sub_add_sub_cancel _ t]
  exact NA.add_lt hr.far.lt h

lemma fresh_near (hx : x ∈ S) (h : ‖t - tl K x‖ < 1) :
    Fresh q (proj S t) ↔ Fresh q (zoom x t) := by
  classical
  rw [proj_erase hx, fresh_translate (erase_near h), fresh_pow (Nat.succ_pos _),fresh_inv]

end Analysis

variable {L : Type} [CommRing L] [Algebra ℂ L] {t : L} {S} {v : Widget q L}

lemma gauss (ht : Projects t) (hv : v.Gauss t) :
    v.Gauss (proj S t) := by
  rw [Widget.gauss_pt,proj_map S _ ht]
  exact fresh_proj hv.fresh

lemma tail (ht : Projects t) (h : v.Gauss (proj S t)) (hv : ¬ v.Gauss t) :
    ∃ x ∈ S, Fresh q (zoom x (v.pt t)) := by
  rw [Widget.gauss_pt,proj_map S _ ht] at h
  rw [Widget.gauss_pt] at hv
  obtain ⟨x,hx,hz⟩ := not_far.mp (fun hf : Far S (v.pt t) => hv (hf.fresh.mp h))
  exact ⟨x,hx,(fresh_near hx ((zoom_le.mp hz).trans_lt (delta_lt q _))).mp h⟩

end Pole

/-! ## Parameters over spots -/

open scoped LocalIntAlgebra PowerSeries

variable {q : Nat.Primes} {s : Shape q}

lemma read_tl (P : s.Point) (x : kq q) :
    P.readout (tl s.R x) = tl (ProbeField q) x := by
  rw [Shape.Point.readout_eval,tl_map,tl_val]

lemma read_theta (P : s.Point) :
    P.readout (theta q s.R) = theta q (ProbeField q) := by
  rw [Shape.Point.readout_eval,theta_map,theta_val]

lemma read_delta (P : s.Point) :
    P.readout (delta q s.R) = delta q (ProbeField q) := by
  rw [Shape.Point.readout_eval,delta_map,delta_val]

variable (s) in
lemma side_theta (b) :
    s.side b (theta q s.R) = 0 := by
  have h := (theta_local q (ballCp q))
  rw [← theta_alg,s.side_const]
  rw [(red_int _).lt.mp (LocalInt.mem_maximalIdeal_iff.mp h),map_zero]

variable (s) in
lemma side_delta (b) :
    s.side b (delta q s.R) = 0 := by
  rw [delta,map_pow,side_theta,zero_pow (DL.d_pos q).ne']

variable (s) in
lemma side_tl (b) (x : kq q) :
    s.side b (tl s.R x) = PowerSeries.C x := by
  rw [← tl_alg,s.side_const]
  congr 1
  exact (red_int _).unique (teich_red x) (by rw [tl_val,tl_teich]; rfl)

variable (s) in
lemma center_tl (x : kq q) : s.center (tl s.R x) = x := by
  rw [← s.center_side (Classical.ofNonempty),side_tl,PowerSeries.constantCoeff_C]

namespace Pole

/-- Reduction nonconstant on each side. -/
def Moves (w : s.R) : Prop :=
  ∀ b c, s.side b w ≠ PowerSeries.C c

variable {w : s.R}

lemma moves (h : s.Parameter w) : Moves w := by
  intro b c he
  have hc := s.center_side b w
  rw [he,PowerSeries.constantCoeff_C,h.center] at hc
  exact h.side b (by rw [he,hc,map_zero])

lemma Moves.ne (h : Moves w) (b) : s.side b w ≠ 0 := by simpa using h b 0

lemma Moves.add (h : Moves w) (x : kq q) : Moves (w + tl s.R x) := by
  intro b c he
  rw [map_add,side_tl] at he
  exact h b (c-x) (by rw [map_sub,← he,add_sub_cancel_right])

lemma Moves.pow (h : Moves w) {n : ℕ} (hn : 0 < n) : Moves (w ^ n) := by
  intro b c he
  rw [map_pow,← PowerSeries.algebraMap_eq] at he
  have hi : IsIntegral (kq q) (s.side b w) :=
    IsIntegral.of_pow hn (by rw [he]; exact isIntegral_algebraMap)
  obtain ⟨d,hd⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := kq q) |>.2
    (⟨_,hi⟩ : integralClosure (kq q) (kq q)⟦X⟧)
  exact h b d (by rw [← PowerSeries.algebraMap_eq]; exact congrArg Subtype.val hd.symm)

variable {P : s.Point} {i : Spot q}

/-- A bounded lift with nonconstant reduction. -/
lemma param_of_moves (h : Moves w) (hi : Near i (P.readout w)) :
    Param P (i.coord (P.readout w)) := by
  obtain ⟨x,rfl⟩ := hi.finite (P.red w).le
  refine Param.of hi.small (w - tl s.R x) ?_ (fun b => ?_)
  · rw [map_sub,read_tl,tl_teich,Spot.coord_some]
  · rw [map_sub,side_tl]
    exact sub_ne_zero.mpr (h b _)

lemma Moves.plus (h : Moves w) {v} (hv : ∀ b, ∃ c, s.side b v = PowerSeries.C c) :
    Moves (v+w) := by
  intro b c he
  obtain ⟨d,hd⟩ := hv b
  exact h b (c-d) (by rw [map_sub,← he,map_add,hd,add_sub_cancel_left])

lemma Moves.inv (h : Moves w) (hunit : IsUnit w) : Moves (Ring.inverse w) := by
  intro b c he
  have hu : PowerSeries.C c * s.side b w = 1 := by
    rw [← he,← map_mul,Ring.inverse_mul_cancel _ hunit,map_one]
  have hc : c ≠ 0 := by rintro rfl; simp at hu
  apply h b (c⁻¹)
  rw [← one_mul (s.side b w), ← PowerSeries.C.map_one,
    ← inv_mul_cancel₀ hc,map_mul,mul_assoc,hu,mul_one]

lemma param_pole (h : Moves w) {v} (hv : ∀ b, ∃ c, s.side b v = PowerSeries.C c)
    (hne : P.readout w ≠ 0)
    (hi : Near i (P.readout v + (P.readout w)⁻¹)) :
    Param P (i.coord (P.readout v + (P.readout w)⁻¹)) := by
  by_cases hu : IsUnit w
  · rw [← Ring.inverse_eq_inv,← map_inverse P.readout hu,← map_add] at hi ⊢
    exact param_of_moves ((h.inv hu).plus hv) hi
  have hz := not_not.mp (mt (s.center_ne (x := w)).mp hu)
  have hw : ‖P.readout w‖ < 1 := (read_small P _).mpr hz
  have ht : 1 < ‖(P.readout w)⁻¹‖ := by
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hne)).mpr hw
  have he : i = none := hi.infinity (by
    rwa [NA.eq (by rw [add_sub_cancel_right]; exact (P.red v).le.trans_lt ht)])
  subst i
  have hvw : IsUnit (v * w + 1) := s.center_ne.mp (by rw [map_add,map_mul,hz]; simp)
  refine Param.of hi.small (w * Ring.inverse (v*w+1)) ?_ (fun b => ?_)
  · rw [map_mul,map_inverse _ hvw,Ring.inverse_eq_inv,map_add,map_mul,map_one,
      Spot.coord_none, ← div_eq_mul_inv]
    rw [← inv_div,add_div,mul_div_cancel_right₀ _ hne,one_div]
  · rw [map_mul]
    exact mul_ne_zero (h.ne b) (hvw.ringInverse.map (s.side b)).ne_zero

variable {S : Finset (kq q)} {t : ProbeField q}

/-- Lifting the correction when all terms are small in this sense. -/
lemma error (h : ∀ x ∈ S, ∃ v, P.readout v = (t - tl (ProbeField q) x)⁻¹) :
    ∃ e, proj S t = P.readout e + t ∧ ∀ b, s.side b e = 0 := by
  choose! v hv using h
  refine ⟨∑ x ∈ S, (delta q s.R * v x)^(q.val+1), ?_,fun b => ?_⟩
  · rw [proj_formula,map_sum,add_comm]
    refine congrArg (· + t) (Finset.sum_congr rfl fun x hx => ?_)
    rw [map_pow,map_mul,read_delta,hv x hx,div_eq_mul_inv]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [map_pow,map_mul,side_delta,zero_mul,zero_pow (Nat.succ_ne_zero _)]

lemma Remote.error (h : Remote S t) {v} (hv : t = P.readout v) :
    ∃ e, proj S t = P.readout e + t ∧ ∀ b, s.side b e = 0 := by
  refine Pole.error (fun x hx => ⟨Ring.inverse (v - tl s.R x),?_⟩)
  have hu : IsUnit (v - tl s.R x) :=
    (read_unit P _).mp ((P.red _).le.antisymm (by rw [map_sub,read_tl,←hv]; exact h x hx))
  rw [map_inverse _ hu,map_sub,read_tl,← hv,Ring.inverse_eq_inv]

lemma error_inf (h : 1 < ‖t‖) {v} (hv : P.readout v = t⁻¹) :
    ∃ e, proj S t = P.readout e + t ∧ ∀ b, s.side b e = 0 := by
  have hz : s.center v = 0 :=
    (read_small P _).mp (by rw [hv,norm_inv]; exact inv_lt_one_of_one_lt₀ h)
  apply error
  intro x _
  have hu : IsUnit (1 - tl s.R x * v) := s.center_ne.mp (by rw [map_sub,map_mul,hz]; simp)
  have ht : t ≠ 0 := norm_pos_iff.mp (one_pos.trans h)
  refine ⟨v * Ring.inverse (1 - tl s.R x * v), ?_⟩
  rw [map_mul,map_inverse _ hu,map_sub,map_one,map_mul,hv,read_tl,Ring.inverse_eq_inv,
    ← mul_inv, mul_comm t,sub_mul,mul_assoc,inv_mul_cancel₀ ht,one_mul,mul_one]

lemma Remote.near (h : Remote S t) (hi : Near i (proj S t)) : Near i t :=
  hi.congr h.far.lt

lemma Remote.param (h : Remote S t) (hi : Near i (proj S t))
    (ht : Param P (i.coord t)) : Param P (i.coord (proj S t)) := by
  obtain ⟨f,hf,he⟩ := ht
  cases i with
  | none =>
    have hi' : 1 < ‖t‖ := h.near hi
    obtain ⟨e,heq,he0⟩ := error_inf (S := S) hi' he
    rw [Spot.coord_none] at he
    have heq' : proj S t = P.readout e + (P.readout f)⁻¹ := by rw [he,inv_inv,heq]
    have hne : P.readout f ≠ 0 := by
      rw [he]; exact inv_ne_zero (norm_pos_iff.mp (one_pos.trans hi'))
    rw [heq'] at hi ⊢
    exact param_pole (moves hf) (fun b => ⟨0,by rw [he0,map_zero]⟩) hne hi
  | some x =>
    have ht : t = P.readout (f + tl s.R x) := by
      rw [map_add,read_tl,he,Spot.coord_some,tl_teich,sub_add_cancel]
    obtain ⟨e,heq,he0⟩ := h.error ht
    refine Param.of hi.small (e+f) ?_ (fun b => ?_)
    · rw [map_add,he,heq,Spot.coord_some,Spot.coord_some,add_sub_assoc]
    · rw [map_add,he0,zero_add]; exact hf.side b

variable {x : kq q}

lemma moves_edge {r} (he : w * r = delta q s.R)
    (hw : s.center w = 0) (hr : s.center r = 0)
    (hasSide : ∀ b, s.side b w ≠ 0 ∨ s.side b r ≠ 0) :
    Moves (w + r^(q.val+1)) := by
  refine moves ⟨by rw [map_add,map_pow,hw,hr,zero_pow (Nat.succ_ne_zero _),zero_add],
    fun b => ?_⟩
  rw [map_add,map_pow]
  have h : s.side b w * s.side b r = 0 := by rw [← map_mul,he,side_delta]
  rcases hasSide b with ha | ha
  · rw [(mul_eq_zero.mp h).resolve_left ha,zero_pow (Nat.succ_ne_zero _),add_zero]
    exact ha
  · rw [(mul_eq_zero.mp h).resolve_right ha,zero_add]
    exact pow_ne_zero _ ha

lemma param_edge (hx : x ∈ S) (hi : Near i (proj S t)) {r} (he : w * r = delta q s.R)
    (hw : s.center w = 0) (hr : s.center r = 0)
    (hasSide : ∀ b, s.side b w ≠ 0 ∨ s.side b r ≠ 0)
    (heq : P.readout w = t - tl (ProbeField q) x) :
    Param P (i.coord (proj S t)) := by
  classical
  have hnear : ‖t - tl (ProbeField q) x‖ < 1 := by rw [← heq,read_small]; exact hw
  have ht : t = P.readout (w+tl s.R x) := by rw [map_add,heq,read_tl,sub_add_cancel]
  obtain ⟨e,herr,h0⟩ := (remote_near hnear (Finset.notMem_erase x S)).error ht
  have hz : (zoom x t)⁻¹ = P.readout r := by
    have hmul : P.readout w * P.readout r = delta q (ProbeField q) := by
      rw [← map_mul,he,read_delta]
    rw [zoom,← heq,inv_div,← hmul,mul_div_cancel_left₀ _
      (left_ne_zero_of_mul (hmul.trans_ne (delta_ne q _)))]
  have hs : proj S t = P.readout (e+(w+r^(q.val+1)+tl s.R x)) := by
    rw [proj_erase hx,herr,hz,ht,map_add,map_add,map_add,map_add,map_pow]
    abel
  rw [hs] at hi ⊢
  exact param_of_moves (((moves_edge he hw hr hasSide).add x).plus
    (fun b => ⟨0,by rw [h0,map_zero]⟩)) hi

lemma param_inner (hx : x ∈ S) (hi : Near i (proj S t)) (hne : zoom x t ≠ 0)
    (hm : Moves w) (h : P.readout w = zoom x t) :
    Param P (i.coord (proj S t)) := by
  classical
  have hnear : ‖t - tl (ProbeField q) x‖ < 1 :=
    (zoom_le.mp (h ▸ (P.red w).le)).trans_lt (delta_lt q _)
  have ht : t = P.readout (w * delta q s.R + tl s.R x) := by
    rw [map_add,map_mul,h,zoom,read_delta,read_tl,div_mul_cancel₀ _ (delta_ne q _),sub_add_cancel]
  obtain ⟨e,herr,h0⟩ := (remote_near hnear (Finset.notMem_erase x S)).error ht
  have hs : proj S t = P.readout (e + (w * delta q s.R + tl s.R x))
      + (P.readout (w^(q.val+1)))⁻¹ := by
    rw [proj_erase hx,herr,map_pow,h,inv_pow,map_add,← ht]
  rw [hs] at hi ⊢
  refine param_pole (hm.pow (Nat.succ_pos _)) (fun _ => ⟨x,?_⟩)
    (by rw [map_pow,h]; exact pow_ne_zero _ hne) hi
  rw [map_add,map_add,map_mul,h0,side_delta,side_tl,mul_zero,zero_add,zero_add]

/-- Selection of a region over a projection spot. -/
lemma regions (hi : Near i (proj S t)) :
    (Remote S t ∧ Near i t ∧ ∀ x ∈ S, i ≠ some x) ∨
    ∃ x ∈ S, ‖t - tl (ProbeField q) x‖ < 1 ∧
      (‖delta q (ProbeField q)‖ < ‖t - tl (ProbeField q) x‖ ∨
        ∃ y, Near (some y) (zoom x t)) := by
  by_cases h : Remote S t
  · refine .inl ⟨h,h.near hi,?_⟩
    rintro x hx rfl
    exact (h x hx).not_gt (by rw [tl_teich]; exact h.near hi)
  rw [Remote] at h
  push Not at h
  obtain ⟨x,hx,hnear⟩ := h
  refine .inr ⟨x,hx,hnear,or_iff_not_imp_left.mpr fun hz => ?_⟩
  exact Near.exists_some (zoom_le.mpr (not_lt.mp hz))
    (fun hf => hi.not_fresh ((fresh_near hx hnear).mpr hf))

end Pole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
