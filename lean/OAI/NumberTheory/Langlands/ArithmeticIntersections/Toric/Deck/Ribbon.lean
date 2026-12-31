module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Carry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Invoiced.Invoice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandShape
import OAI.NumberTheory.Langlands.RootDiscrMono

/-!
# Age fees

After invoicing, exact age level fees per color, in a band.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}
open Price

class Issued (M : Press g τ) : Prop extends Powered M where
  invoice : M.Invoiced

lemma invoice (M : Press g τ) [Issued M] : M.Invoiced := Issued.invoice

def ν (I : Band) := I.moment / I.len

lemma ν_pos (I : Band) : 0 < ν I :=
  div_pos I.moment_pos I.len_pos

lemma ν_mul (I : Band) : ν I * I.len = I.moment :=
  div_mul_cancel₀ _ I.len_pos.ne'

lemma rate_nn (F : GField) (I : Band) : 0 ≤ rate F I.len :=
  add_nonneg (div_nonneg (Real.log_nonneg (one_le_rootDiscr F)) (by norm_num))
    (mul_nonneg (by norm_num) (Real.log_nonneg ((le_div_iff₀ I.len_pos).mpr
      (by linarith [I.len_le]))))

lemma rate_le (F : GField) (I : Band) : bandRate F I.len ≤ rate F I.len :=
  bandRate_upper F I.len_pos (by linarith [I.len_le])

def Ahead (W : Width g) (F : GField) (I : Band) (h : ℝ) : Prop :=
  h * I.len < W.w * F.d

lemma Ahead.fits (e : Ahead W F I h) : Fits W F I h :=
  le_of_lt e

lemma Ahead.mono {u} (e : Ahead W F I h) (le : u ≤ h) : Ahead W F I u :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right le I.len_pos.le) e

lemma Ahead.wider {V : Width g} (e : Ahead W F I h) (le : W.w ≤ V.w) : Ahead V F I h :=
  lt_of_lt_of_le e (by gcongr)

def bin (c : F.G) (I : Band) {h : ℝ} (hh : 0 < h) : Bin F where
  x := I.lo
  y := I.hi
  g := c
  h := h
  xy := I.lt
  narrow := I.short
  h_pos := hh

variable [Issued M]

lemma rect_paid : Paid M (rect M W a c I h) := by
  have H : M.h (rect M W a c I h) < ⊤ := (power M).slot_fin profile_step
  intro e
  simp [Engine.h,e] at H

lemma rect_fee (e : Ahead W F I h) :
    fee M (rect M W a c I h) =
      area a * (max h 0 * I.moment) * (W.w + max h 0 * bandRate F I.len) := by
  rcases le_or_gt h 0 with hh|hh
  · simp [rect_bot hh,max_eq_right hh]
  apply EReal.coe_eq_coe_iff.mp
  rw [← rect_paid.h, max_eq_left hh.le]
  have le : (profile c I h).mass < W.w := by
    rw [profile_mass,max_eq_left hh.le]
    exact (div_lt_iff₀ (d_pos F)).mpr e
  exact (invoice M).band _ _ (bin c I hh) le

lemma bandRate_lower (M : Press g τ) [Issued M] (F : GField) (I : Band) :
    -I.len ≤ bandRate F I.len := by
  by_contra! lt
  obtain ⟨w,le,lt⟩ := exists_between (show I.len < -bandRate F I.len by linarith)
  let W := (frame g).width w
  have hw := I.len_pos.trans le
  have e : Ahead W F I 1 := by
    have hf : (1:ℝ) ≤ F.d := by exact_mod_cast F.d_pos
    rw [Ahead, OrdFrame.width_w hw.le, one_mul]
    exact le.trans_le (le_mul_of_one_le_right hw.le hf)
  have hh := fee_nonneg (A := rect M W 1 (1 : F.G) I 1)
  rw [rect_fee e, OrdFrame.width_w hw.le, max_eq_left zero_le_one,
    one_mul, one_mul] at hh
  exact hh.not_gt (mul_neg_of_pos_of_neg
    (mul_pos (area_pos (fun _ => one_pos)) I.moment_pos) (by linarith))

lemma rect_fee_le {u} (e : Fits W F I u) (le : u ≤ h) :
    fee M (rect M W a c I u) ≤
      rk (rect M W a c I u) * (ν I * (W.w + h * rate F I.len)) := by
  rw [rect_rank e]
  rcases le_or_gt u 0 with hu|hu
  · simp [rect_bot hu, max_eq_right hu]
  rw [max_eq_left hu.le]
  have core : fee M (rect M W a c I u) ≤
      area a * (u * I.moment) * (W.w + u * rate F I.len) := by
    rw [← EReal.coe_le_coe_iff, ← rect_paid.h]
    exact (invoice M).band_upper _ _ (bin c I hu)
  calc
    _ ≤ area a * (u * I.moment) * (W.w + h * rate F I.len) := by
      have nn : 0 ≤ area a * (u * I.moment) :=
        mul_nonneg (axes a).nonneg (mul_nonneg hu.le I.moment_pos.le)
      exact core.trans (by gcongr; exact rate_nn ..)
    _ = _ := by rw [← ν_mul]; ring

lemma rect_delta {u v} (hh : 0 ≤ h) (e : Ahead W F I h) (le : u ≤ v) (hv : v ≤ h) :
    let x := rect M W a c I u
    let y := rect M W a c I v
    (rk y - rk x) * (ν I * (W.w - 2 * h * I.len)) ≤ fee M y - fee M x ∧
    fee M y - fee M x ≤ (rk y - rk x) * (ν I * (W.w + 2 * h * rate F I.len)) := by
  intro x y
  have eq : fee M y - fee M x =
      (rk y - rk x) * (ν I * (W.w + (max v 0 + max u 0) * bandRate F I.len)) := by
    rw [rect_fee (e.mono hv), rect_fee (e.mono (le.trans hv)),
        rect_rank (e.mono hv).fits, rect_rank (e.mono (le.trans hv)).fits, ← ν_mul]
    ring
  have nn : 0 ≤ rk y - rk x := sub_nonneg.mpr <| rk_mono (rect_mono le_rfl le)
  have ns := (ν_pos I).le
  have ne : 0 ≤ max v 0 + max u 0 := add_nonneg (le_max_right ..) (le_max_right ..)
  have ha : max v 0 + max u 0 ≤ 2*h := by
    rw [two_mul]; exact add_le_add (max_le hv hh) (max_le (le.trans hv) hh)
  rw [eq]
  have lo := mul_le_mul_of_nonneg_left (bandRate_lower M F I) ne
  have lo' := mul_le_mul_of_nonneg_right ha I.len_pos.le
  have hi := mul_le_mul_of_nonneg_left (rate_le F I) ne
  have hi' := mul_le_mul_of_nonneg_right ha (rate_nn F I)
  constructor <;> gcongr 2 <;> linarith

open Set Filter _root_.Topology

lemma rect_cont (e : Fits W F I h) :
    ContinuousOn (rect M W a c I) (Iic h) := by
  let f := rect M W a c I
  have cf : ContinuousOn (fun t => rk (f t)) (Iic h) :=
    ContinuousOn.congr (by fun_prop)
      (show EqOn (fun t => rk (f t)) (fun t => area a * (max t 0 * I.len)) _ from
        fun _ hu => rect_rank (e.mono hu))
  have he (t u) : dist (f t) (f u) = dist (rk (f t)) (rk (f u)) := by
    wlog le : t ≤ u generalizing t u
    · rw [dist_comm, this u t (le_of_not_ge le), dist_comm]
    have hy := rect_mono (M := M) (W := W) (a := a) (c := c) (I := I) le_rfl le
    rw [dist_eq_rdist,rdist_of_le hy, dist_comm,Real.dist_eq,abs_of_nonneg]
    exact sub_nonneg.mpr (rk_mono hy)
  intro t ht
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  change Tendsto (fun u => dist (f u) (f t)) _ _
  simp_rw [he]
  exact tendsto_iff_dist_tendsto_zero.mp (cf t ht)

lemma uniform_rect (M : Press g τ) [Issued M] (a : Vec g) (c : F.G)
    (hh : 0 ≤ h) (e : Ahead W F I h) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ t, t ≤ h → ∀ A, Paid M A →
      fee M (rect M W a c I t) ≤ fee M A + ε + K * rdist (rect M W a c I t) A := by
  have cx : ContinuousOn (rect M W a c I) (Icc 0 h) :=
    (rect_cont e.fits).mono fun _ ht => ht.2
  have cf : ContinuousOn (fun t => fee M (rect M W a c I t)) (Icc 0 h) :=
    ContinuousOn.congr
      (show ContinuousOn (fun t => area a * (max t 0 * I.moment) *
        (W.w + max t 0 * bandRate F I.len)) _ by fun_prop)
      (fun _ ht => rect_fee (e.mono ht.2))
  obtain ⟨K, k⟩ := compact_minorant isCompact_Icc cx cf (fun _ _ => rect_paid) hε
  refine ⟨K, fun t ht A p => ?_⟩
  rw [← dist_eq_rdist]
  rcases le_total 0 t with nt|nt
  · exact k t ⟨nt,ht⟩ A p
  · have := k 0 ⟨le_rfl,hh⟩ A p
    rwa [rect_bot le_rfl, ← rect_bot nt] at this

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

/-!
## Fees in coordinate frame

Lower sets decompose exactly as finite sums across any mesh, by the row
bus. The staircase fees satisfy increment bounds by the explicit age
formula. For convergence of fees we need particular care since fee is
only lower semicontinuous. Work in strict-fit so age fees are continuous.
After decomposition, amplify each component back to full size. Thus the
compactness estimate near constant ages applies uniformly despite shrinking
component size. See `toric:coordinate`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}
open Mesh Price
open Filter _root_.Topology
variable {m : ℕ} {f q : Vec g → ℝ} [Issued M]

lemma stair_coord (ha : Pos a) (e : Fits W F I h) (p : Drop a h f) (m : ℕ) :
    Paid M (stair M W a c I zeroMark m f) ∧
    fee M (stair M W a c I zeroMark m f) ≤
      rk (stair M W a c I zeroMark m f) * (ν I * (W.w + h * rate F I.len)) := by
  rw [stair_array ha e p, Bus.rank_fill, Finset.sum_mul]
  unfold array
  refine (Bus.fee_fill _ _ _ (fun _ _ => rect_paid)).imp_right (fun eq => ?_)
  rw [eq]
  exact Finset.sum_le_sum fun j _ => rect_fee_le (p.hi e ha j) (p.cap (hi_depth ha j))

lemma low_coord (ha : Pos a) (e : Fits W F I h) (p : Drop a h f) :
    Paid M (low M W a c I zeroMark f) ∧
    fee M (low M W a c I zeroMark f) ≤
      rk (low M W a c I zeroMark f) * (ν I * (W.w + h * rate F I.len)) :=
  paid_bound (stair_limit ha (zeroMark_over F) e p)
    ((continuous_rk.continuousAt.tendsto.comp
      (stair_limit ha (zeroMark_over F) e p)).mul_const _)
    (.of_forall (stair_coord ha e p))

private lemma component (ha : Pos a) (t K ε : ℝ)
    (hk : ∀ A, Paid M A → fee M (rect M W a c I t) ≤
      fee M A + ε + K * rdist (rect M W a c I t) A)
    (U : Cut M W (Mesh.span m a) F) (hu : Paid M U) :
    let r := rect M W (Mesh.span m a) c I t
    fee M r ≤ fee M U + ε / Fintype.card (Mesh.Grid g m) + K * rdist r U := by
  obtain ⟨p,x⟩ := (mesh W F ha m).fee_fill Finset.univ (fun _ => U) (fun _ _ => hu)
  have w := hk _ p
  rw [x, ← array_rect (m := m) ha, Bus.rdist_fill] at w
  unfold array at w
  rw [(Bus.fee_fill _ _ _ (fun _ _ => rect_paid)).2] at w
  simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at w
  intro r
  have n : (0:ℝ) < Fintype.card (Mesh.Grid g m) := by positivity
  apply le_of_mul_le_mul_left _ n
  refine w.trans ?_
  apply le_of_eq
  field_simp
  ring

lemma coord_limit (ha : Pos a) (hh : 0 ≤ h) (e : Ahead W F I h) (p : Drop a h f) :
    Tendsto (fun m => fee M (stair M W a c I zeroMark m f)) atTop
      (𝓝 (fee M (low M W a c I zeroMark f))) := by
  let x := low M W a c I zeroMark f
  let y (m) := stair M W a c I zeroMark m f
  have lim : Tendsto y atTop (𝓝 x) := stair_limit ha (zeroMark_over F) e.fits p
  have px : Paid M x := (low_coord ha e.fits p).1
  rw [tendsto_order]
  constructor
  · exact fun _ lt => (lim.eventually (high_fee px lt)).mono fun m hm =>
      hm (stair_coord ha e.fits p m).1
  intro b (hb : fee M x < b)
  obtain ⟨ε,hε,le⟩ : ∃ ε > 0, fee M x + ε < b :=
    ⟨(b-fee M x)/2, by linarith, by linarith⟩
  obtain ⟨K,hk⟩ := uniform_rect M a c hh e hε
  have ev : ∀ᶠ m in atTop,
      fee M x + ε + K * rdist (y m) x < b := by
    simp_rw [← dist_eq_rdist]
    exact (((tendsto_iff_dist_tendsto_zero.mp lim).const_mul K).const_add _).eventually
      (gt_mem_nhds (by simpa using le))
  filter_upwards [ev] with m em
  refine lt_of_le_of_lt ?_ em
  let u (j) := ((array M W F ha m).out j).push x
  have d (j) : Paid M (u j) := px.push _
  change fee M (y m) ≤ _
  have xeq : x = (array M W F ha m).fill Finset.univ u := array_low ha e.fits p m
  rw [xeq,show y m = _ from stair_array ha e.fits p,
    Bus.rdist_fill,Finset.mul_sum]
  unfold array
  rw [(Bus.fee_fill _ _ _ (fun _ _ => rect_paid)).2,(Bus.fee_fill _ _ u (fun _ _ => d _)).2]
  have n : (0:ℝ) < Fintype.card (Mesh.Grid g m) := by positivity
  have eq : ε = ∑ _ : Mesh.Grid g m, ε / Fintype.card (Mesh.Grid g m) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  rw [eq,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ =>
    component ha _ _ _ (hk _ (p.cap (hi_depth ha j))) (u j) (d j)

/-- Increment bounds from age's affine+quadratic formula. -/
lemma coord_delta (ha : Pos a) (hh : 0 ≤ h) (e : Ahead W F I h)
    (p : Drop a h f) (pq : Drop a h q) (hfg : ∀ y, Depth a y → f y ≤ q y) :
    let x := low M W a c I zeroMark f
    let y := low M W a c I zeroMark q
    (rk y - rk x) * (ν I * (W.w - 2 * h * I.len)) ≤ fee M y - fee M x ∧
    fee M y - fee M x ≤ (rk y - rk x) * (ν I * (W.w + 2 * h * rate F I.len)) := by
  intro x y
  let s m := stair M W a c I zeroMark m
  have lim : Tendsto (fun m => rk (s m q) - rk (s m f)) atTop (𝓝 (rk y - rk x)) :=
    (continuous_rk.continuousAt.tendsto.comp
      (stair_limit ha (zeroMark_over F) e.fits pq)).sub
      (continuous_rk.continuousAt.tendsto.comp (stair_limit ha (zeroMark_over F) e.fits p))
  have lim' : Tendsto (fun m => fee M (s m q) - fee M (s m f)) atTop
      (𝓝 (fee M y - fee M x)) :=
    (coord_limit ha hh e pq).sub (coord_limit ha hh e p)
  refine ⟨le_of_tendsto_of_tendsto' (lim.mul_const _) lim' (fun m => ?_),
    le_of_tendsto_of_tendsto' lim' (lim.mul_const _) (fun m => ?_)⟩
  all_goals
    dsimp only [s]
    rw [stair_array ha e.fits p, stair_array ha e.fits pq, Bus.rank_fill, Bus.rank_fill]
    unfold array
    rw [(Bus.fee_fill _ _ _ (fun _ _ => rect_paid)).2,
      (Bus.fee_fill _ _ _ (fun _ _ => rect_paid)).2,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
  · exact (rect_delta hh e (hfg _ (hi_depth ha j)) (pq.cap (hi_depth ha j))).1
  · exact (rect_delta hh e (hfg _ (hi_depth ha j)) (pq.cap (hi_depth ha j))).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

/-!
## Marked fees

Lower sets in a width-bounded rectangle cost finitely, by the unimodular row
bound from wider coordinate frames. In a broad rectangle the fee function on
lower sets is Lipschitz, by comparing in both directions.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

@[simp] lemma twist_eq_origin (p : Apple) : twist c p = .origin ↔ p = .origin := by
  simpa using (twist_injective c).eq_iff (a := p) (b := .origin)

@[simp] lemma twist_eq_infinity (p : Apple) : twist c p = .infinity ↔ p = .infinity := by
  simpa using (twist_injective c).eq_iff (a := p) (b := .infinity)


@[simp] lemma flux_actual (b : Vec g) :
    total flux (actual c P) a b = total flux P a b := by
  classical
  simp [total, flux, omitOrigin, actual]

@[simp] lemma toll_actual (b : Vec g) :
    total toll (actual c P) a b = total toll P a b := by
  classical
  simp [total, toll, omitOrigin, actual]

@[simp] lemma overhead_actual : overhead (actual c P) a = overhead P a :=
  flux_actual a

/-- Strict fit after removal of overhead. -/
def Room (W : Width g) (F : GField) (I : Band) (a : Vec g) (P : Mark g) (h : ℝ) : Prop :=
  h * I.len < (W.w - overhead P a) * F.d

lemma Room.ahead (e : Room W F I a P h) (ha : Pos a) : Ahead W F I h :=
  lt_of_lt_of_le e (mul_le_mul_of_nonneg_right
    (sub_le_self _ (overhead_nonneg P ha.le)) (d_pos F).le)

lemma Room.mono {t} (e : Room W F I a P h) (le : t ≤ h) : Room W F I a P t :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right le I.len_pos.le) e

variable [Issued M] {f q : Vec g → ℝ}

omit [Issued M] in
private lemma corner {b y} (hb : Depth a b) (hy : Depth b y) :
    ∀ᶠ n in U.f,
      (padIn F a y 0 *ₜ (tr (padIn F a b 0) *ₜ Rmat F P a b)) n =
        Rmat F P a y n := by
  have hy' : 0 + y ≤ b := by simpa using hy.le
  have hb' : 0 + b ≤ a := by simpa using hb.le
  filter_upwards [ins_comp (R := 𝓞 F) (l := 0) le_rfl le_rfl hy.pos hy' a,
    fit le_rfl hb.pos hb'] with n e q
  rw [zero_add] at e
  rw [cmul_apply, cmul_apply, tr_apply]
  unfold padIn Rmat rows
  rw [← e, Matrix.mul_assoc, ← Matrix.mul_assoc (ins _ a b 0 n) _ (_ * _),
    ins_rows q, Matrix.one_mul, Matrix.mul_assoc]

/-- Sharper bound than changing the entire coordinate frame: use only rows
in the aperture actually needed. -/
lemma low_bound {b} (hb : Depth a b) (hp : Over F P) (e : Fits W F I h)
    (p : Drop a h f) (s : ∀ y, Depth a y → 0 < f y → y ≤ b) :
    Paid M (low M W a c I P f) ∧
    fee M (low M W a c I P f) ≤ rk (low M W a c I P f) *
      (ν I * (W.w + total flux P a b + h * Price.rate F I.len)) := by
  have ha := hb.pos_target
  have hp' := actual_over hp c
  have nn : 0 ≤ total flux P a b := Finset.sum_nonneg fun i _ =>
    flux_nonneg (P i) (hb.pos i).le (hb.le i)
  let A := tr (padIn F a b 0) *ₜ Rmat F (actual c P) a b
  have bd : Bound A (total flux P a b) := by
    simpa using bound_cmul (bound_tr (bound_pad (F := F) (a := a) 0)) (bound_R hp' hb)
  obtain ⟨V,ht,w⟩ := tall_widen W nn bd
  have ev := e.wider ht.1
  have eq : (M.gen.map (row V W A)).push (low M V a c I zeroMark f) =
      low M W a c I P f := by
    simp only [low, push_iSup]
    refine iSup_congr fun y => iSup_congr fun d => iSup_congr fun u => iSup_congr fun eu => ?_
    have dy : Depth b y := ⟨d.pos,s y d (eu.1.trans eu.2)⟩
    rw [coord_tile_eq d.pos, tile_eq d.pos,
      push_span (e.mono (eu.2.le.trans (p.cap d))).loaded (safe_pad _) ht]
    exact span_congr (corner hb dy)
  have r := low_rank_eq (M := M) (c := c) ha hp (zeroMark_over F) e ev p
  have sharp := sharp_of_rank ((congrArg rk eq).trans r).ge
  have q := low_coord (M := M) (c := c) ha ev p
  rw [r, ← eq, ← w]
  exact ⟨q.1.push _,(fee_push _ q.1 sharp).trans q.2⟩

lemma low_paid (ha : Pos a) (hp : Over F P) (e : Fits W F I h) (p : Drop a h f) :
    Paid M (low M W a c I P f) :=
  (low_bound (depth_self ha) hp e p (fun _ d _ => d.le)).1

lemma low_upper (ha : Pos a) (hp : Over F P) (hh : 0 ≤ h) (e : Ahead W F I h)
    (p : Drop a h f) (pq : Drop a h q) (l : ∀ y, Depth a y → f y ≤ q y) :
    fee M (low M W a c I P q) - fee M (low M W a c I P f) ≤
      (rk (low M W a c I P q) - rk (low M W a c I P f)) *
        (ν I * (W.w + overhead P a + 2 * h * Price.rate F I.len)) := by
  have hp' := actual_over hp c
  have bd := bound_T hp' ha
  rw [overhead_actual] at bd
  obtain ⟨V,ht,w⟩ := tall_widen W (overhead_nonneg P ha.le) bd
  have ev := e.wider ht.1
  have hz := zeroMark_over (g := g) F
  have tr := carry_T (M := M) e.fits ht
  rw [low_rank_eq ha hp hz e.fits ev.fits pq, low_rank_eq ha hp hz e.fits ev.fits p,
    ← tr.low p, ← tr.low pq, ← w]
  exact le_trans
    (fee_push_delta _ (low_paid ha hz ev.fits pq) (low_paid ha hz ev.fits p)
      (low_mono l) (((split_T hp').sharp e.fits.loaded ht).mono (low_rect pq)))
    (coord_delta ha hh ev p pq l).2

lemma low_lower (ha : Pos a) (hp : Over F P) (hh : 0 ≤ h) (e : Room W F I a P h)
    (p : Drop a h f) (pq : Drop a h q) (l : ∀ y, Depth a y → f y ≤ q y) :
    (rk (low M W a c I P q) - rk (low M W a c I P f)) *
        (ν I * (W.w - overhead P a - 2 * h * I.len)) ≤
      fee M (low M W a c I P q) - fee M (low M W a c I P f) := by
  have hp' := actual_over hp c
  let V := (frame g).width (W.w - overhead P a)
  have nn : 0 < W.w - overhead P a :=
    pos_of_mul_pos_left (lt_of_le_of_lt (mul_nonneg hh I.len_pos.le) e) (d_pos F).le
  have w : V.w = _ := OrdFrame.width_w nn.le
  have ht : Tall W V (Dmat F (actual c P) a) := by
    rw [Tall,w,sub_sub_cancel]
    exact ⟨sub_le_self _ (overhead_nonneg P ha.le), by simpa using bound_D hp' ha⟩
  have ev : Ahead V F I h := by rw [Ahead,w]; exact e
  have ew := (e.ahead ha).fits
  have hz := zeroMark_over (g := g) F
  rw [← w, low_rank_eq ha hp hz ew ev.fits pq, low_rank_eq ha hp hz ew ev.fits p]
  refine (coord_delta ha hh ev p pq l).1.trans ?_
  rw [← (carry_D hp ev.fits ht).low pq, ← (carry_D hp ev.fits ht).low p]
  exact fee_push_delta _ (low_paid ha hp ew pq) (low_paid ha hp ew p)
    (low_mono l) (((split_D hp').sharp ev.fits.loaded ht).mono (low_rect pq))

/-- Cuts in the fixed frame at the fixed band, limited to a given age. -/
def basin (M : Press g τ) (W : Width g) (a : Vec g) (c : F.G) (I : Band) (P : Mark g)
    (h : ℝ) : Set (Cut M W a F) :=
  {x | ∃ f, Drop a h f ∧ low M W a c I P f = x}

lemma basin_lip (M : Press g τ) [Issued M] (c : F.G)
    (ha : Pos a) (hp : Over F P) (hh : 0 ≤ h) (e : Room W F I a P h) :
    ∃ K : ℝ, ∀ x ∈ basin M W a c I P h, ∀ y ∈ basin M W a c I P h,
      fee M x ≤ fee M y + K * rdist x y := by
  let L := ν I * (W.w - overhead P a - 2 * h * I.len)
  let R := ν I * (W.w + overhead P a + 2 * h * Price.rate F I.len)
  let K := max R (-L)
  refine ⟨K, ?_⟩
  rintro _ ⟨f,p,rfl⟩ _ ⟨q,pq,rfl⟩
  have hi := low_upper (M := M) (c := c) ha hp hh (e.ahead ha) (p.inf pq) p
    (fun _ _ => inf_le_left)
  have lo := low_lower (M := M) (c := c) ha hp hh e (p.inf pq) pq
    (fun _ _ => inf_le_right)
  rw [low_inf ha hp (e.ahead ha).fits p pq] at hi lo
  rw [inf_comm] at lo
  let x := low M W a c I P f
  let y := low M W a c I P q
  have e₁ : _ ≤ gap x y * K := hi.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (gap_nonneg ..))
  have e₂ : fee M (y ⊓ x) - fee M y ≤ gap y x * (-L) := by
    rw [mul_neg, ← neg_le_neg_iff, neg_neg, neg_sub]
    exact lo
  have e₃ : _ ≤ gap y x * K := e₂.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (gap_nonneg ..))
  rw [inf_comm] at e₃
  change fee M x - fee M (x ⊓ y) ≤ _ at e₁
  change fee M x ≤ fee M y + K * (gap x y + gap y x)
  linarith

section
omit [Issued M]
lemma sup_basin {x y} (hx : x ∈ basin M W a c I P h) (hy : y ∈ basin M W a c I P h) :
    x ⊔ y ∈ basin M W a c I P h :=
  let ⟨_,p,ex⟩ := hx
  let ⟨_,q,ey⟩ := hy
  ⟨_,p.sup q,by rw [low_sup,ex,ey]⟩

lemma bot_basin : ⊥ ∈ basin M W a c I P h :=
  ⟨fun _ => min h 0, ⟨fun _ _ _ => le_rfl,fun _ => min_le_left ..⟩,
    low_bot (fun _ _ => min_le_right ..)⟩
end

lemma stair_basin (ha : Pos a) (hp : Over F P) (e : Fits W F I h)
    (p : Drop a h f) (m : ℕ) :
    stair M W a c I P m f ∈ basin M W a c I P h := by
  let S := basin M W a c I P h
  rw [stair, ← Finset.sup_univ_eq_iSup]
  change _ ∈ S
  refine Finset.sup_induction (p := (· ∈ S)) bot_basin (fun _ x _ => sup_basin x) (fun j _ => ?_)
  exact ⟨_, drop_box.mono (p.cap (hi_depth ha j)),
    low_box hp (p.hi e ha j) (Mesh.hi_le ha j)⟩

open Filter _root_.Topology

lemma fee_limit (ha : Pos a) (hp : Over F P) (hh : 0 ≤ h) (e : Room W F I a P h)
    (p : Drop a h f) :
    Tendsto (fun m => fee M (stair M W a c I P m f)) atTop (𝓝 (fee M (low M W a c I P f))) := by
  let x := low M W a c I P f
  let y m := stair M W a c I P m f
  have ew := (e.ahead ha).fits
  obtain ⟨K,l⟩ := basin_lip M c ha hp hh e
  have hx : x ∈ basin M W a c I P h := ⟨_,p,rfl⟩
  have hy := stair_basin (M := M) (c := c) ha hp ew p
  have ct : Tendsto y atTop (𝓝 x) := stair_limit ha hp ew p
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (g := fun m => K * dist (y m) x) (fun m => ?_) ?_)
  · rw [Real.dist_eq, dist_eq_rdist]
    refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (l _ (hy m) _ hx), ?_⟩
    rw [rdist_comm]
    exact sub_le_iff_le_add'.mpr (l _ hx _ (hy m))
  · simpa using (tendsto_iff_dist_tendsto_zero.mp ct).const_mul K

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
