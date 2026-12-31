module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllRoundAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Round screen coordinates

The radial map is bijective, nearly the identity in C¹, at width w.
Smallness of the height and its first differential is enough; the width w
can be much more expensive. In particular, one should not try to move the
radius by the height by taking a Taylor series within the given width.

Inverting:
* The raw map is surjective along each ray, without any size or regularity
  hypothesis. Regardless of the choice of preimage of a moderate point,
  it's moderate.
* Over K the geometry reduces injectivity to the scalar map
  r ↦ r + roundCut r * a, which is injective when a has high price.
  The same contraction that establishes this gives the preimage as a
  pointwise limit; thus the inverse respects analyticity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

noncomputable section

section
namespace RoundProof
open scoped ZoomCalc.ZRead

open ZoomCalc Ultra

/-! ### Raw -/

section

open Ax

lemma raw_lo {r : ℝ} (h : r ≤ 2) : roundCut r = 0 := by
  rw [roundCut, Real.smoothTransition.zero_of_nonpos (by linarith only [h]), zero_mul]

lemma raw_hi {r : ℝ} (h : 4 ≤ r) : roundCut r = 0 := by
  rw [roundCut, Real.smoothTransition.zero_of_nonpos (x := 37 - 10*r)
    (by linarith only [h]), mul_zero]

variable (h : V 3 → ℝ)

lemma raw_time (x : V 4) : roundToRaw h x 0 = x 0 := by simp [roundToRaw, dr]

lemma raw_surj : Function.Surjective (roundToRaw h) := by
  intro y
  rcases le_total (srad y) 2 with h₂|h₂
  · exact ⟨y, by simp [roundToRaw, raw_lo h₂]⟩
  rcases le_total 4 (srad y) with h₄|h₄
  · exact ⟨y, by simp [roundToRaw, raw_hi h₄]⟩
  let v := (srad y)⁻¹ • sp y
  have c : Continuous (fun r => r + roundCut r * h v) := by
    have t := Real.smoothTransition.continuous
    have b : Continuous roundCut :=
      (t.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
        (t.comp (continuous_const.sub (continuous_const.mul continuous_id)))
    exact continuous_id.add (b.mul continuous_const)
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc (le_trans h₂ h₄) c.continuousOn
    (show srad y ∈ _ by simpa [raw_lo le_rfl, raw_hi le_rfl] using And.intro h₂ h₄)
  refine ⟨tx (y 0) (r • v), ?_⟩
  apply (txCLE 3).symm.injective
  simp only [txCLE_symm_apply]
  refine Prod.ext (raw_time ..) ?_
  dsimp only
  have yp : 0 < srad y := lt_of_lt_of_le (by norm_num) h₂
  have rp : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hv : rad v = 1 := by
    rw [rad_smul, abs_of_pos (inv_pos.mpr yp)]
    exact inv_mul_cancel₀ yp.ne'
  have hr : srad (tx (y 0) (r • v)) = r := by
    rw [srad, sp_tx, rad_smul, hv, mul_one, abs_of_pos rp]
  dsimp only at e
  rw [roundToRaw, dr, hr, sp_add, sp_smul, sp_tx, inv_smul_smul₀ rp.ne', sp_tx,
    ← add_smul, e]
  exact smul_inv_smul₀ yp.ne' _

lemma raw_right (y : V 4) : roundToRaw h (rawToRound h y) = y :=
  Function.rightInverse_invFun (raw_surj h) y

lemma raw_bound (x : V 4) (i : Fin 4) :
    |x i| ≤ 4 + |roundToRaw h x i| := by
  have g (a : ℝ) : a ≤ 4 + a := le_add_of_nonneg_left (by norm_num)
  cases i using Fin.cases with
  | zero => rw [raw_time]; exact g _
  | succ i =>
    rcases le_total 4 (srad x) with hr|hr
    · simp [roundToRaw, raw_hi hr]
    · calc
        _ ≤ srad x := (norm_le_pi_norm (sp x) i).trans (norm_le_rad _)
        _ ≤ _ := hr.trans (le_add_of_nonneg_right (abs_nonneg _))

end

open AxK

variable [Zoom]

lemma inv_reads_some (h : Hy (V 3 → ℝ)) {y : KV 4} {yr : Hy (V 4)} (hy : Reads y yr) :
    ∃ x : KV 4, Reads x (Ax.rawToRound h yr) := by
  have g (i : Fin 4) : ∃ a : K, Reads a (Ax.rawToRound h yr i) :=
    Moderate.exists_value <|
      ((Moderate.const 4).add (hy.apply i).abs.moderate).of_bound <|
        .of_abs_le <| .of_forall (fun [UIdx] => by
          have b := raw_bound h (Ax.rawToRound h yr) i
          rw [raw_right] at b
          exact b.trans (le_abs_self _))
  choose x hx using g
  exact ⟨x, hx⟩

/-! ### The radial cut -/

lemma cut_off {r : K} (h : r ∉ Set.Ioo 2.7 3.7) : roundCut r = 0 := by
  by_cases h₁ : 2.7 < r
  · have h₂ : 3.7 ≤ r := le_of_not_gt fun h' => h ⟨h₁, h'⟩
    have := K.smoothTransition.zero_of_nonpos
      (show 37 - 10*r ≤ 0 by linarith only [h₂])
    rw [roundCut, this, mul_zero]
  have := K.smoothTransition.zero_of_nonpos
    (show 10*r - 27 ≤ 0 by linarith only [h₁])
  rw [roundCut, this, zero_mul]

lemma cut_one {r : K} (h : r ∈ Set.Icc 2.8 3.6) : roundCut r = 1 := by
  rw [roundCut,
    K.smoothTransition.one_of_one_le (by linarith only [h.1]),
    K.smoothTransition.one_of_one_le (by linarith only [h.2]),
    one_mul]

lemma cut_reads {r : K} {s : Hy ℝ} (h : Reads r s) :
    Reads (roundCut r) (Ax.roundCut s) := by
  unfold roundCut Ax.roundCut
  zread [h]

lemma cut_price (r : K) : Price 0 (roundCut r) :=
  (add_zero (0 : ℝ)) ▸ (Price.smoothTransition _).mul (.smoothTransition _)

lemma cut_hol [ElemTheory] (r : K) : Hol roundCut (disc 0 r) := by
  have ten : Hol (fun a => 10 * a) (disc 0 r) := (Hol.const _).mul .id
  have b {s : K} (hs : s ∈ disc 0 r) : High 0 (10*s - 10*r) := by
    rw [← mul_sub]
    exact add_zero (0 : ℝ) ▸ (Price.ofNat 10).mul_high (mem_disc.mp hs)
  unfold roundCut
  refine Hol.mul ((hol_smoothTransition (10*r - 27)).comp (ten.sub (.const _)) ?_)
    ((hol_smoothTransition (37 - 10*r)).comp ((Hol.const _).sub ten) ?_)
  · intro s hs
    simpa only [mem_disc, sub_sub_sub_cancel_right] using b hs
  · intro s hs
    simpa only [mem_disc, sub_sub_sub_cancel_left] using (b hs).sub_symm

lemma cut_lip [ElemTheory] [ArcTheory] {q : ℝ} {r s : K} (h : Price q (r-s)) :
    Price q (roundCut r - roundCut s) := by
  rcases le_or_gt q 0 with hq|hq
  · exact ((cut_price _).sub (cut_price _)).mono hq
  have g := (cut_hol s).price_sub_disc (fun _ _ => cut_price _) (mem_disc.mpr (h.high hq))
    mem_disc_self h
  rwa [sub_zero, zero_add] at g

lemma off (h : KV 3 → K) {x : KV 4} (hx : srad x ∉ Set.Ioo 2.7 3.7) :
    roundToRaw h x = x := by simp [roundToRaw, cut_off hx]

lemma time (h : KV 3 → K) (x : KV 4) : roundToRaw h x 0 = x 0 := by
  simp [roundToRaw, dr]

lemma core (h : KV 3 → K) {x : KV 4} (hx : srad x ∈ Set.Icc 2.8 3.6) :
    roundToRaw h x = x + h (sdir x) • dr x := by
  rw [roundToRaw, cut_one hx, one_mul]

/-! ### Radial geometry -/

lemma tiny {s : K} (h : High 0 s) : |s| < 0.01 := by
  have lo : Low 0 (0.01 : K) := by
    rw [show (0.01 : K) = K.real (1/100) by rw [map_div₀, map_one, map_ofNat]; norm_num]
    exact (ExactPrice.real (by norm_num)).low
  simpa only [abs_of_pos (by norm_num : (0:K) < 0.01)] using h.abs_lt lo

lemma dr_dir (x : KV 4) : dr x = ktx 0 (sdir x) := rfl

variable [Theory]

lemma unit_dir {x : KV 4} (hx : 0 < srad x) : sdir x ⬝ᵥ sdir x = 1 := by
  simpa only [dr_dir, ktx_dotProduct, zero_mul, zero_add] using dr_dot_self hx

lemma dir_mem {x : KV 4} (hx : 0 < srad x) : sdir x ∈ heightDom := by
  show High ..
  rw [unit_dir hx, sub_self]
  exact High.zero

lemma radial {x y : KV 4} {s : K} (hx : 0 < srad x) (hs : 0 < srad x + s)
    (e : y = x + s • dr x) :
    srad y = srad x + s ∧ sdir y = sdir x := by
  have a : ksp y = (srad x + s) • sdir x := by
    rw [e, ksp_add, ksp_smul, dr_dir, ksp_ktx, add_smul, sdir,
      smul_inv_smul₀ hx.ne']
  have b : srad y = srad x + s := by
    rw [srad, a, smul_dotProduct, dotProduct_smul, unit_dir hx, smul_eq_mul,
      smul_eq_mul, mul_one, ← sq, K.sqrt_sq hs.le]
  exact ⟨b, by rw [sdir, a, b, inv_smul_smul₀ hs.ne']⟩

lemma shift (h : KV 3 → K) (t : K) (x : KV 4) :
    roundToRaw h (shiftT t x) = shiftT t (roundToRaw h x) := by
  have : sdir (shiftT t x) = sdir x := by
    rw [sdir, srad_shiftT, ksp_shiftT]
    rfl
  rw [roundToRaw, srad_shiftT, this, dr_shiftT, roundToRaw, shiftT_eq_add_smul,
    shiftT_eq_add_smul, add_right_comm]

variable {h : KV 3 → K}

/-! ### Model on raw points -/

lemma model {hr : Hy (V 3 → ℝ)} (m : ModelsOn h hr heightDom) :
    ModelsOn (roundToRaw h) (Ax.roundToRaw hr) Set.univ := by
  intro x _ y hy
  have r := model_srad (Set.mem_univ _) hy
  by_cases hp : 0 < srad x
  · exact hy.add (((cut_reads r).mul (m (dir_mem hp)
      ((r.inv hp.ne').smul hy.ksp))).smul (model_dr hp hy))
  rw [off h (fun g => hp (lt_trans (by norm_num) g.1))]
  refine hy.congr ((r.ev_lt (.ofNat 2) (by linarith only [hp])).mono ?_)
  intro _ hd
  simp [Ax.roundToRaw, raw_lo hd.le]

/-- Every target has a preimage, obtained by reading a raw preimage. -/
lemma via_raw {hr : Hy (V 3 → ℝ)} (m : ModelsOn h hr heightDom)
    {y : KV 4} {yr : Hy (V 4)} (hy : Reads y yr) :
    ∃ x, roundToRaw h x = y ∧ Reads x (Ax.rawToRound hr yr) := by
  obtain ⟨x, hx⟩ := inv_reads_some hr hy
  exact ⟨x, (model m (Set.mem_univ _) hx).eq hy (.of_forall (raw_right hr yr)), hx⟩

variable {w : ℝ} (b : Height w h)
include b

lemma surj : Function.Surjective (roundToRaw h) := by
  intro y
  obtain ⟨_, m⟩ := b.lifts
  obtain ⟨x, e, _⟩ := via_raw m (.rep y)
  exact ⟨x, e⟩

lemma right (x : KV 4) : roundToRaw h (rawToRound h x) = x :=
  Function.rightInverse_invFun (surj b) x

/-! ### Radial inverse -/

lemma disp (x : KV 4) : High 0 (roundCut (srad x) * h (sdir x)) := by
  by_cases hx : srad x ∈ Set.Ioo 2.7 3.7
  · have hp : 0 < srad x := lt_trans (by norm_num) hx.1
    exact add_zero (0 : ℝ) ▸ (cut_price _).mul_high (b.high _ (dir_mem hp))
  rw [cut_off hx, zero_mul]
  exact High.zero

lemma high (x : KV 4) : High 0 (roundToRaw h x - x) := by
  rw [roundToRaw, add_sub_cancel_left]
  exact add_zero (0 : ℝ) ▸ (disp b x).smul_price (price_dr _)

lemma high_inv (x : KV 4) : High 0 (rawToRound h x - x) := by
  simpa only [right b] using (high b (rawToRound h x)).sub_symm

lemma polar_pair (x : KV 4) :
    srad (roundToRaw h x) = srad x + roundCut (srad x) * h (sdir x) ∧
    sdir (roundToRaw h x) = sdir x := by
  by_cases hx : srad x ∈ Set.Ioo 2.7 3.7
  · have hp : 0 < srad x := lt_trans (by norm_num) hx.1
    apply radial hp _ rfl
    linarith only [hx.1, (abs_lt.mp (tiny (disp b x))).1]
  rw [off h hx, cut_off hx, zero_mul, add_zero]
  exact ⟨rfl, rfl⟩

def ray (h : KV 3 → K) (x : KV 4) : KV 4 := h (sdir x) • dr x

omit b [Theory] in
lemma eq_add (x : KV 4) :
    roundToRaw h x = x + roundCut (srad x) • ray h x := by
  rw [roundToRaw, ray, smul_smul]

lemma high_ray (x : KV 4) : High 0 (ray h x) := by
  rcases (srad_nonneg x).eq_or_lt with e|e
  · simp [ray, dr, ← e]
  exact add_zero (0 : ℝ) ▸ (b.high _ (dir_mem e)).smul_price (price_dr _)

/-- If y is the target point then we may evaluate the height
and direction at y in setting up the fixed point equation. -/
lemma fixed {x y : KV 4} (e : roundToRaw h x = y) :
    x = y - roundCut (srad x) • ray h y := by
  have : ray h y = ray h x := by
    simp only [ray, dr_dir, ← e, (polar_pair b x).2]
  rw [this, ← e, eq_add, add_sub_cancel_right]

def iter (h : KV 3 → K) : ℕ → KV 4 → KV 4
| 0, y => y
| n+1, y => y - roundCut (srad (iter h n y)) • ray h y

lemma iter_high (n : ℕ) (y : KV 4) : High 0 (iter h n y - y) := by
  cases n with
  | zero => simp [iter]
  | succ n =>
    rw [iter, sub_sub_cancel_left, high_neg_iff]
    exact add_zero (0 : ℝ) ▸ (cut_price _).smul_high (high_ray b y)

section
variable [ArcTheory] [ElemTheory]

lemma converges {x y : KV 4} (e : roundToRaw h x = y) :
    Convs (fun n => iter h n y) x := by
  obtain ⟨p, hp, g⟩ := high_ray b y
  have a (n : ℕ) : Price (n*p) (iter h n y - x) := by
    induction n with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, iter, ← e] using (high b x).price
    | succ n ih =>
      rw [iter, fixed b e, sub_sub_sub_cancel_left, ← sub_smul,
        Nat.cast_succ, add_mul, one_mul]
      exact (cut_lip (price_srad_sub ih.sub_symm)).smul g
  intro q
  obtain ⟨N, hN⟩ := exists_nat_gt (q / p)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  exact (a n).mono ((div_le_iff₀ hp).mp (hN.le.trans (Nat.cast_le.mpr hn)))

lemma left (x : KV 4) : rawToRound h (roundToRaw h x) = x :=
  (converges b (right b _)).uniq (converges b rfl)

lemma model_inv {hr : Hy (V 3 → ℝ)} (m : ModelsOn h hr heightDom) :
    ModelsOn (rawToRound h) (Ax.rawToRound hr) Set.univ := by
  intro y _ yr hy
  obtain ⟨x, rfl, hx⟩ := via_raw m hy
  rwa [left b]

lemma off_inv {x : KV 4} (hx : srad x ∉ Set.Ioo 2.7 3.7) :
    rawToRound h x = x := by simpa only [off h hx] using left b x

lemma shift_inv (t : K) (x : KV 4) :
    rawToRound h (shiftT t x) = shiftT t (rawToRound h x) := by
  simpa only [shift, right b] using left b (shiftT t (rawToRound h x))

omit b [ArcTheory] [ElemTheory] in
lemma srad_disc (x : KV 4) : Set.MapsTo srad (disc 0 x) (disc 0 (srad x)) := by
  intro _ h
  obtain ⟨p, hp, g⟩ := mem_disc.mp h
  exact mem_disc.mpr ((price_srad_sub g).high hp)

omit [ArcTheory] [ElemTheory] in
lemma core_inv {x : KV 4} (hx : srad x ∈ Set.Icc 2.81 3.59) :
    rawToRound h x = x - h (sdir x) • dr x := by
  have t := abs_lt.mp (tiny (mem_disc.mp (srad_disc _ (mem_disc.mpr (high_inv b x)))))
  have e : srad (rawToRound h x) ∈ Set.Icc 2.8 3.6 :=
    ⟨by linarith only [hx.1, t.1], by linarith only [hx.2, t.2]⟩
  simpa only [cut_one e, one_smul, ray] using fixed b (right b x)

/-! ### Width estimates -/

end
section
omit b

lemma small {x : KV 4} (hx : High 0 (srad x)) {y} (hy : y ∈ disc 0 x) :
    srad y ∉ Set.Ioo 2.7 3.7 := by
  have h := (mem_disc.mp (srad_disc _ hy)).add hx
  rw [sub_add_cancel] at h
  exact fun g => not_lt_of_ge g.1.le
    ((lt_of_le_of_lt (le_abs_self _) (tiny h)).trans (by norm_num))

omit [Theory] in
lemma ksp_dr (x : KV 4) : ksp (dr x) = sdir x := ksp_ktx ..

lemma hol_dir {x : KV 4} (hx : Low 0 (srad x)) : Hol sdir (disc 0 x) := by
  intro _ c g
  simpa only [ksp_dr] using (hol_dr hx c g).ksp

lemma price_dir (x : KV 4) : Price 0 (sdir x) := ksp_dr x ▸ (price_dr x).ksp

lemma hol_factor [ElemTheory] (x : KV 4) :
    Hol (fun y => roundCut (srad y)) (disc 0 x) := by
  by_cases hx : High 0 (srad x)
  · exact (Hol.const 0).congr fun _ hy => (cut_off (small hx hy)).symm
  exact (cut_hol _).comp (hol_srad hx) (srad_disc _)

lemma mem {x : KV 4} (hx : Low 0 (srad x)) : sdir x ∈ heightDom :=
  dir_mem (lt_of_le_of_ne (srad_nonneg _) hx.ne_zero.symm)

end

variable [ArcTheory]

lemma hol_height {x : KV 4} (hx : Low 0 (srad x)) :
    Hol (fun y => h (sdir y)) (disc w x) := by
  refine (b.hol _ (mem hx)).comp ((hol_dir hx).mono (disc_anti b.width)) ?_
  intro y hy
  apply mem_disc.mpr
  have := (hol_dir hx).high_sub_disc (fun _ _ => price_dir _)
    (disc_anti b.width hy) mem_disc_self (mem_disc.mp hy)
  rwa [sub_zero, zero_add] at this

lemma hol_ray {x : KV 4} (hx : Low 0 (srad x)) :
    Hol (ray h) (disc w x) :=
  (hol_height b hx).smul ((hol_dr hx).mono (disc_anti b.width))

lemma high_ray_dif {x : KV 4} (hx : Low 0 (srad x)) {v : KV 4} (hv : Price 0 v) :
    High 0 (difZ (ray h) x v) := by
  have hd : Price 0 (difZ sdir x v) := by
    simpa only [sub_zero, add_zero] using
      (hol_dir hx).price_difZ_disc (fun _ _ => price_dir _) mem_disc_self hv
  have hr : Price 0 (difZ dr x v) := by
    simpa only [sub_zero, add_zero] using
      (hol_dr hx).price_difZ_disc (fun _ _ => price_dr _) mem_disc_self hv
  have n := mem hx
  unfold ray
  rw [((hol_height b hx).at_disc mem_disc_self).difZ_smul ((hol_dr hx).at_disc mem_disc_self),
    ((b.hol _ n).at_disc mem_disc_self).difZ_comp ((hol_dir hx).at_disc mem_disc_self)]
  exact add_zero (0 : ℝ) ▸ ((b.high_dif _ n _ hd).smul_price (price_dr _)).add
    ((b.high _ n).smul_price hr)

variable [ElemTheory]

lemma hol (x : KV 4) : Hol (roundToRaw h) (disc w x) := by
  by_cases hx : High 0 (srad x)
  · exact Hol.id.congr fun _ hy => (off h (small hx (disc_anti b.width hy))).symm
  rw [funext eq_add]
  exact Hol.id.add (((hol_factor _).mono (disc_anti b.width)).smul (hol_ray b hx))

lemma hol_inv (x : KV 4) : Hol (rawToRound h) (disc w x) := by
  by_cases hx : High 0 (srad x)
  · exact Hol.id.congr fun _ hy => (off_inv b (small hx (disc_anti b.width hy))).symm
  have g (n : ℕ) : Hol (iter h n) (disc w x) := by
    induction n with
    | zero => exact Hol.id
    | succ n ih =>
      have m : Set.MapsTo (iter h n) (disc w x) (disc 0 x) := fun y hy =>
        disc_subset (disc_anti b.width hy) (mem_disc.mpr (iter_high b n y))
      exact Hol.id.sub (((hol_factor x).comp ih m).smul (hol_ray b hx))
  intro f a e
  exact arc_of_limZ (l := Filter.atTop) (Filter.Eventually.of_forall fun n => g n a e)
    (fun _ _ => converges b (right b _))

lemma high_dif (x : KV 4) {v : KV 4} (hv : Price 0 v) :
    High 0 (difZ (roundToRaw h) x v - v) := by
  by_cases hx : High 0 (srad x)
  · have e : Filter.EventuallyEq (nhdsZ x) (roundToRaw h) (fun y => y) := by
      filter_upwards [disc_mem_nhdsZ 0] with y hy using off h (small hx hy)
    rw [difZ_congr e, difZ_id, sub_self]
    exact High.zero
  have a := (hol_factor x).at_disc mem_disc_self
  have c := (hol_ray b hx).at_disc mem_disc_self
  rw [funext eq_add, HolAt.id.difZ_add (a.smul c), difZ_id, add_sub_cancel_left,
    a.difZ_smul c]
  have d := (hol_factor x).price_difZ_disc (fun _ _ => cut_price _) mem_disc_self hv
  rw [sub_zero, add_zero] at d
  exact add_zero (0 : ℝ) ▸ (d.smul_high (high_ray b x)).add
    ((cut_price _).smul_high (high_ray_dif b hx hv))

lemma high_dif_inv (x : KV 4) {v : KV 4} (hv : Price 0 v) :
    High 0 (difZ (rawToRound h) x v - v) := by
  let y := rawToRound h x
  let u := difZ (rawToRound h) x v
  have a := (hol b y).at_disc mem_disc_self
  have e : difZ (roundToRaw h) y u = v := by
    have c := a.difZ_comp (f := rawToRound h) ((hol_inv b x).at_disc mem_disc_self) v
    rw [funext (right b), difZ_id] at c
    exact c.symm
  suffices pu : Price 0 u by
    have := high_dif b y pu
    rw [e] at this
    exact this.sub_symm
  by_contra hn
  obtain ⟨p, hp⟩ := exists_exact (show u ≠ 0 by
    intro h; rw [h] at hn; exact hn .zero)
  have l : p < 0 := not_le.mp (hn ∘ hp.price_iff.mpr)
  have d := (ExactPrice.mon (-p)).smul hp
  rw [neg_add_cancel] at d
  have c := high_dif b y d.price
  rw [a.difZ_dir_smul, e] at c
  have g := ((Price.mon (-p)).smul hv).high (show 0 < -p + 0 by simpa using l)
  exact d.low (by simpa only [sub_sub_cancel] using g.sub c)

/-! ### Jacobian and mapping properties -/

section

omit b [Theory] [ElemTheory]

variable {f : KV 4 → KV 4} (h₁ : ∀ x, Hol f (disc w x))
  (h₂ : ∀ x {v}, Price 0 v → High 0 (difZ f x v - v))
include h₁ h₂

lemma mapsDisc {p : ℝ} (hp : w ≤ p) (x : KV 4) :
    Set.MapsTo f (disc p x) (disc p (f x)) := by
  have a (y) (v) (hv : Price 0 v) : Price 0 (difZ f y v) := by
    simpa only [sub_add_cancel] using (h₂ y hv).price.add hv
  intro y hy
  have t := (h₁ x).high_sub_of_difZ (fun y _ => a y) (disc_anti hp hy) mem_disc_self
    (mem_disc.mp hy)
  exact mem_disc.mpr ((zero_add p) ▸ t)

omit [ArcTheory]
variable [Cal.ZoomTheory]

lemma jac (x : KV 4) : High 0 (Cal.Jac f x - 1) := by
  rw [high_matrix_iff]
  intro i j
  have g : Price 0 (Pi.single j 1 : KV 4) := by
    intro k
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  have t := high_pi_iff.mp (h₂ x g) i
  have q := Cal.niceV_zoom.mpr ((h₁ x).at_disc mem_disc_self)
  rw [Pi.sub_apply, q.difZ_D, Pi.single_apply] at t
  rw [Matrix.sub_apply, Matrix.one_apply]
  exact t

lemma det_pos (x : KV 4) : 0 < (Cal.Jac f x).det := by
  have s : Shadows (1 : KMat 4 4) 1 := by
    rw [shadows_matrix_iff]
    intro i j
    simp only [Matrix.one_apply]
    split
    · exact Shadows.one
    · exact Shadows.zero
  have d := (jac h₁ h₂ x).shadows.add s
  rw [sub_add_cancel, zero_add] at d
  have k := (Reads.rep (Cal.Jac f x)).det.shadows
    ((continuous_id.matrix_det.tendsto _).comp d.rep_tendsto)
  exact k.pos (by simp)

end

/-! ### Package -/

lemma facts [Cal.ZoomTheory] : RoundFacts w h where
  left := left b
  right := right b
  radius x := (polar_pair b x).1
  core := core h
  core_inv := core_inv b
  toRaw := {
    lifts := let ⟨_, m⟩ := b.lifts; ⟨_, model m⟩
    hol := hol b
    high := high b
    high_jac := jac (hol b) (high_dif b)
    det_pos := det_pos (hol b) (high_dif b)
    time := time h
    shift := shift h
    dir := fun x => (polar_pair b x).2
    disc := mapsDisc (hol b) (high_dif b)
    off := off h
  }
  fromRaw := {
    lifts := let ⟨_, m⟩ := b.lifts; ⟨_, model_inv b m⟩
    hol := hol_inv b
    high := high_inv b
    high_jac := jac (hol_inv b) (high_dif_inv b)
    det_pos := det_pos (hol_inv b) (high_dif_inv b)
    time := fun x => by simpa only [right b] using (time h (rawToRound h x)).symm
    shift := shift_inv b
    dir := fun x => by simpa only [right b] using (polar_pair b (rawToRound h x)).2.symm
    disc := mapsDisc (hol_inv b) (high_dif_inv b)
    off := off_inv b
  }

end RoundProof
end

open ZoomCalc

public theorem makeRoundTheory [AxK.Theory] [ElemTheory] [ArcTheory] [Cal.ZoomTheory] :
    RoundTheory where
  facts b := RoundProof.facts b
  model b m := ⟨RoundProof.model m, RoundProof.model_inv b m⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.makeRoundTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
