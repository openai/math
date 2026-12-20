module
public import OAI.NumberTheory.BSD.C05.Frame.Central.Credit
import OAI.NumberTheory.RankCircuits.Cash

/-!
# From paired centralization to standard residue drop

Here are diagnostics (`Tuned`) that we will know with high accuracy
at high levels (with block parameters fixed and energy bounded).
In particular the center of a transported comparison flag at a standard
charge is approximated by a quadratic of small mean. We also have such
an approximation for paired inputs (not claiming a small paired mean)
after compression, as a cheap condition.

With these approximations, small bias, energy bounded, compare correlations
of a standard input with a paired input (45 degree rotation construction).
The charge has cross moment ≈ half the paired energy. Centers after refinement
have that cross moment as a lower bound up to small error (if the refinement
makes the paired residue small). But centers before refinement have cross moment at most
half the paired center energy (up to small error, by comparison to the
quadratic). So the correlation of center increments is at least half the
old paired residue up to small error. This implies a lower bound for the
standard residue drop.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.GFrame

open HeckeWeil.AR
open scoped RealInnerProductSpace BSD.GFrame.Studio.Fast

@[expose] public section

namespace Bench
variable (B : Bench) (s : B.State)

/-- Error of comparison to optimizer. -/
def misfit (b : Bool) (z : Pair B.ι) : ℝ :=
  dist (s.G (B.test b z)) (B.pc s (B.c z))

structure Tuned (δ : ℝ) : Prop where
  fit (b : Bool) : av (base B.ι) (fun z => B.misfit s b z ^ 2) ≤ δ
  scale : size (s.G (B.trace true)) ^ 2 ≤ δ
  fee v : av (base B.ι) (fun z => B.defect s (B.c z) v) ≤ δ * wnorm B.w v

def pairedErr := av (white B.ι) fun x => B.misfit s true (twin x) ^ 2

lemma misfit_nonneg (b z) : 0 ≤ B.misfit s b z := dist_nonneg

variable [Palette]

@[fun_prop] lemma slow_misfit (b) : Slow (B.misfit s b) := by
  unfold misfit; fun_prop

end Bench

/-- Uniform diagnostics. -/
def Calibrated : Prop :=
  ∀ κ H δ : ℝ, 0 < δ → ∃ n, ∀ (B : Bench) (s : B.State), B.κ false = κ →
    B.energy ≤ H → B.Ready s n → B.Tuned s δ

end

/-! ## Increment inequality -/

variable [Palette]

namespace Travel
variable {T : Studio} {s t : T.State} (r : Travel s t)

private def inc (x : s.F) := t.cen (r.move x) - r.up (s.cen x)

private lemma inner_inc (x y : s.F) :
    ⟪r.inc x, r.inc y⟫ = ⟪t.cen (r.move x), t.cen (r.move y)⟫ - ⟪s.cen x, s.cen y⟫ := by
  rw [inc, inc, inner_sub_left, inner_sub_right, inner_sub_right, r.inner_cen_up,
    real_inner_comm (t.cen _) (r.up _), r.inner_cen_up, r.inner_up,
    real_inner_comm (s.cen x) (s.cen y), sub_self, sub_zero]

private lemma norm_inc_sq (x : s.F) :
    ‖r.inc x‖ ^ 2 = s.res x ^ 2 - t.res (r.move x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, r.inner_inc,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h := t.size_split (r.move x)
  rw [r.size_move, s.size_split] at h
  linarith only [h]

private lemma inner_inc_le (x y : s.F) :
    ⟪t.cen (r.move x), t.cen (r.move y)⟫ - ⟪s.cen x, s.cen y⟫ ≤
      s.res x ^ 2 - t.res (r.move x) ^ 2 + s.res y ^ 2 / 4 := by
  rw [← r.inner_inc]
  refine (real_inner_le_norm ..).trans ?_
  linarith only [r.norm_inc_sq x, r.norm_inc_sq y,
    sq_nonneg (‖r.inc x‖ - ‖r.inc y‖/2), sq_nonneg (t.res (r.move y))]

private lemma pay_pair (x y : s.F) (g : s.Z) {d η : ℝ}
    (hd : dist (s.cen x) g ≤ d) (hη : 0 < η) :
    pair (r.move x) (r.move y) ≤ ⟪g, s.cen y⟫ +
      (s.res x ^ 2 - t.res (r.move x) ^ 2 + η * size x ^ 2 + η⁻¹ * d ^ 2) +
      (s.res y ^ 2 / 4 + η * size y ^ 2 + η⁻¹ * t.res (r.move y) ^ 2) := by
  have young (a b : ℝ) : a*b ≤ η * a^2 + η⁻¹ * b^2 := by
    cash only [hη, sq_nonneg (η * a - b)]
  have both : pair (r.move x) (r.move y) - ⟪t.cen (r.move x), t.cen (r.move y)⟫ ≤
      η * size x ^ 2 + η⁻¹ * t.res (r.move y) ^ 2 :=
    (abs_le.mp (t.abs_pair_sub_cen ..)).2.trans ((mul_le_mul_of_nonneg_right
      ((t.res_le_size _).trans_eq (r.size_move x)) (t.res_nonneg _)).trans (young ..))
  have approx : ⟪s.cen x, s.cen y⟫ - ⟪g, s.cen y⟫ ≤
      η * size y ^ 2 + η⁻¹ * d ^ 2 := by
    rw [← inner_sub_left, real_inner_comm]
    rw [dist_eq_norm] at hd
    exact (real_inner_le_norm ..).trans ((mul_le_mul (s.norm_cen y) hd
      (norm_nonneg _) (size_nonneg _)).trans (young ..))
  linarith only [both, approx, r.inner_inc_le x y]

end Travel

/-! ## Correlation comparison -/

namespace Bench
variable (B : Bench) (s : B.State)

private def centerAt (z : Pair B.ι) : s.Z :=
  s.cen (B.pc s (B.c z))

private def model (z : Pair B.ι) : s.Z :=
  s.g (B.test true z)

@[local fun_prop] private lemma slow_centerAt : Slow (B.centerAt s) := by
  unfold centerAt; fun_prop

omit [Palette] in
private lemma quad_model : Quad (B.model s) :=
  (B.quad_test true).map s.g.toLinearMap

omit [Palette] in
@[local fun_prop] private lemma slow_model : Slow (B.model s) :=
  (B.quad_model s).slow

private lemma centerAt_sq (z) :
    ‖B.centerAt s z‖ ^ 2 = wnorm B.w (B.c z) ^ 2 - s.res (B.pc s (B.c z)) ^ 2 := by
  rw [centerAt, ← B.size_pc s, s.size_split, add_sub_cancel_right]

private lemma centerAt_approx (z) :
    dist (B.model s z) (B.centerAt s z) ≤ B.misfit s true z := by
  rw [model, ← s.cen_G (B.test_nonneg true z)]
  exact s.dist_cen ..

private def corr : ℝ :=
  2 * av (base B.ι) (fun z => ⟪B.model s (mix45 z), B.centerAt s (twin z.1)⟫)

private lemma corr_le {δ η : ℝ} (hη : 0 < η) (ht : B.Tuned s δ)
    (hp : B.pairedErr s ≤ δ) :
    B.corr s ≤
      (1+η) * (B.energyP - B.residueP s) + 2 * δ + (1+η⁻¹) * δ := by
  have mean : ‖av (base B.ι) (B.model s)‖^2 ≤ δ := by
    unfold model
    rw [B.av_g_test]
    exact (pow_le_pow_left₀ (norm_nonneg _) (s.norm_g_le (B.trace_nonneg true)) 2).trans ht.scale
  refine ((B.quad_model s).correlate_le hη ((B.slow_centerAt s).comp slow_twin)).trans ?_
  simp only [B.centerAt_sq, av_sub]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left mean (by norm_num)))
    (mul_le_mul_of_nonneg_left (le_trans ?_ hp) (by positivity))
  unfold pairedErr
  refine av_mono fun x => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [← dist_eq_norm]
  exact B.centerAt_approx ..

variable {s} {t : B.State}

/-- Lower cross-moment bound from after refinement, charging
residue drop, approximation errors and remaining paired residue. -/
private lemma corr_pay (r : Travel s t) {η : ℝ} (hη : 0 < η) :
    B.energyP - B.bias ≤ B.corr s +
      2 * (B.residue s - B.residue t + η * B.energy +
        η⁻¹ * av (base B.ι) (fun z => B.misfit s true z ^ 2)) +
      2 * (B.residueP s / 4 + η * B.energyP + η⁻¹ * B.residueP t) := by
  have point (z : Pair B.ι) (x : B.ι → ℝ) :
      wdot B.w (B.c z) (B.c (twin x)) ≤
        ⟪B.model s z, B.centerAt s (twin x)⟫ +
        (s.res (B.pc s (B.c z)) ^ 2 - t.res (B.pc t (B.c z)) ^ 2 +
          η * wnorm B.w (B.c z) ^ 2 + η⁻¹ * B.misfit s true z ^ 2) +
        (s.res (B.pc s (B.c (twin x))) ^ 2 / 4 + η * wnorm B.w (B.c (twin x)) ^ 2 +
          η⁻¹ * t.res (B.pc t (B.c (twin x))) ^ 2) := by
    refine (B.le_pair_pc t ..).trans ?_
    rw [← B.move_pc r, ← B.move_pc r, ← B.size_pc s, ← B.size_pc s]
    exact r.pay_pair _ _ _ (by rw [dist_comm]; exact B.centerAt_approx ..) hη
  have h := B.cross (by fun_prop) (by fun_prop) (by fun_prop) point
  simp only [av_add, av_sub, av_const_mul, av_div_const] at h
  exact h

private lemma residueP_nonneg (u : B.State) : 0 ≤ B.residueP u := by
  unfold residueP
  exact av_nonneg fun _ => sq_nonneg _

private lemma dropAux (r : Travel s t) {δ η : ℝ} (hη : 0 < η)
    (ht : B.Tuned s δ) (hp : B.pairedErr s ≤ δ) (hpt : B.residueP t ≤ δ)
    (hb : B.bias ≤ δ) :
    B.residue t ≤ B.residue s - B.residueP s / 4 +
      η * (B.energy + 3/2 * B.energyP) + (2 + 5/2 * η⁻¹) * δ := by
  have c := B.corr_le s hη ht hp
  have p := B.corr_pay r hη
  have nr := mul_nonneg hη.le (B.residueP_nonneg s)
  have e := mul_le_mul_of_nonneg_left (ht.fit true) (inv_nonneg.mpr hη.le)
  have e' := mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr hη.le)
  linarith only [c, p, nr, e, e', hb]

end Bench

/-- Uniform tolerances for a definite standard residue drop. -/
public lemma drop_bound {H ε : ℝ} (hH : 1 ≤ H) (he : 0 < ε) :
    ∃ δ > 0, ∀ (B : Bench) {s t : B.State}, Travel s t →
      B.energy ≤ H → B.bias ≤ δ → B.Tuned s δ →
      B.pairedErr s ≤ δ → B.residueP t ≤ δ →
      B.residue t ≤ B.residue s - B.residueP s / 4 + ε := by
  have : 0 < H := zero_lt_one.trans_le hH
  let η := ε / 2 / (10 * H)
  have hη : 0 < η := by unfold η; positivity
  let δ := min 1 (ε / 2 / (2 + 5 / 2 * η⁻¹))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, fun B s t r hE hb ht hp hpt => ?_⟩
  refine (B.dropAux r hη ht hp hpt hb).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add ?_ ?_).trans (add_halves ε).le)
  · have b := hb.trans (min_le_left ..)
    exact (mul_le_mul_of_nonneg_left
      (by linarith only [B.energyP_le, b, hE, hH] :
        B.energy + 3 / 2 * B.energyP ≤ 10 * H) hη.le).trans
        (div_mul_cancel₀ _ (by positivity : 10 * H ≠ 0)).le
  · exact (le_div_iff₀' (by positivity : 0 < 2 + 5 / 2 * η⁻¹)).mp (min_le_right ..)

/-!
## Applications of calibration

The following are cheap conditions in compression:

* paired error is small
* defect is small at chosen orthogonal charges
* compressed slope is small (with a bound in terms of the identity charge)
-/

variable {κ H δ : ℝ} {m : ℕ}

omit [Palette] in
private lemma cheap_of_cal (cal : Calibrated) (L : ℝ)
    {r : (B : Bench) → B.State → Frame B.ι m → ℝ}
    (hd : 0 < δ) (rs : ∀ B s, Slow (r B s)) (rp : ∀ B s F, 0 ≤ r B s F)
    (ra : ∀ (B : Bench) (s : B.State) ε, 0 < ε → B.energy ≤ H → B.Tuned s ε →
      av (cols B.ι m) (r B s) ≤ L * ε) :
    Cheap κ H m (fun B s F => r B s F ≤ δ) := by
  refine Cheap.bound hd rs rp fun ε he => ?_
  have hL : 0 < max L 1 := lt_max_of_lt_right zero_lt_one
  have pos := div_pos he hL
  obtain ⟨n, hn⟩ := cal κ H _ pos
  refine ⟨n, fun B s hk hE hR => (ra B s _ pos hE (hn B s hk hE hR)).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left ..) pos.le).trans (mul_div_cancel₀ _ hL.ne').le

namespace Bench
variable (B : Bench) (s : B.State)

private lemma slow_pairedErr : Slow (fun F : Frame B.ι m => (B.compress F).pairedErr s) := by
  change Slow (fun F => av (white (Fin m)) (fun x =>
    B.misfit s true ((shrink F).map (twin x)) ^ 2))
  fun_prop

private lemma pairedErr_nonneg : 0 ≤ B.pairedErr s := by
  unfold pairedErr
  exact av_nonneg fun _ => sq_nonneg _

private lemma av_pairedErr :
    av (cols B.ι m) (fun F => (B.compress F).pairedErr s) =
      radial m 2 * av (base B.ι) (fun z => B.misfit s true z ^ 2) := by
  refine shrink_paired (p := fun z => B.misfit s true z ^ 2) (by fun_prop) (fun a _ z => ?_)
  rw [misfit, misfit, (B.quad_test _).map_smul,
    s.G_smul (sq_nonneg _) (B.test_nonneg _ _), B.quad_c.map_smul,
    B.pc_smul s (sq_nonneg _), dist_dil (sq_nonneg _), mul_pow, ← pow_mul]

end Bench

public lemma Calibrated.pairedErr (cal : Calibrated) (hd : 0 < δ) :
    Cheap κ H m (fun B s F => (B.compress F).pairedErr s ≤ δ) := by
  refine cheap_of_cal cal (radial m 2) hd (fun B s => B.slow_pairedErr s)
    (fun B s F => (B.compress F).pairedErr_nonneg s) fun B s ε _ _ ht => ?_
  rw [B.av_pairedErr]
  exact mul_le_mul_of_nonneg_left (ht.fit true) (radial_nonneg ..)

open MeasureTheory

omit [Palette] in
private lemma mp_signed (ι : Type*) [Fintype ι] {a : ℝ} (ha : a^2 = 1) (i j : Fin m) :
    MeasurePreserving (fun F => ((F i).1, a • (F j).2)) (cols ι m) (base ι) := by
  simpa [run_def, Pi.single_apply] using
    mp_run ι (Pi.single i 1, Pi.single j a) (by simp) (by simpa [sq] using ha)

omit [Palette] in
private lemma av_C_bound (D : Coin m) (B : Bench) (h : B.energy ≤ H) :
    av (cols B.ι m) (fun F => wnorm B.w (B.C F D)) ≤
      ∑ i, ∑ j, |D i j| * √H := by
  calc
    _ ≤ av (cols B.ι m) (fun F =>
          ∑ i, ∑ j, |D i j| * wnorm B.w (B.c ((F i).1, (F j).2))) := by
        refine av_mono (fun F => ?_) (slow_wnorm (Slow.const _) (B.slow_C D))
        rw [B.C_apply]
        refine (wnorm_sum_le B.w_nonneg ..).trans (Finset.sum_le_sum fun i _ =>
          (wnorm_sum_le B.w_nonneg ..).trans (Finset.sum_le_sum fun j _ => ?_))
        rw [wnorm_smul B.w_nonneg]
    _ ≤ _ := by
        simp only [av_sum, av_const_mul]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have mp := mp_signed B.ι (one_pow _) i j
        simp only [one_smul] at mp
        rw [av_comp mp (fun z => wnorm B.w (B.c z))]
        exact Real.le_sqrt_of_sq_le ((sq_av_le (by fun_prop)).trans h)

public lemma Calibrated.split (cal : Calibrated) {A D : Coin m}
    (split : SplitPair A D) (hd : 0 < δ) :
    Cheap κ H m (fun B s F => B.defect s (B.C F A) (B.C F D) ≤ δ) := by
  refine cheap_of_cal cal (∑ i, ∑ j, |D i j| * √H) hd
    (fun B s => B.slow_defect s (B.slow_C A) (B.slow_C D))
    (fun B s _ => B.defect_nonneg s _ _) fun B s ε he hE ht => ?_
  rw [split.av_charge B (fun p => B.defect s p.1 p.2) (by fun_prop), mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (av_C_bound D B hE) he.le)
  rw [← av_const_mul]
  have slow := B.slow_C D
  exact av_mono fun _ => ht.fee _

/-! ## Slope after compression

For each original column (also allowing sign change) the optimizer
is typically well approximated by its comparison flag, so the latter
supports the degree approximately. Support merges across columns
using low defect for orthogonal charges. For all columns together
(with common sign choice), the resulting comparison flag has size
`wnorm B.w (B.C F 1)`.
-/

namespace Bench

variable (B : Bench) (s : B.State)

private def Supports (X : B.P.Swatch) (v : B.Lane → ℝ) (δ : ℝ) : Prop :=
  ∀ y, s.ok y → s.D y X ≤ pair (B.pc s v) y + δ * size y

private lemma supports_test {b z} (hd : 0 ≤ δ) (h : B.misfit s b z ^ 2 ≤ δ ^ 2) :
    B.Supports s (B.test b z) (B.c z) δ := by
  intro y hy
  refine (s.G_support (B.test_nonneg b z) hy).trans (sub_le_iff_le_add'.mp ?_)
  exact (abs_le.mp (abs_pair_sub_left ..)).2.trans
    (mul_le_mul_of_nonneg_right (le_of_sq_le_sq h hd) (size_nonneg _))

private lemma merge {X Y : B.P.Swatch} {v w : B.Lane → ℝ}
    (hd : 0 < δ) (hx : B.Supports s X v (δ/3)) (hy : B.Supports s Y w (δ/3))
    (h : B.defect s v w ≤ (δ/3)^2 / 2) :
    B.Supports s (X + Y) (v + w) δ := by
  intro y hok
  rw [map_add]
  have e : √(2 * B.defect s v w) ≤ δ / 3 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp h⟩
  linarith only [mul_le_mul_of_nonneg_right e (size_nonneg y), B.pair_sum_pc_le s v w y,
    hx y hok, hy y hok]

private lemma of_supports {X : B.P.Swatch} {v : B.Lane → ℝ}
    (h : B.Supports s X v δ) {y : s.F} (hy : s.ok y) :
    s.D y X ≤ (wnorm B.w v + δ) * size y := by
  rw [add_mul, ← B.size_pc s]
  exact (h y hy).trans (add_le_add (pair_le ..) le_rfl)

end Bench

namespace Calibrated

variable (cal : Calibrated)
include cal

private lemma signed (b : Bool) {a : ℝ} (ha : a^2 = 1) (i : Fin m) (hd : 0 < δ) :
    Cheap κ H m (fun B s F =>
      B.Supports s (B.test b ((F i).1, a • (F i).2)) (B.C F (a • Matrix.single i i 1)) δ) := by
  have h : Cheap κ H m (fun B s F => B.misfit s b ((F i).1, a • (F i).2) ^ 2 ≤ δ ^ 2) := by
    refine cheap_of_cal cal 1 (by positivity : 0 < δ^2)
      (by intros; fun_prop) (fun _ _ _ => sq_nonneg _) fun B s ε _ _ ht => ?_
    rw [av_comp (mp_signed B.ι ha i i) (fun z => B.misfit s b z ^ 2), one_mul]
    exact ht.fit b
  refine h.mono fun B s F h => ?_
  have eq : B.C F (a • Matrix.single i i 1) = B.c ((F i).1, a • (F i).2) := by
    rw [map_smul, B.C_single]
    simp only [Bench.c, map_smul]
  rw [eq]
  exact B.supports_test s hd.le h

private lemma signed_sum (b : Bool) {a : ℝ} (ha : a^2 = 1)
    (S : Finset (Fin m)) (hd : 0 < δ) :
    Cheap κ H m (fun B s F =>
      B.Supports s (∑ i ∈ S, B.test b ((F i).1, a • (F i).2))
        (B.C F (a • ∑ i ∈ S, Matrix.single i i 1)) δ) := by
  induction S using Finset.induction generalizing δ with
  | empty =>
    refine Cheap.of_all fun B s F y _ => ?_
    simpa [Bench.pc_zero] using mul_nonneg hd.le (size_nonneg y)
  | @insert i S hi ih =>
    have pos : 0 < δ/3 := by positivity
    refine ((cal.signed b ha i pos).and ((ih pos).and
      (cal.split (split_single hi ha) (by positivity : 0 < (δ/3)^2 / 2)))).mono ?_
    rintro B s F ⟨hi', hS, h⟩
    rw [Finset.sum_insert hi, Finset.sum_insert hi, smul_add, map_add]
    exact B.merge s hd hi' hS h

private lemma signed_all (b : Bool) {a : ℝ} (ha : a^2 = 1) :
    Cheap κ H m (fun B s F => ∀ y, s.ok y →
      s.D y (∑ i, B.test b ((F i).1, a • (F i).2)) ≤
        (wnorm B.w (B.C F 1) + 1) * size y) := by
  have ea : |a| = 1 := by cash only [ha]
  refine (cal.signed_sum b ha Finset.univ zero_lt_one).mono fun B s F h y hy => ?_
  have h' := B.of_supports s h hy
  rwa [Matrix.sum_single_one, map_smul, wnorm_smul B.w_nonneg, ea, one_mul] at h'

private lemma trace (b : Bool) :
    Cheap κ H m (fun B s F => size (s.G ((B.compress F).trace b)) ≤
      (m : ℝ)⁻¹ * (wnorm B.w (B.C F 1) + 1)) := by
  refine ((cal.signed_all b (one_pow _)).and
    (cal.signed_all b (by norm_num : (-1:ℝ)^2=1))).mono ?_
  rintro B s F ⟨h₁, h₂⟩
  simp only [one_smul, neg_smul, Prod.mk.eta] at h₁ h₂
  refine s.size_G_le ((B.compress F).trace_nonneg b)
    (mul_nonneg (by positivity) (add_nonneg (wnorm_nonneg ..) zero_le_one)) fun y hy => ?_
  rw [B.compress_trace, map_smul, smul_eq_mul, map_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add (h₁ y hy) (h₂ y hy)) (by positivity)).trans_eq
    (by ring)

public lemma slope :
    Cheap κ H m (fun B s F => (B.compress F).slope s ≤
      2 * ((m : ℝ)⁻¹ * (wnorm B.w (B.C F 1) + 1))) := by
  refine ((cal.trace false).and (cal.trace true)).mono ?_
  rintro B s F ⟨h₁, h₂⟩
  rw [two_mul]
  exact (s.size_G_add_le ((B.compress F).trace_nonneg false)
    ((B.compress F).trace_nonneg true)).trans (add_le_add h₁ h₂)

end Calibrated

end OAI.NumberTheory.BSD.GFrame
