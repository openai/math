module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignQuant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOSymbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Proxy symbol calculus for Quant
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix RealArith Ultra.Grow

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {b : Budget} {m l g δ : ℝ}

lemma HighBd.diff_trans {E : Type} [NormedAddCommGroup E]
    {a c d : Hy (PS n → E)} (ha : HighBd b m (a - c)) (hc : HighBd b m (c - d)) :
    HighBd b m (a - d) :=
  (ha.add hc).congr (.of_forall (sub_add_sub_cancel ..))

lemma QTGood.proxy (hδ : 0 ≤ δ) (hs : δ < 1/200) : QTGood (1-δ) δ :=
  ⟨hδ, by rarith [hs], by rarith [hδ]⟩

namespace ProxySym

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable {a c : Hy (MSym n I J)}

lemma pair (ha : ProxySym b m a) {d : Hy (MSym n K L)} (hd : ProxySym b l d) :
    ∃ δ, 0 ≤ δ ∧ δ < 1/200 ∧ Symb b (1-δ) δ m a ∧ Symb b (1-δ) δ l d := by
  obtain ⟨δ, hx, hx', ha⟩ := ha
  obtain ⟨σ, _, hy', hd⟩ := hd
  exact ⟨max δ σ, le_max_of_le_left hx, max_lt hx' hy',
    ha.weaken (sub_le_sub_left (le_max_left ..) _) (le_max_left ..),
    hd.weaken (sub_le_sub_left (le_max_right ..) _) (le_max_right ..)⟩

lemma highJet (ha : ProxySym b m a) (k : ℕ∞) :
    HighJet b (199/200) (1/200) m k a :=
  let ⟨_, _, hx, ha⟩ := ha
  ((ha.weaken (by rarith [hx]) hx.le).of_le le_top).high

lemma high (ha : ProxySym b m a) : HighBd b m a :=
  (ha.highJet 0).highBd

lemma mono (ha : ProxySym b m a) {b' : Budget} (h : b ≤ b') : ProxySym b' m a :=
  let ⟨_, hx, hx', ha⟩ := ha
  ⟨_, hx, hx', ha.mono_budget h⟩

protected lemma zero : ProxySym (n := n) (I := I) (J := J) b m 0 :=
  ⟨0, le_rfl, by norm_num, SymOn.zero⟩

lemma add (ha : ProxySym b m a) (hc : ProxySym b m c) : ProxySym b m (a + c) :=
  let ⟨_, hx, hx', ha, hc⟩ := ha.pair hc
  ⟨_, hx, hx', ha.add hc⟩

lemma smul (ha : ProxySym b m a) {z : Hy ℂ} (hz : ‖z‖ ≲[b] 1) : ProxySym b m (z • a) :=
  let ⟨_, hx, hx', ha⟩ := ha
  ⟨_, hx, hx', ((SymOn.const_bound hz).smul ha).cong_order (zero_add _)⟩

lemma star (ha : ProxySym b m a) : ProxySym b m (fun y => (a y)ᴴ) :=
  let ⟨_, hx, hx', ha⟩ := ha
  ⟨_, hx, hx', ha.conjTranspose⟩

lemma improve [QTAPI] (ha : ProxySym b m a) (h : HighBd b l a) : ProxySym b l a := by
  obtain ⟨δ, hx, hx', ha⟩ := ha
  obtain ⟨δ', hd, hd'⟩ := exists_between hx'
  exact ⟨_, hx.trans hd.le, hd', QTAPI.improve ha (.proxy hx hx') h
    (by rarith [hd]) hd⟩

lemma order [QTAPI] (ha : ProxySym b m a) : OrdOp b m (weyl a) :=
  let ⟨_, hx, hx', ha⟩ := ha
  QTAPI.qt_order ha (.proxy hx hx') _

end ProxySym

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {a : Hy (MSym n J K)} {c : Hy (MSym n I J)}

namespace HighBd

variable {a' : Hy (MSym n J K)} {c' : Hy (MSym n I J)}

lemma prod_diff (hc : HighBd b l c) (ha' : HighBd b m a')
    (ea : HighBd b (m-g) (a-a')) (ec : HighBd b (l-g) (c-c')) :
    HighBd b (m+l-g) (fun z => a z * c z - a' z * c' z) :=
  (((ea.mat_mul hc).cong_order (show m-g+l=m+l-g by rarith)).add
    ((ha'.mat_mul ec).cong_order (by rarith))).congr (.of_forall (funext fun _ => by
      simp only [Pi.add_apply, Pi.sub_apply, Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]))

local notation "HJ" => HighJet b (199/200) (1/200)

private lemma diff (ha : HJ m 1 a) {z : Hy (PS n)} (hz : 1 ≺[b] brk z.2) :
    Ev (DifferentiableAt ℝ a z) :=
  (ha.cdAt (z := z) (j := 1) hz (by decide)).mono fun h => h.differentiableAt (by decide)

lemma pbracket_diff [QTAPI]
    (ha : HJ m 2 a) (ha' : HJ m 2 a')
    (hc : HJ l 2 c) (hc' : HJ l 2 c')
    (ea : HighBd b (m-g) (a-a')) (ec : HighBd b (l-g) (c-c')) :
    HighBd b (m+l-99/100-g/2) (pbracket a c - pbracket a' c') := by
  have good : QTGood (199/200) (1/200) := ⟨by rarith, by rarith, by rarith⟩
  have ja := QTAPI.half_gain (ha.sub ha') good ea
  have jc := QTAPI.half_gain (hc.sub hc') good ec
  have h₁ : (1 : ℕ∞) ≤ 2 := by decide
  have x := (ja.pbracket_of_le (hc.of_le h₁) (k' := 0) (by decide)).highBd
  have y := ((ha'.of_le h₁).pbracket_of_le jc (k' := 0) (by decide)).highBd
  refine ((x.cong_order ?_).add (y.cong_order ?_)).congr_high (fun z hz => ?_)
  · rarith
  · rarith
  · filter_upwards [diff (ha'.of_le h₁) hz, diff (hc'.of_le h₁) hz,
      diff ja hz, diff jc hz] with i A C X Y
    rw [Pi.add_apply, Pi.sub_apply, eq_sub_iff_add_eq, add_assoc,
      ← pbracket_add_right _ Y C, sub_add_cancel, ← pbracket_add_left X A, sub_add_cancel]

lemma weylProd_diff [QTAPI]
    (ha : HJ m 2 a) (ha' : HJ m 2 a')
    (hc : HJ l 2 c) (hc' : HJ l 2 c')
    (ea : HighBd b (m-g) (a-a')) (ec : HighBd b (l-g) (c-c'))
    (hg : g ≤ 198/100) :
    HighBd b (m+l-g) (weylProd a c - weylProd a' c') := by
  have x := prod_diff hc.highBd ha'.highBd ea ec
  have y := (pbracket_diff ha ha' hc hc' ea ec).const_smul (2 * Complex.I)⁻¹
  exact (x.add (y.mono_order (by rarith [hg]))).congr (.of_forall (funext fun z => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub, weylProd]
    exact sub_add_sub_comm ..))

lemma weylProd_low {ρ δ : ℝ} (ha : HighJet b ρ δ m 2 a) (hc : HighJet b ρ δ l 2 c) :
    HighBd b (m+l-(ρ-δ)) (fun z => weylProd a c z - a z * c z) :=
  ((ha.pbracket_of_le hc (k' := 0) (by decide)).highBd.const_smul (2 * Complex.I)⁻¹).congr
    (.of_forall (funext fun z => by rw [weylProd, add_sub_cancel_left]; rfl))

end HighBd

/-! ## A high-frequency comparison -/

private lemma brk_pow_aux (r : ℝ) (ξ : V n) :
    (brk ξ)^r * (1 - ((brk ξ)^2)⁻¹)^(r/2) = (rad ξ)^r := by
  have hb := brk_pos ξ
  have h2 (x : ℝ) (hx : 0 ≤ x) : x^r = (x^2)^(r/2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat,
      show 2 * (r/2) = r by rarith]
  have hp : 0 < (brk ξ)^2 := pow_pos hb _
  have he : (brk ξ)^2 * (1 - ((brk ξ)^2)⁻¹) = (rad ξ)^2 := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ hp.ne', brk_sq_rad, add_sub_cancel_left]
  rw [h2 _ hb.le, ← Real.mul_rpow hp.le
    (nonneg_of_mul_nonneg_right (he.ge.trans' (sq_nonneg _)) hp), he, ← h2 _ (rad_nonneg _)]

lemma highBd_brk_sub_freqRad (r : ℝ) :
    HighBd (n := n) b (r-2) (fun z => brk z.2 ^ r - freqRad r z) := by
  intro z hz
  let w : Hy ℝ := brk z.2
  let d : Hy ℝ := (w^2)⁻¹
  have hw : Tendsto @w uf atTop := tendsto_atTop.2 fun t =>
    (rad_gt_high hz t).mono fun h => h.le.trans (rad_le_brk _)
  have hd : Tendsto @d uf (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide)).comp hw)
  let f := fun x : ℝ => 1 - (1-x)^(r/2)
  have hf : ContDiffAt ℝ 1 f 0 :=
    contDiffAt_const.sub ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (by simp))
  obtain ⟨C, hC⟩ := (hf.differentiableAt (by decide)).isBigO_sub.bound
  have hC' : Ev (‖f d‖ ≤ C * d) :=
    (hd.eventually hC).mono fun _ h => by
      simpa only [show f 0 = 0 by simp [f], sub_zero, d,
        Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))] using h
  have he : ‖f d‖ ≲[b] d := by ugrow [hC']
  refine (.trans (.of_ev_eq ?_)
    (((Budget.Bound.refl (w^r)).mul he).trans (.of_ev_eq ?_)))
  · refine .of_forall ?_
    intro i
    symm
    rw [← Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ w from brk_nonneg _) r),
      ← norm_mul]
    dsimp [f, d, w, freqRad]
    rw [mul_sub, mul_one, brk_pow_aux]
  · refine .of_forall ?_
    intro i
    rw [Real.rpow_sub (brk_pos _) r 2, Real.rpow_two, div_eq_mul_inv]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
