module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Criteria
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Normalize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable.Global

/-! # Windows: collision argument and conclusion -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable

open BSD.P2 Filter

variable {T : Tower} {U S : DivTable T} {n : ℕ+} {w : ℚ} {M : ℕ}

private lemma ratio {w m H β d : ℝ} (hw : 0 < w) (hm : 0 < m) (hm' : m ≤ M) (hβ : 0 ≤ β)
    (hd : 0 ≤ d) (hH : constant M * (β + d / w) < H) :
    (w*m)/(w*(m+1/2)) + d/(w*H/4) < 1 := by
  have hc := constant_pos M
  have hH' : 0 < H := (show 0 ≤ constant M * (β + d/w) from mul_nonneg hc.le (by positivity)).trans_lt hH
  have hcm : 8*(m+1/2) ≤ constant M :=
    calc
      _ ≤ 8*amp M ^ 1 := by rw [pow_one,amp]; linarith
      _ ≤ _ := amp_up ((amp_const M).trans' (by norm_num)) (by decide)
  have hh : 8*(m+1/2)*d < H*w := by
    rw [← div_lt_iff₀ hw, mul_div_assoc]
    exact lt_of_le_of_lt (mul_le_mul hcm (le_add_of_nonneg_left hβ)
      (by positivity) hc.le) hH
  rw [mul_div_mul_left _ _ hw.ne']
  field_simp
  linarith

private lemma pay_loss {m L E H b d i : ℝ} (hm : 1 ≤ m) (hb : 0 < b) (hL : b ≤ L)
    (hE : m * L ≤ E) (hH : 4000 * E ≤ H)
    (hd : 0 ≤ d) (hi : i ≤ (m+1/2)*d) :
    (H+L)*i + (-H+3*b)*((m+1)*d) + 2*b*d ≤ (-H/4 - 500*E)*d := by
  have hLE := (le_mul_of_one_le_left (hb.le.trans hL) hm).trans hE
  have one : (H+L)*(m+1/2) + (-H+3*b)*(m+1) + 2*b ≤ -H/4 - 500*E := by
    have mb : m*b ≤ E := (mul_le_mul_of_nonneg_left hL (by linarith)).trans hE
    linarith
  linarith only [mul_le_mul_of_nonneg_right one hd,
    mul_le_mul_of_nonneg_left hi (show 0 ≤ H+L by linarith)]

variable {K : Type} [NormedField K] [CompleteSpace K] [IsAlgClosed K] [RegularField K] {σ : Qbar →+* K}
  {β H : ℝ} {a : U.Index n} {p : (T.X n).pts Qbar}

private lemma collision_core
    (h : U.Windows S n σ M β) (hs : S.Branch) (hu : U.Paired)
    (hp : Close S σ a p β H) (hH : constant M * β < H) {e : ℕ} (he : a.mult < e) :
    ∃ C : ℝ, ∀ᶠ d in atTop,
      ∃ V : Submodule K (S.Mon n d → K), loss V ≤ e*d + C ∧
      ∀ z ∈ V,
        ((((S.pencil n).taylor (S.point n p) d (e*d)).map σ).mulVec z = 0 ∧
        ∃ y : S.Mon n d → K,
          ‖y‖ ≤ Real.exp (-H/4*d)*‖z‖ ∧
          a.coeffs S σ ⌊(a.mult+1/2 : ℝ)*d⌋₊ (z-y) = 0) := by
  have hc := constant_pos M
  let b := H / constant M
  have hb : β < b := (lt_div_iff₀' hc).mpr hH
  have hb0 := h.nonneg.trans_lt hb
  let E := rate M (fee M b)
  have hHE : 4000 * E ≤ H := by
    have h40 := rate_big M hb0.le ((amp_const M).trans' (show (40:ℝ) ≤ _ by norm_num)) le_rfl
    calc
      _ = 100*(40*E) := by ring
      _ ≤ 100*(amp M ^ 12 * b) := by gcongr
      _ ≤ constant M * b := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (amp_up ((amp_const M).trans' (by norm_num)) (by decide)) hb0.le
      _ = H := mul_div_cancel₀ H hc.ne'
  have setup := h.almost.2 b hb
  have hL := fee_ge M hb0.le
  have hbE : b ≤ E := hL.trans setup.uu.le_rate
  have hbH : 3*b < H := by linarith only [hHE,hb0,hbE]
  obtain ⟨C,hC⟩ := setup.correct hs hu 0
  refine ⟨C,?_⟩
  filter_upwards [hC,h.suppression hb hp hbH] with d hc' hd
  let r (a : U.Index n) := ⌊(a.mult+1/2 : ℝ)*d⌋₊
  have hr (a) : (r a:ℝ) ≤ (a.mult+1/2)*d := Nat.floor_le (by positivity)
  obtain ⟨P,hP,hcorr⟩ := hc' r (fun a => by
    have h1 : (1:ℝ) ≤ a.mult := by exact_mod_cast a.pos
    have hr' : (r a:ℝ) ≤ a.mult * (d+d) :=
      (hr _).trans (by nlinarith only [h1, Nat.cast_nonneg (α:=ℝ) d])
    rw [add_zero]; exact_mod_cast hr')
  let f := (((S.pencil n).taylor (S.point n p) d (e*d)).map σ).mulVecLin
  refine ⟨LinearMap.ker f ⊓ P,
    (loss_inf ..).trans (add_le_add ((loss_ker f).trans (by simp)) hP), fun z hz => ?_⟩
  have ho := ((S.data n).le_order_sectionsBC_iff σ p d z (e*d)).mpr hz.1
  have hd' := hd z ((a.mult+1)*d) (le_trans (by exact_mod_cast Nat.mul_le_mul_right d he) ho)
  obtain ⟨y,hy,hy'⟩ := hcorr z hz.2 a
  refine ⟨hz.1,y,hy.trans (pay (b := (-H/4-500*E)*d) ?_ (norm_nonneg _)
    (le_of_eq (by unfold E; ring))),hy'⟩
  have h1 : (1:ℝ) ≤ a.mult := by exact_mod_cast a.pos
  have hm : a.mult * fee M b ≤ E :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap _)) setup.uu.pos.le
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mpr fun i => ?_
  rw [Index.coeffs_apply]
  refine (hd' i).trans (pay_mono ?_ (norm_nonneg _))
  push_cast
  exact pay_loss h1 hb0 hL hm hHE (Nat.cast_nonneg _)
    ((Nat.cast_le.mpr i.isLt.le).trans (hr _))

public theorem Windows.criteria_impl (h : U.Windows S n σ M β)
    (hs : S.Branch) (hu : U.Paired) (hw : 0 < w)
    (x : AbsoluteValue Qbar ℝ) (hx : ∀ z, ‖σ z‖ = x z) :
    U.Criteria S n w σ x M β := by
  refine ⟨h.almost.full hs hu hw hx, fun hm => h.almost.coarse hs hu hw hx hm, ?_⟩
  intro a p H hp e he d hd hH
  have hH' : constant M * β < H := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) (constant_pos M).le).trans_lt hH
  have hH0 := (mul_nonneg (constant_pos M).le h.nonneg).trans_lt hH'
  obtain ⟨C,hC⟩ := collision_core h hs hu hp hH' he
  refine ⟨K, inferInstance, inferInstance, σ, hx, by positivity, w*H/4, by positivity,
    (w:ℝ)*(a.mult+1/2), by positivity,
    ratio (by positivity) (by exact_mod_cast a.pos) (Nat.cast_le.mpr (h.cap _)) h.nonneg hd hH,
    fun ε hε => ?_⟩
  let q := (w:ℝ)*e / S.width n w
  have hW : 0 < (S.width n w : ℝ) := by exact_mod_cast S.width_pos n hw
  have hq : 0 ≤ q := by unfold q; positivity
  filter_upwards [(S.degAt_top n hw).eventually hC, S.loss_slack n hw hq hε C,
    S.eventually_degAt n hw.le] with l hv hl hk
  intro k
  let D := S.degAt n w k
  change (D:ℝ) = k*(w:ℝ) at hk
  obtain ⟨V,hV,hv'⟩ := hv
  refine ⟨V, (dimGE_loss ..).mpr ?_, ?_⟩
  · rw [sub_sub, sub_sub_cancel]
    refine hV.trans (le_trans ?_ hl)
    change e*(D:ℝ) + C ≤ q*(k*_)+_
    rw [mul_left_comm q]
    unfold q
    rw [div_mul_cancel₀ _ hW.ne', hk]
    exact le_of_eq (by ring)
  intro z hz hz1
  obtain ⟨hz',y,hy,hy'⟩ := hv' z hz
  refine ⟨?_, y, hy.trans ?_, ?_⟩
  · rw [Masks.JetZero, ← mul_assoc, ← hk, mul_comm (D:ℝ), ← Nat.cast_mul, Nat.floor_natCast]
    exact hz'
  · refine (mul_le_of_le_one_right (Real.exp_pos _).le hz1).trans (Real.exp_le_exp.mpr ?_)
    change _ * (D:ℝ) ≤ _
    rw [hk]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hε.le]
  · rw [table_pt, Index.jetZero_iff, ← mul_assoc, ← hk, mul_comm (D:ℝ)]
    exact hy'

public theorem AllWindows.criteria_impl {B : Pole} (h : U.AllWindows S n M B)
    (hs : S.Branch) (hu : U.Paired) (hw : 0 < w) :
    U.GlobalCriteria S n w M B := by
  let q := (constant M * (w : ℝ)) • B
  have hq : 0 ≤ q := smul_nonneg (mul_nonneg (constant_pos M).le (by positivity)) h.nonneg
  have hp : q.IsPin := fun z => by simp [q, h.pin z]
  have hc (x : AbsPlace) : (U.table S n w).FullLocal x.abs (q (.inl x)) := by
    obtain ⟨L,_,_,_,_,_,σ,hσ,hW⟩ := h.local_exists x
    exact (hW.criteria_impl hs hu hw x.abs hσ).full
  obtain ⟨F,E,hE⟩ := h.recovers hw
  have cert : (U.table S n w).Certified := .single hq hp hE hc
  refine ⟨⟨S.width_pos n hw, U.depth_pos hw, U.total S n w, cert, hq, hp, hc⟩, ?_⟩
  intro x _ m hm I
  obtain ⟨L,_,_,_,_,_,σ,hσ,hW⟩ := h.local_exists x
  exact hW.almost.coarse hs hu hw hσ hm I

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable
