module

import OAI.NumberTheory.Langlands.Fr.Deep
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Fr.Height
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
import OAI.NumberTheory.Langlands.Fr.Span
import OAI.ArithmeticGeometry.Langlands.RectangleRegularity

/-!
The colength formula near depth zero. If the inverse comparison
is integral too, the interval is zero. Otherwise normalize one
column of the inverse, and use it to peel off a rectangle. This
is an incremental version of diagonalization on reduction.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands
open Matrix Digit Filter
open scoped Topology ENNReal

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "K" => Tilt p (Cp p)

attribute [local instance] degreeAPI

section Column

variable {d : ℝ}

private lemma inv_int (c : Fr p ι) (i : ι) (v : ι → R)
    (hc : c.val = updateCol 1 i v) (he : v i * (p : R) = 1)
    (hv : ∀ j, IsInt d (v j * (p : R))) :
    IntM d (c⁻¹).val := by
  let n := (c⁻¹).val
  have h : n * c.val = 1 := Units.inv_mul _
  rw [hc, mul_updateCol, Matrix.mul_one] at h
  have h' (j k : ι) := congrArg (· j k) h
  have off (j k : ι) (hk : k ≠ i) : IsInt d (n j k) := by
    rw [show n j k = (1 : Matrix ι ι R) j k from by simpa [hk] using h' j k]
    exact intM_one j k
  intro j k
  by_cases hk : k = i
  · subst k
    have ht := h' j i
    rw [updateCol_self] at ht
    have hs : IsInt d ((n *ᵥ v) j * (p : R)) := by
      rw [ht]
      exact (intM_one j i).mul (isInt_natCast p)
    simp only [mulVec, dotProduct, Finset.sum_mul, mul_assoc] at hs
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), he, mul_one] at hs
    have := hs.sub (isInt_sum (Finset.univ.erase i)
       (fun k hk => (off j k (Finset.mem_erase.mp hk).1).mul (hv k)))
    rwa [add_sub_cancel_left] at this
  · exact off j k hk

private lemma ev_int {b : R} (hb : 0 ≤ ord b) : ∀ᶠ d in 𝓝[>] (0:ℝ), IsInt d b := by
  obtain ⟨d, hd, h⟩ := (isInt_some _).mpr hb
  filter_upwards [Ioc_mem_nhdsGT hd] with _ he
  exact h.mono he.2

private lemma step (x y : Fr p ι) (j i : ι)
    (h : ord ((x⁻¹ * y).val i j) < 0)
    (hi : ∀ k, ord ((x⁻¹ * y).val i j) ≤ ord ((x⁻¹ * y).val k j)) :
    ∃ (z : Fr p ι) (v : ι → R),
      deg z = deg x - 1 ∧
      (x⁻¹ * z).val = updateCol 1 i v ∧ v i * (p : R) = 1 ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ),
        (∀ k, IsInt d (v k * (p : R))) ∧ (SubAt d x y → SubAt d z y) := by
  obtain ⟨b, he, hb, hpos⟩ := pivot h
  let m := (x⁻¹ * y).val
  let v := b • m.col j
  let a := updateCol 1 i v
  have ha : a.det * (p : R) = 1 := by
    unfold a
    rw [← cramer_apply, cramer_one]
    exact he
  have hdet := isUnit_iff_exists_inv.mpr ⟨_, ha⟩
  let c : Fr p ι := (Matrix.isUnit_iff_isUnit_det a).mpr hdet |>.unit
  have hc : c.val = a := rfl
  refine ⟨x * c, v, ?_, by rw [inv_mul_cancel_left]; exact hc, he, ?_⟩
  · rw [deg_mul]
    have h' := congrArg ord ha
    rw [ord_mul hdet p_is_unit, ord_p, ord_one] at h'
    change deg x + ord a.det = _
    omega
  · have h' : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ k, IsInt d (v k * (p : R)) :=
      eventually_all.mpr fun k => ev_int (hpos _ (hi k))
    filter_upwards [h', ev_int hb] with d hv hb'
    refine ⟨hv, fun hxy => ?_⟩
    rw [SubAt, ← mul_assoc, Units.val_mul, hc]
    unfold a
    rw [mul_updateCol, Matrix.mul_one]
    intro k l
    by_cases hl : l = i
    · subst l
      rw [updateCol_self]
      unfold v m
      rw [mulVec_smul]
      change IsInt d (b * ((y⁻¹ * x).val * (x⁻¹ * y).val) k j)
      rw [← Units.val_mul, mul_assoc, mul_inv_cancel_left, inv_mul_cancel, Units.val_one]
      exact hb'.mul (intM_one k j)
    · simpa [hl] using hxy k l

end Column

section Length

open _root_.OAI.NumberTheory.Langlands.Witt

variable {d : ℝ}

private lemma val_deep {b : A} (hb : algebraMap A R b ∈ ideal p d) :
    ENNReal.ofReal d ≤ boxVal p b := by
  rw [ideal, Frame.algebraMap_mem_ideal, Witt.mem_bracket] at hb
  have h : ‖b.coeff 0‖ ≤ pRad p (d / logP p) := by
    rw [← WittVector.digit_pow, pow_zero, pow_one]
    exact hb 0
  rw [boxVal]
  split
  · exact le_top
  · rename_i hne
    apply ENNReal.ofReal_le_ofReal
    have hlog := Real.log_le_log ((norm_nonneg _).lt_of_ne (Ne.symm hne)) h
    rw [log_pRad, neg_mul, div_mul_cancel₀ _ (logP_pos p).ne'] at hlog
    exact le_neg.mpr hlog

private lemma atom (I : Ideal A) (hd : 0 < d) (hp : (p : A) ∈ I)
    (hl : ∀ a : A, algebraMap A R a ∈ ideal p d → a ∈ I)
    {t : R} (ht : t * (p : R) = 1)
    (hu : ∀ a ∈ I, IsInt d (algebraMap A R a * t)) :
    boxOut p ⊤ I = ENNReal.ofReal d := by
  rw [boxOut_residue p I hp]
  apply le_antisymm
  · let f := ⨅ a ∈ I, boxVal p a
    change f ≤ _
    by_contra! h
    obtain ⟨w, hw, hw'⟩ := exists_between h
    have hwf : w ≠ ⊤ := (hw'.trans_le le_top).ne
    rw [← ENNReal.ofReal_toReal hwf, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd.le] at hw
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right (logP_pos p)).mpr hw)
    have hq0 : 0 ≤ q := Rat.cast_nonneg.mp ((div_pos hd (logP_pos p)).trans hq).le
    have e := hl (boxBracket p q) (by
      rw [ideal, Frame.algebraMap_mem_ideal]
      exact Witt.bracket_anti hq.le (mem_bracket_box hq0))
    apply hw'.not_ge
    calc
      f ≤ boxVal p (boxBracket p q) := iInf₂_le _ e
      _ ≤ ENNReal.ofReal w.toReal := by
        rw [boxVal_boxBracket]
        exact ENNReal.ofReal_le_ofReal ((lt_div_iff₀ (logP_pos p)).mp hq').le
      _ = w := ENNReal.ofReal_toReal hwf
  · apply le_iInf₂
    intro a ha
    obtain ⟨b, hb⟩ := hu a ha
    have hb' := Ideal.mul_mem_right (p : R) _ hb
    rw [sub_mul, mul_assoc, ht, mul_one] at hb'
    rw [boxVal_congr p (b := a - b * p) (by rw [sub_sub_cancel]; exact dvd_mul_left ..)]
    apply val_deep
    rwa [map_sub, map_mul, map_natCast]

variable {x z : Fr p ι}

/-- A cyclic step measured in the ambient module. -/
private lemma length_step (hd : 0 < d) (i : ι) (v : ι → R)
    (hc : (x⁻¹ * z).val = updateCol 1 i v) (he : v i * (p : R) = 1)
    (hv : ∀ k, IsInt d (v k * (p : R))) :
    SubAt d x z ∧ boxOut p (span d z) (span d x) = ENNReal.ofReal d := by
  have hle : SubAt d x z := by
    simpa only [SubAt, _root_.mul_inv_rev, inv_inv] using inv_int (x⁻¹ * z) i v hc he hv
  let w := z.val.col i
  let L := LinearMap.toSpanSingleton A (ι → R) w
  have hz (j : ι) : (x⁻¹).val *ᵥ z.val.col j = ((1 : Matrix ι ι R).updateCol i v).col j := by
    rw [← hc]; rfl
  have hi : (x⁻¹).val *ᵥ w = v := by rw [hz]; ext k; exact updateCol_self ..
  have hs : (⊤ : Submodule A A).map L ⊔ span d x = span d z := by
    refine le_antisymm (sup_le ?_ hle.span) (sup_le ?_ (le_trans deep_le_span le_sup_right))
    · rintro _ ⟨a, -, rfl⟩
      apply (span d z).smul_mem
      exact (show LinearMap.range (cols z.val) ≤ span d z from le_sup_left) ⟨_, cols_single ..⟩
    · rintro _ ⟨a, rfl⟩
      rw [← (Pi.basisFun A ι).sum_repr a, map_sum]
      apply sum_mem
      intro j _
      rw [map_smul, Pi.basisFun_apply, cols_single]
      apply Submodule.smul_mem
      by_cases h : j = i
      · subst j
        exact Submodule.mem_sup_left ⟨1, trivial, one_smul _ _⟩
      · apply Submodule.mem_sup_right
        rw [mem_span, hz]
        intro k
        simpa [col, h] using intM_one (p := p) (d := d) k j
  refine ⟨hle, ?_⟩
  rw [← hs, boxOut_sup_left, boxOut_map]
  have e (a : A) : a ∈ (span d x).comap L ↔ ∀ k, IsInt d (algebraMap A R a * v k) := by
    change a • w ∈ span d x ↔ _
    have hw : a • w = algebraMap A R a • w := by
      funext k
      exact Algebra.smul_def a (w k)
    rw [hw, mem_span, mulVec_smul, hi]
    rfl
  refine atom _ hd ((e _).mpr ?_) ?_ he (fun a ha => (e a).mp ha i)
  · intro k; rw [map_natCast, mul_comm]; exact hv k
  · intro a ha
    exact (e a).mpr fun k => isInt_of_mem (Ideal.mul_mem_right _ _ ha)

end Length

private lemma short_aux (y : Fr p ι) (n : ℕ) :
    ∀ x : Fr p ι, deg x - deg y < n →
      ∀ᶠ d in 𝓝[>] (0:ℝ), SubAt d x y →
        boxOut p (span d y) (span d x) =
          ENNReal.ofReal (d * ((deg x : ℝ) - deg y)) := by
  induction n with
  | zero =>
    intro x hn
    filter_upwards [self_mem_nhdsWithin] with d hd
    intro h
    have := h.deg_le hd
    omega
  | succ n ih =>
    intro x hn
    by_cases h : ∀ i j, 0 ≤ ord ((x⁻¹ * y).val i j)
    · have he : ∀ᶠ d in 𝓝[>] (0:ℝ), SubAt d y x :=
        eventually_all.mpr fun i => eventually_all.mpr fun j => ev_int (h i j)
      filter_upwards [self_mem_nhdsWithin, he] with d hd he
      intro hxy
      rw [boxOut_zero he.span, le_antisymm (he.deg_le hd) (hxy.deg_le hd),
        sub_self, mul_zero, ENNReal.ofReal_zero]
    · push Not at h
      obtain ⟨k, j, h⟩ := h
      obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
        (fun i => ord ((x⁻¹ * y).val i j)) ⟨k, Finset.mem_univ _⟩
      obtain ⟨z, v, hz, hc, he, int⟩ :=
        step x y j i ((hi k (Finset.mem_univ _)).trans_lt h)
          (fun l => hi l (Finset.mem_univ _))
      filter_upwards [self_mem_nhdsWithin, int, ih z (by omega)] with d hd hx ih
      intro hxy
      change 0 < d at hd
      have hzy := hx.2 hxy
      obtain ⟨hxz, hl⟩ := length_step hd i v hc he hx.1
      rw [← boxOut_add hzy.span hxz.span, ih hzy, hl,
        ← ENNReal.ofReal_add (hzy.deg_mul_nonneg hd.le) hd.le, hz]
      push_cast
      congr 1
      ring

public lemma short_span (x y : Fr p ι) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), SubAt d x y →
      boxOut p (span d y) (span d x) =
        ENNReal.ofReal (d * ((deg x : ℝ) - deg y)) :=
  short_aux y ((deg x - deg y).toNat + 1) x (by omega)

end OAI.NumberTheory.Langlands.Fr
