module
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.API
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.WidthInput
import OAI.NumberTheory.BSD.RADCOM.EC.RR.Characteristic
import OAI.NumberTheory.BSD.RADCOM.HMat.Positive
import OAI.NumberTheory.BSD.RADCOM.HMat.Diag

/-!
# Concentration

Still over an algebraically closed field. For nonsingular width, cohomology
is concentrated in one degree. Proof by diagonalizing with a good (p-safe)
matrix B, pulling by B and applying the doubled calculation.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.RRAux
open CategoryTheory AG AG.Space

variable {F : Type} [Field F]

private lemma good_prime (h : (2:F) ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∀ n : ℕ, ¬ p ∣ n → (n:F) ≠ 0 := by
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp|hp
  · refine ⟨_, hp, fun hz => h ?_, fun n => mt (ringChar.spec F n).mp⟩
    simpa using (ringChar.spec F 2).mpr (hz ▸ dvd_rfl)
  · refine ⟨3, by decide, by decide, fun n hn hz => hn ?_⟩
    exact dvd_trans (hp.symm ▸ dvd_zero _) ((ringChar.spec F _).mp hz)

variable {ι : Type}

private lemma isUnit_safe [Finite ι] {B C : QMat ι ι}
    {n : ℕ} (he : B * C = n • 1) (hn : n ≠ 0) : IsUnit B := by
  apply QMat.isUnit_of_mul_eq_one (B := (n : ℝ)⁻¹ • C)
  rw [QMat.mul_smul, he, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀]
  exact_mod_cast hn

private lemma diagonal_ne [Finite ι] {V : HMat ι}
    (hv : V.Diagonal) (hu : IsUnit V.mat) (j : ι) :
    V.diagonal j ≠ 0 := by
  rw [hv.eq_diag, HMat.mat_diag] at hu
  have hz := QMat.isUnit_diag.mp hu j
  exact fun h => hz (by rw [h]; rfl)

private lemma index_le [Fintype ι] (d : ι → ℤ) : index d ≤ Nat.card ι := by
  calc
    index d ≤ ∑ _j : ι, (1 : ℕ) :=
      Finset.sum_le_sum fun j _ => by split <;> decide
    _ = Nat.card ι := by simp [Nat.card_eq_fintype_card]

private lemma index_pos [Fintype ι] {V : HMat ι} {d : ι → ℤ}
    (hd : ∀ j, (d j : ℝ) = 4 * V.diagonal j) (h : V.PosDef) :
    index d = 0 := by
  refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
  have hj : 0 < (d j : ℝ) := (hd j).symm ▸ mul_pos (by norm_num) (h.diagonal_pos j)
  exact not_lt_of_gt (by exact_mod_cast hj)

private lemma index_neg [Fintype ι] {V : HMat ι} {d : ι → ℤ}
    (hd : ∀ j, (d j : ℝ) = 4 * V.diagonal j) (h : (-V).PosDef) :
    index d = Nat.card ι := by
  have hz (j : ι) : d j < 0 := by
    rw [← Int.cast_lt_zero (R := ℝ), hd]
    exact mul_neg_of_pos_of_neg (by norm_num) (by simpa using h.diagonal_pos j)
  simp [index,hz,Nat.card_eq_fintype_card]

variable [EllInput] [Coh] [WidthInput] [DiagInput] [UnaryRR]
variable [Finite ι] {E : Curve} [E.Smooth F] [IsAlgClosed F]
variable {I : OptI F} {c : ι → Color} {L : Line (E.powX F c)} {W : HMat ι}

private lemma concentration (h : E.HasWidth I c L W) (hu : IsUnit W.mat) :
    ∃ q, q ≤ Nat.card ι ∧ L.Concentrated q ∧
      (W.PosDef → q = 0) ∧ ((-W).PosDef → q = Nat.card ι) := by
  let := Fintype.ofFinite ι
  have w := WidthInput.get E I c
  obtain ⟨p,hp,h2,hp'⟩ := good_prime (Curve.Smooth.two (E := E) (R := F)).ne_zero
  obtain ⟨B,C,n,hpn,hB,hC,he,hdiag⟩ := DiagInput.safe (w.integral h) hp h2
  have hb := isUnit_safe he (fun hz => hpn (hz ▸ dvd_zero _))
  have hu' : IsUnit (W.pull B).mat := ((QMat.isUnit_adj.mpr hb).mul hu).mul hb
  obtain ⟨d,hd,hm⟩ := w.model (w.linear h hB) hdiag
  have hne (j : ι) : d j ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℝ), hd]
    exact mul_ne_zero (by norm_num) (diagonal_ne hdiag hu' j)
  refine ⟨_,index_le d, ?_, fun hz => index_pos hd (hz.pull (QMat.isUnit_iff_isFullCol.mp hb)), ?_⟩
  · refine concentrated_pull L (E.lin I c c B) (E.lin I c c C) n
      (by rw [Int.cast_natCast]; exact hp' n hpn)
      (by rw [natCast_zsmul]; exact w.comp hB hC n he)
      (hm.concentrated hne)
  · intro hz
    apply index_neg hd
    rw [← HMat.neg_pull]
    exact hz.pull (QMat.isUnit_iff_isFullCol.mp hb)

variable [CubeLaw]

omit [EllInput] [Coh] [WidthInput] [DiagInput] [UnaryRR] [Finite ι]
  [E.Smooth F] [IsAlgClosed F] [CubeLaw] in
private lemma surface_eq_one (q : ℕ) (hle : q ≤ 2) (hc : L.Concentrated q)
    (he : L.euler < 0) : q = 1 := by
  rw [Line.euler, euler_concentrated _ _ q hc] at he
  have : (-1:ℝ) ^ q < 0 := lt_of_not_ge fun hz =>
    (not_lt_of_ge (mul_nonneg hz (Nat.cast_nonneg _))) he
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
  · norm_num at this
  · rfl
  · norm_num at this

public theorem geometric (h : E.HasWidth I c L W) {q : ℕ} (hc : Curve.RRCase W q) :
    L.Concentrated q ∧ (Module.finrank F (L.H q) : ℝ) = W.det := by
  let := Fintype.ofFinite ι
  have hw := (WidthInput.get E I c).integral h
  have ha := HMat.det_eq_abs_complexDet
    (W := W) (hw.mat.coeff.tint.entriesIn Color.tintCoeff_le_qComplex)
  have he := euler_eq h
  have hu : IsUnit W.mat := by
    cases hc with
    | pos hp => exact hp.isUnit
    | neg hn => simpa using hn.isUnit
    | surface _ hn =>
      apply HMat.det_pos.mp
      rw [ha]; exact abs_pos.mpr hn.ne
  obtain ⟨j,hj,hL,hp,hn⟩ := concentration h hu
  have hq : j = q := by
    cases hc with
    | pos hz => exact hp hz
    | neg hz => exact hn hz
    | surface h2 hz => exact surface_eq_one j (h2 ▸ hj) hL (he.trans_lt hz)
  subst q
  refine ⟨hL,?_⟩
  rw [ha, ← he]
  exact (abs_euler_concentrated _ _ j hL).symm

end OAI.NumberTheory.BSD.RADCOM.RRAux
