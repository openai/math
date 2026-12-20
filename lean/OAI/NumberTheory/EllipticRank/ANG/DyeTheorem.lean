module

public import OAI.NumberTheory.EllipticRank.ANG.Dye
public import OAI.NumberTheory.EllipticRank.ANG.Spill.Dyed

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind Gate OAI.NumberTheory.RankCircuits DeskTheory.Proof Spectrum

private lemma tiny (x : ℝ) (eps : 0 < x) (big : 1000000 ≤ x⁻¹) :
    x⁻¹ * x⁻¹ * (x⁻¹^2 / x⁻¹^100100) ≤ x^100000 := by lcash

private lemma numbers (d : Dial) (A : Type) (card : (Nat.card A : ℝ) ≤ d.eps⁻¹) :
    ∃ H : ℝ, 2 ≤ H ∧ d.eps ≤ 1/2 ∧ (d.N:ℝ) ≤ d.eps⁻¹ ∧
      (H^3)^(2 * Fintype.card (Housing.Axis d.d)) ≤ Real.exp (d.N/2) ∧
      (2 * Fintype.card (Housing.Axis d.d) : ℝ) * Nat.card A *
        spillage (2 * d.eps⁻¹) H ≤ d.eps^100000 := by
  have eps := d.eps_pos
  have large := d.d_large
  have dn := d.d_N
  have ne : (d.N:ℝ) ≤ d.eps⁻¹ := by
    lcash [d.N_n,d.n_H,d.H_s,d.s_pos,d.eps_s]
  have hh : 2 ≤ d.eps⁻¹ ^ 100100 := by lcash
  have hs : d.eps ≤ 1/2 := by lcash
  have log : 0 ≤ Real.log d.eps⁻¹ := Real.log_nonneg (by lcash)
  have ax : 2 * (Fintype.card (Housing.Axis d.d) : ℝ) ≤ 3*d.d := by
    simp [Housing.Axis,Housing.Tag]; cash only [large]
  have growth : ((d.eps⁻¹ ^ 100100)^3)^(2 * Fintype.card (Housing.Axis d.d)) ≤
      Real.exp (d.N/2) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    simp only [Real.log_pow]
    push_cast
    refine (mul_le_mul_of_nonneg_right ax (by positivity)).trans ?_
    lcash only [large,dn,d.eps_N,log]
  refine ⟨_,hh,hs,ne,growth,?_⟩
  unfold spillage
  have ae := ax.trans (show (3:ℝ)*d.d ≤ d.eps⁻¹ from
    le_trans (by lcash only [large,dn]) ne)
  have big : 1000000 ≤ d.eps⁻¹ := d.N_large.trans ne
  have lin : 2*(2*d.eps⁻¹) + 8 ≤ d.eps⁻¹^2 := by nlinarith only [big]
  calc
    _ ≤ d.eps⁻¹ * d.eps⁻¹ * (d.eps⁻¹^2 / d.eps⁻¹^100100) := by
      exact mul_le_mul (mul_le_mul ae card (by positivity) (by positivity))
        (div_le_div_of_nonneg_right lin (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := tiny _ eps big

variable [WAPI] [PrismAPI] {d : Dial} {E : Studio (Housing.Axis d.d)} [IsGalois ℚ E.K]

theorem dye (est : Estate E.kit) : Dye d E := by
  intro A _ T trim side τ X k l z x y g live live' c a box grazes card sn width m _
  have eps := d.eps_pos
  obtain ⟨H,hh,hs,ne,growth,fee⟩ := numbers d A card
  refine Shaded.mono (dyed (L := 2 * d.eps⁻¹) est g (by positivity) hh sn ?_
    live live' c a box grazes eps.le hs) le_rfl (mul_le_mul_of_nonneg_left growth sn) ?_
  · intro i
    rw [mul_right_comm]
    calc _ ≤ Real.exp d.eps⁻¹ * Real.exp (d.N/2) :=
           mul_le_mul (width i) growth (by positivity) (Real.exp_pos _).le
         _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by cash only [ne])
  · rw [← mul_assoc, ← mul_assoc] -- regroup
    apply mul_le_mul_of_nonneg_right _ (div_pos E.D_pos E.Z_pos).le
    exact fee

end OAI.NumberTheory.EllipticRank.ANG
