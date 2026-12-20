module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Coeff
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MerTilt

/-! Compatibility of coefficient choices with tilts and expansion. -/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry BFlag Surf

variable {k : Type} [Field k] {d n m r : ℕ}

namespace Surf.Jet
variable (T : ℕ) (j : Fin 3)

lemma pow_mu (a : ℕ) : (mu T j : Jet k (Mark d) n) ^ a = mu (a*T) j :=
  (pow_mul' ..).symm

lemma cut_mu (h : m ≤ n) : cut h (mu T j : Jet k (Mark d) n) = mu T j := by
  fin_cases j <;> simp [mu]

lemma vert_mu : Vert 0 (mu T j : Jet k (Mark d) n) := by
  apply Bound.pow_zero
  fin_cases j
  · exact vert_x
  · exact vert_axis _
  · exact Bound.one

lemma hor_mu : Hor 0 (mu T j : Jet k (Mark d) n) :=
  (vert_mu T j).toHor

end Surf.Jet

namespace Panel
variable (P : Panel k d) (T : ℕ) (j : Fin 3)

lemma pow_coeff (a : ℕ) : P.coeff T j ^ a = P.coeff (a*T) j :=
  (pow_mul' ..).symm

lemma pow_coeffD (a : ℕ) : P.coeffD n T j ^ a = P.coeffD n (a*T) j := by
  unfold coeffD; rw [← map_pow, pow_coeff]

lemma pow_coeffR0 (a : ℕ) : P.coeffR0 n T j ^ a = P.coeffR0 n (a*T) j := by
  unfold coeffR0; rw [← map_pow, pow_coeffD]

namespace Tilt
variable {P T j} (U : P.Tilt r) (T : ℕ) (j : Fin 3)

lemma raw_coeff : U.hom.rawMap (P.coeff T j) = P.coeff T j ^ r := by
  rw [pow_coeff]
  fin_cases j <;> simp [coeff, U.raw_x, U.raw_y, U.raw_z, pow_mul]

lemma coeffD_map (h : m ≤ r*n) :
    (U.onD h).rawMap (P.coeffD n T j) = P.coeffD m T j ^ r :=
  U.onD_raw h (U.raw_coeff ..)

lemma coeffR0_map (h : m ≤ r*n) :
    (U.onD h).r0 (P.coeffR0 n T j) = P.coeffR0 m T j ^ r := by
  unfold coeffR0
  rw [Scheme.Hom.r0_rawR0, U.coeffD_map, map_pow]

end Tilt

variable [IsAlgClosed k] [ExpansionLaw]

lemma expn_coeffR0 : P.expn n (P.coeffR0 n T j) = Jet.mu T j := by
  rw [coeffR0_eq]
  fin_cases j <;> simp [Jet.mu, Jet.axis_Y_add_W]

lemma mu_mem_merLine : Jet.mu T j ∈ P.merLine n (P.HD n ^ T) := by
  rw [← P.expn_coeffR0]
  exact P.expn_mem_merLine (P.reg_coeffR0 ..)

variable {P}

lemma Tilt.inflate_mu (U : P.Tilt r) [NeZero r] (o : U.Over) (h : m ≤ r*n) :
    Jet.inflate r h (Jet.mu T j : Jet k (Mark d) n) = Jet.mu T j ^ r := by
  rw [← P.expn_coeffR0, ← P.expn_tilt U o, U.coeffR0_map, map_pow, P.expn_coeffR0]

end Panel
end OAI.AlgebraicGeometry.FunctionFieldBSD
