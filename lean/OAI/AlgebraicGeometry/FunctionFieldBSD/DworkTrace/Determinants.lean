module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Teich
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Horizon

/-!
# Dwork score theorem
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open La Filter

abbrev Tags (g : ℕ) := Fin g ⊕ Fin g

private def d (p g : ℕ) : Tags g → ℕ := Sum.elim (fun _ => p) (fun _ => 1)

private def e (g : ℕ) : Tags g → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

private lemma weight_tags (g M : ℕ) : weight (e g) M = (2*M - 1)*g := by
  have c : Fintype.card (win M) = 2*M - 1 := by
    simp [win]; omega
  simp [weight,Fintype.sum_prod_type,Fintype.sum_sum_type,e,c,mul_comm]

variable {p g : ℕ} [Fact p.Prime] {P V : Matrix (Tags g) (Tags g) (GW p)}

private lemma columns
    (eq : V = P * Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => (p:GW p)))) :
    Columns (weakCoeffs P) (weakCoeffs V) (d p g) (e g) (p:ℚ_[p])⁻¹ := by
  refine ⟨by rintro (_|_) <;> simp [e],by rintro (_|_) <;> simp [d,e],?_⟩
  rintro i (j|j) k <;> simp [weakCoeffs,eq,e]
  · rw [mul_comm _ (p:ℚ_[p]), mul_inv_cancel_left₀ (NeZero.ne _)]
  · rw [mul_comm _ (p:GW p), GW.coeff_natMul,PadicInt.coe_mul,
        PadicInt.coe_natCast,inv_mul_cancel_left₀ (NeZero.ne _)]

theorem dwork {L : PolyFrac ℚ}
    (eq : V = P * Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => (p:GW p))))
    (moment : TeichMoment L V) :
    ∀ᶠ H : ℕ in atTop, ∀ᶠ m in atTop, ∀ F : Sel.Frame,
      (∀ k, 0 < k → k ≤ m^2 →
        WinCmp p (weakCoeffs P) (weakCoeffs V) (Sum.elim (fun _ => p) (fun _ => 1))
          k (H*m^2) _ (TΦ F (p^k))) →
      Score F p m (padicValRat p (L.eval (1+p^m)) + (((2*(H*m^2)-1)*g : ℕ):ℤ)) := by
  obtain ⟨c,r⟩ : ∃ c, Rate V c := GW.exists_support_matrix V
  let f := Rat.castHom ℚ_[p]
  filter_upwards [eventually_ge_atTop (2*(c+1))] with H h
  filter_upwards [horizon H (columns eq) (L.map f) r.dagger,
    eventually_gt_atTop 0] with m hz pos
  intro F cmp
  have sq := pow_pos pos 2
  have le := Nat.mul_le_mul_right (m^2) h
  rw [mul_assoc,add_one_mul] at le
  have s := win_score pos cmp (hz _ le_rfl
    (match_teich moment r (by omega)) (match_teich moment r (by omega)))
  have z : (probe p m : ℚ_[p]) = f (1+p^m) := by simp [probe]
  rw [weight_tags,z,PolyFrac.eval_map_apply] at s
  rw [← Padic.valuation_ratCast]
  exact s

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
