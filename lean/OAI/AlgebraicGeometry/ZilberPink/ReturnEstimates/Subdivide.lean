module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReciprocalBall

/-! Squaring and shifting. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Polynomial OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

theorem sheetDegree_sq (E : Type) [Field E] :
    sheetDegree E (fun _ : Fin 1 => (X : E[X])^2) = 2 := by
  let p := X^2 - C (MvPolynomial.X 0 : MvPolynomial (Fin 1) E)
  have mon : p.Monic := monic_X_pow_sub_C _ (by decide)
  have eq : AdjoinRoot.root p ^ 2 = AdjoinRoot.of p (MvPolynomial.X 0) := by
    simpa [p, sub_eq_zero] using AdjoinRoot.eval₂_root p
  let φ := MvPolynomial.aeval (R := E) (fun _ : Fin 1 => (X : E[X])^2)
  let f := AdjoinRoot.liftAlgHom p φ X (by simp [p,φ])
  let g := aeval (R := E) (AdjoinRoot.root p)
  have gf : g.comp f = .id .. := by
    apply AdjoinRoot.algHom_ext'
    · ext i
      obtain rfl : i = 0 := Subsingleton.elim ..
      change g (f (AdjoinRoot.of p _)) = AdjoinRoot.of p _
      simp [f,g,φ,eq]
    · simp [f,g]
  let e := AlgEquiv.ofAlgHom f g (by ext; simp [f,g]) gf
  let := φ.toAlgebra
  have h := Algebra.finrank_eq_of_equiv_equiv (.refl (MvPolynomial (Fin 1) E))
    e.toRingEquiv (RingHom.ext fun r => by
      change φ r = f (AdjoinRoot.of p _)
      simp [f])
  exact h.symm.trans ((AdjoinRoot.powerBasis' mon).finrank.trans
    (show p.natDegree = 2 by simp [p]))

def ray (w : ℂ) : Fin 1 → ℂ := fun _ => w^2 + blue

open Real

lemma dist_sq (v w : ℂ) (K : ℝ) (h : dist (v^2) (w^2) < exp (-(2*K))) :
    ∃ x : ℂ, x^2 = v^2 ∧ dist x w < exp (-K) := by
  by_cases d : dist v w < exp (-K)
  · exact ⟨_,rfl,d⟩
  refine ⟨-v, neg_sq _, ?_⟩
  rw [dist_eq_norm, show -v - w = -(v+w) by ring, norm_neg]
  rw [dist_eq_norm] at d
  rw [dist_eq_norm, sq_sub_sq, norm_mul, show -(2*K) = -K + -K by ring, exp_add] at h
  exact lt_of_not_ge fun e => not_le.mpr h (mul_le_mul e (not_lt.mp d) (exp_nonneg _) (norm_nonneg _))

lemma request_sq {E : IntermediateField ℚ ℂ} (b : E) (hb : (b : ℂ) = blue)
    (w : ℂ) (K : ℝ) :
    Requests (omega (ray w) (2*K)) (fun _ => X^2 + C b) (algebraMap E ℂ)
      {t | dist (t X) w < exp (-K)} := by
  intro t ht d
  have e : t (C b) = blue := (RingHom.congr_fun ht b).trans hb
  have v := (dist_pi_lt_iff (exp_pos _)).mp d 0
  rw [Function.comp_apply,map_add,map_pow,e,ray,dist_add_right] at v
  obtain ⟨x,hx,dx⟩ := dist_sq _ _ _ v
  refine ⟨(aeval x).toRingHom, ?_, (aeval x).comp_algebraMap, ?_⟩
  · change dist (aeval (R := E) x X) w < exp (-K)
    simpa
  · funext i
    simp [e,hx,hb]

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
