module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Duo
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.TestBranch

/-!
# Matching frequency clearing in a Test sector
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open ENV BKF

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
variable {T : Test p A}

private lemma shift_pair (sound : T.Sound) (k j : ℤ) (h : k+1 ≤ j) :
    ∃ (m : ℕ) (u v : A), p^m * T.y (ξ p k) =
      T.x (ξ p k)*u + T.y (δ p j)*v := by
  have kj : (↑(k+1) : Cut) ≤ j := by exact_mod_cast h
  let r := δ p k * jump p (↑(k+1)) j
  have co : Coaway p (T.y r) (T.x (ξ p k)) := by
    rw [show T.y r = _ from map_mul T.y _ _]
    apply Coaway.mul <;> apply Coaway.symm <;> rw [Coaway.iff_away]
    · exact sound.xξ_yδ _ (by apply Coaway.unit) le_rfl
    · exact sound.xξ_yjump _ (by apply Coaway.unit) kj (.inr (by exact_mod_cast lt_add_one k))
  obtain ⟨t,eq⟩ := (jump_assoc_succ p k).dvd
  have a : r * ξ p k = δ p j * t := by
    unfold r
    rw [eq, ← mul_assoc, mul_right_comm _ _ (jump p k _),
        δ_mul_jump p (by exact_mod_cast (lt_add_one k).le), δ_mul_jump p kj]
  obtain ⟨m,u,v,e⟩ := co
  refine ⟨m, v * T.y (ξ p k), T.y t * u, ?_⟩
  rw [e, add_mul, mul_right_comm _ u _, ← map_mul, a, map_mul]
  ring

private lemma outer (p : ℕ) [Fact p.Prime] (c : ℝ) (k i : ℤ) :
    ∃ j : ℤ, k+1 ≤ j ∧ leg p 0 c ∣ Light.const (phi p i (δ p j)) := by
  obtain ⟨x,b⟩ := (ix p c).step.finite_range.bddAbove
  obtain ⟨n,h⟩ : ∃ n : ℤ, x ≤ n := by
    cases x
    · exact ⟨0,bot_le⟩
    · exact ⟨_,le_rfl⟩
  let j := max (k+1) (n-i)
  refine ⟨j,le_max_left .., Steps.dvd_iff.mpr fun r => ?_⟩
  change _ ∣ phi p i (δ p j)
  rw [phi_δ, leg_apply, ix_zero, jump_bot]
  apply δ_dvd
  have : n ≤ j+i := sub_le_iff_le_add.mp (le_max_right ..)
  exact (b ⟨r,rfl⟩).trans (h.trans (by exact_mod_cast this))

namespace Duo

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (D : Duo p R M)
variable {I J : Gap p}

lemma mask_left (f : Light p) (v) :
    D.mask I J (D.x f v) = D.x f (D.mask I J v) := by
  simp only [mask, Module.End.mul_apply]
  rw [← D.xy]
  exact commute_apply D.x.toMonoidHom _ _ _

lemma mask_right (f : Light p) (v) :
    D.mask I J (D.y f v) = D.y f (D.mask I J v) := by
  rw [← mask_flip]
  exact D.flip.mask_left f v

lemma crossing (sound : T.Sound) (k i : ℤ) (c : ℝ) :
    ∃ m : ℕ, ∀ {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (D : Duo p R M) (φ : A →ₙ+* Module.End R M)
    (_ : ∀ a, φ (T.x a) = D.x (Light.const a) * D.mask I J)
    (_ : ∀ a, φ (T.y a) = D.y (Light.const (phi p i a)) * D.mask I J)
    (v) (_ : D.mask I J v ∈ D.hole (Light.spike p k) (Light.spike p (k+i))),
    p^m • D.mask I J v ∈ D.hole (Light.spike p k) (leg p 0 c) := by
  obtain ⟨j,kj,dvd⟩ := outer p c k i
  obtain ⟨m,u,z,h⟩ := shift_pair sound k j kj
  refine ⟨m,fun D φ x y v hv => ?_⟩
  obtain ⟨a,b,e⟩ := D.mem_hole.mp hv

  rw [← D.mask_idem, Module.End.mul_apply, ← e, map_add, mask_left, mask_right, smul_add]
  apply Submodule.add_mem
  · exact nsmul_mem (D.hole_left _) _
  have hm : p^m • T.y (ξ p k) = T.x (ξ p k)*u + T.y (δ p j)*z := by
    rw [nsmul_eq_mul, Nat.cast_pow]
    exact h
  have hp := LinearMap.congr_fun (congrArg φ hm) b
  rw [map_nsmul, LinearMap.smul_apply, map_add, map_mul, map_mul,
      x, y, y, phi_ξ, LinearMap.add_apply] at hp
  apply D.hole_dvd (dvd_refl _) dvd
  exact D.mem_hole.mpr ⟨D.mask I J (φ u b),D.mask I J (φ z b),hp.symm⟩


lemma cleaned {k j : ℤ} (clean : T.Clean k)
    (φ : A →ₙ+* Module.End R M)
    (x : ∀ a, φ (T.x a) = D.x (Light.const a) * D.mask I J)
    (y : ∀ a, φ (T.y a) = D.y (Light.const (phi p (j-k) a)) * D.mask I J)
    {v} (hv : v ∈ D.hole (Light.spike p k) (Light.spike p j)) :
    D.mask I J v ∈ LinearMap.range (D.x (Light.spike p k)) := by
  obtain ⟨a,b,rfl⟩ := D.mem_hole.mp hv
  obtain ⟨t,e⟩ := (clean k le_rfl).dvd
  have hy := congrArg φ e
  rw [map_mul, y, x, phi_ξ, add_sub_cancel] at hy
  refine ⟨D.mask I J a + D.mask I J (φ t b), ?_⟩
  rw [map_add, map_add, mask_left, mask_right]
  exact congrArg _ (LinearMap.congr_fun hy.symm b)

lemma fitted {l h : ℝ} {i : ℤ}
    (fit : Fits I J i l h)
    (gap : ∀ U, (∀ k, ¬ Could l h I U k) → D.mask I U = 0) :
    D.mask I J = D.x I.zone.ind := by
  have e : 0 < Real.log p := I.low.trans_lt (I.pos.trans_le I.high)
  rw [fit.piece (D.mask I) e (fun _ _ _ h => D.mask_join' h) gap]
  simp [mask]

end Duo

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
