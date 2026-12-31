module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Hit
import OAI.NumberTheory.Langlands.PlacePt.PointRational
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.ArithmeticGeometry.Langlands.CycloRes

/-!
# Auxiliary wind laws
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Wind

open ArithmeticGeometry.Langlands

open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

theorem Hit.conjugate {l : LieQuotient K} {q j z} (h : Hit l q j z) (g : TimeGroup K) :
    Hit l q j (g * z * g⁻¹) := by
  obtain ⟨s,x,hx,u,hu,e⟩ := h
  refine ⟨?_, g • x, by simpa, g*u*g⁻¹, ?_, by rw [map_mul, map_mul, e, ← map_mul, ← map_mul]⟩
  · rw [scale_mul, scale_mul, scale_inv, mul_comm (scale g), mul_assoc,
      mul_inv_cancel₀ (scale_ne_zero _), mul_one, s]
  · change _ • _ = _
    change u • x = x at hu
    rw [mul_smul, mul_smul, inv_smul_smul, hu]

variable {p : ℕ} [Fact p.Prime] {q : Nat.Primes}

theorem cyclo_facts (hne : q ≠ ⟨p, Fact.out⟩) :
    (cyclo ℚ p (place q).aFrob : ℤ_[p]) = q.val ∧
    ∀ g ∈ AbsGal.inertia (place q).Comp, cyclo ℚ p ((place q).loc.galMap g) = 1 := by
  have eq : (place q).p = q := FinPlace.ratEquiv.apply_symm_apply _
  have ne : (place q).p.val ≠ p := by rw [eq]; exact fun e => hne (Subtype.ext e)
  constructor
  · have h := (place q).cycloQ_aFrob ne
    rw [FinPlace.q_rat, eq] at h
    exact Subtype.ext (h.trans (PadicInt.coe_natCast _).symm)
  · intro g hg
    refine Units.ext (Subtype.ext ?_)
    change cycloQ ℚ p _ = 1
    rw [cycloQ_galMap]
    apply cycloQ_inertia _ hg
    rwa [FinPlace.resChar_comp]

theorem blow_tate {I : Type} [DecidableEq I]
    (n : ℕ) (l : LieQuotient K) {S : Finset Nat.Primes} (h : ⟨p, Fact.out⟩ ∈ S) :
    (tate n).Blow (Rotor.tate K p (Unit × I) n) l S := by
  have ne (q) (hq : q ∉ S) : q ≠ ⟨p,Fact.out⟩ := fun e => hq (e.symm ▸ h)
  refine ⟨Rotor.lesser_tate n l, fun _ _ => fair_tate _ _,
    fun _ _ => xAt_tate _ _ _ (fun _ _ e => e.1), fun q hq g => pAt_tate _ _ _ ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, mul_comm (cyclo ℚ p g), mul_inv_cancel_right]
    exact (cyclo_facts (ne q hq)).1
  · intro q hq g hg
    simp [Rotor.tate, Rotor.twist, Rotor.trivial, (cyclo_facts (ne q hq)).2 g hg]

end OAI.NumberTheory.Langlands.BlochKato.TP.Wind
