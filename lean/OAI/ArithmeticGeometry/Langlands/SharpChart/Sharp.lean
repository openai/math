module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.SharpProduct
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Finite-pole potential for distance under sharp

Let sharp arise from a ring homomorphism out of Ainf preserving Teichmüller
norms. For integral tilt elements x,y we compute the depth of
sharp(x)−sharp(y), through (N+1)v(p), as the average depth from x to
a set of p^N partners of y, to the same truncation. See
`SharpChart.max_norm_sub` (norm form). Shared between Teich motion and
cyclotomic constructions.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

/-- An untilting chart. -/
structure SharpChart (p : ℕ) [Fact p.Prime]
    (U : Type*) [NormedField U] [IsUltrametricDist U] where
  eval : AinfC p →+* unitBall U
  norm_teich (x) : ‖eval (WittVector.teichmuller p x)‖ = ‖x‖

namespace SharpChart

variable {p : ℕ} [Fact p.Prime] {U : Type*} [NormedField U] [IsUltrametricDist U]
variable (s : SharpChart p U)
local notation "D" => unitBall (Tilt p (Cp p))

def sharp : D →* U :=
  ((unitBall U).subtype.comp s.eval).toMonoidHom.comp (WittVector.teichmuller p)

theorem norm_sharp (x) : ‖s.sharp x‖ = ‖x‖ := s.norm_teich x

theorem max_sub (x y : D) :
    max ‖(p : U)‖ ‖s.sharp x - s.sharp y‖ = max ‖(p : U)‖ ‖x-y‖ := by
  let w := WittVector.teichmuller p x - WittVector.teichmuller p y - WittVector.teichmuller p (x-y)

  have hw : w.coeff 0 = 0 := by
    change WittVector.constantCoeff w = 0
    unfold w; rw [map_sub,map_sub]; simp
  have hd : (p : AinfC p) ∣ w := by
    simpa [WittVector.digit_zero_eq, hw] using w.dvd_sub_sum 1
  obtain ⟨a,ha⟩ := hd
  have h : s.sharp x - s.sharp y - s.sharp (x-y) = (p:U) * (s.eval a : U) := by
    let e := (unitBall U).subtype.comp s.eval
    have ht := congrArg e ha
    simp only [w,map_sub,map_mul,map_natCast] at ht
    exact ht
  have hn : ‖s.sharp x - s.sharp y - s.sharp (x-y)‖ ≤ ‖(p:U)‖ := by
    rw [h,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (s.eval a).2
  rw [← s.norm_sharp]
  have le {u v : U} (h : ‖u-v‖ ≤ ‖(p:U)‖) :
      max ‖(p:U)‖ ‖u‖ ≤ max ‖(p:U)‖ ‖v‖ := by
    refine max_le (le_max_left ..) ?_
    rw [← sub_add_cancel u v]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max_right _ h)
  exact le_antisymm (le hn) (le ((norm_sub_rev ..).trans_le hn))

/-- Frobenius root. -/
def root (n : ℕ) : D ≃+* D := (AG.pfrobEquiv _ p ^ n).symm

theorem root_pow (n : ℕ) (x : D) : (root n x)^(p^n) = x := by
  rw [← Witt.pfrobEquiv_pow_apply, root, RingEquiv.apply_symm_apply]

def Epsilon (ε : D) : Prop := s.sharp ε = 1 ∧ s.sharp (root 1 ε) ≠ 1

theorem primitive {ε : D} (h : s.Epsilon ε) (N : ℕ) :
    IsPrimitiveRoot (s.sharp (root N ε)) (p^N) := by
  have pow : s.sharp (root N ε) ^ p ^ N = 1 := by rw [← map_pow,root_pow,h.1]
  cases N with
  | zero => exact ⟨pow,by simp⟩
  | succ N =>
    have e : root (N+1) ε ^ p ^ N = root 1 ε := by
      apply (AG.pfrobEquiv _ p ^ (1 : ℕ)).injective
      rw [Witt.pfrobEquiv_pow_apply,Witt.pfrobEquiv_pow_apply,root_pow,← pow_mul,
        ← pow_add,root_pow]
    have ord : orderOf (s.sharp (root (N+1) ε)) = p ^ (N+1) := by
      apply orderOf_eq_prime_pow
      · rw [← map_pow,e]
        exact h.2
      · exact pow
    rw [← ord]
    exact IsPrimitiveRoot.orderOf _

theorem max_norm_sub {ε : D} (hε : s.Epsilon ε) (N : ℕ) (x y : D) :
    max (‖(p : U)‖^(N+1)) ‖s.sharp x - s.sharp y‖ =
      max (‖(p : U)‖^(N+1))
        ((∏ i : Fin (p^N), ‖x - ε^i.val*y‖) ^ ((p : ℝ)^N)⁻¹) := by
  let a (i : Fin (p^N)) := ‖root N (x - ε^i.val*y)‖
  have hp := (Fact.out : p.Prime).pos
  have e (i : Fin (p^N)) : ‖x - ε^i.val*y‖ = a i ^ (p^N) := by
    unfold a
    rw [← norm_pow,root_pow]
  simp_rw [e]
  rw [Finset.prod_pow, ← Nat.cast_pow, Real.pow_rpow_inv_natCast
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (pow_ne_zero _ hp.ne')]
  have hx (z : D) : s.sharp z = s.sharp (root N z) ^ p ^ N := by rw [← map_pow,root_pow]
  rw [hx x,hx y]
  apply SharpProduct.max_pow_sub hp N (s.primitive hε N)
    ((s.norm_sharp _).trans_le (root N y).2) a (fun i ↦ norm_nonneg _)
  intro i
  rw [← map_pow,← map_mul,s.max_sub]
  unfold a
  rw [map_sub,map_mul,map_pow]

theorem exists_epsilon [IsAlgClosed U] (hp : (p : U) ≠ 0)
    (surj : ∀ y : U, ‖y‖ ≤ 1 → ∃ x, s.sharp x = y) :
    ∃ ε, s.Epsilon ε := by
  have : NeZero (p : U) := ⟨hp⟩
  obtain ⟨y,hy⟩ := HasEnoughRootsOfUnity.prim (M := U) (n := p)
  have hp := Fact.out (p := p.Prime)
  obtain ⟨x,rfl⟩ := surj y (by
    apply le_of_pow_le_pow_left₀ hp.ne_zero zero_le_one
    rw [← norm_pow,hy.pow_eq_one,norm_one,one_pow])
  refine ⟨(root 1).symm x, ?_, ?_⟩
  · have e := root_pow 1 ((root 1).symm x)
    rw [pow_one, RingEquiv.apply_symm_apply] at e
    rw [← e,map_pow,hy.pow_eq_one]
  · rw [RingEquiv.apply_symm_apply]
    exact hy.ne_one hp.one_lt

end SharpChart
end OAI.ArithmeticGeometry.Langlands
