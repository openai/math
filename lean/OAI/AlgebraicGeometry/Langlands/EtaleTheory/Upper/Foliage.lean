module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Color
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Plane

/-! Foliage from adic systems. -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open NumberTheory.Langlands.Extensions

open CategoryTheory NumberTheory.Langlands.AG Space Site

variable {s : Disk} {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)
  (A : Adic ℓ etale s.line)

def leaf : Leaf s where
  pt n u := color ι A (s.z_fixed u)
  nz n u _ := color_ne ι (s.z_fixed u)
  pow n m u := by
    rw [← color_pow]
    suffices ∀ (i j : ℕ) (h : GFFixed s.p i (s.z u)) (k : GFFixed s.p j (s.z u)),
        i = j → color ι A h = color ι A k from
      this _ _ (s.z_fixed (s.raise n m u)) _ (Nat.mul_assoc ..).symm
    rintro i _ _ _ rfl; rfl

def crown (i : ℕ) : Multiset ℂ := color ι (A.image s.proj i) s.x_fixed

def tip : Multiset ℂ := color ι A s.infy_fixed

lemma refrain_disk [LynFacts] (n : ℕ+)
    (t : (s.x_fixed.mul n).clock.Equation s.proj A A.id) :
    (crown ι A 0).powerSum n - (crown ι A 1).powerSum n + (crown ι A 2).powerSum n =
      (tip ι A).powerSum n + ∑ u, ((leaf ι A).pt n u).sum := by
  simp only [crown, tip, Multiset.powerSum, ← color_pow]
  exact color_refrain ι (s.x_fixed.mul n) A t

/-- Doubling trick. -/
lemma double_bound {R : ℝ → ℂ → Prop} {q : ℝ}
    (crude : ∀ B z, R B z → ‖z‖ ≤ B * q)
    (double : ∀ B z, R B z → R (B * B) (z * z))
    {B z} (hB : 0 < B) (h : R B z) : ‖z‖ ≤ B := by
  by_contra! hh
  have it (n : ℕ) : R (B^(2^n : ℕ)) (z^(2^n : ℕ)) := by
    induction n with
    | zero => simpa using h
    | succ n ih => rw [pow_succ, pow_mul, pow_mul, sq, sq]; exact double _ _ ih
  have one : 1 < ‖z‖ / B := (one_lt_div hB).mpr hh
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt q one
  have : q < (‖z‖/B)^(2^n : ℕ) :=
    hn.trans_le (pow_le_pow_right₀ one.le (Nat.lt_two_pow_self.le))
  rw [div_pow, lt_div_iff₀ (pow_pos hB _), ← norm_pow, mul_comm q] at this
  exact this.not_ge (crude _ _ (it n))


open Module Function

/-- A quotient of W factoring through W→U gives a spectral inclusion. -/
lemma spectrum_factor
    {U V W : Type*} [AddCommGroup U] [Module ℚ_[ℓ] U]
    [AddCommGroup V] [Module ℚ_[ℓ] V] [AddCommGroup W] [Module ℚ_[ℓ] W]
    [FiniteDimensional ℚ_[ℓ] U]
    {u : End ℚ_[ℓ] U} {v : End ℚ_[ℓ] V} (w : End ℚ_[ℓ] W)
    (a : W →ₗ[ℚ_[ℓ]] U) (b : W →ₗ[ℚ_[ℓ]] V)
    (g : ∀ x, a (w x) = u (a x)) (h : ∀ x, b (w x) = v (b x))
    (s : Surjective b) (k : ∀ x, a x = 0 → b x = 0) :
    spectrum ι v ≤ spectrum ι u := by
  have hu : ∀ x ∈ LinearMap.range a, u x ∈ LinearMap.range a := by
    rintro _ ⟨x,rfl⟩; exact ⟨_,g x⟩
  let f := ((LinearMap.ker a).liftQ b (fun x hx => k x hx)).comp
    a.quotKerEquivRange.symm.toLinearMap
  have eq (x) : f (a.rangeRestrict x) = b x := by
    have : a.rangeRestrict x = a.quotKerEquivRange ((LinearMap.ker a).mkQ x) := rfl
    rw [this, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  have sf : Surjective f := by rintro y; obtain ⟨x,rfl⟩ := s y; exact ⟨_,eq x⟩
  have := Module.Finite.of_surjective f sf
  apply le_trans (b := spectrum ι (u.restrict hu))

  · apply spectrum_le_of_surj ι f sf
    intro y
    obtain ⟨x,rfl⟩ := (LinearMap.range_eq_top.mp a.range_rangeRestrict) y
    have yg : u.restrict hu (a.rangeRestrict x) = a.rangeRestrict (w x) :=
      Subtype.ext (g x).symm
    rw [yg, eq, eq, h]
  · exact spectrum_le_of_inj ι (LinearMap.range a).subtype
      (Submodule.injective_subtype _) (fun _ => rfl)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
