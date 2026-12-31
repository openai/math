module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.ValPrism
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Ainf.Kernel

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open ArithmeticGeometry.Langlands NumberTheory.Langlands

open _root_.WittVector

variable (p : ℕ) [Fact p.Prime]

abbrev Cflat := unitBall (Tilt p (Cp p))

def primitive : AinfC p :=
  teichmuller p (Tilt.pFlat p) - p

lemma primitive_coeff : (primitive p).coeff 0 = Tilt.pFlat p := by
  change constantCoeff (primitive p) = _
  rw [primitive, map_sub, map_natCast]; simp

lemma primitive_generator : Ainf.Generator (primitive p) :=
  Ainf.generator_of_norm
    (by rw [primitive, map_sub, Ainf.theta_teichmuller, map_natCast, sub_eq_zero]
        exact Subtype.ext (Tilt.sharp_pFlat p))
    (by rw [primitive_coeff, Tilt.norm_pFlat])

lemma primitive_root (m : ℕ) : ∃ (a : Inte p) (b : Cflat p),
    b ^ p ^ m = (primitive p).coeff 0 ∧ a ^ p ^ m = p ∧
      Ainf.theta p (Cp p) (teichmuller p b) = inc p a := by
  let q : ℚ := ((p : ℚ)^m)⁻¹
  have hp : 0 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq : q * (p^m : ℕ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  have hn : pRad p q ≤ 1 := by rw [← pRad_zero p, pRad_le_pRad]; dsimp [q]; positivity
  have scale (n : ℕ) : Tilt.scale p q ^ n = Tilt.scale p (q * n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, ← Tilt.scale_add, Nat.cast_succ, mul_add, mul_one]
  refine ⟨⟨QpBar.scale p q, by rwa [mem_unitBall, QpBar.norm_scale]⟩,
    ⟨Tilt.scale p q, by rwa [mem_unitBall, Tilt.norm_scale]⟩, ?_, ?_, ?_⟩
  · rw [primitive_coeff]
    apply Subtype.ext
    change Tilt.scale p q ^ _ = Tilt.scale p 1
    rw [scale, hq]
  · apply Subtype.ext
    change QpBar.scale p q ^ _ = (p : QpBar p)
    rw [← QpBar.scale_mul_nat, hq, QpBar.scale_one]
  · rw [Ainf.theta_teichmuller]
    exact Subtype.ext (Tilt.sharp_scale p q)

def fontaine : Prism p :=
  Prism.ofWitt (algebraMap _ (AinfC p)) (Ainf.theta p (Cp p)) (primitive p)
    (Ainf.theta_surjective p _) (primitive_generator p).theta_eq_zero
    (primitive_generator p).regular.1 (primitive_root p)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
