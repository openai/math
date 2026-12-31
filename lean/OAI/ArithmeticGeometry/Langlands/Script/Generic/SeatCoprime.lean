module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seat
public import OAI.NumberTheory.Langlands.ED.Code.ShiftGenerate
import OAI.ArithmeticGeometry.Langlands.Script.Generic.SeedGrow
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Translated pencil generators at a seat
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

private theorem coprime_of_unimod {I R : Type} [Fintype I] [CommRing R] (x y : R)
    (f : I → R) (hf : Unimod f) (h : ∀ i, ∃ a b, f i = a*x + b*y) :
    IsCoprime x y := by
  obtain ⟨c, hc⟩ := hf
  choose a b e using h
  refine ⟨∑ i, c i * a i, ∑ i, c i * b i, ?_⟩
  simp only [e, mul_add, ← mul_assoc] at hc
  simpa only [Finset.sum_mul, Finset.sum_add_distrib] using hc

open NumberTheory.Langlands.ED Torsion Code

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable [TorsionLaws] {R : Type} [CommRing R] [Algebra K0 R]
variable [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

local notation "w" q:max => (q : ℚ) • (1 : Width Unit)

private def up (f : P → K0) (p : Param Unit) : K0 := f (p ())

theorem Seat.shift_coprime (x : Seat Unit R) (c : P) :
    IsCoprime
      (x.read (w 2) (fun p => ushift 2 c (thetaFn^2) (p ())))
      (x.read (w 2) (fun p => ushift 2 c thetaX (p ()))) := by
  have h1 := (Width.positive_one (d := Unit)).nonneg
  obtain ⟨s⟩ := seed_exists (w 6) (h1.smul (by norm_num))
  apply coprime_of_unimod _ _ _ (s.unimod x)
  intro i
  let f : P → K0 := fun z => s.f i (fun _ => z)
  have hf : f ∈ unary 6 := s.mem i
  obtain ⟨g, hg, h, hh, e⟩ := sq_generate_shift c (by norm_num) hf
  let a := up (ushift 2 c (thetaFn^2))
  let b := up (ushift 2 c thetaX)
  have ha : a ∈ gamma (w 2) :=
    (mem_unary _ _).mp (unary_shift (by
      simpa [sq, one_add_one_eq_two] using unary_mul unary_theta unary_theta) c)
  have hb : b ∈ gamma (w 2) := (mem_unary _ _).mp (unary_shift unary_thetaX c)
  have he : s.f i = a * up g + b * up h := congrArg up e
  obtain ⟨u, hu⟩ := x.mul (w 2) (w (6-2)) (h1.smul (by norm_num)) (h1.smul (by norm_num))
  rw [← add_smul, add_sub_cancel] at hu
  refine ⟨↑u * x.read (w (6-2)) (up g), ↑u * x.read (w (6-2)) (up h), ?_⟩
  rw [he, map_add, hu _ ha (up g) hg, hu _ hb (up h) hh]
  simp only [← mul_assoc]
  exact congrArg₂ (· + ·) (mul_right_comm ..) (mul_right_comm ..)

end OAI.ArithmeticGeometry.Langlands.Script.Generic
