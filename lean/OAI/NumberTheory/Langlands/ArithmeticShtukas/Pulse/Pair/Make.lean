module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Defs
public import OAI.NumberTheory.Langlands.PlaceTower
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Root
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Foundation

/-! A scalar normalizing a covector on a fixed rational lattice. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open _root_.NumberField

open LatticeModifications Period Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField}

/-- A primitive scalar reading on the rational lattice. -/
structure Scale (K : AddSubgroup (ι → ℚ)) (L : Lines ι E) (i : ι) where
  F : GField
  incl : E ≤ F
  c : F
  y : K →+ 𝓞 F
  eval (x : K) : (y x : F) = c * GField.incl incl (L.coord x i)
  prim : Ideal.span (Set.range y) = ⊤

private lemma elem (M : GL ι E) (i : ι) : ∃ j, M.val i j ≠ 0 := by
  by_contra! h
  have e : (M.val * M.inv) i i = 0 := by simp [Matrix.mul_apply, h]
  rw [M.val_inv] at e
  simp at e

open scoped nonZeroDivisors in
private lemma denom (Λ : Period ι) (L : Lines ι E) (i : ι) :
    (∃ x : Λ.rat, L.coord x i ≠ 0) ∧
    ∃ d : E, d ≠ 0 ∧ ∀ x : Λ.rat, IsIntegral ℤ (d * L.coord x i) := by
  obtain ⟨g, hg⟩ := Λ.exists_match
  let M := L.coeff * castQ E g
  have eq (x : ι → ℚ) :
      L.coord (lin g x) i = (M.val *ᵥ (algebraMap ℚ E ∘ x)) i := by
    simp only [Lines.coord, M, Units.val_mul, ← mulVec_mulVec, val_castQ, lin_apply]
    refine congrArg (fun y => (L.coeff.val *ᵥ y) i) (funext fun j => ?_)
    rw [← RingHom.map_mulVec]
    simp
  constructor
  · obtain ⟨j, hj⟩ := elem M i
    let e : ι → ℚ := Pi.single j 1
    have he : lin g e ∈ Λ.rat := by
      refine hg.rat.mpr (mem_rat_std.mpr fun k => ⟨(Pi.single j 1 : ι → ℤ) k, ?_⟩)
      simp [Pi.single_apply, e]
    refine ⟨⟨_, he⟩, ?_⟩
    change L.coord (lin g e) i ≠ 0
    rw [eq]
    have e' : algebraMap ℚ E ∘ e = Pi.single j 1 := by
      ext; simp [Pi.single_apply, e]
    rw [e']
    simpa using hj
  · obtain ⟨b, hb⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (𝓞 E)⁰ (M.val i)
    let d : E := b.val
    refine ⟨d, fun h => nonZeroDivisors.ne_zero b.property (RingOfIntegers.ext h), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := (lin g).surjective x
    change IsIntegral ℤ (d * L.coord (lin g z) i)
    rw [eq, mulVec, dotProduct, Finset.mul_sum]
    refine IsIntegral.sum _ fun j _ => ?_
    obtain ⟨m, hm⟩ := mem_rat_std.mp (hg.rat.mp hx) j
    obtain ⟨a, ha⟩ := hb j
    rw [Algebra.smul_def] at ha
    change (a : E) = d * M.val i j at ha
    rw [← mul_assoc, ← ha, Function.comp_apply, ← hm, map_intCast]
    exact a.property.mul (isIntegral_intCast _)

lemma scale (T : PlaceTower) (Λ : Period ι) (L : Lines ι E) (i : ι) :
    Nonempty (Scale Λ.rat L i) := by
  obtain ⟨⟨x, hx⟩, d, hd, h⟩ := denom Λ L i
  let f (x : Λ.rat) : 𝓞 E := ⟨_, h x⟩
  obtain ⟨F, he, b, y, hb, hy, yp⟩ := primitive T f
    ⟨x, fun e => mul_ne_zero hd hx (congrArg Subtype.val e)⟩
  let c := GField.incl he d / (b : F)
  have ev : ∀ x : Λ.rat, (y x : F) = c * GField.incl he (L.coord x i) := by
    intro x
    rw [div_mul_eq_mul_div, ← map_mul]
    exact (eq_div_iff (show (b : F) ≠ 0 from fun e => hb (RingOfIntegers.ext e))).mpr
      ((mul_comm _ _).trans (congrArg Subtype.val (hy x).symm))
  have add (x x' : Λ.rat) : y (x + x') = y x + y x' := by
    refine RingOfIntegers.ext (show (y _ : F) = (y x : F) + y x' from ?_)
    rw [ev, ev, ev, ← mul_add, ← map_add]
    have : L.coord ↑(x + x') i = L.coord x i + L.coord x' i := by
      simp [Lines.coord, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    rw [this]
  exact ⟨F, he, c, AddMonoidHom.mk' y add, ev, yp⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair
