module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Tall

/-!
# Tall criterion via residue rank
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticGeometry.Langlands

open ArithmeticIntersections First OrdFrame Filter _root_.NumberField
open scoped Ac NNReal

variable {o : OrdFrame} {Λ : PlaceTower} {F : GField}
variable {l m : o.Axes} {p : Nat.Primes}

abbrev fleckMap (v : FinPlace F) := Ideal.Quotient.mk v.asIdeal

class PUnits : Prop where
  test {F : GField} {p : Nat.Primes} {z : 𝓞 F} :
    (∀ v : AbovePrime F p, fleckMap v.val z ≠ 0) →
    IsUnit (algebraMap (𝓞 F) (AinfOrder p F) z)

def DenseAt (p : Nat.Primes) (A : Mat F l m) : Prop :=
  ∀ᶠ i in o.U.f, ∀ v : AbovePrime F p,
    Function.Injective ((A i).map (fleckMap v.val)).mulVec

lemma pigments (F : GField) (p : Nat.Primes) :
    ∃ (c : (∀ v : AbovePrime F p, 𝓞 F ⧸ v.val.asIdeal) → 𝓞 F) (D : ℝ),
      ∀ f, house (c f : F) ≤ D ∧ ∀ v, fleckMap v.val (c f) = f v := by
  have h (f : ∀ v : AbovePrime F p, 𝓞 F ⧸ v.val.asIdeal) :
      ∃ z : 𝓞 F, ∀ v, fleckMap v.val z = f v :=
    Ideal.pi_quotient_surjective (fun {v w} hvw => v.val.isCoprime_of_ne _
      (fun h => hvw (Subtype.ext h))) f
  choose c hc using h
  obtain ⟨D,hD⟩ := (Set.finite_range (fun f => house (c f : F))).bddAbove
  exact ⟨c,D,fun f => ⟨hD (Set.mem_range_self f), hc f⟩⟩

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma projected {k : Type} [Field k] [DecidableEq κ] (A : Matrix ι κ k) :
    ∃ P : Matrix κ ι k, Function.Injective A.mulVec → P * A = 1 := by
  classical
  by_cases h : Function.Injective A.mulVec
  · obtain ⟨f,hf⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
    exact ⟨LinearMap.toMatrix' f, fun _ =>
      Matrix.toLin'.injective (by simpa [Matrix.toLin'_mul])⟩
  · exact ⟨0, fun hi => (h hi).elim⟩

lemma projected_mod [DecidableEq κ] (v : FinPlace F) (A : Matrix ι κ (𝓞 F)) :
    ∃ P : Matrix κ ι (𝓞 F ⧸ v.asIdeal), Function.Injective (A.map (fleckMap v)).mulVec →
      P * A.map (fleckMap v) = 1 := by
  let := Ideal.Quotient.field v.asIdeal
  exact projected _

variable [PUnits]

lemma square_surj [DecidableEq ι] (B : Matrix ι ι (𝓞 F))
    (h : ∀ v : AbovePrime F p, B.map (fleckMap v.val) = 1) :
    Function.Surjective ((B.map (algebraMap (𝓞 F) (AinfOrder p F))).mulVec) := by
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  let a := algebraMap (𝓞 F) (AinfOrder p F)
  change IsUnit (a.mapMatrix B).det
  rw [← a.map_det]
  refine PUnits.test fun v => ?_
  rw [RingHom.map_det]
  change (B.map _).det ≠ _
  rw [h v, Matrix.det_one]
  exact one_ne_zero

lemma DenseAt.tall {A : Mat F l m} (h : DenseAt p A) : Tall p A := by
  classical
  choose Q hQ using fun i (v : AbovePrime F p) => projected_mod v.val (A i)
  obtain ⟨c,D,hc⟩ := pigments F p
  let P : Mat F m l := fun i => Matrix.of fun j k => c (fun v => Q i v j k)
  refine ⟨P,Bound.of_uniform D (.of_forall fun _ _ _ => (hc _).1),?_⟩
  filter_upwards [h] with i hi
  refine square_surj _ fun v => ?_
  have e : (P i).map (fleckMap v.val) = Q i v :=
    Matrix.ext fun _ _ => (hc _).2 v
  rw [Matrix.map_mul, e]
  exact hQ i v (hi v)

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
