module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Space.Slot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Artin.Residue

/-!
# Nilpotence budgets

Global block relations map to each joint slot, in the image of simultaneous restriction.
To keep types simple, `through` works in any such commutative image. It gives a degree budget
both in the block case (sharp) and without blocks (crude).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

open scoped IsMulCommutative
open Artin

namespace Space.Spec

variable {S : Space n} (a : S.Spec)

instance : Nontrivial (S.slot a) :=
  Submodule.nontrivial_iff_ne_bot.mpr a.property

/-- If normalization mod an ideal gives one at generators, it gives one at all exponents. -/
private lemma propagate {R : Type} [CommRing R] (g : Lag n → R) (I : Ideal R)
    (g0 : g 0 = 1) (gadd : ∀ k l, g (k+l) = g k * g l)
    (gen : ∀ i, g (e i) - 1 ∈ I)
    (k) : g k - 1 ∈ I := by
  let H : AddSubgroup (Lag n) :=
    { carrier := {k | g k - 1 ∈ I}
      zero_mem' := show g 0 - 1 ∈ I by simp [g0]
      add_mem' := fun {k l} hk hl => show g (k+l) - 1 ∈ I by
        simpa [gadd, mul_sub] using I.add_mem (I.mul_mem_left (g k) hl) hk
      neg_mem' := fun {k} hk => show g (-k) - 1 ∈ I by
        simpa [mul_sub, ← gadd, g0] using I.neg_mem (I.mul_mem_left (g (-k)) hk) }
  change k ∈ H
  rw [← Finset.univ_sum_single k]
  refine H.sum_mem fun i _ => ?_
  rw [show (Pi.single i (k i) : Lag n) = k i • e i by
    ext j
    rcases eq_or_ne j i with rfl | h <;> simp [e, *]]
  exact H.zsmul_mem (gen i) (k i)

/-- Preservation of a block identity under an algebra hom. -/
private lemma mapped {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    (φ : A →ₐ[ℂ] R) (s : Finset (Fin n)) (f : Fin n → A) (r : Fin n → ℂ) :
    let L {B : Type} [CommRing B] [Algebra ℂ B] (g : Fin n → B) :=
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (g i)) =
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (algebraMap ℂ B (r i)))
    L f → L (fun i => φ (f i)) := by
  dsimp
  intro h
  simpa [Polynomial.map_prod, Polynomial.map_sub] using
    congrArg (Polynomial.map φ.toRingHom) h

private lemma through {R : Type} [CommRing R] [Algebra ℂ R] [Nontrivial R]
    (φ : S.ring →ₐ[ℂ] R)
    (nil : ∀ i, (φ (S.F (e i)) - algebraMap ℂ _ (a i)) ^ Module.finrank ℂ S.V = 0)
    {d : ℕ} (hd : d = ∑ _ : Fin n, Module.finrank ℂ S.V ∨ ∃ c : S.Blocks, d = c.cost) (k) :
    ((a.chi k)⁻¹ • φ (S.F k) - 1) ^ (d+1) = 0 := by
  let x i := φ (S.F (e i)) - algebraMap ℂ _ (a i)
  let G i := Ideal.span {x i}
  let J := Finset.univ.sup G
  have bd : Budget J d := by
    rcases hd with rfl | ⟨c, rfl⟩
    · refine budget_sup _ _ _ fun i _ => ?_
      rw [Budget, show G i = Ideal.span {x i} by rfl, Ideal.span_singleton_pow, pow_succ,
        show (x i)^_ = _ from nil i, zero_mul]
      simp
    · let g (b : S.Block) := b.legs.sup G
      have h (b : S.Block) : Budget (g b) b.cost :=
        block b.legs (fun i => φ (S.F (e i))) a b.root (fun i => ⟨_, nil i⟩)
          (mapped φ _ _ _ b.relation)
      refine (budget_sup c.family g _ (fun b _ => h b)).mono (Finset.sup_le ?_)
      intro i _
      obtain ⟨b, hb, hi⟩ := c.cover i
      exact (Finset.le_sup (f := G) hi).trans (Finset.le_sup (f := g) hb)
  apply Ideal.mem_bot.mp
  refine bd (Ideal.pow_mem_pow ?_ _)
  refine propagate (fun k => (a.chi k)⁻¹ • φ (S.F k)) J ?_ ?_ ?_ k
  · rw [show S.F 0 = 1 from Subtype.ext S.step_zero, map_one, chi_zero, inv_one, one_smul]
  · intro k l
    rw [show S.F (k+l) = S.F k * S.F l from Subtype.ext (S.step_add ..), map_mul, chi_add,
      mul_inv, smul_mul_smul_comm]
  · intro i
    have hi : x i ∈ J :=
      (J.span_singleton_le_iff_mem).mp (Finset.le_sup (f := G) (Finset.mem_univ i))
    have h := (J.restrictScalars ℂ).smul_mem (a i)⁻¹ hi
    simpa [x, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, a.ne i, chi_e] using h

private lemma through' {R : Type} [Ring R] [Algebra ℂ R] [Nontrivial R]
    (φ : S.ring →ₐ[ℂ] R)
    (nil : ∀ i, (φ (S.F (e i)) - algebraMap ℂ _ (a i)) ^ Module.finrank ℂ S.V = 0)
    {d : ℕ} (hd : d = ∑ _ : Fin n, Module.finrank ℂ S.V ∨ ∃ c : S.Blocks, d = c.cost) (k) :
    ((a.chi k)⁻¹ • φ (S.F k) - 1) ^ (d+1) = 0 := by
  have : IsMulCommutative φ.range := by
    refine ⟨⟨?_⟩⟩
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    apply Subtype.ext
    exact ((map_mul φ x y).symm.trans (congrArg _ (mul_comm x y))).trans (map_mul _ _ _)
  exact congrArg Subtype.val
    (a.through (R := φ.range) φ.rangeRestrict (fun i => Subtype.ext (nil i)) hd k)

lemma degree {d : ℕ} (hd : d = ∑ _ : Fin n, Module.finrank ℂ S.V ∨ ∃ c : S.Blocks, d = c.cost) :
    S.Degree d := fun a k =>
  a.through' a.restrict (fun i => a.primary i) hd k

end Space.Spec

lemma Space.Blocks.degree {S : Space n} (c : S.Blocks) : S.Degree c.cost :=
  Spec.degree (.inr ⟨c, rfl⟩)

lemma Space.exists_degree (S : Space n) : ∃ d, S.Degree d :=
  ⟨_, Spec.degree (.inl rfl)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
