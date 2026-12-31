module

public import OAI.NumberTheory.Langlands.FRep.FRepFactors
public import OAI.NumberTheory.Langlands.FRep.FRepDensity

/-!
# Characters

Nonzero simple characters are linearly independent, by density. All simple characters
are nonzero if the characteristic is zero or if the field is algebraically closed.
In characteristic zero, character determines semisimplification (Brauer–Nesbitt).
-/

public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

open scoped MonoidAlgebra

/-! ### Nonvanishing -/

variable {X} in
theorem char_ne_zero [CharZero k] (h : 0 < X.dim) : X.char ≠ 0 := by
  intro e
  have : (X.dim : k) = 0 := by rw [← char_one_group, e]; rfl
  exact (Nat.cast_ne_zero.mpr h.ne') this

variable {X} in
theorem Simple.char_ne_zero [IsAlgClosed k] (h : X.Simple) : X.char ≠ 0 := by
  intro e
  have hzero (p : Module.End k X) : LinearMap.trace k X p = 0 := by
    obtain ⟨a, rfl⟩ := h.density p
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [Representation.asAlgebraHom_of]
      exact congrFun e g
    | add _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | smul _ _ ha => rw [map_smul, map_smul, ha, smul_zero]
  have := h.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hx
  specialize hzero (f.smulRight x)
  rw [LinearMap.trace_smulRight, hf] at hzero
  exact one_ne_zero hzero

/-! ### Independence -/

variable {ι : Type*} (A : ι → FRep k G)

/-- For a finite linear relation among inequivalent simple characters,
the coefficient of any nonzero character vanishes. -/
theorem coeff_eq_zero_of_sum_char_eq_zero
    (hs : ∀ i, (A i).Simple) (hn : Pairwise fun i j => ¬(A i).Iso (A j))
    (s : Finset ι) (c : ι → k) (h : ∑ i ∈ s, c i • (A i).char = 0)
    (i : ι) (hi : i ∈ s) (hchar : (A i).char ≠ 0) : c i = 0 := by
  classical
  -- Extend the relation to the group algebra.
  let t (i : ι) : k[G] →ₗ[k] k :=
    LinearMap.trace k (A i) ∘ₗ (A i).ρ.asAlgebraHom.toLinearMap
  have hzero (a : k[G]) : (∑ j ∈ s, c j • t j) a = 0 := by
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      have ht (j) : t j (MonoidAlgebra.of k G g) = (A j).char g := by
        change LinearMap.trace k (A j) ((A j).ρ.asAlgebraHom _) = _
        rw [Representation.asAlgebraHom_of]
        rfl
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, ht]
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun h g
    | add _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul _ _ ha => rw [map_smul, ha, smul_zero]
  obtain ⟨g, hg⟩ : ∃ g, (A i).char g ≠ 0 := by
    by_contra! h
    exact hchar (funext h)
  -- Find an element acting like g on the i-th simple and by zero on the others.
  let p (j : ι) : Module.End k (A j) := if j = i then (A j).ρ g else 0
  have hp (j : ι) (f : (A j).Hom (A j)) (x : A j) : f (p j x) = p j (f x) := by
    unfold p
    split
    · exact f.comm g x
    · exact map_zero f
  obtain ⟨a, ha⟩ := density_simple (fun j : s => A j) (fun _ => hs _)
    (fun _ _ hj => hn (mt Subtype.ext hj)) (fun j => p j) (fun j => hp j)
  have tr (j : ι) (hj : j ∈ s) : t j a = LinearMap.trace k (A j) (p j) :=
    congrArg _ (ha ⟨j, hj⟩)
  specialize hzero a
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi] at hzero
  · rw [LinearMap.smul_apply, tr i hi, show p i = _ from ite_eq_left rfl] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right hg
  · intro j hj hji
    rw [LinearMap.smul_apply, tr j hj, show p j = 0 from ite_eq_right hji, map_zero, smul_zero]

theorem linearIndependent_char_of_ne_zero
    (hs : ∀ i, (A i).Simple) (hn : Pairwise fun i j => ¬(A i).Iso (A j))
    (h : ∀ i, (A i).char ≠ 0) :
    LinearIndependent k (fun i => (A i).char) :=
  linearIndependent_iff'.mpr fun s c hz i hi =>
    coeff_eq_zero_of_sum_char_eq_zero A hs hn s c hz i hi (h i)

theorem linearIndependent_char_algClosed [IsAlgClosed k]
    (hs : ∀ i, (A i).Simple) (hn : Pairwise fun i j => ¬(A i).Iso (A j)) :
    LinearIndependent k (fun i => (A i).char) :=
  linearIndependent_char_of_ne_zero _ hs hn (fun i => (hs i).char_ne_zero)

theorem linearIndependent_irr_char_algClosed [IsAlgClosed k] :
    LinearIndependent k (fun i : Irr k G => i.val.char) := by
  unfold Class.char
  exact linearIndependent_char_algClosed (fun i : Irr k G => i.out) Irr.simple_out
    (fun i j h => mt (i.iso_out j).mp h)

variable [CharZero k]

theorem linearIndependent_char
    (hs : ∀ i, (A i).Simple) (hn : Pairwise fun i j => ¬(A i).Iso (A j)) :
    LinearIndependent k (fun i => (A i).char) :=
  linearIndependent_char_of_ne_zero _ hs hn (fun i => char_ne_zero (hs i).dim_pos)

theorem linearIndependent_irr_char :
    LinearIndependent k (fun i : Irr k G => i.val.char) := by
  unfold Class.char
  exact linearIndependent_char (fun i : Irr k G => i.out) Irr.simple_out
    (fun i j h => mt (i.iso_out j).mp h)

/-! ### Brauer–Nesbitt -/

private theorem sum_map_injective {ι M : Type*} [AddCommMonoid M] (v : ι → M)
    (h : LinearIndependent ℕ v) :
    Function.Injective (fun s : Multiset ι => (s.map v).sum) := by
  classical
  have eq (s : Multiset ι) :
      (s.map v).sum = Finsupp.linearCombination ℕ v (Multiset.toFinsupp s) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons i s ih =>
      rw [← Multiset.singleton_add, map_add, map_add, Multiset.toFinsupp_singleton,
        Finsupp.linearCombination_single, Multiset.map_add, Multiset.sum_add, ih]
      simp
  intro s t he
  dsimp only at he
  rw [eq, eq] at he
  exact Multiset.toFinsupp.injective (h he)

theorem factors_eq_iff_char_eq : X.factors = Y.factors ↔ X.char = Y.char := by
  rw [X.char_eq_sum_factors, Y.char_eq_sum_factors]
  exact (sum_map_injective _ (linearIndependent_irr_char.restrict_scalars' ℕ)).eq_iff.symm

theorem ss_iso_iff_char_eq : X.ss.Iso Y.ss ↔ X.char = Y.char :=
  (X.ss_iso_ss Y).trans (X.factors_eq_iff_char_eq Y)

variable {X Y}

theorem Semisimple.iso_iff_char_eq (hx : X.Semisimple) (hy : Y.Semisimple) :
    X.Iso Y ↔ X.char = Y.char :=
  (hx.factors_inj hy).symm.trans (X.factors_eq_iff_char_eq Y)

theorem Simple.iso_iff_char_eq (hx : X.Simple) : X.Iso Y ↔ X.char = Y.char := by
  refine ⟨fun h => h.char, fun h => ?_⟩
  rw [← factors_eq_iff_char_eq, hx.factors] at h
  exact X.out_cl.symm.trans ((Y.factors_singleton_iff _).mp h.symm).symm

namespace Class

theorem factors_eq_iff_char_eq (x y : Class k G) : x.factors = y.factors ↔ x.char = y.char :=
  x.out.factors_eq_iff_char_eq y.out

theorem ss_eq_iff_char_eq (x y : Class k G) : x.ss = y.ss ↔ x.char = y.char :=
  (x.ss_eq_ss y).trans (x.factors_eq_iff_char_eq y)

variable {x y : Class k G}

theorem Semisimple.char_inj (hx : x.Semisimple) (hy : y.Semisimple) :
    x.char = y.char ↔ x = y :=
  (x.factors_eq_iff_char_eq y).symm.trans (hx.factors_inj hy)

theorem Simple.char_inj (hx : x.Simple) : x.char = y.char ↔ x = y :=
  hx.out.iso_iff_char_eq.symm.trans iso_out

end Class
end OAI.NumberTheory.Langlands.FRep
