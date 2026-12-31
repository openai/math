module

public import OAI.Algebra.Langlands.Miracle.Local
public import OAI.Algebra.Langlands.Miracle.Regular
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# Miracle flatness
-/

public section

namespace OAI.Algebra.Langlands.Miracle

open IsLocalRing RingTheory.Sequence

variable {R M S : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
  [Module R M] [Module S M]

variable [IsNoetherianRing R] [IsNoetherianRing S] [Module.Finite S M]

open scoped Pointwise in
private lemma flatAux [SMulCommClass R S M] (n : ℕ) {xs : List R} (he : xs.length = n)
    (hm : (Ideal.ofList xs).IsMaximal)
    (h : ∀ x ∈ xs, ∃ y ∈ (⊥ : Ideal S).jacobson, ∀ m : M, y • m = x • m)
    (hr : IsWeaklyRegular M xs) :
    Module.Flat R M := by
  induction n generalizing R M with
  | zero =>
      obtain rfl : xs = [] := List.length_eq_zero_iff.mp he
      simp only [Ideal.ofList_nil] at hm
      have : Nontrivial R := ⟨0, 1, fun he => hm.isPrime.one_notMem he.symm⟩
      have hf : IsField R := by
        by_contra h
        exact lt_irrefl _ (Ideal.bot_lt_of_maximal _ h)
      let := hf.toField
      infer_instance
  | succ n ih =>
      cases xs with
      | nil => simp at he
      | cons x xs =>
        obtain ⟨y, hy, e⟩ := h x List.mem_cons_self
        rw [isWeaklyRegular_cons_iff'] at hr
        apply flat_of_regular y e hy hr.1
        let N : Submodule R M := x • (⊤ : Submodule R M)
        let P : Submodule S M := { N with
          smul_mem' := by
            rintro s m hm
            obtain ⟨m, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hm
            rw [← smul_comm x]
            exact (Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨_, trivial, rfl⟩ }
        let : Module S (QuotSMulTop x M) := (inferInstance : Module S (M ⧸ P))
        have : Module.Finite S (QuotSMulTop x M) :=
          (inferInstance : Module.Finite S (M ⧸ P))
        let q := Ideal.Quotient.mk (Ideal.span {x})
        have : SMulCommClass (R ⧸ Ideal.span {x}) S (QuotSMulTop x M) := by
          constructor
          intro r s m
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨m, rfl⟩ := N.mkQ_surjective m
          exact congrArg N.mkQ (smul_comm r s m)
        apply ih (by simpa using he) _ _ hr.2
        · have hu : ((Ideal.ofList (x :: xs)).map q).IsMaximal := by
            apply Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
            rw [Ideal.mk_ker, Ideal.ofList_cons]
            exact le_sup_left
          rw [Ideal.map_ofList] at hu
          have hzero : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [List.map_cons, hzero, Ideal.ofList_cons, Ideal.span_singleton_eq_bot.mpr rfl,
            bot_sup_eq] at hu
          exact hu
        · intro a ha
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
          obtain ⟨w, hw, hwe⟩ := h z (by simp [hz])
          refine ⟨w, hw, fun m => ?_⟩
          obtain ⟨m, rfl⟩ := N.mkQ_surjective m
          exact congrArg N.mkQ (hwe m)

variable [Algebra R S] [IsScalarTower R S M]

/-- Flatness criterion by parameters in the Jacobson radical. -/
theorem flat_of_parameters {xs : List R}
    (hm : (Ideal.ofList xs).IsMaximal)
    (h : ∀ x ∈ xs, algebraMap R S x ∈ (⊥ : Ideal S).jacobson)
    (hr : IsWeaklyRegular M (xs.map (algebraMap R S))) :
    Module.Flat R M := by
  rw [isWeaklyRegular_map_algebraMap_iff] at hr
  apply flatAux (S := S) _ rfl hm _ hr
  intro x hx
  exact ⟨_, h x hx, fun m => algebraMap_smul S x m⟩

variable [IsLocalRing S]

/-- A form of miracle flatness, allowing extra fiber parameters `zs`. -/
theorem flat_of_subset_radical_append {xs : List R} {ys : List S} (zs : List S)
    (hm : (Ideal.ofList xs).IsMaximal)
    (h : ∀ x ∈ xs.map (algebraMap R S) ++ zs, x ∈ maximalIdeal S)
    (hy : ∀ y ∈ ys, y ∈ (Ideal.ofList (xs.map (algebraMap R S) ++ zs)).radical)
    (hr : IsWeaklyRegular M ys)
    (hl : xs.length + zs.length ≤ ys.length) :
    Module.Flat R M := by
  have hx := weaklyRegular_of_subset_radical h hy hr (by simpa using hl)
  apply flat_of_parameters hm _ ((isWeaklyRegular_append_iff ..).mp hx).1
  rw [jacobson_eq_maximalIdeal _ bot_ne_top]
  exact fun x hx => h _ (List.mem_append_left _ (List.mem_map_of_mem hx))

/-- Miracle flatness in relative dimension zero: `xs` generates a maximal ideal downstairs,
m-primary upstairs, and depth upstairs is at least its length. -/
theorem flat_of_primary {xs : List R} {ys : List S}
    (hm : (Ideal.ofList xs).IsMaximal)
    (hx : ((Ideal.ofList xs).map (algebraMap R S)).radical = maximalIdeal S)
    (hr : RingTheory.Sequence.IsRegular M ys)
    (hl : xs.length ≤ ys.length) :
    Module.Flat R M := by
  rw [Ideal.map_ofList] at hx
  apply flat_of_subset_radical_append [] hm _ _ hr.1 (by simpa using hl)
  · rw [List.append_nil, ← hx]
    exact fun x h => Ideal.le_radical (Ideal.subset_span h)
  · rw [List.append_nil, hx]
    suffices hk : Ideal.ofList ys ≠ ⊤ from
      fun y hy => le_maximalIdeal hk (Ideal.subset_span hy)
    intro h
    apply hr.2
    rw [h, Submodule.top_smul]

end OAI.Algebra.Langlands.Miracle
