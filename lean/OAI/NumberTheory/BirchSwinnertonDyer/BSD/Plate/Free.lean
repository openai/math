module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

/-! Over a PID, submodules of free modules are free (without finite rank assumption). -/

open Module

variable {R M F : Type*} [CommRing R] [IsDomain R]
variable [AddCommGroup M] [Module R M]

omit [IsDomain R] in
private theorem echelon_walk {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    (a : ι → M →ₗ[R] R)
    (lead : ∀ x : M, x ≠ 0 → ∃ i, a i x ≠ 0 ∧ ∀ j, i < j → a j x = 0)
    (S : Submodule R M)
    (step : ∀ i x, a i x ≠ 0 → (∀ j, i < j → a j x = 0) →
      ∃ y ∈ S, a i y = a i x ∧ ∀ j, i < j → a j y = 0) :
    ⊤ ≤ S := by
  intro x _
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨i,hi,h⟩ := lead x hx
  clear hx
  induction i using WellFoundedLT.induction generalizing x with
  | ind i ih =>
    obtain ⟨y,hy,e,he⟩ := step i x hi h
    suffices x - y ∈ S from (S.sub_mem_iff_left hy).mp this
    by_cases h0 : x - y = 0
    · simp [h0]
    obtain ⟨k,hk,hs⟩ := lead _ h0
    have hki : k < i := by
      by_contra! hn
      rcases hn.eq_or_lt with rfl | hl
      · exact hk (by rw [map_sub,e,sub_self])
      · exact hk (by rw [map_sub,h _ hl,he _ hl,sub_self])
    exact ih _ hki trivial hk hs

private theorem echelon_independent {ι : Type*} [LinearOrder ι]
    (a : ι → M →ₗ[R] R) (v : ι → M)
    (nz : ∀ i, a i (v i) ≠ 0)
    (hi : ∀ i j, i < j → a j (v i) = 0) :
    LinearIndependent R v := by
  classical
  rw [linearIndependent_iff']
  intro s g e b hb
  by_contra hn
  let t := s.filter (g · ≠ 0)
  have ht : t.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb,hn⟩⟩
  let j := t.max' ht
  obtain ⟨hj,hgj⟩ : j ∈ s ∧ g j ≠ 0 := Finset.mem_filter.mp (t.max'_mem ht)
  replace e := congrArg (a j) e
  rw [map_zero, map_sum, Finset.sum_eq_single j] at e
  · rw [map_smul, smul_eq_mul] at e
    exact mul_ne_zero hgj (nz _) e
  · intro i hi' hij
    by_cases h0 : g i = 0
    · simp [h0]
    have ilt : i < j := lt_of_le_of_ne
      (t.le_max' i (Finset.mem_filter.mpr ⟨hi', h0⟩)) hij
    rw [map_smul, hi _ _ ilt, smul_zero]
  · exact fun h => (h hj).elim

open Submodule.IsPrincipal

variable [IsPrincipalIdealRing R]

private theorem echelon_free {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    (a : ι → M →ₗ[R] R)
    (lead : ∀ x : M, x ≠ 0 → ∃ i, a i x ≠ 0 ∧ ∀ j, i < j → a j x = 0) :
    Free R M := by
  let cut (i : ι) : Submodule R M :=
    { carrier := {x | ∀ j, i < j → a j x = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun hx hy j hj => by rw [map_add,hx _ hj,hy _ hj,zero_add]
      smul_mem' := fun _ _ hx j hj => by rw [map_smul,hx _ hj,smul_zero] }
  let I (i) : Ideal R := (cut i).map (a i)
  have h (i) : ∃ x ∈ cut i, a i x = generator (I i) :=
    Submodule.mem_map.mp (generator_mem (I i))
  choose v hv ev using h
  let w (i : { i // a i (v i) ≠ 0 }) := v i.val
  have hli : LinearIndependent R w :=
    echelon_independent (fun i => a i.val) _ (fun i => i.prop) (fun i j => hv i.val j.val)
  refine Free.of_basis (Basis.mk hli (echelon_walk a lead _ ?_))
  intro i x hn hxi
  have hx : a i x ∈ I i := Submodule.mem_map.mpr ⟨_,hxi,rfl⟩
  obtain ⟨r,hr⟩ := (mem_iff_generator_dvd _).mp hx
  rw [← ev] at hr
  have nz : a i (v i) ≠ 0 := fun e => hn (by rw [hr,e,zero_mul])
  refine ⟨r • v i, Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,nz⟩,rfl⟩),
    by rw [map_smul, smul_eq_mul, hr, mul_comm], (cut i).smul_mem _ (hv i)⟩

theorem free_of_injective [AddCommGroup F] [Module R F] [Free R F]
    (f : M →ₗ[R] F) (hf : Function.Injective f) : Free R M := by
  let b := Free.chooseBasis R F
  obtain ⟨lo,wf⟩ := exists_wellFoundedLT (Free.ChooseBasisIndex R F)
  refine echelon_free (fun i => (b.coord i).comp f) ?_
  intro x hx
  let s := (b.repr (f x)).support
  have hs : s.Nonempty := Finsupp.support_nonempty_iff.mpr
    (b.repr.map_ne_zero_iff.mpr ((map_ne_zero_iff _ hf).mpr hx))
  exact ⟨_, Finsupp.mem_support_iff.mp (s.max'_mem hs), fun j hj =>
    not_ne_iff.mp fun h => hj.not_ge (s.le_max' _ (Finsupp.mem_support_iff.mpr h))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
