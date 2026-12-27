module

public import Mathlib.RingTheory.Length
public import Mathlib.LinearAlgebra.Determinant

/-!
# An elementary determinant divisibility lemma
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

open Module

theorem det_dvd_of_exact [Free R M] [Module.Finite R M]
    (f : End R M) (g : M →ₗ[R] N) (h : Function.Exact f g)
    {π : R} (hp : ∀ a, IsUnit (1-π*a))
    {k : ℕ} (hlen : length R N ≤ k) : LinearMap.det f ∣ π^k := by
  classical
  let I := Free.ChooseBasisIndex R M
  let b := Free.chooseBasis R M
  let S (v : I → M) := Submodule.span R (Set.range (g ∘ v))
  suffices aux : ∀ n : ℕ, ∀ t : Finset I, ∀ v, (∀ i ∉ t, g (v i) = 0) →
      Order.height (S v) ≤ n → LinearMap.det f ∣ π^n * b.det v by
    rw [Module.length_eq_height] at hlen
    simpa [Basis.det_self] using aux k Finset.univ b (by simp) ((Order.height_mono le_top).trans hlen)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro v hv _
      choose w hw using fun i => (h _).mp (hv i (by simp))
      rw [show v = f ∘ w from (funext hw).symm, Basis.det_comp]
      exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    | @insert i t hi ind =>
      intro v hv hl
      let u := Function.update v i
      have vm j : g (v j) ∈ S v := Submodule.subset_span ⟨_,rfl⟩
      have le w (hw : g w ∈ S v) : S (u w) ≤ S v := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        by_cases h : j=i <;> simpa [u,h] using (by first | exact hw | exact vm j)
      let w := π • v i
      have ne : b.det (u w) = π * b.det v := by simp [u,w,AlternatingMap.map_update_smul]
      rcases (le w (by rw [show w=_ from rfl,map_smul]; exact (S v).smul_mem _ (vm i))).eq_or_lt with e|l
      · have lift (x) (hx : x ∈ S (u w)) :
            ∃ y, g y = x ∧ b.det (u w) ∣ b.det (u y) := by
          induction hx using Submodule.span_induction with
          | mem _ h =>
            obtain ⟨j,rfl⟩ := h
            refine ⟨_,rfl,?_⟩
            unfold u; by_cases e : j=i
            · rw [e,Function.update_self]
            · rw [Function.update_of_ne e, AlternatingMap.map_update_self _ _ (Ne.symm e)]
              exact dvd_zero _
          | zero => exact ⟨0,map_zero _,by simp [u]⟩
          | add _ _ _ _ a b =>
            obtain ⟨y,rfl,a⟩ := a
            obtain ⟨z,rfl,b⟩ := b
            exact ⟨_,map_add _ _ _,by unfold u; rw [AlternatingMap.map_update_add]; exact dvd_add a b⟩
          | smul r _ _ a =>
            obtain ⟨y,rfl,a⟩ := a
            exact ⟨_,map_smul _ _ _,by
              unfold u; rw [AlternatingMap.map_update_smul _ _ _ r,smul_eq_mul]; exact dvd_mul_of_dvd_right a _⟩
        obtain ⟨y,gy,a,ha⟩ := lift _ (e.symm ▸ vm i)
        have z : g (v i-y)=0 := by rw [map_sub,gy,sub_self]
        apply (hp a).dvd_mul_right.mp
        have hy : b.det (u (v i-y)) = b.det v * (1-π*a) := by
          unfold u; rw [AlternatingMap.map_update_sub,Function.update_eq_self, ha, ne]; ring
        rw [mul_assoc, ← hy]
        apply ind _ _ ((Order.height_mono (le _ (by rw [z]; exact zero_mem _))).trans hl)
        intro j hj
        by_cases e : j=i
        · simpa [u,e] using z
        · simpa [u,e] using hv j (by simp [e,hj])
      · have m := (Order.height_strictMono l (((Order.height_mono l.le).trans hl).trans_lt (by simp))).trans_le hl
        cases n with
        | zero => simp at m
        | succ n =>
          rw [Nat.cast_succ,ENat.lt_add_one_iff (by simp)] at m
          rw [pow_succ,mul_assoc, ← ne]
          exact ih n (by omega) (insert i t) _ (fun j h => by
            simpa [u,show j≠i by aesop] using hv j h) m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
