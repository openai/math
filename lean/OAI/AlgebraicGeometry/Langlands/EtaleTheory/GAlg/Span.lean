module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Graded
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Contraction

/-!
# Diagonal spanning criterion

Variant of `Contraction` without connectedness.

If a diagonal class z is central, restricts nonzero at slices detecting A⁰,
and admits a Künneth decomposition, then the left factors span in every degree.
We give the version over a finite field.

Cut z by any functional on the right degree n. Multiplication by the resulting
element of A⁰ lands in the desired span, by centrality. At each slice we can
choose such a cut with value 1. But there are only finitely many cuts, so
the product over all cuts of one minus cut is zero.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg

set_option autoImplicit false

variable {K : Type} [Field K] {A C : GAlg K} {n i : ℕ}

/-- Restriction at one point. -/
structure Slice (l r : A.Hom C) (z : C n) where
  ev : A 0 →ₗ[K] K
  mul (x y) : ev (A.cup rfl x y) = ev x * ev y
  one : ev A.one = 1
  p : C.Hom A
  pl {i : ℕ} : i ≠ 0 → ∀ x, p i (l i x) = 0
  zero (x) : p 0 (l 0 x) = ev x • A.one
  pr {i : ℕ} (x) : p i (r i x) = x
  ne : p n z ≠ 0

variable {l r : A.Hom C} {z : C n}
variable (k : GMod.Kunneth (cross l r))

private lemma Slice.cut (s : Slice l r z) (φ : A n →ₗ[K] K) (w : C n) :
    s.ev (k.cut (zero_add _) φ w) = φ (s.p n w) := by
  induction w using k.induction with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | @pure a b e x y =>
    by_cases h : a = 0
    · subst a
      obtain rfl : b = n := by omega
      rw [k.cut_pure]
      simp [cross_apply,s.zero,s.pr,mul_comm]
    · rw [k.cut_pure_of_ne _ _ _ (Ne.symm h)]
      simp [cross_apply,s.pl h]

private lemma cut_left (φ : A n →ₗ[K] K) (w : C n) (v : A i) :
    k.cut rfl φ (C.cup rfl (l i v) w) = A.cup rfl v (k.cut (zero_add _) φ w) := by
  induction w using k.induction with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | @pure a b e x y =>
    rw [show C.cup rfl (l i v) (cross l r e x y) =
      cross l r (by omega) (A.cup rfl v x) y by
        rw [cross_apply,cross_apply,l.map_cup,C.cup_assoc _ _ e]]
    by_cases h : a = 0
    · subst a
      obtain rfl : b = n := by omega
      rw [k.cut_pure,k.cut_pure,map_smul]
    · rw [k.cut_pure_of_ne _ _ _ (by omega), k.cut_pure_of_ne _ _ _ (Ne.symm h), map_zero]

private lemma finite_cut [Finite K] (w : C n) :
    (Set.range (fun φ => k.cut (zero_add _) φ w)).Finite := by
  induction w using k.induction with
  | zero => simp
  | add _ _ h h' =>
    refine (h.image2 (·+·) h').subset ?_
    rintro _ ⟨φ,rfl⟩
    exact ⟨_,Set.mem_range_self φ,_,Set.mem_range_self φ,(map_add _ _ _).symm⟩
  | @pure a b e x y =>
    by_cases h : a = 0
    · subst a
      obtain rfl : b = n := by omega
      refine (Set.finite_range (fun c : K => c • x)).subset ?_
      rintro _ ⟨φ,rfl⟩
      exact ⟨_,(k.cut_pure _ φ x y).symm⟩
    · simp [k.cut_pure_of_ne _ _ _ (Ne.symm h)]

include k in
theorem span_of_diagonal [Finite K]
    (central : ∀ v : A i, C.cup rfl (l i v) z = C.cup (add_comm _ _) z (r i v))
    (detect : ∀ x : A 0, (∀ s : Slice l r z, s.ev x = 0) → x = 0)
    (M : Submodule K (A i))
    (hz : ∀ P : AddSubgroup (C n),
      (∀ ⦃b⦄ (e : i+b=n) x y, x ∈ M → cross l r e x y ∈ P) →
      (∀ ⦃a b⦄ (e : a+b=n) x y, a ≠ i → cross l r e x y ∈ P) →
      z ∈ P) (v : A i) :
    v ∈ M := by
  let cut φ := k.cut (zero_add _) φ z
  have hc (u : A i) (φ) : A.cup rfl u (cut φ) ∈ M := by
    rw [← cut_left k φ z u, central]
    apply hz (M.toAddSubgroup.comap ((k.cut rfl φ).comp
      ((C.cup (add_comm n i)).flip (r i u))))
    · intro b e x y hx
      change k.cut rfl φ (C.cup _ (cross l r e x y) (r i u)) ∈ M
      rw [cross_apply,C.cup_assoc _ _ (show b+i=n by omega),← r.map_cup,
        ← cross_apply, k.cut_pure]
      exact M.smul_mem _ hx
    · intro a b e x y h
      change k.cut rfl φ (C.cup _ (cross l r e x y) (r i u)) ∈ M
      rw [cross_apply,C.cup_assoc _ _ rfl,← r.map_cup,← cross_apply,
        k.cut_pure_of_ne _ _ _ h.symm]
      exact M.zero_mem
  have go (t : Set (A 0)) (ht : t.Finite) (sub : t ⊆ Set.range cut) :
      ∃ x : A 0, v - A.cup rfl v x ∈ M ∧
        ∀ (s : Slice l r z) a, a ∈ t → s.ev a = 1 → s.ev x = 0 := by
    induction t, ht using Set.Finite.induction_on with
    | empty => exact ⟨A.one, by simp⟩
    | @insert a t _ _ ih =>
      obtain ⟨x,hx,h⟩ := ih ((Set.subset_insert a t).trans sub)
      obtain ⟨φ,rfl⟩ := sub (Set.mem_insert a t)
      refine ⟨x - A.cup rfl x (cut φ), ?_, ?_⟩
      · rw [map_sub, ← A.cup_assoc rfl rfl rfl v x (cut φ), ← sub_add]
        exact M.add_mem hx (hc _ _)
      · intro s b hb e
        rw [map_sub,s.mul]
        rcases hb with rfl|hb
        · rw [e,mul_one,sub_self]
        · rw [h s b hb e,zero_mul,sub_self]
  obtain ⟨x,hx,h⟩ := go _ (finite_cut k z) (by exact Set.Subset.rfl)
  have eq : x = 0 := detect x (fun s => by
    obtain ⟨φ,hφ⟩ := not_forall.mp ((Module.forall_dual_apply_eq_zero_iff K _).not.mpr s.ne)
    exact h s _ (Set.mem_range_self ((φ (s.p n z))⁻¹ • φ))
      ((s.cut k _ z).trans (by simp [hφ])))
  simpa [eq] using hx

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg
