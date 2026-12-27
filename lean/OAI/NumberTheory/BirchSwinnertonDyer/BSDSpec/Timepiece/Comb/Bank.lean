module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Ratchet

/-!
# Reservoir support
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical

attribute [local instance] Grid.infinite
variable {A : Type*} [Ring A]

theorem le_hull (S : Subring A) : S ≤ hull S := le_sInf fun _ h => h.1

theorem hull_le {S T : Subring A} (ht : Sealed T) (h : S ≤ T) : hull S ≤ T :=
  sInf_le (show _ ∧ _ from ⟨h, ht⟩)

theorem sealed_hull (S : Subring A) : Sealed (hull S) := by
  intro n _ x y h₁ h₂ hx hxy hyx i j
  apply Subring.mem_sInf.mpr
  rintro T ⟨hle, hT⟩
  have h := hull_le hT hle
  exact hT x y h₁ h₂ (fun i j => h (hx i j)) (fun i j => h (hxy i j))
    (fun i j => h (hyx i j)) i j

theorem hull_mono : Monotone (hull (A := A)) :=
  fun _ t h => hull_le (sealed_hull t) (le_trans h (le_hull t))

-- Commutation survives partial inverses.
private theorem commute_of_partial_inverse {M : Type*} [Semigroup M] (c x y : M)
    (hy : y * x * y = y) (hx : c * x = x * c)
    (hxy : c * (x * y) = (x * y) * c) (hyx : c * (y * x) = (y * x) * c) :
    c * y = y * c := by
  calc
    c * y = c * (y * x * y) := by rw [hy]
    _ = y * (c * (x * y)) := by
      rw [← mul_assoc, hyx, mul_assoc y x c, ← hx]
      simp only [mul_assoc]
    _ = y * c := by rw [hxy, ← mul_assoc, ← mul_assoc y x y, hy]

theorem sealed_centralizer (s : Set A) : Sealed (Subring.centralizer s) := by
  intro n _ x y _ hy hx hxy hyx i j a ha
  let c := Matrix.diagonal (fun _ : n => a)
  have hz (z : Matrix n n A) (h : ∀ i j, z i j ∈ Subring.centralizer s) :
      c * z = z * c := by
    ext u v; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]; exact h u v a ha
  have hc := commute_of_partial_inverse c x y hy (hz _ hx) (hz _ hxy) (hz _ hyx)
  calc
    a * y i j = (c * y) i j := by rw [Matrix.diagonal_mul]
    _ = y i j * a := by rw [hc, Matrix.mul_diagonal]

namespace Grid

variable {G : Grid A} {P Q : Finset G.Axis} {x y : A}

private theorem hull_disjoint (hd : Disjoint P Q) (hx : x ∈ hull (G.reg P))
    (hy : y ∈ hull (G.reg Q)) : Commute x y := by
  have hP : hull (G.reg P) ≤ Subring.centralizer (G.reg Q : Set A) :=
    hull_le (sealed_centralizer _) fun _ hx y hy => G.commute hd.symm y hy _ hx
  have hQ : hull (G.reg Q) ≤ Subring.centralizer (hull (G.reg P) : Set A) :=
    hull_le (sealed_centralizer _) fun _ hy _ hx => (hP hx _ hy).symm
  exact hQ hy _ hx

private theorem admits_pair (hx : G.Admits P x) (hy : G.Admits P y)
    (s : Set G.Axis) (hs : s.Infinite) :
    ∃ F : Finset G.Axis, ↑F ⊆ s ∧ x ∈ hull (G.reg (P ∪ F)) ∧ y ∈ hull (G.reg (P ∪ F)) := by
  obtain ⟨S, hS, xS⟩ := hx s hs
  obtain ⟨T, hT, yT⟩ := hy s hs
  refine ⟨S ∪ T, by simpa using Set.union_subset hS hT,
    hull_mono (G.mono ?_) xS, hull_mono (G.mono ?_) yT⟩
  · exact Finset.union_subset_union (by rfl) Finset.subset_union_left
  · exact Finset.union_subset_union (by rfl) Finset.subset_union_right

theorem admits_of_mem_hull (hx : x ∈ hull (G.reg P)) : G.Admits P x := fun _ _ =>
  ⟨∅, by simp, by simpa using hx⟩

theorem admits_of_mem_reg (hx : x ∈ G.reg P) : G.Admits P x := admits_of_mem_hull (le_hull _ hx)

/-- The bank of endomorphisms with support `P` (with reservoirs). -/
def bank (G : Grid A) (P : Finset G.Axis) : Subring A where
  carrier := {x | G.Admits P x}
  zero_mem' := admits_of_mem_reg (Subring.zero_mem _)
  one_mem' := admits_of_mem_reg (Subring.one_mem _)
  neg_mem' := by
    intro x hx s hs
    obtain ⟨F, hF, xF⟩ := hx s hs
    exact ⟨F, hF, Subring.neg_mem _ xF⟩
  add_mem' := by
    intro x y hx hy s hs
    obtain ⟨F, hF, xF, yF⟩ := admits_pair hx hy s hs
    exact ⟨F, hF, Subring.add_mem _ xF yF⟩
  mul_mem' := by
    intro x y hx hy s hs
    obtain ⟨F, hF, xF, yF⟩ := admits_pair hx hy s hs
    exact ⟨F, hF, Subring.mul_mem _ xF yF⟩

theorem mem_bank : x ∈ G.bank P ↔ G.Admits P x := Iff.rfl

theorem reg_le_bank (G : Grid A) (P : Finset G.Axis) : G.reg P ≤ G.bank P :=
  fun _ => admits_of_mem_reg

theorem bank_mono (G : Grid A) : Monotone G.bank := by
  intro P Q hpq x hx s hs
  obtain ⟨F, hF, xF⟩ := hx s hs
  exact ⟨F, hF, hull_mono (G.mono (Finset.union_subset_union hpq (by rfl))) xF⟩

theorem bank_commute (hd : Disjoint P Q) (hx : x ∈ G.bank P) (hy : y ∈ G.bank Q) :
    Commute x y := by
  obtain ⟨S, hS, xS⟩ := hx _ (Set.infinite_univ.sdiff Q.finite_toSet)
  obtain ⟨T, hT, yT⟩ := hy _ (Set.infinite_univ.sdiff (P ∪ S).finite_toSet)
  refine hull_disjoint (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_left.mpr
    ⟨hd, Finset.disjoint_left.mpr fun _ h => (hS h).2⟩, ?_⟩) xS yT
  exact Finset.disjoint_right.mpr fun _ h => (hT h).2

/-- Repeated use of reservoirs doesn't enlarge the bank. -/
theorem mem_bank_of_reservoir (h : ∀ s : Set G.Axis, s.Infinite →
    ∃ F : Finset G.Axis, ↑F ⊆ s ∧ x ∈ G.bank (P ∪ F)) : x ∈ G.bank P := by
  intro s hs
  obtain ⟨S, hS, xS⟩ := h s hs
  obtain ⟨T, hT, yT⟩ := xS s hs
  exact ⟨S ∪ T, by simpa using Set.union_subset hS hT, by rwa [← Finset.union_assoc]⟩

theorem mem_bank_of_fresh (h : ∀ i ∉ P, x ∈ G.bank (insert i P)) : x ∈ G.bank P := by
  apply mem_bank_of_reservoir
  intro s hs
  obtain ⟨i, hi, ni⟩ := (hs.sdiff P.finite_toSet).nonempty
  exact ⟨{i}, by simpa, by simpa using h i ni⟩

theorem reservoir_finite {ι : Type*} [Fintype ι] (x : ι → A)
    (hx : ∀ i, x i ∈ G.bank P) (s : Set G.Axis) (hs : s.Infinite) :
    ∃ F : Finset G.Axis, ↑F ⊆ s ∧ ∀ i, x i ∈ hull (G.reg (P ∪ F)) := by
  choose f hf xf using fun i => hx i s hs
  refine ⟨Finset.univ.biUnion f, fun j hj => ?_, fun i => ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    exact hf i hi
  · have h := Finset.subset_biUnion_of_mem f (Finset.mem_univ i)
    exact hull_mono (G.mono (Finset.union_subset_union (by rfl) h)) (xf i)

theorem sealed_bank (G : Grid A) (P : Finset G.Axis) : Sealed (G.bank P) := by
  intro n _ x y h₁ h₂ hx hxy hyx i j s hs
  -- Use one finite set to test the three matrices.
  let zs : (n × n) ⊕ (n × n) ⊕ (n × n) → A := Sum.elim (Function.uncurry x)
    (Sum.elim (Function.uncurry (x * y)) (Function.uncurry (y * x)))
  have hz (u) : zs u ∈ G.bank P := by
    rcases u with _|(_|_)
    · exact hx _ _
    · exact hxy _ _
    · exact hyx _ _
  obtain ⟨F, hF, zF⟩ := reservoir_finite zs hz s hs
  exact ⟨F, hF, sealed_hull _ x y h₁ h₂ (fun i j => zF (.inl (i, j)))
    (fun i j => zF (.inr (.inl (i, j)))) (fun i j => zF (.inr (.inr (i, j)))) i j⟩

instance (G : Grid A) : CommRing (G.bank ∅) where
  toRing := inferInstance
  mul_comm x y := Subtype.ext (bank_commute (by simp) x.property y.property)

end Grid

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
