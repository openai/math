module

public import OAI.NumberTheory.Langlands.Parabolic
public import OAI.NumberTheory.Langlands.Blocks.Wire
import OAI.NumberTheory.Langlands.MGL.Bruhat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Parabolic double cosets

Standard representatives indexed by wires. We prove distinctness even over
nontrivial commutative rings: a permutation contributing to the determinant can
witness an alignment respecting both sets of blocks.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Blocks

open MGL

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
variable {s : Blocks n ι} {t : Blocks n κ} {p q : Equiv.Perm (Fin n)}

section Ring

variable {R : Type} [CommRing R]

lemma weyl_mem_parabolic_of_preserves {p : Equiv.Perm (Fin n)}
    (hp : ∀ a, s.idx (p a) = s.idx a) : weyl R p ∈ s.parabolic R := by
  refine s.mem_parabolic.mpr fun i j hij => ?_
  rw [weyl_apply, ite_eq_right]
  rintro rfl
  rw [hp] at hij
  exact lt_irrefl _ hij

lemma exists_mul_weyl_mul_of_wireOf_eq (h : s.wireOf t p = s.wireOf t q) :
    ∃ x ∈ s.parabolic R, ∃ y ∈ t.parabolic R, weyl R p = x * weyl R q * y := by
  obtain ⟨σ,hσ⟩ := wireOf_eq_iff.mp h
  let τ := p * (q * σ)⁻¹
  refine ⟨weyl R τ, weyl_mem_parabolic_of_preserves ?_,
    weyl R σ, weyl_mem_parabolic_of_preserves fun a => (hσ a).2, ?_⟩
  · intro a
    obtain ⟨b,rfl⟩ := (q * σ).surjective a
    simpa [τ] using (hσ b).1.symm
  · rw [mul_assoc, ← map_mul, ← map_mul]
    simp only [τ, inv_mul_cancel_right]

private lemma perm_weak_order (h : ∀ j, s.idx (p j) ≤ s.idx (q j)) (j : Fin n) :
    s.idx (p j) = s.idx (q j) := by
  by_contra hn
  let f (a : Fin n) : ℕ := if s.idx (p j) < s.idx a then 1 else 0
  have : ∑ i, f (p i) < ∑ i, f (q i) := by
    refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ _, ?_⟩
    · intro i _
      by_cases hi : s.idx (p j) < s.idx (p i)
      · simp [f, hi, hi.trans_le (h i)]
      · simp [f, hi]
    · simp [f,(h j).lt_of_ne hn]
  simp only [Equiv.sum_comp, lt_self_iff_false] at this

variable [Nontrivial R]

lemma exists_ne_row_perm (g : MGL n R) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, g.val (σ j) j ≠ 0 := by
  by_contra! h
  apply (det g).ne_zero
  change g.val.det = 0
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨j,hj⟩ := h σ
  rw [Finset.prod_eq_zero (f := fun i => g.val (σ i) i) (Finset.mem_univ j) hj, mul_zero]

private lemma aligned {x y : MGL n R} (hx : x ∈ s.parabolic R)
    (hy : y ∈ t.parabolic R) (h : x * weyl R p = weyl R q * y) :
    s.wireOf t p = s.wireOf t q := by
  obtain ⟨σ,hσ⟩ := exists_ne_row_perm y
  have ht (j) : t.idx (σ j) ≤ t.idx ((1 : Equiv.Perm (Fin n)) j) :=
    le_of_not_gt fun hj => hσ j (t.mem_parabolic.mp hy hj)
  have hs (j) : s.idx ((q * σ) j) ≤ s.idx (p j) := by
    by_contra! hj
    apply hσ j
    have he := congrArg (fun z => z.val (q (σ j)) j) h
    rw [mul_weyl_apply, weyl_mul_apply, show q⁻¹ (q (σ j)) = σ j by simp] at he
    exact he.symm.trans (s.mem_parabolic.mp hx hj)
  exact wireOf_eq_iff.mpr ⟨σ, fun j => ⟨perm_weak_order hs j, perm_weak_order ht j⟩⟩

lemma wireOf_eq_of_mul_weyl_mul_eq {x x' y y' : MGL n R}
    (hx : x ∈ s.parabolic R) (hy : y ∈ t.parabolic R)
    (hx' : x' ∈ s.parabolic R) (hy' : y' ∈ t.parabolic R)
    (h : x * weyl R p * y = x' * weyl R q * y') :
    s.wireOf t p = s.wireOf t q := by
  apply aligned ((s.parabolic R).mul_mem ((s.parabolic R).inv_mem hx') hx)
    ((t.parabolic R).mul_mem hy' ((t.parabolic R).inv_mem hy))
  rwa [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, eq_mul_inv_iff_mul_eq]

end Ring

namespace Wire

variable {R : Type} [CommRing R]

/-- The wire's double coset as a subset of the group. -/
def cell (w : s.Wire t) (R : Type) [CommRing R] : Set (MGL n R) :=
  {g | ∃ x ∈ s.parabolic R, ∃ y ∈ t.parabolic R, g = x * weyl R w.perm * y}

lemma mem_cell {w : s.Wire t} {g : MGL n R} :
    g ∈ w.cell R ↔ ∃ x ∈ s.parabolic R, ∃ y ∈ t.parabolic R, g = x * weyl R w.perm * y :=
  Iff.rfl

lemma mem_cell_of_wireOf {x y : MGL n R}
    (hx : x ∈ s.parabolic R) (hy : y ∈ t.parabolic R) (p : Equiv.Perm (Fin n)) :
    x * weyl R p * y ∈ (s.wireOf t p).cell R := by
  obtain ⟨a,ha,b,hb,e⟩ := exists_mul_weyl_mul_of_wireOf_eq (R := R)
    (wireOf_perm (s.wireOf t p)).symm
  exact ⟨x * a, (s.parabolic R).mul_mem hx ha, b * y, (t.parabolic R).mul_mem hb hy,
    by rw [e]; simp only [mul_assoc]⟩

lemma unique_of_mem_cell [Nontrivial R] {w w' : s.Wire t} {g : MGL n R}
    (h : g ∈ w.cell R) (h' : g ∈ w'.cell R) : w = w' := by
  obtain ⟨x,hx,y,hy,rfl⟩ := h
  obtain ⟨x',hx',y',hy',e⟩ := h'
  simpa using wireOf_eq_of_mul_weyl_mul_eq hx hy hx' hy' e

end Wire

lemma existsUnique_mem_cell {K : Type} [Field K] (s : Blocks n ι) (t : Blocks n κ)
    (g : MGL n K) : ∃! w : s.Wire t, g ∈ w.cell K := by
  obtain ⟨x,hx,p,y,hy,rfl⟩ := bruhat_borel_unip g
  have h := Wire.mem_cell_of_wireOf (s.borel_le_parabolic hx)
    (t.borel_le_parabolic (unip_le_borel hy)) p
  exact ⟨_, h, fun _ hw => Wire.unique_of_mem_cell hw h⟩

end OAI.NumberTheory.Langlands.Blocks
