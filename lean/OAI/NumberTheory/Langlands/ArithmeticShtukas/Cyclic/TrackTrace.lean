module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.DetResult
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Motion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Track
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Term
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Orbit

/-!
# Hecke loops on a cycle of colors give the exterior traces

To contract the arrow tensor we use evaluation, pairing the factors
by color. To evaluate the contraction we exploit twist invariance,
reducing to a system of arrows identity except just before each anchor.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step

variable {n r : ℕ} {E R : Type} [CommRing R] {θ : Equiv.Perm E} {σ : E}
variable {A : Word n E} (t : Track r (cycleSet θ σ) true A)

private lemma contraction_twist (g x : D n E R) :
    t.cap t.next (R := R) * coeff θ A (twist θ g x) =
      t.cap t.next * coeff θ A x := by
  rw [coeff_twist, ← Matrix.mul_assoc, ← t.intertwines_cap t.next g, rho_nil, Matrix.one_mul]

section Close

open Classical

variable [Fintype (cycleSet θ σ)]

private lemma coeff_index (x : D n E R) (a k) :
    coeff θ A x (t.next.index a ⊕ₜ t.rev.index a) k =
      ∏ c : cycleSet θ σ, compound r (x c).val (a (cycleSet.step θ σ c)) (a c) := by
  erw [Track.next, ← Track.index_rename, ← Track.index_rev, coeff_apply, t.rho_index]
  rfl

private lemma contraction_sum (x : D n E R) (i j) :
    (t.cap t.next (R := R) * coeff θ A x) i j =
      ∑ a : cycleSet θ σ → Picks n r, ∏ c : cycleSet θ σ,
        compound r (x c).val (a (cycleSet.step θ σ c)) (a c) := by
  rw [Matrix.mul_apply, sum_join, ← t.next.index.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [← t.rev.index.sum_comp]
  simp [Track.cap_index, coeff_index]

end Close

section Trace

variable [Finite E]

private lemma focused (x : D n E R) (s : cycleSet θ σ)
    (hx : ∀ c : cycleSet θ σ, c ≠ s → x c = 1) :
    t.cap t.next (R := R) * coeff θ A x = (compound r (x s).val).trace • 1 := by
  classical
  let := Fintype.ofFinite (cycleSet θ σ)
  ext i j
  rw [contraction_sum, Matrix.smul_apply, Idxs.eq_empty i, Idxs.eq_empty j, Matrix.one_apply,
    ite_eq_left rfl, smul_eq_mul, mul_one, Matrix.trace]
  let f (a : Picks n r) (_ : cycleSet θ σ) := a
  rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
  · rw [Finset.sum_image (by intro _ _ _ _ e; exact congrFun e s)]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.prod_eq_single s]
    · rfl
    · intro c _ hc
      simp [hx c hc, compound_one, f]
    · simp
  · intro a _ ha
    contrapose! ha
    let z := cycleSet.step θ σ s
    refine Finset.mem_image.mpr ⟨a z, Finset.mem_univ _, funext ?_⟩
    change ∀ c, a z = a c
    refine cycleSet.propagate θ σ (c := z) rfl ?_
    intro c ih h
    rw [ih]
    by_contra ne
    refine ha (Finset.prod_eq_zero (Finset.mem_univ c) ?_)
    simp [hx c (fun e => h (by rw [e])), compound_one, Ne.symm ne]

private lemma contraction_spikes (x : D n E R) :
    t.cap t.next (R := R) * coeff θ A (spikes θ x) =
      exteriorTrace θ σ r (spikes θ x) • 1 := by
  classical
  let s := (cycleSet.step θ σ).symm ⟨anchor θ σ, (anchor_same θ σ).symm⟩
  have key : θ s = anchor θ σ :=
    congrArg Subtype.val ((cycleSet.step θ σ).apply_symm_apply _)
  rw [focused t _ s]
  · rw [exteriorTrace, around_spikes, spikes_def, ← anchor_eq θ s.property, key, ite_eq_left rfl]
  · intro c h
    rw [spikes_def, ← anchor_eq θ c.property, ← key, ite_eq_right]
    exact fun e => h (Subtype.ext (θ.injective e))

/-- The contraction is the exterior trace. -/
theorem Track.cap_mul_coeff (x : D n E R) :
    t.cap t.next (R := R) * coeff θ A x = exteriorTrace θ σ r x • 1 := by
  obtain ⟨g, hg⟩ := twist_of_around θ x (spikes θ (around θ x)) 1
    (by intro a ha; simp [around_spikes, ha])
  rw [← contraction_twist t g, ← exteriorTrace_twist _ _ _ g, hg, contraction_spikes]

end Trace

lemma compound_diagonal_self (x : Fin n → R) (i : Picks n r) :
    compound r (Matrix.diagonal x) i i = ∏ j ∈ i.val, x j := by
  change ((Matrix.diagonal x).submatrix _ _).det = _
  rw [Matrix.submatrix_diagonal _ _ (inc_mono i).injective, Matrix.det_diagonal]
  apply Finset.prod_bij (fun a _ => inc i a)
  · exact fun _ _ => inc_mem i _
  · exact fun _ _ _ _ h => (inc_mono i).injective h
  · intro j h
    obtain ⟨a, rfl⟩ : j ∈ Set.range (inc i) := by rwa [range_inc]
    exact ⟨a, Finset.mem_univ _, rfl⟩
  · exact fun _ _ => rfl

lemma trace_compound_diagonal (x : Fin n → R) :
    (compound r (Matrix.diagonal x)).trace = (Finset.univ.val.map x).esymm r := by
  rw [Finset.esymm_map_val, Matrix.trace]
  refine Finset.sum_bij (fun i _ => i.val) (by simp) (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro s hs
    simp only [Finset.mem_powersetCard] at hs
    exact ⟨⟨s, hs.2⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    exact compound_diagonal_self x i

variable {s : D n E ℂ} {roots : E → Fin n → ℂˣ}

lemma Diagonal.exterior (hs : Diagonal θ s roots) :
    exteriorTrace θ σ r s = (Finset.univ.val.map (fun i => (roots σ i : ℂ))).esymm r := by
  rw [exteriorTrace, hs, trace_compound_diagonal]

lemma diagonal_exists [Finite E] (h : ∀ σ, roots (θ σ) = roots σ) :
    ∃ s, Diagonal θ s roots := by
  refine ⟨spikes θ (fun σ => diagUnit (roots σ)), fun σ => ?_⟩
  have e (i : ℕ) : roots ((θ ^ i) (anchor θ σ)) = roots (anchor θ σ) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
  obtain ⟨i, ei⟩ := (anchor_same θ σ).exists_nat_pow_eq
  have u := e i
  rw [ei] at u
  rw [around_spikes, u]
  rfl

lemma Cycles.loopEigen_of_track [Finite E] (S : Cycles n E θ) (Φ : S.space []) (s : D n E ℂ)
    (h : ∀ σ r A (t : Track r (cycleSet θ σ) true A),
      S.act (t.cap t.next) (S.rotate (dual A) A (S.act (cup A) Φ)) =
        exteriorTrace θ σ r s • Φ) :
    S.LoopEigen Φ s := by
  intro σ r hr hrn
  obtain ⟨A, ⟨t⟩⟩ := Track.exists_track hr hrn (cycleSet θ σ) true
  exact ⟨A, t.cap t.next, t.intertwines_cap t.next, t.cap_mul_coeff, h _ _ _ t⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
