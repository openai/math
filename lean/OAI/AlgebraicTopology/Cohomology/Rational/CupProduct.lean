module


public import OAI.AlgebraicTopology.Cohomology.Rational.First
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cup products in rational cohomology

We construct the natural map from the exterior algebra on H¹,
give an injectivity criterion, and compute its pairing with tori.
-/

open OAI.AlgebraicTopology.Homotopy

noncomputable section

/-!
## Singular cohomology ring

The natural algebra map from the exterior algebra on H¹.
-/

@[expose] public section

namespace OAI.AlgebraicTopology.Cohomology.Rational

variable {X : Type*} [TopologicalSpace X] {n p q : ℕ}

instance : GradedMonoid.GMul (H X) := ⟨fun a b ↦ cup rfl a b⟩

instance : GradedMonoid.GOne (H X) := ⟨unit⟩

lemma graded_mul (h : p + q = n) (a : H X p) (b : H X q) :
    GradedMonoid.mk _ a * GradedMonoid.mk _ b = GradedMonoid.mk _ (cup h a b) := by
  subst n; rfl

instance : DirectSum.GRing (H X) where
  mul_zero a := map_zero (cup rfl a)
  zero_mul b := map_zero ((cup rfl).flip b)
  mul_add a := map_add (cup rfl a)
  add_mul a b c := map_add ((cup rfl).flip c) a b
  one_mul := by
    rintro ⟨i, a⟩
    simpa only [two_sided_unit] using! graded_mul (Nat.zero_add i) unit a
  mul_one := by
    rintro ⟨i, a⟩
    simpa only [two_sided_unit] using! graded_mul (Nat.add_zero i) a unit
  mul_assoc := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩
    simpa only [cup_assoc] using! graded_mul (Nat.add_assoc i j k) (cup rfl a b) c
  natCast m := m • unit
  natCast_zero := zero_smul _ _
  natCast_succ m := succ_nsmul _ m
  intCast z := z • unit
  intCast_ofNat _ := natCast_zsmul _ _
  intCast_negSucc_ofNat _ := negSucc_zsmul _ _

open scoped DirectSum

variable (X)

/-- Singular cohomology ring -/
abbrev Total := ⨁ n, H X n

/-- Multiplication on a uniquely divisible ring is automatically ℚ-bilinear. -/
abbrev ratAlgebra (A : Type*) [Ring A] [Module ℚ A] : Algebra ℚ A :=
  .ofModule
    (fun r a b ↦ map_rat_smul (AddMonoidHom.mulRight b) r a)
    (fun r a b ↦ map_rat_smul (AddMonoidHom.mulLeft a) r b)

instance : Algebra ℚ (Total X) := ratAlgebra _

variable {X}

/-- Inclusion of the nth grade. -/
def incl : H X n →ₗ[ℚ] Total X := DirectSum.lof ℚ _ _ n

lemma incl_injective : Function.Injective (incl (X := X) (n := n)) :=
  DirectSum.of_injective _

lemma incl_unit : incl (unit (X := X)) = 1 := rfl

lemma incl_cup (h : p + q = n) (a : H X p) (b : H X q) :
    incl (cup h a b) = incl a * incl b := by
  subst n; exact (DirectSum.of_mul_of a b).symm

variable (X)

/-- Canonical algebra map from the exterior algebra, given by cup product. -/
def cupExterior : ExteriorAlgebra ℚ (H X 1) →ₐ[ℚ] Total X :=
  ExteriorAlgebra.lift ℚ ⟨incl, fun _ ↦ by rw [← incl_cup rfl, cup_self, map_zero]⟩

variable {X}

lemma cupExterior_ι (a : H X 1) : cupExterior X (ExteriorAlgebra.ι ℚ a) = incl a :=
  ExteriorAlgebra.lift_ι_apply ..

/-- Iterated cup product -/
def cupList : ∀ {k}, (Fin k → H X 1) → H X k
  | 0, _ => unit
  | k+1, a => cup (Nat.add_comm 1 k) (a 0) (cupList (a ∘ Fin.succ))

lemma cupExterior_multi (a : Fin n → H X 1) :
    cupExterior X (ExteriorAlgebra.ιMulti ℚ n a) = incl (cupList a) := by
  simp only [ExteriorAlgebra.ιMulti_apply]
  induction n with
  | zero => simp [cupList, incl_unit]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, map_mul, cupExterior_ι, cupList, incl_cup, ← ih]
    rfl

end OAI.AlgebraicTopology.Cohomology.Rational

end

/-!
## An exterior-algebra injectivity criterion

It suffices to test wedges of independent vectors; finite lists suffice
even for a very large vector space.
-/

public section

namespace OAI.AlgebraicTopology.Cohomology.Rational.ExteriorAlgebra

open _root_.ExteriorAlgebra

open Set Set.powersetCard

variable {K M A : Type*} [Field K] [AddCommGroup M] [Module K M] [Ring A] [Algebra K A]

private lemma injective_of_basis {I : Type*} [LinearOrder I] (b : Module.Basis I K M)
    (f : ExteriorAlgebra K M →ₐ[K] A) (hf : ∀ s, f (b.ExteriorAlgebra s) ≠ 0) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr ?_
  intro x hx
  by_contra hx'
  let c := b.ExteriorAlgebra.repr x
  have hx_sum : ∑ t ∈ c.support, c t • b.ExteriorAlgebra t = x :=
    b.ExteriorAlgebra.linearCombination_repr x
  have hn : c.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (by simpa [c] using hx')
  -- Use a minimal support term. Multiplying by its complement kills all other terms.
  obtain ⟨s, hs, hmin⟩ := c.support.exists_min_image Finset.card hn
  let u := c.support.biUnion id \ s
  have hover t (ht : t ∈ c.support) (hts : t ≠ s) : ¬ Disjoint t u := by
    intro hd
    refine hts (Finset.eq_of_subset_of_card_le ?_ (hmin _ ht))
    intro i hi
    by_contra his
    exact Finset.disjoint_left.mp hd hi (Finset.mem_sdiff.mpr
      ⟨Finset.subset_biUnion_of_mem id ht hi, his⟩)
  have he : x * b.ExteriorAlgebra u = c s • (b.ExteriorAlgebra s * b.ExteriorAlgebra u) := by
    rw [← hx_sum, Finset.sum_mul]
    simp only [smul_mul_assoc]
    refine Finset.sum_eq_single_of_mem s hs fun t ht hts ↦ ?_
    have hz : b.ExteriorAlgebra t * b.ExteriorAlgebra u = 0 :=
      basis_mul_of_not_disjoint b (ofCard (s := t) rfl) (ofCard (s := u) rfl) (hover t ht hts)
    rw [hz, smul_zero]
  apply_fun f at he
  rw [map_mul, hx, zero_mul, map_smul] at he
  refine smul_ne_zero (Finsupp.mem_support_iff.mp hs) ?_ he.symm
  obtain ⟨z, v, hp⟩ : ∃ z : ℤˣ, ∃ v, b.ExteriorAlgebra s * b.ExteriorAlgebra u =
      z • b.ExteriorAlgebra v :=
    ⟨_, _, basis_mul_of_disjoint b (ofCard (s := s) rfl) (ofCard (s := u) rfl)
      Finset.disjoint_sdiff⟩
  have hz (y) : f (z • y) = z • f y := map_zsmul f z y
  rw [hp, hz, Ne, smul_eq_zero_iff_eq]; exact hf _

lemma injective_of_multi (f : ExteriorAlgebra K M →ₐ[K] A)
    (hf : ∀ n (a : Fin n → M), LinearIndependent K a → f (ιMulti K n a) ≠ 0) :
    Function.Injective f := by
  classical
  let b := Module.Free.chooseBasis K M
  let : LinearOrder (Module.Free.ChooseBasisIndex K M) := linearOrderOfSTO WellOrderingRel
  apply injective_of_basis b f
  intro s
  rw [basis_apply]
  unfold ιMulti_family
  exact hf _ _ (b.linearIndependent.comp _ (RelEmbedding.injective _))

end OAI.AlgebraicTopology.Cohomology.Rational.ExteriorAlgebra

namespace OAI.AlgebraicTopology.Cohomology.Rational

lemma cupExterior_injective_of_test {X : Type*} [TopologicalSpace X]
    (h : ∀ n (a : Fin n → H X 1), LinearIndependent ℚ a → cupList a ≠ 0) :
    Function.Injective (cupExterior X) := by
  apply ExteriorAlgebra.injective_of_multi
  intro n a ha
  rw [cupExterior_multi, ← map_zero (incl (X := X) (n := n))]
  exact incl_injective.ne (h n a ha)

end OAI.AlgebraicTopology.Cohomology.Rational

end

/-!
## Torus test

Take H¹ classes, and a map from a torus to our space. The cup product
evaluates on this torus as the determinant of the pairing matrix of the
classes against the coordinate loops.

We check directly what we need of the torus cohomology calculation: using
the fundamental cycle given by subdividing the cube into n! simplices. We
phrase the test for any loop p, using the torus traced out by n copies of p.
-/

namespace OAI.AlgebraicTopology.Cohomology.Rational

variable {X : Type*} [TopologicalSpace X] {x : X} {n m : ℕ}

@[expose] public def axis (p : Path x x) (j : Fin n) :
    Path (fun _ : Fin n ↦ x) (fun _ ↦ x) :=
  .pi (fun k ↦ if k = j then p else .refl x)

public lemma axis_apply (p : Path x x) (j k : Fin n) (t : unitInterval) :
    axis p j t k = if k = j then p t else x := by
  change (if k = j then p else Path.refl x) t = _
  split <;> rfl

namespace Torus

open _root_.Equiv

/-- σ sends coordinate to rank in traversal order of this simplex. -/
def tile (p : Path x x) (σ : Perm (Fin n)) : Sing (Fin n → X) n :=
  ⟨fun t j ↦ p (coord (cut (σ j)) t), by fun_prop⟩

variable (p : Path x x)

lemma pre_tile (σ : Perm (Fin n)) (f : Fin (m + 1) → Fin (n + 1))
    (t : Delta m) (j : Fin n) :
    pre (tile p σ) f t j = p (coord (cut (σ j) ∘ f) t) :=
  congrArg p (coord_map _ _ _)

lemma cut_edge (i k : Fin n) (t : Delta 1) :
    p (coord (cut k ∘ step n i.val) t) = if k = i then p (interval t) else x := by
  have h (j : Fin 2) : cut k (step n i.val j) = if i.val + j.val ≤ k.val then 0 else 1 := by
    simp only [cut, val_step (show i.val + 1 ≤ n from i.isLt)]
  rcases lt_trichotomy k i with hki|hki|hik
  · have h' : cut k ∘ step (p := 1) n i.val = fun _ ↦ 1 := by
      funext j; rw [Function.comp_apply, h, ite_eq_right]; omega
    rw [ite_eq_right hki.ne, h', coord_const, interval_one, p.target]
  · rw [ite_eq_left hki]
    have h' : cut k ∘ step (p := 1) n i.val = id := by
      funext j; rw [Function.comp_apply, h, id_eq]; split <;> omega
    rw [h', coord_id]
  · have h' : cut k ∘ step (p := 1) n i.val = fun _ ↦ 0 := by
      funext j; rw [Function.comp_apply, h, ite_eq_left]; omega
    rw [ite_eq_right hik.ne', h', coord_const, interval_zero, p.source]

lemma edge (σ : Perm (Fin n)) (i : Fin n) :
    part (tile p σ) i.val 1 = segment (axis p (σ.symm i)) := by
  ext t j
  simp only [part, pre_tile, segment_apply, axis_apply, cut_edge, σ.eq_symm_apply]

-- Outer faces of cube: the first face of the rotated tile equals
-- the last face of the original tile, by periodicity of p.
lemma wrap (k : Fin (n + 1)) (t : Delta n) :
    p (coord (cut (finRotate _ k) ∘ Fin.succ) t) =
      p (coord (cut k ∘ Fin.castSucc) t) := by
  by_cases h : k = Fin.last n
  · subst k
    have a : cut (0 : Fin (n + 1)) ∘ Fin.succ = fun _ ↦ 1 := by
      funext i; simp [cut]
    have b : cut (Fin.last n) ∘ Fin.castSucc = fun _ ↦ 0 := by
      funext i; simp [cut, Nat.le_of_lt_succ i.isLt]
    rw [finRotate_last, a, b, coord_const, coord_const,
      interval_one, interval_zero, p.source, p.target]
  · have e : cut (finRotate _ k) ∘ Fin.succ = cut k ∘ Fin.castSucc := by
      funext i
      simp only [Function.comp_apply, cut, coe_finRotate_of_ne_last h,
        Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    rw [e]

lemma outer (σ : Perm (Fin (n + 1))) :
    face (tile p (finRotate _ * σ)) 0 = face (tile p σ) (Fin.last _) := by
  ext t j
  simp only [face, pre_tile, Fin.succAbove_zero, Fin.succAbove_last, Perm.mul_apply, wrap]

-- An inner face occurs twice by swapping two adjacent ranks.
lemma swap_cut (i : Fin n) (k : Fin (n + 1)) :
    cut (swap i.castSucc i.succ k) ∘ i.succ.castSucc.succAbove =
      cut k ∘ i.succ.castSucc.succAbove := by
  funext j
  have b : (cut i.succ ∘ i.succ.castSucc.succAbove) j =
      (cut i.castSucc ∘ i.succ.castSucc.succAbove) j := by
    simp only [Function.comp_apply, cut, val_succAbove, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  by_cases a : k = i.castSucc
  · rw [a, swap_apply_left]; exact b
  by_cases a' : k = i.succ
  · rw [a', swap_apply_right]; exact b.symm
  rw [swap_apply_of_ne_of_ne a a']

lemma inner (σ : Perm (Fin (n + 1))) (i : Fin n) :
    face (tile p (swap i.castSucc i.succ * σ)) i.succ.castSucc =
      face (tile p σ) i.succ.castSucc := by
  ext t j
  simp only [face, pre_tile, Perm.mul_apply, swap_cut]

-- For dimension n+1, contribution of face i when pairing the cycle
-- against a coboundary, before including the face sign.
def flux (f : Cochain (Fin (n + 1) → X) n) (i : Fin (n + 2)) : ℚ :=
  ∑ σ : Perm (Fin (n + 1)), (Perm.sign σ : ℤ) * f (face (tile p σ) i)

section
variable (f : Cochain (Fin (n + 1) → X) n)

lemma flux_eq (i j : Fin (n + 2)) (τ : Perm (Fin (n + 1)))
    (h : ∀ σ, face (tile p (τ * σ)) i = face (tile p σ) j) :
    flux p f i = (Perm.sign τ : ℤ) * flux p f j := by
  unfold flux
  rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  simp [h, Finset.mul_sum, mul_assoc]

lemma flux_outer : flux p f 0 = (-1) ^ n * flux p f (Fin.last _) := by
  simpa [sign_finRotate] using flux_eq p f _ _ _ (outer p)

lemma flux_inner (i : Fin n) : flux p f i.succ.castSucc = 0 := by
  have h := flux_eq p f _ _ _ (fun σ ↦ inner p σ i)
  rw [Perm.sign_swap (ne_of_lt Fin.castSucc_lt_succ)] at h
  norm_num at h ⊢
  linarith

end

def chain : Cochain (Fin n → X) n →ₗ[ℚ] ℚ where
  toFun g := ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) * g (tile p σ)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_left_comm]

lemma cycle (f : Cochain (Fin (n + 1) → X) n) : chain p (d f) = 0 := by
  have : chain p (d f) = ∑ i : Fin (n + 2), (-1) ^ i.val * flux p f i := by
    simp only [chain, LinearMap.coe_mk, AddHom.coe_mk, d_apply, flux, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  rw [this, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [flux_inner]
  simp [flux_outer, pow_succ]

end Torus

open Torus _root_.Equiv

/-- Evaluation on a torus. -/
public def torusPair (p : Path x x) : H (Fin n → X) n →ₗ[ℚ] ℚ :=
  (B _ _).liftQ ((chain p).comp (Z _ _).subtype) (by
    cases n with
    | zero => exact bot_le
    | succ n =>
      intro g hg
      obtain ⟨f, rfl⟩ := mem_B.mp hg
      exact cycle p f)

lemma cupList_rep (a : Fin n → Z X 1) :
    ∃ g : Z X n, cupList (fun i ↦ cl (a i)) = cl g ∧
      ∀ s, g.val s = ∏ i : Fin n, (a i).val (part s i.val 1) := by
  induction n with
  | zero => exact ⟨oneZ, rfl, fun s ↦ by simp [oneZ_apply]⟩
  | succ n ih =>
    obtain ⟨b, hb, h⟩ := ih (fun i ↦ a i.succ)
    refine ⟨cupZ (Nat.add_comm 1 n) (a 0) b, ?_, ?_⟩
    · rw [cupList, ← cup_cl, ← hb]; rfl
    · intro s
      conv_rhs => rw [Fin.prod_univ_succ]
      rw [cupZ_val, cupC_apply, h]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [part_part _ _ _ (by omega) (by omega), Fin.val_succ, add_comm 1]

variable {Y : Type*} [TopologicalSpace Y]

public lemma pullback_cupList (u : C(X, Y)) (a : Fin n → H Y 1) :
    pullback u (cupList a) = cupList (fun i ↦ pullback u (a i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cupList, pullback_cup, ih, cupList]
    rfl

lemma torusPair_cl (p : Path x x) (g : Z (Fin n → X) n) :
    torusPair p (cl g) =
      ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) * g.val (tile p σ) := rfl

/-- The torus test: a determinant. -/
public lemma torusPair_cup (p : Path x x) (a : Fin n → H (Fin n → X) 1) :
    torusPair p (cupList a) =
      (Matrix.of fun i j ↦ period (axis p j) (a i)).det := by
  choose b hb using fun i ↦ cl_surjective (a i)
  obtain ⟨g, hg, h⟩ := cupList_rep b
  rw [← show (fun i ↦ cl (b i)) = a from funext hb, hg, torusPair_cl, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [h, ← Equiv.prod_comp σ]
  simp only [edge, symm_apply_apply, Matrix.of_apply, period_cl]
  rfl

end OAI.AlgebraicTopology.Cohomology.Rational
