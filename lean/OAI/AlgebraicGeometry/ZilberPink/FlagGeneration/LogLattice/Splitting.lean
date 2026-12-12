module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange
import OAI.NumberTheory.Transcendence.Curves.Cover.Frame

/-!
# Splitting on a line

Adapts the specialization-at-one-fiber splitting argument in release
`OAI.NumberTheory.Transcendence.Curves.Cover.Frame`, reusing the weighted basis lemma.
Given a denominator bound, controls the frames and inverses.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open Module

variable {k n : Type} [Field k] [Fintype n]

private def Small (ω : n → ℤ) (d : ℤ) (s : n → k[X]) : Prop :=
  ∀ i, Deg (s i) (d + ω i)

private lemma affordable (ω : n → ℤ) (s : n → k[X]) : ∃ d, Small ω d s := by
  obtain ⟨d,h⟩ := (Set.finite_range (fun i => ((s i).natDegree : ℤ) - ω i)).bddAbove
  exact ⟨d, fun i => Deg.natural.mono (sub_le_iff_le_add.mp (h (Set.mem_range_self i)))⟩

omit [Fintype n] in
private lemma small_zero {ω : n → ℤ} {d L : ℤ} (hL : L ∈ lowerBounds (Set.range fun i => -ω i))
    {s : n → k[X]} (hd : d < L) (hs : Small ω d s) : s = 0 := by
  funext i
  have : L ≤ -ω i := hL ⟨i,rfl⟩
  exact (hs i).eq_zero (by omega)

private def fiber (s : n → k[X]) (i : n) : k := (s i).eval 0

variable (M : Submodule k[X] (n → k[X])) (ω : n → ℤ)

private lemma cheap
    (full : ∀ v : n → k, ∃ s ∈ M, fiber s = v) :
    ∃ (B : Matrix n n k[X]) (w : n → ℤ),
      (∀ j, B.col j ∈ M ∧ Small ω (w j) (B.col j)) ∧
      ∀ d s, s ∈ M → Small ω d s → ∃ p : n → k[X],
        (∀ j, Deg (p j) (d - w j)) ∧ fiber (B *ᵥ p) = fiber s := by
  obtain ⟨L,hL⟩ := (Set.finite_range (fun i => -ω i)).bddBelow
  let V (m : ℕ) := fiber '' {s | s ∈ M ∧ Small ω (L+m) s}

  have hall : Submodule.span k (⋃ m, V m) = ⊤ := by
    refine top_unique fun v _ => Submodule.subset_span ?_
    obtain ⟨s,hs,rfl⟩ := full v
    obtain ⟨d,hd⟩ := affordable ω s
    exact Set.mem_iUnion.mpr ⟨(d-L).toNat, s, ⟨hs, fun i => (hd i).mono (by omega)⟩, rfl⟩
  obtain ⟨basis,w,hb,hm⟩ := exists_basis_weighted (I := n) _ hall (by simp)
  choose b hb he using hb
  let B : Matrix n n k[X] := .of fun i j => b j i
  refine ⟨B, fun j => L + w j, hb, fun d s hs hd => ?_⟩
  by_cases hlow : d < L
  · rw [small_zero hL hlow hd]
    exact ⟨0, fun _ => Deg.zero, by simp⟩
  have hv : fiber s ∈ V (d-L).toNat :=
    ⟨s, ⟨hs, fun i => (hd i).mono (by omega)⟩, rfl⟩
  refine ⟨fun j => C (basis.repr (fiber s) j), ?_, ?_⟩

  · intro j
    dsimp only
    by_cases high : (d-L).toNat < w j
    · rw [hm _ _ hv j high, map_zero]; exact Deg.zero
    exact (Deg.C _).mono (by omega)
  · funext i
    trans (∑ j, basis.repr (fiber s) j • basis j) i
    · rw [fiber, mulVec, dotProduct, eval_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_C, mul_comm, ← he j]
      rfl
    rw [basis.sum_repr]

lemma mat_vec_mem {A : Type} [CommSemiring A]
    {W : Submodule A (n → A)} {B : Matrix n n A}
    (hb : ∀ j, B.col j ∈ W) (p : n → A) : B *ᵥ p ∈ W := by
  rw [show B *ᵥ p = ∑ j, p j • B.col j from funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]]
  exact W.sum_mem (fun j _ => W.smul_mem _ (hb j))

private lemma basis
    (full : ∀ v : n → k, ∃ s ∈ M, fiber s = v)
    (sat : ∀ s, (X : k[X]) • s ∈ M → s ∈ M) :
    ∃ (B : Matrix n n k[X]) (w : n → ℤ),
      (∀ j, B.col j ∈ M ∧ Small ω (w j) (B.col j)) ∧
      ∀ d s, s ∈ M → Small ω d s → ∃ p : n → k[X],
        (∀ j, Deg (p j) (d - w j)) ∧ B *ᵥ p = s := by
  obtain ⟨B,w,hb,expand⟩ := cheap M ω full
  obtain ⟨L,hL⟩ := (Set.finite_range (fun i => -ω i)).bddBelow
  refine ⟨B,w,hb,fun d => ?_⟩
  induction d using (measure fun d : ℤ => (d-L+1).toNat).wf.induction with
  | h d ih =>
    intro s hs hd
    by_cases low : d < L
    · rw [small_zero hL low hd]
      exact ⟨0,fun _ => Deg.zero,mulVec_zero B⟩

    -- Subtract an expansion agreeing at 0. Divide by X, recurse.
    obtain ⟨p,hp,e⟩ := expand d s hs hd
    have div (i : n) : X ∣ (s - B *ᵥ p) i := by
      rw [X_dvd_iff, Pi.sub_apply, coeff_sub, sub_eq_zero,
        coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
      exact congrFun e.symm i
    choose t ht using div
    have eq : (X : k[X]) • t = s - B *ᵥ p := (funext ht).symm
    have mem := sat t (eq.symm ▸ M.sub_mem hs (mat_vec_mem (fun j => (hb j).1) p))
    have deg : Small ω (d-1) t := by
      intro i
      have dt : Deg (X * t i) (d + ω i) := by
        rw [← ht, Pi.sub_apply]
        apply (hd i).sub
        exact Deg.sum (fun j _ => (((hb j).2 i).mul (hp j)).mono (by omega))
      exact (dt.of_mul_left X_ne_zero).mono (by rw [natDegree_X]; omega)
    have step : (d-1 - L + 1).toNat < (d - L + 1).toNat := by omega
    obtain ⟨q,hq,eq'⟩ := ih (d-1) step t mem deg
    refine ⟨(X : k[X]) • q + p,
      fun j => ((Deg.X.mul (hq j)).mono (by omega)).add (hp j), ?_⟩
    rw [mulVec_add, mulVec_smul, eq', eq, sub_add_cancel]

variable [DecidableEq n]

/-- Split basis. B/u are the columns; D/u are inverse.
Bounds say that shifting by the indicated degrees gives bases at infinity
if u has degree d (and leading coefficient a unit). -/
structure Split {A : Type} [CommRing A] (u : A[X]) (d : ℤ) (ω δ : n → ℤ)
    (B D : Matrix n n A[X]) : Prop where
  deg (i j : n) : Deg (B i j) (d + ω i - δ j)
  inv (i j : n) : Deg (D i j) (d + δ i - ω j)
  mul : B * D = u ^ 2 • 1
  inv_mul : D * B = u ^ 2 • 1

/-- Split a lattice between u and 1/u multiples of the original.
M consists of the numerator vectors with common denominator u.
The point 0 is taken as ordinary in the sense that u is nonzero there. -/
theorem splitting (u : k[X]) (hu : u.eval 0 ≠ 0)
    (hm : ∀ v, u ^ 2 • v ∈ M) :
    ∃ (δ : n → ℤ) (B D : Matrix n n k[X]),
      Split u u.natDegree ω δ B D ∧
      (∀ j, B.col j ∈ M) ∧
      (∀ v ∈ M, ∃ p, B *ᵥ p = v) := by
  have full (v : n → k) : ∃ s ∈ M, fiber s = v := by
    refine ⟨_, hm (fun i => C (((u.eval 0)^2)⁻¹ * v i)), ?_⟩
    funext i
    rw [fiber, Pi.smul_apply, smul_eq_mul, eval_mul, eval_pow, eval_C,
      mul_inv_cancel_left₀ (pow_ne_zero _ hu)]

  have sat (s) (hs : (X : k[X]) • s ∈ M) : s ∈ M := by
    have cp : IsCoprime X (u ^ 2) :=
      irreducible_X.coprime_iff_not_dvd.mpr (by
        rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_pow]
        exact pow_ne_zero _ hu)
    obtain ⟨a,b,e⟩ := cp
    rw [← one_smul k[X] s, ← e, add_smul, mul_smul, mul_smul]
    exact M.add_mem (M.smul_mem a hs) (M.smul_mem b (hm _))

  obtain ⟨B,w,hb,expand⟩ := basis M ω full sat
  let d : ℤ := u.natDegree
  let δ (i : n) := d - w i
  let E : Matrix n n k[X] := 1
  have cost (j : n) : Small ω (d + d - ω j) (u ^ 2 • E.col j) := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, pow_two]
    by_cases eq : i = j
    · subst j
      simp only [E, col_apply, one_apply_eq, mul_one]
      exact (Deg.natural.mul Deg.natural).mono (by dsimp only [d]; omega)
    · simp [E, one_apply, eq]
  choose p hp he using fun j => expand _ _ (hm _) (cost j)
  let D := Matrix.of fun i j => p j i
  have hmul : B * D = u ^ 2 • 1 := by
    ext i j : 1
    exact congrFun (he j) i

  refine ⟨δ,B,D,⟨fun i j => ((hb j).2 i).mono ?_, fun i j => (hp j i).mono ?_, hmul, ?_⟩,
    fun j => (hb j).1, fun v hv => ?_⟩
  · unfold δ d; omega
  · unfold δ d; omega
  · have ne : u ≠ 0 := fun e => hu (by rw [e, eval_zero])
    have hdet : B.det * D.det ≠ 0 := by
      rw [← det_mul, hmul, det_smul, det_one, mul_one]
      exact pow_ne_zero _ (pow_ne_zero _ ne)
    have reg : IsLeftRegular B.det := fun _ _ => mul_left_cancel₀ (left_ne_zero_of_mul hdet)
    apply (isRegular_of_isLeftRegular_det reg).left
    dsimp only
    rw [← Matrix.mul_assoc, hmul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  · obtain ⟨_,hcost⟩ := affordable ω v
    obtain ⟨p,-,he⟩ := expand _ _ hv hcost
    exact ⟨p,he⟩
