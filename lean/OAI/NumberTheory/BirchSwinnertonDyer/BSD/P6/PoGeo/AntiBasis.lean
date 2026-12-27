module
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Bases for the anti-part

`AntiBasis K ι d` stores field coordinates on an involution's
anti-part, as evaluation and coordinate maps
on the *whole* space, composing to `id` and anti-projection.

Applied to Betti cohomology of the CY flowers:
`choose_pins` on integral cohomology → rational anti-projection
yields integral basis pins `p`. Then `lift_pins` produces
an `AntiBasis` over each char-zero field, and integral coordinates
of integral classes, with pins as basis after projection.
Compatibility with additive coefficient change via `eval_coeff`.

Use `rep` and `integral` to obtain lattice representations
for loops and for the arithmetic fundamental group respectively.

-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Matrix

/-- Coordinates for the anti-part of an involution. -/
structure AntiBasis (K ι : Type) [Field K]
    {M : Type} [AddCommGroup M] [Module K M] (d : M → M) where
  eval : (ι → K) →ₗ[K] M
  coord : M →ₗ[K] (ι → K)
  coord_eval (v) : coord (eval v) = v
  eval_coord (x) : eval (coord x) = (2⁻¹ : K) • (x - d x)

namespace AntiBasis

variable {K ι M : Type} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] {d : M → M}

omit [CharZero K] in
theorem injective (b : AntiBasis K ι d) : Function.Injective b.eval :=
  Function.LeftInverse.injective b.coord_eval

theorem anti (b : AntiBasis K ι d) (v) : d (b.eval v) = -b.eval v := by
  have h := congrArg ((2 : K) • ·) (b.eval_coord (b.eval v))
  rw [b.coord_eval, smul_inv_smul₀ (by norm_num : (2 : K) ≠ 0), two_smul] at h
  rw [sub_eq_add_neg] at h
  exact (neg_eq_iff_eq_neg.mp (add_left_cancel h).symm)

theorem of_anti (b : AntiBasis K ι d) {x} (h : d x = -x) :
    b.eval (b.coord x) = x := by
  rw [b.eval_coord, h, sub_neg_eq_add, ← two_smul K, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]

section Change

variable {N : Type} [AddCommGroup N] [Module K N] {e : N → N}

omit [CharZero K] in
theorem eval_coord_map (b : AntiBasis K ι d) (c : AntiBasis K ι e)
    (L : M →ₗ[K] N) (h : ∀ x, L (d x) = e (L x)) (x) :
    c.eval (c.coord (L x)) = L (b.eval (b.coord x)) := by
  rw [c.eval_coord, b.eval_coord, map_smul, map_sub, h]

omit [CharZero K] in
theorem eval_coord_eval (b : AntiBasis K ι d) (c : AntiBasis K ι e)
    (L : M →ₗ[K] N) (h : ∀ x, L (d x) = e (L x)) (v) :
    c.eval (c.coord (L (b.eval v))) = L (b.eval v) := by
  rw [b.eval_coord_map c L h, b.coord_eval]

/-- Transport anti coordinates along a linear equivalence. -/
@[expose] def map (b : AntiBasis K ι d) (L : M ≃ₗ[K] N)
    (h : ∀ x, L (d x) = e (L x)) : AntiBasis K ι e where
  eval := L.toLinearMap.comp b.eval
  coord := b.coord.comp L.symm.toLinearMap
  coord_eval := by simp [b.coord_eval]
  eval_coord := by simp [b.eval_coord, h]

end Change

/-- From a basis family of anti vectors. -/
theorem of_family [Fintype ι] [DecidableEq ι]
    (D : M →ₗ[K] M) (f : ι → M) (hd : ∀ i, D (f i) = -f i)
    (hspan : ∀ x, ∃ c : ι → K,
      ∑ i, c i • f i = (2⁻¹ : K) • (x - D x))
    (hi : LinearIndependent K f) :
    ∃ b : AntiBasis K ι D, ∀ i, b.eval (Pi.single i 1) = f i := by
  let L := Fintype.linearCombination K f
  have hL : Function.Injective L := by
    intro v w h
    rw [←sub_eq_zero]
    exact funext (Fintype.linearIndependent_iff.mp hi (v-w)
      (show L _ = 0 by rw [map_sub, h, sub_self]))
  let P := (2⁻¹ : K) • (LinearMap.id - D)
  have : ∀ x, ∃ c, L c = P x := hspan
  choose c hc using this
  let C : M →ₗ[K] (ι → K) := {
    toFun := c
    map_add' := fun x y ↦ hL (by rw [map_add, hc, hc, hc, map_add])
    map_smul' := fun a x ↦ hL (by rw [map_smul, hc, hc, map_smul]; rfl)
  }
  have he (v) : C (L v) = v := by
    apply hL
    change L (c _) = _
    have hn : D (L v) = -L v := by simp [L, Fintype.linearCombination_apply, hd]
    rw [hc]
    change (2⁻¹ : K) • (L v - D (L v)) = _
    rw [hn, sub_neg_eq_add, ← two_smul K, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]
  refine ⟨⟨L, C, he, hc⟩, fun i ↦ ?_⟩
  change L _ = _
  simp [L, Fintype.linearCombination_apply, Pi.single_apply]

section Rep

variable {A : Type} [CommRing A] [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- Integral representation from preservation of basis span one
column at a time. -/
theorem rep {G : Type*} [Monoid G] (b : AntiBasis K ι d)
    (f : A →+* K) (hf : Function.Injective f)
    (ρ : G → M →ₗ[K] M) (hd : ∀ g x, ρ g (d x) = d (ρ g x))
    (ho : ∀ x, ρ 1 x = x)
    (hm : ∀ g h x, ρ (g * h) x = ρ g (ρ h x))
    (h : ∀ g i, ∃ v, f ∘ v = b.coord (ρ g (b.eval (Pi.single i 1)))) :
    ∃ R : G →* Matrix ι ι A, ∀ g v, b.eval ((R g).map f *ᵥ v) = ρ g (b.eval v) := by
  choose c hc using h
  let R (g) : Matrix ι ι A := of fun j i ↦ c g i j
  have hg (g v) : b.eval ((R g).map f *ᵥ v) = ρ g (b.eval v) := by
    obtain ⟨v, rfl⟩ : ∃ w : ι → K, (∑ i, w i • Pi.single i (1 : K) : ι → K) = v := by
      refine ⟨v, funext fun j ↦ ?_⟩
      simp [Finset.sum_apply, Pi.single_apply]
    have hs (i) : (R g).map f *ᵥ Pi.single i 1 =
        b.coord (ρ g (b.eval (Pi.single i 1))) := by
      simpa using! hc g i
    simp_rw [mulVec_sum, mulVec_smul, hs, map_sum, map_smul, b.eval_coord_eval b _ (hd g)]
  have he {S T : Matrix ι ι A}
      (h : ∀ v, b.eval (S.map f *ᵥ v) = b.eval (T.map f *ᵥ v)) : S = T := by
    ext i j
    exact hf (by simpa using congrFun (b.injective (h (Pi.single j 1))) i)
  have hone : R 1 = 1 := he fun v ↦ by rw [hg, ho, Matrix.map_one, one_mulVec] <;> simp
  have hmul (g h) : R (g*h) = R g * R h :=
    he fun v ↦ by rw [hg, hm, Matrix.map_mul, ← mulVec_mulVec, hg, hg]
  exact ⟨⟨⟨R, hone⟩, hmul⟩, hg⟩

end Rep

/-- Choose basis pins in integral cohomology, projecting to a basis of
the lattice. -/
theorem choose_pins {H V : Type} [AddCommGroup H]
    [AddCommGroup V] [Module ℚ V] [Module.Finite ℤ H] (f : H →+ V) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → H), LinearIndependent ℚ (f ∘ p) ∧
      ∀ x : H, ∃ c : ι → ℤ, f x = ∑ i, c i • f (p i) := by
  let S := LinearMap.range f.toIntLinearMap
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans ℚ
  let b := Module.Free.chooseBasis ℤ S
  choose p hp using fun i ↦ (b i).property
  refine ⟨_, inferInstance, p, ?_, ?_⟩
  · have he : f ∘ p = S.subtype ∘ b := funext hp
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ, he]
    exact b.linearIndependent.map' _ (Submodule.ker_subtype _)
  intro x
  let y : S := ⟨f x, x, rfl⟩
  change ∀ i, f (p i) = (b i : V) at hp
  refine ⟨b.repr y, ?_⟩
  simp_rw [hp]
  simpa only [map_sum, map_smul] using! congrArg S.subtype (b.sum_repr y).symm

section Lifting

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem lift_li {V : Type} [AddCommGroup V] [Module ℚ V]
    (k : V →+ M) (hl : ∀ ℓ : K →+ ℚ, ∃ l : M →+ V,
      ∀ a v, l (a • k v) = ℓ a • v) (g : ι → V) (hi : LinearIndependent ℚ g) :
    LinearIndependent K (k ∘ g) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c h i
  let : Module ℚ K := Module.compHom K (Rat.castHom K)
  let b := Module.Free.chooseBasis ℚ K
  apply b.repr.injective
  rw [map_zero]
  ext j
  obtain ⟨l, hl'⟩ := hl (b.coord j).toAddMonoidHom
  refine Fintype.linearIndependent_iff.mp hi ((b.coord j) ∘ c) ?_ i
  have := congrArg l h
  simpa only [Function.comp_apply, map_sum, hl', map_zero] using! this

/-- Extend the integral lattice basis to anti coordinates over any
characteristic-zero field. -/
theorem lift_pins {H V : Type} [AddCommGroup V] [Module ℚ V]
    (f : H → V) (p : ι → H)
    (hi : LinearIndependent ℚ (f ∘ p))
    (hZ : ∀ x : H, ∃ c : ι → ℤ, f x = ∑ i, c i • f (p i))
    (D : M →ₗ[K] M) (hd : ∀ y, D (D y) = y)
    (k : V →+ M) (q : H → M)
    (hk : ∀ x, (2⁻¹ : K) • (q x - D (q x)) = k (f x))
    (hl : ∀ ℓ : K →+ ℚ, ∃ l : M →+ V, ∀ a v, l (a • k v) = ℓ a • v)
    (hs : Submodule.span K (Set.range q) = ⊤) :
    ∃ b : AntiBasis K ι D, (∀ i, b.coord (q (p i)) = Pi.single i 1) ∧
      ∀ x, ∃ v : ι → ℤ, b.coord (q x) = fun i ↦ (v i : K) := by
  let g := k ∘ f ∘ p
  let L := Fintype.linearCombination K g
  let P := (2⁻¹ : K) • (LinearMap.id - D)
  have hd' (i) : D (g i) = -g i := by
    simp only [g, Function.comp_apply, ← hk, map_smul, map_sub, hd]
    rw [← smul_neg, neg_sub]
  have hZ' (x) : ∃ v : ι → ℤ, L (fun i ↦ v i) = P (q x) := by
    obtain ⟨v, hv⟩ := hZ x
    refine ⟨v, ?_⟩
    rw [show P (q x) = _ from hk x, hv, map_sum]
    simp [Int.cast_smul_eq_zsmul, L, g, Fintype.linearCombination_apply]
  have hs' : ⊤ ≤ (LinearMap.range L).comap P := by
    rw [←hs, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := hZ' x
    exact ⟨_, hv⟩
  obtain ⟨b, hb⟩ := of_family D g hd' (fun y ↦ hs' (Submodule.mem_top (x := y)))
    (lift_li k hl _ hi)
  refine ⟨b, fun i ↦ b.injective ?_, ?_⟩
  · rw [b.eval_coord, hk, hb]; rfl
  have he (v) : b.eval v = L v := by
    have : ∑ i, v i • Pi.single i (1 : K) = v := by ext; simp [Pi.single_apply]
    conv_lhs => rw [← this]
    simp_rw [map_sum, map_smul, hb]
    rfl
  intro x
  obtain ⟨v, hv⟩ := hZ' x
  exact ⟨v, b.injective (by rw [b.eval_coord, he, hv]; rfl)⟩

end Lifting

section Coeff

variable {L N : Type} [Field L] [CharZero L] [AddCommGroup N] [Module L N] {e : N → N}
    (b : AntiBasis K ι d) (c : AntiBasis L ι e)
    (f : M →+ N) (hd : ∀ x, f (d x) = e (f x))

include hd

theorem eval_coord_add (x) :
    c.eval (c.coord (f x)) = f (b.eval (b.coord x)) := by
  rw [b.eval_coord, c.eval_coord]
  suffices h : f x - e (f x) = (2 : L) • f ((2⁻¹ : K) • (x - d x)) by
    rw [h, inv_smul_smul₀ (by norm_num : (2 : L) ≠ 0)]
  rw [two_smul, ← map_add, ← two_smul K, smul_inv_smul₀ (by norm_num : (2 : K) ≠ 0), map_sub, hd]

theorem coord_coeff (g : K → L)
    (he : ∀ v, f (b.eval v) = c.eval (g ∘ v)) (x) :
    c.coord (f x) = g ∘ b.coord x := by
  apply c.injective
  rw [b.eval_coord_add c f hd, he]

theorem eval_coeff [Fintype ι] [DecidableEq ι]
    (q : ι → M) (hq : ∀ i, b.coord (q i) = Pi.single i 1)
    (r : ι → N) (hr : ∀ i, c.coord (r i) = Pi.single i 1)
    (g : K → L) (he : ∀ i a, f (a • q i) = g a • r i) (v) :
    f (b.eval v) = c.eval (g ∘ v) := by
  have hv : b.coord (∑ i, v i • q i) = v := by
    ext
    simp [hq, Pi.single_apply]
  conv_lhs => rw [←hv]
  rw [← b.eval_coord_add c f hd]
  congr 1
  ext
  simp [he, hr, Pi.single_apply]

end Coeff

omit [CharZero K] in
/-- Dyadic coordinates are integral on classes from dyadic integer
coefficients, by span. -/
theorem integral {A N H : Type} [Ring A] [AddCommGroup N] [Module A N]
    (c : A →+* K) (f : N →+ M) (hf : ∀ a y, f (a • y) = c a • f y)
    (q : H → N) (hs : Submodule.span A (Set.range q) = ⊤)
    (b : AntiBasis K ι d)
    (hi : ∀ x, ∃ v : ι → ℤ, b.coord (f (q x)) = fun i ↦ (v i : K))
    (y) :
    ∃ v, c ∘ v = b.coord (f y) := by
  have hy : y ∈ Submodule.span A (Set.range q) := by rw [hs]; trivial
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨v, hv⟩ := hi x
    exact ⟨fun i ↦ (v i : A), by rw [hv]; ext; simp⟩
  | zero => exact ⟨0, by ext; simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v + w, by rw [map_add, map_add, ←hv, ←hw]; ext; simp⟩
  | smul a _ _ hx =>
    obtain ⟨v, hv⟩ := hx
    exact ⟨a • v, by rw [hf, map_smul, ←hv]; ext; simp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.AntiBasis
