module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Match
public import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Rectangular bases from finite quotients; passage to dense extensions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf


namespace Jet

open Module IsLocalRing

variable {k : Type} [Field k] {n : ℕ}
variable {A B : Type*} [CommRing A] [CommRing B]

private lemma approx_pow (f : A →+* B) (I : Ideal A)
    (h : ∀ b, ∃ a, b - f a ∈ I.map f) (b : B) (r : ℕ) :
    ∃ a, b - f a ∈ (I ^ r).map f := by
  induction r generalizing b with
  | zero => exact ⟨0, by simp [Ideal.map_top]⟩
  | succ r ih =>
    obtain ⟨a,ha⟩ := h b
    have key {x : B} (hx : x ∈ I.map f) (c : B) : ∃ a, c*x - f a ∈ (I ^ (r+1)).map f := by
      change x ∈ Submodule.span B (f '' I) at hx
      induction hx using Submodule.span_induction generalizing c with
      | zero => exact ⟨0, by simp⟩
      | mem _ hx =>
        obtain ⟨x,hx,rfl⟩ := hx
        obtain ⟨y,hy⟩ := ih c
        refine ⟨y*x, ?_⟩
        rw [map_mul, ← sub_mul, pow_succ, Ideal.map_mul]
        exact Ideal.mul_mem_mul hy (Ideal.mem_map_of_mem f hx)
      | add _ _ _ _ i j =>
        obtain ⟨x,hx⟩ := i c
        obtain ⟨y,hy⟩ := j c
        exact ⟨x+y, by rw [map_add, mul_add, add_sub_add_comm]; exact add_mem hx hy⟩
      | smul d _ _ i =>
        rw [smul_eq_mul, ← mul_assoc]
        exact i (c*d)
    obtain ⟨y,hy⟩ := key ha 1
    exact ⟨a+y, by simpa [sub_add_eq_sub_sub] using hy⟩

variable [IsLocalRing A] [Algebra k A]

variable (k) in
structure BoxBasis (n m : ℕ) (X T : A) : Prop where
  span (a : A) : ∃ c : Fin n → Fin m → k, T ^ m ∣ a - rectEval X T c
  ind (c : Fin n → Fin m → k) : T ^ m ∣ rectEval X T c → c = 0
  deep : ∃ r : ℕ, maximalIdeal A ^ r ≤ Ideal.span {T ^ m}

namespace BoxBasis

variable {m : ℕ} {X T : A}

lemma zero : BoxBasis k n 0 X T where
  span a := ⟨0, by simp⟩
  ind c _ := funext fun _ ↦ funext fun i ↦ Fin.elim0 i
  deep := ⟨0, by simp⟩

lemma of_quot [IsLocalRing B] [Algebra k B] (f : A →ₐ[k] B) [IsLocalHom f]
    (hk : ∀ a, f a = 0 ↔ T^m ∣ a)
    (e : Basis (Fin n × Fin m) k B)
    (he : ∀ i, e i = f X ^ i.1.val * f T ^ i.2.val) :
    BoxBasis k n m X T := by
  have hmap (c : Fin n → Fin m → k) : f (rectEval X T c) = e.equivFun.symm (Function.uncurry c) := by
    rw [RectBases.rectEval_map, Basis.equivFun_symm_apply, rectEval_apply, Fintype.sum_prod_type]
    simp only [he, Function.uncurry]
  constructor
  · intro a
    refine ⟨Function.curry (e.equivFun (f a)), (hk _).mp ?_⟩
    rw [map_sub, hmap, Function.uncurry_curry, LinearEquiv.symm_apply_apply, sub_self]
  · intro c hc
    rw [← hk, hmap, EmbeddingLike.map_eq_zero_iff] at hc
    exact funext fun i ↦ funext fun j ↦ congrFun hc (i,j)
  · have : Module.Finite k B := Module.Finite.of_basis e
    have har := IsArtinianRing.of_finite k B
    obtain ⟨r,hr⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal B).mp har
    have h : (maximalIdeal A).map f ≤ maximalIdeal B :=
      Ideal.map_le_iff_le_comap.mpr (fun a ha hu ↦ ha (IsUnit.of_map f a hu))
    refine ⟨r, fun a ha ↦ Ideal.mem_span_singleton.mpr ((hk _).mp ?_)⟩
    have he : (maximalIdeal A ^ r).map f ≤ 0 := by
      rw [Ideal.map_pow, ← hr]
      exact Ideal.pow_right_mono h r
    exact he (Ideal.mem_map_of_mem _ ha)

lemma rectBases (h : ∀ m, BoxBasis k n m X T) (hx : X ^ n = 0) : RectBases k n X T :=
  ⟨hx, fun m ↦ (h m).span, fun {m} ↦ (h m).ind⟩

lemma dense (h : BoxBasis k n m X T) (f : A →+* B)
    (hr : ∀ b, ∃ a, b - f a ∈ (maximalIdeal A).map f) (b : B) :
    ∃ a, f T ^ m ∣ b - f a := by
  obtain ⟨r,hd⟩ := h.deep
  obtain ⟨a,ha⟩ := approx_pow f _ hr b r
  refine ⟨a, ?_⟩
  have := Ideal.map_mono hd ha
  rwa [Ideal.map_span, Set.image_singleton, map_pow, Ideal.mem_span_singleton] at this

end BoxBasis

end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
