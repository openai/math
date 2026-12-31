module

public import OAI.ArithmeticGeometry.Langlands.RectangleRegularity

/-!
# Modules bounded by a rectangle
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open scoped ENNReal
open Submodule Function

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]
  {N : Type*} [AddCommGroup N] [Module (AinfC p) N]
  {P : Type*} [AddCommGroup P] [Module (AinfC p) P]
  {X Y Z : Submodule (AinfC p) M}

variable {n m : ℕ} {r s : ℚ}

namespace BoxBound

theorem smul (h : BoxBound p M n r) {a : A} (ha : a ∈ boxRect p n r) (x : M) :
    a • x = 0 := by
  obtain ⟨b,c,rfl⟩ := mem_boxPair.mp ha
  rw [add_smul, mul_smul, mul_smul, h.pow, h.bracket, smul_zero, smul_zero, zero_add]

theorem mono (h : BoxBound p M n r) (hn : n ≤ m) (hr : r ≤ s) : BoxBound p M m s :=
  ⟨h.smul (boxRect_anti p hn hr (boxRect_pow p m s)),
   h.smul (boxRect_anti p hn hr (boxRect_bracket p m s))⟩

theorem of_injective (h : BoxBound p N n r) (f : M →ₗ[A] N) (hf : Injective f) :
    BoxBound p M n r := by
  constructor
  · intro x; apply hf; rw [map_smul, h.pow, map_zero]
  · intro x; apply hf; rw [map_smul, h.bracket, map_zero]

theorem of_surjective (h : BoxBound p M n r) (f : M →ₗ[A] N) (hf : Surjective f) :
    BoxBound p N n r := by
  constructor
  · rintro x; obtain ⟨x,rfl⟩ := hf x; rw [← map_smul, h.pow, map_zero]
  · rintro x; obtain ⟨x,rfl⟩ := hf x; rw [← map_smul, h.bracket, map_zero]

theorem submodule (h : BoxBound p M n r) (X : Submodule A M) : BoxBound p X n r :=
  h.of_injective _ X.subtype_injective

theorem quotient (h : BoxBound p M n r) (X : Submodule A M) : BoxBound p (M ⧸ X) n r :=
  h.of_surjective _ X.mkQ_surjective

theorem of_exact (f : M →ₗ[A] N) (g : N →ₗ[A] P) (he : Exact f g)
    (hx : BoxBound p M n r) (hy : BoxBound p P m s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    BoxBound p N (n+m) (r+s) := by
  have aux (a b : A) (ha : ∀ x : M, a • x = 0) (hb : ∀ y : P, b • y = 0) (x : N) :
      (a*b) • x = 0 := by
    obtain ⟨y,ey⟩ := (he (b • x)).mp (by rw [map_smul, hb])
    rw [mul_smul, ← ey, ← map_smul, ha, map_zero]
  constructor
  · intro x; rw [pow_add]; exact aux _ _ hx.pow hy.pow x
  · intro x; rw [boxBracket_add _ hr hs]; exact aux _ _ hx.bracket hy.bracket x

theorem prod (h : BoxBound p M n r) (h' : BoxBound p N n r) : BoxBound p (M × N) n r :=
  ⟨fun x ↦ Prod.ext (h.pow x.1) (h'.pow x.2),
   fun x ↦ Prod.ext (h.bracket x.1) (h'.bracket x.2)⟩

theorem pi {ι : Type*} {D : ι → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module A (D i)]
    (h : ∀ i, BoxBound p (D i) n r) : BoxBound p (∀ i, D i) n r :=
  ⟨fun x ↦ funext fun i ↦ (h i).pow (x i), fun x ↦ funext fun i ↦ (h i).bracket (x i)⟩

/-- Present as a quotient of a finite sum of rectangles. -/
theorem cover (h : BoxBound p M n r) [Module.Finite A M] :
    ∃ k : ℕ, ∃ f : (Fin k → A ⧸ boxRect p n r) →ₗ[A] M, Surjective f := by
  obtain ⟨k,v,hv⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let g (i) := (boxRect p n r).liftQ (LinearMap.toSpanSingleton A M (v i))
    (fun _ ha ↦ LinearMap.mem_ker.mpr (h.smul ha _))
  refine ⟨k, LinearMap.lsum A (fun _ ↦ A ⧸ boxRect p n r) A g, ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hv, span_le]
  rintro _ ⟨i,rfl⟩
  refine ⟨Pi.single i (Ideal.Quotient.mk _ 1), ?_⟩
  rw [LinearMap.lsum_piSingle]
  exact one_smul A _

theorem len_ne_top (h : BoxBound p M n r) [Module.Finite A M] : boxLen p M ≠ ∞ := by
  obtain ⟨k,f,hf⟩ := h.cover
  apply ne_top_of_le_ne_top _ (boxLen_le_of_surjective f hf)
  rw [boxLen_pi_const, boxLen_rect]
  finiteness

end BoxBound
end OAI.ArithmeticGeometry.Langlands
