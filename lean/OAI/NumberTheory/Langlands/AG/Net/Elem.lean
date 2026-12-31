module

public import OAI.NumberTheory.Langlands.AG.Fluid.Basic
public import OAI.NumberTheory.Langlands.IsBC
public import Mathlib.Algebra.Category.ModuleCat.Basic
import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.IsBC.Res

/-!
# Flat cover tools for modules

Gluing elements under base change (a version of `QC.exists_elem`
not requiring a QC object). Testing equality.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid

namespace Net

open Algebra.Langlands Langlands

variable {k : Type} [CommRing k] {A B C D : CommAlgCat.{0} k}

abbrev ring (φ : A ⟶ B) := φ.hom.toRingHom

section
variable {M : Type} [AddCommGroup M] [Module A M]

lemma eq_local {x y : M}
    (h : FLocal A fun {B} φ => FF φ →
      ∃ (N : ModuleCat.{0} B) (f : M →ₛₗ[ring φ] N), IsBC f ∧ f x = f y) : x = y := by
  apply sub_eq_zero.mp
  refine eq_zero_of_near fun (p : PrimeSpectrum A) => ?_
  obtain ⟨_, _, _, rfl, t, e⟩ := h.exists_flat p
  obtain ⟨_, _, b, s⟩ := e t
  exact b.nearZero t (.of_eq_zero _ (by rw [map_sub]; exact sub_eq_zero.mpr s))

variable (c : FlatCover A)
  {N : c.I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (c.B i) (N i)]
  {f : ∀ i, M →ₛₗ[ring (c.f i)] N i}

lemma eq_cover (h : ∀ i, IsBC (f i)) {x y : M} (e : ∀ i, f i x = f i y) : x = y := by
  apply sub_eq_zero.mp
  refine eq_zero_of_near fun (p : PrimeSpectrum A) => ?_
  obtain ⟨i, _, rfl⟩ := c.cover p
  exact (h i).nearZero (c.flat i) (.of_eq_zero _ (by rw [map_sub]; exact sub_eq_zero.mpr (e i)))

lemma range_cover (h : ∀ i, IsBC (f i)) {x : M}
    {P : Type} [AddCommGroup P] [Module A P]
    {g : P →ₗ[A] M}
    (e : ∀ i, ∃ (Q : ModuleCat.{0} (c.B i)) (a : P →ₛₗ[ring (c.f i)] Q)
      (b : Q →ₗ[c.B i] N i), IsBC a ∧ (∀ z, b (a z) = f i (g z)) ∧ f i x ∈ b.range) :
    x ∈ g.range := by
  refine mem_of_near fun p => ?_
  obtain ⟨i, q, rfl⟩ := c.cover p
  obtain ⟨_, _, _, s, v, t⟩ := e i
  exact (h i).nearMem (c.flat i) q (s.range_le_spanMap v t)

lemma glue_elem (h : ∀ i, IsBC (f i)) (x : ∀ i, N i)
    (match' : ∀ i j {D} (a : c.B i ⟶ D) (b : c.B j ⟶ D), FF a → FF b →
      c.f i ≫ a = c.f j ≫ b →
      ∃ (Q : ModuleCat.{0} D) (u : N i →ₛₗ[ring a] Q) (v : N j →ₛₗ[ring b] Q),
        IsBC u ∧ (∀ z, u (f i z) = v (f j z)) ∧ u (x i) = v (x j)) :
    ∃ z, ∀ i, f i z = x i := by
  let r := LinearMap.pi fun i => Res.lift (f i)
  suffices (fun i => Res.of _ (x i)) ∈ r.range by
    obtain ⟨z, e⟩ := this
    exact ⟨z, fun i => congrArg (fun g => Res.val (g i)) e⟩
  refine mem_of_near fun p => ?_
  obtain ⟨j, q, rfl⟩ := c.cover p
  let a i := pushout.inl (c.f i) (c.f j)
  let b i := pushout.inr (c.f i) (c.f j)
  have s i := IsPushout.of_hasPushout (c.f i) (c.f j)
  choose Q u v hu sq eq using fun i =>
    match' i j (a i) (b i) ((s i).flip.ring_flat (c.flat j)) ((s i).ring_flat (c.flat i))
      (s i).w
  have w i : (ring (a i)).comp (ring (c.f i)) = (ring (b i)).comp (ring (c.f j)) :=
    congrArg ring (s i).w
  let g := piMapSL fun i => Res.map (w i) (u i)
  have hg : IsBC g := .piMap fun i => IsBC.res (s i).cr (hu i)
  let r' := LinearMap.pi fun i => Res.lift (v i)
  have nat z : r' (f j z) = g (r z) := funext fun i => Res.ext (sq i z).symm
  apply hg.nearMem (c.flat j) q
  apply (h j).range_le_spanMap nat
  exact ⟨x j, funext fun i => Res.ext (eq i).symm⟩

end

/-- Produce commutative overlap legs. -/
lemma overlap {F : Fluid k} [Moves F] {x : F.obj A} {y : F.obj B} {z : F.obj C}
    {f : F.hom x y} {g : F.hom x z} (h : Cart f) (l : Cart g)
    {a : B ⟶ D} {b : C ⟶ D} (e : ⌊f⌋ₐ ≫ a = ⌊g⌋ₐ ≫ b) :
    ∃ (w : F.obj D) (u : F.hom y w) (v : F.hom z w),
      ⌊u⌋ₐ = a ∧ ⌊v⌋ₐ = b ∧ Cart u ∧ Cart v ∧ f ≫ₐ u = g ≫ₐ v := by
  obtain ⟨w, u, rfl, c⟩ := Moves.move y a
  obtain ⟨v, rfl, d⟩ := l.lift b (f ≫ₐ u) (by rw [base_comp, e])
  exact ⟨w, u, v, rfl, rfl, c, l.of_comp (d.symm ▸ h.comp c), d.symm⟩

end Net
end OAI.NumberTheory.Langlands.AG
