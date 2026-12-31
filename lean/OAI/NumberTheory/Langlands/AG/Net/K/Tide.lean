module

public import OAI.NumberTheory.Langlands.AG.Net.K.Deck
public import OAI.NumberTheory.Langlands.AG.Net.K.Crest
import OAI.NumberTheory.Langlands.AG.BundleDesc
import Mathlib.RingTheory.Flat.EquationalCriterion
import OAI.NumberTheory.Langlands.IsBC.Ker
import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Band finiteness at the next degree

Locally the band is the homology map of a comparison of perfect complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex Function

namespace Net.K
variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {P Q R : BComplex A} {F : ModuleCat.{0} A} {s : Bath A}
  {φ : A ⟶ B} {ψ : B ⟶ C} {n : ℤ}

section
variable {M N : ModuleCat.{0} A} {M' N' : ModuleCat.{0} B}
  {f : M →ₗ[A] N} {g : M' →ₗ[B] N'}

def Tide (φ : A ⟶ B) (f : M →ₗ[A] N) (g : M' →ₗ[B] N') : Prop :=
  FF φ ∧ ∃ (a : M →ₛₗ[ring φ] M') (b : N →ₛₗ[ring φ] N'),
    IsBC a ∧ IsBC b ∧ ∀ x, b (f x) = g (a x)

lemma Tide.surj (t : Tide φ f g) (h : Surjective f) : Surjective g := by
  obtain ⟨_, _, _, _, b, e⟩ := t
  exact b.surjective_of_square (fun x => (e x).symm) h

lemma Tide.bij (t : Tide φ f g) (h : Bijective f) : Bijective g := by
  refine ⟨?_, t.surj h.2⟩
  obtain ⟨ff, _, _, a, b, e⟩ := t
  exact a.injective_of_flat b e ff h.1

lemma Tide.coker (t : Tide φ f g) :
    ∃ a : (N ⧸ f.range) →ₛₗ[ring φ] (N' ⧸ g.range), IsBC a := by
  obtain ⟨_, a, b, ha, hb, e⟩ := t
  refine ⟨f.range.mapQ g.range b (by
    rintro _ ⟨x, rfl⟩; exact ⟨_, (e x).symm⟩), ?_⟩
  exact ha.of_right_exact hb (fun x => Submodule.Quotient.mk_eq_zero _)
    f.range.mkQ_surjective (fun x => Submodule.Quotient.mk_eq_zero _)
    g.range.mkQ_surjective e fun _ => rfl

lemma Tide.ker (t : Tide φ f g) :
    ∃ a : f.ker →ₛₗ[ring φ] g.ker, IsBC a := by
  obtain ⟨ff, a, b, ha, hb, e⟩ := t
  exact ⟨a.restrict (fun x (h : f x = 0) =>
    LinearMap.mem_ker.mpr (by rw [← e, h, map_zero])),
    ha.of_left_exact hb ff f.exact_subtype_ker_map f.ker.subtype_injective
      g.exact_subtype_ker_map g.ker.subtype_injective (fun _ => rfl) e⟩

end

lemma fp_desc (c : FlatCover A)
    {M : Type} [AddCommGroup M] [Module A M]
    {N : c.I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (c.B i) (N i)]
    {u : ∀ i, M →ₛₗ[ring (c.f i)] N i} (hu : ∀ i, IsBC (u i))
    (h : ∀ i, FiniteProjective (c.B i) (N i)) : FiniteProjective A M := by
  have pf i := (h i).projective
  have fn i := (h i).finite
  have := c.flat_desc hu fun i => inferInstance
  have := c.finitePresentation_desc hu fun _ => Module.finitePresentation_of_projective ..
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

namespace Deck.Sail
variable {D : Deck s} (r : D.Sail P)

lemma comparison (p : P.IsPerf) (x : s.Pt B) (ff : FF x.val) :
    ∃ (Y : BComplex B) (g : Hom Y (D.obj x)), Y.IsPerf ∧
    (∀ l, Base P l → Base Y l) ∧
    ∀ i, Tide x.val (r.band i) (g.H i) := by
  obtain ⟨Y, f, hf⟩ := exists_bc P (ring x.val)
  have c := (hit_cart ..).mpr (isCart_of_isBC hf)
  obtain ⟨a, m, e⟩ := c.lift (𝟙 B) (r.leg x) (Category.comp_id _)
  obtain ⟨g, rfl⟩ := exists_hit a m
  refine ⟨Y, g, p.baseChange hf, fun _ h => h.ascend hf, fun i =>
    ⟨ff, _, _, onH_bc _ (base_hit ..) ff c _, (D.hw i).leg_bc x ff, fun u => ?_⟩⟩
  rw [r.band_at, ← e, runH_comp, runH_hit]
  rfl

def Reached (n : ℤ) := ∀ i, n < i → Bijective (r.band i)

lemma coker_fin (p : P.IsPerf) (v : r.Reached n) :
    Module.Finite A (D.port n ⧸ (r.band n).range) := by
  obtain ⟨d⟩ := s.key
  choose Y g y b t using fun i => r.comparison p (d.pt i) (d.c.flat i)
  choose u hu using fun i => (t i n).coker
  exact d.c.finite_desc hu fun i => fin_coker (y i) (D.perf _) fun j h =>
    (t i j).bij (v j h)

lemma ker_fin (p : P.IsPerf) (v : r.Reached n) (w : Surjective (r.band n))
    (d : Key s) :
    Module.Finite A (r.band n).ker ∧
      (Base P n → (∀ i, Base (D.obj (d.pt i)) n) → FiniteProjective A (r.band n).ker) := by
  choose Y g y b t using fun i => r.comparison p (d.pt i) (d.c.flat i)
  choose u hu using fun i => (t i n).ker
  have h i := fin_ker (y i) (D.perf _) (fun j l => (t i j).bij (v j l)) ((t i n).surj w)
  exact ⟨d.c.finite_desc hu (fun i => (h i).1), fun a c =>
    fp_desc d.c hu fun i => (h i).2 (b i _ a) (c i)⟩

end Deck.Sail
end Net.K
end OAI.NumberTheory.Langlands.AG
