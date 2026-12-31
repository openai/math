module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HProject
import OAI.NumberTheory.Langlands.FRepMatrix

/-! # Hasse: descent after killing the class -/

@[expose] public section
noncomputable section
open Function
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace Hasse

open Langlands

open Module Langlands.CFT

variable {G K L : Type} [Group G] [Field K] [Field L]
  {f : K →+* L} {X : FRep L G}

lemma by_descent (gal : f.IsGalois) (fin : f.Finite)
    (t : ∀ a : f.Gal, X →ₛₗ[a.toRingHom] X)
    (comm : ∀ a g x, t a (X.ρ g x) = X.ρ g (t a x))
    (comp : ∀ a b x, t a (t b x) = t (a*b) x)
    (one : ∀ x, t 1 x = x) :
    ∃ U : FRep K G, (U.map f).Iso X := by
  classical
  have := fin.gal
  let := Fintype.ofFinite f.Gal
  let S : Set X := {x | ∀ a, t a x = x}
  have trace (x) : (∑ a, t a x) ∈ S := fun a => by
    simp_rw [map_sum,comp]
    exact Equiv.sum_comp (Equiv.mulLeft a) (fun b => t b x)
  have span : ⊤ ≤ Submodule.span L S := by
    by_contra h
    obtain ⟨l,hl,z⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_of_le_not_ge le_top h)
    refine hl (LinearMap.ext fun x => ?_)
    let v (a : f.Gal) := a.toRingHom.toMonoidHom
    have li := (linearIndependent_monoidHom L L).comp v
        (fun _ _ e => DFunLike.ext _ _ fun r => by have := DFunLike.congr_fun e r; exact this)
    change l x = 0
    rw [← one x]
    refine Fintype.linearIndependent_iff.mp li (fun a => l (t a x)) (funext fun c => ?_) 1
    have hz : l (∑ a, t a (c • x)) = 0 := z (Submodule.subset_span (trace _))
    simpa [Finset.sum_apply,v,mul_comm] using hz
  obtain ⟨ι,b,hb⟩ : ∃ (ι : Type) (b : Basis ι L X), ∀ a i, t a (b i) = b i :=
    ⟨_, Basis.ofSpan span, fun a i => Basis.ofSpan_subset span ⟨i,rfl⟩ a⟩
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  refine X.exists_map_iso_of_toMatrix b f (fun g i j => ?_)
  rw [FRep.toMatrix_apply, LinearMap.toMatrix_apply]
  let := f.toAlgebra
  have : IsGalois K L := gal
  have : FiniteDimensional K L := fin
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := K) _).mpr
  change ∀ a : f.Gal, a (b.repr (X.ρ g (b j)) i) = _
  intro a
  have e := congrArg (t a) (b.sum_repr (X.ρ g (b j)))
  simp only [map_sum,map_smulₛₗ,hb,comm] at e
  simpa [Finsupp.single_apply] using congrArg (b.coord i) e

lemma Project.descend (p : Project f X) (gal : f.IsGalois) (fin : f.Finite)
    (h : p.ob = 1) :
    ∃ U : FRep K G, (U.map f).Iso X := by
  obtain ⟨d, hd⟩ := (H2.mk_eq_one ..).mp h
  let t (a) := (d a : L)⁻¹ • p.t a
  have comp (a b x) : t a (t b x) = t (a*b) x := by
    simp only [t,LinearMap.smul_apply,map_smulₛₗ,p.comp,smul_smul,← hd,delta_apply]
    simp
    congr 1
    have : a (d b : L) ≠ 0 := by simp
    field_simp
  refine by_descent gal fin t (by simp [t,p.comm]) comp (fun x => ?_)
  have inj : Injective (t 1) :=
    (smul_right_injective _ (inv_ne_zero (d 1).ne_zero)).comp (p.bij 1).1
  exact inj (by rw [comp, one_mul])

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {E : Type} [Field E] [NumberField E]
  {σ : E →+* ℂ} {χ : FRep ℂ G}

lemma nf_finite [NumberField K] [NumberField L] (f : K →+* L) : f.Finite :=
  letI := f.toAlgebra
  inferInstanceAs (FiniteDimensional K L)

lemma Seed.piece_of_split (s : Seed σ χ) (p : Project s.f s.X)
    [NumberField K] [NumberField L] (gal : f.IsGalois)
    {i : s.B →+* K} {j : s.D →+* L} (sq : j.comp s.f = f.comp i)
    (kill : brRes s.gal f i j sq p.ob = 1) :
    Piece σ χ i.degree := by
  obtain ⟨q,hq⟩ := p.extend s.gal sq
  obtain ⟨U,h⟩ := q.descend gal (nf_finite _) (hq.trans kill)
  apply s.from_field i U
  · unfold FRep.OpenKer
    rw [← FRep.ker_map f]
    exact h.openKer.mpr (s.openX.map _)
  · ext g
    apply f.injective
    rw [← FRep.char_map,h.char,FRep.char_map,s.char]
    exact DFunLike.congr_fun sq (s.tr g)

end Hasse
end OAI.NumberTheory.Langlands.BlochKato.Poly
