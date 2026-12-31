module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.AF.SaturatedEmbedding
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts

/-!
# Equivalence criteria for arithmetic maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


section

open AF
variable {A B : Ac} [Abel A] [Abel B] {F : AF A B}

private theorem criterion {K : Type} (P : K → A)
    (gen : ∀ X : A, ∃ k Y, (∃ i : Mor Y (P k), i.Monic) ∧ (∃ p : Mor Y X, p.Epic))
    (gen' : ∀ X : B, ∃ k Y, (∃ i : Mor Y (F (P k)), i.Monic) ∧ (∃ p : Mor Y X, p.Epic))
    (he : F.Exact) (hf : F.Faithful)
    (hs : ∀ k, Function.Surjective (F.sub (X := P k))) : F.IsEquiv := by
  have h : F.SaturatedEmbedding := by
    refine ⟨he,hf,fun X x => ?_⟩
    obtain ⟨k,Y,⟨i,hi⟩,p,hp⟩ := gen X
    obtain ⟨z,hz⟩ := hs k ((F.map i).push ((F.map p).pull x))
    refine ⟨p.push (i.pull z),?_⟩
    rw [he.sub_push,he.sub_pull,hz,(he.map_monic hi).pull_push,
      (he.map_epic hp).push_pull]
  refine ⟨h.full,hf,fun X => ?_⟩
  obtain ⟨k,Y,⟨i,hi⟩,p,hp⟩ := gen' X
  obtain ⟨Z,⟨e⟩⟩ := h.closed_sub hi
  exact h.closed_quot (e.hom_epic.seq hp)

end


namespace Map

variable {R S : Arith}

def CoversBundles (m : Map R S) : Prop :=
  ∀ B : S.Bundle, ∃ A : R.Bundle, Nonempty (IsoA (m.c A.obj) B.obj)

namespace CoversBundles

variable {m : Map R S} (h : m.CoversBundles)

include h

theorem generic [Trimmed R] [Trimmed S]
    (hs : ∀ A : R.Bundle, Function.Surjective (m.g.sub (X := A.gen))) : m.g.IsEquiv := by
  refine criterion Bundle.gen ?_ ?_ m.exactG m.faithfulG hs
  · intro X
    obtain ⟨A,x,p,hp⟩ := Trimmed.generated X
    exact ⟨A,_,⟨_,x.incl_monic⟩,p,hp⟩
  · intro X
    obtain ⟨B,x,p,hp⟩ := Trimmed.generated X
    obtain ⟨A,⟨i⟩⟩ := h B
    exact ⟨A,_,⟨_,x.incl_monic.seq ((m.bundle A).mapIso B i).symm.hom_monic⟩,p,hp⟩

theorem generic_of_rat [Coherent R] [Trimmed R] [Trimmed S] [IsDense S]
    (hs : ∀ (A : R.Bundle) (x), (m.bundle A).Rational x → ∃ p, m.g.sub p = x) :
    m.g.IsEquiv :=
  h.generic (fun A x => closure_minimal (fun {p} => hs A p)
    m.isometry_g_sub.isClosedEmbedding.isClosed_range (IsDense.dense (m.bundle A) x))


private theorem cover (X : S.C) : ∃ A : R.Bundle, ∃ p : Mor (m.c A.obj) X, p.Epic := by
  obtain ⟨Y,p,hy,hp⟩ := S.cover' X
  obtain ⟨A,⟨i⟩⟩ := h ⟨Y,_,.refl _,⟨hy⟩⟩
  exact ⟨_,_,i.hom_epic.seq hp⟩

theorem isEquiv (e : m.CutExact) (hg : m.g.IsEquiv) : m.IsEquiv := by
  refine ⟨criterion Bundle.obj ?_ ?_ m.exactC m.faithfulC ?_,hg⟩
  · intro X
    obtain ⟨Y,p,hy,hp⟩ := R.cover' X
    exact ⟨⟨Y,_,.refl _,⟨hy⟩⟩,_,⟨_,(IsoA.refl _).hom_monic⟩,p,hp⟩
  · intro X
    obtain ⟨A,p,hp⟩ := h.cover X
    exact ⟨A,_,⟨_,(IsoA.refl _).hom_monic⟩,p,hp⟩
  · intro B x
    obtain ⟨A,p,hp⟩ := h.cover x.obj
    obtain ⟨f,hf⟩ := hg.full ((m.bundle A).map (m.bundle B) (p ≫ₐ x.incl))
    obtain ⟨a,rfl⟩ := (e.integral_iff A B m.faithfulC f).mp ⟨_,hf.symm⟩
    rw [← m.bundle_map,Bundle.map_inj] at hf
    exact ⟨a.range,by rw [m.exactC.sub_range,hf,hp.range_seq,Sb.range_incl]⟩

end CoversBundles
end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
