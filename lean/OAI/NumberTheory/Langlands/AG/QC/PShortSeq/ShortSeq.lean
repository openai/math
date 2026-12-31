module

public import OAI.NumberTheory.Langlands.AG.BK
public import OAI.NumberTheory.Langlands.AG.QCTest
import OAI.NumberTheory.Langlands.BShortKernel

/-! # Pointwise short exact sequences via perfect tests -/

public section
namespace OAI.NumberTheory.Langlands.AG.QC
open CategoryTheory Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} [PerfectLocal p X] {M N P : QC X} {f : M ⟶ N} {g : N ⟶ P}

lemma PShortSeq.of_perfect (hp : P.IsBundle)
    (h : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A), ShortSeq (f.app x) (g.app x)) :
    PShortSeq f g := by
  have hs : Surjective g := .of_perfect p fun _ _ _ => (h ..).surj
  obtain ⟨K,i,hi⟩ := hs.exists_appSEPair hp
  obtain ⟨u,rfl⟩ := hi.exists_lift f (perfect_ext p fun _ _ x m =>
    ((h _ x).exact _).mpr ⟨m,rfl⟩)
  have : IsIso u := by
    apply isIso_of_perfect p
    intro _ _ x
    refine ⟨fun _ _ e => (h _ x).inj (congrArg (i.app x) e), fun v => ?_⟩
    obtain ⟨m,em⟩ := ((h _ x).exact _).mp ((hi.exact x _).mpr ⟨v,rfl⟩)
    exact ⟨m,hi.injective x em⟩
  intro _ x
  refine ⟨(hi.injective x).comp (u.app_bijective x).injective, fun v => ?_, hs x⟩
  rw [hi.exact x v]
  exact ⟨by
    rintro ⟨t,rfl⟩
    obtain ⟨m,rfl⟩ := (u.app_bijective x).surjective t
    exact ⟨_,rfl⟩, by rintro ⟨t,rfl⟩; exact ⟨_,rfl⟩⟩

end OAI.NumberTheory.Langlands.AG.QC
