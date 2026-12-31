module

public import OAI.NumberTheory.Langlands.AG.EQC.BShort
public import OAI.NumberTheory.Langlands.AG.EQC.Exterior

/-!
# Determinants of short exact sequences
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory

variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {m n : ℕ}

namespace QC

variable {M N P : QC X} {i : M ⟶ N} {q : N ⟶ P}

lemma BShort.rankedSES (h : BShort i q)
    (hm : M.HasRank m) (hn : P.HasRank n) :
    RankedSES m n i q := by
  intro A x
  obtain ⟨hi, he, hq⟩ := sePair_module_iff.mp (h.ev x)
  exact ⟨hm x, hn x, he, hi, hq⟩

lemma RankedSES.toBShort (h : RankedSES m n i q) :
    BShort i q :=
  ⟨h.left.isBundle, h.middle.isBundle, h.right.isBundle, fun x =>
    sePair_module_iff.mpr ⟨(h x).inj,(h x).exact,(h x).surj⟩⟩

end QC

lemma EQC.BShort.det_exact {M N P : EQC G} {i : M ⟶ N} {q : N ⟶ P} (h : BShort i q)
    (hm : M.val.HasRank m) (hn : P.val.HasRank n) :
    (N.det (h.hom.rankedSES hm hn).middle).cls = (M.det hm).cls + (P.det hn).cls :=
  EQC.det_exact i q (h.hom.rankedSES hm hn)

end OAI.NumberTheory.Langlands.AG
