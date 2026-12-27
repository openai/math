module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieElementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori

/-!
# Dimension formulas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Module

namespace BSD.Common

variable {K : Type} [Field K] {ι : Type}

namespace GS

variable (G H : GS K) [G.IsSmooth] [H.IsSmooth]

@[simp] lemma dim_trivial : (trivial K).dim = 0 := by
  rw [← finrank_lie, finrank_zero_of_subsingleton]

@[simp] lemma dim_Gm : (Gm K).dim = 1 := by
  rw [← finrank_lie, (Gm.dlog K).finrank_eq, finrank_self]

@[simp] lemma dim_Ga : (Ga K).dim = 1 := by
  rw [← finrank_lie, (Ga.d K).finrank_eq, finrank_self]

@[simp] lemma dim_prod : (G.prod H).dim = G.dim + H.dim := by
  rw [← finrank_lie, (lieProd G H).finrank_eq, finrank_prod, finrank_lie, finrank_lie]

@[simp] lemma dim_pi [Fintype ι] (G : ι → GS K) [∀ i, (G i).IsSmooth] :
    (pi G).dim = ∑ i, (G i).dim := by
  rw [← finrank_lie, (liePi G).finrank_eq, finrank_pi_fintype]
  simp [finrank_lie]

@[simp] lemma dim_splitTorus [_root_.Finite ι] : (splitTorus K ι).dim = Nat.card ι := by
  cases nonempty_fintype ι
  simp [splitTorus, Nat.card_eq_fintype_card]

lemma Split.exists_iso {G : GS K} [G.IsSmooth] (h : G.Split) :
    Nonempty (G ≅ splitTorus K (Fin G.dim)) := by
  obtain ⟨n, ⟨e⟩⟩ := h
  have : G.dim = n := by simpa using dim_iso e
  simpa only [this] using (show Nonempty (G ≅ splitTorus K (Fin n)) from ⟨e⟩)

variable {G H} {I : GS K} [I.IsSmooth]

lemma SmoothExact.dim {u : G ⟶ H} {v : H ⟶ I} (h : SmoothExact u v) :
    H.dim = G.dim + I.dim := by
  have e := v.lie.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h.surjective_lie, finrank_top,
    h.exact_lie.linearMap_ker_eq, LinearMap.finrank_range_of_inj h.injective_lie,
    finrank_lie, finrank_lie, finrank_lie, add_comm] at e
  exact e.symm

end GS

namespace AV

@[simp] lemma dim_trivial : (trivial K).dim = 0 := GS.dim_trivial

@[simp] lemma dim_prod (A B : AV K) : (A.prod B).dim = A.dim + B.dim :=
  GS.dim_prod A.toGS B.toGS

@[simp] lemma dim_pi [Fintype ι] (A : ι → AV K) :
    (pi A).dim = ∑ i, (A i).dim :=
  GS.dim_pi (fun i => (A i).toGS)

end AV

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
