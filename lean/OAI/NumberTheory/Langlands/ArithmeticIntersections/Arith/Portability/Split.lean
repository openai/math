module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Compress
public import OAI.NumberTheory.Langlands.Opposite

import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf

public import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Portable: HN splits after a fresh battery

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability


open Filter
open scoped Ac

variable {R : Arith} [Full R]


private theorem compl_of_split {C : Ac} [Abel C] {X Y : C}
    {i : Mor X Y} {s : Mor Y X} (eq : i ≫ₐ s = aid _) :
    ∃ Z, IsCompl i.range Z := by
  have h : s.Epic := .of_seq (f := i) (by rw [eq]; exact (Mor.IsIso.aid X).epic)
  have k : (s ≫ₐ i).Idem := by
    rw [Mor.Idem, Mor.seq_assoc, ← Mor.seq_assoc i, eq, Mor.aid_seq]
  rw [← h.range_seq i]
  exact ⟨_, k.isCompl⟩

private theorem splits (s : Stocks R) {B : R.Bundle} (h : R.nGenT.Covered B.gen) (t : ℝ) :
    ∀ᶠ W in batteryFilter (len R.N), ∃ Z, IsCompl ((B.tensor (R.ofN W)).hn.ge t) Z := by
  apply (s.compress.mono h (B.hn.ge t).incl_monic).mono
  rintro W ⟨f,hf⟩
  rw [B.hn_tensor, Bundle.hn_eq_zero.mpr (R.neutral_ofN W), Score.tensor, IndepPair.tensor_zero]
  exact compl_of_split hf

private theorem splits_iso (A B : R.Bundle) (e : IsoA A.obj B.obj) (t : ℝ)
    (h : ∃ Z, IsCompl (A.hn.ge t) Z) : ∃ Z, IsCompl (B.hn.ge t) Z := by
  obtain ⟨Z,hZ⟩ := h
  rw [← A.map_hn_iso B e]
  exact ⟨_, hZ.map (A.map_isIso B e.hom_isIso).iso.sub⟩


/-- A neutral amplification whose slope cuts admit a complement chain. -/
theorem split (s : Stocks R) {A : R.Bundle} (h : Accessible A) (c : ℝ) :
    ∃ Z : R.Bundle, Z.Neutral ∧ Z.rank = 1 ∧
      ∃ G : Score (A.tensor Z).Cut,
        ∀ t, IsCompl (((A.tensor Z).hn.addConst (-c)).ge (-t)) (G.gt t) := by
  obtain ⟨M,N,m,h1,n,X,i,p,hi,hp⟩ := h
  have h : R.nGenT.Covered (A.tensor M).gen := ⟨n.inN,X,i,p,hi,hp⟩
  have := s.compress.neBot
  have := s.countable
  obtain ⟨W,w,k⟩ := ((batteryFilter.mass _).and
      (eventually_countable_forall.mpr fun q : ℚ => splits s h (-q - -c))).exists
  refine ⟨M.tensor (R.ofN W),m.tensor (R.neutral_ofN W),?_,Score.exists_mirror _ (fun q => ?_)⟩
  · calc
      _ = M.rank * len R.N W := R.rank_tensor ..
      _ = 1 := by rw [h1,w,one_mul]
  · rw [Score.ge_addConst]
    exact splits_iso _ _ (tAssoc ..) _ (k q)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
