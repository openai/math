module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Batch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Functors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ArchBatch

/-!
# Batch sums at soft precision
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Log

namespace BSD.P3.Vol

variable {I : Type*} {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {W : C}
  {m n : (Σ i, β i) → Shape}
  {F : PMMF W m n}
  {u neg pos a b w : I → ℝ}

local notation "R" => (fun _ : I => End (Formal.of W))

lemma PMMWeight.diag
    (hf : PMMWeight (spread β u) (spread β a) (spread β b) (spread β w) F) :
    PMMWeight u a b w (F.diag R) := by
  obtain ⟨P,hP⟩ := hf
  refine ⟨P, ?_⟩
  rintro ⟨⟨i,⟨j,x⟩,⟨k,y⟩⟩,p,hp⟩ h hh
  dsimp only
  rcases eq_or_ne j k with rfl | hne
  · rw [MF.diag_eq]
    exact hP ⟨⟨⟨i,j⟩,x,y⟩,p,hp⟩ h hh
  · rw [MF.diag_ne _ _ _ _ _ hne]
    change ocost (moment (0 : Series W W) p) _ ≤ _
    simp

namespace PMBase

lemma Envelope.diag
    (hf : Envelope (spread β u) (spread β neg) (spread β pos) (spread β w) F) :
    Envelope u neg pos w (F.diag R) := by
  obtain ⟨B,hB,hf⟩ := hf
  exact ⟨B, hB, PMMWeight.diag hf⟩

variable (A : PMBase W I)

lemma good_diag (hcard : Moderate A.u (fun i => Fintype.card (β i)))
    (hf : (A.pull Sigma.fst).Good F) : A.Good (F.diag R) := by
  refine ⟨ScaledMSize.batch' hf.row hcard, ScaledMSize.batch' hf.col hcard,
    ?_, Envelope.diag hf.wt⟩
  rintro i ⟨j,x⟩ ⟨k,y⟩
  rcases eq_or_ne j k with rfl | hne
  · rw [MF.diag_eq]
    exact hf.mem ⟨i,j⟩ x y
  · rw [MF.diag_ne _ _ _ _ _ hne]
    exact zero_mem _

lemma small_diag (hcard : Moderate A.u (fun i => Fintype.card (β i)))
    (hf : (A.pull Sigma.fst).Small F) : A.Small (F.diag R) := by
  obtain ⟨c,hc,h⟩ := hf.wt
  exact ⟨A.good_diag hcard hf.good, c, hc, Envelope.diag h⟩

variable [CostLinear ℝ C]

/-- Batch sums over fibres of moderate cardinality. For adjunction APIs
import also `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Batch.BatchAdjunction`. -/
lemma batch (β : I → Type) [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (hcard : Moderate A.u (fun i => Fintype.card (β i))) :
    Batch β A.ctrl (A.pull Sigma.fst).ctrl where
  reindex := A.rePull Sigma.fst
  good := A.good_diag hcard
  small := A.small_diag hcard

end PMBase
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
