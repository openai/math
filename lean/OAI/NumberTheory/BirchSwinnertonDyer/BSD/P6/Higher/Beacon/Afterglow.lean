module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Beacon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Reg
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ChipAligned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Span.Span
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Signed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Hub

/-!
# Columns from all regulator classes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module Common Esis Ell Extension P4
open Nat (Primes)
open scoped _root_.Topology _root_.Matrix

namespace Beacon
open RegImage

abbrev Entry (E : EC ℚ) (n : ℕ) :=
  (E.qp.cordOne.twist (n+1 : ℕ)).Chip

/-- A column from a regulator class satisfying the finite local conditions.
In twists n ≥ 2 only membership is needed; see `admissible_high`. -/
def Admissible {E : EC ℚ} {n : ℕ} (C : Entry E n) : Prop :=
  C.cls ∈ reg E (n+1) ∧ ((E.coordinates n).mark C.col).BK

variable {E : EC ℚ} {n : ℕ} (b : Beacon E n)

theorem backed_of_reg (hn : 0 < n)
    (C : Entry E n) (hc : C.cls ∈ reg E (n+1)) :
    ((E.coordinates n).mark C.col).Backed :=
  backed_aligned hn hc ((E.coordinates n).aligned_mark C)

theorem admissible_high (hn : 2 ≤ n)
    (C : Entry E n) (hc : C.cls ∈ reg E (n+1)) :
    Admissible C :=
  ⟨hc, (SampleSeed.ell E).bk n hn (backed_of_reg (by omega) C hc)⟩

theorem admissible_chip : Admissible b.L.chip :=
  ⟨backlot_le_reg E (n+1) (by have := b.pos; omega) b.source, b.bk⟩

/-- Every such column is a rational combination of our column and split axis. -/
theorem proportional (C : Entry E n) (hc : Admissible C) :
    ∃ a c : ℚ, C.col.arch = a • b.column + c • emb ℂ b.v := by
  obtain ⟨a, w, hw, he⟩ := Span.proportional b.pos b.backed b.bk b.nonreal
    (backed_of_reg b.pos C hc.1) hc.2
  obtain ⟨c, hc⟩ := b.vane.ker.mp ((b.vane.fixed_shift _).mp hw)
  refine ⟨a, c, ?_⟩
  apply (E.coordinates n).send ℂ |>.injective
  rw [← Cord.Coordinates.mark_arch, map_add, map_rat_smul, map_rat_smul,
    ← b.arch_eq, he, Symbol.arch_add, Symbol.arch_smul]
  erw [b.send_axis ℂ]
  congr 1
  funext i
  simp [Symbol.loop, hc, Rat.smul_def]

/-- Thus one's field contains all such columns. -/
theorem captures (d : Polar E n) (K : IntermediateField ℚ ℂ)
    (hK : ∀ z, (kernel E (n+1)).Period z → z ∈ K) :
    (∀ i, d.d.repr b.column i ∈ K) ↔
      (∀ C : Entry E n, Admissible C → ∀ i, d.d.repr C.col.arch i ∈ K) := by
  constructor
  · intro h C hc i
    have hd (i) : Over K (d.d i) :=
      fun r => hK _ ⟨r, d.d i, d.hd i, rfl⟩
    obtain ⟨a, c, hac⟩ := b.proportional C hc
    rw [hac, map_add, map_rat_smul, map_rat_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply]
    exact K.add_mem (K.smul_mem (h i)) (K.smul_mem ((over_emb K b.v).repr d.d hd i))
  · intro h i
    rw [b.column_eq]
    exact h _ b.admissible_chip i

end Beacon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
