module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-! Surjectivity gap, tested annually. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash

open scoped Ac
open LatticeModifications Bench Filter

section

variable {C : Ac} [Abel C] [Measured C] {X Y A B : C}

/-- Surjectivity gap of an arrow. -/
def gap (f : Mor X Y) : ℝ := len C Y - (len C).rk f

lemma iso {f : Mor X X} (h : gap f ≤ 0) : f.IsIso := by
  have p := ((len C).rk_le_tgt f).antisymm (sub_nonpos.mp h)
  exact (len_faithful C).isIso_iff.mpr ⟨p,p⟩

lemma gap_iso {f : Mor X Y} (h : f.IsIso) : gap f = 0 := by
  rw [gap, (len C).rk_epic h.epic, sub_self]

lemma gap_eq (i : IsoA X A) (j : IsoA Y B)
    {f : Mor X Y} {g : Mor A B} (e : f ≫ₐ j.hom = i.hom ≫ₐ g) :
    gap f = gap g := by
  rw [gap, gap, (len C).iso j, ← (len C).rk_seq_monic f j.hom_monic,
    e, (len C).rk_epic_seq i.hom_epic]

end

variable {I : Type} {U : UFrame I} {B : I → Bench} (s : Setting U B)
  {x y : thread U B}
open scoped Topology

lemma gap_arr [Serre.Available.{0}] (f : Thread.Arr x y) :
    Tendsto (fun i => gap ((s.eye i).map (f i))) U.f (𝓝 (gap (s.arr f))) :=
  (U.ranked_transfers _ (s.see y)).sub
    ((U.ranked_transfers _).rk (s.see x) (s.see y) _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash
