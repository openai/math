module

public import OAI.NumberTheory.Langlands.AssemblyDefs
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Descending pinned maps and assembly extensions along meter changes. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Descent

open LatticeModifications
open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {F : AF C D}
  {X Y V : C}

theorem pin (ff : F.Faithful) (fe : F.Exact)
    {p : Mor Y V} (hp : p.Monic) {a : Mor X V}
    (i : Mor (F X) (F Y)) (h : i ≫ₐ F.map p = F.map a) :
    ∃ f : Mor X Y, f ≫ₐ p = a ∧ F.map f = i := by
  have t : a.range ≤ p.range := by
    rw [← ff.sub_le_sub, fe.sub_range, fe.sub_range, ← h]
    exact Mor.range_seq_le ..
  refine ⟨_,hp.lift_seq a t,(fe.map_monic hp).cancel.mp ?_⟩
  rw [← AF.map_seq,hp.lift_seq,h]

theorem epi (ff : F.Faithful) (fe : F.Exact)
    {b : Mor V X} (hb : b.Epic) {a : Mor V Y}
    (j : Mor (F X) (F Y)) (h : F.map b ≫ₐ j = F.map a) :
    ∃ f : Mor X Y, b ≫ₐ f = a ∧ F.map f = j := by
  have t : b.ker ≤ a.ker := by
    rw [← ff.sub_le_sub, fe.sub_ker, fe.sub_ker, ← h]
    exact Mor.ker_le_seq ..
  refine ⟨_,hb.seq_desc a t,(fe.map_epic hb).cancel.mp ?_⟩
  rw [← AF.map_seq,hb.seq_desc,h]

variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M} {K : M → Sb V}

theorem contrib (ff : F.Faithful) (fe : F.Exact)
    {a : M → Mor V Y}
    (h : Contrib Ω (fun m => F.sub (K m)) (fun m => F.map (a m))) :
    Contrib Ω K a := by
  refine ⟨⟨ff ?_,?_⟩,fun m => ff (h.supp m),?_⟩
  · rw [AF.map_zero]; exact h.add.bot
  · intro x y d
    apply ff
    rw [F.map_add]
    exact h.add.add d
  · intro m
    rw [← ff.sub_le_sub,fe.sub_ker]
    exact h.kill m

theorem cash [Measured C] [LengthComplete C] [Measured D]
    {r} (ff : F.Faithful) (fs : F.Scales r)
    {b : M → Mor V X} {μ} (e : Assembly Ω K μ b)
    {a : M → Mor V Y}
    (j : Mor (F X) (F Y)) (h : ∀ m, F.map (b m) ≫ₐ j = F.map (a m)) :
    ∃ f : Mor X Y, (∀ m, b m ≫ₐ f = a m) ∧ F.map f = j := by
  have high := Pair.scale_assembly e fs
  have low : Contrib Ω K a := by
    apply contrib ff fs.exact
    rw [← (funext h : (fun m => F.map (b m) ≫ₐ j) = _)]
    exact high.seq j
  refine ⟨_,e.extend low,high.ext ?_⟩
  intro m
  rw [← AF.map_seq,e.extend low,h]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Descent
