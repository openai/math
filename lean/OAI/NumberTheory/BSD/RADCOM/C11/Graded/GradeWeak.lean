module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Degree
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Host
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.DegreeBasic

/-!
# Weakness of graded degrees
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length] {γ : Type} [Finite γ]

namespace Sheet.Fil

theorem continuous_pull (f : C.Fil γ) (i) : Continuous (f.pull i) :=
  (f.cell i).continuous_pull.comp (f.stack.pr i).continuous_map

end Sheet.Fil

namespace Deg

variable {d : Deg C.Cut ℝ} {f : C.Fil γ}

theorem Weak.gradeFil (hd : d.Weak) (hf : d.Filters f) (s : γ → ℝ) :
    (d.gradeFil f s).Weak where
  toLaw := hd.toLaw.gradeFil hf s
  usc := by
    let := Fintype.ofFinite γ
    rw [show (d.gradeFil f s).deg = _ from funext (gradeFil_deg d f s)]
    apply upperSemicontinuousOn_sum
    intro i _
    simp only [sub_eq_add_neg]
    refine UpperSemicontinuousOn.add (UpperSemicontinuousOn.add ?_ ?_) ?_
    · exact hd.usc.comp (f.continuous_pull i).continuousOn fun _ hx => hx.2 i
    · exact continuous_const.continuousOn.upperSemicontinuousOn
    · exact (((continuous_len.comp (f.continuous_pull i)).add continuous_const).smul
        continuous_const).continuousOn.upperSemicontinuousOn
  bdd := by
    let := Fintype.ofFinite γ
    obtain ⟨c,hc⟩ := hd.bdd
    refine ⟨∑ i, (c - d.deg (f.lo i) + (len (f.hi i) - len (f.lo i)) * |s i|), ?_⟩
    intro X hx
    rw [gradeFil_deg]
    refine Finset.sum_le_sum fun i _ => add_le_add
      (sub_le_sub_right ?_ _) ?_
    · exact hc (hx.2 i)
    · rw [smul_eq_mul, mul_comm, mul_comm _ |s i|]
      exact mul_le_mul (le_abs_self _) (sub_le_sub_right (len_mono (f.pull_le_hi i X)) _)
        (sub_nonneg.mpr (len_mono (f.lo_le_pull i X))) (abs_nonneg _)
  host := ⟨_, fun _ => gradeFil_host⟩

end Deg
end OAI.NumberTheory.BSD.RADCOM
