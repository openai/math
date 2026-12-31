module

public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.DensityExtension
public import OAI.NumberTheory.Langlands.OfCategoryRank
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D E : Ac} [Abel D] [Measured D] [Abel E] [Measured E]
  {i : AF C D} {F : AF D E} {r : ℝ}

/-- Test length scaling on predicates on wires that are subquotient-dense. -/
theorem SubquotDense.scales (hi : i.SubquotDense) (hf : F.Exact) (hr : 0 ≤ r)
    (h : ∀ {X} (p : Sb (i X)), (len E).sb (F.sub p) = r * (len D).sb p) :
    F.Scales r := by
  refine ⟨hf, fun Y => ?_, hr⟩
  obtain ⟨X, Z, a, b, ha, hb⟩ := hi Y
  have eq {W} (c : Mor W (i X)) (hc : c.Monic) : len E (F W) = r * len D W := by
    rw [← (len E).rk_monic (hf.map_monic hc), Length.rk, ← hf.sub_range, h]
    exact congrArg (r * ·) ((len D).rk_monic hc)
  have e : ShortExactA b.ker.incl b := ⟨b.ker.incl_monic, b.exact_ker, hb⟩
  have v := (len E).add (hf e)
  rw [eq a ha, eq _ (b.ker.incl_monic.seq ha), (len D).add e, mul_add] at v
  exact (add_left_cancel v).symm

end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.AF.SubquotDense

universe u

theorem exists_scaling_extension [HasDenseExtensions.{u}]
    {C D E : Ac.{u}} [Abel D] [Measured D] [Abel E] [Measured E]
    {i : AF C D} {j : AF C E} (hi : i.SubquotDense)
    (e : i.rankPP.Hom j.rankPP) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ ⦃X⦄ (p : i.rankPP.pred X),
      j.rankPP.len (e p) = r * i.rankPP.len p) :
    ∃ (f : AF D E) (d : AI (i.seq f) j), f.Scales r ∧
      ∀ X (p : Sb (i X)), (d.app X).hom.push (f.sub p) = e (X := X) p := by
  obtain ⟨f,hf,d,hd⟩ := hi.exists_extension (G := j) e
  refine ⟨f,d,hi.scales hf hr ?_,@hd⟩
  intro X p
  rw [← (len E).sb_push_monic (d.app X).hom_monic, hd]
  exact h (X := X) p

end OAI.NumberTheory.Langlands.AF.SubquotDense
