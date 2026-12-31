module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Glow
public import OAI.NumberTheory.Langlands.Low.Gear
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Glow with spectator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open CategoryTheory.Langlands

open scoped Ac
open Rack Jensen BLine

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {U : Set (BLine K)} {G : Gens (FB.system C) K} {t : ℝ}
  {N : Ac.{0}} {X Y Z R : N}

variable [Tensor N] [Subsingleton (Eval C)] {F : TFun N (FB C)} {L : Lamp U G t}

local notation "E" => AF.seq F.toAF (win t)

open bip

omit [LMS.CompletionTheory] in
private theorem window (ht : 0 < t) (f : Mor X Y) (Z : N) :
    flag E (f ▷ₐ Z) =
      ((E).map (lift (fst ▷ₐ Z) (snd ▷ₐ Z))).push
        ((Low.port F ht).cyl Z (flag E f)) := by
  have r : (Low.port F ht).cyl Z (flag E f) =
      ((E).map (note f ▷ₐ Z)).range := by
    rw [flag_eq, ← Mor.push_top, ← Mor.push_top]
    have a := (Low.port F ht).sys.ten.cyl_map Z (note f) ⊤
    rw [TensorPP.cyl_top] at a
    exact a
  rw [r, flag_eq, ← Mor.range_seq, ← (E).map_seq, seq_lift,
    ← wr_seq, ← wr_seq, note, note, lift_fst, lift_snd]
  simp

theorem Glow.wr [NatTransferWorks.{0,0}] [IsAlgClosed K] (ht : 0 < t)
    {f : K → Mor X Y} (hf : Glow L F.toAF f) (Z : N) :
    Glow L F.toAF (fun z => f z ▷ₐ Z) := by
  apply glow_of_signed (i := .pos)
  simp only [window ht, Low.port_cyl]
  have m := hf.mark'.tensor_top (F Z) L.opens L.height
  exact ((m.signed _).push _ L.opens L.height).push (F.map _) L.opens L.height

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
