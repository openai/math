module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Flag
public import OAI.NumberTheory.Langlands.Jensen.MarkWindow
import OAI.NumberTheory.Langlands.AF.AFProdSb

/-!
# Marked graphs in a Jensen lamp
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

/-- An open with a family of Jensen joint laws, tested at a fixed nonnegative duration. -/
structure Lamp (U : Set (BLine K)) (G : Gens (FB.system C) K) (t : ℝ) : Prop where
  opens : IsOpen U
  on_ : On (FB.system C) U G
  height : Height U (fun _ => t)

local notation "ev" F:max => AF.seq F (win t)
local notation "mark" => MarkW U G (d := fun _ => t)
local notation "signed" => SignedW U G (d := fun _ => t)

variable (L : Lamp U G t)

def Glow (_ : Lamp U G t) (F : AF N (FB C)) (f : K → Mor X Y) : Prop :=
  mark (fun z => flag (ev F) (f z))

theorem Glow.const (F : AF N (FB C)) (f : Mor X Y) :
    Glow L F (fun _ => f) := MarkW.const _

variable {L} {F : AF N (FB C)} {f : K → Mor X Y}

theorem Glow.mark' (h : Glow L F f) : mark (fun z => flag (ev F) (f z)) := h

variable [NatTransferWorks.{0,0}]

theorem glow_of_signed {i} (h : signed i (fun z => flag (ev F) (f z))) :
    Glow L F f := by
  apply h.mark L.opens L.height
  have e (z) : rk (flag (ev F) (f z)) = len C (win t (F X)) :=
    (ev F).len_graphSb (len C) _
  simp only [e]
  exact harmOn_const _

variable [Subsingleton (Eval C)]

open bip

theorem Glow.both {g : K → Mor R Z} (hf : Glow L F f) (i : Mor (bip X Y) R)
    (hg : Glow L F g) : Glow L F (fun z => duo (f z) i (g z)) := by
  apply glow_of_signed (i := .neg)
  simp only [flag_duo]
  exact ((hf.mark'.signed _).pull (F.map _)).inf ((hg.mark'.signed _).pull (F.map _))
    L.opens L.height

variable [IsAlgClosed K]

theorem Glow.post (hf : Glow L F f) (g : Mor Y Z) :
    Glow L F (fun z => f z ≫ₐ g) := by
  apply glow_of_signed (i := .pos)
  simp only [← flag_post]
  exact (hf.mark'.signed _).push (F.map _) L.opens L.height

theorem Glow.seq {g : K → Mor Y Z} (hf : Glow L F f) (hg : Glow L F g) :
    Glow L F (fun z => f z ≫ₐ g z) := by
  simpa only [duo, note, lift_snd, ← Mor.seq_assoc] using (hf.both snd hg).post snd

theorem Glow.add {g : K → Mor X Y} (hf : Glow L F f) (hg : Glow L F g) :
    Glow L F (fun z => f z + g z) := by
  convert (hf.both fst hg).post (fst + snd) using 2
  rw [duo, note, Mor.seq_add, lift_fst, lift_snd, ← Mor.seq_assoc, lift_fst, Mor.aid_seq]

omit [NatTransferWorks] in
theorem Glow.range (hf : Glow L F f) :
    signed .pos (fun z => ((ev F).map (f z)).range) := by
  refine ((hf.mark'.signed _).push (F.map snd) L.opens L.height).congr L.opens fun z _ => ?_
  change ((ev F).map snd).push _ = _
  rw [flag_push, note, lift_snd]

theorem Glow.length [CompleteSpace K] (hf : Glow L F f) :
    WPSHOn U (fun z => (len C).rk ((ev F).map (f z))) ∧
      ∀ z, pt z ∈ U → ContinuousAt (fun w => (len C).rk ((ev F).map (f w))) z :=
  ⟨hf.range.rank L.opens L.on_ L.height,
    fun _ hz => hf.range.cont_rank L.opens L.height hz⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
