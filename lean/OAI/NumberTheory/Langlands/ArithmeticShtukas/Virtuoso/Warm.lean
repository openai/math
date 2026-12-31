module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maestro
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Heat
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Heating the guitar pod from Refrain
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open CategoryTheory.Langlands

open scoped Ac
open Rack Jensen

private theorem shift {B A C : Ac} [Abel C] {X Y : B} (G : AF B A) (E : AF A C)
    (u : Mor (G X) (G Y)) :
    (E.map (G.bipIso X Y).inv).pull ((G.seq E).graphSb (E.map u)) =
      flag E u := by
  refine Sb.ext fun x => ?_
  rw [Mor.mem_pull, AF.mem_graphSb, flag, AF.mem_graphSb]
  have a :
      ((G.seq E).map (bip.fst (X := X) (Y := Y))) ((E.map (G.bipIso X Y).inv) x) =
        (E.map bip.fst) x := by
    rw [← Mor.seq_apply]
    change (_ ≫ₐ E.map (G.map bip.fst)) x = _
    rw [← E.map_seq, G.bipIso_inv_fst]
  have b :
      ((G.seq E).map (bip.snd (X := X) (Y := Y))) ((E.map (G.bipIso X Y).inv) x) =
        (E.map bip.snd) x := by
    rw [← Mor.seq_apply]
    change (_ ≫ₐ E.map (G.map bip.snd)) x = _
    rw [← E.map_seq, G.bipIso_inv_snd]
  rw [a, b]

open FundamentalCurve Cyc

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
  {d : Donor T.K} {n : ℕ} {X Y : B.R.N}

local notation "S" => T.atLevel d.joined
local notation "H" => T.atLevel (d.rung n)
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {A : Cloud} {G : TFun B.R.N A.N} {F : TFun A.N (FB C)}
  {f : Cantata d (G.seq F)} {k : Cantata.Fingered f}

local notation "P" => Pod.Gens.pod (Cantata.guitar f k)

variable [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}] [NatTransferWorks.{0,0}]
variable {g : Gens (FB.system C) (K d.p)}

private theorem lit (hr : f.Refrain (punct d.p) g) {t : ℝ}
    (l : Lamp (punct d.p) g t) : Lit l F (f.guitar k) := by
  intro n X Y u
  cases u with
  | @mk X Y x _ u hu =>
    refine ⟨u, ?_, fun _ => rfl⟩
    apply glow_of_signed (i := .neg)
    have m := hr le_rfl l.opens l.height x
    refine ((m.signed _).pull (F.map (G.bipIso X Y).inv)).congr l.opens fun z hz => ?_
    have e := hu (Pt.at z) t
    rw [Pt.val_at (pt_mem_punct.mp hz)] at e
    rw [← e]
    exact shift G.toAF (F.toAF.seq (win t)) _

variable [A.Central] [Wires.ExtensionKit.{0,0}] (L : Low.Dock A F)
include L

theorem warm (hl : On (FB.system C) (punct d.p) g) (hr : f.Refrain (punct d.p) g) :
    (P).Warm := by
  have h {X Y} {m : Pt d.p → A.W.Mat X Y} (hm : (P).Poly m) (t : ℝ) :
      Continuous (fun z => A.W.crk t (m z)) ∧ Pt.wpsh (fun z => A.W.crk t (m z)) := by
    rcases le_or_gt t 0 with ht|ht
    · exact cold m ht
    · exact heat L ht (lit hr ⟨isOpen_punct _,hl,.const ht.le⟩) hm
  exact ⟨fun hm t => (h hm t).1, fun hm t => (h hm t).2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
