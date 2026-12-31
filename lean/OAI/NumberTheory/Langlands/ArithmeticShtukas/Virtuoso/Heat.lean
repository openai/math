module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Line
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Shine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod.Gens.Syntax
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chart
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.OpenWhisk
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Heating up a pod from glowing primitives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open CategoryTheory.Langlands

open scoped Ac
open Cyc Rack Jensen

variable {p : ℕ} [Fact p.Prime] {A : Cloud} {X Y E : A.N}

theorem cold (m : Pt p → A.W.Mat X Y) {t : ℝ} (ht : t ≤ 0) :
    Continuous (fun z => A.W.crk t (m z)) ∧ Pt.wpsh (fun z => A.W.crk t (m z)) := by
  have e (z) : A.W.crk t (m z) = 0 := by
    refine le_antisymm (((len A.C).rk_le_src _).trans ?_) (A.W.crk_nonneg ..)
    rw [A.W.len_eval, max_eq_right ht, zero_mul]
  simp only [e]
  exact ⟨continuous_const, BLine.wpshOn_const 0⟩

private theorem open_crk (e : IsoA (A.W.wire (tUnit A.N)) (A.W.wire E))
    (m : A.W.Mat X Y) (t : ℝ) :
    A.W.crk t (A.R.active.openR e m) = A.W.crk t m := by
  rw [Active.openR, Wires.crk, A.W.coeff_seq, A.W.coeff_seq]
  rw [(len A.C).rk_epic_seq, (len A.C).rk_seq_monic]
  · rfl
  · exact ((A.W.win t).iso (A.R.active.addIso e Y)).hom_monic
  · exact ((A.W.win t).iso (A.R.active.addIso e X).symm).hom_epic

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  [NatTransferWorks.{0,0}]
  {F : TFun A.N (FB C)}
variable [Subsingleton (Eval C)] [A.Central] [Wires.ExtensionKit.{0,0}]
  (L : Low.Dock A F)

variable {G : Pod.Gens A (chart p)} {n : ℕ} {t : ℝ} {g : Gens (FB.system C) (K p)}
  {l : Lamp (punct p) g t}

def Lit (l : Lamp (punct p) g t) (F : TFun A.N (FB C)) (G : Pod.Gens A (chart p)) : Prop :=
  ∀ {n X Y} (u : G.Prim n X Y),
    ∃ f : Pt p → Mor X Y, Glow l F.toAF (f ∘ Pt.at) ∧ ∀ z, G.eval u z = A.W.wire.map (f z)

include L

private theorem lift (ht : 0 < t) (lit : Lit l F G)
    (a : G.Expr n X Y) {r} (ha : a.Uses r)
    {e : IsoA (A.W.wire (tUnit A.N)) (A.W.wire E)} (he : A.R.stored.Liberates r e) :
    ∃ f : Pt p → Mor (X ⊗ₒ E) (Y ⊗ₒ E), Glow l F.toAF (f ∘ Pt.at) ∧
      ∀ z, A.R.active.openR e (a.eval z) = A.W.wire.map (f z) := by
  induction a <;> rw [Pod.Gens.Expr.Uses] at ha
  case prim u =>
    obtain ⟨f,h,p⟩ := lit u
    refine ⟨fun z => f z ▷ₐ E, h.wr ht E, fun z => ?_⟩
    rw [Pod.Gens.Expr.eval, p, Active.openR_passive]
  case const a =>
    obtain ⟨u,p⟩ := L.maximal _ (he ha)
    exact ⟨fun _ => u, Glow.const _ _ u, fun z => by rw [Pod.Gens.Expr.eval,p]⟩
  case add i j =>
    obtain ⟨f,h,p⟩ := i ha.1
    obtain ⟨g,k,q⟩ := j ha.2
    exact ⟨fun z => f z + g z, h.add k, fun z => by
      rw [Pod.Gens.Expr.eval, Active.openR_add, p, q, AF.map_add]⟩
  case seq i j =>
    obtain ⟨f,h,p⟩ := i ha.1
    obtain ⟨g,k,q⟩ := j ha.2
    exact ⟨fun z => f z ≫ₐ g z, h.seq k, fun z => by
      rw [Pod.Gens.Expr.eval, Active.openR_seq, p, q, AF.map_seq]⟩
  case wr Z i =>
    obtain ⟨f,h,p⟩ := i ha
    refine ⟨fun z => (seat E Z _).hom ≫ₐ f z ▷ₐ Z ≫ₐ (seat E Z _).inv, ?_, fun z => ?_⟩
    · exact (Glow.const _ _ _).seq ((h.wr ht Z).post _)
    · rw [Pod.Gens.Expr.eval, opened_wr_passive _ _ _ (p z)]

theorem heat (ht : 0 < t) (lit : Lit l F G)
    {m : Pt p → A.W.Mat X Y} (hm : G.pod.Poly m) :
    Continuous (fun z => A.W.crk t (m z)) ∧ Pt.wpsh (fun z => A.W.crk t (m z)) := by
  obtain ⟨n,a,rfl⟩ := hm
  obtain ⟨r,hr,ha⟩ := a.tiny
  obtain ⟨E,hE,s,hs⟩ := A.handles r hr
  obtain ⟨i⟩ := A.W.iso_of_rank_eq (A.R.rank_unit.trans hE.symm)
  obtain ⟨e,-,he⟩ := hs.liberate i hr A.S.bank_top
  obtain ⟨f,h,pf⟩ := lift L ht lit a ha he
  have eq : (fun z => A.W.crk t (a.eval z)) =
      (fun z => (len C).rk ((win t).map (F.map (f z)))) := by
    funext z
    rw [← open_crk e, pf, crk_passive L ht]
  rw [eq]
  obtain ⟨w,c⟩ := h.length
  refine ⟨continuous_iff_continuousAt.mpr fun z => ?_, w⟩
  simpa only [Function.comp_def, Pt.at_val] using!
    ((c _ (pt_mem_punct.mpr z.property)).comp continuous_subtype_val.continuousAt)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
