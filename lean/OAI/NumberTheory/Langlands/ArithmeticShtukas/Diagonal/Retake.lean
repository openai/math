module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Gleam
public import OAI.NumberTheory.Langlands.ThroughBlend
import OAI.NumberTheory.Langlands.UFrame.Reindex.Brook
import OAI.NumberTheory.Langlands.UFrame.BlendWindow
import OAI.NumberTheory.Langlands.FunctorExt

/-!
# Retiming readings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K}
  [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
  {s : Stage σ S} {G H : Stock K S}
  {I : Type} {U : UFrame I}

namespace Light

variable {J : Type} {V : UFrame J}

/-- Retiming along an index map. -/
abbrev pull (b : Light s G U) (f : J → I) (hf : Tendsto f V.f U.f) : Light s G V :=
  ⟨b.here ∘ f, b.tends.comp hf, b.ray ∘ f⟩

variable [Blend]

omit [Wires.ExtensionKit] in
/-- Expanding and then retiming agrees with expansion at retimed indices. -/
lemma send_seq (b : Light s G U) (z : V.Reindex U) :
    b.send.seq (z.brook b.air).F = (b.pull z z.tendsto).send := by
  refine TFun.hext (fun _ => rfl) (fun _ => .rfl)
    (fun X Y => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_))
  · exact Mor.aid_seq ((b.pull z z.tendsto).send.mul X Y).hom
  · exact Mor.aid_seq (b.pull z z.tendsto).send.unit.hom

end Light

omit [Serre.Available] [Brew] [Wires.ExtensionKit] in
private lemma over {A B : Cloud} {F : TFun A.N B.N} (e : A.Emb B) (h : e.F = F) :
    ∃ f : A.EmbOver B F, f.emb = e := by
  cases h
  exact ⟨e.over,rfl⟩

omit [Serre.Available] [Brew] in
private lemma sub_congr {A B : Cloud} {e f : A.Emb B} (h : e = f)
    {d} {X} (p : Sb (A.W.eval d X)) :
    HEq (e.sub p) (f.sub p) := by cases h; rfl

namespace Sky

variable [Blend] {g : Sky s G H}

theorem Read.pull {b : Light s G U} {e : b.Emb} (h : g.Read b e)
    {J : Type} {V : UFrame J} (f : J → I) (hf : Tendsto f V.f U.f) :
    ∃ e', g.Read (b.pull f hf) e' := by
  let z : V.Reindex U := ⟨f,hf⟩
  obtain ⟨e',he⟩ := over (e.emb.seq (z.brook b.air)) (b.send_seq z)
  refine ⟨e',?_,?_,?_,?_⟩
  · intro m
    erw [he]
    exact (h.move m).seq (z.brook_move ..)
  · intro a
    erw [he]
    exact z.carry_brook b.air (h.carries a)
  · intro d X p
    have w := eq_of_heq (sub_congr he (g.w.cut d p))
    refine w.trans ?_
    rw [Cloud.Emb.seq_sub,h.cut]
    exact z.brook_bsub b.air d (b.send (s.root X)) (fun i => (b.ray i).live d p)
  · intro d X x c hc
    have w := eq_of_heq (sub_congr he x)
    refine w.trans ?_
    rw [Cloud.Emb.seq_sub,h.read hc]
    exact z.brook_bsub b.air d (b.send X) (b.page d X c)

end Sky

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
