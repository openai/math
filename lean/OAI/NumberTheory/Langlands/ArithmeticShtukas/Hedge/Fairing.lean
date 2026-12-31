module

public import OAI.NumberTheory.Langlands.WireSys.Over
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
# Reversing all predicates of a wire system

Given an embedding `S.op.Emb (T.pull F)` surjective on predicates,
the pointwise translation of cuts gives a bijection (the embedding is
more than that: it ensures all the operations are respected and the
metric preserved). If it respects and reflects a subsystem, it's
again such a correspondence upon restriction.

Use with an equivalence F for actual equivalence of categories;
see separately `compare_models`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open scoped Ac
open WireSys

variable {C D : Ac.{0}} [Tensor C] [Tensor D]

structure Fairing (S : WireSys C) (T : WireSys D) (F : TFun C.op D) where
  map : S.op.Emb (T.pull F)
  surj : map.Surjective

namespace Fairing

variable {S : WireSys C} {T : WireSys D} {F : TFun C.op D} (f : Fairing S T F) {X : C}

/-- Translation (antitone). -/
def send (x : S.pred X) : T.pred (F X.op) := f.map.asOver (S.toOp _ x)

theorem onto : Function.Surjective (f.send (X := X)) :=
  fun y => f.surj (X := X.op) y

theorem dist_send (x y : S.pred X) : dist (f.send x) (f.send y) = dist x y :=
  (f.map.asOver.dist_app (S.toOp _ x) (S.toOp _ y)).trans (S.dist_toOp ..)

theorem inj : Function.Injective (f.send (X := X)) :=
  fun _ _ e => dist_eq_zero.mp ((f.dist_send ..).symm.trans (dist_eq_zero.mpr e))

def respects (s : S.Sub) (t : T.Sub) : Prop :=
  ∀ {X} (x : S.pred X), t.mem (f.send x) ↔ s.mem x

variable {s : S.Sub} {t : T.Sub} (h : f.respects s t)

include h

theorem range_le :
    (f.map.comp s.incl.op).range ≤ (t.incl.pull F).range := by
  refine Emb.range_le_iff.mpr fun {X} x => ⟨⟨_,?_⟩,rfl⟩
  exact (h (s.incl (X := X.unop) x)).mpr (s.incl_mem x)

/-- Restriction to corresponding subsystems. -/
def restrict : Fairing s.sys t.sys F where
  map := (f.map.comp s.incl.op).liftThrough (t.incl.pull F) (f.range_le h)
  surj := by
    intro X y
    obtain ⟨x,hx⟩ := f.onto (X := X.unop) (t.incl y)
    have hm : s.mem x := (h x).mp (hx.symm ▸ t.incl_mem y)
    refine ⟨⟨x,hm⟩,(t.incl.pull F).injective ?_⟩
    erw [Emb.app_liftThrough]; exact hx

theorem incl_send (x : s.sys.pred X) :
    t.incl ((f.restrict h).send x) = f.send (s.incl x) :=
  Emb.app_liftThrough _ _ (f.range_le h) (s.sys.toOp _ x)

end Fairing

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
