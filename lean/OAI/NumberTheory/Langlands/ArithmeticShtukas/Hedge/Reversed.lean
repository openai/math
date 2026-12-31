module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Fairing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Shuttle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Opposite

/-!
# Reversal throughout the horizontal product family, including at a lock

`Shuttle.reversed`: choose matches provided by `Shuttle.Extends`. The
resulting correspondence is compatible with axes, moves (any
motions), reindexings and lock restriction. A pair of locks here
means the synchronization maps one kernel onto the other; in
application we'll just have identical groups and identical kernels.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open scoped Ac
open ArithmeticIntersections FundamentalCurve WireSys

variable {E B : Base} [E.R.NeutralTensor] [B.R.NeutralTensor]
  {T : Tower E} {U : Tower B} {F : TFun E.R.N.op B.R.N}
  {sync : T.Z → U.Z} {L : T.Lock} {M : U.Lock}
  {I J : Type} [Finite I] [Finite J] {X : E.R.N}

structure Synced (sync : T.Z → U.Z) (L : T.Lock) (M : U.Lock) : Prop where
  there : ∀ k ∈ L.H, ∃ l ∈ M.H, sync (1, k) = (1, l)
  back : ∀ l ∈ M.H, ∃ k ∈ L.H, sync (1, k) = (1, l)

structure Reversed (F : TFun E.R.N.op B.R.N) (sync : T.Z → U.Z) where
  unary : Fairing T.unary U.unary F
  shuttle : Shuttle sync unary.map
  prod (J : Type) [Finite J] : Fairing (T.prod J) (U.prod J) F
  matches_prod (J : Type) [Finite J] : Shuttle.Match sync unary.map (prod J).map

namespace Shuttle
variable {e : T.unary.op.Emb (U.unary.pull F)}

def reversed (h : Shuttle sync e) (extend : Extends sync e) : Reversed F sync where
  unary := ⟨e, h.surj⟩
  shuttle := h
  prod J _ := ⟨(extend J).exists.choose, (extend J).exists.choose_spec.surj⟩
  matches_prod J _ := (extend J).exists.choose_spec

theorem reversed_unary (h : Shuttle sync e) (extend : Extends sync e) :
    (h.reversed extend).unary.map = e := rfl
end Shuttle

namespace Reversed

variable (P : Reversed F sync)

theorem shift (z) (x : T.unary.pred X) :
    P.unary.send (T.D.action.act z x) = U.D.action.act (sync z) (P.unary.send x) :=
  P.shuttle.moves z (T.unary.toOp _ x)

theorem axis (j : J) (x : T.unary.pred X) :
    (P.prod J).send (T.axis j x) = U.axis j (P.unary.send x) :=
  (P.matches_prod J).axis j (T.unary.toOp _ x)

theorem act (z) (x : (T.prod J).pred X) :
    (P.prod J).send (T.act z x) = U.act (sync ∘ z) ((P.prod J).send x) :=
  (P.matches_prod J).moves z ((T.prod J).toOp _ x)

theorem reindex [T.ProductLaws] (f : I ↪ J) (x : (T.prod I).pred X) :
    (P.prod J).send (T.reindex f x) = U.reindex f ((P.prod I).send x) := by
  have sp : Spawns (fun i : I => T.axis i) :=
    spawns_of_attain (T.product.generated I)
  have eq : (P.prod J).map.comp (T.reindex f).op =
      ((U.reindex f).pull F).comp (P.prod I).map := by
    apply sp.op.ext
    intro i Y y
    obtain ⟨y, rfl⟩ := (T.unary.toOp Y.unop).surjective y
    change (P.prod J).send (T.reindex f (T.axis i y)) =
      U.reindex f ((P.prod I).send (T.axis i y))
    rw [T.reindex_axis, P.axis, P.axis, U.reindex_axis]
  exact congrArg (fun e => e ((T.prod I).toOp _ x)) eq

variable (h : Synced sync L M)
include h

theorem respects_unary : P.unary.respects L.unarySub M.unarySub := by
  intro Y y
  rw [M.mem_unarySub, L.mem_unarySub]
  constructor
  · intro a k hk
    obtain ⟨l, hl, e⟩ := h.there k hk
    apply P.unary.inj
    rw [P.shift, e, a l hl]
  · intro a l hl
    obtain ⟨k, hk, e⟩ := h.back l hl
    rw [← e, ← P.shift, a k hk]

theorem respects_prod : (P.prod J).respects (L.prodSub J) (M.prodSub J) := by
  intro Y y
  rw [M.mem_prodSub, L.mem_prodSub]
  constructor
  · intro a k hk
    choose l hl e using (fun j => h.there _ (hk j))
    have eq : sync ∘ (fun j => (1, k j)) = (fun j => (1, l j)) := funext e
    apply (P.prod J).inj
    rw [P.act, eq, a l hl]
  · intro a l hl
    choose k hk e using (fun j => h.back _ (hl j))
    have eq : sync ∘ (fun j => (1, k j)) = (fun j => (1, l j)) := funext e
    rw [← eq, ← P.act, a k hk]

def lockedUnary : Fairing L.unary M.unary F :=
  P.unary.restrict (P.respects_unary h)

def locked (J : Type) [Finite J] : Fairing (L.prod J) (M.prod J) F :=
  (P.prod J).restrict (P.respects_prod h)

theorem lockedUnary_incl (x : L.unary.pred X) :
    M.unarySub.incl ((P.lockedUnary h).send x) = P.unary.send (L.unarySub.incl x) :=
  P.unary.incl_send (P.respects_unary h) x

theorem locked_incl (x : (L.prod J).pred X) :
    (M.prodSub J).incl ((P.locked h J).send x) = (P.prod J).send ((L.prodSub J).incl x) :=
  (P.prod J).incl_send (P.respects_prod h) x

theorem lockedUnary_shift (z) (x : L.unary.pred X) :
    (P.lockedUnary h).send (L.shift z x) = M.shift (sync z) ((P.lockedUnary h).send x) := by
  apply M.unarySub.incl.injective
  rw [lockedUnary_incl, L.incl_shift, M.incl_shift, lockedUnary_incl, P.shift]

theorem locked_act (z) (x : (L.prod J).pred X) :
    (P.locked h J).send (L.act z x) = M.act (sync ∘ z) ((P.locked h J).send x) := by
  apply (M.prodSub J).incl.injective
  rw [locked_incl, L.incl_act, M.incl_act, locked_incl, P.act]

theorem locked_axis [T.ProductLaws] [U.ProductLaws] (j : J) (x : L.unary.pred X) :
    (P.locked h J).send (L.axis j x) = M.axis j ((P.lockedUnary h).send x) := by
  apply (M.prodSub J).incl.injective
  rw [locked_incl, L.incl_axis, M.incl_axis, lockedUnary_incl, P.axis]

theorem locked_reindex [T.ProductLaws] (f : I ↪ J) (x : (L.prod I).pred X) :
    (P.locked h J).send (L.reindex f x) = M.reindex f ((P.locked h I).send x) := by
  apply (M.prodSub J).incl.injective
  rw [locked_incl, L.incl_reindex, M.incl_reindex, locked_incl, P.reindex]

end Reversed

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
