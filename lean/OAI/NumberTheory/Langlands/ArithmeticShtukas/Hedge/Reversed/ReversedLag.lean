module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Reversed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Platforms
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Vista
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Opposite
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.OppositeUL
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockSecant
import OAI.NumberTheory.Langlands.WireSys.UL.ULPull

/-!
# Reversal and horizontal secants

`Places`: characterizing property of motion placement of product
predicates in a rank ultraproduct (pp/cylinders/rank embedding;
on axes places by translations). We show that representatives of
placement on one side of the correspondence are **exactly** those
of placement on the other (translating corresponding predicates).

`Voyage`: a relation on predicates of the product system and sequences
of predicates of a target (viewed as representatives in its rank
ultraproduct), with credential that the relation is given by the
placement followed by a fixed inclusion. So even reading it on reversed
products, we have a description in terms of genuine placement.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open scoped Ac
open ArithmeticIntersections FundamentalCurve WireSys

namespace Reversed
open Galleries Filter Topology

variable {E B : Base} [E.R.NeutralTensor] [B.R.NeutralTensor]
  {T : Tower E} {U : Tower B} {F : TFun E.R.N.op B.R.N}
  {sync : T.Z → U.Z} {L : T.Lock} {M : U.Lock}
  {I J : Type} [Finite J] {X : E.R.N}

variable (P : Reversed F sync)

variable [T.ProductLaws] [U.ProductLaws]
  (h : Synced sync L M) {u : UFrame I} {z : I → J → T.Z}
  {Q : WireSys E.R.N} {R : WireSys B.R.N}
  {r : UL u (fun _ => L.unary) Q}
  {s : UL u (fun _ => M.unary) R}
  {f : (L.prod J).Emb Q} {g : (M.prod J).Emb R}

/-- Actual classes of placement. -/
theorem represents_iff (hf : Places u z r f) (hg : Places u (fun i => sync ∘ z i) s g)
    (x : (L.prod J).pred X) (y : I → L.unary.pred X) :
    r.cls y = f x ↔
    s.cls (fun i => (P.lockedUnary h).send (y i)) = g ((P.locked h J).send x) := by
  let d := (opUL r).mapEmb (s.pull F) (fun _ => (P.lockedUnary h).map)
  have dc {Y} (v : I → L.unary.pred Y) :
      d.asOver (Q.toOp _ (r.cls v)) = s.cls (fun i => (P.lockedUnary h).send (v i)) :=
    (opUL r).mapEmb_cls (s.pull F) (fun _ => (P.lockedUnary h).map)
      (fun i => L.unary.toOp _ (v i))
  have eq : d.comp f.op = (g.pull F).comp (P.locked h J).map := by
    have sp : Spawns (fun j : J => L.axis j) :=
      spawns_of_attain (L.generated J)
    apply sp.op.ext
    intro j Y a
    obtain ⟨a, rfl⟩ := (L.unary.toOp Y.unop).surjective a
    change d.asOver (Q.toOp _ (f (L.axis j a))) = g ((P.locked h J).send (L.axis j a))
    rw [hf, dc, P.locked_axis, hg]
    simp_rw [P.lockedUnary_shift]
    rfl
  have eqx : d.asOver (Q.toOp _ (f x)) = g ((P.locked h J).send x) :=
    congrArg (fun t => t ((L.prod J).toOp _ x)) eq
  rw [← eqx, ← dc, d.asOver.injective.eq_iff, (Q.toOp _).injective.eq_iff]

variable {S : WireSys E.R.N} {e : L.unary.Emb S} {a : (L.prod J).Junction (fun _ : I => S)}

/-- How to enter the voyage target starting from a reversed unary cut. -/
def enter (e : L.unary.Emb S) : (M.unary.pull F).Emb S.op :=
  e.op.comp ((P.lockedUnary h).map.inv (P.lockedUnary h).surj)

/-- Typed version. -/
def read (e : L.unary.Emb S) (x : M.unary.pred (F X.op)) : S.op.pred X.op :=
  P.enter h e x

omit [T.ProductLaws] [U.ProductLaws] in
theorem read_send (x : L.unary.pred X) :
    P.read h e ((P.lockedUnary h).send x) = S.toOp _ (e x) :=
  congrArg (fun y => e.op y) ((P.lockedUnary h).map.inv_app _ (L.unary.toOp _ x))

/-- Translate a Voyage to an explicit formula on the reversed product system. -/
theorem voyage_via (v : Voyage u z e a) (hg : Places u (fun i => sync ∘ z i) s g)
    (x : (L.prod J).pred X) (w : I → S.pred X) :
    a.rel x w ↔
    ∃ y, s.cls y = g ((P.locked h J).send x) ∧
      Tendsto (fun i => dist (P.read h e (y i)) (S.toOp _ (w i))) u.f (𝓝 0) := by
  obtain ⟨_, ⟨r⟩⟩ := v.hasUL
  obtain ⟨f, hf⟩ := (v.places r).exists
  rw [v.via _ _ hf]
  have onto : Function.Surjective
      (fun (y : I → L.unary.pred X) i => (P.lockedUnary h).send (y i)) := by
    intro y
    choose t ht using fun i => (P.lockedUnary h).onto (y i)
    exact ⟨t, funext ht⟩
  rw [onto.exists]
  simp_rw [← P.represents_iff h hf hg, P.read_send, S.dist_toOp]

include P in
omit [T.ProductLaws] in
/-- Use this particular placement in `voyage_via`: the lag placement has
an exact tensor realization in a rank Step here too. -/
theorem platform [U.SecantLaws] [RankQuotients.{0}]
    [HasWireExtensions.{0}] [Serre.Available.{0}]
    (esc : T.Escapes z u.f)
    (m : (M.prod J).Model) (b : M.unary.Model) :
    ∃ s : WireSquare m.wire (b.diagonal u),
      Places u (fun i => sync ∘ z i) (b.diagonalUL u) (s.cut.comp m.cut) := by
  have esc' : U.Escapes (fun i => sync ∘ z i) u.f := by
    intro j k ne
    simpa only [Function.comp_apply, P.shuttle.clock] using esc j k ne
  obtain ⟨g, hg⟩ := (M.secant esc' (b.diagonalUL u)).exists
  obtain ⟨s, hs⟩ := m.lift g
  exact ⟨s, hs.symm ▸ hg⟩

/-- At full unary, translated representatives are representatives
for genuine placement in the reversed full Steps as well
(for any qualifying placement at the lock). -/
theorem vista
    {a : (L.prod J).Junction (fun _ : I => T.unary)}
    (v : Voyage u z L.unarySub.incl a)
    (hg : Places u (fun i => sync ∘ z i) s g)
    {R'} (s' : UL u (fun _ => U.unary) R') :
    ∃ g', PlacesIn (fun i => sync ∘ z i) M.unarySub.incl s' g' ∧
      ∀ {X} (x : (L.prod J).pred X) (w : I → T.unary.pred X),
        a.rel x w ↔ s'.cls (P.unary.send ∘ w) = g' ((P.locked h J).send x) := by
  obtain ⟨_, p, rep⟩ := hg.extend M.unarySub.incl s'
  refine ⟨_, p, fun {X} x w => ?_⟩
  have di (y : M.unary.pred (F X.op)) (t : T.unary.pred X) :
      dist (P.read h L.unarySub.incl y) (T.unary.toOp _ t) =
        dist (M.unarySub.incl y) (P.unary.send t) := by
    obtain ⟨b,rfl⟩ := (P.lockedUnary h).onto y
    rw [P.read_send, T.unary.dist_toOp, P.lockedUnary_incl, P.unary.dist_send]
  rw [P.voyage_via h v hg, ← rep]
  simp_rw [di]
  rfl

end Reversed

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
