module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour

/-!
# Choice of angle schedule, and passive witness
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

open FundamentalCurve

class HandleKit : Prop where
  handles {K : Ac.{0}} [Tensor K] {κ : Type} {M : PackOn (Slots.book κ) K}
      {G H : Stock K (Slots.store κ)} [G.Sound] [H.Sound]
      {P Q : WireSys K} (g : Console M P G) (h : Console M Q H)
      (r : P.Spec Q) (inc : Q.Emb P) :
    (g.tie h r inc).Handles

class PredawnKit : Prop where
  choose [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
      {B : Base} [B.R.NeutralTensor] [B.Valid]
      {T : Tower B} [T.ProductLaws] [T.Valid] [SecondCountableTopology T.K]
      {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
      {G H : Stock B.R.N.op (Slots.store κ)} [G.Sound] [H.Sound]
      {L : T.Lock} {J J' : Type} [Finite J] [Finite J']
      {g : Console M.op (L.prod J).op G} {h : Console M.op (L.prod J').op H}
      {x y : J} {i : J' ↪ J} {r : (L.prod J).Spec (L.prod J')}
      (A : T.Atlas) [A.Valid] [A.Unit] (hr : Hinge x y i r)
      {E : Cloud} {F : TFun B.R.N.op E.N} {w : Weather G H E F}
      (trueNorth : TrueNorth x y g w)
      (clear : w.Clear (g.tie h r.op (L.reindex i).op))
      (long : w.Long)
      {σ : SpoolData B.R.N.op} (wt : UnitWeight σ)
      {O : Orchestra σ G H} (laws : O.Laws (g.tie h r.op (L.reindex i).op))
      {v : O.motif.Voice E F} (sings : O.Sings w v) :
    ∃ (I : Type) (U : UFrame I) (_ci : U.CI),
      Masked A x y g w →
      ∀ {b : Backstage σ (Slots.store κ) U} {k : Sky b.stage G H}
        {p : b.stage.Score O.motif},
        p.Covered (g.tie h r.op (L.reindex i).op) k →
        ∀ d t, 0 < d → d < t →
          ∃ j : b.stage.Day t, j.Dawn d k.floor p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
