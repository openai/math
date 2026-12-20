module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Produce
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Gossip
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Writes
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Cargo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open HX HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- First part of XTR: from bridge and failed expansion, get three
ingredients for the second part: located cubes, iteration, and a channel
back across the bridge. -/
theorem Equipped.fields {H : Scale} {κ₂ : HX.Sig H} {E : HX H κ₂}
    {P : Recipient E} (h : Equipped V P) (n : NoPort V) :
    Fields V P :=
  ⟨h.coarse,h.fine.le,Reef.produces h.coarse (h.gossip (Stack.refl V)) n,h.writes,h.carries⟩
