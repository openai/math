module
public import OAI.NumberTheory.EllipticRank.FQ.Voice
public import OAI.NumberTheory.EllipticRank.FQ.Mill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod

/-- Cold & hot semantics, including the query-price dictionary. -/
structure Plant (z : Input) extends Mill z where
  clear_prod {a b} {r : z.Voices a} {s : z.Voices b} {x y}
    (hr : z.Clear x r) (hs : z.Clear y s) :
    z.Clear (z.prodOre x y) (z.prodVoice r s)
  /-- Silence subspace. -/
  mute (p : z.P) {a : z.Reg} (x : z.Ore a) {r : z.Voices a} (t : z.Cmd r) :
    H.Zone a
  legal_mute : Legal (fun p a x r t (_ : z.Clear x r) (_ : z.Valid t) => @mute p a x r t)
  mute_le (p) {a} {r : z.Voices a} {x} (h : z.Clear x r)
      {t : z.Cmd r} (ht : z.Valid t) :
    mute p x t ≤ red p (ingot x)
  mute_price {p} (hp : p ∈ z.marks) {a} {r : z.Voices a} {x} (h : z.Clear x r)
      {t : z.Cmd r} (ht : z.Valid t) :
    Oracle.master.eval (z.meter p x t) =ₐ[z.G.v]
      ((red p (ingot x)).dim - (mute p x t).dim).val
  mute_zero (p) {a} {r : z.Voices a} {x} (h : z.Clear x r) :
    mute p x (0 : z.Cmd r) = red p (ingot x)
  mute_add (p) {a} {r : z.Voices a} {x} (h : z.Clear x r)
      {t u : z.Cmd r} (ht : z.Valid t) (hu : z.Valid u) :
    mute p x (t+u) = mute p x t ⊓ mute p x u
  mute_stereo (p) {a b} {r : z.Voices a} {s : z.Voices b} {x y}
      (hr : z.Clear x r) (hs : z.Clear y s)
      {t : z.Cmd r} {u : z.Cmd s} (ht : z.Valid t) (hu : z.Valid u) :
    mute p (z.prodOre x y) (z.stereo t u) = (mute p x t).prod (mute p y u)
  mute_wait (p) {a} {r : z.Voices a} {x} (h : z.Clear x r)
      {t : z.Cmd r} (ht : z.Valid t) {d} (hd : 0 ≤ d) (md : z.G.Mod d) :
    mute p x (z.waitCmd t d) = (red p (ingot x)).rollPre (z.G.res d) (mute p x t)
  mute_tap (p) {a} {r : z.Voices a} {x} (h : z.Clear x r) {b} (f : z.Map a b) :
    mute p x (z.tap r f) = (red p (ingot x)).ker f
  mute_split (p) {a} {r : z.Voices a} {x} (h : z.Clear x r)
      (mask : IPred z.loc) (W : H.Zone a) (hw : W ≤ red p (ingot x)) :
    (W ⊓ mute p x (z.blind r mask)) ⊔ (W ⊓ mute p x (z.blind r (z.flip mask))) = W

namespace Plant

variable {z : Input} (o : Plant z)

/-- With validity proofs (for the legality tactic). -/
abbrev silence (p) {a} (x : z.Ore a) {r} (t : z.Cmd r)
    (_ : z.Clear x r) (_ : z.Valid t) :=
  o.mute p x t

@[legal] theorem legal_silence : Legal (@silence z o) := o.legal_mute
