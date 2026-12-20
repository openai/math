module

public import OAI.NumberTheory.BSD.C10.Outer.Defs
public import OAI.NumberTheory.BSD.C10.Stage.Total
public import OAI.NumberTheory.BSD.C10.Stage.Rank
public import OAI.NumberTheory.BSD.C10.Twins.Operators

/-!
# Compatibility requirements on the outer realization

The primitive equations use external coefficients with **external**
maps and slots. We derive versions for limiting maps and slots
(`embed_mapLim`, `embed_pushLim`, etc.) in `Outer.Basic`.
See also `Outer.Start` and `Outer.Visible`.

We typically also assume `P.Good` on the carrier.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

open HeckeWeil.AR

variable {e : Engine} {Ω : Sample} {M : Stage} [M.Tensor]
  {X : XSystem e Ω} {P : Carrier e.L M}

/-- Variant of template pushforward with a limiting coefficient slot. -/
def XSystem.pushLim (X : XSystem e Ω) (s : X.Sel) {I J : Idx} (d : I ↪ J)
    {E F : e.P.External} (p : Slot E.lim F.lim) (t : X.Tpl s I E) : X.Tpl s J F :=
  (t.tr ((X.stage s).cfg.inj I J d)).growLim ((X.ampInj s d).lim.tens p)

namespace Outer

variable (O : Outer X P)

class Good : Prop where
  embed_top (s : X.Sel) (I : Idx) (E : e.P.External) :
    O.embed s (⊤ : X.Tpl s I E) = ⊤
  embed_bot (s : X.Sel) (I : Idx) (E : e.P.External) :
    O.embed s (⊥ : X.Tpl s I E) = ⊥
  embed_inf (s : X.Sel) {I : Idx} {E : e.P.External} (t u : X.Tpl s I E) :
    O.embed s (t ⊓ u) = O.embed s t ⊓ O.embed s u
  embed_sup (s : X.Sel) {I : Idx} {E : e.P.External} (t u : X.Tpl s I E) :
    O.embed s (t ⊔ u) = O.embed s t ⊔ O.embed s u
  len_embed (s : X.Sel) {I : Idx} {E : e.P.External} (t : X.Tpl s I E) :
    len (O.embed s t) = (X.space s I).rho 0 t
  len_start {s : X.Sel} {r : XStage .unit Ω} (j : r.Emb (X.stage s))
      {I : Idx} {E : e.P.External} (t : Formula e (r.pow I).cfg E) :
    len (O.start j t) = (r.pow I).rho 0 t
  embed_lift {s s' : X.Sel} (h : s ≤ s') {I : Idx} {E : e.P.External} (t : X.Tpl s I E) :
    O.embed s' (X.lift h t) = O.embed s t
  embed_push (s : X.Sel) {I J : Idx} (d : I ↪ J) {E F : e.P.External}
      (p : E.Slot F) (t : X.Tpl s I E) :
    O.embed s (X.push s d p t) = (P.slot I J d p.lim).cut (O.embed s t)
  embed_map (s : X.Sel) {I : Idx} {E F : e.P.External} (f : E ⟶ₓ F) (t : X.Tpl s I E) :
    O.embed s (t.map ((X.ampPow s I).id ⊗ₕₓ f)) = (P.map I f.lim).map (O.embed s t)
  embed_comap (s : X.Sel) {I : Idx} {E F : e.P.External} (f : E ⟶ₓ F) (t : X.Tpl s I F) :
    O.embed s (t.comap ((X.ampPow s I).id ⊗ₕₓ f)) = (P.map I f.lim).comap (O.embed s t)
  embed_const (s : X.Sel) (I : Idx) {E : e.P.External} (u : E.Cut) :
    O.embed s (.const e (X.space s I).cfg (⊤ ⊗ₛₓ u)) =
      ⊤ ⊗ₛ P.F.cut u.lim

export Good (embed_top embed_bot embed_inf embed_sup len_embed len_start embed_lift
  embed_push embed_map embed_comap embed_const)

end Outer
end OAI.NumberTheory.BSD.C10
