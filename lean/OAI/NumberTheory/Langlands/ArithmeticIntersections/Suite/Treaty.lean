module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Opening
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Movement
public import OAI.NumberTheory.Langlands.Base.DualityAPI
public import OAI.NumberTheory.Langlands.BasePaths
public import OAI.NumberTheory.Langlands.Base.Returning
public import OAI.NumberTheory.Langlands.Base.Wealth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Singleton
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Thread.ThreadAlign

/-!
# Core existence and persistence package

Paper 1 simultaneous conclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open Arith Mixed Reel
set_option autoImplicit false

/-- Initial pair or after changes: the generators are on E; the primal reading on
P uses the reversal, e.g. `Raw.spindle` supplies the dual spindle. -/
structure Coupled [HaveSun] {E P : Base} [Full E.R] {T : PlaceTower}
    (r : Reversal E.R P.R) (x : Raw E T) : Prop where
  dual : E.Dual P r
  raw : x.Valid
  emitter : E.Wealth
  primal : P.Wealth

/-- Place-preserving strong extension; assume separately fullness/trimness. -/
structure Extension (A B : Base) where
  m : Map A.R B.R
  strong : m.Strong
  preserves : A.Preserves B m

def Extension.pass {A B : Base} [Full A.R] [Full B.R] (e : Extension A B) :
    Base.Relay pointFrame (fun _ => A) B :=
  e.preserves.toRelay (e.m.diagonal e.strong (reg_of_coherent _))

def Extension.diag {A B : Base} [Full A.R] [Full B.R] (e : Extension A B) :
    Diagonal e.pass.p e.m :=
  e.m.diagonal e.strong (reg_of_coherent _)

/-- Matched changes, in orientation emitter→primal. -/
def Match {E P E' P' : Base} (r : Reversal E.R P.R) (s : Reversal E'.R P'.R)
    (e : Extension E E') (p : Extension P P') : Prop :=
  Nonempty (Conjugation r s e.m.toTMap p.m.toTMap)

/-- Retained generators in emitter orientation upon strong extension. In
particular, under matching change get spindle retention isomorphisms used for
assembled primal retention as well. -/
structure Keeps [HaveSun] [GoodModelAPI] {E E' : Base} [Full E.R] [Full E'.R]
    {T : PlaceTower} (e : Extension E E') (x : Raw E T) (y : Raw E' T) : Prop where
  passes : Raw.Passes e.pass (fun _ => x) y
  aligns : Nonempty (Spindle.Align e.m x.spindle y.spindle Set.univ)

/-- Core package behind `existence:raw`; the methods below make simultaneous
existence and maintenance on pairs `Coupled` explicit.

The auxiliary `HaveSun` and `GoodModelAPI` propositions in theorem signatures
(ambient toolkits) are themselves included, so use the fields/local instances.
`Full` on an output base of a change is also explicit: on a partner available
from duality; on scaling from `Wealth`. -/
structure Treaty : Prop where
  sun : HaveSun
  gm : GoodModelAPI
  grouped : HaveGroupingKit
  wealth : Base.HaveWealth
  duality : Base.DualityAPI
  opening : Opening
  born [HaveSun] (E : Base) [E.Valid] (T : PlaceTower) : ∃ x : Raw E T, x.Valid
  movement : Movement
  conjugate_back {E P E' P' : Base} {r s} {e : Extension E E'} {p : Extension P P'} :
    Match (Reversal.symm r) (Reversal.symm s) p e → Match r s e p

namespace Treaty

variable (h : Treaty) {E P E' P' : Base}
  {r : Reversal E.R P.R} {s : Reversal E'.R P'.R}
include h

theorem partner (A : Base) [Full A.R] [A.R.Trimmed] :
    ∃ B : Base, Full B.R ∧ B.R.Trimmed ∧ ∃ r, A.Dual B r := by
  have := h.duality
  obtain ⟨B,_,r,hr⟩ := Base.DualBaseAPI.exists_dual A
  exact ⟨B, Base.DualBaseAPI.full hr inferInstance, Base.DualBaseAPI.trimmed hr inferInstance,
    r, hr⟩

theorem valid_partner (A : Base) [A.Valid] :
    ∃ B : Base, B.Valid ∧ ∃ r, A.Dual B r := by
  have := h.duality
  obtain ⟨B,hs,r,hr⟩ := Base.DualBaseAPI.exists_dual A
  exact ⟨B,Base.DualBaseAPI.valid hr hs inferInstance,r,hr⟩

theorem from_emitter (hr : E.Dual P r) (hs : E'.Dual P' s) (e : Extension E E') :
    ∃ p : Extension P P', Match r s e p := by
  have := h.duality
  obtain ⟨m,hm,hp,c⟩ := Base.DualityAPI.strong hr hs e.strong e.preserves
  exact ⟨⟨m,hm,hp⟩,c⟩

theorem from_primal (hr : E.Dual P r) (hs : E'.Dual P' s) (p : Extension P P') :
    ∃ e : Extension E E', Match r s e p := by
  obtain ⟨e,c⟩ := h.from_emitter hr.symm hs.symm p
  exact ⟨e,h.conjugate_back c⟩

variable [HaveSun]

/-- Start with either orientation valid; use `valid_partner` (and
`Base.Dual.symm` if starting from primal) then this. -/
theorem start [E.Valid] [P.Valid] (hr : E.Dual P r) (T : PlaceTower) :
    ∃ x : Raw E T, Coupled r x := by
  have := h.wealth
  obtain ⟨x,hx⟩ := h.born E T
  exact ⟨x,hr,hx,Base.HaveWealth.start E,Base.HaveWealth.start P⟩

variable [Full E.R] {T : PlaceTower} {x : Raw E T}

/-- Output instance available from `Base.HaveWealth.scale`. -/
theorem scale (hx : Coupled r x) (c : PosReal) [Full (E.scale c).R] :
    ∃ y : Raw (E.scale c) T,
      @Coupled _ (E.scale c) (P.scale c) _ _ (r.scale c) y ∧ Raw.Scales c x y := by
  have := h.wealth
  have := h.duality
  have he := Base.HaveWealth.scale hx.emitter c
  have := he.regular
  have := hx.emitter.regular
  obtain ⟨y,hy,k⟩ := h.movement.scale c hx.raw
  exact ⟨y, ⟨Base.DualityAPI.scale hx.dual c, hy, he, Base.HaveWealth.scale hx.primal c⟩, k⟩

variable [GoodModelAPI]

/-- Relay from either side; the partner and partner relay are available
from `partner` and `h.duality` (`Base.DualityAPI.relay`, including a
`Passage.Mirror`). -/
theorem pass
    {I : Type} {U : UFrame I} [U.CI]
    {A B : I → Base} [∀ i, Full (A i).R]
    {Ts : I → PlaceTower} {u : ∀ i, Reversal (A i).R (B i).R}
    {xs : ∀ i, Raw (A i) (Ts i)} (hxs : ∀ i, Coupled (u i) (xs i))
    [E.R.Trimmed] [Full P.R] [P.R.Trimmed] (hr : E.Dual P r)
    (e : Base.Relay U A E) (p : Base.Relay U B P)
    (ht : PlaceTower.Agree U Ts T) :
    ∃ y : Raw E T, Coupled r y ∧ Raw.Passes e xs y := by
  have := h.wealth
  have := h.grouped
  have he := Base.HaveWealth.relay (fun i => (hxs i).emitter) e
  have hp := Base.HaveWealth.relay (fun i => (hxs i).primal) p
  have := he.regular
  have := fun i => (hxs i).emitter.regular
  obtain ⟨y,hy,k⟩ := h.movement.pass e (e.paths ht) (x := xs) (fun i => (hxs i).raw)
  exact ⟨y,⟨hr,hy,he,hp⟩,k⟩

/-- Strong extension from either side. Use with `Match` (available
with `partner`, `from_emitter`/`from_primal`) for assembled primal retention. -/
theorem strong (hx : Coupled r x)
    [Full E'.R] [E'.R.Trimmed] [Full P'.R] [P'.R.Trimmed] (hs : E'.Dual P' s)
    (e : Extension E E') (p : Extension P P') :
    ∃ y : Raw E' T, Coupled s y ∧ Keeps e x y := by
  have := h.wealth
  have := h.grouped
  have he := Base.HaveWealth.strong hx.emitter e.strong e.preserves
  have hp := Base.HaveWealth.strong hx.primal p.strong p.preserves
  have := he.regular
  have := hx.emitter.regular
  obtain ⟨y,hy,k⟩ := h.movement.pass e.pass (e.pass.const_paths T)
    (x := fun _ => x) (fun _ => hx.raw)
  obtain ⟨t,_⟩ := k.spindle
  exact ⟨y,⟨hs,hy,he,hp⟩,k,⟨t.align e.diag⟩⟩

/-- Reach a valid pair in a strong extension. -/
theorem reach (hx : Coupled r x) :
    ∃ (E' P' : Base) (_ : E'.Valid) (_ : P'.Valid)
      (s : Reversal E'.R P'.R) (e : Extension E E') (p : Extension P P'),
      Match r s e p ∧ ∃ y : Raw E' T, Coupled s y ∧ Keeps e x y := by
  have := h.wealth
  obtain ⟨F,hF,m,hm,he⟩ := Base.HaveWealth.reach hx.emitter
  let e : Extension E F := ⟨m,hm,he⟩
  obtain ⟨G,hG,s,hs⟩ := h.valid_partner F
  obtain ⟨p,hp⟩ := h.from_emitter hx.dual hs e
  exact ⟨F,G,hF,hG,s,e,p,hp,h.strong hx hs e p⟩

end Treaty
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
