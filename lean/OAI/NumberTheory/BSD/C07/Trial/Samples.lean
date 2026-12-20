module

public import OAI.NumberTheory.BSD.C07.Trial.Cross
public import OAI.NumberTheory.BSD.C07.Trial.Ctx
public import OAI.NumberTheory.BSD.C07.Separator.Billed
public import OAI.NumberTheory.BSD.C04.Slot.Nodes
public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs

/-!
# Trial inputs for masks (single RF view)

A `Samples` gives trial contexts on the slots of a restriction diagram.
`Samples.OK` asks for trial statistics, lattice behavior including at
specialization, low prices, and compatibility of trial hits with:

* restrictions
* slot radices
* a round trip across a prime, with an inserted tail-cell projector
  (and here we allow a controlled loss in threshold).

Also `Samples.Respects` along an arrow of restriction diagrams. From
these hypotheses we will get masks on the RF, satisfying `Special`
and `CrossComm`, commuting with all given such arrows.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open ShaFiniteness Stage Obj OrderDual
open scoped HeckeWeil.AR.DualLen

variable {A : AC} {pr : Set Nat.Primes}

@[ext] structure Samples (x : RDiag A pr) where
  hit (B : Box) (w : ℝ) (i : Index) (e : ℝ) (k : Sig) : (x.slot B w).DCut

namespace Samples

variable {x y : RDiag A pr}
variable (s : Samples x)

def ctx (B : Box) (w : ℝ) : Ctx B (x.slot B w).DCut :=
  .permanent B (x.slotCut B w) (s.hit B w)

def Respects (t : Samples y) (f : x ⟶ᴰ y) : Prop :=
  ∀ (B : Box) (w : ℝ) {i : Index} {e : ℝ}, i.1.1.Good B e → ∀ k,
    (f.slot B w).fiber.dmap (t.hit B w i e k) ≤ s.hit B w i e k

/-- History available apart from trial `j`. -/
def exceptGens (B : Box) (w : ℝ) (j : Index) : Set (x.slot B w).DCut :=
  x.slotCut B w '' Set.Iic B ∪
  {U | ∃ i : Index, i ≠ j ∧ ∃ e, i.1.1.Good B e ∧ ∃ k, s.hit B w i e k = U}

/-- In the tail (here: single-index deletion suffices). -/
def Tail (B : Box) (w : ℝ) (U : (x.slot B w).DCut) : Prop :=
  U ∈ closure (hull (s.ctx B w).gens : Set (x.slot B w).DCut) ∧
  ∀ j, U ∈ closure (hull (s.exceptGens B w j) : Set (x.slot B w).DCut)

def TailCell (B : Box) (w : ℝ) (c : Cell (x.slot B w).Cut) : Prop :=
  s.Tail B w (toDual c.yes) ∧ s.Tail B w (toDual c.no)

variable [A.Tensor]

/-- Dual specialization, unwrapped. -/
abbrev sp (v : A.Place) (d : ℝ) (X : A.Bundle) (U : X.DCut) : (v.R d X).DCut :=
  toDual (v.spec d X (ofDual U))

/-- Round-trip transport property. -/
structure Trip (v : A.Place) (d : ℝ) (B C D : Box) (w : ℝ)
    (f : v.R d (x.slot C w) ⟶ₒ v.R d (x.slot C w)) : Prop where
  band (I : Band) (hB : I ≤ B.band) (hD : I ≤ D.band) :
    (x.roundTrip v d B C D w f).dmap
      (sp v d _ (x.slotCut D w {D with band := I})) ≤
      sp v d _ (x.slotCut B w {B with band := I})
  hit (i : Index) (e e' : ℝ) (shift : e' = e + i.1.1.ell * B.h)
      (hB : i.1.1.Good B e') (hD : i.1.1.Good D e) (hC : i.1.1.Good C e) (k : Sig) :
    (x.roundTrip v d B C D w f).dmap (sp v d _ (s.hit D w i e k)) ≤
      sp v d _ (s.hit B w i e' k)

/-- Trial input on a single restriction diagram. Use with `x.Pre V`. -/
structure OK (V : PlaceEnv A pr) : Prop where
  ctx (B : Box) (w : ℝ) : (s.ctx B w).OK
  res {B C : Box} (h : C ≤ B) (w : ℝ) (i : Index) (e : ℝ)
      (hB : i.1.1.Good B e) (hC : i.1.1.Good C e) (k : Sig) :
    (x.res h w).fiber.dmap (s.hit C w i e k) ≤ s.hit B w i e k
  srad (B : Box) (p : pr) {u w : ℝ} (h : u ≤ w) (i : Index) (e : ℝ)
      (he : i.1.1.Good B e) (k : Sig) :
    (x.srad B p h).fiber.dmap (s.hit B w i e k) ≤ s.hit B u i e k
  flat (p : pr) {d : ℝ} (hd : 0 < d) (B : Box) (w : ℝ) :
    FlatSpec ((V.place p).dspec d _) (s.ctx B w).gens
  billed : ∃ K : ℝ, 0 < K ∧ ∀ (B : Box) (i : Index),
    Billed K B (x.slot B B.m) i.1.1 (s.hit B B.m i)
  trip (p : pr) {d : ℝ} (hd : 0 < d) {B C D : Box} {i : ℤ}
      (hbc : CrossAt p i d B C) (hcd : CrossAt p (-i) d C D)
      (w : ℝ) (c : Cell (x.slot C w).Cut) (hc : s.TailCell C w c)
      (f : (V.place p).R d (x.slot C w) ⟶ₒ (V.place p).R d (x.slot C w))
      (hf : (V.place p).Sync d _ _ c.proj f) :
    s.Trip (V.place p) d B C D w f

end Samples
end OAI.NumberTheory.BSD.C07.Trial
