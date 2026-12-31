module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Total
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-!
# Spindle persistence along a passage

We record the variable-field version: each desired field must occur
eventually. Besides readiness (good specialization) at each row's
fields, we ask readiness on the desired fields at all rows so we can
compare specializing to limiting.

The witness `Spindle.Thread` expresses preservation of all the
spindle data, and doesn't refer to any palette.

Part of the persistence for `existence:raw` of Paper 1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

namespace Palettes

/-- Has good specialization on the given fields; fields include the bottom
(for the rational primes). -/
structure Ready (A : Palettes S) (K : Set GField) : Prop where
  bot : ⊥ ∈ K
  spec {F} : F ∈ K → ∀ v, ((A F).spec v).Good

theorem Ready.mono {A : Palettes S} {K L : Set GField} (h : A.Ready K)
    (h₁ : L ⊆ K) (h₂ : ⊥ ∈ L) : A.Ready L :=
  ⟨h₂, fun hF => h.spec (h₁ hF)⟩

/-- Conditions on palettes for passage of hubs. -/
structure Reaches (p : Passage U R S) (A : ∀ i, Palettes (R i)) (K : I → Set GField)
    (B : Palettes S) (L : Set GField) : Prop where
  src (i) : (A i).Ready (K i)
  also (i) : (A i).Ready L
  tgt : B.Ready L
  fields {F} : F ∈ L → ∀ᶠ i in U.f, F ∈ K i
  place {F} : F ∈ L → ∀ v,
    Nonempty (PlaceBridge p (fun i => (A i F).place v) ((B F).place v))

end Palettes

namespace Hub

/-- Carrying the index and profile slots across. -/
structure Trace (p : Passage U R S) (x : ∀ i, Hub (R i)) (y : Hub S)
    (K : Set GField) (b : Bridge p (fun i => (x i).X) y.X) : Prop where
  L {e} : 0 ≤ e → b.Cut (fun i => (x i).L e) (y.L e)
  slot {F} : F ∈ K → ∀ f, b.Cut (fun i => (x i).slot F f) (y.slot F f)

/-- Canonical hub limit. -/
@[instance_reducible] def lim (p : Passage U R S) (x : ∀ i, Hub (R i)) : Hub S where
  X := p.total (fun i => (x i).X)
  L e := p.totalCut (fun i => (x i).X) (fun i => (x i).L e)
  slot F f := p.totalCut (fun i => (x i).X) (fun i => (x i).slot F f)

end Hub

namespace Spindle

/-- Witness of retention of spindle data through a passage.
There is no condition on invalid indices, unsupported fields etc. -/
structure Thread (p : Passage U R S) (s : ∀ i, Spindle (R i)) (t : Spindle S)
    (K : Set GField) where
  bridge (w) : 0 ≤ w → Bridge p (fun i => (s i).X w) (t.X w)
  trace {w} (hw : 0 ≤ w) :
    Hub.Trace p (fun i => (s i).hub w) (t.hub w) K (bridge w hw)
  rad {w v e} (h : Hop w v e) :
    (bridge w h.src).mor (bridge v h.tgt) (fun i => (s i).rad w v e) = t.rad w v e

/-- Canonical spindle limit. -/
@[instance_reducible] def lim (p : Passage U R S) (s : ∀ i, Spindle (R i)) : Spindle S where
  node w := (Hub.lim p (fun i => (s i).hub w)).toNode
  slot w := (Hub.lim p (fun i => (s i).hub w)).slot
  rad w v e := p.totalMor _ _ (fun i => (s i).rad w v e)

end Spindle

/-!
## Persistence laws
-/

/-- Laws for passage of hubs. -/
structure HubTransfer (p : Passage U R S) (A : ∀ i, Palettes (R i))
    (K : I → Set GField) (B : Palettes S) (L : Set GField) : Prop where
  -- bundled uniform control
  controlled {r w} {x : ∀ i, Hub (R i)} :
    (∀ᶠ i in U.f, (x i).Works (A i) (K i) r w) →
    UI U (fun i => (x i).X) ∧
    (∀ e, 0 ≤ e → Tight U (fun i => (x i).X) (fun i => (x i).L e)) ∧
    (∀ F ∈ L, ∀ f, Tight U (fun i => (x i).X) (fun i => (x i).slot F f))
  traced {r w} {x : ∀ i, Hub (R i)} :
    (∀ᶠ i in U.f, (x i).Works (A i) (K i) r w) →
    ∀ ui, Hub.Trace p x (Hub.lim p x) L (p.toTotal ui)
  works {r w} {x : ∀ i, Hub (R i)} {y b} :
    (∀ᶠ i in U.f, (x i).Works (A i) (K i) r w) →
    Hub.Trace p x y L b → y.Works B L r w

class HubTransferAPI : Prop where
  transfer {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage U R S} {A K B L} :
    Palettes.Reaches p A K B L → HubTransfer p A K B L

class SpindleTransferAPI : Prop where
  persists {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage U R S} {A K B L} (_ : Palettes.Reaches p A K B L)
    {r} {s : ∀ i, Spindle (R i)} (_ : ∀ᶠ i in U.f, (s i).Valid (A i) (K i) r)
    {t : Spindle S} :
    Spindle.Thread p s t L → t.Valid B L r

namespace HubTransfer

variable {p : Passage U R S} {A K B L} (d : HubTransfer p A K B L) {r : ℝ}

include d in
theorem lim {w} {x : ∀ i, Hub (R i)}
    (h : ∀ᶠ i in U.f, (x i).Works (A i) (K i) r w) :
    (Hub.lim p x).Works B L r w :=
  d.works h (d.traced h (d.controlled h).1)

/-- Canonical witness into the canonical limit. -/
def thread {s : ∀ i, Spindle (R i)}
    (h : ∀ᶠ i in U.f, (s i).Valid (A i) (K i) r) :
    Spindle.Thread p s (Spindle.lim p s) L :=
  let hh w (hw : 0 ≤ w) : ∀ᶠ i in U.f, ((s i).hub w).Works (A i) (K i) r w :=
    h.mono (fun _ hi => hi.holds hw)
  let ui w hw := (d.controlled (hh w hw)).1
  { bridge w hw := p.toTotal (ui w hw)
    trace hw := d.traced (hh _ hw) _
    rad h := (p.totalMor_of _ _ (ui _ h.src) (ui _ h.tgt) _).symm }

end HubTransfer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
