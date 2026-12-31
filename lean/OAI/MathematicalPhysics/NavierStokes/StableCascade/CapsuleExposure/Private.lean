module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Mild
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw

/-! # Private replay tests (Paper IV §GM and §GS)

These are the tests *within* a chamber. Once entitled to play a
candidate setting and surveyed ingress for one bank (`TrueColor`),
we can test it for replay, given the public proxy (and weather).

The tests don't test agreement of settings or even of arrivals. They
check that the public proxy would remain consistent *at the times
owned by each of the bank's sheets*, including for the tangent.

The resulting sheet-local criterion is what
will let us coordinate changes to a bank across plays or even chambers,
prescribing the new dials while retaining the proxy output, by the GS
reservation/elimination argument using GS-tests built from these
tests (and travel).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages
open ResponseSwitch (Phase)
open scoped FastCol

/-- Private replay ports. -/
inductive Book
  /-- Late bank in Minus. -/
  | side
  /-- Early bank in Minus. -/
  | backup
  /-- Early bank in Main. -/
  | direct

variable [Scale] [Params] [Width]

namespace Book

abbrev hall : Book → Phase
  | .direct => .early
  | .side | .backup => .late

abbrev bank : Book → Phase
  | .direct | .backup => .early
  | .side => .late

abbrev crew (b : Book) := Crew.bank b.bank

abbrev take : (b : Book) → Dot (Cup b.hall).X → Dot (Qty b.crew).X
  | .direct, α => α.l
  | .backup, α => α.r.l
  | .side, α => α.l

abbrev retag : (b : Book) → Tags b.hall → Setting b.bank → Tags b.hall
  | .direct, t, s => (s, t.2)
  | .backup, t, s => (t.1, s, t.2.2)
  | .side, t, s => (s, t.2)

abbrev pour : (b : Book) → Dot (Cup b.hall).X → Dot (Qty b.crew).X → Dot (Cup b.hall).X
  | .direct, α, β => ⦗β, α.r⦘
  | .backup, α, β => ⦗α.l, β, α.r.r⦘
  | .side, α, β => ⦗β, α.r⦘

/-- Qualification for testing. -/
structure Clear (b : Book) (w : Dot (Weather b.hall).X) (f : Dot Fax.X)
    (β : Dot (Qty b.crew).X) : Prop where
  mute : Mute b.hall w.val
  faint : Faint f.val
  color : ∃ s, TrueColor b.crew s β.val

end Book

abbrev Sheet := Ultra fun i => (Width.panel i).Sheet

def sheet {a : Phase} (j : Ultra (Idx (.bank a))) : Sheet :=
  Ultra.mk fun i => (reprSeq j i).fst.sheet

omit [Scale] [Params] in
lemma represents_sheet {a} {j : Ultra (Idx (.bank a))} {j₀} (h : Represents j₀ j) :
    Represents (fun i => (j₀ i).fst.sheet) (sheet j) :=
  Ultra.mk_eq_mk.mpr ((Ultra.ev_eq h (represents_reprSeq j)).mono fun _ h => by rw [h])

/-- Private discrepancy tests. -/
class Private where
  test (b : Book) :
    Dot (Weather b.hall).X → Dot Fax.X → Dot (Qty b.crew).X → Sheet → 𝓡

open Private

variable [Gates] [Private]

/-- The private test protocol. At qualified inputs each test looks only
at its sheet of surveyed bank input and the fixed data (weather and flash
proxy); also minting a private lane looks only at its sheet of the setting
(at fixed weather and proxies). Includes near-internality requirements.
`zero` and `replay` are a consistency and a replacement guarantee.
All at tangent level. -/
class Medley : Prop where
  mintNI (a k) : NearlyInternalOn (fun x : Signs k × Dot Wax.X => (Gates.mint a k x.1).run x.2)
    { x | (Gates.mint a k x.1).Ok x.2.val }
  mint {a p} (j : Ultra (Idx (.bank p))) {s t : Setting p} {x y z} :
    (Gates.mint a (.bank p) s).At x y → (Gates.mint a (.bank p) t).At x z →
    ResponseSwitch.app s (sheet j) = ResponseSwitch.app t (sheet j) →
    cget y.val j = cget z.val j ∧ cget y.vel j = cget z.vel j
  ni (b : Book) : NearlyInternalOn
    (fun x : Dot (Weather b.hall).X × Dot Fax.X × Dot (Qty b.crew).X × Sheet =>
      test b x.1 x.2.1 x.2.2.1 x.2.2.2)
    { x | b.Clear x.1 x.2.1 x.2.2.1 }
  locality (b : Book) {w f β γ r} :
    b.Clear w f β → b.Clear w f γ →
    (∀ j, sheet j = r → cget β.val j = cget γ.val j ∧ cget β.vel j = cget γ.vel j) →
    test b w f β r = test b w f γ r
  zero (b : Book) {t w α f} :
    (Gates.flash b.hall t).At ⦗w, α⦘ f → ∀ r, test b w f (b.take α) r = 0
  replay (b : Book) {t w α f} {s : Setting b.bank} {β : Dot (Qty b.crew).X} :
    (Gates.flash b.hall t).At ⦗w, α⦘ f →
    TrueColor b.crew s β.val → (∀ r, test b w f β r = 0) →
    (Gates.flash b.hall (b.retag t s)).At ⦗w, b.pour α β⦘ f

/-! ## Additional departure credentials (sharp packets)

These aren't needed to run a private test; rather they attest that
issued packets meet the journaling requirement used along trips.
-/

open Filter

/-- Minted packets and (at zero visibility) signed emissions can
be journaled with tangents: use actual exposure proxy through
tangent and the sharper weather price through all sufficiently large budgets. -/
class Publisher : Prop where
  mint {a k s w f x y} :
    (Gates.mint a k s).At ⦗w, f, x.l⦘ y →
    (∃ p, Gates.expose.At ⦗w, p⦘ x) →
    (∀ᶠ t in atTop, Glint t w) → ∀ j, ChronologicalExpansion.Journal (cget y.val j, cget y.vel j)
  sign {w p x} :
    Gates.expose.At ⦗w, p⦘ x → w.r = 0 →
    (∀ᶠ t in atTop, Glint t w) → ∀ j, ChronologicalExpansion.Journal (cget x.r.val j, cget x.r.vel j)

end StableCascade.CapsuleExposure

end

end

end OAI.MathematicalPhysics.NavierStokes
