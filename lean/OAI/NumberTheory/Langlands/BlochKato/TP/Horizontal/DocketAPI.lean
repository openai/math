module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Nano
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.Leg
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.MarkerPass.Verse
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.YLease
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Pins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Taxed

/-!
# Horizontal docket interface
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Aura Pixel MUL ED CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- A leg between the marker tails at a postcard.

The parameters for a single leg need not be chosen compatibly
over pairs or over depths.
-/
structure DocketAPI (R : Rates K) : Prop where
  leg {A : Aura K} (h : A.Shines R) {I : Batch} (q : QBatch I)
    {l : LieQuotient K} {S : Finset (Place ℚ)}
    (ne : S.Nonempty) (tax : Taxed l S)
    {M : Fleet (A.dust I).X}
    (lease : YLease h.toStageLights q l S M)
    (one : ∀ {x y E u} (t : Envoy S x y E u), M.move (fun _ => 1) x y E u =
      (1 : Fabric.Op (A.dust I).X (A.dust I).X _ 0).pay t.fee_nonneg)
    {d : Type} [Fintype d] {χ : Chime K d} (r : A.Rink R χ) (pin : Pins r I S)
    (fits : ∀ {x p}, r.active x → OnPitch χ p → ∀ L, (pin x p L).Fits)
    (read : CriticalRead h q r pin)
    {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
    {T : Rotor K p J} (sound : T.Sound) (lesser : T.Lesser l)
    {pm} (pass : MarkerPass χ T.X pm)
    (L : r.lamp.Slides I)
    {x y} (hx : r.active x) (hy : r.active y) (xy : x ≠ y) {e} (post : Postcard e)
    {i j s : HB I} (hi : 1 ≤ i) (hj : 1 ≤ j) (hs : Pico 1 s)
    {u a} {f : (A.dust I).X.Op (A.dust I).X (edge x y e) u}
    (rel : f.Relay a) (paid : a ≤ pike S y j) :
    Leg S (M.roll T) x y e (-pike S x s) f
      (fun k => (pin x (pm k) L).tail i)
      (fun k => (pin y (pm k) L).tail j)

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
