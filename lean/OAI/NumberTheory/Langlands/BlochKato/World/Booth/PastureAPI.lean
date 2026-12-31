module

public import OAI.NumberTheory.Langlands.BlochKato.World.Pasture
public import OAI.NumberTheory.Langlands.BlochKato.World.Spec
public import OAI.NumberTheory.Langlands.CAT0Projection

/-!
# Small system as a convex pool of arithmetic references

Consequences of Pasture. No winds or stabilized embeddings needed for
the basic pairing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open Analysis.Langlands

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  (b : W.Booth T) (i : Bool) (p : T.Bad)
variable (R : b.Room i p → W.Sea p.val → Prop)

def water : Set (W.Air p.val) :=
  {z | ∃ x ∈ (b.small i p).set, R x z.ref}

def Wet (a : W.mega.space.pred Mat.one) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ z ∈ b.water i p R, z.ref = W.spindrift p.val a t

variable [Fam.BasicAPI]

structure Pasture.Spring (h : Heat W.Ext) : Prop where
  far : (b.cart h).FarOK (b.small i p)
  paired {x} (hx : x ∈ (b.small i p).set) : ∃ z : W.Air p.val, R x z.ref
  symm {x} (hx : x ∈ (b.small i p).set)
      {z : W.Air p.val} (r : R x z.ref) (g : Sym) : R (g • x) (g • z).ref
  tensor {x y} (hx : x ∈ (b.small i p).set) (hy : y ∈ (b.small i p).set)
      {z w : W.Air p.val} (r : R x z.ref) (s : R y w.ref) (d : Apart x y) :
    R ((b.small i p).tensor x y) (z.tensor w).ref
  zero : R 0 (0 : W.Air p.val).ref
  wet_slot (P : Pack) {f : Age (C.G k)} (hp : 0 ≤ f) (fc : f.Compact)
      (wid : Age.H f < P.size)
      (u : W.fresh.space.pred Mat.one) (d : Apart P u) :
    b.Wet i p R (W.stage.slot P (.single 0 f.toProfile) ⊓ W.fresh.emb u)
  wet_sup {a b' : W.mega.space.pred Mat.one}
      (fa : W.stage.gauge 0 a ≠ ⊤) (fb : W.stage.gauge 0 b' ≠ ⊤)
      (hw : a ⊓ b' = ⊥) :
    b.Wet i p R a → b.Wet i p R b' → b.Wet i p R (a ⊔ b')
  project {x y : W.Air p.val} (hx : x ∈ b.water i p R) (d : Apart x y) :
    geoProj (b.water i p R) (x.tensor y) = x.tensor (geoProj (b.water i p R) y)
  isGeoProj (x) : IsGeoProj (b.water i p R) x (geoProj (b.water i p R) x)

class PastureAPI : Prop where
  spring {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
      {s : Stock E.R} {W : World C k B E r s} [HaveMarker] [E.Valid]
      {T : Surface (C.G k)} [LMS.CompletionTheory.{0}] [Fam.BasicAPI]
      {b : W.Booth T} {h : Heat W.Ext} (l : b.Lit h)
      {i : Bool} {p : T.Bad} {R} (t : b.Pasture i p R) :
    Pasture.Spring b i p R h

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
