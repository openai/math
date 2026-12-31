module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.LampsAPI
public import OAI.NumberTheory.Langlands.BlochKato.SimGraph
public import OAI.NumberTheory.Langlands.BlochKato.World.Atmos

/-!
# Graph passage

At a single remote patch: a closed graph of similarities with arithmetic
references. Conditions used for the upper (CAT/hull) side of descent.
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

abbrev Room := (b.F.farScope i p).Room

abbrev _root_.OAI.NumberTheory.Langlands.BlochKato.World.Sea (W : World C k B E r s) (p : Nat.Primes) :=
  W.mega.Ref (W.spec p)

/-- Centered arithmetic reference ray through a unit predicate. -/
def _root_.OAI.NumberTheory.Langlands.BlochKato.World.spindrift (W : World C k B E r s) (p : Nat.Primes)
    (u : W.mega.space.pred Mat.one) (t : ℝ) : W.Sea p :=
  let x := W.mega.sun (W.spec p) u (t * logPrime p)
  shift x (-rk x)

def TalksTo (x : b.F) (u : W.mega.space.pred Mat.one)
    (R : b.Room i p → W.Sea p.val → Prop) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    R ((b.F.farScope i p).sun ((Square.Viewer.spark x).scale t))
      (W.spindrift p.val u t)

structure Pasture (R : b.Room i p → W.Sea p.val → Prop) : Prop
    extends SimGraph (logPrime p.val) R where
  convex : GeoConvex (relDom R)
  approx {x y} (h : R x y) :
    x ∈ closure ((b.F.farScope i p).pt '' {M | M.Far i p})
  ext (u : W.fresh.space.pred Mat.one) :
    b.TalksTo i p (b.viewer.bar u) (W.fresh.emb u) R
  test (P : Pack) {f : Age (C.G k)} (u : W.fresh.space.pred Mat.one)
      (pos : 0 ≤ f) (null : T.score.Null f) (width : Age.H f < P.size)
      (apart : Apart P u) :
    b.TalksTo i p (b.viewer.triangle i P f ⊔ b.viewer.bar u)
      ((⨆ n : ℕ, W.stage.slot P (.single 0 (f.trunc n).toProfile)) ⊓ W.fresh.emb u) R

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
