module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Deck

/-!
# The ADM bridge

View a core approaching the anchor on a fixed spacetime shell. Keep the
core's vacuum data on both seam disks and extend to *smooth* vacuum data
on the entire two seam planes, approaching the two original anchor legs
(which need not themselves be smooth), with fixed static end. Out beyond
the bend the two extensions still coincide up to time reversal.

Do this on a whole family at once, continuously in the infinite-order
smooth topology and respecting the label equalities of the final rectangle.
Also report good metric control on lips at the two seams, for using
the same coordinates when setting up quiet development.
Compare PRS V.B, V.C, V.E.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Attach.Door
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace Bridge

structure MetricOn (k : ℕ∞ω) (g : V 4 → Mat 4 4) (U : Set (V 4)) : Prop where
  sliced (z) : z ∈ U → Sliced (g z)
  smooth (z) : z ∈ U → ContDiffAt ℝ k g z
  ricci (z) : z ∈ U → Coord.ricci g z = 0

structure Lip {X : Type} [TopologicalSpace X] (r : Raw X) (P : Pattern) (b : Bool)
    (U : Set (V 4)) : Prop where
  metric (x) : MetricOn ∞ (seam P b (r.g x)) U
  tends (x z) : z ∈ U → TendsCAt ∞ (𝓝 x) (fun y => seam P b (r.g y)) (seam P b (r.g x)) z
  pair (p q : Pair) : p b = q b →
    EqOn (seam P b (r.g (r.label p))) (seam P b (r.g (r.label q))) U

def tail (X : ℕ → Type) : Filter (Sigma X) := comap Sigma.fst atTop

structure Done (g : V 4 → Mat 4 4) (P : Pattern) (d : Legs)
    {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] (r : ∀ n, Raw (X n))
    (U : Bool → Set (V 4)) (f : Bool → Sigma X → Data) : Prop where
  isOpen (b) : IsOpen (U b)
  bottom (b y) : rad y ≤ 5 * P.B → tx 0 y ∈ U b
  old (b) : MetricOn (100 : ℕ) (seam P b g) (U b)
  lip : ∀ᶠ n in atTop, ∀ b, Lip (r n) P b (U b)
  conv (b) : TendsCOn (100 : ℕ) (tail X) (fun i => seam P b ((r i.1).g i.2)) (seam P b g) (U b)
  adm : ∀ᶠ n in atTop, FamilyADM (r n) P d.m d.R (fun b x => f b ⟨n, x⟩)
  tends (b) : TendsCOn (80 : ℕ) (tail X) (f b) (wing d b) univ

end Bridge

class BridgeAPI : Prop where
  build {g P d} (anchor : Anchor g) (leg : TwinLeg order g P d)
      {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] (r : ∀ n, Raw (X n))
      (ready : ∀ n, (r n).Ready (10 * P.B)) (ε : ℕ → ℝ) (small : Tendsto ε atTop (𝓝 0))
      (near : ∀ n, (r n).Near g (P.u / 2) (8 * P.B) (ε n)) :
    ∃ U f, Bridge.Done g P d r U f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
