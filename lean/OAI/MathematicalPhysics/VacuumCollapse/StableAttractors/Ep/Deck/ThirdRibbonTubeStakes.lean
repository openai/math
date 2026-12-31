module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom.Input
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeSheet

/-!
# Stakes and riggings

Interface for applying scaled geometry.

* `Ride` is the trajectory / seed input bundle for forward
  embedding estimates (through `Sheet`).
* `Stakes` adds back-map and on-axis alignment properties.
* Result `Rigged`: estimates on scaled geometry in a form
  convenient for deriving scaled metric, frame and PDE estimates;
  also comparison frame for matching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ribbon Filter Function Topology

variable [Epoch] {n : ℕ} (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed))

def backMap : ℋ (X n → X 4 → X 4) :=
  fun q => Rig.back A.c.s A.c.hi (emb D A σ q)

/-- Expansion of `Reed.draw`. -/
def tape : ℋ (X n → Tube) :=
  fun q => ⟨D.base A q, emb D A σ q, backMap D A σ q,
    ScaleGeom.frame A.c.s (D.base A q) (emb D A σ q)⟩

structure Stakes : Prop extends Ride D A σ where
  back (x : ℋ (X 4)) (hx : On A x) :
    UCAt ⊤ (uncurry (backMap D A σ)) (D.p, emb D A σ D.p x)
  left (x : ℋ (X 4)) (hx : On A x) :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x),
      backMap D A σ z.1 (emb D A σ z.1 z.2) = z.2)
  right (x : ℋ (X 4)) (hx : On A x) :
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, emb D A σ D.p x),
      emb D A σ z.1 (backMap D A σ z.1 z.2) = z.2)
  aligned (z : ℋ (ℝ × ℝ)) (hz : On A (axisPt z)) :
    Ev (∀ᶠ y : X n × (ℝ × ℝ) in 𝓝 (D.p, z),
      ScaleGeom.Aligned (ScaleGeom.hOf A.c.s (tape D A σ y.1)) (axisPt y.2))

structure Rigged : Prop where
  ready : ScaleGeom.Ready (D.test A) D.p (tape D A σ)
  approx : (D.test A).Fades D.p (fun q x =>
    let b := tape D A σ q
    let W := (jac ((D.L q).center A.c.center).chart (X.cons (x 3) Cyl.focus)).tp
    b.frm x - ScaleGeom.axFrame (ScaleGeom.gOf b x) (W 0) (W 2) (W 3))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck
