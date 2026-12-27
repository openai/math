module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Weft.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.BuildProof

/-!
# Constructing nets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Radial
open scoped Classical

universe v u

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {I : Type} [Fintype I]

namespace Net

lemma law_of_consequence (D : Geometry I X) (w : Edge I → ℝ → ℝ → LM I (End X))
    (h : ∀ t s, Consequence.{v,u} t s → Term.eval D.cut w t = Term.eval D.cut w s) :
    Law D w := by
  exact law_of_consequence_impl D w h

/-- Construct a net by verifying all term equations valid in a given universe pair. -/
def build (D : Geometry I X) (w : Edge I → ℝ → ℝ → LM I (End X))
    (h : ∀ t s, Consequence.{v,u} t s → Term.eval D.cut w t = Term.eval D.cut w s) : Net I X :=
  ofLaw D w (law_of_consequence D w h)

variable (D : Geometry I X) (w : Edge I → ℝ → ℝ → LM I (End X))
variable (h : ∀ t s, Consequence.{v,u} t s → Term.eval D.cut w t = Term.eval D.cut w s)

lemma build_geometry : (build D w h).toGeometry = D := rfl
lemma build_wr : (build D w h).wr = w := rfl
lemma build_eval : (build D w h).eval = Term.eval D.cut w := rfl

end Net

namespace Weft

variable [Length.Complete C] {G : Grid (End X)}
variable (W : Weft G) (F : G.Frame I)

lemma netLaw : Net.Law F.geo (W.w F) := by
  exact netLaw_impl W F

/-- The actual net on a configuration, obtained from the full seam system.
Each rewrite is the corresponding pair operator extended to the configuration. -/
def net : Net I X :=
  Net.ofLaw _ _ (netLaw W F)

lemma net_geo : (W.net F).toGeometry = F.geo := rfl

lemma net_w : (W.net F).wr = W.w F := rfl

lemma net_wr (e r a) :
    (W.net F).wr e r a = onAxes e.emb ((W.slot (F.along e.emb) r).write false a) :=
  rfl

lemma net_wr_edge (e r a) :
    (W.net F).wr (edge e) r a = onAxes e ((W.slot (F.along e) r).write false a) := by
  rw [net_wr, emb_edge]

end Weft

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
