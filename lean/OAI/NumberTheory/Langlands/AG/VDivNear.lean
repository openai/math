module

public import OAI.NumberTheory.Langlands.AG.Parameter.ZarNear.Portico
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.Effective

/-!
# Vertical lines on a groupoid depend only on a neighbourhood

If we restrict to a space of objects locally covering near the
special locus, equivariant vertical lines don't change.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X U : Space k} {G : GD X}

namespace Parameter

def onChoices (t : Parameter G) (f : U ⟶ X) : Parameter (G.restrict f) where
  val u := t.val (f.app u)
  map φ u := by rw [t.map, f.naturality]
  inv h := t.inv (h.push (G.restrictMap f))

lemma choicesAway (t : Parameter G) (f : U ⟶ X) : (t.onChoices f).Away t f :=
  fun _ _ h => h

end Parameter

class VNearAPI (k : Type) [CommRing k] : Prop where
  bijective {X U : Space k} {G : GD X} {t : Parameter G} {f : U ⟶ X} :
    t.ZarNear f → Function.Bijective (VDiv.pull (G.restrictMap f) (t.choicesAway f))
  desc {X U : Space k} {G : GD X} {t : Parameter G} {f : U ⟶ X} :
    t.ZarNear f →
    ∀ (L : VLine t), let L' := L.pull (G.restrictMap f) (t.choicesAway f)
    ∀ s, L'.Extends s → L'.line.sheaf.Inv s → ∃ r, L.Extends r ∧ r.pull f = s

end OAI.NumberTheory.Langlands.AG
