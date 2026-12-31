module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.UpSpec

/-!
# Extra gate smallness for far model comparison
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model

set_option autoImplicit false

public section

/-- Gate admits upgrade of the wide comparison. -/
class Chosen [Deck] : Prop where
  hlt : Deck.ref.G < 1
  win : Far.Model.Upgrade Deck.ref.G
  ref : ∃ Ymax, Deck.ref.G < Ymax ∧ Far.Ref 300 Deck.ref.h Ymax Deck.ref.hi

lemma trimRef {k h R T S} (r : Far.Ref k h R T) (hs : S ≤ T) :
    Far.Ref k h R S where
  cd x hx hy ht := r.cd x hx hy (ht.trans_le hs)
  dn x hx hy ht := r.dn x hx hy (ht.trans_le hs)
  vacuum x hx hy ht := r.vacuum x hx hy (ht.trans_le hs)
  bounds := r.bounds.imp fun _ hb =>
    ⟨hb.1, fun b z hy ht => hb.2 b z hy (ht.trans_le hs)⟩

lemma trim {B : Base} (h : @Chosen ⟨B⟩) {q} (hq : q ≤ B.hi) :
    @Chosen ⟨{ B with hi := q }⟩ :=
  @Chosen.mk (_) (@Chosen.hlt ⟨B⟩ h) (@Chosen.win ⟨B⟩ h)
    ((@Chosen.ref ⟨B⟩ h).imp fun _ hr => ⟨hr.1, trimRef hr.2 hq⟩)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model
