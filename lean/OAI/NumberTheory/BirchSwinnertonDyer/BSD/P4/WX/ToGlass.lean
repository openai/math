module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WindowSteps

/-!
# Leg model at Glass

Moving raw scan to the identity-changed model; slice frames
after any Glass change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {C : Context} {W V U : WX C}

variable {x : W.α → Wrd W.I}

lemma raw_eq : W.rawX x = W.XG (.clear _) x := (W.XG_clear x).symm

def movedScan (hx : W.Valid x) {X : Room C.R W.B W.dial} (e : W.rawX x = X) :
    Model.LegScan X x :=
  e ▸ rawScan hx

lemma moved_layer (hx : W.Valid x) {X : Room C.R W.B W.dial} (e : W.rawX x = X) :
    C.model.Layered (movedScan hx e) := by
  subst X; exact rawLayer hx

noncomputable opaque scanPack (hx : W.Valid x) :
    {F : Model.LegScan (W.XG (.clear _) x) x // F = movedScan hx raw_eq} :=
  ⟨_, rfl⟩

end BSD.P4.WX

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat LegTwist

variable {C : Context} (W : WX C) (g : Glass C.R) {x : W.α → Wrd W.I}

lemma framePush (hx : W.Valid x) :
    SliceFrame (RΓ (W.XG g x)) (W.margins hx) (W.margins hx) FrameRule := by
  rw [XG_def]
  intro l
  exact IsFrame.push (X := (LegTwist.slice l).functor ⋙ W.X x)
    (Obj.change (g.pushVP W)) (W.frame hx l)

variable {W g}

lemma acyclicPush (k : g.Over) {ps}
    (h : SlotAcyclic (RΓ (W.XG g x)) ps) :
    SlotAcyclic (RΓ (W.XG (g.trans k) x)) ps := by
  rw [XG_trans]
  exact h.push _

lemma adjustPush (k : g.Over) (h : Adjustable (RΓ (W.XG g x))) :
    Adjustable (RΓ (W.XG (g.trans k) x)) := by
  intro i l d
  obtain ⟨p, h, e⟩ := h i l d
  exact ⟨_, h, acyclicPush k e⟩

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
