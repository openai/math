module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Needle

/-!
# Comparing removals across Sat arrows

For compatibility with switches and coefficients. To intertwine two
removal zigzags for the same needle, use the following data:

* α : Sat on retained slots, payable at the two **input** twists;
* f : induced Sat on input slots (compatible with projections);
* g : a second Sat on retained slots, payable at the two **output**
  twists, agreeing with α after relaxing.

In particular if α = g. In root-switch applications the two degrees
may be different (each actual twist difference, taking into account
the new-center pole pricing).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory


namespace WX

variable {C : Context} {W : WX C}

variable {n n' : W.Needle} {x y x' y' : W.Box}
variable {d e : W.T}

attribute [local instance_reducible] Γ
/-- To compare vertical components across a restriction,
it's enough to compare at components payable on both sides. -/
lemma Box.Fills.glide (s : x.Fills y) (t : x'.Fills y')
    (f : Sat x.slot x'.slot d) (g : Sat y.slot y'.slot e)
    (dLe : x.d + d ≤ x'.d) (eLe : y.d + e ≤ y'.d)
    (h : ∀ i j h₁ h₂, s.feeds.π.app i ≫ g.app i j h₂ =
      f.app i j h₁ ≫ t.feeds.π.app j) :
    s.hom ≫ g.Γ.app _ _ eLe = f.Γ.app _ _ dLe ≫ t.hom := by
  rw [Box.Fills.hom,Box.Fills.hom,Box.SendsG.hom_def,Box.SendsG.hom_def,
    Sat.Γ_app,Sat.Γ_app,← Functor.map_comp,← Functor.map_comp]
  apply congrArg
  rw [s.feeds.chart_eq, t.feeds.chart_eq, Category.assoc, g.pre,
    ← t.feeds.π.naturality, f.post_assoc]
  exact h ..


namespace Tray

/-- The Sat induced on a single cut. -/
private abbrev cutSat {a b : W.Tray} (f : Sat a.slot b.slot d) (p : Cut W.T) :
    Sat (a.cut p).slot (b.cut p).slot d :=
  f.qslot [p]

private lemma cutSat_app {a b : W.Tray} (f : Sat a.slot b.slot d) (p : Cut W.T)
    (s : a.Feeds (a.cut p)) (t : b.Feeds (b.cut p)) (i j h) :
    s.π.app i ≫ (cutSat f p).app i j h =
      f.app i j h ≫ t.π.app j := by
  rw [s.π_addCut, t.π_addCut]
  exact f.π_qslot ..

end Tray

namespace Needle.Pass

private lemma cover_app (p : n.Pass x y) (p' : n.Pass x' y')
    (f : Sat x.slot x'.slot d)
    (α : Sat y.slot y'.slot d)
    (sq : α.append p'.project.π = f.prepend p.project.π)
    (i j h) :
    p.cover.π.app i ≫ (Tray.cutSat α n.F).app i j h =
      f.app i j h ≫ p'.cover.π.app j := by
  have hs : p.project.π.app i ≫ f.app i j h = α.app i j h ≫ p'.project.π.app j :=
    congrArg (fun t => t.app i j h) sq.symm
  have := p.project.epi_app i
  rw [← cancel_epi (p.project.π.app i), ← Category.assoc _ (f.app ..), hs, Category.assoc,
    ← NatTrans.comp_app, p'.project.π_comp,
    ← Category.assoc, ← NatTrans.comp_app, p.project.π_comp]
  exact Tray.cutSat_app ..


/-- Sat comparison of removals.
Equality on the overlap is stated at components; for α=g no check.
-/
lemma glide (p : n.Pass x y) (p' : n'.Pass x' y') (same : n = n')
    (f : Sat x.slot x'.slot d)
    (α : Sat y.slot y'.slot d)
    (g : Sat y.slot y'.slot e)
    (dLe : x.d + d ≤ x'.d) (eLe : y.d + e ≤ y'.d)
    (sq : α.append p'.project.π = f.prepend p.project.π)
    (overlap : ∀ i j h₁ h₂, α.app i j h₁ = g.app i j h₂) :
    p.zig.Sq p'.zig (f.Γ.app _ _ dLe) (g.Γ.app _ _ eLe) := by
  subst n'
  have pd : x.d + n.P.val + d ≤ x'.d + n.P.val := by
    rw [add_right_comm]; exact add_le_add_left dLe _
  have pe : y.d + n.P.val + e ≤ y'.d + n.P.val := by
    rw [add_right_comm]; exact add_le_add_left eLe _
  let gate := Tray.cutSat α n.F
  let lock := Tray.cutSat g n.Z
  refine ⟨gate.Γ.app _ _ pd, α.Γ.app _ _ pd, lock.Γ.app _ _ pe, ?_, ?_, ?_, ?_⟩
  · exact p.toGate.glide p'.toGate f gate dLe pd (fun _ _ _ _ => cover_app p p' f α sq ..)
  · exact p.midGate.glide p'.midGate α gate pd pd (fun _ _ _ _ => Tray.cutSat_app ..)
  · exact p.midLock.glide p'.midLock α lock pd pe (fun i j h₁ h₂ => by
      rw [overlap i j h₁ h₂]; exact Tray.cutSat_app ..)
  · exact p.toLock.glide p'.toLock g lock eLe pe (fun _ _ _ _ => Tray.cutSat_app ..)

end Needle.Pass
end WX

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
