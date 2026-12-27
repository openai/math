module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Star
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PortLane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinRig

/-!
# All prices on the endpoint lanes
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open Shore P3.Stars Rope

variable {I : Type} {u v : I → ℝ} {fixed : Prop}
variable {D : I → Design} {n : I → ℤ} {k : I → ℕ}

lemma Slice.Test.Control.buoy_seaworthy {C : Context} {a : I → C.Coast}
    (h : Control u v a) (mv : Poly u v) (fg : fixed → Control u 0 a) (Y : Primary) :
    Seaworthy u (fun i => C.buoyPilot Y (a i)) C.rate fixed := by
  obtain ⟨w,⟨p,l⟩,g⟩ := (((boost_poly u).and (boost_lin u)).and mv.boost).exists
  exact ((h.rock_ctrl l.poly g).seaworthy Y (fun f => (fg f).rock_geo)).mono p

namespace TierRig
variable (h : TierRig u v D k n)
include h

lemma for_log (g : Window.Control 0 (fun i => (D i).P.window (k i))) :
    TierRig u (ell ∘ u) D k n :=
  ⟨.log _,g.mono (.const ..),h.lane⟩

variable (B : Basin) (Y : Primary)

lemma cold_land (g : Window.Control 0 (fun i => (D i).P.window (k i)))
    (x : ∀ i, Center (n i)) :
    Slice.Test.Control u 0 (fun i => B.land ((D i).P.cell (k i) (n i) (x i))) := by
  suffices Slice.Test.Control u 0 (fun i => (D i).P.cell (k i) (n i) (x i)) from this.rename _
  exact .of_leaf (h.cell x).card (g.comp Sigma.fst)


lemma spurs_cargo (fg : fixed → Window.Control 0 (fun i => (D i).P.window (k i))) :
    Cargo (fun x : Spots n => u x.1)
      (fun x => B.spurPilot (D x.1) Y (k x.1) x.2) B.rate fixed :=
  let h' := h.comp (fun x : Spots n => x.1)
  ((h'.land B (fun x => x.2)).buoy_seaworthy h'.slow
    (fun f => h'.cold_land B ((fg f).comp _) _) Y).here

lemma cargo (fg : fixed → Window.Control 0 (fun i => (D i).P.window (k i))) :
    Cargo u (fun i => B.harborPilot (D i) Y (k i) (n i)) B.rate fixed :=
  .of_sponsor (h.harbor_tame B Y)
    (fun f => Width.tight_ell ((h.for_log (fg f)).harbor_width B Y))
    (fun w => ⟨{
      J := fun i => Center (n i)
      X := fun i j => (B.spur (D i) Y (k i) j).toShore
      p := fun i j => B.spurPilot (D i) Y (k i) j
      cover := fun i => B.tierCover (D i) Y (k i) (n i) w
      place := fun _ => rfl
      respects := fun i j => (B.legal_ι (D i) Y (k i) j).deck
      check := h.check B Y _
      firm := fun f => (h.for_log (fg f)).firm B Y _
      cargo := h.spurs_cargo B Y fg
    }⟩)

end TierRig

namespace LaneRig
variable (h : LaneRig u v D n)
include h

lemma for_log (g : Design.Control 0 D) :
    LaneRig u (ell ∘ u) D n :=
  ⟨.log _,g.mono (.const ..),h.lane⟩

lemma cargo (B : Basin) (Y : Primary) (fg : fixed → Design.Control 0 D) :
    Cargo u (fun i => B.hubPilot (D i) Y (n i)) B.rate fixed :=
  .of_sponsor (h.hub_tame B Y)
    (fun f => Width.tight_ell ((h.for_log (fg f)).hub_width B Y))
    (fun w => ⟨{
      J := fun i => Center (n i)
      X := fun i j => (B.spur (D i) Y 0 j).toShore
      p := fun i j => B.spurPilot (D i) Y 0 j
      cover := fun i => B.hubCover (D i) Y (n i) w
      place := fun _ => rfl
      respects := fun i j => (B.legal_give (D i) Y j).deck
      check := h.check B Y _
      firm := fun f => (h.for_log (fg f)).firm B Y _
      cargo := h.tier.spurs_cargo B Y (fun f => (fg f).window)
    }⟩)


lemma seaworthy (B : Basin) (Y : Primary) (fg : fixed → Design.Control 0 D) :
    Seaworthy u (fun i => B.hubPilot (D i) Y (n i)) B.rate fixed := by
  intro J w s e
  have k := h.comp s
  obtain ⟨z,⟨p,l⟩,b⟩ := (((boost_poly w).and (boost_lin w)).and (e.trans k.slow).boost).exists

  have a : LaneRig z z (D ∘ s) (n ∘ s) :=
    ⟨.diagonal _,k.design.mono b,k.lane.mono (l.poly.trans e)⟩
  exact (a.cargo B Y (fun f => (fg f).comp s)).weaken p l.poly

end LaneRig


namespace Basin
variable (B : Basin) (D : Design) (Y : Primary)

lemma seaworthy_hub :
    Seaworthy (fun n : ℤ => n) (B.hubPilot D Y) B.rate True :=
  (LaneRig.fixed (n:=id) (.log _) D (.refl _)).seaworthy B Y (fun _ => .const ..)

lemma seaworthy_harbor (k : ℕ) :
    Seaworthy (fun n : ℤ => n) (B.harborPilot D Y k) B.rate True := by
  intro J w s e
  exact (TierRig.fixed (.log w) D k (n:=s) e).cargo B Y (fun _ => .const ..)

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
