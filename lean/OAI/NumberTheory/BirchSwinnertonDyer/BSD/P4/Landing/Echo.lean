module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Eye.Eye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Vent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Round
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Eye.Lark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Gravel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PortLane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Gauge

/-!
# The star readings annihilate the binomial product
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Sound Shore Depth Log

open Eye Rect Backdrop
open P3.Raw

variable {B : Basin} (g : B.Gravel) (Y : Primary) (p : Nat.Primes)
  (a : B.Coast) {cabin : Cabin B.toContext} (e : cabin.Seats a) (I : Slab) (r : ℝ)

namespace Echo

local notation "D" => nominal B.toContext

abbrev spike (c : Rect.Caps) := ((D).legging Y a.val I r c).raw
abbrev stone := (D).stepZ Y a.val I

abbrev eyes : (B.buoy Y a).Mobile p where
  buoyant := B.lights Y p a
  roll := e.roll Y p

abbrev step (c : Rect.Caps) : (spike Y a I r c).rational ⟶ (stone Y a I).rational :=
  (D).stepMap Y a.val I r c

lemma here : Here B.toContext a.val.face := a.property.1

abbrev facet : (stone Y a I).rational ⟶ ((B.buoy Y a).step I.lo I.hi).rational :=
  ((D).gaugeQ Y (here a) I).hom

lemma low {c : Rect.Caps} (e : 0 ≤ c) :
    ((D).legInc Y a.val I r 0 c).rational ≫ step Y a I r c = step Y a I r 0 :=
  (D).legInc_stepMap Y a.val I r e

lemma high (k : I.lo ≤ I.hi) {c : Rect.Caps}
    (hc : ((B.buoy Y a).X r).High c) :
    pinRead (B.buoyPilot Y a) k r hc =
      ((D).legRes Y a.val I r c).rational ≫ step Y a I r c ≫ facet Y a I :=
  ((D).see_gaugeQ Y (here a) I k r hc).symm.trans
    ((D).legRes_stepMap_assoc Y a.val I r hc _).symm

open Wide

private lemma wave_turn {C : Type*} [Category* C] [Abelian C]
    [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
    {Z : Band C} (f : Z ⟶ Z) (h : f.Allows 0 0)
    {W : C} (i : Z.L ⟶ W) (x : W ⟶ W)
    (e : i ≫ x = f.mapL ≫ i) :
    f.mapJ h ≫ Z.jetι 0 ≫ i = (Z.jetι 0 ≫ i) ≫ x := by
  rw [assoc,e,f.jetι_mapL_assoc h]

lemma star_kills {q : ℕ} (lo : 0 ≤ I.lo) (hi : I.hi ≤ Local.grid p q)
    (k : I.lo ≤ I.hi) :
    (singer (B.buoyPilot Y a) k (g.star Y p a) 0).Kills q Y.height := by
  intro r
  refine Eye.choral _ _ lo _ _ (fun d => ?_)
  obtain ⟨J,h⟩ := Eye.findPose (B.buoy Y a).toShore r ((g.seats a).reel Y I r p lo hi d)
  obtain ⟨M,mult,van,v,play⟩ := h (J.trivial p) J.high
  exact Eye.mute (J:=J) (high Y a I r k J.high) van v
    (fun n j => (g.seats a).covers.turnJ Y r p n.unop j 0)
    (fun n j => wave_turn _ _ _ _ ((g.seats a).waveι_roll Y p j r n))
    play

end Echo

lemma resonant_star : Resonant (B.buoyPilot Y a) (g.star Y p a) Y.height :=
  fun {_ _} k {_} lo hi => Echo.star_kills g Y p a ⟨_,_⟩ lo hi k

section
open Splice
variable {R : Realization} {J : Type} [Fintype J] {X : J → Calm R} {Z : Calm R}
  {u : ∀ j, (X j).Mobile p} {v : Z.Mobile p}
  {x : ∀ j, (X j).QPilot} {z : Z.QPilot}

private lemma remix {dly : ℕ} (b : Retinue X Z)
    (f : ∀ j, Calm.Fits (b.u j) 0)
    (l : ∀ j, Calm.Legal (x j) z (b.u j))
    (h : (b.image (Calm.swollen R p)).Plays (fun j => (u j).slot 0) (v.slot 0))
    (g : ∀ j, Resonant (x j) (u j) dly) : Resonant z v dly := by
  intro s t k q lo hi
  refine h.kills fun j => ?_
  have e : (b.u j).carry.Spends (pdepth p 0) (pdepth p 0) :=
    fun _ => (f j).carry_allows (by simp)
  exact (singer_cross k (l j) (u j) v e).symm ▸ (g j k lo hi).post _

end

variable (D : Design)

lemma resonant_hub (n : ℤ) :
    Resonant (B.hubPilot D Y n) (g.hub Y p D n) Y.height :=
  remix p (B.squad D Y n) (B.fits_give D Y) (B.legal_give D Y) (g.hub_plays Y p D n 0)
    fun _ => resonant_star ..

lemma resonant_harbor (k : ℕ) (n : ℤ) :
    Resonant (B.harborPilot D Y k n) (g.harbor Y p D k n) Y.height :=
  remix p (Calm.squad _) (Calm.fits_ι _) (B.legal_ι D Y k)
    (g.harbor_plays Y p D k n 0) fun _ => resonant_star ..

lemma resonant_lane (n : ℤ) :
    Resonant (B.lanePilot Y n) (g.lane Y p n) Y.height :=
  resonant_hub ..

lemma resonant_pier (k : ℕ) (n : ℤ) :
    Resonant (B.pierPilot Y k n) (g.pier Y p k n) Y.height :=
  resonant_harbor ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
