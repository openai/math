module

public import OAI.NumberTheory.EllipticRank.FineBooth.Toll
public import OAI.NumberTheory.RankCircuits.Tunnel.Witness
public import OAI.NumberTheory.RankCircuits.VF.RichRegion

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA Growth ScaleSeq Arena Square HX HX.Obj VF

set_option synthInstance.maxSize 4096
variable {z : Archive} [PlaceAPI]

open Tunnel

theorem penalty_toll [Rails] {J : NSA.Obj.{3}} {X : J → Slate z} (h : Richly X)
    (b : ∀ j, (X j).box amplitude) :
    Penalty (fun j => toll (X j)) := by
  have f : Penalty (fun j => highCost z (X j)) :=
    Region.penalty_charge (r := fun _ => z.hReg low0_low) (by rich) h
  have t : Penalty (fun j => min (z.main.G.res (Q 10)) (highCost z (X j))) := by rich
  exact t.coarsen (by trop) (fun j => by rtrop only [z.highCost_floor ((b j).fits (by trop))])

@[trop_unfold] abbrev weight := (S.res (Q 2080)) ^ 2

def stake (x : (V z).Pt) (X : Slate z) (y : (V z).Pt) :=
  toll X + weight * (x.d y) ^ 2

theorem penalty_stake [Rails] {J : NSA.Obj.{3}} {x y : J → (V z).Pt} {X : J → Slate z}
    (l : Richly x) (u : Richly X) (v : Richly y)
    (b : ∀ j, (X j).box amplitude) :
    Penalty (fun j => stake (x j) (X j) (y j)) := by
  have := penalty_toll u b
  unfold stake
  rich

def Minimizes (x : (V z).Pt) (X : Slate z) :=
  X.box amplitude ∧ ∃ y, (V z).Projects X y ∧ ∀ Y : Slate z, Y.box amplitude →
    ∀ w, (V z).Projects Y w → stake x X y ≤ stake x Y w

theorem reserve_exists [Rails] {I : NSA.Obj.{0}} [Testable I] (x : I → (V z).Pt) (l : Legal x) :
    ∃ X : I → Slate z, Legal X ∧ ∀ i, Minimizes (x i) (X i) := by
  obtain ⟨k,lo,hi,fine⟩ := Grain.exists_fine z.main.G (-amplitude) amplitude
    z.main.G.v⁻¹ (ab:=by trop) (p:=by trop)
  have box {X : Slate z} (o : X.On k) : X.box amplitude := by
    have b := o.within; rw [lo,hi] at b; exact b
  obtain ⟨X,g,opt⟩ :=
    (Flag.stocked_on (fun _ : I => z.main.X hiSlot) (fun _ => k)).min
      (fun i X => stake (x i) X.1 ((V z).project X.1 ((box X.2).fits (by trop)))) (by
        intro J u hu X hX
        exact penalty_stake (by rich) (by rich) (by rich) (fun j => box (X j).2))
  refine ⟨fun i => (X i).1,by legal,fun i =>
    ⟨box (X i).2,_,(V z).projects_project _ ((box (X i).2).fits (by trop)),?_⟩⟩
  intro Y b w p
  let a := z.hReg low0_low
  obtain ⟨r,m⟩ := k.exists_pick_cut Y a.expense
  have wb : Y.Within k.lo k.hi := by rw [lo,hi]; exact b
  refine (opt i ⟨Y.round r,Y.round_on r⟩).trans ?_
  dsimp only
  rw [(V z).project_round (hx:=p.fits) wb r (by trop) fine,p.eq]
  have j : highCost z (Y.round r) ≤ highCost z Y := by
    change a.charge (Y.round r) ≤ a.charge Y
    rw [Region.charge_eq,Region.charge_eq]
    exact wb.round_lift_le r _ m
  exact add_le_add (toll_mono j) le_rfl
