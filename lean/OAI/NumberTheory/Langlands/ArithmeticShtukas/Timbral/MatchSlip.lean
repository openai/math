module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Echo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Tabs
import OAI.NumberTheory.Langlands.Low.Door.GenOn
import OAI.NumberTheory.Langlands.Low.Door.Shape

/-! Receipt arithmetic on the annulus -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open CategoryTheory.Langlands

open Display Showroom LatticeModifications Filter
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable [GenericKit.{0}]
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p)) (m : Cabin)


abbrev Packet (X : (t.actor a m).N) := ∀ j, a.End → d.R.Gen (passT d.A m.V j X)

structure Slip {X : (t.actor a m).N} (x : t.Packet a m X) (size cost : ℝ) (u : (t.scene a m).act.Gen X) : Prop where
  on : (t.scene a m).act.door.GenOn u
  pay : rk u = size
  due : ∀ᶠ j in m.V.f, ∀ z, rk (x j z) = size
  ep (e) (he : 0 < e) (z : a.Ends m.J) (h : t.Valid) :
    gap ((t.scene a m).single.snap e fun j => x j (z j))
      ((washer a m h z).wash he (genRed e u)) ≤ e * cost
  ambient (e) (he : 0 < e) :
    gap ((t.scene a m).double.snap e fun j => x j.1 (a.trim j.2))
      (genRed e u) ≤ e * cost

namespace Slip
variable {t a m} {X Y : (t.actor a m).N}
variable {x : t.Packet a m X} {y : t.Packet a m Y}
variable {r s c c' : ℝ} {u : (t.scene a m).act.Gen X} {v : (t.scene a m).act.Gen Y}

lemma change (g : IsoA X Y) (hx : t.Slip a m x r c u)
    (eq : ∀ j z, y j z = d.R.runIso ((passT d.A m.V j).iso g) (x j z)) :
    t.Slip a m y r c ((t.scene a m).act.runIso g u) := by
  have on := hx.on.push g.hom
  refine ⟨on,((t.scene a m).act.rank_iso ..).trans hx.pay, ?_, ?_, ?_⟩
  · filter_upwards [hx.due] with j hj z
    rw [eq,d.R.rank_iso,hj]
  · intro e he z h
    refine (t.scene a m).single.gap_iso (fun j => x j (z j)) _ g
      (.of_forall fun _ => eq ..) (hx.ep _ he z h) ?_
    exact (washer a m h z).inc g.hom (hx.on e he) (on e he) ((t.scene a m).act.red_runIso ..).ge
  · intro e he
    exact (t.scene a m).double.gap_iso (fun j => x j.1 (a.trim j.2)) _ g
      (.of_forall fun _ => eq ..) (hx.ambient _ he) ((t.scene a m).act.red_runIso ..).ge

lemma pair (hx : t.Slip a m x r c u) (hy : t.Slip a m y s c' v) :
    t.Slip a m (X := X ⊗ₒ Y) (fun j z => d.R.mesh (x j z) (y j z))
      (r*s) (s*c + r*c') ((t.scene a m).act.mesh u v) := by
  have nop (j) (z) :
      d.R.mesh (x j z) (y j z) = d.R.runIso ((passT d.A m.V j).mul X Y)
        (d.R.mesh (x j z) (y j z)) := by
    change _ = ((gen _).map (d.R.F.map (aid _))).push _
    rw [AF.map_aid,AF.map_aid,Mor.aid_push]
  refine ⟨hx.on.tensor hy.on, ?_, ?_, ?_, ?_⟩
  · rw [Stage.rank_mesh, hx.pay, hy.pay]
  · filter_upwards [hx.due,hy.due] with j hx hy z
    rw [Stage.rank_mesh,hx,hy]
  · intro e he z h
    refine (t.scene a m).single.gap_mesh (fun j => x j (z j)) (fun j => y j (z j)) he
      (hx.due.mono fun _ h => h _) (hy.due.mono fun _ h => h _) _
      (.of_forall fun _ => nop ..) (hx.ep _ he z h) (hy.ep _ he z h) ?_
    rw [(t.scene a m).act.red_mesh _ _ he]
    have le := (washer a m h z).rectangle_le (hx.on _ he) (hy.on _ he)
    change ((Low.eval _ _).map (aid _)).push _ ≤ _ at le
    rw [AF.map_aid,Mor.aid_push] at le
    exact le
  · intro e he
    refine (t.scene a m).double.gap_mesh (fun j => x j.1 (a.trim j.2))
      (fun j => y j.1 (a.trim j.2)) he ?_ ?_ _
      (.of_forall fun _ => nop ..) (hx.ambient _ he) (hy.ambient _ he)
      ((t.scene a m).act.red_mesh _ _ he).ge
    · rw [UFrame.eventually_prod]
      exact hx.due.mono fun _ h => .of_forall fun _ => h _
    · rw [UFrame.eventually_prod]
      exact hy.due.mono fun _ h => .of_forall fun _ => h _

end Slip
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
