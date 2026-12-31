module

public import OAI.Geometry.PlaneColoring.Sixfold.Wheel.SingleSlotFan
import OAI.Geometry.PlaneColoring.Fan.OrdinaryReadings
import OAI.Geometry.PlaneColoring.Fan.Position

/-!
# The ordinary and regular phase clauses
-/

open OAI.Tactic

public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Wheel

open FiniteModel Fan Words

namespace Trial

variable {l : Lot} {i : Ix} (T : Trial l i)

lemma point_rim {d : D} (hd : d.ok l) :
    T.m.point () (rootV.step d) = T.x + ray (T.f.angle d) :=
  T.m.point_step () (by unfold V.safe V.safeAt SafeCoeff; decide) hd

private lemma ordinary {d : D} (ho : T.data.ord () d.j) :
    T.H.Ordinary T.m.base (T.f.phase d.j).α := by
  rw [← T.m.point_root ()]
  exact ho

private lemma regular {d : D} {t : Bool} {p : Palette}
    (hr : T.data.reg () d.j) (hp : T.m.rail () rootV d t p) :
    T.H.M (T.x + ray (T.f.angle d)) = p := by
  obtain ⟨_,w,(hw : T.H.plot T.x (T.f.phase d.j).α w),_⟩ := hr
  change Cluster T.H T.x ((T.f.phase d.j).α + d.k.toNat) t p at hp
  rw [cluster_iff_nat, (T.H.plot T.x).cl_singleton hw] at hp
  obtain ⟨_, rfl, rfl⟩ := hp
  have h := (T.H.plot_int T.x hw d.k.toNat).eq
  push_cast at h
  exact h

lemma data_rules : DataRules T.data where
  prev := T.m.rules
  six _ := by
    change 6 ≤ (T.H.M T.x).card
    rw [T.full]; decide
  ord_Y d u c hd _ ho h := by
    have both := T.m.ordinaryY hd (T.ordinary ho) c h
    cases u
    exact both.1
    exact both.2
  ord_H d u c hd _ ho h := by
    have both := T.m.ordinaryH hd (T.ordinary ho) c h
    cases u
    exact both.1
    exact both.2
  ord_R d p hd _ ho := T.m.ordinaryR hd (T.ordinary ho) p
  reg_rail d t u c _ hr := by
    rintro ⟨p,hp,hc⟩ q hq
    rwa [← T.regular hr hq, T.regular hr hp]
  reg_junction d t c hd _ hr hm p hp := by
    rw [← T.regular hr hp, ← T.point_rim hd]
    exact hm
