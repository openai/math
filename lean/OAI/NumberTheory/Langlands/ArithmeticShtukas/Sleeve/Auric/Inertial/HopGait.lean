module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Whirl
public import OAI.NumberTheory.Langlands.Reservoir.River.Sync
import OAI.NumberTheory.Langlands.TriCat.StableImage

/-! Lift motion in sync stations to a gait. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial

open LatticeModifications Emission Reservoir _root_.CategoryTheory DG River UpperHalfPlane
open scoped Water CloudYears

variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι} {A : ι → Cloud}
    {U : UFrame ι} [∀ i, QLinear (A i).C]
    {x : Auric K S A U} (X : x.Inertial)

variable {y : Auric K S A U} (Y : y.Inertial) {u v : Width}
local notation "P" => Sweep.Dial.price (x.dial u) I
local notation "Q" => Sweep.Dial.price (y.dial v) I

lemma gait
    {F : (x.port u).C.Obj ⥤ (y.port v).C.Obj}
    (ex : TriCat.Exact (C := (x.port u).C.triCat) (D := (y.port v).C.triCat) F)
    (r : Rings (X.ship.actor u) (Y.ship.actor v) Q F)
    {e} (s : (P).Sends Q F e) (he : e < 1 / 2)
    {c} (cn : 0 ≤ c) (bd : ∀ Z, (Q).mass (F.obj Z) ≤ c * (P).mass Z) :
    Gait (X.davit u) (Y.davit v) F := by
  let h := (X.ship.flotilla u).bay
  let j := (Y.ship.flotilla v).bay
  have hz := X.pos.slice I
  have hw := Y.pos.slice I
  let L := j.skin.incl (h.skin.inc ⋙ F) (fun Z =>
    r.sound h j hz hw ex cn bd Z.property)
  refine ⟨L, ?_, ?_, Nonempty.intro (Iso.refl _)⟩
  · intro A B C f g t
    apply (j.skin.display hw).exact.reflect_tri
    exact ex ((h.skin.display hz).exact t)
  · apply passes h j hz hw _ L (fun _ => Iso.refl _)
    exact (r.propels h j hz hw).passes ex s he cn bd

lemma whirls {π : (x.port u).C ⟶ (y.port v).C} {r : ℝ}
    (w : u ≤ v)
    (sync : Sync (X.ship.actor u) (Y.ship.actor v) π.h)
    (shows : (x.dial u).Shows (y.dial v) π r)
    (hangs : Hangs π)
    (fee : ∀ b, Y.fee v (π.obj b) = r * X.fee u b) : X.Whirls Y π r := by
  refine Whirls.make w ?_ shows hangs fee
  exact gait X Y π.exact (sync.rings _) (shows I).sends (by norm_num)
    (shows I).pos.le fun _ => ((shows I).mass _).le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial

end
