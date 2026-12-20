module
public import OAI.NumberTheory.EllipticRank.Low.Facet
public import OAI.NumberTheory.EllipticRank.Low.Shards

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

namespace Facet
variable {b} {p : b.P} {X Y : b.Q.H.Obj}
  (h : b.Facet p a X) (k : b.Facet p c Y)

def into (U : X.Sub) : h.obj.Sub :=
  h.lit.unpack (h.plate.image U) _ (b.hit_melt (h.lit.has _))

theorem match_into (U : X.Sub) : h.gate.Matches U (h.into U) :=
  h.test.mpr (h.lit.match_unpack _ _ (b.hit_melt (h.lit.has _)))

@[legal] theorem legal_into : Legal (@into b) := by
  legal_intro I a ha p hp X hX h hh U hU
  change Plot (fun i => b.melt (a := a i) (p i) ((h i).plate.image (U i)).zone)
  legal

def face (F : X ⟶ₕ Y) : h.high.obj ⟶ₕ k.high.obj :=
  k.plate.hom.comp (F.comp h.plate.symm.hom)

@[legal] theorem legal_face : Legal (@face b) := by unfold face; legal

def down (F : X ⟶ₕ Y) : h.obj ⟶ₕ k.obj :=
  h.lit.restore k.lit (h.face k F) _ (b.hit_melt ((h.lit.prod k.lit).has _))

theorem maps_down (F : X ⟶ₕ Y) : h.gate.Maps k.gate F (h.down k F) := by
  have g : h.lit.gate.Maps k.lit.gate (h.face k F) (h.down k F) :=
    h.lit.maps_restore k.lit _ _ _
  have eq : k.plate.symm.hom.comp ((h.face k F).comp h.plate.hom) = F := by
    ext; simp [face]
  have r := k.maps_symm.comp (g.comp h.maps_plate)
  rwa [eq,Hom.id_comp,Hom.comp_id] at r

@[legal] theorem legal_down : Legal (@down b) := by
  legal_intro I a ha c hc p hp X hX Y hY h hh k hk F hF
  change Plot (fun i => b.melt (a := Knobs.prod (a i) (c i)) (p i)
    (((h i).face (k i) (F i)).graph.zone))
  legal

end Facet
end Booth
