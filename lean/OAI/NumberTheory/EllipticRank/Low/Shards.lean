module
public import OAI.NumberTheory.EllipticRank.Low.Direct

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Lamp

variable {b : Booth} {ℓ : Lamp b} {a c : b.W}
variable {U : ℓ.H.Zone (core a)} {u : ℓ.L.Zone a}
variable {V : ℓ.H.Zone (core c)} {v : ℓ.L.Zone c}
variable {X : Band ℓ.H (core a)} {x : Band ℓ.L a}
variable {Y : Band ℓ.H (core c)} {y : Band ℓ.L c}

namespace Lit

abbrev unpack (i : ℓ.Lit X x) (W : X.obj.Sub) (w : ℓ.L.Zone a)
    (e : ℓ.Hit W.zone w) : x.obj.Sub :=
  ⟨w,i.d.le e W.lo,e.le i.n W.hi⟩

@[legal] theorem legal_unpack : Legal (@unpack b ℓ) := by unfold unpack; legal

theorem match_unpack (i : ℓ.Lit X x) (W : X.obj.Sub) (w : ℓ.L.Zone a)
    (e : ℓ.Hit W.zone w) : i.gate.Matches W (i.unpack W w e) :=
  i.test.mpr e

variable (i : ℓ.Lit X x) (j : ℓ.Lit Y y) (F : X.obj ⟶ₕ Y.obj)
    (w : ℓ.L.Zone (Knobs.prod a c)) (e : ℓ.Hit F.graph.zone w)

theorem match_graph :
    (i.gate.prod j.gate).Matches F.graph ((i.prod j).unpack F.graph w e) := by
  rw [i.gate_prod j]
  exact (i.prod j).match_unpack _ _ e

def restore : x.obj ⟶ₕ y.obj :=
  ⟨(i.prod j).unpack F.graph w e, (i.match_graph j F w e).is_graph⟩

theorem maps_restore : i.gate.Maps j.gate F (i.restore j F w e) :=
  Portal.Matches.maps (i.match_graph j F w e)

@[legal] theorem legal_restore : Legal (@restore b ℓ) := by
  unfold restore Band.product; legal

theorem restore_zone : (i.restore j F w e).graph.zone = w := rfl

end Lit
end Lamp
