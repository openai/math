module
public import OAI.NumberTheory.BSD.C03.Strong.Single
public import OAI.NumberTheory.BSD.C03.Strong.PlaceDiag
import OAI.NumberTheory.BSD.C03.Place.Link

/-!
# Place links for singleton transports
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

variable {A B : AC} [A.Tensor] [B.Tensor]
variable {F : Strong A B}

@[simp] theorem Strong.transport_barePlaceLink (v : Unit → A.BarePlace) (w : B.BarePlace) :
    F.transport.BarePlaceLink v w ↔ F.BarePlaceLink (v ()) w := by
  constructor
  · exact F.accompanies.barePlaceLink (fun _ => Map.BarePlaceLink.id _)
  · intro h
    exact {
      tendsto_n := by rw [h.n_eq]; exact tendsto_const_nhds
      twist t _ _ l := ⟨(l.desingle.tw h t).single, rfl⟩
    }

section
variable {v : A.BarePlace} {w : B.BarePlace}

theorem Map.BarePlaceLink.single (h : F.BarePlaceLink v w) :
    F.transport.BarePlaceLink (fun _ => v) w :=
  (Strong.transport_barePlaceLink _ _).mpr h

variable {X : A.Bundle} {x : B.Bundle}

namespace Map.Link
variable (l : F.Link X x) (h : F.BarePlaceLink v w) (t : ℝ)

theorem single_tw : (l.tw h t).single = l.single.tw h.single t :=
  Transport.Link.ext_fiber rfl

theorem single_red :
    (l.red h t).transport = F.transport.up (l.single.red h.single t) :=
  l.single.eq_up_red h.single t (h.proj t _)

theorem single_red_eq :
    l.single.red h.single t =
      F.transport.down (l.red h t).transport (fun _ => v.vol_R t X) :=
  Eq.symm (l.single.eq_red h.single t (h.proj t l.obj))

theorem single_red_relCut (U u) :
    (l.single.red h.single t).relCut U u ↔ (l.red h t).relCut (U ()) u := by
  rw [l.single_red_eq h t]; rfl

theorem single_red_cut (U) :
    (l.single.red h.single t).cut U = (l.red h t).cut (U ()) := by
  rw [l.single_red_eq h t]; rfl

end Map.Link
end

@[simp] theorem Strong.transport_placeLink (v : Unit → A.Place) (w : B.Place) :
    F.transport.PlaceLink v w ↔ F.PlaceLink (v ()) w := by
  constructor
  · exact F.accompanies.placeLink (fun _ => Map.PlaceLink.id _)
  · intro h
    refine ⟨h.bare.single, ?_⟩
    intro t X x l U u r
    exact (l.desingle.single_red_relCut h.bare t _ _).mpr (h.spec t _ r)

theorem Map.PlaceLink.single {v : A.Place} {w : B.Place} (h : F.PlaceLink v w) :
    F.transport.PlaceLink (fun _ => v) w :=
  (Strong.transport_placeLink _ _).mpr h

end OAI.NumberTheory.BSD.AC
