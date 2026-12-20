module

public import OAI.NumberTheory.BSD.C03.Strong.Form
import OAI.NumberTheory.BSD.C03.Strong.HN
public import OAI.NumberTheory.BSD.C03.Strong.Diag
public import OAI.NumberTheory.BSD.C03.Transport.Form
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Single

/-!
# Strong maps as transports from singleton families

This allows a common downstream treatment of limits and strong extensions.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology
namespace OAI.NumberTheory.BSD.AC

variable {A B : AC} [A.Tensor] [B.Tensor]
variable (F : Strong A B)

theorem ui_on_unit (u : Ultrafilter Unit) (X : Unit → A.Bundle) : UI u X :=
  Transport.Diag.ui u (fun _ => Strong.id A) (X := X ()) (Y := X) fun _ => .id _

theorem controlled_on_unit (u : Ultrafilter Unit) (X : Unit → A.C.Obj) : Controlled u X := by
  obtain ⟨Y, hY, a, ha⟩ := A.exists_cover (X ())
  exact Controlled.of_short
    (ui_on_unit u fun _ => .mkObj A _ (hY.sub a.ker)) (ui_on_unit u fun _ => .mkObj A Y hY)
    (fun _ => a.ker.incl) (fun _ => a)
    (fun _ => ⟨a.ker.incl_injective, a.ker.range_incl, ha⟩)

theorem Strong.single_prices (u : Ultrafilter Unit) {X : Unit → A.Bundle}
    {x : B.Bundle} (l : F.Link (X ()) x) :
    Prices u X x (fun U => l.fiber.cut (U ())) where
  law p := by
    rw [← Penalty.push_push, l.penalize_law]
    exact tendsto_const_nhds
  upper U r h := by
    have k (s) (hs : s < r) : (X ()).Good (U ()) ∧ s ≤ (X ()).price (U ()) :=
      (h s hs).exists.choose_spec
    obtain ⟨_, hs⟩ := exists_lt r
    have g := (k _ hs).1
    exact ⟨l.good g, (le_of_forall_lt_imp_le_of_dense fun _ ht => (k _ ht).2).trans_eq
      (l.price_of_good g).symm⟩
  criterion U h := by
    rw [l.price_of_good (h ())]
    exact iff_of_true ⟨l.good (h ()), tendsto_const_nhds⟩ ⟨ui_on_unit _ _, ui_on_unit _ _⟩

/-- Singleton transport attached to a strong map. -/
@[implicit_reducible] def Strong.transport : Transport (pure ()) (fun _ => A) B where
  stable := {
    unit := ui_on_unit _ _
    tens _ _ := ui_on_unit _ _
    sandwich _ _ _ _ _ _ := ui_on_unit _ _
    extn _ _ _ _ _ := ui_on_unit _ _
  }
  G := F.G.transport
  limit := F.G.transport_limit _
  admG _ := trivial
  C := F.C.transport
  admC := iff_of_true trivial (controlled_on_unit _ _)
  square := F.sq.transport
  monoidalSquare := F.sq.transport_monoidal F.monoidal_sq
  short l m n a b h :=
    l.desingle.map_short m.desingle n.desingle (h ())
  tendsto_degree l := by
    rw [F.toMap.degree_link l.desingle]
    exact tendsto_const_nhds
  free {X} _ {_} l := F.toMap.free_link l.desingle (X ()).free
  prices {X} _ _ l m h := F.single_prices _ (X := X)
    ⟨l.desingle, m.desingle, F.sq.transport_compat.mp h⟩

@[implicit_reducible]
def Strong.accompanies :
    F.transport.Accompanies F (fun _ => Strong.id A) where
  C := F.C.accompanies
  G := F.G.accompanies
  monoidalC := F.C.accompanies_monoidal
  monoidalG := F.G.accompanies_monoidal
  fits := F.sq.transport_fits
  ui _ := ui_on_unit _ _

@[implicit_reducible]
def Strong.accompaniesComp {E : AC} [E.Tensor] (H : Strong E A) :
    F.transport.Accompanies (F.comp H) (fun _ => H) :=
  F.accompanies.pre H

variable {F} {X Y : A.Bundle} {x y : B.Bundle}

@[implicit_reducible] def Map.Link.single (l : F.Link X x) :
    F.transport.Link (fun _ => X) x where
  obj := l.obj.transport
  fiber := l.fiber.transport
  comm := F.sq.transport_compat.mpr l.comm
  ui := ui_on_unit _ _

@[implicit_reducible] def Transport.Link.desingle {X : Unit → A.Bundle}
    (l : F.transport.Link X x) : F.Link (X ()) x where
  obj := Stage.Transport.Link.desingle l.obj
  fiber := Stage.Transport.Link.desingle l.fiber
  comm := F.sq.transport_compat.mp l.comm

theorem Strong.accompanies_compat (l : F.Link X x) :
    F.accompanies.Compat (fun _ => .id X) l l.single :=
  ⟨F.C.accompanies_compat _, F.G.accompanies_compat _⟩

namespace Map.Link
variable (l : F.Link X x) (m : F.Link Y y)

@[simp] theorem desingle_single : l.single.desingle = l := rfl

@[simp, acproj] theorem single_obj : l.single.obj = l.obj.transport := rfl
@[simp, acproj] theorem single_fiber : l.single.fiber = l.fiber.transport := rfl

@[simp] theorem single_map (f) : l.single.map m.single f = l.map m (f ()) := rfl

@[simp] theorem single_mapIso (f) : l.single.mapIso m.single f = l.mapIso m (f ()) := rfl

@[simp] theorem single_relHom (f f') :
    l.single.relHom m.single f f' ↔ l.relHom m (f ()) f' := .rfl

@[simp] theorem single_relIso (f f') :
    l.single.relIso m.single f f' ↔ l.relIso m (f ()) f' := .rfl

theorem single_recover {U u} (h : X.Good U) (r : l.fiber.relCut U u) :
    l.single.Recover (fun _ => U) u :=
  (F.accompanies_compat l).recover h (fun _ => id_cut _) r

@[simp] theorem single_recover_iff (U u) :
    l.single.Recover U u ↔ X.Good (U ()) ∧ l.fiber.relCut (U ()) u :=
  ⟨fun h => ⟨h.all (), h.rel⟩, fun h => l.single_recover h.1 h.2⟩

end Map.Link

namespace Transport.Link
variable {X : Unit → A.Bundle} (l : F.transport.Link X x)

@[simp] theorem single_desingle : l.desingle.single = l := rfl

@[acproj] theorem desingle_obj :
    l.desingle.obj = Stage.Transport.Link.desingle l.obj := rfl

@[acproj] theorem desingle_fiber :
    l.desingle.fiber = Stage.Transport.Link.desingle l.fiber := rfl

end Transport.Link

theorem Map.relForm.single {X x} {g : F.G.Link X x} {L l}
    (h : F.relForm g L l) : F.transport.relForm g.transport (fun _ => L) l :=
  ⟨h.link.single, rfl⟩

theorem Transport.relForm.desingle {X x} {g : F.transport.G.Link X x} {L l}
    (h : F.transport.relForm g L l) : F.relForm (Stage.Transport.Link.desingle g) (L ()) l := by
  have H := h.link.desingle.form
  rw [Form.bundle_form, Form.bundle_form] at H
  exact H

@[simp] theorem Strong.transport_relForm {X x} (g : F.G.Link X x) (L l) :
    F.transport.relForm g.transport L l ↔ F.relForm g (L ()) l :=
  ⟨fun h => h.desingle, fun h => h.single⟩

namespace Strong

theorem onto_transport
    (hu : F.transport.G.Ultra (pure ())) (hl : ∀ x, ∃ X, Nonempty (F.Link X x)) :
    F.transport.IsOnto where
  ultra := hu
  lift x := by
    obtain ⟨X, ⟨l⟩⟩ := hl x
    exact ⟨_, ⟨l.single⟩⟩
  lift_recover {X x} l {s} h := by
    obtain ⟨S, rfl⟩ := hu.cut_surj l.fiber s
    exact ⟨S, l.desingle.single_recover (l.desingle.good_iff.mp h) rfl⟩

instance : (id A).transport.IsOnto :=
  onto_transport (AddFun.id_ultra ..) (fun x => ⟨_, ⟨.id x⟩⟩)

end Strong

end OAI.NumberTheory.BSD.AC
