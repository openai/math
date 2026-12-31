module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Plan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterMeter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLobby

/-!
# Staged solves: the calendar

* The two stands correspond to the two years of a `Mileage`.
* Each occupied stand supplies its annual stage, i.e., scalar knobs and
  the lobby of geometries.
* Each leaf uses the key and the staff for its own year.
* We grade over an arbitrary finite alphabet. The letters include
  stamps, used to price the expansions, and can include additional
  indeterminates. There is also a canonical (minimal) alphabet
  consisting just of all the stamps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Counter Pen Ultra ZoomCalc

variable [Request] [Design] [Forecast]

abbrev Stand.year (s : Stand) (m : Mileage) : Year :=
  match s with
  | .ahead => m.z
  | .now => m.y

structure Stage (A : Type) where
  leaflet : Leaflet A
  lobby : Lobby A

namespace Stage

structure Link [Zoom] (s : Stage K) (cells : Finset Year.Cell) (r : Hy (Stage ℝ)) : Prop where
  leaflet : s.leaflet.Link r.leaflet
  lobby : s.lobby.Link cells r.lobby

abbrev snap {A : Type} [Field A] [Algebra ℝ A] [Press] (s : Stage A) (m : Menu)
    (a : Year.Cell) : Snap (Print.staff m) A :=
  s.lobby.snap s.leaflet m a

end Stage

namespace Plan

/-- For overlapping stands we use consecutive years. -/
structure Good (p : Plan) (b : Counter.Meter) : Prop where
  ok : b.OK
  long : p.occupied .ahead → p.occupied .now → b.m.Long
  cameo : p.cameo.colors ≤ c 50

namespace Leaf

variable {p : Plan} (i : p.Leaf) (m : Mileage)

abbrev year : Year := i.stand.year m
abbrev menu : Menu := (i.year m).menu
abbrev key : Key := (i.year m).key i.cell
abbrev staff : Staff := Print.staff (i.menu m)

end Leaf

variable (p : Plan)

abbrev years (m : Mileage) (i : p.Leaf) := i.year m
abbrev menus (m : Mileage) (i : p.Leaf) := i.menu m

/-- Canonical alphabet. -/
abbrev Badge (menus : p.Leaf → Menu) :=
  ((i : p.Leaf) × Coin (Print.size (menus i))) ⊕ Fin p.cameo.colors

end Plan

structure Stamps (p : Plan) (menus : p.Leaf → Menu) (σ : Type) where
  pen : (i : p.Leaf) → Coin (Print.size (menus i)) → σ
  guest : Fin p.cameo.colors → σ

namespace Stamps

variable {p : Plan} {menus : p.Leaf → Menu} {σ : Type}

abbrev read (s : Stamps p menus σ) : p.Badge menus → σ :=
  Sum.elim (fun c => s.pen c.1 c.2) s.guest

/-- Joint injectivity. -/
structure Good (s : Stamps p menus σ) : Prop where
  pen : ∀ i, Function.Injective (s.pen i)
  sep : ∀ {i j c d}, s.pen i c = s.pen j d → i = j
  guest : Function.Injective s.guest
  ne : ∀ i c n, s.pen i c ≠ s.guest n

theorem Good.inj {s : Stamps p menus σ} (g : s.Good) : Function.Injective s.read := by
  rintro (⟨i,c⟩|n) (⟨j,d⟩|m) h
  · cases g.sep (i := i) (j := j) (c := c) (d := d) h
    have : c = d := g.pen i h
    cases this; rfl
  · exact (g.ne i c m h).elim
  · exact (g.ne j d n h.symm).elim
  · exact congrArg Sum.inr (g.guest h)

abbrev badge (p : Plan) (menus : p.Leaf → Menu) : Stamps p menus (p.Badge menus) where
  pen i c := .inl ⟨i,c⟩
  guest := Sum.inr

theorem good_badge (p : Plan) (menus : p.Leaf → Menu) : (badge p menus).Good where
  pen _ _ _ h := (sigma_mk_injective (Sum.inl.inj h) :)
  sep h := congrArg Sigma.fst (Sum.inl.inj h)
  guest := fun _ _ => Sum.inr.inj
  ne _ _ _ := Sum.inl_ne_inr

end Stamps

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
