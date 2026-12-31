module

public import OAI.NumberTheory.Langlands.Price.BrodyAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Fuel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cup.Order
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chart.Lines
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Spire
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock

/-!
# Scheduling a pot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
variable [Probe.PricingAPI]

variable {p} {h : Helm p r d} {Q : Pot h}
set_option backward.isDefEq.lazyProjDelta false

namespace Pot.Fuel

variable (q : Q.Fuel)
include q

local notation "G" => Press.Plate.graph (h.s.plate.color (rainbow p))

omit q [Fintype σ] [Probe.PricingAPI] in
private lemma seed {g₀ : Diag (G).shape Q.c.C} (e : g₀.sketch ≅ Q.t.rep)
    (i : (G).shape.Obj) :
    ∃ a, Nonempty (Q.c.j.ob a ≅ g₀.ob i) :=
  ⟨h.s.rep.obj i,⟨Graph.Rep.isoAt e.symm i⟩⟩

private lemma read {g₀ : Diag (G).shape Q.c.C} (e : g₀.sketch ≅ Q.t.rep)
    (i : DyeIndex) :
    ∃ x : Diag (G).shape r.o.D, Nonempty (Q.c.d.comp x ≅ (Q.c.u i).comp g₀) := by
  let t : h.s.HueAt p r.η := (h.κ i).reduce h.s.ten
  have e' : Nonempty (Q.t.rep.post (Q.c.u i).h ≅ t.rep.post Q.c.d.h) := by
    rw [← Hue.push_rep t]
    exact ⟨(q.nod i).path.iso⟩
  refine ⟨t.rep.diag,sketch_iso.mpr ?_⟩
  exact ⟨traceIso _ _ ≪≫ Graph.Rep.isoPost (eqToIso t.rep.sketch_diag) _ ≪≫
    e'.some.symm ≪≫ Graph.Rep.isoPost e.symm _ ≪≫ (traceIso _ _).symm⟩


theorem ordered [Price.Brody] (a : Gateau r.priceA h.a.onA h.f.a) :
    Q.c.Ordered := by
  obtain ⟨g₀,⟨e⟩,c⟩ := q.cured
  obtain ⟨G',a₀,u,b⟩ := a
  obtain ⟨_,o₀,p₀,_,v⟩ := q.porch
  let sch : Hall.Schedule Q.c.venue :=
    { mode := .direct
      Ba := _
      Bc := _
      Bp := _
      a := Ticket.of (lot a₀ h.f.a r.priceA h.a.onA)
      o := Ticket.of (lot o₀ h.f.o r.priceO h.a.onO)
      c := Ticket.of (lot g₀ Q.γ.c Q.c.priceC h.a.onC)
      p := Ticket.of (jar (h.f.o.comp o₀) p₀ Q.γ.p Q.c.priceP h.a.onO) }
  have hA : Choir h.a.onA := aired d h.a.currency.source _ h.a.positive
  have cB := (q.toCuredPot.basis q.helm).bright.iso (Graph.Rep.isoAt e.symm)
  exact ⟨sch,⟨seal_track hA u b ⟨G',rfl⟩,seal_track h.a.color c cB ⟨G,rfl⟩,
    v,fun i => ⟨i,q.clear.plain i⟩,seed e⟩,
    rfl,rfl,rfl,rfl,rfl,read q e⟩

end Pot.Fuel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
