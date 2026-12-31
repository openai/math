module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chart.Lines
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pot.Fuel.Steer
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Currency.Circulation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.PorchProof

/-!
# Arrival of palette lifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp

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
variable {τ : Type} [Fintype τ] {k : τ → ℕ} (a : Chart p F k)
variable {f : Leg r.pier (turret p k).toPier}

/-- Appointment stencil covers the chart; original pin displays. -/
structure Route (a : Chart p F k) (s : Lab.Stencil τ F)
    (f : Leg r.pier (turret p k).toPier) : Prop where
  covers (i : Zone F) : s.route (a.point i) = i
  display (i : Zone F) {q} (pos : q ∈ Probe.upper) (route : s.route q = i) :
    (r.priceO i).Display (a.currency.pinPrice k q) f.o.h

lemma Route.speed {s} (m : Route a s f) : Speed r.priceO a.onO 1 f.o :=
  Speed.one.mpr fun i => m.display i (a.positive i) (m.covers i)

lemma Currency.identity (w : Currency p) (q) :
    Pace (w.pinPrice k q) (w.pinPrice k q) 1 (turret p k).d := by
  rw [Currency.tur_d]
  exact Pace.refl _

variable [Probe.ComparisonAPI] [Price.Brody]


namespace Pot.Fuel

variable (e : Q.Fuel)
include e

lemma land {s} (m : Route a s f) {v : Lift Q.c.venue (turret p k)}
    (fit : (v.withLeg f).Fits) (speed : Speed Q.c.priceP a.onP 1 v.p) :
    Arrival v s := by
  let w := a.currency
  have t : Choir (fun q : ↥(Probe.upper (ι := τ)) => w.pinPrice k q.val) :=
    aired k w.pin _ fun q => q.property
  have hr (i) (q) (pos : q ∈ Probe.upper) (r : s.route q = (i : Zone F)) :=
    e.tack fit (speed i) (t.close ⟨_,a.positive i⟩ ⟨q,pos⟩) (t.complete ⟨q,pos⟩)
      (Pace.one.mpr (w.chime k pos 1)) (w.identity q) (Pace.one.mpr (m.display i pos r))
  exact ⟨fun _ i _ pos r => Pace.one.mp (hr i _ pos r).1,
    fun _ i _ pos r => Pace.one.mp (hr i _ pos r).2⟩

lemma root {s} (m : Route h.a s h.f) : Arrival Q.γ s :=
  e.land h.a m e.fits e.porch.speed


lemma beam (l : f.Fits) {s} (m : Route a s f)
    {u : h.s.HueAt p ((turret p k).j.comp f.a)}
    (o : Offer (Y := turret p k) (fun i => (h.κ i).reduce h.s.ten) f u) :
    ∃ v : Lift Q.c.venue (turret p k), (v.withLeg f).Fits ∧ Arrival v s := by
  obtain ⟨v,y,_,z⟩ := e.steer (Chart.fits p k) l a.pin a.color
    (fun i => a.currency.identity (a.point i)) a.chime (m.speed a) o
  exact ⟨v,y,e.land a m y z⟩

end Pot.Fuel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
