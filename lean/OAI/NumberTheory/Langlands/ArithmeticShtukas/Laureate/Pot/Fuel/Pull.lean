module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pot.Fuel.Steer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Paid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Portage

/-!
# Winch leg lift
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
variable {z' : Galley.Bow x} {w' : Galley.Bow y}
variable {F' : Face} {L' : Layout S} {r' : Derby z' w' F' L'}
  {c : Cup r} {c' : Cup r'} {f : Leg r.pier r'.pier} {k : ℝ}

namespace Pot.Fuel

variable (e : Q.Fuel)
include e

lemma haul (l : f.Fits) (pay : Funded f k)
    (n : c'.Clear)
    (ok : Offered (Y := c'.venue) (fun i => (h.κ i).reduce h.s.ten) f) :
    ∃ u : Lift Q.c.venue c'.venue, (u.withLeg f).Fits ∧ Paid f k u := by
  obtain ⟨_,o⟩ := ok
  choose w hw using pay
  have : Stable c'.venue.O := inferInstanceAs (Stable r'.o.D)
  obtain ⟨u,fit,_,pays⟩ := e.steer n.fits l (n.deep.reindex w)
    (n.color.reindex w)
    (Speed.one.mpr fun _ => n.upgrade _) (fun i => Speed.one.mpr fun _ => n.pin _ i) hw o
  exact ⟨u,fit,fun i j os => e.tack fit (pays i) (n.closeP (w i) j) (n.completeP j)
    (Pace.one.mpr (n.pin _ _)) (Pace.one.mpr (n.upgrade _)) os⟩

end Pot.Fuel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
