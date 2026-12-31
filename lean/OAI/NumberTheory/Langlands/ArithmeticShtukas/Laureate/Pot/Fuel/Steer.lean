module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Fuel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Telescope.Win

/-!
# Steering by offerings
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

namespace Pot.Fuel

variable (q : Q.Fuel)
include q
variable {Y : Venue DyeIndex} [Stable Y.O] [Stable Y.C] [Stable Y.P]
  {f : Leg r.pier Y.toPier} {k : ℝ}

lemma steer (l : Y.Fits) (m : f.Fits)
    {yo : Zone F → Price Y.O.triCat}
    {yc : Zone F → Price Y.C.triCat}
    {yp : Zone F → Price Y.P.triCat}
    (deep : Choir yp) (rich : Choir yc)
    (ds : Speed yo yp 1 Y.d) (us : ∀ i, Speed yc yp 1 (Y.u i))
    (os : Speed r.priceO yo k f.o)
    {u : h.s.HueAt p (Y.j.comp f.a)}
    (offer : Offer (Y := Y) (fun i => (h.κ i).reduce h.s.ten) f u) :
    ∃ v : Lift Q.c.venue Y,
      (v.withLeg f).Fits ∧ Speed Q.c.priceC yc k v.c ∧ Speed Q.c.priceP yp k v.p := by
  have : Stable r.pier.A := inferInstanceAs (Stable r.a.D)
  obtain ⟨_,_,s,g⟩ := q.stair.rise deep (os.post ds)
  have pin i := Speed.one.mpr (fun j => q.clear.pin j i)
  obtain ⟨v,a,b,c,_⟩ := q.scope.win q.nod pin us rich.rich deep.rich l m offer g s
  exact ⟨v,a,b,c⟩


lemma tack {v : Lift Q.c.venue Y} (fit : (v.withLeg f).Fits)
    {i : Zone F} {old : Price Y.P.triCat} (s : Pace (Q.c.priceP i) old k v.p)
    {deep : Price Y.P.triCat} {color : Price Y.C.triCat} {plain : Price Y.O.triCat}
    (close : ∃ l, old.Close deep l) (complete : deep.Complete)
    (us : Pace color deep 1 (Y.u 1))
    (ds : Pace plain deep 1 Y.d)
    (os : Pace (r.priceO i) plain k f.o) :
    Pace (Q.c.priceC i) color k v.c ∧ Pace (Q.c.priceP i) deep k v.p := by
  have turn : Pace (Q.c.priceP i) deep k v.p :=
    q.stride s complete close
      ((mul_one k ▸ os.trans ds : Pace _ _ k _).iso fit.mint.iso)
  have mark := (Pace.one.mpr (q.clear.pin i 1)).trans turn
  rw [one_mul] at mark
  exact ⟨us.reflect (mark.iso (fit.yellow 1).iso.symm),turn⟩

end Pot.Fuel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
