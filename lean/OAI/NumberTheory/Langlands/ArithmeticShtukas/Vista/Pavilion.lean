module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Stencil

/-!
# Rendezvous in air
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
open Filter LatticeModifications
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]
  {I : Type} {A : I → Cloud} {W : I → Width}

/-- Earliest data of a slot comparison: common stage and parallax there. -/
structure Pavilion (v z : Ray A W) {K : Type} {U : UFrame K} {D : K → Ac.{0}}
    [∀ k, Abel (D k)] [∀ k, Measured (D k)] (b : Bulk U D) where
  left : AF v.m.plan.cat b.plan.cat
  right : AF z.m.plan.cat b.plan.cat
  left_exact : left.Exact
  right_exact : right.Exact
  left_cost (X) : elen _ (left X) = elen _ X
  right_cost (X) : elen _ (right X) = elen _ X
  meet : Parallax v z left right

namespace Stencil.Rubbing

variable {v z : Ray A W} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {s : ∀ i, Stencil (A i) (W i) (C i)}
  {K L : Type} {U : UFrame K} {V : UFrame L}
  {a : K → I} {x : ∀ k, (s (a k)).Point}
  {b : Bulk U (fun k => C (a k))}
  {F : AF v.m.plan.cat b.plan.cat}

def pavilion (l : Rubbing s a x b v F)
    {G : AF z.m.plan.cat b.plan.cat} (r : Rubbing s a x b z G) :
    Pavilion v z b where
  left := F
  right := G
  left_exact := l.exact
  right_exact := r.exact
  left_cost := l.cost
  right_cost := r.cost
  meet := l.pair r

/-- If after sampling the points agree, we can align the Rays.
The input years (of A, W) must agree too, here defeq. -/
def switch (l : Rubbing s a x b v F)
    (p : V.Reindex U)
    {c : Bulk V (fun i => C (a (p i)))} {y : ∀ i, (s (a (p i))).Point}
    {G : AF z.m.plan.cat c.plan.cat}
    (r : Rubbing s (fun i => a (p i)) y c z G)
    (factor : ∀ᶠ i in V.f, c.factor i = b.factor (p i))
    (spot : ∀ i, y i = x (p i)) :
    Pavilion v z c :=
  (l.reindex p c (b.travels_id p c factor)).pavilion
    (G := G) (by simpa only [funext spot] using r)

end Stencil.Rubbing

namespace Ray

variable (v : Ray A W) {L : Type} {U : UFrame L} (p : U.Reindex v.V)

abbrev Sky' := Sky (fun i => v.B (p i)) U (fun i => W (v.r (p i)))

variable (c : v.Sky' p)

/-- Repeat exactly the readings. -/
def reindex : Ray A W where
  J := L
  V := U
  r i := v.r (p i)
  B i := v.B (p i)
  q i := v.q (p i)
  m := c
  F i := v.F (p i)
  s i := v.s (p i)

def pavilion (h : ∀ᶠ i in U.f, c.factor i = v.m.factor (p i)) :
    Pavilion v (v.reindex p c) c where
  left := (v.m.travels_id p c h).ride
  right := .id c.plan.cat
  left_exact := (v.m.travels_id p c h).exact_ride
  right_exact := .id _
  left_cost := (v.m.travels_id p c h).cost
  right_cost _ := rfl
  meet := {
    iso := fun _ => .refl _
    natural := fun X Y f => by
      erw [IsoA.refl_hom, Mor.seq_aid, Mor.aid_seq]
      exact (v.m.travels_id p c h).map ..
    wash := fun X q => by
      erw [IsoA.refl_hom, Mor.aid_push, AF.id_sub, wash, Bulk.Travels.sub]
      refine c.plan.sub_congr _ fun _ => ?_
      exact AF.id_sub _
  }

end Ray

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
