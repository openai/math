module

public import OAI.NumberTheory.Langlands.DG.LiftPair

/-!
# Comparing operations over a projection

Given binary operations, one above and one below, a comparison cell is
an isomorphism after projecting output, respectively second input.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.DG

variable {A B D B' D' : DGCat.{0}}

abbrev Cell2 (A B C : DGCat.{0}) := Cord (A.bar.tensor B.bar ⤇ C)

/-- An enhanced comparison cell for projection. -/
structure Projection (π : Enh B D) (ρ : Enh B' D')
    (F : Bia A B B') (G : Bia A D D') where
  cell : Cell2 A B D'
  valid : cell.Links (F.bpost ρ) (G.bpre A.eta π)

namespace Projection

variable {π : Enh B D} {ρ : Enh B' D'} {F : Bia A B B'} {G : Bia A D D'}
    (p : Projection π ρ F G)

def atPair (x : A.Obj) (y : B.Obj) : Cord D' := p.cell.tip (x,y)

theorem link (x y) :
    (p.atPair x y).Links (ρ.ob (F.obj x y)) (G.obj x (π.ob y)) :=
  p.valid.tip _

theorem nat (u : Cord A) (v : Cord B) :
    ρ.route (F.twin u v) ≫ₛ p.atPair u.tgt v.tgt =
    p.atPair u.src v.src ≫ₛ G.twin u (π.route v) := by
  have h := p.valid.nat (u.trip.tensor v.trip)
  rw [Bia.run, Bia.run, Bia.twin_bpost, Bia.twin_bpre, DGCat.Obj.eta_route] at h
  exact h

theorem square {x x' y y'} {u : Cord A} {v : Cord B}
    (h : u.Links x x') (k : v.Links y y') :
    ρ.route (F.twin u v) ≫ₛ p.atPair x' y' =
    p.atPair x y ≫ₛ G.twin u (π.route v) := by
  rw [← h.src, ← h.tgt, ← k.src, ← k.tgt, nat]

end Projection

namespace Projection

variable {A₂ A₁₂ B₁ D₁ : DGCat.{0}}
    {π : Enh B D} {π' : Enh B' D'} {π₁ : Enh B₁ D₁}
    {F : Bia A₁₂ B B'} {Q : Bia A₁₂ D D'}
    {G : Bia A₂ B B₁} {R : Bia A₂ D D₁}
    {H : Bia A B₁ B'} {S : Bia A D₁ D'}
    (p : Projection π π' F Q) (r : Projection π π₁ G R) (s : Projection π₁ π' H S)

/-- Associativity lift problem, for a given component of downstairs
associator. Inputs x,y,z; xy is product of x,y. -/
def problemAt (x : A.Obj) (y : A₂.Obj) (z : B.Obj) (xy : A₁₂.Obj)
    (a : Cord D') : LiftPair B' D' where
  x := F.obj xy z
  y := H.obj x (G.obj y z)
  l := p.atPair xy z ≫ₛ a
  r := s.atPair x (G.obj y z) ≫ₛ S.twin (.id x) (r.atPair y z)

theorem problemAt_ready {x y z xy} {a : Cord D'}
    (h : a.Links (Q.obj xy (π.ob z)) (S.obj x (R.obj y (π.ob z)))) :
    (p.problemAt r s x y z xy a).Ready π' :=
  ⟨_, (p.link ..).seq h,
    (s.link ..).seq ((Cord.links_id _).twin (r.link ..) S)⟩

end Projection
end OAI.NumberTheory.Langlands.DG
