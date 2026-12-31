module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Parallax

/-!
# Stencils for parallax

A rule for reading structural arrows and cuts at a space of points.
Pulling a rubbing along a reindex commutes up to natural isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
open Filter LatticeModifications
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]

/-- Effect on wires and cuts as a function of a parameter. -/
structure Stencil (A : Cloud) (W : Width) (C : Ac.{0}) [Abel C] where
  Point : Type
  F : Point → AF A.N C
  wash (x : Point) (X : A.N) : Sb (A.W.aperture W X) → Sb (F x X)

namespace Stencil

variable {I : Type} {A : I → Cloud} {W : I → Width}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  (s : ∀ i, Stencil (A i) (W i) (C i))
  {K : Type} {U : UFrame K}
  (a : K → I) (x : ∀ k, (s (a k)).Point)
  (b : Bulk U (fun k => C (a k)))

abbrev obj (X : Shape A) := b.obj fun k => (s _).F (x k) (X (a k))

def line (X Y : Shape A) (f : ∀ i, Mor (X i) (Y i)) :=
  b.plan.map (obj s a x b X) (obj s a x b Y) fun k =>
    ((s _).F (x k)).map (f (a k))

def iprint (X : Shape A) (p : ∀ i, Sb ((A i).W.aperture (W i) (X i))) :=
  b.plan.sub (obj s a x b X) fun k => (s _).wash (x k) _ (p (a k))

/-- A Ray, after passage to an air stage, agrees with the chosen
stencils at some family of points. Indexing sets needn't coincide:
x labels years of the target stage. -/
structure Rubbing (v : Ray A W) (F : AF v.m.plan.cat b.plan.cat) where
  exact : F.Exact
  cost (X) : elen _ (F X) = elen _ X
  iso (X) : IsoA (F (v.obj X)) (obj s a x b X)
  natural (X Y f) :
    F.map (v.line X Y f) ≫ₐ (iso Y).hom = (iso X).hom ≫ₐ line s a x b X Y f
  wash (X p) : (iso X).hom.push (F.sub (v.wash X p)) = iprint s a x b X p

namespace Rubbing

variable {s a x b} {v z : Ray A W}
  {F : AF v.m.plan.cat b.plan.cat} (l : Rubbing s a x b v F)

def pair {G : AF z.m.plan.cat b.plan.cat} (r : Rubbing s a x b z G) :
    Parallax v z F G where
  iso X := (l.iso X).trans (r.iso X).symm
  natural X Y f := by
    change _ ≫ₐ (l.iso Y).hom ≫ₐ (r.iso Y).inv =
      ((l.iso X).hom ≫ₐ (r.iso X).inv) ≫ₐ _
    apply (r.iso Y).hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, l.natural,
      Mor.seq_assoc, r.natural, Mor.seq_assoc, IsoA.inv_hom_seq]
  wash X p := by
    change ((l.iso X).hom ≫ₐ (r.iso X).inv).push _ = _
    rw [Mor.seq_push, l.wash, ← r.wash, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

variable {L : Type} {V : UFrame L} (p : V.Reindex U)
  (c : Bulk V (fun i => C (a (p i))))
  (h : b.Travels c p (fun _ => .id _))

def reindex : Rubbing s (fun i => a (p i)) (fun i => x (p i)) c v (F.seq h.ride) where
  exact := l.exact.seq h.exact_ride
  cost X := (h.cost _).trans (l.cost X)
  iso X := h.ride.iso (l.iso X)
  natural X Y f := by
    change h.ride.map _ ≫ₐ h.ride.map (l.iso Y).hom =
      h.ride.map (l.iso X).hom ≫ₐ _
    rw [← AF.map_seq, l.natural, AF.map_seq, line, h.map]
    rfl
  wash X t := by
    change (h.ride.map (l.iso X).hom).push _ = _
    rw [l.exact.seq_sub, ← h.exact_ride.sub_push, l.wash, iprint, h.sub]
    congr 1
    ext i : 1
    exact AF.id_sub _

end Rubbing
end Stencil
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista
