module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Lobby
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Push

/-! # EP arrows -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG

-- Avoid expanding stage-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable {I J D ι : Type} [AddCommGroup D] {M : Machine I} {N : Machine J}
    {π : J → I} {L : Lab ι}

namespace Lobby
variable (X : Lobby M D ι) (L : Lab ι)
abbrev scene := X.full.scene L
abbrev start := X.short.scene L
abbrev win := gens (X.scene L)

abbrev SparseDense := (X.scene L).Dense .direct X.widen

end Lobby

structure Market (π : J → I) (X : Lobby M D ι) (Y : Lobby N D ι) where
  bridge : Bridge M N
  honors : Honors π X.hedge Y.hedge
  map : X.yaw.Map Y.yaw

namespace Market

variable {X : Lobby M D ι} {Y : Lobby N D ι}
    (m : Market π X Y)

def Open (L : Lab ι) : Prop :=
  ∃ s, Shelf.Valid s m.bridge m.honors (Y.win L)

structure Visit (A : Scene L) (u : X.short.seeds.Map A.seed)
    (f : Away A (Y.scene L)) : Prop where
  fare : Fare (center A) (center (Y.scene L)) f
  has : Nonempty (Account m.bridge m.honors m.map
    (((gens A).pre u).post f.h) (Y.win L))

abbrev Calls (L : Lab ι) := m.Visit (X.start L) (.id _)

abbrev Travels (L : Lab ι) := m.Visit (X.scene L) X.widen

abbrev walk (s : Shelf π X.hedge Y.hedge) :=
  (s.walk m.honors).box m.map

variable {m}

namespace Visit

variable {A : Scene L} {u : X.short.seeds.Map A.seed}
    {f} (p : m.Visit A u f)
include p

lemma push {s} (h : Shelf.Valid s m.bridge m.honors (Y.win L)) :
    Push A (Y.scene L) u (m.walk s) f :=
  ⟨p.fare,p.has.some.follows h⟩

lemma unique [SealLaw] {f'} (p' : m.Visit A u f')
    (a : Trim A) (b : Trim (Y.scene L)) (d : A.Dense .direct u) (o : m.Open L) :
    f = f' := by
  obtain ⟨_,h⟩ := o
  exact (p.push h).unique (p'.push h) a b d

end Visit

lemma calls {f k} (p : m.Travels L f) (q : Direct (X.start L) (X.scene L) X.widen k) :
    m.Calls L (k ≫ f) :=
  ⟨Fare.trans q.toPassport p.fare,
   ⟨p.has.some.left ((gens _).postIso (k.hComp f) ≪≫ Graph.Rep.isoPost q.gen.some f.h)⟩⟩

lemma travels {f k} (p : m.Calls L f) (q : Direct (X.start L) (X.scene L) X.widen k)
    [IsIso k] : m.Travels L (inv k ≫ f) := by
  refine ⟨Fare.trans ?_ p.fare, ⟨p.has.some.left ?_⟩⟩
  · simpa only [inv_one] using! q.toPassport.inv
  · refine Graph.Rep.isoPost q.gen.some.symm _ ≪≫
      (gens _).postIso (k.hComp _).symm ≪≫ ?_
    rw [IsIso.hom_inv_id_assoc]
    exact Iso.refl _

end Market
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
