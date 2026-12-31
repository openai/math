module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Pebble
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Policy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Pavilion

/-!
# Swapping year and cabin samples

For replay of a slot policy, compare after flattening into burst years.
This file works from explicit hypotheses on single-slot pictures
and on the raw flattening functor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter LatticeModifications
open scoped Ac

open LatticeModifications.Place Display Vista

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes} [QLinear B.N]
variable {m : Actual B p} (t : Timbral m)

variable {J : Type} {V : UFrame J}

namespace Shoal

open Pebbling

abbrev Air (k : Cabin) (V : UFrame J) (W : J → Width) :=
  Bulk V (fun j => ((t.slotLens k).heart (W j)).C)

variable {t} {k : Cabin} {W : J → Width} (b : Air t k V W)

abbrev surf : Bulk (k.burst V) (fun _ => t.pebbleLens.A.C) where
  factor i := b.factor i.1 / W i.1
  nonneg i := div_nonneg (b.nonneg i.1) (W i.1).2.le

section
variable (X Y : J → (t.slotLens k).A.N)

abbrev obj := b.obj fun j => (t.slotLens k).A.W.aperture (W j) (X j)

abbrev stage :=
  (surf b).obj fun i => t.pebbleLens.A.W.eval (W i.1) (address t k i.2 (X i.1))

def raw (f : ∀ j, Mor (X j) (Y j)) :=
  b.plan.map (obj b X) (obj b Y) fun j =>
    ((t.slotLens k).A.W.aperture (W j)).map (f j)

def flat (f : ∀ j, Mor (X j) (Y j)) :=
  (surf b).plan.map (stage b X) (stage b Y) fun i =>
    (t.pebbleLens.A.W.eval (W i.1)).map ((address t k i.2).map (f i.1))

end

/-- Interface for flattening slot aperture air into wide burst air. -/
structure Passage where
  f : AF b.plan.cat (surf b).plan.cat
  exact : f.Exact
  cost (Z) : elen _ (f Z) = elen _ Z
  bridge (X) : IsoA (f (obj b X)) (stage b X)
  natural (X Y g) :
    f.map (raw b X Y g) ≫ₐ (bridge Y).hom = (bridge X).hom ≫ₐ flat b X Y g
  cut (X : J → (t.slotLens k).A.N)
      (p : ∀ j, Sb ((t.slotLens k).A.W.aperture (W j) (X j)))
      (q : ∀ i : k.Rows J,
        Sb (t.pebbleLens.A.W.eval (W i.1) (address t k i.2 (X i.1)))) :
    (∀ j, (t.slotLens k).A.spread (W j) (X j) (p j) =
      (k.V.bsub (fun _ => t.pebbleSea) (W j) (X j).unop
        (fun i => (q ⟨j,i⟩).unop)).op) →
    (bridge X).hom.push (f.sub (b.plan.sub (obj b X) p)) =
      (surf b).plan.sub (stage b X) q

end Shoal

open Shoal

variable {I : Type}

abbrev coast (a : I → Band (chart p)) (c : Cabin) (i) := (t.yearLens (a i) c).A

/-- Slot read indexed over input years. -/
structure Shoal (a : I → Band (chart p)) (c : Cabin) (W : I → Width)
    (k : Cabin) (V : UFrame J) (r : J → I) where
  b : Air t k V (fun j => W (r j))
  sample (j : J) : t.Pebbling (a (r j)) c k

namespace Shoal

variable {t} {a : I → Band (chart p)} {c k : Cabin} {W : I → Width}
  {r : J → I} (s : t.Shoal a c W k V r)
  (v : t.Valid) (h : ∀ i, t.Polite (a i) c)

abbrev ray : Ray (t.coast a c) W where
  J := J
  V := V
  r := r
  B _ := (t.slotLens k).A
  q _ := (t.slotLens k).qLinear
  m := s.b
  F j := ((s.sample j).probe v).F
  s j := ((s.sample j).probe v).readout

abbrev stencil (h : ∀ i, t.Polite (a i) c) (i : I) := (h i).stencil (W i)

abbrev points (x : k.Rows J) := (s.sample x.1).atPoint x.2

abbrev wire (X : Vista.Shape (t.coast a c)) (j : J) : (t.slotLens k).A.N :=
  ((s.sample j).probe v).F (X (r j))

/-- Reading the Pebble Stencil. Pointwise evaluation at a slot means
the pebble determined by that burst year. Naturality is straightforward
because the slot input tensor functor is literally pointwise.
Agreement on cuts uses the Polite picture rule through op-Jar. -/
def rubbing (f : Passage s.b) :
    @Stencil.Rubbing _ _ I (t.coast a c) W (fun _ => t.pebbleLens.A.C)
      inferInstance inferInstance
      (stencil (W := W) h) _ (k.burst V) (fun x => r x.1) s.points (surf s.b :)
      (s.ray v) f.f where
  exact := f.exact
  cost := f.cost
  iso X := f.bridge (s.wire v X)
  natural X Y g :=
    f.natural (s.wire v X) (s.wire v Y) fun j => ((s.sample j).probe v).F.map (g (r j))
  wash X p :=
    let q := fun j =>
      ((s.sample j).probe v).readout.tintWash (W (r j)) (X (r j)) (p (r j))
    let u := fun x : k.Rows J =>
      (stencil (W := W) h (r x.1)).wash (s.points x) (X (r x.1)) (p (r x.1))
    f.cut (s.wire v X) q u fun j => (h _).spread v (s.sample j) (W (r j)) (X (r j)) (p (r j))

variable {U : UFrame I} {d : Cabin}

/-- Alignment when the burst samples from another burst. -/
def swap (l : t.Shoal a c W d U (fun i => i)) (fl : Passage l.b) (fs : Passage s.b)
    (g : J → k.J → d.J)
    (hg : Tendsto (fun x => ⟨r x.1, g x.1 x.2⟩) (k.burst V).f (d.burst U).f)
    (points : ∀ j z, (s.sample j).atPoint z = (l.sample (r j)).atPoint (g j z))
    (factor : ∀ᶠ j in V.f, s.b.factor j = l.b.factor (r j)) :
    Pavilion (l.ray v) (s.ray v) (surf s.b) :=
  (l.rubbing v h fl).switch
    (show (k.burst V).Reindex (d.burst U) from ⟨_, hg⟩)
    (s.rubbing v h fs)
    (by exact V.eventually_bind.mpr (factor.mono fun _ e => .of_forall fun _ => congrArg (· / _) e))
    (fun _ => points _ _)

end Shoal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
