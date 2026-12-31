module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatFrob
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Track.TrackPath

/-!
# Hecke-loop fixed point spaces

A dial uses downward steps indexed by an orbit. Its parameter
space consists of upward paths from the standard lattice. We
act here by Frobenius and cyclic reordering.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open CategoryTheory AG Space LatticeModifications Step

set_option backward.isDefEq.respectTransparency.types false in
/-- Choice of orbit and track for an exterior Hecke loop. -/
structure Dial (p : ℕ) (k : Type) (n : ℕ) (E : Type) (θ : Equiv.Perm E) where
  r : ℕ
  σ : E
  A : Word n E
  t : Track r (cycleSet θ σ) true A

namespace Dial

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {θ : Equiv.Perm E} (d : Dial p k n E θ)

/-- Up steps. -/
abbrev U := dual d.A
/-- Rotated down steps. -/
abbrev B := relabel θ d.A

def W : Space k :=
  pb (chain.src p k d.U) (latSpace.stdHom ..)

def path : d.W ⟶ chain p k d.U := pb.fst ..

def endpt : d.W ⟶ latSpace p k n E := d.path ≫ chain.tgt ..

lemma pathPB : IsPullback d.path (toPt _) (chain.src ..) (latSpace.stdHom ..) :=
  pb.isPullback ..

variable {S : Space k}

lemma ext {a b : S ⟶ d.W} (h : a ≫ d.endpt = b ≫ d.endpt) : a = b :=
  d.pathPB.hom_ext (d.t.rev.chain_ext
    (by simp only [Category.assoc, d.pathPB.w]; rfl)
    (by rwa [Category.assoc, Category.assoc])) rfl

def lift (y : S ⟶ latSpace p k n E)
    (h : ∀ {C} (z : S C), Track.Ends lat.Down d.r (cycleSet θ d.σ) false
      (latSpace.std p n E C) (y.app z)) :
    S ⟶ d.W :=
  pb.lift (d.t.rev.liftPath (toPt _ ≫ latSpace.stdHom ..) y h)
    (toPt _) rfl

lemma lift_endpt (y : S ⟶ latSpace p k n E)
    (h : ∀ {C} (z : S C), Track.Ends lat.Down d.r (cycleSet θ d.σ) false
      (latSpace.std p n E C) (y.app z)) :
    d.lift y h ≫ d.endpt = y := rfl

lemma src_app {C : CommAlgCat.{0} k} (x : d.W C) :
    (d.path.app x).src = latSpace.std p n E C :=
  congrArg (·.app x) d.pathPB.w

lemma ends {C : CommAlgCat.{0} k} (x : d.W C) :
    Track.Ends lat.Down d.r (cycleSet θ d.σ) false
      (latSpace.std p n E C) (d.endpt.app x) := by
  rw [← d.src_app x]
  exact d.t.rev.ends _

/-- Frobenius rotation. -/
def spin : d.W ⟶ d.W :=
  d.lift (d.endpt ≫ latSpace.F _ _ _ 1 θ) (fun x => by
    have h := d.t.rev.next.ends ((chain.F p k 1 θ d.U).app (d.path.app x))
    rw [chain.F_app_src, chain.F_app_tgt, d.src_app, latSpace.F_std] at h
    exact h)

lemma spin_endpt :
    d.spin ≫ d.endpt = d.endpt ≫ latSpace.F _ _ _ 1 θ := rfl

end Dial

namespace Diag

variable {k : Type} [CommRing k] {X S : Space k}

def diagonal (X : Space k) : X ⟶ X ×ₛ X := prod.lift (𝟙 _) (𝟙 _)

/-- Graph with variable as second coordinate. -/
def graph (f : X ⟶ X) : X ⟶ X ×ₛ X := prod.lift f (𝟙 _)

/-- Graph's intersection with the diagonal. -/
def fixed (f : X ⟶ X) : Space k := pb (diagonal X) (graph f)

def incl (f : X ⟶ X) : fixed f ⟶ X := pb.snd ..

lemma fst (f : X ⟶ X) : pb.fst (diagonal X) (graph f) = incl f :=
  congrArg (· ≫ prod.snd) (pb.condition (diagonal X) (graph f))

lemma fixedPB (f : X ⟶ X) : IsPullback (incl f) (incl f) (diagonal X) (graph f) := by
  have h := pb.isPullback (diagonal X) (graph f)
  rw [fst] at h
  exact h

lemma stable (f : X ⟶ X) : incl f ≫ f = incl f :=
  congrArg (· ≫ prod.fst) (fixedPB f).w.symm

instance (f : X ⟶ X) : Mono (incl f) where
  right_cancellation _ _ h := (fixedPB f).hom_ext h h

def lift {f : X ⟶ X} (x : S ⟶ X) (e : x ≫ f = x) : S ⟶ fixed f :=
  pb.lift x x (prod.hom_ext e.symm rfl)

lemma lift_incl {f : X ⟶ X} (x : S ⟶ X) (e : x ≫ f = x) :
    lift x e ≫ incl f = x := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Diag
