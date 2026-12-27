module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aural
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Lantern

/-!
# Axis input and column test on a lantern

`Guide` and `Guide.Square` give exactly the input data for `Reverb.Track`
on the Galois modules of our coefficients. `Ink` and `Water` are
conditions at each precision for a column to represent respectively the
lift in a marked extension and the local class of a local-only extension.
This interface is at the level of axis comparison; beyond it, one does
not need to handle the comparison of cohomology.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

open Reverb Opposite Common Splice P3.Paired

variable {A D R : Type*} [Category* A] [Abelian A] [Category* D] [Abelian D]
  [Category* R] [Preadditive R]
variable {S : Finset Nat.Primes} {W : ModuleCat.{0} ℤ ⥤ A} {y : A ⥤ D}
  [W.Additive] [y.Additive]
  [HasCountableLimits A] [HasLimitsOfShape ℕᵒᵖ D]
  (σ : Signal S W y) (L : Lantern R S A)

variable {p : Nat.Primes} {X X' : Coeff}

/-- Compact comparison axis input, for one coefficient and paired complex. -/
structure Guide (h : X.Small S p) (P : Pair R ℤ) where
  conv : PlumbConverges (L.cone P)
  axes (n : ℕ) : Axes y (σ.score (reduced (X.repS h) n)) ((L.view.obj P).obj (op n))
  squares {n m} (u : op n ⟶ op m) :
    (axes n).Square (axes m) (σ.map (descend (X.repS h) u)) ((L.view.obj P).map u)

lemma conv_of_epi (P : Pair R ℤ)
    (g : ∀ i {n m} (f : n ⟶ m), Epi ((L.G.obj (P.R i)).map f))
    (b : ∀ i {n m} (f : n ⟶ m), Epi ((L.B.obj (P.R i)).map f))
    (l : ∀ q i {n m} (f : n ⟶ m), Epi (((L.L q).obj (P.R i)).map f)) :
    PlumbConverges (L.cone P) :=
  let h x : Converges ((Plumb.port A x).mapCone (L.cone P)) :=
    ⟨⟨L.isLimit ..⟩, fun _ =>

      L.epi_view P _ (fun i => g i _) (fun i => b i _) (fun q i => l q i _) x⟩
  ⟨h _,h _,fun _ => h _⟩

variable {σ L} {h : X.Small S p} {h' : X'.Small S p} {P P' : Pair R ℤ}

namespace Guide

variable (g : Guide σ L h P) (g' : Guide σ L h' P')

abbrev track : Track σ p where
  M := X.repS h
  Y := L.view.obj P
  t := L.cone P
  conv := g.conv
  axes := g.axes
  squares := g.squares

def Square (f : X ⟶ X') (v : P ⟶ P') : Prop :=
  ∀ n, (g.axes n).Square (g'.axes n)
    (σ.map (reducedMap (f.repS h h') n)) ((L.view.map v).app (op n))

section
variable {Y : Primary} (B : Marking Y)

/-- A Betti column is given by the ambient Betti cocycle, tested at
each finite precision. -/
def Ink {h : B.E.obj.Small S p} (g : Guide σ L h P)
    (b : lamp p W ⟶ (L.scene.obj P).B.X 0) : Prop :=
  ∀ n, y.map (b ≫ ((L.cone P).π.app (op n)).B.f 0) =
    y.map (lamp.π p W n) ≫
    (W ⋙ y).map (redAmb _ ratInf.loc (B.aural p) n) ≫
    (g.track.eB n).f 0
end

/-- Expression on a finite-local column given by a local extension. -/
def Water (hp : p ∈ S) (s : Springlet (X.localRep p))
    (u : lamp p W ⟶ ((L.scene.obj P).L ⟨p,hp⟩).X 1) : Prop :=
  ∀ n, y.map (u ≫ (((L.cone P).π.app (op n)).L ⟨p,hp⟩).f 1) =
    y.map (lamp.π p W n) ≫
    (W ⋙ y).map (redAmb _ (ratPlace p).loc s.aural n) ≫
    (g.track.eL ⟨p,hp⟩ n).f 1

end Guide


namespace Test

attribute [local instance] comp_preservesFiniteLimits

variable {H G : Type} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
  (M : CRep ℤ_[p] H) [IsModuleTopology ℤ_[p] M] (ι : H →ₜ* G)

omit [HasLimitsOfShape ℕᵒᵖ D]

variable {Y : ℕᵒᵖ ⥤ CochainComplex A ℤ} (t : Cone Y) (ct : Converges t)
  (eval : ∀ n,
    ((W ⋙ y).mapHomologicalComplex _).obj ((M.modPow n).ab.ambient ι) ⟶
      (y.mapHomologicalComplex _).obj (Y.obj (op n)))
  {i : ℕ} (z : M.Amb ι i)

def Pass (b : lamp p W ⟶ t.pt.X i) : Prop :=
  ∀ n, y.map (b ≫ (t.π.app (op n)).f i) =
    y.map (lamp.π p W n) ≫ (W ⋙ y).map (redAmb M ι z n) ≫ (eval n).f i

include ct

lemma unique [y.Faithful] (b b' : lamp p W ⟶ t.pt.X i)
    (hb : Pass M ι t eval z b) (hb' : Pass M ι t eval z b') :
    b = b' := by
  apply (isLimitOfPreserves (HomologicalComplex.eval _ _ (i:ℤ)) ct.limit.some).hom_ext
  rintro ⟨n⟩
  exact y.map_injective ((hb n).trans (hb' n).symm)


variable [y.Faithful]

variable [PreservesFiniteLimits W] [PreservesFiniteLimits y]
  (hz : (M.ambient ι).d i (i+1) z = 0)
  (b : lamp p W ⟶ t.pt.X i) (hb : Pass M ι t eval z b)

include hz hb

lemma cycle : b ≫ t.pt.d i (i+1) = 0 := by
  apply (isLimitOfPreserves (HomologicalComplex.eval _ _ ((i:ℤ)+1)) ct.limit.some).hom_ext
  rintro ⟨n⟩
  change (_ ≫ _) ≫ (t.π.app _).f _ = 0 ≫ _
  erw [Category.assoc, ← HomologicalComplex.Hom.comm, ← Category.assoc, zero_comp]
  apply y.map_injective
  erw [y.map_comp,hb n,Category.assoc,y.map_zero]
  have hx := cycleHom_over (W ⋙ y) (eval n) i _ (redAmb_cycle M ι z hz n)
  exact (congrArg (y.map (lamp.π p W n) ≫ ·) hx).trans Limits.comp_zero


end Test

namespace Guide
variable [y.Faithful] [PreservesFiniteLimits W] [PreservesFiniteLimits y]

lemma Ink.cycle {Y : Primary} {B : Marking Y} {h : B.E.obj.Small S p}
    {g : Guide σ L h P} {b} (hb : g.Ink B b) :
    b ≫ (L.scene.obj P).B.d 0 (0+1) = 0 :=
  Test.cycle _ _ _ g.conv.B g.track.eB (B.aural p) (B.aural_cycle p) b hb

end Guide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
