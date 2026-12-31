module

public import OAI.NumberTheory.Langlands.AG.SpacePoint
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Logic.Small.Basic

/-!
# The space of colorings

For a finite family of branches `f : Z → X`, an observation can assign
a color from a set to each available branch, locally constantly.
This file defines the parameter space over `X` for such observations.
The manuscript mostly works at finite étale-chart level; we use a
classifier (in the examples of interest, an algebraic space).

Assume the smallness condition `Colorable` when producing maps in;
without it we take the empty presheaf for convenience.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open Space CategoryTheory

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {X Z : Space k} {f : Z ⟶ X} {α : Type}

/-- Point of `X` and locally constant coloring on the fiber. -/
structure Coloring (f : Z ⟶ X) (α : Type) (A : CommAlgCat.{0} k) where
  base : X A
  color {B : CommAlgCat.{0} k} (φ : A ⟶ B) (z : Z B) : X.map φ base = f.app z → PrimeSpectrum B → α
  lc {B : CommAlgCat.{0} k} (φ : A ⟶ B) (z : Z B) (h) : IsLocallyConstant (color φ z h)
  naturality {B C : CommAlgCat.{0} k} (φ : A ⟶ B) (ψ : B ⟶ C) (z : Z B) (h) (p : PrimeSpectrum C) :
    color φ z h (primeMap ψ p) =
    color (φ ≫ ψ) (Z.map ψ z) (by rw [X.map_comp, h, f.naturality]) p

namespace Coloring

@[ext]
lemma ext {c d : Coloring f α A} (e : c.base = d.base)
    (h : ∀ (B) (φ : A ⟶ B) z h₁ h₂ p, c.color φ z h₁ p = d.color φ z h₂ p) :
    c = d := by
  obtain ⟨x,c,_,_⟩ := c
  obtain ⟨y,d,_,_⟩ := d
  cases e
  have : @c = @d := by funext; exact h ..
  cases this
  rfl

lemma congr {c d : Coloring f α A} (e : c = d)
    {φ ψ : A ⟶ B} (ef : φ = ψ) {z z' : Z B} (ez : z = z') {h₁ h₂} :
    c.color φ z h₁ = d.color ψ z' h₂ := by
  cases e; cases ef; cases ez; rfl

def map (φ : A ⟶ B) (c : Coloring f α A) : Coloring f α B where
  base := X.map φ c.base
  color ψ z h := c.color (φ ≫ ψ) z (by rwa [X.map_comp])
  lc _ _ _ := c.lc _ _ _
  naturality _ _ _ _ _ := c.naturality ..

lemma map_id (c : Coloring f α A) : c.map (𝟙 A) = c :=
  ext (X.map_id _) (fun _ _ _ _ _ _ => rfl)

lemma map_comp (φ : A ⟶ B) (ψ : B ⟶ C) (c : Coloring f α A) :
    c.map (φ ≫ ψ) = (c.map φ).map ψ :=
  ext (X.map_comp ..) (fun _ _ _ _ _ _ => rfl)

end Coloring

def Colorable (f : Z ⟶ X) : Prop :=
  ∀ (α : Type) (A), Small.{0} (Coloring f α A)

/-- A small code for colorings, empty if the map isn't colorable. -/
structure Paint (f : Z ⟶ X) (α : Type) (A : CommAlgCat.{0} k) where
  ok : Colorable f
  data : letI := ok α A; Shrink.{0} (Coloring f α A)

namespace Paint

def read (x : Paint f α A) : Coloring f α A :=
  have := x.ok α A
  (equivShrink _).symm x.data

def write (h : Colorable f) (x : Coloring f α A) : Paint f α A :=
  have := h α A
  ⟨h, equivShrink _ x⟩

@[simp] lemma read_write (h : Colorable f) (x : Coloring f α A) : (write h x).read = x :=
  have := h α A
  (equivShrink.{0} _).symm_apply_apply x

lemma read_injective : Function.Injective (read : Paint f α A → _) := by
  rintro ⟨h,x⟩ ⟨_,y⟩ e
  have := h α A
  cases show x = y from (equivShrink _).symm.injective e
  rfl

end Paint

/-- Coloring space. -/
def colors (f : Z ⟶ X) (α : Type) : Space k where
  obj A := Paint f α A
  map φ x := Paint.write x.ok (x.read.map φ)
  map_id _ := Paint.read_injective (by rw [Paint.read_write, Coloring.map_id])
  map_comp _ _ _ := Paint.read_injective (by simp only [Paint.read_write, Coloring.map_comp])

namespace colors

def read (x : colors f α A) := Paint.read x

def write (h : Colorable f) (c : Coloring f α A) : colors f α A := Paint.write h c

lemma colorable (x : colors f α A) : Colorable f := Paint.ok x

lemma read_injective : Function.Injective (read : colors f α A → _) := Paint.read_injective

@[simp] lemma read_write (h : Colorable f) (c : Coloring f α A) : read (write h c) = c :=
  Paint.read_write ..

@[simp] lemma write_read (h : Colorable f) (x : colors f α A) : write h (read x) = x :=
  read_injective (read_write ..)

@[simp] lemma read_map (φ : A ⟶ B) (x : colors f α A) :
    read ((colors f α).map φ x) = (read x).map φ :=
  read_write ..

def proj (f : Z ⟶ X) (α : Type) : colors f α ⟶ X where
  app x := (read x).base
  naturality _ _ := by rw [read_map]; rfl

def lift (h : Colorable f) {Y : Space k} (g : ∀ {A}, Y A → Coloring f α A)
    (hg : ∀ {A B} (φ : A ⟶ B) x, g (Y.map φ x) = (g x).map φ) :
    Y ⟶ colors f α where
  app x := write h (g x)
  naturality _ _ := read_injective (by rw [read_write,read_map,read_write,hg])

end colors

end OAI.NumberTheory.Langlands.AG
