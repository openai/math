module

public import OAI.NumberTheory.BSD.C03.Coord.Here
public import OAI.NumberTheory.BSD.C03.Regular
public import OAI.NumberTheory.BSD.C03.Lit.Matrix

/-!
# Local coordinate maps

The arrow `c.lmap r t f` acts on reduction at region `r`, duration `t`.
Its specification applies when the grades match and `f.LocalCost r 0`.
Uses `[c.HasPlaces]`.

We define it by compatibility with global approximations. The arrow will be
characterized by this property: in particular for a global approximation
good and of local cost zero, there are spanning arrows (`exists_span`)
and composition with such a spanning arrow is given by integrity of a map.

Assume `[Coord.LocalAPI]` for the lemmas.
-/

public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj Filter

namespace OAI.NumberTheory.BSD.AC.Coord
open Lit Space

section
variable {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
variable {X Y : Space}

/-- Compatibility with every global approximation to the given precision.
In comparing, arbitrary pre- and post-composition by bundle arrows is allowed. -/
@[expose] def Compatible (r : Region Ω) (t : ℝ) (f : X.Mat Y)
    (φ : (c.here r).R t (c.obj X) ⟶ₒ (c.here r).R t (c.obj Y)) : Prop :=
  ∀ {g : X.Mat Y}, g.Good Ω → (f - g).LocalCost r (-t) →
    ∀ {B D : A.Bundle} (a : B ⟶ᵦ c.obj X) (b : c.obj Y ⟶ᵦ D) (p : B ⟶ᵦ D),
      b.fiber ∘ₒ c.map g ∘ₒ a.fiber = p.fiber →
      ((c.here r).red t).map b.obj ∘ₒ φ ∘ₒ ((c.here r).red t).map a.obj =
        ((c.here r).red t).map p.obj

open scoped Classical in
def lmap (r : Region Ω) (t : ℝ) (f : X.Mat Y) :
    (c.here r).R t (c.obj X) ⟶ₒ (c.here r).R t (c.obj Y) :=
  if h : ∃ φ, c.Compatible r t f φ then h.choose else 0

theorem compatible_lmap_of_exists {r : Region Ω} {t : ℝ} {f : X.Mat Y}
    (h : ∃ φ, c.Compatible r t f φ) :
    c.Compatible r t f (c.lmap r t f) := by
  rw [lmap, dite_eq_left h]
  exact h.choose_spec

/-- Action on the reduced unit. -/
@[expose] def lscalar (r : Region Ω) (t : ℝ) (s : ℕ+ → ℂ) :
    (c.here r).R t A.unit ⟶ₒ (c.here r).R t A.unit :=
  ((c.here r).red t).map c.unitIso.obj.hom ∘ₒ
    c.lmap r t (.scalar .unit s) ∘ₒ ((c.here r).red t).map c.unitIso.obj.symm.hom

/-- Compatibility of a projection with tensor. -/
@[expose] def IsTensorProjection (r : Region Ω) (t : ℝ) (X Y : Space)
    (p : (c.here r).R t (c.obj (X.tens Y)) ⟶ₒ
      (c.here r).R t (c.obj X) ⊗ₒ (c.here r).R t (c.obj Y)) : Prop :=
  p ∘ₒ (c.here r).proj t _ =
    (c.here r).proj t _ ⊗ₕ (c.here r).proj t _ ∘ₒ (c.tensIso X Y).obj.hom

end

/-- Lemmas governing the local action. -/
class LocalAPI : Prop where
  compatible_lmap {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} (t : ℝ) {X Y : Space} {f : X.Mat Y}
      (hf : f.LocalCost r 0) :
    c.Compatible r t f (c.lmap r t f)
  exists_span {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} {X Y : Space} {f : X.Mat Y}
      (hg : f.Good Ω) (hf : f.LocalCost r 0) :
    ∃ (B : A.Bundle) (p : B ⟶ᵦ c.obj X) (q : B ⟶ᵦ c.obj Y),
      c.map f ∘ₒ p.fiber = q.fiber ∧ ∀ t, Function.Bijective (((c.here r).red t).map p.obj)
  lmap_one {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      (r : Region Ω) (t : ℝ) (X : Space) :
    c.lmap r t 1 = ((c.here r).R t (c.obj X)).id
  lmap_zero {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      (r : Region Ω) (t : ℝ) {X Y : Space} (h : X.grade = Y.grade) :
    c.lmap r t (0 : X.Mat Y) = 0
  lmap_add {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} (t : ℝ) {X Y : Space} {f g : X.Mat Y}
      (h : X.grade = Y.grade) (hf : f.LocalCost r 0) (hg : g.LocalCost r 0) :
    c.lmap r t (f + g) = c.lmap r t f + c.lmap r t g
  lmap_neg {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} (t : ℝ) {X Y : Space} {f : X.Mat Y}
      (h : X.grade = Y.grade) (hf : f.LocalCost r 0) :
    c.lmap r t (-f) = -c.lmap r t f
  lmap_sub {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} (t : ℝ) {X Y : Space} {f g : X.Mat Y}
      (h : X.grade = Y.grade) (hf : f.LocalCost r 0) (hg : g.LocalCost r 0) :
    c.lmap r t (f - g) = c.lmap r t f - c.lmap r t g
  lmap_mul {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} (t : ℝ) {X Y Z : Space} {g : Y.Mat Z} {f : X.Mat Y}
      (h' : Y.grade = Z.grade) (h : X.grade = Y.grade)
      (hg : g.LocalCost r 0) (hf : f.LocalCost r 0) :
    c.lmap r t (g * f) = c.lmap r t g ∘ₒ c.lmap r t f
  lmap_congr {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} {t : ℝ} {X Y : Space} {f g : X.Mat Y}
      (h : X.grade = Y.grade) (hf : f.LocalCost r 0) (hd : (f - g).LocalCost r (-t)) :
    c.lmap r t f = c.lmap r t g
  lmap_eq_zero {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} {t : ℝ} {X Y : Space} {f : X.Mat Y}
      (h : X.grade = Y.grade) (hd : f.LocalCost r (-t)) :
    c.lmap r t f = 0
  shorter_lmap {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} {s t : ℝ} (hst : s ≤ t) {X Y : Space} {f : X.Mat Y}
      (h : X.grade = Y.grade) (hf : f.LocalCost r 0) :
    (c.here r).shorter hst _ ∘ₒ c.lmap r t f = c.lmap r s f ∘ₒ (c.here r).shorter hst _
  map_sp_lmap_le {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} (t : ℝ) {X Y : Space} {f : X.Mat Y}
      (hg : f.Good Ω) (hf : f.LocalCost r 0)
      {U : (c.obj X).Cut} {V : (c.obj Y).Cut}
      (hU : (c.obj X).Good U) (hV : (c.obj Y).Good V)
      (h : (c.map f).map U ≤ V) :
    (c.lmap r t f).map ((c.here r).sp t _ U) ≤ (c.here r).sp t _ V
  sync_lmap {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} (d : (c.here r).Spec) (t : ℝ) {X Y : Space} {f : X.Mat Y}
      (hg : f.Good Ω) (hf : f.LocalCost r 0) :
    (⟨c.here r, d⟩ : A.Place).Sync t (c.obj X) (c.obj Y) (c.map f) (c.lmap r t f)
  lmap_tens {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} {t : ℝ} {X Y Z W : Space} {f : X.Mat Y} {g : Z.Mat W}
      (h : X.grade = Y.grade) (h' : Z.grade = W.grade)
      (hf : f.LocalCost r 0) (hg : g.LocalCost r 0)
      {p} {q} (hp : c.IsTensorProjection r t X Z p) (hq : c.IsTensorProjection r t Y W q) :
    q ∘ₒ c.lmap r t (f.tens g) = c.lmap r t f ⊗ₕ c.lmap r t g ∘ₒ p
  ker_lmap_scalar {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} (X : Space) {s : ℕ+ → ℂ} {d t : ℝ}
      (hd : 0 ≤ d) (hdt : d ≤ t) (hne : ∀ᶠ D in dlarge, s D ≠ 0)
      (hs : (Mat.scalar .unit s).LocalCost r (-d))
      (hi : (Mat.scalar .unit s⁻¹).LocalCost r d) :
    (c.lmap r t (.scalar X s)).ker =
      ((c.here r).shorter (sub_le_self t hd) (c.obj X).obj).ker
  range_lmap_scalar {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω) [c.HasPlaces]
      {r : Region Ω} (X : Space) {s : ℕ+ → ℂ} {d t : ℝ}
      (hd : 0 ≤ d) (hdt : d ≤ t) (hne : ∀ᶠ D in dlarge, s D ≠ 0)
      (hs : (Mat.scalar .unit s).LocalCost r (-d))
      (hi : (Mat.scalar .unit s⁻¹).LocalCost r d) :
    (c.lmap r t (.scalar X s)).range = ((c.here r).shorter hdt (c.obj X).obj).ker

export LocalAPI (
  compatible_lmap exists_span
  lmap_one lmap_zero lmap_add lmap_neg lmap_sub lmap_mul
  lmap_congr lmap_eq_zero shorter_lmap map_sp_lmap_le sync_lmap lmap_tens
  ker_lmap_scalar range_lmap_scalar)

end OAI.NumberTheory.BSD.AC.Coord
