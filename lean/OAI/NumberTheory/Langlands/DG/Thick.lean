module

public import OAI.NumberTheory.Langlands.DG.Scope
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriCat.Thick
import OAI.NumberTheory.Langlands.DG.Full
import OAI.NumberTheory.Langlands.TriCat.StableImage

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Finite witnessing of thick saturation.
-/

open _root_.CategoryTheory Limits

private theorem retract_preimage {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [F.Full] [F.Faithful] {X Y}
    (r : Retract (F.obj X) (F.obj Y)) : Nonempty (Retract X Y) :=
  ⟨⟨F.preimage r.i,F.preimage r.r,F.map_injective (by simp)⟩⟩

namespace cpx

variable {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℚ C]
  {X Y Z : (cpx C).Obj} {p : C → Prop}

local instance full (p : C → Prop) : (map (FullDom.inc p)).h.Full :=
  (qff_map_inc p).full

local instance faithful (p : C → Prop) : (map (FullDom.inc p)).h.Faithful :=
  (qff_map_inc p).faithful

theorem scope_ext (hx : Cover X p) (hy : Cover Y p) (hz : Cover Z p)
    (e : (cpx C).triCat.ext X Y Z) :
    (cpx (FullDom p)).triCat.ext (scope p X hx) (scope p Y hy) (scope p Z hz) :=
  (map (FullDom.inc p)).exact.reflect_ext e

theorem scope_isZero (hx : Cover X p) (e : IsZero X) : IsZero (scope p X hx) :=
  (IsZero.iff_id_eq_zero _).mpr ((map (FullDom.inc p)).h.map_injective (e.eq_of_src _ _))

variable (P : ∀ p : C → Prop, (cpx (FullDom p)).Obj → Prop)

/-- Eventually, when domain includes a sufficiently large finite set. -/
def FiniteScope (X : (cpx C).Obj) : Prop :=
  ∃ L : Set C, L.Finite ∧ ∀ p : C → Prop, (∀ a ∈ L, p a) →
    ∃ h : Cover X p, P p (scope p X h)

variable {P}

theorem finiteScope_of_cover (h : ∀ p (hx : Cover X p), P p (scope p X hx)) :
    FiniteScope P X :=
  ⟨Set.range X.cell, Set.finite_range _, fun p s => ⟨fun i => s _ ⟨i,rfl⟩,h p _⟩⟩

theorem finiteScope_pair
    (m : ∀ p (hx : Cover X p) (hy : Cover Y p) (hz : Cover Z p),
      P p (scope p X hx) → P p (scope p Y hy) → P p (scope p Z hz))
    (x : FiniteScope P X) (y : FiniteScope P Y) : FiniteScope P Z := by
  obtain ⟨L,u,x⟩ := x
  obtain ⟨M,v,y⟩ := y
  refine ⟨_, (u.union v).union (Set.finite_range Z.cell), fun p s => ?_⟩
  obtain ⟨hx,x⟩ := x p (fun a h => s a (.inl (.inl h)))
  obtain ⟨hy,y⟩ := y p (fun a h => s a (.inl (.inr h)))
  exact ⟨fun i => s _ (.inr ⟨i,rfl⟩),m p hx hy _ x y⟩

theorem thick_finiteScope (h : ∀ p, (cpx (FullDom p)).triCat.Thick (P p)) :
    (cpx C).triCat.Thick (FiniteScope P) where
  zero := finiteScope_of_cover (fun p hx => (h p).toStable.via_zero (scope_isZero hx (isZero_zero _)))
  left e := finiteScope_pair (fun p hy hz hx => (h p).left (scope_ext hx hy hz e))
  mid e := finiteScope_pair (fun p hx hz hy => (h p).mid (scope_ext hx hy hz e))
  right e := finiteScope_pair (fun p hx hy hz => (h p).right (scope_ext hx hy hz e))
  retract r y := by
    refine finiteScope_pair ?_ y y
    intro p hy _ hx py _
    exact (h p).retract (retract_preimage (map (FullDom.inc p)).h r).some py

/-- Each object in the thick closure belongs already via a finite scope. -/
theorem thick_has_finiteScope (neg : (cpx C).Obj → Prop)
    (X) (x : (cpx C).triCat.thick neg X) :
    FiniteScope (fun p => (cpx (FullDom p)).triCat.thick
      (fun Y => neg ((map (FullDom.inc p)).obj Y))) X :=
  x _ (thick_finiteScope fun p => (cpx (FullDom p)).triCat.thick_isThick _)
    (fun _ y => finiteScope_of_cover fun p _ =>
      (cpx (FullDom p)).triCat.le_thick _ _ y)

end cpx
end OAI.NumberTheory.Langlands.DG
