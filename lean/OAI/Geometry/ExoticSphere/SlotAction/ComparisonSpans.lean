import OAI.CategoryTheory.PointedTensorProduct
import OAI.Geometry.ExoticSphere.SlotAction.TensorGenerators

/-!
A compatible span of pointed comparisons induces a comparison on paired objects.
-/

/-! Extend across a span of Morita legs. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.Pointed
open scoped Morita

open OAI.CategoryTheory.DG _root_.CategoryTheory

variable {X Y Z : PointedCategory}

theorem strict_splitContexts (f : X.dgc ⟶ Y.dgc)
    (h : f.obj X.basepoint = Y.basepoint) (w : WeakEq f) :
    (PointedFunctor.strict X Y f h).IsMoritaEquivalence :=
  ⟨(PointedFunctor.fullyFaithful_of (Morita.toQuasiFunctor f) h).mpr
      ((DGCat.qff_iff_quasiFunctor f).mp w.1),
    ((PointedFunctor.strict X Y f h).generates_of_represents f.obj
      (PointedFunctor.represents_strict f h)).mpr w.2⟩

theorem strict_total (f : X.dgc ⟶ Y.dgc)
    (h : f.obj X.basepoint = Y.basepoint)
    (ff : DGCat.QuasiFullyFaithful f) (onto : Function.Surjective f.obj) :
    (PointedFunctor.strict X Y f h).IsEquivalence := by
  refine ⟨(PointedFunctor.fullyFaithful_of (Morita.toQuasiFunctor f) h).mpr
      ((DGCat.qff_iff_quasiFunctor f).mp ff), ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := onto y
  exact ⟨_, PointedFunctor.represents_strict f h x⟩

structure ComparisonSpan (u : PointedFunctor X Y) (v : PointedFunctor X Z) where
  trans : PointedFunctor Y Z
  reach : u ≫ᵥ trans = v
  morita : u.IsMoritaEquivalence
  iso : trans.IsEquivalence

namespace ComparisonSpan

variable {u : PointedFunctor X Y} {v : PointedFunctor X Z}

def ofMorita (m : u.IsMoritaEquivalence) (n : v.IsMoritaEquivalence)
    (d : Y.category.IsComplete) (e : Z.category.IsComplete) : ComparisonSpan u v where
  trans := m.extend v e
  reach := m.compose_extend v e
  morita := m
  iso := by
    refine PointedFunctor.IsMoritaEquivalence.iso ?_ d
    rw [← m.compose_iff, m.compose_extend]
    exact n

variable (b : ComparisonSpan u v)

theorem presents :
    ∃ k : BasedEquivalence Y.category Z.category Y.basepoint Z.basepoint, ∀ y,
      b.trans.Represents y (k.obj y) := by
  obtain ⟨f, h, e⟩ := b.trans.exists_marked
  refine ⟨⟨f, ⟨?_, ?_⟩, h⟩, ?_⟩
  · rw [← PointedFunctor.fullyFaithful_marked f h, e]; exact b.iso.fullyFaithful
  · intro z
    obtain ⟨y, r⟩ := b.iso.essentiallySurjective z
    rw [← e] at r
    obtain ⟨p⟩ := r.iso (PointedFunctor.represents_marked f h y)
    exact ⟨y, _, p, rfl⟩
  · change ∀ y, b.trans.Represents y (f.obj y)
    rw [← e]
    exact PointedFunctor.represents_marked f h

def pt : BasedEquivalence Y.category Z.category Y.basepoint Z.basepoint := b.presents.choose

theorem sends (y) : b.trans.Represents y (b.pt.obj y) :=
  b.presents.choose_spec y

theorem like {x y z} (f : u.Represents x y) (g : v.Represents x z) :
    Z.category.Isomorphic (b.pt.obj y) z :=
  (PointedFunctor.represents_compose f (b.sends y)).iso (by rw [b.reach]; exact g)

variable {A W E : PointedCategory}
variable {ua : PointedFunctor A W} {va : PointedFunctor A E}
variable (a : ComparisonSpan ua va)

def box (a : ComparisonSpan ua va) (b : ComparisonSpan u v) :
    ComparisonSpan (ua.tensor u) (va.tensor v) where
  trans := a.trans.tensor b.trans
  reach := by rw [PointedFunctor.compose_tensor,a.reach,b.reach]
  morita := a.morita.tensor b.morita
  iso := a.iso.tensor b.iso

theorem square {r : PointedFunctor A X} {s : PointedFunctor W Y} {t : PointedFunctor E Z}
    (mid : ua ≫ᵥ s = r ≫ᵥ u) (far : va ≫ᵥ t = r ≫ᵥ v) :
    a.trans ≫ᵥ t = s ≫ᵥ b.trans := by
  apply a.morita.precancel
  rw [← PointedFunctor.assoc, a.reach, far, ← PointedFunctor.assoc ua, mid, PointedFunctor.assoc,
      b.reach]

theorem lift_pair {R : PointedCategory} {r : PointedFunctor A X} {s : PointedFunctor W Y}
    {i : PointedFunctor A R} {π : PointedFunctor R E} {t : PointedFunctor R Z}
    (mid : ua ≫ᵥ s = r ≫ᵥ u)
    (layer : i ≫ᵥ π = va) (far : i ≫ᵥ t = r ≫ᵥ v) (h : π.IsEquivalence) :
    ∃ j : PointedFunctor W R, j ≫ᵥ π = a.trans ∧ j ≫ᵥ t = s ≫ᵥ b.trans := by
  refine ⟨a.trans ≫ᵥ h.inv, ?_, ?_⟩
  · rw [PointedFunctor.assoc, h.inv_compose, PointedFunctor.compose_unit]
  · rw [PointedFunctor.assoc]
    apply square b a mid
    rw [← layer, PointedFunctor.assoc, ← PointedFunctor.assoc π, h.compose_inv,
      PointedFunctor.unit_compose, far]

end ComparisonSpan

end SlotAction

end

end OAI.Geometry.ExoticSphere
