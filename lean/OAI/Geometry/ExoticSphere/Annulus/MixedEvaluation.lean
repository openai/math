import OAI.Geometry.ExoticSphere.Diagram.RegionEmbedding
import OAI.Geometry.Skein.ColoredLinks
import OAI.Geometry.Skein.FramedCurve.ProductHeight
import OAI.Geometry.Skein.PerfectAction
import OAI.Geometry.Skein.WritheShift

/-!
Specify the value of a mixed diagram under motion, crossings, removal of circles and changes of
framing.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams
open Set Function
open Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases

/-- Geometric facts used with the mixed-link calculus. This data includes writhe for bounding
mixed links. -/
structure FramedDiagrams where
  writhe (X : Manifold.Collars.OrientedManifold 3) : ColoredLink X.toOpenManifold → ℤ
  writhe_empty (X : Manifold.Collars.OrientedManifold 3) : writhe X (ColoredLink.empty _) = 0
  writhe_move (X : Manifold.Collars.OrientedManifold 3) {m n} : ColoredLink.Isotopic m n → writhe X m = writhe X n
  writhe_place {X Y : Manifold.Collars.OrientedManifold 3} (f : Manifold.Collars.OrientedEmbedding X Y) {m : ColoredLink X.toOpenManifold} :
    m.charge = 0 → writhe Y (m.place f) = writhe X m
  writhe_diagramSystem {J : Type} [Fintype J] {X : J → Manifold.Collars.OrientedManifold 3} {Y : Manifold.Collars.OrientedManifold 3}
    (f : ∀ j, Manifold.Collars.OrientedEmbedding (X j) Y) (d)
    (m : ∀ j, ColoredLink (X j).toOpenManifold) :
    (∀ j, (m j).charge = 0) →
    writhe Y (ColoredLink.pack f d m) = ∑ j, writhe (X j) (m j)
  /-- Vertical lift criterion including level links. -/
  writhe_graph (P : Manifold.Collars.OrientedManifold 2) (m : ColoredLink (Inner P.cylinder)) :
    m.charge = 0 → InjOn Prod.fst m.s →
    (∀ x ∈ m.s, (m.blue + m.red) x (0, (1 : ℝ)) 0 ≠ 0) →
    writhe P.cylinder.inside m = 0

  draw (X : Manifold.Collars.OrientedManifold 3) {w} : CompactFraming X.toOpenManifold w → ∃ a : Ribbon X.toOpenManifold, a.CompatibleFrame w
  orient (X : Manifold.Collars.OrientedManifold 3) (a : Ribbon X.toOpenManifold) :
    ∃ w, CompactFraming X.toOpenManifold w ∧ a.CompatibleFrame w
  parity (X : Manifold.Collars.OrientedManifold 3) {a : Ribbon X.toOpenManifold} {u w} :
    a.AdmitsFraming u → CompactFraming X.toOpenManifold w → Skein.TangleCategory.support w = a.s →
    ∃ v, u = cohomologyClass X.toOpenManifold w + (v + v)
  realize (X : Manifold.Collars.OrientedManifold 3) (u : Charge X) :
    ∃ w, CompactFraming X.toOpenManifold w ∧ cohomologyClass X.toOpenManifold w = u
  correct (X : Manifold.Collars.OrientedManifold 3) {a : Ribbon X.toOpenManifold} {u} :
    a.AdmitsFraming u → ∃ m : ColoredLink X.toOpenManifold, a.CompatibleFrame m.blue ∧ m.charge = u

  regular {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Background h M} (t : DecoratedTangle i) :
    i.Closed → CompactFraming (Inner M) t.tangle.w
  exists_tangle_with_framing {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Background h M} {w} :
    CompactFraming (Inner M) w → i.RealizedClosedWeight (cohomologyClass (Inner M) w) →
    ∃ t : DecoratedTangle i, t.tangle.w = w
  live_bare {M : Manifold.Collars.CollaredPiece 2} {i : Background .bare M} :
    i.Closed → ∀ u, i.RealizedClosedWeight u
  unique_live {M : Manifold.Collars.CollaredPiece 2} {i : Background .lifted M} {u v} :
    i.RealizedClosedWeight u → i.RealizedClosedWeight v → u = v

variable {F : Skein.TangleOperad} {S : CategoryTheory.BigradedDG.Morita.BundledCategory}

def circleShift (b : Bool) : Algebra.BigradedComplex.Degree :=
  if b then (0, 1) else (0, -1)

abbrev CircleSplitting (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (x y : S) : Prop :=
  ∃ z : Bool → S, (∀ b, Nonempty (S.ShiftedIso y (z b) (circleShift b))) ∧
    Nonempty (S.Biproduct z x)

def Curl (S : CategoryTheory.BigradedDG.Morita.BundledCategory)
    (A B : Skein.ResolutionCube.GradedFamily S) (n : ℤ) :
    Prop :=
  ∀ {k : ℤ} {x y}, S.ShiftedIso x y (0, -n) →
    (x ∈ A (k+n) ↔ y ∈ B k)

structure MixedEvaluation (F : Skein.TangleOperad) extends FramedDiagrams where

  coloredValues {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : Skein.TangleOperad.Color h M) (m : ColoredLink (Inner M)) : Set (F.category i)
  coloredValues_ne {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M} {m} :
    (coloredValues i m).Nonempty ↔ i.background.RealizedClosedWeight m.charge
  coloredValues_like {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M} {m x y} :
    x ∈ coloredValues i m → (F.category i).Isomorphic x y → y ∈ coloredValues i m
  coloredValues_move {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : Skein.TangleOperad.Color h M) {m n} :
    ColoredLink.Isotopic m n → coloredValues i m = coloredValues i n
  coloredValues_cancel {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : Skein.TangleOperad.Color h M) {m n} :
    ColoredLink.Cancel M.inside.orientation m n → coloredValues i m = coloredValues i n

  coloredValues_blueOnly {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M} {w t x} :
    x ∈ coloredValues i (ColoredLink.blueLink w t) ↔
      i.background.Closed ∧ ∃ a : DecoratedTangle i.background, a.tangle.w = w ∧ (F.category i).Isomorphic (F.objectOfTangle i a) x
  coloredValues_unique {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M} {m x y} :
    x ∈ coloredValues i m → y ∈ coloredValues i m →
    ∃ p, IdentityPlacement i.background p ∧ (F.category i).Isomorphic (F.one i i p x) y
  coloredValues_bare {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color .bare M} {m x y} :
    x ∈ coloredValues i m → y ∈ coloredValues i m → (F.category i).Isomorphic x y
  coloredValues_erase {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color .lifted M} {m x} :
    x ∈ coloredValues i m → (F.forgetPhase i).obj x ∈ coloredValues i.forgetPhase m
  coloredValues_place {h : PhaseMode} {J : Type} [Fintype J] {M : J → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ j, Skein.TangleOperad.Color h (M j)) (k : Skein.TangleOperad.Color h N) (p : Insertion (fun j => (i j).background) k.background)
    (blank : p.SupportedOnImages) (cl : k.background.Closed)
    {m : ∀ j, ColoredLink (Inner (M j))} {x} :
    (∀ j, x j ∈ coloredValues (i j) (m j)) →
    F.insertion i k p x ∈ coloredValues k (ColoredLink.pack p.placements p.disjoint_ranges m)

  coloredValues_build {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M} {m x} :
    x ∈ coloredValues i m → (F.category i).GeneratedInDegrees (F.objectOfTangle i) (fun t _ => t.wt = m.charge) x

  normalizedValues {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : Skein.TangleOperad.Color h M)
    (u : Charge M.inside) (a : Ribbon (Inner M)) : Skein.ResolutionCube.GradedFamily (F.category i)

  normalizedValues_spec {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M} {u a k x} :
    x ∈ normalizedValues i u a k ↔
      ∃ m : ColoredLink (Inner M), a.CompatibleFrame m.blue ∧ m.charge = u ∧
        ∃ y ∈ coloredValues i m, ∃ d : ℤ,
          (u = 0 → writhe M.inside m + k = 2*d) ∧
          Nonempty ((F.category i).ShiftedIso y x (AnnularWords.writheShift d))

  normalizedValues_get {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M} {u a k x} :
    NoTwoTorsion M.inside.X → x ∈ normalizedValues i u a k →
    ∀ (m : ColoredLink (Inner M)), a.CompatibleFrame m.blue → m.charge = u →
      ∃ y ∈ coloredValues i m, ∃ d : ℤ,
        (u = 0 → writhe M.inside m + k = 2*d) ∧
        Nonempty ((F.category i).ShiftedIso y x (AnnularWords.writheShift d))

  move {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : Skein.TangleOperad.Color h M) (u) {a b} :
    Ribbon.Isotopic a b → normalizedValues i u a = normalizedValues i u b

  cross {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : Skein.TangleOperad.Color h M) (u) {t} :
    Diagram.Cut M.inside.orientation t →
    Skein.ResolutionCube.CrossingTriangle (normalizedValues i u (t 0)) (normalizedValues i u (t 1)) (normalizedValues i u (t 2))

  removeCircle {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M} {u a b k x} :
    Ribbon.LocalPrism M.inside.orientation a b →
    (x ∈ normalizedValues i u a k ↔ ∃ y ∈ normalizedValues i u b k, CircleSplitting (F.category i) x y)

  curl {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : Skein.TangleOperad.Color h M) (u) {a b n} :
    Ribbon.Twist M.inside.orientation a b n →
    Curl (F.category i) (normalizedValues i u a) (normalizedValues i u b) n

  reframe {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (i : Skein.TangleOperad.Color h M) (u) {a b : Ribbon (Inner M)} :
    a.s = b.s → ∃ n, Curl (F.category i) (normalizedValues i u a) (normalizedValues i u b) n

  /-- Placement has exact output bound if all inputs are centered. -/
  normalizedValues_place {h : PhaseMode} {J : Type} [Fintype J] {M : J → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ j, Skein.TangleOperad.Color h (M j)) (r : Skein.TangleOperad.Color h N) (p : Insertion (fun j => (i j).background) r.background)
    (blank : p.SupportedOnImages) (cl : r.background.Closed)
    {a : ∀ j, Ribbon (Inner (M j))} {u : ∀ j, Charge (M j).inside}
    {k : J → ℤ} {x} :
    (∀ j, x j ∈ normalizedValues (i j) (u j) (a j) (k j)) →
    ∃ l, ((∀ j, u j = 0) → l = ∑ j, k j) ∧
      F.insertion i r p x ∈ normalizedValues r (p.wt u) (p.fiber a) l

  normalizedValues_unique {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M} {u a k l x y} :
    NoTwoTorsion M.inside.X →
    x ∈ normalizedValues i u a k → y ∈ normalizedValues i u a l →
    ∃ p, IdentityPlacement i.background p ∧ ∃ d : ℤ,
      (u = 0 → k + 2*d = l) ∧
      Nonempty ((F.category i).ShiftedIso (F.one i i p x) y (AnnularWords.writheShift d))

namespace MixedEvaluation

def val {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (g : MixedEvaluation F)
    (i : Skein.TangleOperad.Color h M) (u : Charge M.inside) (a : Ribbon (Inner M)) :
    Set (F.category i) :=
  {x | ∃ k, x ∈ g.normalizedValues i u a k}

end MixedEvaluation
end Annulus.MixedDiagrams

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams
open Set Function
open Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases

namespace MixedEvaluation

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {F : Skein.TangleOperad} (g : MixedEvaluation F)
variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : Skein.TangleOperad.Color h M}
variable {a b : Ribbon (Inner M)} {m : ColoredLink (Inner M)}
variable {u : Charge M.inside} {k l : ℤ} {x y : F.category i}

theorem normalizedValues_shift (j : x ∈ g.normalizedValues i u a k)
    {n} (c : (F.category i).ShiftedIso x y (AnnularWords.writheShift n)) {k'}
    (e : k + 2*n = k' := by omega) : y ∈ g.normalizedValues i u a k' := by
  obtain ⟨w, fit, p, v, hv, d, q, ⟨f⟩⟩ := g.normalizedValues_spec.mp j
  exact g.normalizedValues_spec.mpr ⟨w, fit, p, v, hv, n+d,
    fun h => by have := q h; omega, by rw [AnnularWords.writheShift_add]; exact ⟨f.trans c⟩⟩

theorem normalizedValues_like (j : x ∈ g.normalizedValues i u a k)
    (c : (F.category i).Isomorphic x y) :
    y ∈ g.normalizedValues i u a k :=
  g.normalizedValues_shift j (n := 0) c.some.change

theorem val_shift (j : x ∈ g.val i u a)
    {n} (c : (F.category i).ShiftedIso x y (AnnularWords.writheShift n)) :
    y ∈ g.val i u a :=
  let ⟨k, j⟩ := j
  ⟨k+2*n, g.normalizedValues_shift j c⟩

theorem val_like (j : x ∈ g.val i u a) (c : (F.category i).Isomorphic x y) :
    y ∈ g.val i u a :=
  g.val_shift j (n := 0) c.some.change

theorem normalizedValues_val (j : x ∈ g.normalizedValues i u a k) : x ∈ g.val i u a :=
  ⟨_, j⟩

theorem normalizedValues_const (h : u ≠ 0) : g.normalizedValues i u a k = g.val i u a := by
  refine Set.Subset.antisymm (fun _ => g.normalizedValues_val) ?_
  rintro x ⟨k, j⟩
  obtain ⟨w, f, t, v, hv, d, _, p⟩ := g.normalizedValues_spec.mp j
  exact g.normalizedValues_spec.mpr ⟨w, f, t, v, hv, d, fun e => (h e).elim, p⟩

theorem normalizedValues_coloredValues (fit : a.CompatibleFrame m.blue)
    (j : x ∈ g.coloredValues i m) :
    x ∈ g.normalizedValues i m.charge a (-g.writhe M.inside m) :=
  g.normalizedValues_spec.mpr ⟨m, fit, rfl, x, j, 0, fun _ => by omega, ⟨.refl ..⟩⟩

theorem val_coloredValues (fit : a.CompatibleFrame m.blue) (j : x ∈ g.coloredValues i m) :
    x ∈ g.val i m.charge a :=
  g.normalizedValues_val (g.normalizedValues_coloredValues fit j)

theorem val_live (j : x ∈ g.val i u a) : i.background.RealizedClosedWeight u := by
  obtain ⟨_, j⟩ := j
  obtain ⟨_, _, rfl, _, h', _⟩ := g.normalizedValues_spec.mp j
  exact g.coloredValues_ne.mp ⟨_, h'⟩

theorem val_accept (j : x ∈ g.val i u a) : a.AdmitsFraming u := by
  obtain ⟨_, j⟩ := j
  obtain ⟨m, f, rfl, _⟩ := g.normalizedValues_spec.mp j
  exact (f.accept m.compactFramingBlue).even _

theorem val_ne :
    (g.val i u a).Nonempty ↔ i.background.RealizedClosedWeight u ∧ a.AdmitsFraming u := by
  refine ⟨fun ⟨_, h⟩ => ⟨g.val_live h, g.val_accept h⟩, fun ⟨l, ac⟩ => ?_⟩
  obtain ⟨m, f, rfl⟩ := g.correct M.inside ac
  obtain ⟨x, h⟩ := (g.coloredValues_ne (i := i) (m := m)).mpr l
  exact ⟨_, g.val_coloredValues f h⟩

theorem val_unique (free : NoTwoTorsion M.inside.X)
    (j : x ∈ g.val i u a) (k : y ∈ g.val i u a) :
    ∃ p, IdentityPlacement i.background p ∧ ∃ d : ℤ,

      Nonempty ((F.category i).ShiftedIso (F.one i i p x) y (AnnularWords.writheShift d)) := by
  obtain ⟨_, j⟩ := j
  obtain ⟨_, k⟩ := k
  obtain ⟨p, v, d, _, c⟩ := g.normalizedValues_unique free j k
  exact ⟨p, v, d, c⟩

theorem normalizedValues_unique_like (free : NoTwoTorsion M.inside.X)
    (j : x ∈ g.normalizedValues i 0 a k) (l : y ∈ g.normalizedValues i 0 a k) :
    ∃ p, IdentityPlacement i.background p ∧ (F.category i).Isomorphic (F.one i i p x) y := by
  obtain ⟨p, v, d, h, ⟨c⟩⟩ := g.normalizedValues_unique free j l
  have : d = 0 := by specialize h rfl; omega
  subst d
  exact ⟨p, v, ⟨c.iso⟩⟩

theorem val_build (j : x ∈ g.val i u a) :
    (F.category i).GeneratedInDegrees (F.objectOfTangle i) (fun t _ => t.wt = u) x := by
  obtain ⟨_, j⟩ := j
  obtain ⟨_, _, rfl, _, h, _, _, ⟨c⟩⟩ := g.normalizedValues_spec.mp j
  exact (g.coloredValues_build h).shift (F.shift _) (fun _ _ => id) c

theorem normalizedValues_erase {i : Skein.TangleOperad.Color .lifted M} {x}
    (j : x ∈ g.normalizedValues i u a k) :
    (F.forgetPhase i).obj x ∈ g.normalizedValues i.forgetPhase u a k := by
  obtain ⟨m, f, w, _, h, d, l, ⟨c⟩⟩ := g.normalizedValues_spec.mp j
  exact g.normalizedValues_spec.mpr ⟨m, f, w, _, g.coloredValues_erase h, d, l,
      ⟨c.map (F.forgetPhase i)⟩⟩

theorem val_erase {i : Skein.TangleOperad.Color .lifted M} {x}
    (j : x ∈ g.val i u a) :
    (F.forgetPhase i).obj x ∈ g.val i.forgetPhase u a :=
  let ⟨_, j⟩ := j
  ⟨_, g.normalizedValues_erase j⟩

section Place

variable {J : Type} [Fintype J] {M : J → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}
    (i : ∀ j, Skein.TangleOperad.Color h (M j)) (r : Skein.TangleOperad.Color h N)
      (p : Insertion (fun j => (i j).background) r.background)

theorem place (blank : p.SupportedOnImages) (cl : r.background.Closed)
    {a : ∀ j, Ribbon (Inner (M j))} {k : J → ℤ} {x}
    (hx : ∀ j, x j ∈ g.normalizedValues (i j) 0 (a j) (k j)) :
    F.insertion i r p x ∈ g.normalizedValues r 0 (p.fiber a) (∑ j, k j) := by
  obtain ⟨_, h, v⟩ := g.normalizedValues_place i r p blank cl (u := fun _ => 0) hx
  specialize h (fun _ => rfl)
  simpa [h, Insertion.wt] using v

theorem val_place (blank : p.SupportedOnImages) (cl : r.background.Closed)
    {a : ∀ j, Ribbon (Inner (M j))} {u : ∀ j, Charge (M j).inside}
    {x} (hx : ∀ j, x j ∈ g.val (i j) (u j) (a j)) :
    F.insertion i r p x ∈ g.val r (p.wt u) (p.fiber a) := by
  choose k v using hx
  obtain ⟨_, _, w⟩ := g.normalizedValues_place i r p blank cl v
  exact g.normalizedValues_val w

end Place

section Bare

variable {i : Skein.TangleOperad.Color .bare M} {x y : F.category i}

theorem normalizedValues_bare (free : NoTwoTorsion M.inside.X)
    (j : x ∈ g.normalizedValues i u a k) (p : y ∈ g.normalizedValues i u a l) :
    ∃ d : ℤ, (u = 0 → k + 2*d = l) ∧ Nonempty ((F.category i).ShiftedIso x y
        (AnnularWords.writheShift d)) := by
  obtain ⟨m, f, w, _, h, d, r, ⟨b⟩⟩ := g.normalizedValues_spec.mp j
  obtain ⟨_, s, n, t, ⟨c⟩⟩ := g.normalizedValues_get free p m f w
  obtain ⟨e⟩ := g.coloredValues_bare h s
  refine ⟨n + -d, fun h => by have := r h; have := t h; omega, ?_⟩
  rw [AnnularWords.writheShift_add, AnnularWords.writheShift_neg,
      ← zero_add (-AnnularWords.writheShift d)]
  exact ⟨(b.symm.trans e.change).trans c⟩

theorem val_bare (free : NoTwoTorsion M.inside.X)
    (j : x ∈ g.val i u a) (l : y ∈ g.val i u a) :
    ∃ d : ℤ, Nonempty ((F.category i).ShiftedIso x y (AnnularWords.writheShift d)) :=
  let ⟨_, j⟩ := j
  let ⟨_, l⟩ := l
  let ⟨d, _, c⟩ := g.normalizedValues_bare free j l
  ⟨d, c⟩

theorem normalizedValues_bare_like (free : NoTwoTorsion M.inside.X)
    (j : x ∈ g.normalizedValues i 0 a k) (p : y ∈ g.normalizedValues i 0 a k) :
    (F.category i).Isomorphic x y := by
  obtain ⟨d, h, ⟨c⟩⟩ := g.normalizedValues_bare free j p

  have : d = 0 := by specialize h rfl; omega
  subst d
  exact ⟨c.iso⟩

end Bare

section Actual

lemma coloredValues_actual (i : Skein.TangleOperad.Color h M) (t : DecoratedTangle i.background)
    (cl : i.background.Closed) :
    F.objectOfTangle i t ∈ g.coloredValues i (ColoredLink.blueLink t.tangle.w (g.regular t cl)) :=
  g.coloredValues_blueOnly.mpr ⟨cl, t, rfl, ⟨.refl ..⟩⟩

lemma normalizedValues_actual (i : Skein.TangleOperad.Color h M) (t : DecoratedTangle i.background)
    (cl : i.background.Closed)
    (fit : a.CompatibleFrame t.tangle.w) :
    F.objectOfTangle i t ∈ g.normalizedValues i t.wt a
      (-g.writhe M.inside (ColoredLink.blueLink t.tangle.w (g.regular t cl))) := by
  have h := g.normalizedValues_coloredValues (a := a) (j := g.coloredValues_actual i t cl) fit
  rwa [ColoredLink.charge_blueLink] at h

lemma val_actual (i : Skein.TangleOperad.Color h M) (t : DecoratedTangle i.background)
    (cl : i.background.Closed)
    (fit : a.CompatibleFrame t.tangle.w) :
    F.objectOfTangle i t ∈ g.val i t.wt a :=
  g.normalizedValues_val (g.normalizedValues_actual i t cl fit)

theorem normalizedValues_get_actual (free : NoTwoTorsion M.inside.X)
    (j : x ∈ g.normalizedValues i u a k)
    {w} (tw : CompactFraming (Inner M) w) (fit : a.CompatibleFrame w)
      (wt : cohomologyClass (Inner M) w = u) :
    ∃ t : DecoratedTangle i.background, t.tangle.w = w ∧ ∃ d : ℤ,
      (u = 0 → g.writhe M.inside (ColoredLink.blueLink w tw) + k = 2*d) ∧
      Nonempty ((F.category i).ShiftedIso (F.objectOfTangle i t) x
          (AnnularWords.writheShift d)) := by

  obtain ⟨_, h, d, e, ⟨c⟩⟩ := g.normalizedValues_get free j (ColoredLink.blueLink w tw) fit
    ((ColoredLink.charge_blueLink ..).trans wt)
  obtain ⟨_, t, f, ⟨l⟩⟩ := g.coloredValues_blueOnly.mp h
  exact ⟨t, f, d, e, by rw [← add_zero (AnnularWords.writheShift d)]; exact ⟨l.change.trans c⟩⟩

theorem val_get_actual (free : NoTwoTorsion M.inside.X)
    (j : x ∈ g.val i u a)
    {w} (tw : CompactFraming (Inner M) w) (fit : a.CompatibleFrame w)
      (wt : cohomologyClass (Inner M) w = u) :
    ∃ t : DecoratedTangle i.background, t.tangle.w = w ∧ ∃ d : ℤ,
      Nonempty ((F.category i).ShiftedIso (F.objectOfTangle i t) x (AnnularWords.writheShift d)) :=
  let ⟨_, j⟩ := j
  let ⟨t, f, d, _, c⟩ := g.normalizedValues_get_actual free j tw fit wt
  ⟨t, f, d, c⟩

end Actual

theorem val_move (i : Skein.TangleOperad.Color h M) (u) (j : Ribbon.Isotopic a b) :
    g.val i u a = g.val i u b := by
  unfold val; rw [g.move i u j]

theorem val_cross (i : Skein.TangleOperad.Color h M) (u) {t}
    (j : Diagram.Cut M.inside.orientation t) :
    Skein.ResolutionCube.FormsTriangles (g.val i u (t 0)) (g.val i u (t 1)) (g.val i u (t 2)) := by
  have o := g.cross i u j
  constructor
  · rintro x ⟨k, p⟩
    rw [show k = (k - 1) + 1 by omega] at p
    obtain ⟨y, z, q, r, h⟩ := (o _).left p
    exact ⟨y, z, g.normalizedValues_val q, g.normalizedValues_val r, h⟩
  · rintro y ⟨k, p⟩
    obtain ⟨x, z, q, r, h⟩ := (o _).middle p
    exact ⟨x, z, g.normalizedValues_val q, g.normalizedValues_val r, h⟩
  · rintro z ⟨k, p⟩
    rw [show k = (k + 1) - 1 by omega] at p
    obtain ⟨x, y, q, r, h⟩ := (o _).right p
    exact ⟨x, y, g.normalizedValues_val q, g.normalizedValues_val r, h⟩

theorem val_removeCircle (j : Ribbon.LocalPrism M.inside.orientation a b) :
    x ∈ g.val i u a ↔ ∃ y ∈ g.val i u b, CircleSplitting (F.category i) x y := by
  constructor
  · rintro ⟨_, p⟩; obtain ⟨y, q, r⟩ := (g.removeCircle j).mp p; exact ⟨y, g.normalizedValues_val q, r⟩
  · rintro ⟨y, ⟨_, p⟩, b⟩; exact ⟨_, (g.removeCircle j).mpr ⟨y, p, b⟩⟩

theorem val_reframe (same : a.s = b.s) (j : x ∈ g.val i u a) :
    ∃ y ∈ g.val i u b, ∃ d : ℤ, Nonempty ((F.category i).ShiftedIso x y (0, d)) := by
  obtain ⟨n, h⟩ := g.reframe i u same
  obtain ⟨k, j⟩ := j
  rw [show k = k - n + n by omega] at j
  have c : (F.category i).ShiftedIso x _ (0, -n) := (F.shift i).iso _ _
  exact ⟨_, ⟨_, (h c).mp j⟩, -n, ⟨c⟩⟩

include g

theorem accept_move (j : Ribbon.Isotopic a b) : a.AdmitsFraming u ↔ b.AdmitsFraming u := by
  have l := g.live_bare (i := (Skein.TangleOperad.Color.empty .bare M).background) rfl u
  have h (c : Ribbon (Inner M)) :
      (g.val (Skein.TangleOperad.Color.empty .bare M) u c).Nonempty ↔ c.AdmitsFraming u :=
    g.val_ne.trans (and_iff_right l)
  rw [← h, ← h, g.val_move _ u j]

end MixedEvaluation
end Annulus.MixedDiagrams

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams
open Set Function
open Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases

open AnnularWords
open OAI.Algebra.BigradedComplex
open Skein.TangleCategory hiding charge

variable {M : Manifold.Collars.CollaredPiece 2}

def ExchangeRealizable : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {a : Fin 3 → Picture M}, SkeinTriple a →
    ∃ t : Fin 3 → Ribbon (Inner M), Diagram.Cut M.inside.orientation t ∧
      ∀ i, (t i).s = Skein.TangleCategory.support (a i).w ∧
        ∀ x ∈ (t i).s, 0 < mark (a i) x ((t i).v x)

namespace FramedDiagrams

variable (g : FramedDiagrams)

include g in
lemma regular_pic (a : Picture M) : CompactFraming (Inner M) a.w :=
  g.regular (unphasedDecoratedTangle (Skein.TangleOperad.Color.empty .bare M).background a) rfl

include g in
lemma exists_pic {w} (tw : CompactFraming (Inner M) w) :
    ∃ a : Picture M, a.w = w := by
  obtain ⟨a, e⟩ :=
    g.exists_tangle_with_framing tw (g.live_bare (i := (Skein.TangleOperad.Color.empty .bare M).background) rfl _)
  exact ⟨a.tangle, e⟩

include g in
lemma wt_nil (a : DecoratedTangle (site (nil .lifted M))) : a.wt = 0 :=
  g.unique_live (a.realizedClosedWeight rfl) (nil_realizedClosedWeight ..)

open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

include g in
lemma no_halves (f : WritheCorrection.HasPhaseLift M) : NoTwoTorsion M.inside.X := by
  intro u hu
  obtain ⟨w, t, rfl⟩ := g.realize M.inside u
  obtain ⟨a, rfl⟩ := g.exists_pic t
  obtain ⟨v, h, c⟩ := IsLineClass.eq_zero (IsLineClass.mul t.pic t.pic) |>.mp hu
  suffices j : ∃ d : PhasedTangle (nil .lifted M), d.tangle = a by
    obtain ⟨d, rfl⟩ := j
    exact g.wt_nil (decoratedTangle d)
  refine f a v ?_ ?_ ?_
  · obtain ⟨_, k, e⟩ := Filter.mem_cocompact.mp c
    exact k.of_isClosed_subset isClosed_closure (closure_minimal
      (fun _ hx => by_contradiction fun n => hx (e n)) k.isClosed)
  · intro x hx
    have l := Skein.FramedFamily.phaseLine_off hx
    simpa only [mul_one, div_one, continuousWithinAt_univ] using (h x).continuous (l.mul l)
  · intro x hx r hr
    have l := (t.frameRegularity _).phase hx hr
    rw [sq]
    simpa only [continuousWithinAt_univ] using ((h x).continuous (l.mul l))

end FramedDiagrams

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  (F : Skein.TangleOperad.PerfectAction H R) (g : MixedEvaluation F.action)

def bareSet (a : Picture M) : Set (WrithedObject (WritheCorrection.category H R M)) :=
  {z | ∃ i : Ribbon (Inner M), i.CompatibleFrame a.w ∧ z.obj ∈ g.normalizedValues (Skein.TangleOperad.Color.empty .lifted M) 0 i (-z.writhe)}

open Skein.ResolutionCube

lemma bare_eval (a : Picture M) (i : Ribbon (Inner M)) (fits : i.CompatibleFrame a.w) :
    WritheClosure (bareSet F g a) = g.normalizedValues (Skein.TangleOperad.Color.empty .lifted M) 0
      i := by
  ext k x
  change WritheClosure (bareSet F g a) k x ↔ g.normalizedValues
    (Skein.TangleOperad.Color.empty .lifted M) 0 i k x
  constructor
  · rintro ⟨z, ⟨j, h, hj⟩, n, e, ⟨c⟩⟩
    change z.writhe = -k + 2*n at e
    rw [g.move (Skein.TangleOperad.Color.empty .lifted M) 0 (fits.isotopic h (g.regular_pic a))]
    exact g.normalizedValues_shift hj c
  · intro h
    exact ⟨⟨x, -k⟩, ⟨i, fits, by rw [show -_ = k from neg_neg k]; exact h⟩, .refl _⟩

lemma bare_subset (a b : Picture M) (e : mark a = mark b) :
    bareSet F g a ⊆ bareSet F g b := by
  rintro x ⟨i, h, q⟩
  refine ⟨i, ⟨?_, ?_⟩, q⟩
  · rw [← h.supp]
    ext x
    rw [test_supp (g.regular_pic b |>.frameRegularity x),
        test_supp (g.regular_pic a |>.frameRegularity x)]
    change (∃ v, 0 < mark b x v) ↔ ∃ v, 0 < mark a x v
    rw [e]
  · intro x hx
    change 0 < mark b x _
    rw [← e]; exact h.good x hx

abbrev diagramWrithe (a : Picture M) :=
  g.writhe M.inside (ColoredLink.blueLink _ (g.regular_pic a))

lemma via_actual (c : PhasedTangle (nil .lifted M)) :
    WritheCorrection.quoted H R (diagramWrithe F g) c ∈ bareSet F g c.tangle := by
  obtain ⟨i, h⟩ := g.draw M.inside (g.regular_pic c.tangle)
  refine ⟨i, h, ?_⟩
  have j :=
    g.normalizedValues_actual (Skein.TangleOperad.Color.empty .lifted M) (decoratedTangle c) rfl h
  rw [show (decoratedTangle c).wt = 0 from g.wt_nil _] at j
  exact j

lemma exists_correctLift (f : WritheCorrection.HasPhaseLift M) (c : PhasedTangle (nil .lifted M))
    {y} (h : y ∈ bareSet F g c.tangle) :
    ∃ d : PhasedTangle (nil .lifted M), d.tangle = c.tangle ∧ WritheEquivalent y
      (WritheCorrection.quoted H R (diagramWrithe F g) d) := by
  obtain ⟨i, h, j⟩ := h
  obtain ⟨a, ea, n, en, cost⟩ :=
    g.normalizedValues_get_actual (g.no_halves f) j (g.regular_pic c.tangle) h
    (g.wt_nil (decoratedTangle c))
  let d := basedTangle (nil .lifted M) a
  have e : d.tangle = c.tangle := Skein.FramedFamily.tangle_ext ea
  refine ⟨d, e, WritheEquivalent.symm ⟨n, ?_, cost⟩⟩
  specialize en rfl
  change diagramWrithe F g d.tangle = _
  rw [e]
  change diagramWrithe F g c.tangle + _ = _ at en
  omega

def bareTheory (shows : ExchangeRealizable) : WritheResolutions H R :=
  fun M => {
    realizations := bareSet F g
    writhe := diagramWrithe F g
    writhe_vacuum := g.writhe_empty _
    depends_on_mark a b e := (bare_subset F g a b e).antisymm (bare_subset F g b a e.symm)
    resolves_triple a e := by
      obtain ⟨t, h, k⟩ := shows e
      exact CrossingTriangle.complete_body (D := fun i => bareSet F g (a i)) (by
        have r i := bare_eval F g (a i) (t i) ⟨(k i).1.symm, (k i).2⟩
        rw [r, r, r]
        exact g.cross (Skein.TangleOperad.Color.empty .lifted M) 0 h)
    quoted_mem := via_actual F g
    unique_up_to_writhe f c _ h := exists_correctLift F g f c h
  }

lemma bareTheory_normalizedValues (shows : ExchangeRealizable) (a : Picture M)
    (i : Ribbon (Inner M)) (fits : i.CompatibleFrame a.w) :
    WritheClosure ((bareTheory F g shows M).realizations a) = g.normalizedValues
      (Skein.TangleOperad.Color.empty .lifted M) 0 i :=
  bare_eval F g a i fits

end Annulus.MixedDiagrams

end

end OAI.Geometry.ExoticSphere
