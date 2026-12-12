import OAI.Geometry.ExoticSphere.Disk.BarrelInsertion
import OAI.Geometry.Skein.DottedActions

/-!
We specify graded realizations of Temperley–Lieb matchings and describe the standard cap and cup
configurations.
-/

/-! ## Disk `TemperleyLieb` realizations -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle ExoticSphere.Disk.Barrel

namespace Skein.SignedDisk.OrderedConfig

lemma signedCount (p : OrderedConfig) :
    SignedDisk.charge p.boundaryList = ∑ i, if p.sign i then 1 else -1 := by
  rw [OrderedConfig.boundaryList, SignedDisk.charge, List.map_ofFn, List.sum_ofFn]
  rfl

lemma single_size (p : OrderedConfig) : size p.boundaryList = p.ord.n := by
  rw [OrderedConfig.boundaryList, size, List.filter_eq_self.mpr (by simp [SignedPoint.isSingle]),
      List.length_ofFn]

end Skein.SignedDisk.OrderedConfig

namespace ExoticSphere.Disk.Barrel

namespace Boundary

abbrev charge (m : Barrel.Boundary) := Skein.SignedDisk.charge m.boundaryList

lemma charge_eq (m : Barrel.Boundary) : m.charge = ∑ i, if m.plus i then 1 else -1 :=
  m.toOrderedConfig.signedCount

abbrev signs (m : Barrel.Boundary) : List Bool := List.ofFn m.plus

lemma signs_length (m : Barrel.Boundary) : m.signs.length = m.n := List.length_ofFn

end Boundary

abbrev Ends.Balanced (p : Ends) : Prop := p.l.charge = p.r.charge

abbrev Ends.index (p : Ends) := Skein.TangleOperad.Color.ofBackground p.sig

end ExoticSphere.Disk.Barrel

abbrev Skein.TangleOperad.disk (F : Skein.TangleOperad) (p : Ends) := F.category p.index

namespace ExoticSphere.Disk.Matching

variable {I J : Type}

namespace Coloring

structure Fits (b : Coloring I) (p : Ends) : Prop where
  temperleyLieb : b.TemperleyLieb
  width : b.Width p.l.n p.r.n
  balanced : p.Balanced

namespace Fits

variable {b c : Coloring I} {p : Ends}

lemma similar (h : b.Fits p) (t : b.Similar c) : c.Fits p :=
  ⟨h.temperleyLieb.to t, h.width.to t, h.balanced⟩

lemma reindex (h : b.Fits p) (r : J → I) : (b.reindex r).Fits p :=
  ⟨h.temperleyLieb.reindex r, h.width, h.balanced⟩

lemma erase (h : b.Fits p) : b.erase.Fits p := h.reindex _

lemma addCircle (h : b.Fits p) : b.addCircle.Fits p :=
  ⟨h.temperleyLieb.addCircle, ⟨fun _ => h.width.1 _, fun _ => h.width.2 _⟩, h.balanced⟩

lemma through {n : ℕ} (bal : p.Balanced) (l : p.l.n = n) (r : p.r.n = n) :
    Fits (Coloring.through n) p :=
  ⟨temperleyLieb_through n, by rw [l, r]; exact width_through n, bal⟩

end Fits
end Coloring

lemma Pairing.Noncrossing.fits {s : Matching.Pairing I} (h : s.Noncrossing) {p : Ends}
    (bal : p.Balanced)
    (l : s.west.length = p.l.n) (r : s.east.length = p.r.n) : s.coloring.Fits p :=
  ⟨h.temperleyLieb, by rw [← l, ← r]; exact s.width, bal⟩

/-- Disk realizations. -/
structure GradedRealization (F : Skein.TangleOperad) where
  Realizes (p : Ends) {I : Type} (b : Coloring I) (x : (F.disk p).Dotted I) (d : Degree) : Prop

  valid {p I} {b : Coloring I} {x d} : Realizes p b x d → b.Fits p
  exists_degree_zero {p I} {b : Coloring I} {x d} : Realizes p b x d → Nonempty p.DiskTangle
  choose {p I} {b : Coloring I} : b.Fits p → ∃ x, Realizes p b x 0

  unique {p I} {b : Coloring I} {x y d} : Realizes p b x d → Realizes p b y d → x.DotIsomorphic y
  grow {p I} {b : Coloring I} {x y d e} : Realizes p b x d → x.ShiftedIsomorphic y e → Realizes p b y (e + d)
  similar {p I} {b c : Coloring I} {x d} : Realizes p b x d → b.Similar c → Realizes p c x d
  reindex {p I J} {b : Coloring I} {x d} : Realizes p b x d →
    ∀ r : J → I, Realizes p (b.reindex r) (x.reindexDots r) d
  addCircle {p I} {b : Coloring I} {x y d} : Realizes p b x d → Realizes p b.addCircle y d → x.AdmitsDelooping y

namespace GradedRealization

variable {F : Skein.TangleOperad} (Q : GradedRealization F)

/-- Unmarked realization. -/
abbrev Pure (p : Ends) (b : Coloring Empty) (x : F.disk p) (d : Degree) : Prop :=
  Q.Realizes p b (.unmarked x) d

variable {p : Ends} {b c : Coloring I} {x y : (F.disk p).Dotted I} {d e : Degree}

namespace Realizes

variable {Q}

lemma fits (h : Q.Realizes p b x d) : b.Fits p := Q.valid h

lemma temperleyLieb (h : Q.Realizes p b x d) : b.TemperleyLieb := h.fits.temperleyLieb

lemma width (h : Q.Realizes p b x d) : b.Width p.l.n p.r.n := h.fits.width

lemma balanced (h : Q.Realizes p b x d) : p.Balanced := h.fits.balanced

lemma way (h : Q.Realizes p b x d) : Nonempty p.DiskTangle := Q.exists_degree_zero h

lemma cast (h : Q.Realizes p b x d) (he : d = e) : Q.Realizes p b x e := he ▸ h

lemma grow (h : Q.Realizes p b x d) (g : x.ShiftedIsomorphic y e) : Q.Realizes p b y (e + d) :=
  Q.grow h g

lemma copy (h : Q.Realizes p b x d) (g : x.DotIsomorphic y) : Q.Realizes p b y d :=
  (h.grow g).cast (zero_add _)

lemma unique (h : Q.Realizes p b x d) (k : Q.Realizes p b y d) : x.DotIsomorphic y :=
  Q.unique h k

lemma compare (h : Q.Realizes p b x d) (k : Q.Realizes p b y e) : x.ShiftedIsomorphic y (e - d) :=
  let g := x.shiftedIsomorphic_along ((F.shift p.index).iso (e - d) x.obj)
  g.diagonalRetract (((h.grow g).cast (sub_add_cancel e d)).unique k)

lemma similar (h : Q.Realizes p b x d) (t : b.Similar c) : Q.Realizes p c x d :=
  Q.similar h t

lemma reindex (h : Q.Realizes p b x d) (r : J → I) :
    Q.Realizes p (b.reindex r) (x.reindexDots r) d :=
  Q.reindex h r

lemma erase (h : Q.Realizes p b x d) : Q.Pure p b.erase x.obj d :=
  (h.reindex Empty.elim).copy (.of_isomorphic (.refl ..))

lemma of_reindex {r : J → I} (h : Q.Realizes p (b.reindex r) (x.reindexDots r) d)
    (surj : Function.Surjective r) : Q.Realizes p b x d := by
  obtain ⟨s, hs⟩ := surj.hasRightInverse
  have t : Q.Realizes p (b.reindex (r ∘ s)) (x.reindexDots (r ∘ s)) d := h.reindex s
  rw [show r ∘ s = id from funext hs] at t
  exact t

lemma blooms (h : Q.Realizes p b x d) {z} (k : Q.Realizes p b.addCircle z d) :
    x.AdmitsDelooping z :=
  Q.addCircle h k

end Realizes

lemma exists_realizes (h : b.Fits p) (d : Degree) : ∃ x, Q.Realizes p b x d :=
  let ⟨x, hx⟩ := Q.choose h
  let g := x.shiftedIsomorphic_along ((F.shift p.index).iso d x.obj)
  ⟨_, (hx.grow g).cast (add_zero _)⟩

lemma Realizes.addCircle {Q : GradedRealization F} (h : Q.Realizes p b x d) :
    ∃ z, Q.Realizes p b.addCircle z d ∧ x.AdmitsDelooping z :=
  let ⟨z, k⟩ := Q.exists_realizes h.fits.addCircle d
  ⟨z, k, h.blooms k⟩

lemma exists_pure {b : Coloring Empty} (h : b.Fits p) (d : Degree) : ∃ x, Q.Pure p b x d :=
  let ⟨x, hx⟩ := Q.exists_realizes h d
  ⟨x.obj, hx.copy (.of_isomorphic (.refl ..))⟩

namespace Pure

variable {Q} {a z : F.disk p} {b c : Coloring Empty}

lemma cast (h : Q.Pure p b a d) (he : d = e) : Q.Pure p b a e := he ▸ h

lemma pluggingDegree (h : Q.Pure p b a d) (g : (F.disk p).ShiftedIso a z e) :
    Q.Pure p b z (e + d) :=
  h.grow (.of_empty g)

lemma via (h : Q.Pure p b a d) (g : (F.disk p).Isomorphic a z) : Q.Pure p b z d :=
  h.copy (.of_isomorphic g)

lemma similar (h : Q.Pure p b a d) (t : b.Similar c) : Q.Pure p c a d :=
  Realizes.similar h t

lemma like (h : Q.Pure p b a d) (k : Q.Pure p b z d) : (F.disk p).Isomorphic a z :=
  (h.unique k).isomorphic

def change (h : Q.Pure p b a d) (k : Q.Pure p b z e) :
    (F.disk p).ShiftedIso a z (e - d) :=
  (h.compare k).shiftedIso

end Pure
end GradedRealization
end ExoticSphere.Disk.Matching

end

end OAI.Geometry

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Matching
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Barrel

def capCupThroughRow {α : Type} (x z : α) : Bool → List α
  | true => [z,x,x]
  | false => [x,x,z]

lemma capCupThroughRow_length {α : Type} (x z : α) (u) : (capCupThroughRow x z u).length = 3 := by
  cases u <;> rfl

namespace Coloring

/-- A west turn, carrying the mark, and an east turn. -/
abbrev capCup : Coloring Unit where
  color := Bool × Bool
  west x := [x.1, x.1]
  east x := [x.2, x.2]
  mark _ x := x.1

lemma capCup_width : capCup.Width 2 2 := ⟨fun _ => rfl, fun _ => rfl⟩

lemma capCup_injectiveBoundary : capCup.InjectiveBoundary :=
  fun _ _ a b => Prod.ext (List.cons.inj a).1 (List.cons.inj b).1

private abbrev pairEval : (Bool → Bool) ≃ (Bool × Bool) :=
  ⟨fun f => (f false, f true), fun x => both x.1 x.2,
    fun _ => by funext b; cases b <;> rfl, fun _ => rfl⟩

lemma capCup_temperleyLieb : capCup.TemperleyLieb := by
  let s : Matching.Pairing Unit := ⟨Bool, [false, false], [true, true], fun _ => false⟩
  refine ⟨s, s.noncrossing_of (inferInstanceAs (Finite Bool)) ?_ ?_, ?_⟩
  · rintro (_|_) <;> decide
  · intro _ _ f
    simp [s, Pairing.alternatingProduct]
  · exact ⟨⟨pairEval.symm, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩

lemma capCup_fits {p : Ends} (h : p.Balanced) (l : p.l.n = 2) (r : p.r.n = 2) :
    capCup.Fits p := ⟨capCup_temperleyLieb, by rw [l, r]; exact capCup_width, h⟩

abbrev capCupThrough (u v : Bool) : Coloring Unit where
  color := (Bool × Bool) × Bool
  west x := capCupThroughRow x.1.1 x.2 u
  east x := capCupThroughRow x.1.2 x.2 v
  mark _ x := x.1.1

lemma capCupThrough_width (u v) : (capCupThrough u v).Width 3 3 :=
  ⟨fun _ => capCupThroughRow_length .., fun _ => capCupThroughRow_length ..⟩

private lemma capCupThrough_eq (a b c d : Bool) (u) :
    capCupThroughRow a c u = capCupThroughRow b d u ↔ a = b ∧ c = d := by
  cases u
  · simp [capCupThroughRow]
  · simp [capCupThroughRow]; exact and_comm

lemma capCupThrough_injectiveBoundary (u v) : (capCupThrough u v).InjectiveBoundary := by
  intro _ _ l r
  have a := (capCupThrough_eq ..).mp l
  exact Prod.ext (Prod.ext a.1 ((capCupThrough_eq ..).mp r).1) a.2

abbrev band : Coloring Empty where
  color := Bool × Bool
  west x := [x.1, x.2]
  east x := [x.1, x.2]
  mark := Empty.elim

lemma band_through : band.Similar (through 2) := by
  let e : band.color ≃ (Fin 2 → Bool) :=
    ⟨fun x => ![x.1, x.2], fun f => (f 0, f 1),
      fun _ => rfl, fun _ => funext (by intro i; fin_cases i <;> rfl)⟩
  exact ⟨⟨e, fun _ => rfl, fun _ => rfl, fun i => i.elim⟩⟩

def smoothing (e i : Bool) : Coloring Empty :=
  if e = i then band else capCup.erase

lemma smoothing_run (e) : smoothing e e = band := ite_eq_left rfl

end Coloring

end Disk.Matching

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle ExoticSphere.Disk.Barrel

abbrev Skein.TangleOperad.objectOfDiagram (F : Skein.TangleOperad) (p : Ends) (a : p.DiskTangle) :
    F.disk p :=
  F.objectOfTangle p.index (unphasedDecoratedTangle p.sig a)

namespace ExoticSphere.Disk.Matching.GradedRealization

variable {F : Skein.TangleOperad} (Q : GradedRealization F)

structure CornerSummand (p : Ends) (A B I : F.disk p) : Prop where
  run : Q.Pure p .band I 0
  bow : ∃ J, Q.Pure p Coloring.capCup.erase J 0 ∧ Nonempty ((F.disk p).Crossing A B I J)

abbrev IndependentCorner (p : Ends) (a : Option Bool → p.DiskTangle) :=
  Q.CornerSummand p (F.objectOfDiagram p (a (some false))) (F.objectOfDiagram p (a (some true)))
    (F.objectOfDiagram p (a none))

namespace CornerSummand

variable {Q} {p : Ends} {A B I J : F.disk p}

lemma like (h : Q.CornerSummand p A B I) {A' B' I'}
    (a : (F.disk p).Isomorphic A A') (b : (F.disk p).Isomorphic B B')
      (i : (F.disk p).Isomorphic I I') :
    Q.CornerSummand p A' B' I' :=
  let ⟨j, t, ⟨c⟩⟩ := h.bow
  ⟨h.run.via i, j, t, ⟨c.iso a.some b.some i.some (.refl ..)⟩⟩

end CornerSummand
end ExoticSphere.Disk.Matching.GradedRealization

end

end OAI.Geometry
