module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Quality
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.Port.PortSys
public import OAI.NumberTheory.Langlands.BT.Similarity
public import OAI.NumberTheory.Langlands.BTSubspaces
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Cells in an arithmetic local hub, and references
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

open _root_.Filter
open scoped Topology

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]

abbrev hubRow : Row M.S.B := M.hub.row M.quality.pos

@[simp]
theorem dim_hubRow : M.hubRow.dim = 1 := M.quality.rank

abbrev wordRow (x : Word) : Row M.S.B :=
  (M.m.bundle (W.obj x)).row
    (zero_lt_one.trans_eq ((M.quality.rank_obj x).symm.trans (M.m.rank_eq _).symm))

@[simp]
theorem dim_wordRow (x : Word) : (M.wordRow x).dim = 1 :=
  (M.m.rank_eq _).trans (M.quality.rank_obj x)

variable [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v)

/-- Point on a specialization ray. -/
def sunPt (p : M.space.pred Mat.one) (t : ℝ) : v.system M.hubRow :=
  Place.Lat.pt (A := M.hubRow) (s.strip 0 (max t 0) M.hub (M.repCut p))

def placedPt {a : Word} (e : a.Placement) (u : v.system (M.wordRow a)) :
    v.system M.hubRow :=
  (M.land e).sys (A := M.wordRow a) (B := M.hubRow) v u

/-- Supported by some Local subset. -/
def Lives (z : Set Wire) {X : Type*} [SMul Sym X] (x : X) : Prop :=
  ∃ t ⊆ z, Local t ∧ Supports t x

inductive Reach (z : Set Wire) : v.system M.hubRow → Prop
  | zero : Reach z 0
  | sun {p : M.space.pred Mat.one} (hp : Lives z p) (t : ℝ) : Reach z (M.sunPt s p t)
  | placed {a : Word} (e : a.Placement) (he : e.range ⊆ z) (u) :
      Reach z (M.placedPt e u)
  | sup {x y} : Reach z x → Reach z y → Reach z (x ⊔ y)
  | inf {x y} : Reach z x → Reach z y → Reach z (x ⊓ y)
  | shift {x} : Reach z x → ∀ r, Reach z (shift x r)
  | interp {x y} : Reach z x → Reach z y → ∀ t, Reach z (interp x y t)
  | closed {x : ℕ → _} {y} : (∀ n, Reach z (x n)) → Tendsto x atTop (𝓝 y) → Reach z y

def subcell (z : Set Wire) : BT.Subspace (v.system M.hubRow) where
  has := M.Reach s z
  sup := .sup
  inf := .inf
  shifted := .shift

def Cell (z : Set Wire) : Type := {x // M.Reach s z x}

/-- Nominal external references. -/
abbrev Ref := M.Cell s Set.univ

theorem Reach.isClosed (z) : IsClosed {x | M.Reach s z x} :=
  isSeqClosed_iff_isClosed.mp fun _ _ => Reach.closed

theorem Reach.geoConvex (z) : GeoConvex {x | M.Reach s z x} :=
  fun _ hx _ hy t _ _ => Reach.interp hx hy t

namespace Cell

open Langlands

variable {M s} {z : Set Wire}

instance : Zero (M.Cell s z) := ⟨⟨0,.zero⟩⟩

instance : Lattice (M.Cell s z) :=
  inferInstanceAs (Lattice (M.subcell s z).Pt)
instance : Ranked (M.Cell s z) :=
  inferInstanceAs (Ranked (M.subcell s z).Pt)
instance : BT (M.Cell s z) :=
  inferInstanceAs (BT (M.subcell s z).Pt)
instance : MetricSpace (M.Cell s z) :=
  inferInstanceAs (MetricSpace (M.subcell s z).Pt)
instance : BTMetric (M.Cell s z) :=
  inferInstanceAs (BTMetric (M.subcell s z).Pt)

instance : CAT0 (M.Cell s z) := (Reach.geoConvex M s z).cat
instance : CompleteSpace (M.Cell s z) :=
  (Reach.isClosed M s z).isComplete.completeSpace_coe

def pt (x : M.Cell s z) : v.system M.hubRow := x.1
theorem reached (x : M.Cell s z) : M.Reach s z x.pt := x.2

@[ext] theorem ext {x y : M.Cell s z} (h : x.pt = y.pt) : x = y := Subtype.ext h

@[simp] theorem pt_zero : (0 : M.Cell s z).pt = 0 := rfl
@[simp] theorem mass : BT.mass (M.Cell s z) = 1 := v.system.mass _
@[simp] theorem rk_zero : rk (0 : M.Cell s z) = 0 := v.system.rk_zero _

variable (x y : M.Cell s z)
@[simp] theorem pt_sup : (x ⊔ y).pt = x.pt ⊔ y.pt := rfl
@[simp] theorem pt_inf : (x ⊓ y).pt = x.pt ⊓ y.pt := rfl
@[simp] theorem pt_shift (r) : (shift x r).pt = shift x.pt r := rfl
@[simp] theorem rk_pt : rk x.pt = rk x := rfl
@[simp] theorem gap_pt : gap x.pt y.pt = gap x y := rfl
@[simp] theorem dist_pt : dist x.pt y.pt = dist x y := rfl
@[simp] theorem pt_le : x.pt ≤ y.pt ↔ x ≤ y := Iff.rfl
@[simp] theorem pt_inj : x.pt = y.pt ↔ x = y := ⟨ext, by rintro rfl; rfl⟩

theorem similarity_pt : BT.Similarity (pt : M.Cell s z → _) 1 :=
  ⟨zero_le_one, by simp, by simp⟩

theorem isometry_pt : Isometry (pt : M.Cell s z → _) :=
  similarity_pt.isometry rfl

@[simp] theorem pt_interp (t) : (interp x y t).pt = interp x.pt y.pt t :=
  isometry_pt.interp ..

variable (M s)

def sun {p : M.space.pred Mat.one} (hp : Lives z p) (t : ℝ) : M.Cell s z :=
  ⟨_,Reach.sun hp t⟩

def placed {a : Word} (e : a.Placement) (he : e.range ⊆ z) (u : v.system (M.wordRow a)) : M.Cell s z :=
  ⟨_,Reach.placed e he u⟩

@[simp] theorem pt_sun {p : M.space.pred Mat.one} (hp : Lives z p) (t : ℝ) :
    (sun M s hp t).pt = M.sunPt s p t := rfl

@[simp] theorem pt_placed {a} (e : Word.Placement a) (he : e.range ⊆ z) (u) :
    (placed M s e he u).pt = M.placedPt e u := rfl

end Cell

/-- Ray of a specialized unit predicate. -/
def sun (p : M.space.pred Mat.one) (t : ℝ) : M.Ref s :=
  Cell.sun M s (p := p) (by
    obtain ⟨u,h⟩ := M.space.exists_local p
    exact ⟨_,Set.subset_univ _,h⟩) t

/-- Placement of any arithmetic point on a word register. -/
def placed {a : Word} (e : a.Placement) (u : v.system (M.wordRow a)) : M.Ref s :=
  Cell.placed M s e (Set.subset_univ _) u

@[simp] theorem pt_sun (p : M.space.pred Mat.one) (t : ℝ) :
    (M.sun s p t).pt = M.sunPt s p t := rfl

@[simp] theorem pt_placed {a : Word} (e : a.Placement) (u : v.system (M.wordRow a)) :
    (M.placed s e u).pt = M.placedPt e u := rfl

namespace Cell

variable {M s} {z : Set Wire}

theorem exists_lat {x : M.Cell s z} (h : IsScalarBound 0 x) :
    ∃ L : v.Lat M.hub, Place.Lat.pt (A := M.hubRow) L = x.pt :=
  (Place.exists_pt_iff x.pt).mpr h

open Classical in
def lat (x : M.Cell s z) : v.Lat M.hub :=
  if h : IsScalarBound 0 x then (exists_lat h).choose else 0

theorem pt_lat {x : M.Cell s z} (h : IsScalarBound 0 x) :
    Place.Lat.pt (A := M.hubRow) x.lat = x.pt := by
  rw [lat, dite_eq_left h]
  exact (exists_lat h).choose_spec

end Cell

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
