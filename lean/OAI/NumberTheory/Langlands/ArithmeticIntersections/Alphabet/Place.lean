module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-!
# Spelling out local and evaluated lattice systems

Compare P1 `amb:charge`, `calculus:bt`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Alphabet

open MeasureTheory Set Filter Topology
open scoped Ac
open Arith

variable {R : Arith} {v : R.Place}

/-- Lattices cover **all** intermediate subobjects (pullbacks
from the quotient); order respects this identification. Also
bundled: valuation formulas. -/
theorem windows (v : R.Place) (B : R.Bundle) {a b : ℝ} (h : a ≤ b) :
    ShortExactA (v.trans a b B.obj) (v.proj a b B.obj) ∧
    ∃ f : Sb (v.reduce a b B.obj) ≃o Icc (v.scalarLat B a) (v.scalarLat B b),
      ∀ U, let x := (f U).val
        x = v.grow a b B U ∧
        x.part b = (v.proj a b B.obj).pull U ∧
        Ranked.rk x = B.rank * a + v.len U.obj ∧
        ∀ e : v.Eval, e.value x = B.rank * a + e.len U.obj := by
  have ht' : ∃ f : Sb (v.reduce a b B.obj) ≃o
      Icc (v.scalarLat B (min a b)) (v.scalarLat B b), ∀ U, (f U).val = v.grow a b B U :=
    ⟨v.growEquiv a b B, fun _ => rfl⟩
  rw [min_eq_left h] at ht'
  obtain ⟨f, r⟩ := ht'
  refine ⟨v.proj_short h _, f, fun U => ?_⟩
  rw [r]
  dsimp only
  refine ⟨rfl, v.part_grow .., ?_, fun e => ?_⟩
  · rw [v.rank_grow, min_eq_left h]
  rw [e.value_grow, min_eq_left h]

/-- Realization as a subobject of the upper bound,
over the identity of generic fibers. Compatible with
raising the bound. -/
theorem realization {B : R.Bundle} (x : v.Lat B) {a : ℝ} (h : x ≤ v.scalarLat B a) :
    (∃ i : Mor x.form.rep.obj (v.shift a B.obj),
      i.Monic ∧ i.range = x.part a ∧
      x.form.rep.map (B.shift v a) i = aid B.gen) ∧
    (∀ b ≥ a, (v.trans a b B.obj).push (x.part a) = x.part b) := by
  have j := Place.Lat.le_scalarLat_iff.mp h
  let C := B.shift v a
  exact ⟨⟨_, C.fromForm_monic j, C.range_fromForm j, C.map_fromForm j⟩,
    fun _ h' => Place.Lat.trans_push_part h' h⟩

/-- Operations extend those on lattices, lattice points dense.
Used with both ordinary and evaluated systems below. -/
structure ExtendsOperations (v : R.Place) (S : LMS R.B) (p : ∀ {A : Row R.B}, v.Lat A.bdl → S A) :
    Prop where
  dense (A : Row R.B) : DenseRange (p (A := A))
  zero (A : Row R.B) : p (A := A) 0 = 0
  sup {A : Row R.B} (x y : v.Lat A.bdl) : p (x ⊔ y) = p x ⊔ p y
  inf {A : Row R.B} (x y : v.Lat A.bdl) : p (x ⊓ y) = p x ⊓ p y
  translate {A : Row R.B} (x : v.Lat A.bdl) (t : ℝ) : p (shift x t) = shift (p x) t
  act {A B : Row R.B} (i : A.Iso B) (x : v.Lat A.bdl) :
    S.act i (p x) = p (Place.Lat.act i.toIsoA x)
  sum {A B : Row R.B} (h : A.Same B) (x : v.Lat A.bdl) (y : v.Lat B.bdl) :
    S.sum h (p x) (p y) = p (x.bip y)
  mul {A B : Row R.B} (x : v.Lat A.bdl) (y : v.Lat B.bdl) :
    S.mul (p x) (p y) = p (x.tensor y)

open Place

theorem ordinary_points [LMS.CompletionTheory.{0}] (v : R.Place) :
    ExtendsOperations v v.system Lat.pt ∧
    ∀ (A : Row R.B) (x y : v.Lat A.bdl),
      Ranked.rk x.pt = Ranked.rk x / A.dim ∧ dist x.pt y.pt = dist x y / √A.dim :=
  ⟨{
    dense := v.denseRange_pt
    zero _ := Lat.pt_zero
    sup := Lat.pt_sup
    inf := Lat.pt_inf
    translate := Lat.pt_shift
    act i x := x.act_pt i
    sum h x y := x.sum_pt y h
    mul := Lat.mul_pt
  }, fun _ x y => ⟨x.rank_pt, x.dist_pt y⟩⟩

theorem evaluated_points [LMS.RevalueAPI.{0}] (e : v.Eval) :
    ExtendsOperations v e.system e.pt ∧
    ∀ (A : Row R.B) (x : v.Lat A.bdl), Ranked.rk (e.pt x) = e.value x / A.dim :=
  ⟨{
    dense := e.denseRange_pt
    zero _ := e.pt_zero
    sup := e.pt_sup
    inf := e.pt_inf
    translate := e.pt_shift
    act i x := e.act_pt x i
    sum h x y := e.sum_pt x y h
    mul := e.mul_pt
  }, fun _ x => e.rank_pt x⟩

variable [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}] [LMS.HaveSections.{0,0}]
    {A : Row R.B}

/-- Compute both gaps by the actual quotient (join / denominator). -/
theorem gap_dictionary [Complete R] {x y : v.system A}
    (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    ∃ a b : v.Lat A.bdl, a.pt = x ∧ b.pt = y ∧
      let L := b.form.rep
      let M := (a ⊔ b).form.rep
      ∃ (X : R.C) (i : Mor L.obj M.obj) (p : Mor M.obj X),
        ShortExactA i p ∧ L.map M i = aid _ ∧ v.IsLocal X ∧
        gap x y = v.len X / A.dim ∧
        ∀ e : v.Eval, gap (v.sections.rep x e) (v.sections.rep y e) = e.len X / A.dim := by
  obtain ⟨a, rfl⟩ := (exists_pt_iff _).mpr hx
  obtain ⟨b, rfl⟩ := (exists_pt_iff _).mpr hy
  have h := Lat.edge_difference (show b ≤ a ⊔ b from le_sup_right)
  obtain ⟨p, hp⟩ := h.form
  refine ⟨a, b, rfl, rfl, _, _, p, hp.short, Form.map_toUpper _, h.isLocal, ?_, fun e => ?_⟩
  · rw [Lat.gap_pt, gap_eq, h.rank_sub]
  rw [a.rep_pt, b.rep_pt, gap_eq, ← e.pt_sup, e.rank_pt, e.rank_pt, ← sub_div, e.value_sub h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Alphabet
