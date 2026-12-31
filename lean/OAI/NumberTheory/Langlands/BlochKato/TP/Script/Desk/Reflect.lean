module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Operations
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardBasic

/-!
# Reflecting column identities

Use the product algebra of point functions and actors to organize
homogeneous evaluation. `Reflects` on a linear subspace means that
vanishing and hitting the prescribed column line by the point functions
transfer to the actors. The main lemma gives reflection for the
subspace product of finitely many columns.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b} [AddCommGroup V] [Module Torsion.P V]

abbrev Double (D : Desk b) := ((V →ₗ[Torsion.P] Torsion.P) → K0) × D.R

structure Reflects (D : Desk b) (i : α) (M : Submodule K0 D.Double) : Prop where
  vanish {z : D.Double} : z ∈ M → z.1 = 0 → z.2 = 0
  hit {l : Lens V} (hl : l.Valid) (z : l.Index → D.Double) (hz : ∀ t, z t ∈ M)
    (ho : ∀ x, l.onLine x (fun t => (z t).1 x)) : D.OnLine i l (fun t => (z t).2)

def page (D : Desk b) (l : Lens V) (a : l.Index → D.R) : Submodule K0 D.Double :=
  Submodule.span K0 (Set.range fun t => (fun x => l.column x t, a t))

theorem mem_page {l : Lens V} {a : l.Index → D.R} (t) :
    (fun x => l.column x t, a t) ∈ D.page l a :=
  Submodule.subset_span ⟨t, rfl⟩

variable {i : α}

theorem Reflects.ext {M} (h : D.Reflects i M)
    {u v : D.Double} (hu : u ∈ M) (hv : v ∈ M) (he : u.1 = v.1) :
    u = v :=
  Prod.ext he (sub_eq_zero.mp (h.vanish (sub_mem hu hv) (sub_eq_zero.mpr he)))

section
open Lens
variable {J : Type} [Fintype J] {ls : J → Lens V} {a : ∀ j, (ls j).Index → D.R}

private def tensor (ls : J → Lens V) (a : ∀ j, (ls j).Index → D.R)
    (s : Entries ls) : D.Double :=
  (fun x => tensorColumn ls x s, ∏ j, a j (s j))

private theorem bound :
    ∏ j, D.page (ls j) (a j) ≤ Submodule.span K0 (Set.range (tensor ls a)) := by
  unfold page
  rw [Submodule.prod_span]
  apply Submodule.span_mono
  intro z hz
  obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_prod ..).mp hz
  choose s hs using hg
  refine ⟨s, Prod.ext (funext fun x => ?_) ?_⟩ <;>
    simp [tensor, ← hs, tensorColumn, Prod.fst_prod, Prod.snd_prod]

private theorem expand {z : D.Double} [DecidableEq J]
    (hz : z ∈ ∏ j, D.page (ls j) (a j)) :
    ∃ c : Entries ls → K0,
      (∀ x, ∑ s, c s * tensorColumn ls x s = z.1 x) ∧
      ∀ y, (∑ s, c s • D.act (∏ j, a j (s j)) y) = D.act z.2 y := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (bound hz)
  exact ⟨c, by simp [tensor, Prod.fst_sum, Prod.snd_sum]⟩

omit [AddCommGroup V] [Module Torsion.P V] in
private theorem slices [DecidableEq J] (ha : ∀ j, D.OnLine i (ls j) (a j)) (y) :
    ColumnSlices (b.line i) ls (fun s => D.act (∏ j, a j (s j)) y) := by
  intro j s
  have e (t) :
      ∏ k, a k (Function.update s j t k) =
      a j t * ∏ k ∈ Finset.univ.erase j, a k (s k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun _ hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  simp only [e, map_mul, Grid.Actor.mul_apply]
  exact ha j _

theorem reflects_prod [Measured C] {h} (hb : b.Valid h) (hv : ∀ j, (ls j).Valid)
    (ha : ∀ j, D.OnLine i (ls j) (a j)) :
    D.Reflects i (∏ j, D.page (ls j) (a j)) := by
  classical
  constructor
  · intro z hz hzero
    obtain ⟨c, hc, he⟩ := expand hz
    refine D.injective (Grid.Actor.ext fun y => ?_)
    rw [map_zero, Grid.Actor.zero_apply, ← he]
    exact hb.line_vanish i hv c (fun x => by rw [hc, hzero]; rfl) _ (slices ha y)
  · intro l hl z hz ho y
    choose c hc he using fun t => expand (hz t)
    simp only [← he]
    exact hb.line_hit i hv hl c (fun x => by simp_rw [hc]; exact ho x) _ (slices ha y)
end

omit [Division] [TorsionData] in
theorem prod_mem_prod {J : Type*} {X : Type*} [CommSemiring X] [Algebra K0 X]
    (s : Finset J) {f : J → X} {M : J → Submodule K0 X}
    (h : ∀ j, f j ∈ M j) : ∏ j ∈ s, f j ∈ ∏ j ∈ s, M j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (Submodule.mem_one.mpr ⟨1, map_one _⟩)
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact Submodule.mul_mem_mul (h j) ih

def Filed (D : Desk b) (i : α) (s : Set D.Double) : Prop :=
  ∀ {J : Type} [Finite J] (z : J → D.Double), (∀ j, z j ∈ s) →
    ∃ (l : Lens V) (a : _), l.Valid ∧ D.OnLine i l a ∧ ∀ j, z j ∈ D.page l a

variable [Measured C] {h} (hb : b.Valid h)
include hb

theorem reflects_filed {J : Type} [Fintype J] {s : J → Set D.Double}
    (hf : ∀ j : J, D.Filed i (s j)) :
    D.Reflects i (∏ j, Submodule.span K0 (s j)) := by
  have aux {I : Type} [Finite I] (z : I → D.Double)
      (hz : ∀ t, z t ∈ ∏ j, Submodule.span K0 (s j)) :
      ∃ M, D.Reflects i M ∧ ∀ t, z t ∈ M := by
    rw [Submodule.prod_span] at hz
    choose T hT hz' using fun t => Submodule.mem_span_finite_of_mem_span (hz t)
    choose g hg he using fun u : Σ t, T t =>
      (Set.mem_fintype_prod ..).mp (hT u.1 u.2.property)
    choose l a hl ha hmem using fun j => hf j (fun u => g u j) (fun u => hg u j)
    refine ⟨_, reflects_prod hb hl ha, fun t =>
      Submodule.span_le.mpr ?_ (hz' t)⟩
    intro x hx
    let u : Σ t, T t := ⟨t, x, hx⟩
    exact (show ∏ j, g u j = x from he u) ▸ prod_mem_prod _ (fun j => hmem j u)
  constructor
  · intro z hz
    obtain ⟨_, hr, hm⟩ := aux (fun _ : Unit => z) (fun _ => hz)
    exact hr.vanish (hm ())
  · intro l hl z hz
    obtain ⟨_, hr, hm⟩ := aux z hz
    exact hr.hit hl z hm

theorem reflects_page {l : Lens V} (hl : l.Valid) {a} (ha : D.OnLine i l a) :
    D.Reflects i (D.page l a) := by
  simpa using reflects_prod (J := Unit) (ls := fun _ => l) (a := fun _ => a)
    hb (fun _ => hl) (fun _ => ha)

theorem reflects_one (i) : D.Reflects i 1 := by
  simpa using reflects_filed (D := D) (i := i) hb (s := fun _ : Empty => ∅)
    (fun j => j.elim)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk
