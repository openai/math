module

public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.DG.GermReflect
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Finsupp.Encodable

/-! # Countability of probe shapes -/

noncomputable section
namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory.Langlands

private def code : Fidx → ℕ
 | .zero => Nat.pair 0 0
 | .one => Nat.pair 1 0
 | .cube n => Nat.pair 2 n
 | .fin n => Nat.pair 3 n
 | .sum a b => Nat.pair 4 (Nat.pair (code a) (code b))
 | .prod a b => Nat.pair 5 (Nat.pair (code a) (code b))

private lemma inj (x : Fidx) : ∀ y, code x = code y → x = y := by
  induction x <;> rintro (_|_|_|_|_|_) <;> simp [code] <;> grind

variable (D : DGCat.{0}) [Countable D.Obj] [∀ x y, Countable (D.hom x y)]

private lemma tw_obj : Countable (tw D).Obj := by
  have : Countable Fidx := Function.Injective.countable (f := code) (fun {a b} => inj a b)
  have : Countable (tw.Frame D) := by
    refine Function.Injective.countable
      (f := fun x => (⟨x.idx,x.term,x.shift⟩ : Σ i : Fidx, (i → D.Obj) × (i → ℤ))) ?_
    rintro ⟨⟩ ⟨⟩ e; cases e; rfl
  change Countable (tw.Object D)
  refine Function.Injective.countable
    (f := fun x => (⟨x.toFrame,x.δ⟩ : Σ s : tw.Frame D, tw.Mat s s)) ?_
  rintro ⟨⟩ ⟨⟩ e; cases e; rfl

open Set

private def point (x y : D.Obj) (h : x = y) (q : ℚ) : D.bar.edge x y :=
  by cases h; exact q • D.bar.point x

private def layer : ℕ → ∀ (x y : D.Obj), Set (D.bar.edge x y)
  | 0, x, y => ⋃ (h : x = y), range (point D x y h)
  | n+1, x, y =>
    layer n x y ∪ (image2 (·+·) (layer n x y) (layer n x y) ∪
      ⋃ (z : D.Obj) (f : D.hom z y), D.cons f '' layer n x z)

private lemma little_bar : D.bar.Little where
  obj := ‹Countable D.Obj›
  edge x y := by
    have cl (n) : ∀ u v, (layer D n u v).Countable := by
      induction n with
      | zero => intro u v; rw [layer]; exact countable_iUnion fun _ => countable_range _
      | succ n i =>
        intro u v
        rw [layer]
        exact (i u v).union (((i u v).image2 (i u v) _).union (countable_iUnion fun z =>
          countable_iUnion fun _ => (i u z).image _))
    have mono (u v) : Monotone (fun n => layer D n u v) := by
      apply monotone_nat_of_le_succ
      intro i
      change layer D i u v ≤ layer D (i+1) u v
      conv_rhs => rw [layer]
      exact subset_union_left
    refine countable_univ_iff.mp ((countable_iUnion fun i => cl i x y).mono fun f _ =>
      mem_iUnion.mpr (D.bar_laws.ind (fun a b g => ∃ n, g ∈ layer D n a b) ?_ ?_ ?_ x y f))
    · intro a q
      refine ⟨0,?_⟩
      rw [layer]
      exact mem_iUnion.mpr ⟨rfl,q,rfl⟩
    · rintro a b g h ⟨m,gm⟩ ⟨n,hn⟩
      refine ⟨max m n + 1,?_⟩
      rw [layer]
      exact Or.inr (Or.inl ⟨g,mono a b (le_max_left m n) gm,h,mono a b (le_max_right m n) hn,rfl⟩)
    · rintro a b c _ k g _ ⟨m,gm⟩
      refine ⟨m+1,?_⟩
      rw [layer]
      exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨b,k,g,gm,rfl⟩))

private lemma little (p : KillSpec (tw D)) : p.shape.Little := by
  have := tw_obj D
  have : ∀ x y, Countable ((tw D).hom x y) :=
    fun x y => inferInstanceAs (Countable (tw.Arr x y))
  exact ⟨(little_bar (tw D)).obj,(little_bar (tw D)).edge⟩

open Probe
public lemma probe_little {ι : Type} [Finite ι] (d : ι → ℕ) : (shape ℤ d).Little := by
  have : Countable (lin (Line ℤ d)).Obj :=
    Function.Surjective.countable (f := bundle d) fun x => ⟨Line.level x,rfl⟩
  have : ∀ x y, Countable ((lin (Line ℤ d)).hom x y) := by
    intro x y
    let a := Monom d (Line.level x) (Line.level y)
    have : Countable a := Function.Injective.countable (f := Monom.pow)
      (by rintro ⟨⟩ ⟨⟩ e; cases e; rfl)
    exact inferInstanceAs (Countable (a →₀ ℚ))
  exact little (lin (Line ℤ d)) (spec ℤ d)

end OAI.NumberTheory.Langlands.DG
