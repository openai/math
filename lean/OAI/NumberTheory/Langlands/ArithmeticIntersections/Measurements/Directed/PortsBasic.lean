module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Ports
public import Mathlib.Algebra.BigOperators.Finprod

/-! Some elementary lemmas for ports and runs. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal

namespace Ports
variable {X : Type} {A B : Ports X} {p : X → Prop}

@[elab_as_elim]
theorem induction {motive : Ports X → Prop} (A : Ports X)
    (one : motive one) (leaf : ∀ x t c, motive (leaf x t c))
    (pair : ∀ A B, motive A → motive B → motive (A ⊗ₚ B)) :
    motive A := by
  obtain ⟨s, f, t, c⟩ := A
  induction s with
  | one =>
    rw [← vectors_eq _ f, ← vectors_eq _ t, ← vectors_eq _ c]
    exact one
  | leaf => exact leaf (f ()) (t ()) (c ())
  | pair s s' h h' =>
    let A := mk s (fun i => f (.inl i)) (fun i => t (.inl i)) (fun i => c (.inl i))
    let B := mk s' (fun i => f (.inr i)) (fun i => t (.inr i)) (fun i => c (.inr i))
    have : mk (s.pair s') f t c = A ⊗ₚ B :=
      by congr 1 <;> funext i <;> cases i <;> rfl
    rw [this]
    exact pair A B (h _ _ _) (h' _ _ _)

@[simp] theorem Good.one : one.Good p := fun i => nomatch i

@[simp] theorem good_leaf {x t c} : (leaf x t c).Good p ↔ p x :=
  ⟨fun h => h (), fun h _ => h⟩

theorem Good.leaf {x t c} (h : p x) : (Ports.leaf x t c).Good p := fun _ => h

theorem Good.pair (h : A.Good p) (k : B.Good p) : (A ⊗ₚ B).Good p := by
  rintro (i | i)
  · exact h i
  · exact k i

theorem Good.left (h : (A ⊗ₚ B).Good p) : A.Good p := fun i => h (.inl i)
theorem Good.right (h : (A ⊗ₚ B).Good p) : B.Good p := fun i => h (.inr i)

@[simp] theorem good_pair : (A ⊗ₚ B).Good p ↔ A.Good p ∧ B.Good p :=
  ⟨fun h => ⟨h.left, h.right⟩, fun h => h.1.pair h.2⟩

@[simp] theorem mapTime_time (A : Ports X) (r : ℝ → ℝ) (i : A.pos) :
    (A.mapTime r).time i = r (A.time i) :=
  congrFun (vectors_eq A.shape (fun j => r (A.time j))) i

@[simp] theorem mapColor_color (A : Ports X) (r : ℝ≥0 → ℝ≥0) (i : A.pos) :
    (A.mapColor r).color i = r (A.color i) :=
  congrFun (vectors_eq A.shape (fun j => r (A.color j))) i

@[simp] theorem paint_color (A : Ports X) (c : ℝ≥0) (i : A.pos) :
    (A.paint c).color i = c :=
  A.mapColor_color _ _

namespace At
variable {t : ℝ} {c : ℝ≥0}

theorem one : (Ports.one : Ports X).At t c := fun i => nomatch i

theorem leaf {x : X} : (Ports.leaf x t c).At t c := fun _ => ⟨rfl,rfl⟩

theorem pair (h : A.At t c) (k : B.At t c) : (A ⊗ₚ B).At t c := by
  rintro (i | i)
  · exact h i
  · exact k i

end At
end Ports

variable {C : Ac.{0}} [Tensor C] {A B : Ports C}

namespace Rewire

theorem good_iff {e} (h : Rewire A B e) (p : C → Prop) : A.Good p ↔ B.Good p := by
  induction h with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | tensor _ _ h k => simp [h,k]
  | assoc => simp [and_assoc]
  | braid => simp [and_comm]
  | lunit | runit => simp

theorem mapTime {e} (h : Rewire A B e) (r) : Rewire (A.mapTime r) (B.mapTime r) e := by
  induction h with
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | tensor _ _ h k => exact h.tensor k
  | assoc A B D => exact .assoc (A.mapTime r) (B.mapTime r) (D.mapTime r)
  | braid A B => exact .braid (A.mapTime r) (B.mapTime r)
  | lunit A => exact .lunit (A.mapTime r)
  | runit A => exact .runit (A.mapTime r)

end Rewire

namespace Runs

theorem id (A : Ports C) : Runs A A (aid _) := rewire (.refl _)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Mor A.obj B.obj}
    (h : ∀ i ∈ s, Runs A B (f i)) : Runs A B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero A B
  | @insert i s hmem ih =>
    rw [Finset.sum_insert hmem]
    exact (h _ (by simp)).add (ih fun _ hi => h _ (by simp [hi]))

theorem finsum {ι : Type*} [Finite ι] {f : ι → Mor A.obj B.obj}
    (h : ∀ i, Runs A B (f i)) : Runs A B (∑ᶠ i, f i) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  exact sum _ fun i _ => h i

theorem instant {c d t} (ha : A.At t c) (hb : B.At t d) (f) : Runs A B f :=
  forward fun i j => le_of_eq ((ha i).1.trans (hb j).1.symm)

theorem mapTime {f} (hf : Runs A B f) {r : ℝ → ℝ} (hr : Monotone r) :
    Runs (A.mapTime r) (B.mapTime r) f := by
  induction hf with
  | zero => exact zero _ _
  | add _ _ h k => exact h.add k
  | tensor _ _ h k => exact h.tensor k
  | seq _ _ h k => exact h.seq k
  | rewire e => exact rewire (e.mapTime _)
  | forward h =>
    refine forward fun i j => ?_
    rw [Ports.mapTime_time, Ports.mapTime_time]
    exact hr (h i j)

@[elab_as_elim]
theorem sumFun {s r : Shape} {α : Type} {motive : ((s.pair r).pos → α) → Prop}
    (f : (s.pair r).pos → α)
    (pair : ∀ g h, motive (Sum.rec (motive := fun _ => α) g h)) : motive f := by
  rw [show f = Sum.rec (motive := fun _ => α) (fun i => f (.inl i)) (fun i => f (.inr i)) from
    funext fun i => by cases i <;> rfl]
  exact pair _ _

/-- Pointwise arrows on a fixed shape. -/
theorem shape {s : Shape} {X Y : s.pos → C} (f : ∀ i, Mor (X i) (Y i))
    {t u : s.pos → ℝ} (c d : s.pos → ℝ≥0) (h : t ≤ u) :
    Runs ⟨s, X, t, c⟩ ⟨s, Y, u, d⟩ (s.map f) := by
  induction s with
  | one => exact forward fun i => nomatch i
  | leaf => exact forward fun _ _ => h ()
  | pair s r hs hr =>
    induction X using sumFun
    induction Y using sumFun
    induction t using sumFun
    induction u using sumFun
    induction c using sumFun
    induction d using sumFun
    rename_i X X' Y Y' t t' u u' c c' d d'
    exact (hs (X := X) (Y := Y) (fun i => f (.inl i)) c d (t := t) (u := u)
      (fun i => h (.inl i))).tensor
      (hr (X := X') (Y := Y') (fun i => f (.inr i)) c' d' (t := t') (u := u')
        (fun i => h (.inr i)))

theorem adjust (A : Ports C) {t u : A.pos → ℝ} (c d : A.pos → ℝ≥0) (h : t ≤ u) :
    Runs ((A.retime t).recolor c) ((A.retime u).recolor d) (aid A.obj) := by
  rw [← show A.shape.map (fun i => aid (A.wire i)) = aid A.obj from Shape.map_aid _ _]
  exact shape _ c d h

theorem retime {f} (hf : Runs A B f) {t u} (ht : t ≤ A.time) (hu : B.time ≤ u) :
    Runs (A.retime t) (B.retime u) f := by
  simpa only [Mor.aid_seq, Mor.seq_aid] using
    ((adjust A A.color A.color ht).seq hf).seq (adjust B B.color B.color (u := u) hu)

theorem recolor {f} (hf : Runs A B f) (c d) : Runs (A.recolor c) (B.recolor d) f := by
  simpa only [Mor.aid_seq, Mor.seq_aid] using
    ((adjust A c A.color (le_refl A.time)).seq hf).seq
      (adjust B B.color d (le_refl B.time))

theorem paint {f} (hf : Runs A B f) (c : ℝ≥0) : Runs (A.paint c) (B.paint c) f :=
  hf.recolor _ _

theorem scale {f} (hf : Runs A B f) (r : ℝ≥0) : Runs (A.scale r) (B.scale r) f :=
  (hf.mapTime (fun _ _ h => mul_le_mul_of_nonneg_left h r.prop)).recolor _ _

/-- Closed under additive inverse (use sequencing also if presentation matters). -/
theorem neg {f} (hf : Runs A B f) : Runs A B (-f) := by
  have h := rewire (Rewire.lunit A).symm |>.seq
    ((instant (c := 0) (d := 0) (t := 0) .one .one (-aid (tUnit C))).tensor hf) |>.seq
      (rewire (.lunit B))
  convert h using 1
  symm
  rw [eq_neg_iff_add_eq_zero]
  change ((tLUnit _).inv ≫ₐ (-aid _) ⊗ₐ f) ≫ₐ (tLUnit _).hom + f = _
  have z : (0 : Mor (tUnit C) (tUnit C)) ⊗ₐ f = 0 := by
    have h := add_tMap (0 : Mor (tUnit C) (tUnit C)) 0 f
    rwa [add_zero, left_eq_add] at h
  have e : ((tLUnit _).inv ≫ₐ tUnit C ◁ₐ f) ≫ₐ (tLUnit _).hom = f := by
    rw [Mor.seq_assoc, tLUnit_nat, IsoA.inv_hom_seq]
  exact (congrArg (_ + ·) e.symm).trans (by
    rw [← Mor.add_seq, ← Mor.seq_add, ← add_tMap, neg_add_cancel, z, Mor.seq_zero, Mor.zero_seq])

end Runs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
