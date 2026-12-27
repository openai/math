module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Language
public import Mathlib.Basic.Real.Basic

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Pi

/-!
Rank on species, graded by supports. Multiplicativity for the box
(by disjoint-axis independence) implies compatibility with projection,
even when the projected system involves auxiliary variables.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

abbrev Grades := Finset ℕ → ℝ

def cauchy (a b : Grades) : Grades :=
  fun s => ∑ t ∈ s.powerset, a t * b (s \ t)

lemma add_cauchy (a b c : Grades) :
    cauchy (a+b) c = cauchy a c + cauchy b c := by
  funext; simp [cauchy, add_mul, Finset.sum_add_distrib]

lemma cauchy_add (a b c : Grades) :
    cauchy a (b+c) = cauchy a b + cauchy a c := by
  funext; simp [cauchy, mul_add, Finset.sum_add_distrib]

lemma sub_cauchy (a b c : Grades) :
    cauchy (a-b) c = cauchy a c - cauchy b c := by
  rw [eq_sub_iff_add_eq, ← add_cauchy, sub_add_cancel]

lemma cauchy_sub (a b c : Grades) :
    cauchy a (b-c) = cauchy a b - cauchy a c := by
  rw [eq_sub_iff_add_eq, ← cauchy_add, sub_add_cancel]

class Rank (M : Type*) [AddCommGroup M] [Language M] where
  rk {I} : Cut M I → Grades
  strict {I} : StrictMono (rk (I := I))
  rk_bot' {I} : rk (⊥ : Cut M I) = 0
  rk_push_add' {I J} (A : Cut M I) (v : V I J) :
    rk (A.push v) + rk (A.ker v) = rk A
  rk_box' {I J} (A : Cut M I) (B : Cut M J) :
    rk (A.box B) = cauchy (rk A) (rk B)

variable {M : Type*} [AddCommGroup M] [Language M] [Rank M] {I J K : Shape}

namespace Cut

def rk (A : Cut M I) : Grades := Rank.rk A

@[simp] lemma rk_bot : (⊥ : Cut M I).rk = 0 := Rank.rk_bot'

lemma rk_mono : Monotone (rk (M := M) (I := I)) := Rank.strict.monotone

lemma eq_of_rk {A B : Cut M I} (h : A ≤ B) (h' : A.rk = B.rk) : A = B :=
  h.eq_or_lt.resolve_right (fun g => (Rank.strict g).ne h')

lemma rk_nonneg (A : Cut M I) : 0 ≤ A.rk := rk_bot (M := M) (I := I) ▸ rk_mono bot_le

lemma rk_push_add (A : Cut M I) (v : V I J) :
    (A.push v).rk + (A.ker v).rk = A.rk :=
  Rank.rk_push_add' A v

@[simp] lemma rk_box (A : Cut M I) (B : Cut M J) :
    (A.box B).rk = cauchy A.rk B.rk := Rank.rk_box' A B

lemma rk_image (A : Cut M I) (v : V I J) (B : Cut M J)
    (hr : A.push v = B)
    (hk : ∀ x ∈ A, v.sel x = 0 → x = 0) : A.rk = B.rk := by
  have : A.ker v = ⊥ := le_bot_iff.mp (fun x h => hk x h.1 h.2)
  rw [← rk_push_add A v, hr, this, rk_bot, add_zero]

end Cut

namespace Def₂

variable {r : Arr M I → Arr M J → Prop} (h : Def₂ r)

lemma rk_graph_dom : h.graph.rk = h.dom.rk + h.mul.rk := by
  rw [← Cut.rk_push_add h.graph .L, push_L]
  congr 1
  apply Cut.rk_image _ .R
  · apply Cut.ext
    intro y
    constructor
    · rintro ⟨z, ⟨hz, hz' : z.l = 0⟩, rfl⟩
      change r 0 z.r
      rw [← hz']
      exact hz
    · exact fun hy => ⟨.pair 0 y, ⟨hy, rfl⟩, rfl⟩
  · exact fun _ hz hz' => Arr.ext hz.2 hz'

lemma rk_graph_ran : h.graph.rk = h.ran.rk + h.ker.rk := by
  rw [← Cut.rk_push_add h.graph .R, push_R]
  congr 1
  apply Cut.rk_image _ .L
  · apply Cut.ext
    intro x
    constructor
    · rintro ⟨z, ⟨hz, hz' : z.r = 0⟩, rfl⟩
      change r z.l 0
      rw [← hz']
      exact hz
    · exact fun hx => ⟨.pair x 0, ⟨hx, rfl⟩, rfl⟩
  · exact fun _ hz hz' => Arr.ext hz' hz.2

lemma balance : h.dom.rk + h.mul.rk = h.ran.rk + h.ker.rk :=
  h.rk_graph_dom.symm.trans h.rk_graph_ran

end Def₂

namespace Cut

lemma rk_sup_add (A B : Cut M I) :
    (A ⊔ B).rk + (A ⊓ B).rk = A.rk + B.rk := by
  have h : Def₂ (fun x z => x ∈ A ∧ z-x ∈ B) := (A.code.sel .L).conj (B.code.sub .R .L)
  have hd : h.dom = A := ext fun x => .intro
    (by rintro ⟨_, hx, _⟩; exact hx)
    (fun hx => Def₂.mem_dom _ |>.mpr ⟨x, hx, by simp⟩)
  have hm : h.mul = B := ext fun _ => by simp [Def₂.mem_mul]
  have hk : h.ker = A ⊓ B := by
    apply ext
    intro x
    rw [Def₂.mem_ker, mem_inf, zero_sub]
    exact and_congr_right fun _ => ⟨fun hx => by simpa using B.neg hx, B.neg⟩
  have hr : h.ran = A ⊔ B := by
    apply ext
    intro z
    rw [Def₂.mem_ran, mem_sup]
    constructor
    · rintro ⟨x, hx, hy⟩
      exact ⟨_, hx, _, hy, by simp⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, hx, by simpa⟩
  simpa only [hd, hm, hk, hr] using h.balance.symm

lemma rk_sup (A B : Cut M I) :
    (A ⊔ B).rk = A.rk + B.rk - (A ⊓ B).rk := eq_sub_of_add_eq (rk_sup_add A B)

lemma sup_box (A A' : Cut M I) (B : Cut M J) :
    (A ⊔ A').box B = A.box B ⊔ A'.box B := by
  refine (eq_of_rk (sup_le (box_mono le_sup_left le_rfl)
    (box_mono le_sup_right le_rfl)) ?_).symm
  simp [rk_sup, box_inf_box, sub_cauchy, add_cauchy]

lemma box_sup (A : Cut M I) (B B' : Cut M J) :
    A.box (B ⊔ B') = A.box B ⊔ A.box B' := by
  refine (eq_of_rk (sup_le (box_mono le_rfl le_sup_left)
    (box_mono le_rfl le_sup_right)) ?_).symm
  simp [rk_sup, box_inf_box, cauchy_sub, cauchy_add]

lemma push_box_left (A : Cut M I) (B : Cut M J) (v : V I K) :
    (A.box B).push (v.mul .id) = (A.push v).box B := by
  let u := v.mul (V.id (I := J))
  apply eq_of_rk
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun j => ⟨_, hx.col j, rfl⟩, fun i => hx.row (v.idx i),
      fun i j ho => hx.overlap (v.idx i) j (by simpa)⟩
  · have hk : (A.box B).ker u = (A.ker v).box B := by
      apply ext
      intro x
      rw [mem_ker]
      constructor
      · rintro ⟨hx, hx'⟩
        refine ⟨fun j => mem_ker.mpr ⟨hx.col j, ?_⟩, hx.row, hx.overlap⟩
        exact congrArg (fun y => y.col j) hx'
      · exact fun hx => ⟨box_mono inf_le_left le_rfl hx, Arr.col_ext (fun j => (hx.col j).2)⟩
    apply add_right_cancel (b := ((A.box B).ker u).rk)
    rw [rk_push_add, hk, rk_box, rk_box, rk_box, ← add_cauchy, rk_push_add]

lemma push_box_right (A : Cut M I) (B : Cut M J) (w : V J K) :
    (A.box B).push (V.id.mul w) = A.box (B.push w) := by
  let u := (V.id (I := I)).mul w
  apply eq_of_rk
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun j => hx.col (w.idx j), fun i => ⟨_, hx.row i, rfl⟩,
      fun i j ho => hx.overlap i (w.idx j) (by simpa)⟩
  · have hk : (A.box B).ker u = A.box (B.ker w) := by
      apply ext
      intro x
      rw [mem_ker]
      constructor
      · rintro ⟨hx, hx'⟩
        refine ⟨hx.col, fun i => mem_ker.mpr ⟨hx.row i, ?_⟩, hx.overlap⟩
        exact congrArg (fun y => y.row i) hx'
      · exact fun hx => ⟨box_mono le_rfl inf_le_left hx, Arr.row_ext (fun i => (hx.row i).2)⟩
    apply add_right_cancel (b := ((A.box B).ker u).rk)
    rw [rk_push_add, hk, rk_box, rk_box, rk_box, ← cauchy_add, rk_push_add]

end Cut

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species
