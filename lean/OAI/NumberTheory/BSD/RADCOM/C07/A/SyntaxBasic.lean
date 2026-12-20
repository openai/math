module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Const

/-!
# Validity and semantics API for events

Write `e.Valid B s` if `e : Event`, or
`Event.Valid (.sup e f) B s` (dot notation on complex expressions
often encounters `PosExpr` instead of `Event`).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

variable {Λ : Type*} {s s' : Finset ℕ} {p : Pairing Λ}
  {B B' b : Box} {r : Grant Λ} {t : Test} {a : Atom} {e f : Event}

theorem Pairing.Valid.mono {Y Z Y' Z' : Finset ℕ}
    (h : p.Valid Y Z) (l : Y ⊆ Y') (r : Z ⊆ Z') :
    p.Valid Y' Z' :=
  ⟨h.left.trans l, fun i hi => r (h.right i hi), h.inj⟩

namespace Test

theorem Valid.mono (h : t.Valid B s) (hs : s ⊆ s') : t.Valid B s' :=
  ⟨h.sub.trans hs, h.price⟩

theorem Valid.self (h : t.Valid B s) : t.Valid B t.s :=
  ⟨Finset.Subset.refl _, h.price⟩

theorem Valid.mono_band (h : t.Valid B s) (hb : B'.band ≤ B.band) : t.Valid B' s :=
  ⟨h.sub, h.price.mono hb⟩

@[simp] theorem valid_mk {pr : Price} : Valid ⟨s, pr⟩ B s' ↔ s ⊆ s' ∧ pr.Valid B.band :=
  ⟨fun h => ⟨h.sub, h.price⟩, fun h => ⟨h.1,h.2⟩⟩

end Test

namespace Grant

theorem Valid.mono (h : r.Valid B s) (hs : s' ⊆ s) : r.Valid B s' :=
  ⟨h.sub, fun _ hi => h.y _ (hs hi), fun _ hi => h.z _ (hs hi)⟩

theorem Valid.mono_box (h : r.Valid B s) (hb : B ≤ B') : r.Valid B' s :=
  ⟨h.sub.trans hb, h.y, h.z⟩

theorem Valid.self (h : r.Valid B s) : r.Valid r.b s :=
  ⟨le_rfl, h.y, h.z⟩

@[simp] theorem valid_empty : r.Valid B ∅ ↔ r.b ≤ B :=
  ⟨fun h => h.sub, fun h => ⟨h, by simp, by simp⟩⟩

@[simp] theorem cost_empty (r : Grant Λ) (v : ℝ) : r.cost ∅ v = 0 := by simp [cost]

theorem cost_singleton (r : Grant Λ) (i : ℕ) (v : ℝ) :
    r.cost {i} v = Real.exp v * r.y i + r.z i := by simp [cost]

theorem cost_insert {i : ℕ} (hi : i ∉ s) (v : ℝ) :
    r.cost (insert i s) v = Real.exp v * r.y i + r.z i + r.cost s v := by simp [cost, hi]

theorem cost_union (h : Disjoint s s') (v : ℝ) :
    r.cost (s ∪ s') v = r.cost s v + r.cost s' v :=
  Finset.sum_union h

theorem cost_eq (r : Grant Λ) (s : Finset ℕ) (v : ℝ) :
    r.cost s v = Real.exp v * (∑ i ∈ s, r.y i) + ∑ i ∈ s, r.z i := by
  rw [cost, Finset.sum_add_distrib, Finset.mul_sum]

theorem continuous_cost (r : Grant Λ) (s : Finset ℕ) :
    Continuous (r.cost s) := by unfold cost; fun_prop

theorem cost_mono {Ω : Type*} {q : Grant Ω}
    (hy : ∀ i ∈ s, r.y i ≤ q.y i) (hz : ∀ i ∈ s, r.z i ≤ q.z i)
    (v : ℝ) : r.cost s v ≤ q.cost s v :=
  Finset.sum_le_sum fun _ hi => add_le_add
    (mul_le_mul_of_nonneg_left (hy _ hi) (Real.exp_pos v).le) (hz _ hi)

theorem cost_congr {Ω : Type*} {q : Grant Ω}
    (hy : ∀ i ∈ s, r.y i = q.y i) (hz : ∀ i ∈ s, r.z i = q.z i)
    (v : ℝ) : r.cost s v = q.cost s v :=
  Finset.sum_congr rfl fun i hi => by rw [hy i hi, hz i hi]

namespace Valid

variable (h : r.Valid B s)
include h

private theorem part {i : ℕ} (hi : i ∈ s) (v : ℝ) :
    0 ≤ Real.exp v * r.y i + r.z i :=
  add_nonneg (mul_nonneg (Real.exp_pos _).le (h.y i hi)) (h.z i hi)

theorem cost_nonneg (v : ℝ) : 0 ≤ r.cost s v :=
  Finset.sum_nonneg fun _ hi => h.part hi v

theorem cost_subset (hs : s' ⊆ s) (v : ℝ) : r.cost s' v ≤ r.cost s v :=
  Finset.sum_le_sum_of_subset_of_nonneg hs fun _ hi _ => h.part hi v

theorem le_cost {i : ℕ} (hi : i ∈ s) (v : ℝ) :
    Real.exp v * r.y i + r.z i ≤ r.cost s v :=
  Finset.single_le_sum (fun _ hj => h.part hj v) hi

theorem y_le_cost {i : ℕ} (hi : i ∈ s) (v : ℝ) :
    Real.exp v * r.y i ≤ r.cost s v :=
  (le_add_of_nonneg_right (h.z i hi)).trans (h.le_cost hi v)

theorem z_le_cost {i : ℕ} (hi : i ∈ s) (v : ℝ) :
    r.z i ≤ r.cost s v :=
  (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos v).le (h.y i hi))).trans (h.le_cost hi v)

end Valid
end Grant

variable {x : ℝ × ℝ} {m n : ℕ → ℝ}

namespace Atom
@[simp] theorem valid_cone : (cone t).Valid B s ↔ t.Valid B s := Iff.rfl
@[simp] theorem valid_box : (box b).Valid B s ↔ b ≤ B := Iff.rfl
@[simp] theorem allows_cone : (cone t).Allows r ↔ t.Allows r := Iff.rfl
@[simp] theorem allows_box : (box b).Allows r ↔ r.b ≤ b := Iff.rfl
@[simp] theorem holds_cone : (cone t).Holds x n ↔ t.Holds x n := Iff.rfl
@[simp] theorem holds_box : (box b).Holds x n ↔ x ∈ b.cell.half := Iff.rfl

theorem Valid.mono (h : a.Valid B s) (hs : s ⊆ s') : a.Valid B s' := by
  match a with
  | .cone t => exact (valid_cone.mp h).mono hs
  | .box _ => exact h

end Atom

namespace Event

theorem Valid.mono (h : e.Valid B s) (hs : s ⊆ s') : e.Valid B s' :=
  fun _ ha => (h _ ha).mono hs

theorem Valid.subset (h : e.Valid B s) (hf : f.vars ⊆ e.vars) : f.Valid B s :=
  fun _ ha => h _ (hf ha)

@[simp] theorem valid_var : Valid (.var a) B s ↔ a.Valid B s := by simp [Valid]
@[simp] theorem valid_top : Valid .top B s := by simp [Valid]
@[simp] theorem valid_bot : Valid .bot B s := by simp [Valid]

@[simp] theorem valid_sup : Valid (.sup e f) B s ↔ e.Valid B s ∧ f.Valid B s := by
  simp [Valid, or_imp, forall_and]
@[simp] theorem valid_inf : Valid (.inf e f) B s ↔ e.Valid B s ∧ f.Valid B s := by
  simp [Valid, or_imp, forall_and]

theorem Valid.sup (he : e.Valid B s) (hf : f.Valid B s) : Valid (.sup e f) B s :=
  valid_sup.mpr ⟨he,hf⟩
theorem Valid.inf (he : e.Valid B s) (hf : f.Valid B s) : Valid (.inf e f) B s :=
  valid_inf.mpr ⟨he,hf⟩

@[simp] theorem valid_cone : (cone t).Valid B s ↔ t.Valid B s := valid_var
@[simp] theorem valid_box : (box b).Valid B s ↔ b ≤ B := valid_var
@[simp] theorem valid_coneConst {p l : ℝ} :
    (coneConst s' p l).Valid B s ↔ (Test.const s' p l).Valid B s := valid_cone

@[simp] theorem allows_var : Allows (.var a) r ↔ a.Allows r := Iff.rfl
@[simp] theorem allows_top : Allows .top r := trivial
@[simp] theorem allows_bot : ¬ Allows .bot r := id
@[simp] theorem allows_sup : Allows (.sup e f) r ↔ e.Allows r ∨ f.Allows r := Iff.rfl
@[simp] theorem allows_inf : Allows (.inf e f) r ↔ e.Allows r ∧ f.Allows r := Iff.rfl
@[simp] theorem allows_cone : (cone t).Allows r ↔ t.Allows r := Iff.rfl
@[simp] theorem allows_box : (box b).Allows r ↔ r.b ≤ b := Iff.rfl
@[simp] theorem allows_coneConst {p l : ℝ} :
    (coneConst s p l).Allows r ↔ (Test.const s p l).Allows r := Iff.rfl

@[simp] theorem holds_var : Holds (.var a) x n ↔ a.Holds x n := Iff.rfl
@[simp] theorem holds_top : Holds .top x n := trivial
@[simp] theorem holds_bot : ¬ Holds .bot x n := id
@[simp] theorem holds_sup : Holds (.sup e f) x n ↔ e.Holds x n ∨ f.Holds x n := Iff.rfl
@[simp] theorem holds_inf : Holds (.inf e f) x n ↔ e.Holds x n ∧ f.Holds x n := Iff.rfl
@[simp] theorem holds_cone : (cone t).Holds x n ↔ t.Holds x n := Iff.rfl
@[simp] theorem holds_box : (box b).Holds x n ↔ x ∈ b.cell.half := Iff.rfl
@[simp] theorem holds_coneConst {p l : ℝ} :
    (coneConst s p l).Holds x n ↔ (Test.const s p l).Holds x n := Iff.rfl

theorem Allows.holds (h : e.Allows r) (hx : x ∈ r.b.cell.half) :
    e.Holds x (fun i => Real.exp x.1 * r.y i + r.z i) := by
  refine e.interpret_mono ?_ h
  rintro (t|b) _ ht
  · exact (Atom.allows_cone.mp ht) x (Cell.half_subset hx)
  · exact Cell.half_mono (Box.le_cell.mpr (Atom.allows_box.mp ht)) hx

namespace Valid

variable (he : e.Valid B s)
include he

theorem holds_anti (h : ∀ i ∈ s, n i ≤ m i) :
    e.Holds x m → e.Holds x n := by
  apply PosExpr.interpret_mono
  rintro (t|b) ht hn
  · exact le_trans (Finset.sum_le_sum fun _ hi =>
      h _ ((Atom.valid_cone.mp (he _ ht)).sub hi)) (Atom.holds_cone.mp hn)
  · exact hn

theorem holds_congr (h : ∀ i ∈ s, m i = n i) :
    e.Holds x m ↔ e.Holds x n :=
  ⟨he.holds_anti (fun i hi => (h i hi).ge), he.holds_anti (fun i hi => (h i hi).le)⟩

theorem allows_mono {Ω : Type*} {q : Grant Ω} (hb : r.b ≤ q.b)
    (hy : ∀ i ∈ s, r.y i ≤ q.y i) (hz : ∀ i ∈ s, r.z i ≤ q.z i) :
    e.Allows q → e.Allows r := by
  apply PosExpr.interpret_mono
  rintro (t|b) ht h
  · intro x hx
    have hs := (Atom.valid_cone.mp (he _ ht)).sub
    exact le_trans (Grant.cost_mono (fun i hi => hy i (hs hi)) (fun i hi => hz i (hs hi)) _)
      ((Atom.allows_cone.mp h) x (Cell.closed_mono (Box.le_cell.mpr hb) hx))
  · exact hb.trans (Atom.allows_box.mp h)

end Valid
end Event
end OAI.NumberTheory.BSD.RADCOM.Cones
