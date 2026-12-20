module

public import OAI.NumberTheory.EllipticRank.LEX.Fast
public import OAI.NumberTheory.EllipticRank.LEX.Neutral

/-! Linearity of trace prelude. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

/-- Depends only on the first n clock readings. -/
def Cylinder (n : ℕ) {A : Type*} (f : Clock → A) :=
  ∀ ⦃κ κ' : Clock⦄, (∀ i < n, κ i = κ' i) → f κ = f κ'

structure Linear (n : ℕ) (f : Clock → ℝ) : Prop where
  cyl : Cylinder n f
  add_eq (κ y) : f (κ + y) = f κ + f y
  smul_eq (r : ℝ) (κ) : f (r • κ) = r * f κ

namespace Linear
variable {n : ℕ} {f g : Clock → ℝ}

lemma coord {i} (h : i < n) : Linear n (· i) :=
  ⟨fun _ _ k => k _ h,fun _ _ => rfl, fun _ _ => rfl⟩

lemma now : Linear (n+1) Clock.now := coord (Nat.zero_lt_succ _)

lemma rest (h : Linear n f) : Linear (n+1) (fun κ => f κ.rest) :=
  ⟨fun _ _ k => h.cyl (fun _ l => k _ (Nat.succ_lt_succ l)),
   fun _ _ => h.add_eq _ _,fun _ _ => h.smul_eq ..⟩

lemma zero : Linear n (fun _ => 0) :=
  ⟨fun _ _ _ => rfl, fun _ _ => (add_zero _).symm, fun _ _ => (mul_zero _).symm⟩

lemma add (h : Linear n f) (j : Linear n g) : Linear n (fun κ => f κ + g κ) where
  cyl := fun _ _ k => congrArg₂ _ (h.cyl k) (j.cyl k)
  add_eq _ _ := by rw [h.add_eq,j.add_eq,add_add_add_comm]
  smul_eq _ _ := by rw [h.smul_eq,j.smul_eq,mul_add]

lemma neg (h : Linear n f) : Linear n (fun κ => -f κ) where
  cyl := fun _ _ k => congrArg _ (h.cyl k)
  add_eq _ _ := by rw [h.add_eq, neg_add]
  smul_eq _ _ := by rw [h.smul_eq, mul_neg]

lemma mul (h : Linear n f) (r : ℝ) : Linear n (fun κ => f κ * r) where
  cyl := fun _ _ k => congrArg (· * r) (h.cyl k)
  add_eq _ _ := by rw [h.add_eq, add_mul]
  smul_eq _ _ := by rw [h.smul_eq, mul_assoc]

lemma mul_left (h : Linear n f) (r : ℝ) : Linear n (fun κ => r * f κ) := by
  simpa only [mul_comm _ r] using h.mul r

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Clock → ℝ}
    (h : ∀ i ∈ s, Linear n (f i)) :
    Linear n (fun κ => ∑ i ∈ s, f i κ) := by
  simpa [← Finset.sum_apply] using
    (Finset.sum_induction _ _ (fun _ _ => add) zero h : Linear n (∑ i ∈ s, f i))

end Linear

/-- Exact tests at linear depths. -/
inductive Script (n : ℕ) {Ω : Type} : (Clock → Exact Ω) → Prop
  | zero : Script n (fun _ => 0)
  | add {X Y} : Script n X → Script n Y → Script n (fun κ => X κ + Y κ)
  | tap {d} {A : Type} (f : Ω → A) : Linear n d → Script n (fun κ => Test.exact (d κ) f)

namespace Script
variable {n : ℕ} {Ω : Type} {X : Clock → Exact Ω}

lemma rest (h : Script n X) : Script (n+1) (fun κ => X κ.rest) := by
  induction h with
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | tap _ l => exact .tap _ l.rest

lemma sum {ι : Type*} {s : Finset ι} {X : ι → Clock → Exact Ω}
    (h : ∀ i ∈ s, Script n (X i)) : Script n (fun κ => ∑ i ∈ s, X i κ) := by
  simpa [← Finset.sum_apply] using
    (Finset.sum_induction _ _ (fun _ _ => add) zero h : Script n (∑ i ∈ s, X i))

lemma fixed (X : Exact Ω) {d} (l : Linear n d) : Script n (fun κ => X.dil (d κ)) := by
  induction X using Test.plain_induction with
  | zero => exact .zero
  | exact => exact .tap _ (l.mul _)
  | add _ _ i j => simp only [Test.add_dil]; exact i.add j

lemma cyl (h : Script n X) : Cylinder n X := by
  intro κ y l
  induction h with
  | zero => rfl
  | add _ _ i j => exact congrArg₂ _ i j
  | tap _ d => simp only [d.cyl l]

lemma stitch (h : Script n X) {P} (κ y) :
    Test.Stitch (widen (J := P) (X κ)) (X y) (widen (X (κ+y))) := by
  induction h with
  | zero => exact .down .zero (by simp)
  | add _ _ i j => rw [map_add,map_add]; exact i.pair j
  | tap _ d =>
    rw [widen_exact,widen_exact,d.add_eq]
    exact .tap _ _ le_rfl le_rfl le_rfl

lemma smul_eq (h : Script n X) (r : ℝ) (κ) : X (r • κ) = (X κ).dil r := by
  induction h with
  | zero => rfl
  | add _ _ i j => simp only [Test.add_dil,i,j]
  | tap _ d => simp only [d.smul_eq,Test.exact_dil]

end Script

lemma tapsAt_script (rs : List E.Row) : Script (rs.length + 2) (tapsAt rs) := by
  induction rs with
  | nil => exact .zero
  | cons r l ih => exact ih.rest.add (.fixed _ .now)

lemma feesAt_linear (rs : List E.Row) : Linear (rs.length + 2) (feesAt rs) := by
  induction rs with
  | nil => exact .zero
  | cons r l ih => exact ih.rest.add (Linear.now.mul _)

namespace Trace
variable (τ : E.Trace) (c : E.Chart)

abbrev n := τ.rows.length + 2

lemma w_lin : Linear τ.n τ.w := .coord (by unfold n; omega)
lemma z_lin : Linear τ.n τ.z := .coord (by unfold n; omega)

def origin (κ : Clock) := -(2*τ.w κ)
def prolog (κ : Clock) := c.lead (τ.w κ) (τ.z κ) + τ.frozen κ
def offset (κ : Clock) := c.tax (τ.w κ) (τ.z κ) + τ.fee κ

lemma origin_lin : Linear τ.n τ.origin := (τ.w_lin.mul_left 2).neg

lemma prolog_lin : Script τ.n (τ.prolog c) := by
  refine Script.add (Script.sum ?_) (tapsAt_script _)
  rintro (r|a) -
  · exact .tap _ τ.w_lin.neg
  · exact .tap _ τ.z_lin

lemma offset_lin : Linear τ.n (τ.offset c) := by
  refine Linear.add (Linear.sum ?_) ((τ.w_lin.mul _).add (feesAt_linear _))
  rintro (r|a) -
  · exact τ.w_lin.mul _
  · exact (τ.z_lin.add (τ.w_lin.mul_left _)).mul _

lemma bill_eq (v T κ) :
    τ.bill c v T κ =
      c.q v (τ.origin κ) (widen (τ.prolog c κ) + T) - τ.offset c κ + τ.credit v := by
  unfold bill Chart.inc origin prolog offset
  rw [map_add, add_assoc, ← sub_sub]

@[simp] lemma credit_none : τ.credit none = 0 := rfl
@[simp] lemma credit_some (v) : τ.credit (some v) = τ.earned v := rfl

lemma bill_cold (T κ) :
    τ.bill c none T κ =
      c.q none (τ.origin κ) (τ.prolog c κ + T) - τ.offset c κ := by
  rw [bill_eq, Test.widen_plain, credit_none, add_zero]

lemma bill_stitch (v) {X T : Test (E.port v) E.Ω} {Y : Exact E.Ω}
    (h : X.Stitch Y T) (κ y) :
    τ.bill c v T (κ+y) ≤ τ.bill c v X κ + τ.bill c none Y y := by
  rw [bill_eq, bill_eq, bill_cold, τ.origin_lin.add_eq, (τ.offset_lin c).add_eq]
  have := c.stitch v (τ.origin κ) (τ.origin y) (((τ.prolog_lin c).stitch κ y).pair h)
  linarith only [this]

lemma bill_dil (T) {r} (hr : 0 ≤ r) (κ) :
    τ.bill c none (T.dil r) (r • κ) = r * τ.bill c none T κ := by
  rw [bill_cold,bill_cold,τ.origin_lin.smul_eq,(τ.offset_lin c).smul_eq,
    (τ.prolog_lin c).smul_eq, ← Test.add_dil, c.dil _ _ hr, mul_sub]

lemma bill_mono (v) {T U : Test (E.port v) E.Ω} (h : T ≤ U) (κ) :
    τ.bill c v T κ ≤ τ.bill c v U κ := by
  rw [bill_eq, bill_eq]
  exact add_le_add (sub_le_sub (c.mono _ _ (add_le_add le_rfl h)) le_rfl) le_rfl

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
