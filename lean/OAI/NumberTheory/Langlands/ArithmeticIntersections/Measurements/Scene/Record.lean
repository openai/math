module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Tag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.State

/-! Scored and unscored record probes. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open Tensor (Format)
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type}
variable {A B A' B' : Ports C} {I J L M : Type}

namespace Scene

open Analysis.Langlands

variable [Zero H] (p : Scene C H good) [Finite L] [Finite M] [Finite I] [Finite J]

/-- Scored record. -/
def score (x : H × ℝ) (a : L → I) (s : I → ℝ) : Probe p.data L :=
  p.tag (.single x) s a

@[simp] theorem point_score (x) (a : L → I) (s) (l) :
    (p.score x a s).point l = s (a l) :=
  p.point_tag (.single ..) a l

@[simp] theorem pull_score (x) (a : L → I) (s) (r : M → L) :
    (p.score x a s).pull r = p.score x (fun m => a (r m)) s :=
  p.pull_tag (.single ..) a r

@[simp] theorem score_const (x) (i : I) (s) :
    p.score x (fun _ : L => i) s = Probe.scalar (s i) :=
  p.tag_const (.single ..) i

theorem score_le {x} {a : L → I} {b : L → J} {s : I → ℝ} {t : J → ℝ}
    (h : ∀ l l', a l = a l' → b l = b l')
    (hc : ∀ l, t (b l) ≤ s (a l)) :
    p.score x b t ≤ p.score x a s :=
  p.tag_le (.single ..) (.single ..)
    (by simp only [Format.single_eqAt]; exact fun _ l l' he hx => h l l' (he hx)) hc

theorem score_eq {x} {a : L → I} {b : L → J} {s : I → ℝ} {t : J → ℝ}
    (h : ∀ l l', a l = a l' ↔ b l = b l')
    (hc : ∀ l, s (a l) = t (b l)) :
    p.score x a s = p.score x b t :=
  p.tag_eq (.single ..) (.single ..) (by simp [h]) hc

@[gcongr]
theorem score_mono (x) (a : L → I) {s t} (h : s ≤ t) :
    p.score x a s ≤ p.score x a t :=
  p.score_le (fun _ _ => id) (fun _ => h _)

theorem score_shift (x) (a : L → I) (s) (c : ℝ) :
    p.score x a (fun i => s i + c) = (p.score x a s).shift c :=
  p.tag_shift (.single ..) a c

theorem score_mul (x) (a : L → I) (b : L → J) (s t) :
    p.score x a s * p.score x b t =
      p.score x (fun l => (a l, b l)) (fun i => s i.1 + t i.2) := by
  have eq : (Format.single x (α := I)).prod (Format.single x (α := J)) = .single x := by
    refine Format.ext ?_
    simp [Prod.ext_iff, imp_and]
  unfold score
  rw [p.tag_mul (.single ..) (.single ..), eq]

theorem score_add (x) (a : L → I) (s t) :
    p.score x a (fun i => s i + t i) = p.score x a s * p.score x a t := by
  rw [score_mul]
  exact p.score_eq (by simp) (fun _ => rfl)

theorem price_score_id (x) (s : I → ℝ) :
    (p.score x id s).price = ⨆ i, (s i : EReal) := by
  rw [score, p.price_tag_id (.single ..), p.law.single]
  simp [p.law.unit]

theorem score_select (x) (a : L → I) (s)
    {r : M → L} (inj : Function.Injective r)
    (h : ∀ l m, a l = a (r m) → l ∈ Set.range r) :
    ((p.score x a s).pull r).push r ≤ p.score x a s :=
  p.tag_select (.single ..) a inj fun l hl =>
    ⟨x, fun m he => hl (h l m (by simpa using he))⟩

/-- Record state at one site. -/
def record (x : H × ℝ) (a : L → I) : State p.data L where
  val := p.score x a 0
  one_le := by
    simpa using p.score_le (x := x) (a := a) (b := fun _ => ()) (s := 0) (t := 0)
      (by simp) (by simp)
  mul_self := by rw [← score_add]; simp; rfl
  point := by simp

theorem val_record (x) (a : L → I) : (p.record x a).val = p.score x a 0 := rfl

@[simp] theorem pull_record (x) (a : L → I) (r : M → L) :
    (p.record x a).pull r = p.record x (fun m => a (r m)) :=
  State.ext (p.pull_score x a 0 r)

@[simp] theorem record_const (x) (i : I) : p.record x (fun _ : L => i) = ⊥ :=
  State.ext (by simp [val_record])

theorem record_le {a : L → I} {b : L → J} (x)
    (h : ∀ l l', a l = a l' → b l = b l') :
    p.record x b ≤ p.record x a := p.score_le h (by simp)

theorem record_eq {a : L → I} {b : L → J} (x)
    (h : ∀ l l', a l = a l' ↔ b l = b l') :
    p.record x a = p.record x b :=
  State.ext (p.score_eq h (by simp))

theorem record_id (x) (a : L → I) : p.record x a ≤ p.record x id :=
  p.record_le x (fun _ _ => congrArg a)

theorem record_prod (x) (a : L → I) (b : L → J) :
    p.record x (fun l => (a l, b l)) = p.record x a ⊔ p.record x b := by
  apply State.ext
  simp [val_record, score_mul]
  rfl

@[simp] theorem record_mul_score (x) (a : L → I) (s) :
    (p.record x a).val * p.score x a s = p.score x a s := by
  simp [val_record, ← score_add]

theorem price_record_id [Nonempty I] (x) :
    (p.record (L := I) x id).val.price = 0 := by
  simp [val_record, price_score_id]

theorem price_record_le (x) (a : L → I) :
    (p.record x a).val.price ≤ 0 := by
  refine (Probe.price_mono (State.val_mono (p.record_id x a))).trans ?_
  rw [val_record, price_score_id]
  simp


/-- Record at a finite set of sites. -/
def records (s : Finset (H × ℝ)) (a : L → I) : State p.data L :=
  s.sup (fun x => p.record x a)

@[simp] theorem pull_records (s) (a : L → I) (r : M → L) :
    (p.records s a).pull r = p.records s (fun m => a (r m)) := by
  simp [records]

theorem record_mem {x s} (h : x ∈ s) (a : L → I) :
    p.record x a ≤ p.records s a :=
  Finset.le_sup (f := fun y => p.record y a) h

@[simp] theorem records_empty (a : L → I) : p.records ∅ a = ⊥ := by simp [records]

@[simp] theorem records_insert [DecidableEq (H × ℝ)] (x s) (a : L → I) :
    p.records (insert x s) a = p.record x a ⊔ p.records s a := by simp [records]

@[simp] theorem records_singleton (x) (a : L → I) :
    p.records {x} a = p.record x a := by simp [records]

theorem records_diag (s : Finset (H × ℝ)) (hs : s.Nonempty) (a : L → I) :
    (p.records s a).val = p.tag (.diag s hs) 0 a := by
  classical
  induction s using Finset.induction_on with
  | empty => cases hs; contradiction
  | @insert x s _ ih =>
    by_cases h : s = ∅
    · subst s
      simp only [show insert x (∅ : Finset (H × ℝ)) = {x} by simp, records_singleton]
      rfl
    · rw [records_insert, State.val_sup, ih (Finset.nonempty_iff_ne_empty.mpr h),
        val_record, score, p.tag_mul (.single ..) (.diag ..)]
      exact p.tag_eq ((Format.LocalSum.single ..).prod (.diag ..)) (.diag ..)
        (by simp [or_imp]) (by simp)

theorem price_records_id [Nonempty L] (s : Finset (H × ℝ)) (hs : s.Nonempty) :
    (p.records (L := L) s id).val.price = (p.width s * Real.log (Nat.card L) : ℝ) := by
  rw [records_diag p s hs, p.price_tag_id (.diag ..), p.law.diag, wExtend_coe]

theorem record_select {x} {a : L → I} {S} (ha : p.record x a ≤ S)
    {r : M → L} (inj : Function.Injective r)
    (h : ∀ l m, a l = a (r m) → l ∈ Set.range r) :
    (S.val.pull r).push r ≤ S.val := by
  rw [← sup_eq_right.mpr ha, State.val_sup, Probe.pull_mul, Probe.projection]
  exact mul_le_mul_left (p.score_select x a 0 inj h) _

/-- Once a symbol is recorded, an independent diagonal can extend it. -/
theorem records_cost [Nonempty I] {x} {s : Finset (H × ℝ)} (h : x ∈ s) (a : L → I) :
    (p.records s a).val ≤
      (p.record x a).val.shift (p.width s * Real.log (Nat.card I) : ℝ) := by
  let R := p.record x a
  let D := p.records (L := I) s id
  let S := R.pull Prod.fst ⊔ D.pull Prod.snd
  let r (l) := (l, a l)
  have ha : p.record x (fun i => (a i.1, i.2)) ≤ S := by
    rw [record_prod]
    refine sup_le_sup (by simp [R]) ?_
    simpa [D] using State.pull_mono (@Prod.snd L I) (p.record_mem h id)
  have hh := p.record_select ha (r := r) (fun _ _ e => congrArg Prod.fst e)
    (fun l _ e => ⟨l.1, Prod.ext rfl ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)⟩)
  have h' := Probe.push_mono Prod.fst hh
  rw [← Probe.push_comp, show Prod.fst ∘ r = id from rfl, Probe.push_id,
    ← State.val_pull] at h'
  rw [← p.price_records_id s ⟨x,h⟩]
  convert h' using 1
  · simp [S, R, D, r, sup_eq_right.mpr (p.record_mem h a)]
  · exact (Probe.push_fst_prod R.val D.val).symm

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
