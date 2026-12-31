module

public import OAI.Analysis.AsymptoticField.Regular
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import OAI.Analysis.AsymptoticField.Derivative


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace ConormalBounds

open Filter Set
open scoped Topology

variable [Scale]
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable {P : Set (X → X)} {x : X} {f g : X → Y} {A B : ℝ} {k : ℕ}

/-! ## Setup -/

section

/-- Derivative along a vector field. -/
def cv (v : X → X) (f : X → Y) (x : X) : Y :=
  fderiv 𝓡 f x (v x)

/-- Composition of vector fields, outermost first. -/
def cvs : List (X → X) → (X → Y) → X → Y
| [], f => f
| v :: vs, f => cv v (cvs vs f)

/-- Pointwise bound through any fixed word. For composability we require
regularity after each such differentiation, so no separate regularity
assumption on the alphabet is needed. -/
structure CoAt (P : Set (X → X)) (f : X → Y) (x : X) (A : ℝ) : Prop where
  jets : ∀ vs : List (X → X), (∀ v ∈ vs, v ∈ P) →
    RegularAt (cvs vs f) x ∧ ‖cvs vs f x‖ ≤ A

variable {Q : Set (X → X)}

theorem CoAt.reg (h : CoAt P f x A) : RegularAt f x :=
  (h.jets [] (by simp)).1

theorem CoAt.le (h : CoAt P f x A) : ‖f x‖ ≤ A :=
  (h.jets [] (by simp)).2

theorem CoAt.nonneg (h : CoAt P f x A) : 0 ≤ A := (norm_nonneg _).trans h.le

theorem CoAt.mono (h : CoAt P f x A) (hAB : A ≤ B) : CoAt P f x B where
  jets vs hvs := (h.jets vs hvs).imp_right (·.trans hAB)

theorem CoAt.subset (h : CoAt P f x A) (hQP : Q ⊆ P) : CoAt Q f x A where
  jets vs hvs := h.jets vs (fun v hv => hQP (hvs v hv))

section
omit [Model X X₀] [Model Y Y₀]

@[simp] theorem cvs_nil (f : X → Y) : cvs [] f = f := rfl

theorem cvs_cons (v : X → X) (vs) (f : X → Y) :
    cvs (v :: vs) f = cv v (cvs vs f) := rfl

theorem cvs_append (vs ws : List (X → X)) (f : X → Y) :
    cvs (vs ++ ws) f = cvs vs (cvs ws f) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.cons_append, cvs_cons, ih, cvs_cons]

end

theorem CoAt.word (h : CoAt P f x A) {ws : List (X → X)}
    (hws : ∀ w ∈ ws, w ∈ P) : CoAt P (cvs ws f) x A where
  jets vs hvs := by
    rw [← cvs_append]
    refine h.jets _ fun v hv => (List.mem_append.mp hv).elim (hvs _) (hws _)

theorem CoAt.cv (h : CoAt P f x A) {v : X → X} (hv : v ∈ P) :
    CoAt P (cv v f) x A :=
  h.word (ws := [v]) (by simpa using hv)

end

/-! ## Algebra via finite-order bounds -/

/-- Finite-order conormal estimate. -/
structure CoLe (k : ℕ) (P : Set (X → X)) (f : X → Y) (x : X) (A : ℝ) : Prop where
  jets : ∀ vs : List (X → X), vs.length ≤ k → (∀ v ∈ vs, v ∈ P) →
    RegularAt (cvs vs f) x ∧ ‖cvs vs f x‖ ≤ A

theorem coAt_iff_coLe :
    CoAt P f x A ↔ ∀ k, CoLe k P f x A :=
  ⟨fun h _ => ⟨fun vs _ => h.jets vs⟩, fun h => ⟨fun vs => (h _).jets vs le_rfl⟩⟩

theorem CoAt.coLe (h : CoAt P f x A) (k : ℕ) : CoLe k P f x A :=
  coAt_iff_coLe.mp h k

theorem CoLe.reg (h : CoLe k P f x A) : RegularAt f x :=
  (h.jets [] (by simp) (by simp)).1

theorem CoLe.le (h : CoLe k P f x A) : ‖f x‖ ≤ A :=
  (h.jets [] (by simp) (by simp)).2

theorem CoLe.nonneg (h : CoLe k P f x A) : 0 ≤ A := (norm_nonneg _).trans h.le

theorem CoLe.mono (h : CoLe k P f x A) (hAB : A ≤ B) : CoLe k P f x B where
  jets vs hk hvs := (h.jets vs hk hvs).imp_right (·.trans hAB)

theorem CoLe.of_le (h : CoLe k P f x A) {m} (hm : m ≤ k) : CoLe m P f x A where
  jets vs hk := h.jets vs (hk.trans hm)

theorem CoLe.pred (h : CoLe (k+1) P f x A) : CoLe k P f x A :=
  h.of_le (Nat.le_succ _)

theorem CoLe.cv (h : CoLe (k+1) P f x A) {v} (hv : v ∈ P) :
    CoLe k P (cv v f) x A where
  jets vs hl hvs := by
    have hh : cvs (vs ++ [v]) f = cvs vs (ConormalBounds.cv v f) := cvs_append _ [v] f
    rw [← hh]
    refine h.jets _ (by simpa using hl) ?_
    intro w hw
    rcases List.mem_append.mp hw with hm | hm
    · exact hvs _ hm
    · rwa [List.mem_singleton.mp hm]

/-- Given today's estimate and the estimate one order lower for each derivative,
conclude the conormal estimate. The derivative estimates are required only for
positive total order. -/
theorem coLe_step (hreg : RegularAt f x) (hle : ‖f x‖ ≤ A)
    (h : ∀ j, k = j+1 → ∀ v ∈ P, CoLe j P (cv v f) x A) :
    CoLe k P f x A where
  jets vs hl hvs := by
    induction vs using List.reverseRecOn with
    | nil => exact ⟨hreg, hle⟩
    | append_singleton vs v _ =>
      cases k with
      | zero => simp at hl
      | succ j =>
        rw [cvs_append]
        exact (h _ rfl v (hvs _ (by simp))).jets vs (by simpa using hl)
          (fun w hw => hvs _ (List.mem_append_left _ hw))

section
omit [Model X X₀] [Model Y Y₀]

theorem eventuallyEq_cv (h : f =ᶠ[𝓝 x] g) (v : X → X) :
    cv v f =ᶠ[𝓝 x] cv v g := by
  exact h.fderiv.mono fun _ hy => DFunLike.congr_fun hy _

theorem eventuallyEq_cvs (h : f =ᶠ[𝓝 x] g) (vs : List (X → X)) :
    cvs vs f =ᶠ[𝓝 x] cvs vs g := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact eventuallyEq_cv ih _

end

theorem CoLe.congr (hf : CoLe k P f x A) (h : g =ᶠ[𝓝 x] f) :
    CoLe k P g x A where
  jets vs hl hvs := by
    have j := hf.jets vs hl hvs
    have eq := eventuallyEq_cvs h vs
    exact ⟨j.1.congr eq, eq.self_of_nhds ▸ j.2⟩

theorem CoAt.congr (hf : CoAt P f x A) (h : g =ᶠ[𝓝 x] f) :
    CoAt P g x A :=
  coAt_iff_coLe.mpr fun _ => (hf.coLe _).congr h

theorem coAt_const {y : Y} (hy : ‖y‖ ≤ A) : CoAt P (fun _ => y) x A := by
  refine coAt_iff_coLe.mpr fun k => ?_
  induction k using Nat.strong_induction_on generalizing y with
  | h k ih =>
    refine coLe_step (RegularAt.const y) hy fun j hj v _ => ?_
    have le0 : ‖(0 : Y)‖ ≤ A := by simpa using (norm_nonneg _).trans hy
    unfold ConormalBounds.cv
    simpa using ih j (by omega) le0

theorem CoAt.zero : CoAt P (fun _ => (0 : Y)) x 0 := coAt_const (by simp)

section Add

variable [ModelVectorSpace Y Y₀]

theorem CoLe.add (hf : CoLe k P f x A) (hg : CoLe k P g x B) :
    CoLe k P (fun x => f x + g x) x (max A B) := by
  induction k using Nat.strong_induction_on generalizing f g with
  | h k ih =>
    apply coLe_step (hf.reg.add hg.reg)
    · have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
      exact um_add' hf.le hg.le
    · rintro j rfl v hv
      apply (ih _ (Nat.lt_succ_self _) (hf.cv hv) (hg.cv hv)).congr
      filter_upwards [hf.reg.eventually, hg.reg.eventually] with y fy gy
      simpa only [dirDerivWithin_univ] using! CDR.dirDerivWithin_add fy.cdr gy.cdr (v y)

theorem CoLe.add_same (hf : CoLe k P f x A) (hg : CoLe k P g x A) :
    CoLe k P (fun x => f x + g x) x A :=
  max_self A ▸ hf.add hg

theorem CoLe.smul {a : X → 𝓡} (ha : CoLe k P a x A) (hf : CoLe k P f x B) :
    CoLe k P (fun x => a x • f x) x (A * B) := by
  induction k using Nat.strong_induction_on generalizing a f with
  | h k ih =>
    apply coLe_step (ha.reg.smul hf.reg)
    · rw [norm_smul]
      exact mul_le_mul ha.le hf.le (norm_nonneg _) ha.nonneg
    rintro j rfl v hv
    have hj := Nat.lt_succ_self j
    apply ((ih _ hj (ha.cv hv) hf.pred).add_same (ih _ hj ha.pred (hf.cv hv))).congr
    filter_upwards [ha.reg.eventually, hf.reg.eventually] with y ay fy
    simpa only [dirDerivWithin_univ] using! CDR.dirDerivWithin_smul ay.cdr fy.cdr (v y)

theorem CoLe.neg (hf : CoLe k P f x A) : CoLe k P (fun x => -f x) x A := by
  simpa using ((coAt_const (y := (-1 : 𝓡)) le_rfl).coLe _).smul hf

theorem CoLe.sub (hf : CoLe k P f x A) (hg : CoLe k P g x B) :
    CoLe k P (fun x => f x - g x) x (max A B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem CoLe.sum {ι : Type*} {s : Finset ι} {F : ι → X → Y} (hA : 0 ≤ A)
    (h : ∀ i ∈ s, CoLe k P (F i) x A) :
    CoLe k P (fun x => ∑ i ∈ s, F i x) x A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (CoAt.zero.mono hA).coLe _
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add_same (ih h.2)

theorem CoAt.add (hf : CoAt P f x A) (hg : CoAt P g x B) :
    CoAt P (fun x => f x + g x) x (max A B) :=
  coAt_iff_coLe.mpr fun _ => (hf.coLe _).add (hg.coLe _)

theorem CoAt.add_same (hf : CoAt P f x A) (hg : CoAt P g x A) :
    CoAt P (fun x => f x + g x) x A :=
  coAt_iff_coLe.mpr fun _ => (hf.coLe _).add_same (hg.coLe _)

theorem CoAt.neg (hf : CoAt P f x A) : CoAt P (fun x => -f x) x A :=
  coAt_iff_coLe.mpr fun _ => (hf.coLe _).neg

theorem CoAt.sub (hf : CoAt P f x A) (hg : CoAt P g x B) :
    CoAt P (fun x => f x - g x) x (max A B) :=
  coAt_iff_coLe.mpr fun _ => (hf.coLe _).sub (hg.coLe _)

theorem CoAt.sum {ι : Type*} {s : Finset ι} {F : ι → X → Y} (hA : 0 ≤ A)
    (h : ∀ i ∈ s, CoAt P (F i) x A) :
    CoAt P (fun x => ∑ i ∈ s, F i x) x A :=
  coAt_iff_coLe.mpr fun _ => CoLe.sum hA (fun _ hi => (h _ hi).coLe _)

theorem CoAt.smul {a : X → 𝓡} (ha : CoAt P a x A) (hf : CoAt P f x B) :
    CoAt P (fun x => a x • f x) x (A * B) :=
  coAt_iff_coLe.mpr fun _ => (ha.coLe _).smul (hf.coLe _)

end Add

section Scalar

variable {𝕜 : Type} [RCLike 𝕜] {u v : X → Col 𝕜}

theorem CoLe.mul (hu : CoLe k P u x A) (hv : CoLe k P v x B) :
    CoLe k P (fun x => u x * v x) x (A * B) := by
  induction k using Nat.strong_induction_on generalizing u v with
  | h k ih =>
    apply coLe_step (hu.reg.mul hv.reg)
    · rw [norm_mul]
      exact mul_le_mul hu.le hv.le (norm_nonneg _) hu.nonneg
    rintro j rfl a ha
    have hj := Nat.lt_succ_self j
    apply ((ih _ hj (hu.cv ha) hv.pred).add_same (ih _ hj hu.pred (hv.cv ha))).congr
    filter_upwards [hu.reg.eventually, hv.reg.eventually] with y uy vy
    simpa only [dirDerivWithin_univ] using! CDR.dirDerivWithin_mul uy.cdr vy.cdr (a y)

theorem CoAt.mul (hu : CoAt P u x A) (hv : CoAt P v x B) :
    CoAt P (fun x => u x * v x) x (A * B) :=
  coAt_iff_coLe.mpr fun _ => (hu.coLe _).mul (hv.coLe _)

theorem CoAt.pow (hu : CoAt P u x A) (n : ℕ) : CoAt P (fun x => u x ^ n) x (A^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact coAt_const (by simp)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hu

theorem CoLe.inv (hu : CoLe k P u x A) (hne : u x ≠ 0) (hl : A ≤ ‖u x‖) :
    CoLe k P (fun x => (u x)⁻¹) x A⁻¹ := by
  have hpos : 0 < A := (norm_pos_iff.mpr hne).trans_le hu.le
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hi := hu.reg.inv hne
    refine coLe_step hi (by rw [norm_inv]; exact inv_anti₀ hpos hl) ?_
    rintro j rfl a ha
    have hi' := ih _ (Nat.lt_succ_self _) hu.pred
    have hz := (hu.cv ha).mul hi'
    rw [mul_inv_cancel₀ hpos.ne'] at hz
    have hz' := (hz.mul hi').neg
    rw [one_mul] at hz'
    apply hz'.congr
    have un := hu.reg.diff.continuousAt.eventually_ne hne
    filter_upwards [hu.reg.eventually, un] with y uy ey
    simpa only [dirDerivWithin_univ, div_eq_mul_inv, sq, mul_inv_rev, ← mul_assoc] using!
      CDR.dirDerivWithin_inv uy.cdr ey (a y)

theorem CoAt.inv (hu : CoAt P u x A) (hne : u x ≠ 0) (hl : A ≤ ‖u x‖) :
    CoAt P (fun x => (u x)⁻¹) x A⁻¹ :=
  coAt_iff_coLe.mpr fun _ => (hu.coLe _).inv hne hl

theorem CoAt.div (hu : CoAt P u x A) (hv : CoAt P v x B) (hne : v x ≠ 0)
    (hl : B ≤ ‖v x‖) :
    CoAt P (fun x => u x / v x) x (A/B) := by
  simpa only [div_eq_mul_inv] using hu.mul (hv.inv hne hl)

end Scalar

section Pi
variable {ι : Type} [Fintype ι] {Z : ι → Type} {Z₀ : ι → ℕ → Type}
  [∀ i, Model (Z i) (Z₀ i)] [∀ i, NormedAddCommGroup (Z i)]
  [∀ i, NormedSpace 𝓡 (Z i)]

variable {p : X → ∀ i, Z i}

theorem CoLe.apply (hp : CoLe k P p x A) (i : ι) :
    CoLe k P (fun x => p x i) x A := by
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    refine coLe_step (hp.reg.apply i) ((norm_le_pi_norm _ _).trans hp.le) ?_
    rintro j rfl v hv
    apply (ih _ (Nat.lt_succ_self _) (hp.cv hv)).congr
    filter_upwards [hp.reg.eventually] with y hy
    simpa only [dirDerivWithin_univ] using! CDR.dirDerivWithin_apply hy.cdr i (v y)

theorem CoLe.pi (ha : 0 ≤ A) (hp : ∀ i, CoLe k P (fun x => p x i) x A) :
    CoLe k P (fun x i => p x i) x A := by
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    have hr : RegularAt p x := RegularAt.pi (fun i => (hp i).reg)
    refine coLe_step hr ((pi_norm_le_iff_of_nonneg ha).mpr (fun i => (hp i).le)) ?_
    rintro j rfl v hv
    apply ih _ (Nat.lt_succ_self _)
    intro i
    apply ((hp i).cv hv).congr
    filter_upwards [hr.eventually] with y hy
    simpa only [dirDerivWithin_univ] using! (CDR.dirDerivWithin_apply hy.cdr i (v y)).symm

theorem CoAt.apply (hp : CoAt P p x A) (i : ι) :
    CoAt P (fun x => p x i) x A :=
  coAt_iff_coLe.mpr fun _ => (hp.coLe _).apply i

theorem CoAt.pi (ha : 0 ≤ A) (hp : ∀ i, CoAt P (fun x => p x i) x A) :
    CoAt P p x A :=
  coAt_iff_coLe.mpr fun _ => CoLe.pi ha (fun i => (hp i).coLe _)

end Pi

/-! ## Transport between alphabets -/

section Compose

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- Germ linear combinations with unit conormal coefficients. -/
inductive CoSpan (P : Set (X → X)) (x : X) (S : Set (X → Y)) : (X → Y) → Prop where
  | of_mem {b} : b ∈ S → CoSpan P x S b
  | zero : CoSpan P x S (fun _ => 0)
  | add {b c} : CoSpan P x S b → CoSpan P x S c → CoSpan P x S (fun x => b x + c x)
  | smul {a b} : CoAt P a x 1 → CoSpan P x S b → CoSpan P x S (fun x => (a x : 𝓡) • b x)
  | congr {b c} : CoSpan P x S b → c =ᶠ[𝓝 x] b → CoSpan P x S c

/-- Germ map carrying one alphabet into the conormal span of another. -/
structure CoMap (P : Set (X → X)) (Q : Set (Y → Y)) (f : X → Y) (x : X) : Prop where
  reg : RegularAt f x
  map : ∀ v ∈ P, CoSpan P x ((fun w => w ∘ f) '' Q) (cv v f)

variable {Q : Set (Y → Y)} {h : Y → Z}

omit [Model Y Y₀] in
theorem CoSpan.sum {ι : Type*} {s : Finset ι} {F : ι → X → Y} {S}
    (h : ∀ i ∈ s, CoSpan P x S (F i)) :
    CoSpan P x S (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

omit [Model Y Y₀] in
private theorem CoSpan.estimate [ModelVectorSpace Z Z₀] {S} {b : X → Y} (hb : CoSpan P x S b)
    (ha : 0 ≤ A) {L : X → Y →L[𝓡] Z} (h : ∀ w ∈ S, CoLe k P (fun z => L z (w z)) x A) :
    CoLe k P (fun z => L z (b z)) x A := by
  induction hb with
  | of_mem hw => exact h _ hw
  | zero =>
    simp only [map_zero]
    exact (CoAt.zero.mono ha).coLe _
  | add _ _ i j =>
    simp only [map_add]
    exact i.add_same j
  | smul ha _ i =>
    simp only [map_smul]
    simpa only [one_mul] using (ha.coLe _).smul i
  | congr _ e i => exact i.congr (e.mono fun _ => congrArg _)

private theorem cv_comp (hf : RegularAt f x) (hh : RegularAt h (f x)) (v : X → X) :
    cv v (fun z => h (f z)) =ᶠ[𝓝 x] fun z => fderiv 𝓡 h (f z) (cv v f z) := by
  have ht := hf.diff.continuousAt.eventually hh.eventually
  filter_upwards [ht, hf.eventually] with z hz hfz
  simpa only [dirDerivWithin_univ] using! CDR.dirDerivWithin_after hz.cdr hfz.cdr (v z)

/-- Change alphabet when each new letter is expressed in terms of old
ones with unit-bounded conormal coefficients in the **old** alphabet
(compare `change`, which asks for control in the **new** alphabet). -/
theorem CoAt.carried [ModelVectorSpace Y Y₀] (hf : CoAt P f x A) {P' : Set (X → X)}
    (h : ∀ v ∈ P', CoSpan P x P v) : CoAt P' f x A := by
  apply coAt_iff_coLe.mpr
  intro n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    refine coLe_step hf.reg hf.le ?_
    rintro i rfl v hv
    refine ih i (Nat.lt_succ_self _) (coAt_iff_coLe.mpr fun _ => ?_)
    exact (h _ hv).estimate (L := fderiv 𝓡 f) hf.nonneg (fun _ hw => (hf.cv hw).coLe _)

/-- A scalar with unit estimate relative to A lives in the span of
constants of size ≤ A. -/
theorem CoAt.scalar_span {q : X → 𝓡} (hf : CoAt P q x A) (ha : 0 < A) :
    CoSpan P x ((fun r _ => r) '' {v | ‖v‖ ≤ A}) q := by
  obtain ⟨r, nr⟩ := exists_norm_col_eq ha
  have nz : r ≠ 0 := norm_pos_iff.mp (nr.symm ▸ ha)
  have hc : CoAt P (fun y => r⁻¹ * q y) x 1 :=
    ((coAt_const (y := r⁻¹) le_rfl).mul hf).mono (by rw [norm_inv, nr, inv_mul_cancel₀ ha.ne'])
  refine (CoSpan.smul (b := fun _ => r) hc (.of_mem ?_)).congr ?_
  · exact ⟨r, nr.le, rfl⟩
  filter_upwards with y
  rw [smul_eq_mul, mul_right_comm, inv_mul_cancel₀ nz, one_mul]

theorem CoLe.comp [ModelVectorSpace Z Z₀] (hh : CoLe k Q h (f x) A) (hf : CoMap P Q f x) :
    CoLe k P (fun x => h (f x)) x A := by
  induction k using Nat.strong_induction_on generalizing h with
  | h k ih =>
    refine coLe_step (hh.reg.comp hf.reg) hh.le ?_
    rintro j rfl v hv
    refine CoLe.congr ?_ (cv_comp hf.reg hh.reg v)
    refine (hf.map v hv).estimate (L := fun z => fderiv 𝓡 h (f z)) hh.nonneg ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ih _ (Nat.lt_succ_self _) (hh.cv hw)

theorem CoAt.comp [ModelVectorSpace Z Z₀] (hh : CoAt Q h (f x) A) (hf : CoMap P Q f x) :
    CoAt P (fun x => h (f x)) x A :=
  coAt_iff_coLe.mpr fun _ => (hh.coLe _).comp hf

theorem CoAt.change [ModelVectorSpace Y Y₀] (hf : CoAt P f x A) {P' : Set (X → X)}
    (h : ∀ v ∈ P', CoSpan P' x P v) : CoAt P' f x A := by
  refine hf.comp (f := id) ⟨RegularAt.id, fun v hv => ?_⟩
  change CoSpan P' x ((fun w => w) '' P) _
  rw [image_id']
  apply (h v hv).congr
  filter_upwards with z
  simp [ConormalBounds.cv]

/-- Target letters lift through a submersion as combinations
of source letters, coefficients conormal in source alphabet. -/
structure CoSubmersion (P : Set (X → X)) (Q : Set (Y → Y)) (f : X → Y) (x : X) : Prop where
  reg : RegularAt f x
  split : ∃ g : Y → X, RegularAt g (f x) ∧ g (f x) = x ∧ f ∘ g =ᶠ[𝓝 (f x)] id
  span : ∀ w ∈ Q, CoSpan P x ((fun v => cv v f) '' P) (w ∘ f)

variable [ModelVectorSpace Z Z₀]

theorem CoLe.of_comp (hc : CoLe k P (fun z => h (f z)) x A)
    (hf : CoSubmersion P Q f x) :
    CoLe k Q h (f x) A := by
  induction k using Nat.strong_induction_on generalizing h with
  | h k ih =>
    have hr : RegularAt h (f x) := by
      obtain ⟨g, hg, he, eq⟩ := hf.split
      have hcg : RegularAt (h ∘ f) (g (f x)) := he.symm ▸ hc.reg
      exact (hcg.comp hg).congr (eq.mono fun _ h => congrArg _ h.symm)

    refine coLe_step hr hc.le ?_
    rintro j rfl w hw
    apply ih _ (Nat.lt_succ_self _)
    refine (hf.span w hw).estimate (L := fun z => fderiv 𝓡 h (f z)) hc.nonneg ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (hc.cv hv).congr (cv_comp hf.reg hr v).symm

theorem CoAt.of_comp (hc : CoAt P (fun z => h (f z)) x A)
    (hf : CoSubmersion P Q f x) :
    CoAt Q h (f x) A :=
  coAt_iff_coLe.mpr fun _ => (hc.coLe _).of_comp hf

/-! ## A finite expansion rule

Here we write out the finite sum expressing each transformed operator.
This can be useful for bootstrapping a slope estimate where the field
coefficients in the change of variables themselves only have conormal
estimates up to *lower* orders from previous steps.
-/

/-- Change from the source alphabet to the target alphabet, with coefficient
regularity and bounds through order `k`. -/
structure CoExpansion (k : ℕ) (P : Set (X → X)) (Q : Set (Y → Y))
    (f : X → Y) (x : X) : Prop where
  reg : RegularAt f x
  fields : ∀ v ∈ P, ∃ (ι : Type) (_ : Fintype ι) (c : ι → X → 𝓡)
      (w : ι → Y → Y),
    (∀ i, CoLe k P (c i) x 1) ∧ (∀ i, w i ∈ Q) ∧
    cv v f =ᶠ[𝓝 x] fun y => ∑ i, c i y • w i (f y)

theorem CoExpansion.push (hf : CoExpansion k P Q f x) {r} {g : Y → Z}
    (hg : CoLe r Q g (f x) A) (h : r ≤ k + 1) :
    CoLe r P (fun y => g (f y)) x A := by
  induction r using Nat.strong_induction_on generalizing g with
  | h r ih =>
    refine coLe_step (hg.reg.comp hf.reg) hg.le ?_
    rintro i rfl v hv
    have hik : i ≤ k := Nat.le_of_succ_le_succ h
    obtain ⟨ι, inst, c, w, hc, hw, he⟩ := hf.fields _ hv
    have hs : CoLe i P (fun y => ∑ j, c j y • cv (w j) g (f y)) x A := by
      refine CoLe.sum hg.nonneg fun j _ => ?_
      simpa only [one_mul] using ((hc j).of_le hik).smul
        (ih i (Nat.lt_succ_self _) (hg.cv (hw j)) (Nat.le_succ_of_le hik))
    refine hs.congr ((cv_comp hf.reg hg.reg v).trans ?_)
    filter_upwards [he] with y hey
    rw [hey]
    simp only [map_sum, map_smul, ConormalBounds.cv]

theorem CoLe.comp_expansion {g : Y → Z} (hg : CoLe (k+1) Q g (f x) A)
    (hf : CoExpansion k P Q f x) : CoLe (k+1) P (fun y => g (f y)) x A :=
  hf.push hg le_rfl

end Compose

/-! ## Constant fields and directional jets -/

section Jet

/-- Constant vector fields. -/
def constFields (S : Set X) : Set (X → X) := (fun v _ => v) '' S

omit [Model X X₀] [Model Y Y₀] in
theorem cvs_const (vs : List X) (f : X → Y) :
    cvs (vs.map (fun v _ => v)) f = cds univ vs f := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, cvs_cons, ih]
    ext x
    rw [cds, dirDerivWithin, fderivWithin_univ]
    rfl

theorem CoAt.cjet {S} (hf : CoAt (constFields S) f x A) : JetBound S f x A where
  reg := hf.reg
  bound vs hs := by
    rw [← cvs_const]
    refine (hf.word ?_).le
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ⟨v, hs v hv, rfl⟩

theorem CJet.coAt {S} (hf : JetBound S f x A) : CoAt (constFields S) f x A where
  jets ws hs := by
    have he : ∃ vs : List X, (∀ v ∈ vs, v ∈ S) ∧ vs.map (fun v _ => v) = ws := by
      induction ws with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons w ws ih =>
        rw [List.forall_mem_cons] at hs
        obtain ⟨vs, ht, rfl⟩ := ih hs.2
        obtain ⟨v, hv, rfl⟩ := hs.1
        exact ⟨v :: vs, List.forall_mem_cons.mpr ⟨hv, ht⟩, rfl⟩
    obtain ⟨vs, ht, rfl⟩ := he
    rw [cvs_const]
    exact ⟨hf.reg.cds vs, hf.bound vs ht⟩

end Jet

end ConormalBounds

end

end OAI.Analysis.AsymptoticField
