module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Frame

/-!
# Smooth forms

Here: global smooth forms, support, and Euclidean formulas.

The subalgebra `M.smoothForms` consists of the forms a satisfying
`M.Good a x` at every x.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Tint
variable {A : Type} [Ring A] [Algebra ℂ A] (t : Tint A) (S : Subalgebra ℂ A)
  (h : ∀ i a, a ∈ S → t.part i a ∈ S)

/-- Restriction of grading. -/
def subalgebra (h : ∀ i a, a ∈ S → t.part i a ∈ S) : Tint S where
  part i :=
    { toFun a := ⟨t.part i a, h _ _ a.2⟩
      map_add' _ _ := Subtype.ext (map_add _ _ _)
      map_smul' _ _ := Subtype.ext (map_smul _ _ _) }
  part_part i j a := by split <;> exact Subtype.ext ((t.part_part i j a).trans (by simp [*]))
  fin a := by
    obtain ⟨s,e⟩ := t.fin a
    refine ⟨s, (show Function.Injective S.val from Subtype.val_injective) ?_⟩
    rw [map_sum]; exact e
  nonneg hi a := Subtype.ext (t.nonneg hi a)
  unit_grade := Subtype.ext t.unit_grade
  mul_grade ha hb := Subtype.ext (t.mul_grade (congrArg Subtype.val ha) (congrArg Subtype.val hb))

lemma subalgebra_part (i a) : ((t.subalgebra S h).part i a : A) = t.part i a := rfl

lemma subalgebra_deg (i a) : (t.subalgebra S h).Deg i a ↔ t.Deg i a :=
  ⟨fun k => congrArg Subtype.val k.eq, fun k => Subtype.ext k.eq⟩

lemma subalgebra_high (i a) : (t.subalgebra S h).High i a ↔ t.High i a :=
  ⟨fun k _ e => congrArg Subtype.val (k _ e), fun k _ e => Subtype.ext (k _ e)⟩

end BSD.Plate.Tint

namespace BSD.Plate.Stage

open Filter Set Function TopologicalSpace Module
open scoped Topology ContDiff ComplexConjugate

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {M : Stage X} {N : Stage Y} {P : Stage Z}
variable {x : X} {y : Y} {f : X → Y} {g : Y → X}
variable {i : ℤ} {u v : X → ℂ} {a b : M.Form} {da db : Blade (M.Tx x)}

variable (M)

/-- Algebra of global smooth forms. -/
def smoothForms : Subalgebra ℂ M.Form where
  carrier := {a | ∀ x, M.Good a x}
  add_mem' h k x := (h x).add (k x)
  mul_mem' h k x := (h x).mul (k x)
  algebraMap_mem' z x := (M.goodSubalgebra x).algebraMap_mem z

lemma mem_smoothForms {a} : a ∈ M.smoothForms ↔ ∀ x, M.Good a x := .rfl

lemma smoothForms_good (a : M.smoothForms) (x) : M.Good a x := a.2 x

def smoothTotal : Tint M.smoothForms :=
  M.total.subalgebra _ (fun i _ h x => (h x).part i)

def smoothD : M.smoothForms →ₗ[ℂ] M.smoothForms :=
  M.d.restrict (p := M.smoothForms.toSubmodule) (q := M.smoothForms.toSubmodule)
    (fun _ h x => (h x).d)

def smoothOdd : M.smoothForms →ₐ[ℂ] M.smoothForms :=
  (M.odd.comp M.smoothForms.val).codRestrict _ fun a x => (a.2 x).odd

def smoothBar : M.smoothForms →ₐ[ℝ] M.smoothForms :=
  (M.bar.comp (M.smoothForms.restrictScalars ℝ).val).codRestrict
    (M.smoothForms.restrictScalars ℝ) (fun a x => (M.smoothForms_good a x).bar)

variable (N) in
def smoothPull (hf : M.Smooth N f) : N.smoothForms →ₐ[ℂ] M.smoothForms :=
  ((M.pull N f).comp N.smoothForms.val).codRestrict _ fun a x =>
    (N.smoothForms_good a _).pull (hf x)

lemma smoothTotal_val (i a) : (M.smoothTotal.part i a).val = M.part i a := rfl
lemma smoothTotal_deg {a} : M.smoothTotal.Deg i a ↔ M.Deg i a := Tint.subalgebra_deg ..
lemma smoothD_val (a) : (M.smoothD a).val = M.d a := rfl
lemma smoothOdd_val (a) : (M.smoothOdd a).val = M.odd a := rfl
lemma smoothBar_val (a) : (M.smoothBar a).val = M.bar a := rfl
variable (N) in
lemma smoothPull_val (hf : M.Smooth N f) (a) :
    (M.smoothPull N hf a).val = M.pull N f a := rfl

lemma smoothD_part (i a) :
    M.smoothD (M.smoothTotal.part i a) = M.smoothTotal.part (i+1) (M.smoothD a) :=
  Subtype.ext (M.d_part ..)

lemma smoothD_sq (a) : M.smoothD (M.smoothD a) = 0 :=
  Subtype.ext (M.d_d (M.smoothForms_good a))

lemma smoothD_mul (a b) : M.smoothD (a*b) = M.smoothD a * b + M.smoothOdd a * M.smoothD b :=
  Subtype.ext (M.d_mul (M.smoothForms_good a) (M.smoothForms_good b))

lemma smoothD_odd (a) : M.smoothD (M.smoothOdd a) = -M.smoothOdd (M.smoothD a) :=
  Subtype.ext (M.d_odd _)

lemma smoothD_bar (a) : M.smoothD (M.smoothBar a) = M.smoothBar (M.smoothD a) :=
  Subtype.ext (M.d_bar _)

variable (N) in
lemma smoothD_pull (hf : M.Smooth N f) (a) :
    M.smoothD (M.smoothPull N hf a) = M.smoothPull N hf (N.smoothD a) :=
  Subtype.ext (M.d_pull hf fun _ => N.smoothForms_good a _)

lemma smoothOdd_sq (a) : M.smoothOdd (M.smoothOdd a) = a := Subtype.ext (M.odd_odd _)
lemma smoothBar_sq (a) : M.smoothBar (M.smoothBar a) = a := Subtype.ext (M.bar_bar _)
lemma smoothBar_smul (z : ℂ) (a) : M.smoothBar (z • a) = conj z • M.smoothBar a :=
  Subtype.ext (M.bar_smul ..)

lemma smoothOdd_of_deg {a} (h : M.smoothTotal.Deg i a) : M.smoothOdd a = (-1:ℂ)^i • a :=
  Subtype.ext (M.odd_of_deg (M.smoothTotal_deg.mp h))

/-! ## Support -/

/-- Closed support. -/
def supp (a : M.Form) : Set X := closure {x | a x ≠ 0}

lemma isClosed_supp (a) : IsClosed (M.supp a) := isClosed_closure

lemma notMem_supp {a} : x ∉ M.supp a ↔ M.Agree x a 0 := by
  simp [supp,mem_closure_iff_frequently,Agree]

lemma eq_zero_of_notMem_supp {a} (hx : x ∉ M.supp a) : a x = 0 :=
  (M.notMem_supp.mp hx).eq

lemma supp_subset {a} {s : Set X} (hs : IsClosed s) (h : ∀ x ∉ s, a x = 0) :
    M.supp a ⊆ s :=
  closure_minimal (fun x hx => by_contra fun k => hx (h x k)) hs

lemma good_of_supp {a} (h : x ∈ M.supp a → M.Good a x) : M.Good a x := by
  by_cases k : x ∈ M.supp a
  · exact h k
  · exact M.good_zero.congr (M.notMem_supp.mp k).symm

lemma supp_zero : M.supp 0 = ∅ := by simp [supp]

lemma supp_neg (a) : M.supp (-a) = M.supp a := by simp [supp]

lemma supp_add (a b) : M.supp (a+b) ⊆ M.supp a ∪ M.supp b := by
  apply M.supp_subset ((M.isClosed_supp _).union (M.isClosed_supp _))
  intro x hx
  obtain ⟨ha,hb⟩ := not_or.mp hx
  rw [Pi.add_apply,M.eq_zero_of_notMem_supp ha,M.eq_zero_of_notMem_supp hb,add_zero]

lemma supp_sub (a b) : M.supp (a-b) ⊆ M.supp a ∪ M.supp b := by
  simpa [sub_eq_add_neg,supp_neg] using M.supp_add a (-b)

lemma supp_mono {a b} (h : ∀ x, b x = 0 → a x = 0) : M.supp a ⊆ M.supp b :=
  closure_mono fun x => mt (h x)

lemma supp_mono_local {a b} (h : ∀ x, M.Agree x b 0 → a x = 0) : M.supp a ⊆ M.supp b :=
  M.supp_subset (M.isClosed_supp b) (fun x hx => h x (M.notMem_supp.mp hx))

lemma supp_smul (z : ℂ) (a) : M.supp (z • a) ⊆ M.supp a := M.supp_mono (by simp +contextual)

lemma supp_mul_left (a b) : M.supp (a*b) ⊆ M.supp a := M.supp_mono (by simp +contextual)
lemma supp_mul_right (a b) : M.supp (a*b) ⊆ M.supp b := M.supp_mono (by simp +contextual)
lemma supp_mul (a b) : M.supp (a*b) ⊆ M.supp a ∩ M.supp b :=
  subset_inter (M.supp_mul_left ..) (M.supp_mul_right ..)

lemma supp_part (i a) : M.supp (M.part i a) ⊆ M.supp a :=
  M.supp_mono fun x hx => by rw [part_apply,hx,map_zero]

lemma supp_bar (a) : M.supp (M.bar a) = M.supp a := by
  have h a : M.supp (M.bar a) ⊆ M.supp a := M.supp_mono fun x k => by rw [bar_apply,k,map_zero]
  exact (h a).antisymm (by simpa [bar_bar] using h (M.bar a))

lemma supp_odd (a) : M.supp (M.odd a) = M.supp a := by
  have h a : M.supp (M.odd a) ⊆ M.supp a := M.supp_mono fun x k => by rw [odd_apply,k,map_zero]
  exact (h a).antisymm (by simpa [odd_odd] using h (M.odd a))

lemma supp_fn (u) : M.supp (M.fn u) = tsupport u := by
  rw [supp,tsupport]; congr 1
  ext x
  simp [fn_apply]

lemma supp_smul_fn (u : X → ℂ) (a) : M.supp (u • a) ⊆ tsupport u ∩ M.supp a := by
  rw [← M.supp_fn, ← M.fn_mul]; exact M.supp_mul ..

lemma supp_d (a) : M.supp (M.d a) ⊆ M.supp a :=
  M.supp_mono_local fun x k => by rw [M.d_congr k,map_zero]; rfl

lemma supp_df (u) : M.supp (M.df u) ⊆ tsupport u := by
  rw [← M.supp_fn,← M.d_fn]; exact M.supp_d _

variable (N) in
lemma mem_supp_pull (hf : ContinuousAt f x) {c}
    (hx : x ∈ M.supp (M.pull N f c)) : f x ∈ N.supp c := by
  contrapose! hx
  rw [notMem_supp] at hx ⊢
  filter_upwards [hf.eventually hx] with y hy
  rw [pull_apply,hy,Pi.zero_apply,map_zero]; rfl

variable (N) in
lemma supp_pull (hf : Continuous f) (c) : M.supp (M.pull N f c) ⊆ f ⁻¹' N.supp c :=
  fun _ => M.mem_supp_pull N hf.continuousAt

variable {M} in
lemma LocalIso.mem_supp_pull (h : M.LocalIso N f g x) {c} :
    x ∈ M.supp (M.pull N f c) ↔ f x ∈ N.supp c := by
  rw [← not_iff_not,notMem_supp,notMem_supp,h.agree_iff,map_zero]

lemma supp_cut (U : Opens X) (a) :
    (M.cut U).supp (fun x => a x) = Subtype.val ⁻¹' M.supp a := by
  rw [← M.pull_cut]
  ext x
  exact (M.localIso_cut U x).choose_spec.mem_supp_pull

lemma supp_room {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a : E → Blade E) :
    (Room E).supp a = tsupport a := rfl

end BSD.Plate.Stage

/-! ## Euclidean formulas -/

namespace BSD.Plate.Stage

open Filter Set Function TopologicalSpace Module
open scoped Topology ContDiff ComplexConjugate

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {M : Stage X} {N : Stage Y} {P : Stage Z}
variable {x : X} {y : Y} {f : X → Y} {g : Y → X}
variable {i : ℤ} {u v : X → ℂ} {a b : M.Form} {da db : Blade (M.Tx x)}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]


variable {z : E} {α β : E → Blade E}
variable {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)

lemma Good.d_room (h : (Room E).Good α z) :
    (Room E).d α z =
      ∑ i, Blade.of (Blade.realDual b i) * fderiv ℝ α z (b i) :=
  (h.jet.room b).symm

lemma Good.d_room_dv (h : (Room E).Good α z) :
    (Room E).d α z =
      ∑ i, Blade.of (Blade.realDual b i) * (Room E).dv α z (b i) :=
  h.d_room b

lemma d_const (c : Blade E) : (Room E).d (fun _ => c) = 0 :=
  funext fun _ => (DJet.const _).eq

lemma df_linear (l : Cov E) : (Room E).df l = (fun _ => Blade.of l) := by
  rw [← rawDf_linear]
  exact funext fun z => (smooth_linear l z).agree_df.eq

lemma Good.cut_const (h : (Room E).Good α z) (v : E) :
    (Room E).Good (fun z => Blade.cut v (α z)) z :=
  good_room_iff.mpr (h.smooth.linear ((Blade.cut v).restrictScalars ℝ))

lemma SmoothAt.dv_complex_linear
    {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    {f : X → U} (hf : M.SmoothAt (Room U) f x) (L : U →ₗ[ℂ] V) (v) :
    M.dv (fun y => L (f y)) x v = L (M.dv f x v) :=
  DFunLike.congr_fun (hf.dv_linear (L.restrictScalars ℝ)) v

omit [FiniteDimensional ℝ E] in
lemma sum_realDual {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : E →ₗ[ℝ] V) (v : E) :
    ∑ i, Blade.realDual b i v • L (b i) = L v := by
  simp only [Blade.realDual_apply, Complex.coe_smul,← L.map_smul,← map_sum,b.sum_repr]

/-- Cartan formula for a constant vector. -/
lemma Good.cartan (h : (Room E).Good α z) (v : E) :
    Blade.cut v ((Room E).d α z) +
      (Room E).d (fun y => Blade.cut v (α y)) z = fderiv ℝ α z v := by
  let b := finBasis ℝ E
  rw [h.d_room_dv b, (h.cut_const v).d_room_dv b,map_sum,← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_))
    (sum_realDual b ((Room E).dv α z) v)
  rw [Blade.cut_of_mul,h.smooth.dv_complex_linear (Blade.cut v),sub_add_cancel]
  rfl

lemma Good.eval_d (h : (Room E).Good α z) {n : ℕ} (v : Fin (n+1) → E) :
    Blade.eval (List.ofFn v) ((Room E).d α z) =
    ∑ i, (-1:ℂ)^i.val *
      fderiv ℝ (fun y => Blade.eval (List.ofFn (v ∘ i.succAbove)) (α y)) z (v i) := by
  let b := finBasis ℝ E
  rw [h.d_room_dv b,map_sum]
  simp only [Blade.eval_of_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,← Finset.mul_sum,← h.smooth.dv_complex_linear]
  exact congrArg ((-1:ℂ)^i.val * ·) (sum_realDual b
    ((Room E).dv (fun y => Blade.eval (List.ofFn (v ∘ i.succAbove)) (α y)) z) (v i))

lemma Good.alt_d (h : (Room E).Good α z) {n : ℕ} (v : Fin (n+1) → E) :
    Blade.alt (n+1) ((Room E).d α z) v =
    ∑ i, (-1:ℂ)^i.val *
      fderiv ℝ (fun y => Blade.alt n (α y) (v ∘ i.succAbove)) z (v i) := by
  simp only [Blade.alt_apply]; exact h.eval_d v

lemma Good.fderiv_vec (h : (Room E).Good α z) (v : E) :
    (Room E).Good (fun y => fderiv ℝ α y v) z :=
  good_room_iff.mpr (smoothAt_clm_iff.mp h.smooth.fderiv v)

lemma Good.d_fderiv_vec (h : (Room E).Good α z) (v : E) :
    (Room E).d (fun y => fderiv ℝ α y v) z = fderiv ℝ ((Room E).d α) z v := by
  have e : (Room E).Agree z (fun y => fderiv ℝ α y v)
      ((fun y => Blade.cut v ((Room E).d α y)) + (Room E).d (fun y => Blade.cut v (α y))) :=
    h.eventually.mono fun _ k => (k.cartan v).symm
  rw [(Room E).d_congr e,map_add,Pi.add_apply,(h.cut_const v).d_d, add_zero]
  simpa only [h.d_d, map_zero, zero_add] using! h.d.cartan v

section Screen
variable {c : X → E} {p : E → X}

lemma LocalIso.screen_d (h : M.LocalIso (Room E) c p x) (ha : M.Good a x) :
    M.screen c p x (M.d a x) = (Room E).d ((Room E).pull M p a) (c x) := by
  have hax : M.Good a (p (c x)) := h.eq.symm ▸ ha
  rw [hax.d_pull h.smooth_inv,h.screen_eq]

end Screen
end BSD.Plate.Stage

end OAI.NumberTheory.BirchSwinnertonDyer
