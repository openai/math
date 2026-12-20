module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Shapes
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-!
# Arrows on stacks of frames
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet

variable {C : Sheet} {S : Shell C} {d : Chart S ℝ} {A B : S.F}

section Sum
variable {ι : Type*} {s : Finset ι} {f : ι → C.Arr}
    (hd : d.Law) (a : S.Ok A) (b : S.Ok B)
include hd a b

theorem Law.rational_sum (h : ∀ i ∈ s, d.Rational A B (f i)) :
    d.Rational A B ((S.η A).sum (S.η B) s f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Ob.sum_empty]
    exact (hd.integral_zero a b).toRational
  | @insert i s hi ih =>
    have h0 := h i (Finset.mem_insert_self ..)
    rw [Ob.sum_insert hi h0.on]
    exact h0.add hd (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Law.pole_sum (h : ∀ i ∈ s, d.Rational A B (f i)) :
    d.pole A B ((S.η A).sum (S.η B) s f) ≤ ∑ i ∈ s, d.pole A B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Ob.sum_empty, (hd.integral_zero a b).pole_eq, Finset.sum_empty]
  | @insert i s hi ih =>
    have h0 := h i (Finset.mem_insert_self ..)
    have h1 : ∀ j ∈ s, d.Rational A B (f j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Ob.sum_insert hi h0.on, Finset.sum_insert hi]
    exact (h0.pole_add hd (hd.rational_sum a b h1)).trans (add_le_add le_rfl (ih h1))

theorem Law.integral_sum (h : ∀ i ∈ s, d.Integral A B (f i)) :
    d.Integral A B ((S.η A).sum (S.η B) s f) := by
  have h' := fun i hi => (h i hi).toRational
  apply (hd.rational_sum a b h').integral_of_nonpos hd
  exact (hd.pole_sum a b h').trans (Finset.sum_eq_zero (fun i hi => (h i hi).pole_eq)).le

theorem Law.rational_sumAll [Finite ι] (h : ∀ i, d.Rational A B (f i)) :
    d.Rational A B ((S.η A).sumAll (S.η B) f) :=
  hd.rational_sum a b (fun i _ => h i)

theorem Law.pole_sumAll [Fintype ι] (h : ∀ i, d.Rational A B (f i)) :
    d.pole A B ((S.η A).sumAll (S.η B) f) ≤ ∑ i, d.pole A B (f i) := by
  unfold Ob.sumAll
  rw [Subsingleton.elim (Fintype.ofFinite ι) inferInstance]
  exact hd.pole_sum a b (fun i _ => h i)

theorem Law.integral_sumAll [Finite ι] (h : ∀ i, d.Integral A B (f i)) :
    d.Integral A B ((S.η A).sumAll (S.η B) f) :=
  hd.integral_sum a b (fun i _ => h i)

end Sum

namespace Stable
variable {ι κ : Type*} [Finite ι] [Finite κ]
    {s : C.Stack ι} {t : C.Stack κ}
    {a : ι → S.F} {b : κ → S.F}
    (hs : d.Stable s a A) (hd : d.Law) (ht : d.Stable t b B)
include hs

theorem ok_part (i : ι) : S.Ok (a i) := (hs.inc i).ok_src

theorem part (i : ι) : s.part i = S.η (a i) := by simpa using (hs.inc i).on.src

theorem reindex (e : κ ≃ ι) : d.Stable (s.reindex e) (fun i => a (e i)) A where
  ok := hs.ok
  total := hs.total
  inc i := hs.inc (e i)
  pr i := hs.pr (e i)

include hd

theorem tight_inc (i : ι) : d.Tight (a i) A (s.inc i) :=
  (hs.inc i).tight_section hd (hs.pr i) (by rw [s.pr_inc, hs.part])

theorem tight_pr (i : ι) : d.Tight A (a i) (s.pr i) :=
  (hs.pr i).tight_retraction hd (hs.inc i) (by rw [s.pr_inc, hs.part])

theorem rational_lift (hB : S.Ok B) {f : ι → C.Arr}
    (hf : ∀ i, d.Rational B (a i) (f i)) : d.Rational B A (s.lift (S.η B) f) := by
  rw [Stack.lift, hs.total]
  exact hd.rational_sumAll hB hs.ok fun i => (hs.inc i).toRational.comp hd (hf i)

theorem rational_desc (hB : S.Ok B) {f : ι → C.Arr}
    (hf : ∀ i, d.Rational (a i) B (f i)) : d.Rational A B (s.desc (S.η B) f) := by
  rw [Stack.desc, hs.total]
  exact hd.rational_sumAll hs.ok hB fun i => (hf i).comp hd (hs.pr i).toRational

theorem rational_iff_pr (hB : S.Ok B) {f : C.Arr} (hf : f :ₒ S.η B ⟶ S.η A) :
    d.Rational B A f ↔ ∀ i, d.Rational B (a i) (s.pr i ⊚ f) :=
  ⟨fun h i => (hs.pr i).toRational.comp hd h, fun h =>
    s.lift_pr_comp (hs.total ▸ hf) ▸ hs.rational_lift hd hB h⟩

theorem rational_iff_inc (hB : S.Ok B) {f : C.Arr} (hf : f :ₒ S.η A ⟶ S.η B) :
    d.Rational A B f ↔ ∀ i, d.Rational (a i) B (f ⊚ s.inc i) :=
  ⟨fun h i => h.comp hd (hs.inc i).toRational, fun h =>
    s.desc_comp_inc (hs.total ▸ hf) ▸ hs.rational_desc hd hB h⟩

theorem integral_lift (hB : S.Ok B) {f : ι → C.Arr}
    (hf : ∀ i, d.Integral B (a i) (f i)) : d.Integral B A (s.lift (S.η B) f) := by
  rw [Stack.lift, hs.total]
  exact hd.integral_sumAll hB hs.ok fun i => (hs.inc i).comp hd (hf i)

theorem integral_desc (hB : S.Ok B) {f : ι → C.Arr}
    (hf : ∀ i, d.Integral (a i) B (f i)) : d.Integral A B (s.desc (S.η B) f) := by
  rw [Stack.desc, hs.total]
  exact hd.integral_sumAll hs.ok hB fun i => (hf i).comp hd (hs.pr i)

theorem integral_iff_pr (hB : S.Ok B) {f : C.Arr} (hf : f :ₒ S.η B ⟶ S.η A) :
    d.Integral B A f ↔ ∀ i, d.Integral B (a i) (s.pr i ⊚ f) :=
  ⟨fun h i => (hs.pr i).comp hd h, fun h =>
    s.lift_pr_comp (hs.total ▸ hf) ▸ hs.integral_lift hd hB h⟩

theorem integral_iff_inc (hB : S.Ok B) {f : C.Arr} (hf : f :ₒ S.η A ⟶ S.η B) :
    d.Integral A B f ↔ ∀ i, d.Integral (a i) B (f ⊚ s.inc i) :=
  ⟨fun h i => h.comp hd (hs.inc i), fun h =>
    s.desc_comp_inc (hs.total ▸ hf) ▸ hs.integral_desc hd hB h⟩

section
include ht

theorem rational_mat {f : κ → ι → C.Arr}
    (hf : ∀ j i, d.Rational (a i) (b j) (f j i)) : d.Rational A B (s.mat t f) := by
  rw [Stack.mat_eq_lift, hs.total]
  apply ht.rational_lift hd hs.ok
  intro j
  rw [ht.part]
  exact hs.rational_desc hd (ht.ok_part j) (hf j)

theorem rational_iff_entries {f : C.Arr} (hf : f :ₒ S.η A ⟶ S.η B) :
    d.Rational A B f ↔ ∀ j i, d.Rational (a i) (b j) (t.pr j ⊚ f ⊚ s.inc i) := by
  rw [hs.rational_iff_inc hd ht.ok hf, forall_comm (α := κ)]
  exact forall_congr' fun i => ht.rational_iff_pr hd (hs.ok_part i) (hf.comp (hs.inc i).on)

theorem integral_mat {f : κ → ι → C.Arr}
    (hf : ∀ j i, d.Integral (a i) (b j) (f j i)) : d.Integral A B (s.mat t f) := by
  rw [Stack.mat_eq_lift, hs.total]
  apply ht.integral_lift hd hs.ok
  intro j
  rw [ht.part]
  exact hs.integral_desc hd (ht.ok_part j) (hf j)

theorem integral_iff_entries {f : C.Arr} (hf : f :ₒ S.η A ⟶ S.η B) :
    d.Integral A B f ↔ ∀ j i, d.Integral (a i) (b j) (t.pr j ⊚ f ⊚ s.inc i) := by
  rw [hs.integral_iff_inc hd ht.ok hf, forall_comm (α := κ)]
  exact forall_congr' fun i => ht.integral_iff_pr hd (hs.ok_part i) (hf.comp (hs.inc i).on)

end

section
variable {t : C.Stack ι} {b : ι → S.F}

theorem rational_diag (ht' : d.Stable t b B) {f : ι → C.Arr}
    (hf : ∀ i, d.Rational (a i) (b i) (f i)) : d.Rational A B (s.diag t f) := by
  rw [Stack.diag_eq_lift, hs.total]
  exact ht'.rational_lift hd hs.ok fun i => (hf i).comp hd (hs.pr i).toRational

theorem integral_diag (ht' : d.Stable t b B) {f : ι → C.Arr}
    (hf : ∀ i, d.Integral (a i) (b i) (f i)) : d.Integral A B (s.diag t f) := by
  rw [Stack.diag_eq_lift, hs.total]
  exact ht'.integral_lift hd hs.ok fun i => (hf i).comp hd (hs.pr i)

theorem isom_diag (ht' : d.Stable t b B) {f : ι → C.Arr}
    (hf : ∀ i, d.Isom (a i) (b i) (f i)) : d.Isom A B (s.diag t f) := by
  apply (hs.integral_diag hd ht' (fun i => (hf i).toIntegral)).isom hd
  · exact (s.iso_diag_iff t (fun i => by rw [hs.part, ht'.part]; exact (hf i).on)).mpr
      (fun i => (hf i).iso)
  · apply (ht'.integral_diag hd hs (fun i => ((hf i).inv hd).toIntegral)).d_le hd
    exact (t.iso_diag_iff s (fun i => by rw [ht'.part, hs.part]; exact ((hf i).inv hd).on)).mpr
      (fun i => ((hf i).inv hd).iso)

theorem isom_compare (ht' : d.Stable t a B) :
    d.Isom A B (s.compare t) := by
  unfold Stack.compare
  exact hs.isom_diag hd ht' (fun i => by rw [hs.part]; exact hd.isom_id (hs.ok_part i))

end
end Stable
end OAI.NumberTheory.BSD.RADCOM.Chart
