module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# CRT for a guarded contact slot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Studio DC

variable {R : Type} [Ring R]
  {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {V : Type} [Fintype V]

/-- A finite cover by pairwise complementary cuts whose sum clears the slot. -/
structure Prism (F : Fabric R D) (J : Set D) (c : V → D) : Prop where
  nn (v) : 0 ≤ c v
  waive {v w} : v ≠ w → F.Waive (insert (c v) J) (c w)
  guard : F.Guard J (∑ v, c v)

namespace Prism
variable {F : Fabric R D} {J : Set D} {c : V → D} (h : Prism F J c)
include h

private lemma through (s : Finset V) {d e : D} (x : F.slot J d)
    (zero : ∀ v ∈ s, (F.cut J (c v) d).f x = 0)
    (le : d ≤ e) (guard : F.Guard J (e-d + ∑ v ∈ s, c v)) :
    (F.up J le).f x = 0 := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => exact guard.zero le (by simp) x
  | @insert v s hv ih =>
    have lt : d - c v ≤ d := sub_le_self _ (h.nn _)
    obtain ⟨y,rfl⟩ := (F.exact_cut J (h.nn v) d x).mp (zero v (Finset.mem_insert_self ..))
    rw [F.up_up]
    refine ih y ?_ _ ?_
    · intro w hw
      apply ((h.waive (v:=w) (show w ≠ v by rintro rfl; contradiction)).bij_of lt (by simp)).1
      rw [map_zero]
      exact (F.res_up _ lt y).symm.trans (zero w (Finset.mem_insert_of_mem hw))
    · rwa [Finset.sum_insert hv, ← add_assoc, show e-d+c v = e-(d-c v) by simpa [sub_eq_add_neg,add_assoc] using add_comm (-d) (c v)] at guard

lemma inj {d} {x y : F.slot J d} (eq : ∀ v, (F.cut J (c v) d).f x = (F.cut J (c v) d).f y) :
    x = y := by
  rw [← sub_eq_zero, ← F.up_self J d (x-y)]
  exact h.through Finset.univ (x - y) (fun _ _ => by rw [map_sub,eq,sub_self]) le_rfl
    (by simpa using h.guard)

private lemma tint (v : V) {d} (y : F.slot (insert (c v) J) d) (s : Finset V) (hv : v ∉ s) :
    ∃ x, (F.cut J (c v) d).f x = y ∧ ∀ w ∈ s, (F.cut J (c w) d).f x = 0 := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => simpa using F.cut_surj J (c v) d y
  | @insert w s _ ih =>
    simp only [Finset.mem_insert, not_or] at hv
    have lt : d - c w ≤ d := sub_le_self _ (h.nn _)
    obtain ⟨z,rfl⟩ := ((h.waive hv.1).bij_of lt (by simp)).2 y
    obtain ⟨x,rfl,p⟩ := ih z hv.2
    refine ⟨(F.up J lt).f x,F.res_up ..,fun a ma => ?_⟩
    rcases Finset.mem_insert.mp ma with rfl|m
    · exact (F.exact_cut J (h.nn _) d).apply_apply_eq_zero _
    unfold Fabric.cut at *
    rw [F.res_up,p a m,map_zero]

lemma epi (d : D) (y : ∀ v, F.slot (insert (c v) J) d) :
    ∃ x, ∀ v, (F.cut J (c v) d).f x = y v := by
  classical
  choose z hz off using fun v => h.tint v (y v) (Finset.univ.erase v) (by simp)
  refine ⟨∑ v, z v,fun v => ?_⟩
  rw [map_sum, Finset.sum_eq_single v, hz]
  · intro w _ ne; exact off _ _ (by simp [ne.symm])
  · simp

lemma zero_H {d i} (x : (F.slot J d).H i)
    (g : ∀ v, (F.cut J (c v) d).H i x = 0) : x = 0 := by
  obtain ⟨y,p,r,rfl⟩ := DC.exists_cls _ x
  let f v := F.cut J (c v) d
  have b (v) : ∃ z, DC.d _ z = (f v).f y := by
    have eq := g v
    rw [Hom.H_cls _ _ r] at eq
    exact (DC.cls_eq_zero _ (i:=i) (by rw [Hom.p_f,p]) ((f v).cycle r)).mp eq
  choose z hz using b
  obtain ⟨w,e⟩ := h.epi d z
  exact (DC.cls_eq_zero _ p r).mpr ⟨w,h.inj fun v => by rw [← Hom.d_f,e,hz]⟩

lemma epi_H (d i) (y : ∀ v, (F.slot (insert (c v) J) d).H i) :
    ∃ x, ∀ v, (F.cut J (c v) d).H i x = y v := by
  choose z _p r e using fun v => DC.exists_cls _ (y v)
  obtain ⟨w,g⟩ := h.epi d z
  have cyc : DC.d _ w = 0 :=
    h.inj fun _ => by rw [← Hom.d_f,g,r,map_zero]
  exact ⟨DC.cls _ _ w, fun _ => by rw [Hom.H_cls _ _ cyc, g, e]⟩

end Prism

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
