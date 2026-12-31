module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Selector

/-!
# Ratios are finite and stable
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Room
open scoped Classical
variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} (C : Room k s) {t : Test k I}

lemma deal_eval {P x Q y} (h : C.Deal P x Q y) (z) :
    C.h (C.eval Q z) * C.h y ≤ C.h (C.eval P z) * C.h x := by
  rw [← C.h_t,← C.h_t]
  exact C.h_bill_le (by simpa using h.eval z)

lemma ratio_nn (t z) : 0 ≤ C.ratio t z :=
  div_nonneg (C.nn _) (C.nn _)

lemma deal_ratio {x y} (h : C.Deal t.Q x t.P y) (z) :
    C.ratio t z * C.h y ≤ C.h x := by
  rw [ratio, div_mul_eq_mul_div]
  rcases (C.nn (C.eval t.Q z)).eq_or_lt with e|e
  · rw [← e, div_zero]
    exact C.nn _
  · rw [div_le_iff₀ e,mul_comm (C.h x)]
    exact C.deal_eval h z

lemma ratio_bdd (ht : t.On s) : BddAbove (Set.range (C.ratio t)) := by
  obtain ⟨x,d⟩ := C.exists_deal ht
  refine ⟨C.h x, ?_⟩
  rintro _ ⟨z,rfl⟩
  simpa only [C.h_u,mul_one] using C.deal_ratio (t := t) d z

lemma ratio_le_profile (ht : t.On s) (z) : C.ratio t z ≤ C.profile t := by
  rw [profile,ite_eq_left ht]
  exact le_ciSup (C.ratio_bdd ht) z

lemma profile_nn (t) : 0 ≤ C.profile t := by
  by_cases ht : t.On s
  · exact (C.ratio_nn t 0).trans (C.ratio_le_profile ht 0)
  · simp [profile,ht]

lemma eval_le_profile (ht : t.On s) (z) :
    C.h (C.eval t.P z) ≤ C.profile t * C.h (C.eval t.Q z) := by
  rcases (C.nn (C.eval t.Q z)).eq_or_lt with e|e
  · obtain ⟨x,d⟩ := C.exists_deal ht
    simpa [← e] using C.deal_eval d z
  · exact (div_le_iff₀ e).mp (C.ratio_le_profile ht z)

lemma profile_le (ht : t.On s) {r} (h : ∀ z, C.ratio t z ≤ r) :
    C.profile t ≤ r := by
  rw [profile,ite_eq_left ht]
  exact ciSup_le h

lemma profile_le_of_eval (ht : t.On s) {r} (nn : 0 ≤ r)
    (h : ∀ z, C.h (C.eval t.P z) ≤ r * C.h (C.eval t.Q z)) :
    C.profile t ≤ r := by
  refine C.profile_le ht (fun z => ?_)
  rw [ratio]
  rcases (C.nn (C.eval t.Q z)).eq_or_lt with e|e
  · rw [← e, div_zero]; exact nn
  · exact (div_le_iff₀ e).mpr (h z)

lemma profile_mul_le (ht : t.On s) {a r} (nn : 0 ≤ a)
    (h : ∀ z, C.ratio t z * a ≤ r) : C.profile t * a ≤ r := by
  rcases nn.eq_or_lt with rfl|pos
  · simpa using h 0
  exact (le_div_iff₀ pos).mp (C.profile_le ht fun z => (le_div_iff₀ pos).mpr (h z))

lemma deal_profile (ht : t.On s) {x y} (h : C.Deal t.Q x t.P y) :
    C.profile t * C.h y ≤ C.h x :=
  C.profile_mul_le ht (C.nn _) (C.deal_ratio h)

lemma profile_zero_P (e : t.P = 0) : C.profile t = 0 := by
  simp [profile,ratio,e]

lemma profile_zero_Q (e : t.Q = 0) : C.profile t = 0 := by
  simp [profile,ratio,e]

lemma eval_entry_le {P : Pencil k I} (h : P.On s) (m) (z) :
    C.h (plug z (P m)) ≤ C.h (C.eval P z) := by
  by_cases e : m ∈ P.support
  · exact C.h_bill_le (C.bill_eval_entry h (h m e) z)
  rw [Finsupp.notMem_support_iff.mp e,map_zero,h_zero]
  exact C.nn _

lemma profile_pos (ht : t.On s) (ne : t.P ≠ 0) : 0 < C.profile t := by
  obtain ⟨m,j,h⟩ : ∃ m j, t.P m j ≠ 0 := by
    by_contra! e
    exact ne (Finsupp.ext fun m => Finsupp.ext (e m))
  let z (i) := if i = j then C.u else 0
  have e : plug z (t.P m) = t.P m j • C.u := by
    simp [plug,Finsupp.linearCombination_apply,Finsupp.sum,z,smul_ite,h]
  have le := (C.eval_entry_le ht.1 m z).trans (C.eval_le_profile ht z)
  rw [e,C.h_smul,C.h_u,mul_one] at le
  exact pos_of_mul_pos_left ((norm_pos_iff.mpr h).trans_le le) (C.nn _)

lemma plain_pos {x : Plain k I} (hx : x.On s) (ne : x ≠ 0) :
    0 < C.h (C.draw x) := by
  rw [← C.profile_plain hx]
  apply C.profile_pos hx.test
  intro e
  apply ne
  have hp := Plain.pencil_support x
  change x.pencil = 0 at e
  rw [e] at hp
  simpa using hp.symm

lemma profile_inverse {x : Plain k I} (hx : x.On s) (ne : x ≠ 0) :
    C.profile (Plain.spot.versus x ne) = (C.h (C.draw x))⁻¹ := by
  rw [C.profile_versus Plain.on_spot hx, Pre.draw_spot, C.h_u, one_div]

variable {C} {s' s'' : Set I} {D : Room k s'} {E : Room k s''}

lemma plain_eq_of_le {p : Set I} (l : p ⊆ s) (r : p ⊆ s')
    (le : ∀ t : Test k I, t.On p → C.profile t ≤ D.profile t)
    {x : Plain k I} (h : x.On p) : C.h (C.draw x) = D.h (D.draw x) := by
  by_cases e : x = 0
  · simp [e]
  have hx : x.On s := fun m hm => Set.Subset.trans (h m hm) l
  have hy : x.On s' := fun m hm => Set.Subset.trans (h m hm) r
  apply le_antisymm
  · rw [← C.profile_plain hx, ← D.profile_plain hy]
    exact le _ h.test
  · rw [← inv_le_inv₀ (C.plain_pos hx e) (D.plain_pos hy e),
      ← C.profile_inverse hx e, ← D.profile_inverse hy e]
    exact le _ (Plain.on_spot.versus h _)

lemma width_eq_of_le {p : Finset I} (l : (↑p : Set I) ⊆ s) (r : (↑p : Set I) ⊆ s')
    (le : ∀ t : Test k I, t.On p → C.profile t ≤ D.profile t) :
    C.width p = D.width p := by
  unfold width
  rw [← C.price_two, ← D.price_two,
    plain_eq_of_le l r le (Plain.on_two (Set.Subset.refl _))]

lemma Hom.eval_price (f : C.Hom D) {P : Pencil k I} (h : P.On s) (z) :
    D.h (D.eval P (fun j => f.map (z j))) = C.h (C.eval P z) :=
  (D.h_bill_eq (f.bill_map_eval h z)).symm.trans (f.preserves _)

omit [IsUltrametricDist k] in
private lemma pen_mono {P : Pencil k I} (h : P.On s) (le : s ⊆ s') : P.On s' :=
  fun m hm => Set.Subset.trans (h m hm) le

lemma Hom.pass (f : C.Hom D) : C.Pass D where
  incl := f.incl
  dominates t := by
    by_cases ht : t.On s
    · have ht' : t.On s' := ⟨pen_mono ht.1 f.incl, pen_mono ht.2 f.incl⟩
      refine C.profile_le ht fun z => ?_
      rw [ratio, ← f.eval_price ht.1, ← f.eval_price ht.2]
      exact D.ratio_le_profile ht' _
    · rw [profile, ite_eq_right ht]
      exact D.profile_nn _
  deals _ _ hp hq x y d :=
    ⟨_,_,f.preserves _,f.preserves _,f.deal hp hq d⟩

lemma Pass.refl (C : Room k s) : C.Pass C := (Hom.id C).pass

lemma Pass.trans (f : C.Pass D) (g : D.Pass E) : C.Pass E where
  incl := f.incl.trans g.incl
  dominates := f.dominates.trans g.dominates
  deals _ _ hp hq _ _ d := by
    obtain ⟨_,_,a,b,d⟩ := f.deals _ _ hp hq _ _ d
    obtain ⟨_,_,c,e,d⟩ := g.deals _ _ (pen_mono hp f.incl) (pen_mono hq f.incl) _ _ d
    exact ⟨_,_,c.trans a,e.trans b,d⟩

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
