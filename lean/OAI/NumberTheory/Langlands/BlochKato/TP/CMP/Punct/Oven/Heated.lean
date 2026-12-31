module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding

/-!
# Heating active axes

If there are no cross seams between spectators and the spectators
have positive width then warming shifts can make all axes hot.
Pay arbitrarily little on spectator axes; make up the amount on
the active axes using off-place pins.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : Paint K} {a b : ℝ}

private theorem tiny_budget (hv : F.Ready A d)
    (s : Finset Pair) (hs : ∀ r ∈ s, r.i ∈ A ∨ r.j ∈ A) :
    ∃ σ : Bills ℝ, (∀ r ∉ s, σ r = 0) ∧
      (∀ r ∈ s, F.t.ask (d.2 r) (σ r)) ∧
      ∀ i ∉ A, Bills.total σ i < F.w d i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp, fun i hi => by simpa using hv.pos i hi⟩
  | @insert r s hr ih =>
    obtain ⟨σ,hσ,hpay,hlt⟩ := ih (fun _ h => hs _ (Finset.mem_insert_of_mem h))
    let u (i) := F.w d i - Bills.total σ i
    have hu : ∀ i, ∃ ε, 0 < ε ∧ (i ∉ A → ε < u i) := by
      intro i
      by_cases hi : i ∈ A
      · exact ⟨1, zero_lt_one, by simp [hi]⟩
      obtain ⟨ε,hp,hl⟩ := exists_between (show 0 < u i from sub_pos.mpr (hlt i hi))
      exact ⟨ε,hp,fun _ => hl⟩
    obtain ⟨x,y,hc,hx,hy⟩ : ∃ x y, F.p.Allows (d.2 r) x y ∧
        (r.i ∉ A → x < u r.i) ∧ (r.j ∉ A → y < u r.j) := by
      rcases hs r (Finset.mem_insert_self ..) with hi | hj
      · obtain ⟨ε,hp,hl⟩ := hu r.j
        obtain ⟨b,h⟩ := F.p.allows (Seam.flip (d.2 r)) hp
        exact ⟨b, ε, by simpa using h.flip, by simp [hi], hl⟩
      · obtain ⟨ε,hp,hl⟩ := hu r.i
        obtain ⟨b,h⟩ := F.p.allows (d.2 r) hp
        exact ⟨ε, b, h, hl, by simp [hj]⟩
    refine ⟨σ + Finsupp.single r (x,y),?_,?_,?_⟩
    · intro q hq
      simp only [Finset.mem_insert, not_or] at hq
      rw [Finsupp.add_apply, hσ _ hq.2, Finsupp.single_eq_of_ne hq.1, add_zero]
    · intro q hq
      rw [Finsupp.add_apply]
      rcases Finset.mem_insert.mp hq with rfl | h
      · rw [hσ _ hr, Finsupp.single_eq_same, zero_add]
        exact hc
      · rw [Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem h hr), add_zero]
        exact hpay _ h
    · intro i hi
      rw [map_add,Bills.total_single,Finsupp.add_apply,Finsupp.add_apply]
      by_cases h : i = r.i
      · subst i
        rw [Finsupp.single_eq_of_ne r.ne, Finsupp.single_eq_same, add_zero]
        exact lt_sub_iff_add_lt'.mp (hx hi)
      rw [Finsupp.single_eq_of_ne h, zero_add]
      by_cases h' : i = r.j
      · subst i
        rw [Finsupp.single_eq_same]; exact lt_sub_iff_add_lt'.mp (hy hi)
      rw [Finsupp.single_eq_of_ne h', add_zero]
      exact hlt i hi

private theorem budget (hv : F.Ready A d) :
    ∃ σ, F.t.Pays Set.univ d.2 σ ∧ ∀ i ∉ A, F.t.due σ i ≤ F.w d i := by
  obtain ⟨σ,hz,hpay,hlt⟩ := F.tiny_budget hv d.2.support (by
    intro r hr
    by_contra! h
    exact (Finsupp.mem_support_iff.mp hr) (hv.quiet _ h.1 h.2))
  have ha (r) : F.t.ask (d.2 r) (σ r) := by
    by_cases hr : r ∈ d.2.support
    · exact hpay _ hr
    rw [hz _ hr,Finsupp.notMem_support_iff.mp hr]
    exact F.loom.ok.free
  refine ⟨σ,⟨?_,fun r _ => ha r⟩,?_⟩
  · intro r
    have h : F.p.Allows _ _ _ := ha r
    exact ⟨h.nonneg,h.flip.nonneg⟩
  · intro i hi
    rw [t, Packets.bed_due]
    exact (hlt i hi).le

theorem active_late (hi : i ∈ A) (d : Paint K) (a : ℝ) :
    ∀ᶠ u in (F.heat A).rush, a ≤ F.w (d+u) i := by
  let r := max (a - F.w d i) 0
  filter_upwards [(F.heat A).large (F.away_off hi (le_max_right (a - F.w d i) 0))] with u hu
  apply le_trans _ (F.loom.ok.w_mono (show d + F.off i r ≤ d+u by gcongr) i)
  rw [Bed.w_add, off, needle_shift, Finsupp.single_eq_same]
  exact sub_le_iff_le_add'.mp (le_max_left ..)

theorem wide_late (hv : F.Ready A d) :
    ∀ᶠ u in (F.heat A).rush, F.t.Hot Set.univ (d+u) := by
  obtain ⟨σ,hp,hlt⟩ := F.budget hv
  have ha : ∀ᶠ u in (F.heat A).rush, ∀ i ∈ (A : Set ℕ), F.t.due σ i ≤ F.w (d+u) i :=
    (eventually_all_finite A.finite_toSet).mpr fun _ hi => F.active_late hi _ _
  filter_upwards [ha,(F.heat A).fueled] with u h hu
  change F.Away A u at hu
  refine ⟨σ, ?_, ?_⟩
  · change F.t.Pays _ (d.2+u.2) _
    rwa [hu.snd, add_zero]
  intro i _
  by_cases hi : i ∈ A
  · exact h i hi
  rw [Bed.w_add, F.shift_void hu.axes hi, add_zero]
  exact hlt i hi

theorem warm (hv : F.Ready A d) : (F.heat A).Warm F.F d := by
  filter_upwards [F.wide_late hv] with u hu
  simpa using F.loom.upper (d := d+u) ∅ (by simpa)

theorem fresh (hv : F.Ready A d) {C : Set (Paint K)}
    (hf : C.Finite) (hr : F.F.Reg C) (ha : ∀ c ∈ C, c.axes ⊆ A) :
    (F.heat A).Fresh F.F C d := by
  apply Fuel.fresh _ _ F.loom.pos hf hr
  rintro _ ⟨s,hs,rfl⟩
  exact F.warm (hv.less (Twist.axes_sum_subset fun c hc => ha c (hs hc)))

/-- Binary guard on a warmed numerator. -/
theorem shield (hv : F.Ready A d) {p q g : Paint K} (hr : F.F.Reg {p,q})
    (hp : p.axes ⊆ A) (hq : q.axes ⊆ A) (hg : F.F.Guard {p,q} g) :
    F.V A (d-g) ≤ F.V A (d-p) ⊔ F.V A (d-q) := by
  have h := F.fresh hv (by simp) hr (by simp [hp,hq])
  refine (h.guard hg).trans (iSup₂_le ?_)
  rintro _ (rfl|rfl)
  · exact le_sup_left
  exact le_sup_right

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
