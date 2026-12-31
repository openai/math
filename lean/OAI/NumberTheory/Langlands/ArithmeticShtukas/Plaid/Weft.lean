module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.Pitch
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# Efficient partitions with no null parts

Allocate slightly enlarged closed masks greedily in a nearly exact
cover given by cube tiling. The part count times cube volume is thus
at most the target volume asymptotically.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid

open Set Filter MeasureTheory Topology
open scoped Pointwise

variable {A : Type} {d : ℕ} [TopologicalSpace A] [MeasurableSpace A]

variable [BorelSpace A] {μ : Measure A}

omit [BorelSpace A] in
@[expose] public def Full (s : Jordan μ) : Prop :=
  (s : Set A) ⊆ closure (interior (s : Set A))

lemma closed_mask (s : Jordan μ) : IsJordan μ (closure (s : Set A)) :=
  ⟨⟨isClosed_closure.measurableSet,
    measure_mono_null frontier_closure_subset s.isJordan.null⟩,
    by rw [closure_closure]; exact s.isJordan.compact⟩

omit [BorelSpace A] in
lemma Full.sdiff {s : Jordan μ} (h : Full s) (t : Jordan μ) (ht : IsClosed (t : Set A)) :
    Full (s \ t) := by
  intro x hx
  rw [Jordan.coe_sdiff, sdiff_eq, interior_inter, ht.isOpen_compl.interior_eq]
  rw [inter_comm]
  exact ht.isOpen_compl.inter_closure ⟨hx.2,h hx.1⟩

omit [BorelSpace A] in
lemma allocate {ι : Type} (I : Finset ι) (U : ι → Jordan μ) (cl : ∀ i, IsClosed (U i : Set A))
    (s : Jordan μ) (cov : ∀ x ∈ s, ∃ i ∈ I, x ∈ interior (U i : Set A)) :
    ∃ t : Finpartition s, t.parts.card ≤ I.card ∧ ∀ a ∈ t.parts,
      (∃ i ∈ I, a ≤ U i) ∧ (Full s → (interior (a : Set A)).Nonempty) := by
  classical
  induction I using Finset.induction_on generalizing s with
  | empty =>
    have : s = ⊥ := by ext x; simpa using cov x
    subst s
    exact ⟨.empty _,  by simp, by simp⟩
  | @insert i I hi ih =>
    have mem := Finset.subset_insert i I
    by_cases need : ∀ x ∈ s, ∃ j ∈ I, x ∈ interior (U j : Set A)
    · obtain ⟨t,card,h⟩ := ih s need
      refine ⟨t,card.trans (Finset.card_le_card mem),fun a ha => ?_⟩
      obtain ⟨⟨j,hj,le⟩,h⟩ := h a ha
      exact ⟨⟨j,mem hj,le⟩,h⟩
    push Not at need
    obtain ⟨x,hx,not⟩ := need
    have xi : x ∈ interior (U i : Set A) := by
      obtain ⟨j,hj,h⟩ := cov x hx
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact h
      · exact (not j hj h).elim
    obtain ⟨t,card,h⟩ := ih (s \ U i) fun y hy => by
      obtain ⟨j,hj,h⟩ := cov y hy.1
      exact ⟨j,(Finset.mem_insert.mp hj).resolve_left
        (by rintro rfl; exact hy.2 (interior_subset h)),h⟩
    have ne : s ⊓ U i ≠ ⊥ := Jordan.nonempty.mp ⟨x,hx,interior_subset xi⟩
    refine ⟨t.extend ne ?_ ?_, ?_, ?_⟩
    · exact disjoint_sdiff_self_left.mono_right inf_le_right
    · rw [sup_inf_left, sdiff_sup_self, sup_eq_right.mpr sdiff_le, inf_eq_left.mpr le_sup_left]
    · rwa [Finpartition.card_extend,Finset.card_insert_of_notMem hi,Nat.add_le_add_iff_right]
    · rw [Finpartition.extend_parts]
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · refine ⟨⟨i,Finset.mem_insert_self ..,inf_le_right⟩,fun hs => ?_⟩
        rw [Jordan.coe_inf,interior_inter,inter_comm]
        exact mem_closure_iff.mp (hs hx) _ isOpen_interior xi
      · obtain ⟨⟨j,hj,le⟩,f⟩ := h a ha
        exact ⟨⟨j,mem hj,le⟩,fun hs => f (hs.sdiff _ (cl i))⟩
variable [Group A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
  [SecondCountableTopology A] [μ.IsHaarMeasure] {C : CubeChart A d} {l : A → ℝ}

public lemma full_mini (μ : Measure A) [μ.IsHaarMeasure] (r : Set A) (hr : r ∈ 𝓝 1) :
    ∃ s : Jordan μ, Full s ∧ IsCompact (s : Set A) ∧ (s : Set A) ∈ 𝓝 1 ∧ ↑s ⊆ r := by
  obtain ⟨u,open_,one,sub⟩ := Jordan.exists_open μ hr
  refine ⟨⟨_,closed_mask u⟩,?_,u.isJordan.compact,
    mem_of_superset (open_.mem_nhds one) subset_closure,sub⟩
  exact closure_mono (interior_maximal subset_closure open_)

@[expose] public def Tidy {s : Jordan μ} (t : Finpartition s) : Prop :=
  Full s → ∀ a ∈ t.parts, 0 < μ.real a

@[expose] public def Tight (l : A → ℝ) (r : ℝ) {s : Jordan μ} (t : Finpartition s) : Prop :=
  ∀ a ∈ t.parts, ∃ z, ∀ x ∈ a, l (z⁻¹*x) ≤ r

omit [BorelSpace A] [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
  [μ.IsHaarMeasure] in
public lemma Tight.diam (p : Pitch μ C l) {s : Jordan μ} {t : Finpartition s} {r : ℝ}
    (h : Tight l r t) (a) (ha : a ∈ t.parts) (x y : A)
    (hx : x ∈ closure (a : Set A)) (hy : y ∈ closure (a : Set A)) :
    l (x⁻¹*y) ≤ 4*r := by
  obtain ⟨z,hz⟩ := h a ha
  have b : closure (a : Set A) ⊆ {x | l (z⁻¹*x) ≤ r} :=
    closure_minimal (fun x => hz x)
      (isClosed_le (p.cont.comp (by fun_prop)) continuous_const)
  have bx : _ ≤ r := b hx
  have by' : _ ≤ r := b hy
  have e := p.right (z⁻¹*x)⁻¹ (z⁻¹*y)
  nth_rw 1 [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at e
  linarith [p.inv (z⁻¹*x)]

namespace Pitch

lemma allocate_ball (p : Pitch μ C l) (s : Jordan μ) (r : ℝ) (hr : 0 < r)
    {N : ℕ} (z : Fin N → A) (cov : ∀ x ∈ s, ∃ i, l ((z i)⁻¹*x) ≤ r) :
    ∃ t : Finpartition s, Tidy t ∧ Tight l (r+r^2) t ∧ t.parts.card ≤ N := by
  have cont i : Continuous (fun x => l ((z i)⁻¹*x)) := p.cont.comp (by fun_prop)
  choose u op cover sub using fun i => Jordan.exists_between μ
    (s.isJordan.compact.inter_right (isClosed_le (cont i) (continuous_const (y := r))))
    (isOpen_lt (cont i) (continuous_const (y := r+r^2)))
    (fun x hx => lt_of_le_of_lt hx.2 (lt_add_of_pos_right r (sq_pos_of_pos hr)))
  let U (i) : Jordan μ := ⟨_,closed_mask (u i)⟩
  obtain ⟨t,card,h⟩ := allocate Finset.univ U (fun _ => isClosed_closure) s fun x hx => by
    obtain ⟨i,hi⟩ := cov x hx
    exact ⟨i,Finset.mem_univ _,interior_maximal subset_closure (op i)
      (cover i ⟨subset_closure hx,hi⟩)⟩
  refine ⟨t,fun hs a ha => ENNReal.toReal_pos ?_ a.finite,fun a ha => ?_,by simpa using card⟩
  · exact ((isOpen_interior.measure_pos μ ((h a ha).2 hs)).trans_le
      (measure_mono interior_subset)).ne'
  · obtain ⟨i,-,le⟩ := (h a ha).1
    exact ⟨z i,fun x hx => le_of_lt (sub i (le hx))⟩

public lemma weave [Plaque.Tiling] (p : Pitch μ C l) (s : Jordan μ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∃ (N : ℕ → ℕ) (t : ℕ → Finpartition s),
      Tendsto (fun n => N n * C.mass (r n)) atTop (𝓝 (μ.real s)) ∧ (∀ n, Tidy (t n)) ∧
      ∀ᶠ n in atTop, Tight l (r n + r n^2) (t n) ∧ (t n).parts.card ≤ N n := by
  have pos := (tendsto_nhdsWithin_iff.mp hr).2
  obtain ⟨P,hP,h,-⟩ := p.ok.nets s atTop () (fun i _ => r i) r hr
    (fun _ => pos.mono fun _ h => ⟨h,le_rfl⟩) (by rintro ⟨⟩ h; cases h rfl)
  let good n (t : Finpartition s) := Tight l (r n + r n^2) t ∧ t.parts.card ≤ (P n).n
  have ev : ∀ᶠ n in atTop, ∃ t, Tidy t ∧ good n t := by
    filter_upwards [pos,hP,(hr.mono_right nhdsWithin_le_nhds).eventually p.ball]
      with n (rn : 0 < r n) hn ball
    apply p.allocate_ball s _ rn (P n).center
    intro x hx
    obtain ⟨i,-,hi⟩ := hn.cover () ⟨0, CubeChart.branches_pos ..⟩ x
      ⟨x,hx,1,p.ok.toLocal.one_mem (by positivity),mul_one x⟩
    exact ⟨i, (ball.symm ▸ hi : _ ∈ {x | l x ≤ r n})⟩
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp ev
  choose t tidy g using fun n => hn (max n n₀) (le_max_right ..)
  refine ⟨_,t,h,tidy,?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have := g n
  rwa [max_eq_left hn] at this

end Pitch
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid
