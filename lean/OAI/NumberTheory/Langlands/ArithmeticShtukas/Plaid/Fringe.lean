module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.Weft
import OAI.NumberTheory.Langlands.Jordan.Subdivision
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Thin strips

For a partition consider the cost of widening each cell slightly.
When total cost is near optimal, all conflicts take place in a single
small Jordan strip. This is used both for dynamic tags and an arbitrary
later static partition.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid

open Set Filter MeasureTheory Topology
open scoped Pointwise

variable {A : Type} {d : ℕ} [Group A] [TopologicalSpace A] [MeasurableSpace A]

variable {μ : Measure A} {C : CubeChart A d} {l : A → ℝ}

noncomputable section

def wide (l : A → ℝ) (q : ℝ) (a : Jordan μ) : Set A :=
  closure (a : Set A) * {x | l x ≤ q}

@[expose] public def Fringe (l : A → ℝ) (q : ℝ) {s : Jordan μ} (t : Finpartition s)
    (u : Jordan μ) : Prop :=
  ∀ x ∈ interior (s : Set A), x ∉ interior (u : Set A) →
    ∃ a ∈ t.parts, ∀ y ∈ interior (s : Set A), l (y⁻¹*x) < q → y ∈ interior (a : Set A)

def total (l : A → ℝ) (q : ℝ) {s : Jordan μ} (t : Finpartition s) :=
  ∑ a ∈ t.parts, μ.real (wide l q a)

lemma fringe_aux [IsTopologicalGroup A] (p : Pitch μ C l) (q : ℝ)
    {s : Jordan μ} (t : Finpartition s) (v : Jordan μ)
    (cover : ∀ a ∈ t.parts, wide l q a \ interior (a : Set A) ⊆ interior (v : Set A)) :
    Fringe l q t (s ⊓ v) := by
  intro x hx hv
  obtain ⟨a,⟨ha,xa⟩,uniq⟩ := Jordan.mem_part t (interior_subset hx)
  refine ⟨a,ha,fun y hy h => ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have cont : Continuous (fun z => l (z⁻¹*x)) := p.cont.comp (by fun_prop)
  filter_upwards [mem_interior_iff_mem_nhds.mp hy, cont.continuousAt.eventually (eventually_lt_nhds h)]
    with z hz zl
  obtain ⟨b,hb,zb⟩ := (Jordan.mem_part t hz).exists
  have w : x ∈ wide l q b := ⟨z,subset_closure zb,_,zl.le,mul_inv_cancel_left ..⟩
  have xb : x ∈ interior (b : Set A) := by
    by_contra n
    apply hv
    rw [Jordan.coe_inf,interior_inter]
    exact ⟨hx,cover b hb ⟨w,n⟩⟩
  rwa [← uniq b ⟨hb,interior_subset xb⟩]

lemma Pitch.wide_sub (p : Pitch μ C l) {q : ℝ} (hq : 0 ≤ q) (a : Jordan μ) :
    (a : Set A) ⊆ wide l q a := fun x hx => ⟨x,subset_closure hx,1,
      show l 1 ≤ q by rwa [p.one], mul_one x⟩

variable [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
  [SecondCountableTopology A] [BorelSpace A] [μ.IsHaarMeasure]

lemma outer (K : Set A) (hK : IsCompact K) (b : ℝ) (hb : μ.real K < b) :
    ∃ v : Jordan μ, K ⊆ interior (v : Set A) ∧ μ.real v < b := by
  obtain ⟨U,ku,ou,cost⟩ := K.exists_isOpen_lt_of_lt (ENNReal.ofReal b)
    ((ENNReal.lt_ofReal_iff_toReal_lt hK.measure_lt_top.ne).mpr hb)
  obtain ⟨v,op,sub,hv⟩ := Jordan.exists_between μ hK ou ku
  exact ⟨v, by rwa [op.interior_eq], (ENNReal.lt_ofReal_iff_toReal_lt v.finite).mp
    ((measure_mono (subset_closure.trans hv)).trans_lt cost)⟩

lemma Pitch.one_strip (p : Pitch μ C l) {q : ℝ} (hq : 0 ≤ q) (hc : IsCompact {x | l x ≤ q})
    {s : Jordan μ} (t : Finpartition s) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Jordan μ, u ≤ s ∧ μ.real u ≤ total l q t - μ.real s + ε ∧ Fringe l q t u := by
  have c (a : Jordan μ) : IsCompact (wide l q a) := a.isJordan.compact.mul hc
  let F (a : Jordan μ) := wide l q a \ interior (a : Set A)
  let K := ⋃ a ∈ t.parts, F a
  have hK : IsCompact K := t.parts.finite_toSet.isCompact_biUnion
    (fun a _ => (c a).diff isOpen_interior)
  have bound : μ.real K ≤ total l q t - μ.real s := calc
    μ.real K ≤ ∑ a ∈ t.parts, μ.real (F a) := measureReal_biUnion_finset_le ..
    _ = ∑ a ∈ t.parts, (μ.real (wide l q a) - μ.real a) :=
      Finset.sum_congr rfl fun a _ => by
        unfold F
        rw [measureReal_sdiff (interior_subset.trans (p.wide_sub hq a))
          isOpen_interior.measurableSet (c a).measure_lt_top.ne]
        rw [Measure.real, Measure.real, measure_interior_of_null_frontier a.isJordan.null]
        rfl
    _ = _ := by rw [Finset.sum_sub_distrib, (Jordan.maskAdd_real μ).sum_parts]; rfl
  obtain ⟨v,hv,cv⟩ := outer K hK _ (bound.trans_lt (lt_add_of_pos_right _ hε))
  refine ⟨s ⊓ v,inf_le_left,
    (measureReal_mono inter_subset_right v.finite).trans cv.le,
    fringe_aux p q t v fun a ha => ?_⟩
  exact (subset_iUnion₂_of_subset a ha Subset.rfl).trans hv

lemma Pitch.strips (p : Pitch μ C l) {s : Jordan μ} (t : ℕ → Finpartition s)
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝[>] 0)) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 (μ.real s))) (cost : ∀ᶠ n in atTop, total l (q n) (t n) ≤ b n) :
    ∃ u : ℕ → Jordan μ, (∀ n, u n ≤ s) ∧ Tendsto (fun n => μ.real (u n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Fringe l (q n) (t n) (u n) := by
  rw [tendsto_nhdsWithin_iff] at hq
  have ev := ((hq.2.and (hq.1.eventually p.compact)).and cost)
  obtain ⟨N,h⟩ := eventually_atTop.mp ev
  choose u hu hu' hf using fun n => by
    obtain ⟨⟨hn,hc⟩,-⟩ := h (max n N) (le_max_right ..)
    exact p.one_strip (le_of_lt hn) hc (t (max n N)) hn
  refine ⟨u,hu,?_,?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
      (show Tendsto (fun n => b n - μ.real s + q n) atTop (𝓝 0) from
        by simpa using (hb.sub_const (μ.real s)).add hq.1)
    filter_upwards [cost,eventually_ge_atTop N] with n cn hn
    have := hu' n
    rw [max_eq_left hn] at this
    exact this.trans (by gcongr)
  · filter_upwards [eventually_ge_atTop N] with n hn using by simpa only [max_eq_left hn] using hf n

lemma Pitch.wide_tendsto (p : Pitch μ C l) (a : Jordan μ) :
    Tendsto (fun q => μ.real (wide l q a)) (𝓝[>] 0) (𝓝 (μ.real a)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin,p.compact.filter_mono nhdsWithin_le_nhds]
      with q (hq : 0 < q) hc
    exact hb.trans_le (measureReal_mono (p.wide_sub hq.le a)
      (a.isJordan.compact.mul hc).measure_lt_top.ne)
  · intro b hb
    obtain ⟨v,hv,cv⟩ := outer _ a.isJordan.compact b (by
      rwa [Measure.real,measure_closure_of_null_frontier a.isJordan.null])
    obtain ⟨_,W,-,o,h₁,h₂,h₃⟩ := generalized_tube_lemma a.isJordan.compact
      (isCompact_singleton (x := (1:A))) (isOpen_interior (s := (v : Set A))
        |>.preimage continuous_mul) (by
          rintro ⟨x,y⟩ ⟨hx,hy⟩
          change y = 1 at hy
          simpa [hy] using hv hx)
    obtain ⟨r,hr,sub⟩ := p.basis W (o.mem_nhds (h₂ rfl))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with q hq
    refine lt_of_le_of_lt (measureReal_mono ?_ v.finite) cv
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact interior_subset (h₃ (a := (x,y)) ⟨h₁ hx, sub (le_trans hy (le_of_lt hq))⟩)

public lemma Pitch.static_strip (p : Pitch μ C l) {s : Jordan μ} (P : Finpartition s)
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝[>] 0)) :
    ∃ u : ℕ → Jordan μ, (∀ n, u n ≤ s) ∧ Tendsto (fun n => μ.real (u n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Fringe l (q n) P (u n) := by
  refine p.strips (fun _ => P) hq ?_ (Eventually.of_forall fun _ => le_rfl)
  rw [← (Jordan.maskAdd_real μ).sum_parts P]
  exact tendsto_finsetSum _ fun a _ => (p.wide_tendsto a).comp hq

omit [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A] in
lemma Pitch.total_le (p : Pitch μ C l) {s : Jordan μ} {t : Finpartition s} {r q : ℝ}
    (h : Tight l r t) {N : ℕ} (card : t.parts.card ≤ N)
    (c : IsCompact {x | l x ≤ r + 2*q}) :
    total l q t ≤ N * μ.real {x | l x ≤ r + 2*q} := by
  let X := {x | l x ≤ r + 2*q}
  apply le_trans (Finset.sum_le_card_nsmul _ _ (μ.real X) ?_)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) measureReal_nonneg
  · intro a ha
    obtain ⟨z,hz⟩ := h a ha
    have b : closure (a : Set A) ⊆ {x | l (z⁻¹*x) ≤ r} :=
      closure_minimal (fun x => hz x)
        (isClosed_le (p.cont.comp (by fun_prop)) continuous_const)
    rw [Measure.real,Measure.real, ← measure_preimage_mul μ z⁻¹ X]
    apply measureReal_mono _ (by rw [measure_preimage_mul]; exact c.measure_lt_top.ne)
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change l (z⁻¹*(x*y)) ≤ _
    rw [← mul_assoc]
    exact (p.right _ _).trans (add_le_add (b hx) (mul_le_mul_of_nonneg_left hy (by norm_num)))

public lemma Pitch.dynamic_strip [Plaque.Tiling] (p : Pitch μ C l) (s : Jordan μ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∃ (t : ℕ → Finpartition s), (∀ n, Tidy (t n)) ∧
      (∀ᶠ n in atTop, Tight l (r n + r n^2) (t n)) ∧
      ∃ u : ℕ → Jordan μ, (∀ n, u n ≤ s) ∧ Tendsto (fun n => μ.real (u n)) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, Fringe l (r n^2) (t n) (u n) := by
  obtain ⟨N,t,hN,tidy,ev⟩ := p.weave s hr
  obtain ⟨tend,pos⟩ := tendsto_nhdsWithin_iff.mp hr
  let R n := r n + r n^2 + 2*r n^2
  have hR : Tendsto R atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (tend.add (tend.pow 2)).add ((tend.pow 2).const_mul 2),
      pos.mono fun n (hn : 0 < r n) => show 0 < R n by unfold R; positivity⟩
  have rel : Tendsto (fun n => R n / r n) atTop (𝓝 1) := by
    refine (show Tendsto (fun n => 1 + 3*r n) atTop (𝓝 1) by
      simpa using (tend.const_mul 3).const_add 1).congr' ?_
    filter_upwards [pos] with n (hn : 0 < r n)
    unfold R
    field_simp
    ring
  refine ⟨t,tidy,ev.mono (fun n h => h.1),p.strips t ?_
    (b := fun n => N n * μ.real {x | l x ≤ R n}) ?_ ?_⟩
  · rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using tend.pow 2, pos.mono fun n (hn : 0 < r n) => pow_pos hn 2⟩
  · have prod := hN.mul (p.relative hR hr rel)
    rw [one_pow,mul_one] at prod
    apply prod.congr'
    filter_upwards [pos] with n hn
    rw [mul_assoc,mul_div_cancel₀ _ (C.mass_pos hn).ne']
  · filter_upwards [ev,(hR.mono_right nhdsWithin_le_nhds).eventually p.compact]
      with n h c
    exact p.total_le h.1 h.2 c
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid
