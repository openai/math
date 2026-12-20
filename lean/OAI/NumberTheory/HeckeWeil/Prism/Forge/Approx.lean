module
public import OAI.NumberTheory.HeckeWeil.Prism.Forge.Ops
public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Mux

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

/-!
## Uniform packet comparison and finite approximation

A stock packet is both above and below every other one up to cash, uniformly over prices.
Further it's the uniform limit of its sufficiently large finite box cuts
(here the lower estimate; the upper for box cuts is standard sale/bell theory).

Use a fixed GHZ bank to expand columns through a fixed spanning family from the other
packet, reserving one GHZ branch for unchanged columns (in the finite approximation).
The payout on the remaining branches is summable, so as the reconstruction serves smaller tails
the extra price over that one branch tends to zero.
-/
namespace Forge

open Feature Bell
open T Filter Topology
open scoped Classical

variable {K R S : Type} [Field K] {T : Tariff K} {P : Price Site T}
variable {F G : Packet K R} {m : R → ℝ} {n : S → ℝ}

variable {I : Type} [Fintype I]
variable {u : Finset Site}

/-- A fixed family of columns of G together with a budget C to expand
any one column of F. -/
def Expands (T : Tariff K) (F G : Packet K R) (y : I → G.X) (C : ℝ) : Prop :=
  ∀ x, ∃ c : I → K, F.val x = ∑ i, c i • G.val (y i) ∧
    ∀ i, c i ≠ 0 → 0 ≤ C + G.s (y i) + shade T (c i)

lemma expands [Finite R] (h : F.Stock T) (k : G.Spans) :
    ∃ (I : Type) (_ : Fintype I) (y : I → G.X) (C : ℝ), Expands T F G y C := by
  cases nonempty_fintype R
  choose s c hc using k.delta
  obtain ⟨b, hb⟩ := h.bound
  let I := Σ j : R, (s j)
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i : I =>
    T.lam * Real.log (b * T.abv (c i.1 i.2)) - G.s i.2)).bddAbove
  refine ⟨I, inferInstance, fun i => i.2, C, fun x => ⟨fun i => F.val x i.1 * c i.1 i.2, ?_, ?_⟩⟩
  · ext j
    dsimp [I]
    rw [Finset.sum_apply, Fintype.sum_sigma]
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      Finset.sum_coe_sort _ (fun y => _ * G.val y j)]
    simp_rw [hc]
    simp
  · intro i hi
    have z := mul_le_mul_of_nonneg_left (Real.log_le_log (T.abv.pos hi) (show _ ≤ b * _ from by
      rw [map_mul]; exact mul_le_mul_of_nonneg_right (hb ..) (T.abv.nonneg _))) T.pos.le
    have := hC ⟨i, rfl⟩
    unfold shade
    linarith

/-- GHZ cost for shared control: a base branch and tail terms. -/
def tailCost (F : Packet K R) (I : Type) [Fintype I] (w C : ℝ) (t : Finset F.X) : ℝ :=
  w * Real.log (1 + (∑' x : {x | x ∉ t ∧ F.val x ≠ 0},
    Real.exp ((F.s x + C) / w)) * Fintype.card I)

variable (I) in
lemma memCost (h : F.Rapid) {w : ℝ} (hw : 0 < w) (C : ℝ) (t : Finset F.X) :
    let D := {x | x ∉ t ∧ F.val x ≠ 0}
    let f (x : D) := Real.exp ((F.s x + C) / w)
    HasSum (fun xi : D × I => f xi.1) ((∑' x, f x) * Fintype.card I) := by
  intro D f
  have hf : Summable f :=
    ((h _ (inv_pos.mpr hw) |>.subtype D).mul_right (Real.exp (C / w))).congr fun x => by
      simp [ite_eq_right x.property.2, f, add_div, inv_mul_eq_div, Real.exp_add]
  have hi := hasSum_fintype (fun _ : I => (1 : ℝ))
  simpa using hf.hasSum.mul hi (hf.mul_of_nonneg hi.summable
    (fun _ => Real.exp_nonneg _) (fun _ => zero_le_one))

variable (I) in
lemma tailCost_limit (w C : ℝ) :
    Tendsto (tailCost F I w C) atTop (𝓝 0) := by
  let f x := Real.exp ((F.s x + C) / w)
  have h : Tendsto (fun t : Finset F.X => ∑' x : {x | x ∉ t ∧ F.val x ≠ 0}, f x)
      atTop (𝓝 0) := by
    refine (tendsto_tsum_compl_atTop_zero ({x | F.val x ≠ 0}.indicator f)).congr fun t => ?_
    rw [tsum_subtype _ f]
    refine (tsum_subtype {x | x ∉ t} _).trans ?_
    refine tsum_congr fun x => ?_
    by_cases h : x ∈ t <;> simp [Set.indicator, h]
  simpa using! (((h.mul_const (Fintype.card I : ℝ)).const_add 1).log (by simp)).const_mul w

variable [SaleAPI] [Price.ScoreRules] [Quiet T]

/-- Retain columns in t via `z` in the base branch (if nonempty this uses G
as a copy of those columns); use fixed expansion and tail branches to
serve omitted support. -/
lemma cash_tail (h : F.Rapid) {C : ℝ} {y : I → G.X} (k : Expands T F G y C)
    (hu : u.Nonempty) (hw : 0 < width u) (hf : F.Local u) (hg : G.Local u)
    {t : Finset F.X} (z : t → G.X)
    (sur : t.Nonempty → Function.Surjective z)
    (send : ∀ a x x', G.v.rel a (z x) (z x') → F.v.rel a x x')
    (sv : ∀ x : t, G.s (z x) = F.s x ∧ G.val (z x) = F.val x) :
    bell P F ≤ bell P G * cash (tailCost F I (width u) C t) := by
  let D := {x | x ∉ t ∧ F.val x ≠ 0}
  let H := ghz K hu (Sum.elim (fun _ : Unit => 0) fun xi : D × I => F.s xi.1 + C)
  have price : sale P H = tailCost F I (width u) C t := by
    refine ghz_hasSum P hu hw (.sum ?_ ?_)
    · change HasSum (fun _ : Unit => Real.exp (0 / _)) _
      simp
    exact memCost I h hw C t
  rw [← scalar_attach G H price]
  choose c eqc lec using k
  obtain ⟨a, ha⟩ := hu
  let p : t ⊕ (D × I) → (H.both G (· • ·)).X :=
    Sum.elim (fun x => (.inl (), z x)) fun xi => (.inr xi, y xi.2)
  let q : t ⊕ (D × I) → F.X := Sum.elim Subtype.val fun xi => xi.1
  refine bell_push p q a (Sum.elim (fun _ => 1) fun xi => c xi.1 xi.2) ?_
  constructor
  · rintro (x | x) (w | w) e
    · exact congrArg Sum.inl (Subtype.ext (F.sep fun b => send _ _ _
        (by rw [(Prod.mk.inj e).2])))
    · cases e
    · cases e
    · exact (Prod.mk.inj e).1 |> Sum.inr.inj |> congrArg Sum.inr
  · rintro ⟨l | r, v⟩ _ h
    · obtain ⟨x | x, hx⟩ := h a
      · obtain ⟨x', hx'⟩ := sur ⟨_, x.2⟩ v
        exact ⟨.inl x', Prod.ext rfl hx'⟩
      · cases hx.1 ha
    · refine ⟨.inr r, Prod.ext rfl (G.sep ?_)⟩
      intro b
      by_cases hb : b ∈ u
      · obtain ⟨x | x, hx⟩ := h b
        · cases hx.1 hb
        · obtain rfl := Sum.inr.inj (hx.1 hb)
          exact G.v.symm hx.2
      exact (local_iff ..).mp hg b hb _ _
  · intro b x w h
    by_cases hb : b ∈ u
    · cases x <;> cases w
      · exact send _ _ _ h.2
      all_goals cases h.1 hb
      exact F.v.refl ..
    exact (local_iff ..).mp hf b hb _ _
  · rintro (x | x) (w | w) h <;> cases h.1 ha <;> rfl
  · intro x
    apply Set.finite_coe_iff.mp
    refine Finite.of_injective (fun j => Sum.map id Prod.snd j.1) ?_
    rintro ⟨i | ⟨i1, i2⟩, hi⟩ ⟨j | ⟨j1, j2⟩, hj⟩ e <;> cases e <;> try rfl
    exact Subtype.ext (congrArg Sum.inr (Prod.ext
      (Subtype.ext (hi.1.trans hj.1.symm)) rfl))
  · intro x
    by_cases hx : x ∈ t
    · rw [finsum_eq_single _ (⟨Sum.inl ⟨x, hx⟩, rfl⟩ : {i // q i = x})]
      · change _ = (1 : K) • (1 : K) • _
        rw [one_smul, one_smul]
        exact (sv ⟨x, hx⟩).2.symm
      · rintro ⟨i | i, hi⟩ n
        · exact (n (Subtype.ext (congrArg Sum.inl (Subtype.ext hi)))).elim
        · subst x; exact (i.1.2.1 hx).elim
    by_cases hz : F.val x = 0
    · rw [hz]
      symm
      refine finsum_eq_zero_of_forall_eq_zero ?_
      rintro ⟨i | i, rfl⟩
      · exact (hx i.2).elim
      · exact (i.1.2.2 hz).elim
    rw [eqc, ← finsum_eq_sum_of_fintype]
    refine finsum_inj (fun i => ⟨Sum.inr (⟨x, hx, hz⟩, i), rfl⟩) ?_ ?_ ?_
    · exact fun _ _ e => (Prod.mk.inj (Sum.inr.inj (Subtype.mk.inj e))).2
    · rintro ⟨i | ⟨⟨x', hx'⟩, i⟩, rfl⟩ _
      · exact (hx i.2).elim
      · exact ⟨i, rfl⟩
    · exact fun i => congrArg _ (one_smul K _).symm
  · rintro (x | ⟨x, i⟩) hn _
    · change F.s x ≤ 0 + G.s (z x) + shade T 1 + 0
      rw [(sv x).1, shade_one, zero_add, add_zero, add_zero]
    · change F.s x ≤ F.s x + C + G.s (y i) + shade T (c x i) + 0
      linarith [lec x i hn]

variable [WidthRules]

omit [SaleAPI] [Price.ScoreRules] [Field K] in
lemma local_pair_pos (F G : Packet K R) :
    ∃ u : Finset Site, 0 ∈ u ∧ 0 < width u ∧ F.Local u ∧ G.Local u := by
  obtain ⟨a, ha⟩ := exists_ne (0 : Site)
  refine ⟨{a, 0} ∪ (F.v.fin.toFinset ∪ G.v.fin.toFinset), by simp, ?_, ?_, ?_⟩
  · apply lt_of_lt_of_le _ (width_mono Finset.subset_union_left)
    rw [width_pair]; exact dist_pos.mpr ha
  · intro b hb
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (F.v.fin.mem_toFinset.mpr hb))
  · intro b hb
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (G.v.fin.mem_toFinset.mpr hb))

lemma cash_bound [Finite R] (h : F.Stock T) (k : G.Stock T) :
    ∃ c, ∀ P : Price Site T, bell P F ≤ bell P G * cash c := by
  obtain ⟨u, h0, hw, hf, hg⟩ := local_pair_pos F G
  obtain ⟨I, _, y, C, hy⟩ := expands h k.spans
  exact ⟨_, fun _ => cash_tail (t := ∅) h.rapid hy ⟨_, h0⟩ hw hf hg
    (fun x => by cases x; simp_all) (by simp) (by simp) (by simp)⟩

lemma approx_cut [Finite R] (h : F.Stock T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : Finset F.X in atTop,
      (F.cut t).Stock T ∧ ∀ P : Price Site T, bell P F ≤ bell P (F.cut t) * cash ε := by
  obtain ⟨u, h0, hw, hf, _⟩ := local_pair_pos F F
  obtain ⟨I, _, y, C, hy⟩ := expands h h.spans
  filter_upwards [eventually_all.mpr (fun i => eventually_finset_mem_atTop (y i)),
    (tailCost_limit (F := F) I (width u) C).eventually (gt_mem_nhds hε)] with t ht hw'
  constructor
  · obtain ⟨b, hb⟩ := h.bound
    let : Fintype (F.cut t).X := inferInstanceAs (Fintype t)
    refine ⟨fun _ _ => (hasSum_fintype _).summable, ?_, b, fun x => hb x⟩
    refine top_unique (h.spans.ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc, _⟩ := hy x
    rw [hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨_, ht i⟩, rfl⟩)
  · intro P
    refine le_trans ?_ (mul_le_mul_right (cash_le hw'.le) _)
    exact cash_tail (G := F.cut t) (y := fun i => ⟨_, ht i⟩)
      h.rapid hy ⟨_, h0⟩ hw hf (fun _ ⟨_, _, n⟩ => hf ⟨_, _, n⟩) id
      (fun _ => Function.surjective_id) (fun _ _ _ => id) (fun _ => ⟨rfl, rfl⟩)

end Forge
end OAI.NumberTheory.HeckeWeil.Prism
