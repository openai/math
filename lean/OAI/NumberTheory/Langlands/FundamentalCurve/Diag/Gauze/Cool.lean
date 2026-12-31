module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diag.Gauze
public import OAI.NumberTheory.Langlands.WireSys.Continuity
public import Mathlib.MeasureTheory.Group.Arithmetic
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Spectral averaging: limit, invariance, rank hom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diag.Gauze

open scoped Ac
open Set MeasureTheory WireSys

variable {N : Ac} [Tensor N] {S : WireSys N} {X Y V : N}
  {G : Type} [Group G] [MeasurableSpace G]


variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

open Filter _root_.Topology


local instance {X : Type} (l : Filter X) : IsCodirectedOrder {s // s ∈ l} := by
  constructor
  exact fun s t => ⟨⟨_, inter_mem s.property t.property⟩, inter_subset_left, inter_subset_right⟩
theorem approximate (U : {s // s ∈ 𝓝 (1 : G)}) :
    ∃ f : SimpleFunc G G, ∀ x, f x * x⁻¹ ∈ U.val := by
  classical
  obtain ⟨O,s,o,one⟩ := mem_nhds_iff.mp U.property
  let C (g : G) := (fun x => g * x⁻¹) ⁻¹' O
  have op (g : G) : IsOpen (C g) := o.preimage (continuous_const.mul continuous_inv)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover C op (fun x _ =>
    mem_iUnion.mpr ⟨x, by simpa [C] using one⟩)
  suffices ∀ t : Finset G, ∃ f : SimpleFunc G G, ∀ x ∈ ⋃ g ∈ t, C g, f x * x⁻¹ ∈ U.val by
    obtain ⟨f,hf⟩ := this t
    exact ⟨f, fun x => hf x (ht trivial)⟩
  intro r
  induction r using Finset.induction_on with
  | empty => exact ⟨.const G 1, by simp⟩
  | @insert g r _ ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨SimpleFunc.piecewise (C g) (op g).measurableSet (.const G g) f, fun x hx => ?_⟩
    by_cases h : x ∈ C g
    · simpa [h] using (s h)
    · have hx' : x ∈ ⋃ y ∈ r, C y := by simpa [h] using hx
      simpa [h] using (hf x hx')


def mask (U : {s // s ∈ 𝓝 (1 : G)}) := (approximate U).choose

variable {a : S.RightAct G} (P : Gauze a V)

def cool (p : S.pred X) : S.pred (X ⊗ₒ V) :=
  limUnder atBot (fun U => P.mix (mask U) p)

variable [S.Independent] (ha : a.IsContinuous)

include ha

private theorem narrow (p : S.pred X) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : {s // s ∈ 𝓝 (1 : G)}, ∀ I ≤ U, ∀ J ≤ U, ∀ g : G,
      dist (P.mix (mask I) p) (a.act g (P.mix (mask J) p)) < ε := by
  let m := S.mass V
  have mp : 0 < m := P.positive
  let δ := ε / m / 4
  have A : {g : G | dist (a.act g p) p < δ} ∈ 𝓝 (1 : G) :=
    (ha p).continuousAt.preimage_mem_nhds (by
      rw [a.act_one_app]
      exact Metric.ball_mem_nhds _ (show 0 < δ from by dsimp [δ]; positivity))
  let U : {s // s ∈ 𝓝 (1 : G)} := ⟨_,A⟩
  refine ⟨U, fun I hI J hJ g => ?_⟩
  refine (P.mix_dist _ _ _ _ (ε := δ + δ) ?_).trans_lt ?_
  swap
  · change m * _ < _
    dsimp [δ]
    rw [mul_add, ← mul_div_assoc, mul_div_cancel₀ _ mp.ne']
    linarith
  intro x
  rw [← (a.act x⁻¹).dist_app, ← a.act_mul_app, ← a.act_mul_app, mul_assoc,
    show g * x⁻¹ = (x * g⁻¹)⁻¹ by simp]
  apply (dist_triangle_right _ _ p).trans
  refine add_le_add (le_of_lt ?_) (le_of_lt ?_)
  · exact hI ((approximate I).choose_spec x)
  · exact hJ ((approximate J).choose_spec (x * g⁻¹))

variable [S.Complete]

private theorem lim (p : S.pred X) :
    Tendsto (fun U => P.mix (mask U) p) atBot (𝓝 (P.cool p)) := by
  refine tendsto_nhds_limUnder (CompleteSpace.complete ?_)
  rw [Metric.cauchy_iff]
  refine ⟨by infer_instance, fun ε hε => ?_⟩
  obtain ⟨U,t⟩ := P.narrow ha p ε hε
  refine ⟨_, image_mem_map (mem_atBot_sets.mpr ⟨U, fun _ h => mem_Iic.mpr h⟩), ?_⟩
  rintro _ ⟨I,hi,rfl⟩ _ ⟨J,hj,rfl⟩
  simpa using t I hi J hj 1


theorem cool_invariant (p : S.pred X) (g : G) :
    a.act g (P.cool p) = P.cool p := by
  symm
  refine (dist_eq_zero.mp (le_antisymm ?_ dist_nonneg))
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨U,t⟩ := P.narrow ha p ε hε
  have h := P.lim ha p
  exact le_of_tendsto (h.dist (((a.act g).continuous.tendsto _).comp h))
    (eventually_atBot.mpr ⟨U, fun I hI => (t I hI I hI g).le⟩)

theorem cool_rank (p : S.pred X) :
    rk (P.cool p) = S.mass V * rk p :=
  tendsto_nhds_unique_of_eventuallyEq
    ((continuous_rk.tendsto _).comp (P.lim ha p)) tendsto_const_nhds
    (.of_forall fun _ => P.mix_rank ..)

open scoped RankMetric in
theorem cool_sup (p q : S.pred X) :
    P.cool (p ⊔ q) = P.cool p ⊔ P.cool q :=
  tendsto_nhds_unique_of_eventuallyEq
    (P.lim ha _) ((P.lim ha p).sup_nhds (P.lim ha q))
    (.of_forall fun _ => P.mix_sup ..)

theorem cool_fixed {p : S.pred X} (hp : ∀ g, a.act g p = p) :
    P.cool p = S.ten.cyl V p :=
  tendsto_nhds_unique_of_eventuallyEq (P.lim ha p) tendsto_const_nhds
    (.of_forall fun _ => P.mix_fixed _ hp)

theorem cool_lcyl (X : N) (p : S.pred Y) :
    S.rankIso (tAssoc ..) (P.cool (S.ten.lcyl X p)) = S.ten.lcyl X (P.cool p) :=
  tendsto_nhds_unique_of_eventuallyEq
    (((S.rankIso (tAssoc ..)).continuous.tendsto _).comp (P.lim ha (S.ten.lcyl X p)))
    (((S.continuous_lcyl X).tendsto _).comp (P.lim ha p))
    (.of_forall fun _ => P.mix_lcyl ..)

theorem cool_inf (p q : S.pred X) :
    P.cool (p ⊓ q) = P.cool p ⊓ P.cool q := by
  have mono : Monotone (fun x : S.pred X => P.cool x) :=
    fun _ _ h => sup_eq_right.mp (by rw [← P.cool_sup ha,sup_eq_right.mpr h])
  refine eq_of_le_of_rk_ge (le_inf (mono inf_le_left) (mono inf_le_right)) ?_
  have e := rk_sup_add_rk_inf (P.cool p) (P.cool q)
  rw [← P.cool_sup ha, P.cool_rank ha, P.cool_rank ha, P.cool_rank ha, ← mul_add,
      ← rk_sup_add_rk_inf, mul_add] at e
  rw [P.cool_rank ha]
  exact (add_left_cancel e).le


theorem cool_top : P.cool (⊤ : S.pred X) = ⊤ := by
  rw [P.cool_fixed ha (by simp)]
  exact map_top (S.rankCyl V).toBoundedLatticeHom

theorem cool_bot : P.cool (⊥ : S.pred X) = ⊥ := by
  rw [P.cool_fixed ha (by simp)]
  exact map_bot (S.rankCyl V).toBoundedLatticeHom

/-- Average with spectral spectator. Every output is *exactly*
invariant. On invariant inputs, just cylinder. Commuting with
lcyl means we can think of V as appended to the passive register. -/
abbrev fuse : RankHom (S.pred X) (S.pred (X ⊗ₒ V)) where
  toFun := P.cool
  map_top' := P.cool_top ha
  map_bot' := P.cool_bot ha
  map_sup' := P.cool_sup ha
  map_inf' := P.cool_inf ha
  scale := S.mass V
  scale_nonneg := P.positive.le
  rk_apply' := P.cool_rank ha

end OAI.NumberTheory.Langlands.FundamentalCurve.Diag.Gauze
