module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTestAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI

/-!
# A common per-mass error modulus for `transfer:finite` and the jet bound
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Sample

open FiniteTest

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
variable {R : Arith} {P : PrimePlaces R} {A : R.Bundle}

/-- An error allowed in comparing translates over a test. Use an open set
containing even the topological support for L¹ approximation. -/
def Reach (s : Sample P G) (m : ℝ) (i : Request G A) (e : ℝ) : Prop :=
  0 ≤ e ∧ ∃ S : Set (TimeGroup G), IsOpen S ∧ tsupport i.f ⊆ S ∧
    ∃ T > (0 : ℝ), (∀ x, i.f x ≤ T) ∧
      ∀ (z y : TimeGroup G) (γ : ReturnGerm P), γ.Selected s →
        z * (y * γ.theta s)⁻¹ ∈ S →
        ∀ {d : ℝ}, 0 < d → d ≤ m * (4 * scale z * T) →
          dist (γ.bar A d fun _ => s.act A z i.target)
            (γ.bar A d fun n => s.act A (y * tauBack n) i.target) ≤ d * e

def err (s : Sample P G) (m : ℝ) (i : Request G A) : ℝ :=
  sInf {e | s.Reach m i e}

variable {s : Sample P G} {m e : ℝ} {i : Request G A}

lemma Reach.err_le (h : s.Reach m i e) : s.err m i ≤ e :=
  csInf_le ⟨0, fun _ he => he.1⟩ h

omit [Group G] in
private lemma bound (i : Request G A) : ∃ T > (0 : ℝ), ∀ z, i.f z ≤ T :=
  let ⟨C, h⟩ := i.f.bdd
  ⟨max C 1, lt_max_of_lt_right zero_lt_one,
    fun z => (le_abs_self _).trans ((h z).trans (le_max_left ..))⟩

lemma reach_zero (hs : s.Action) (ha : A.Neutral) (hi : A.Clear i.target) :
    s.Reach m i 0 := by
  obtain ⟨T, hT, hi'⟩ := bound i
  refine ⟨le_rfl, Set.univ, isOpen_univ, Set.subset_univ _, T, hT, hi', ?_⟩
  intros
  simp [hs.act_clear ha hi]

section
variable [GermRankAPI]

lemma reach_rank (s : Sample P G) (m : ℝ) (i : Request G A) : s.Reach m i A.rank := by
  obtain ⟨T, hT, hi⟩ := bound i
  refine ⟨R.rank_nonneg _, Set.univ, isOpen_univ, Set.subset_univ _, T, hT, hi, ?_⟩
  intro z y γ _ _ d hd _
  rw [dist_eq_rdist, rdist_eq]
  apply (sub_le_self _ ((γ.depthValid A d).rk_nonneg _)).trans
  apply (rk_mono le_top).trans_eq
  rw [γ.rk_top A, max_eq_left hd.le]

lemma err_nonneg (s : Sample P G) (m : ℝ) (i : Request G A) : 0 ≤ s.err m i :=
  le_csInf ⟨_, s.reach_rank m i⟩ fun _ h => h.1

lemma reach_of_err_lt (he : s.err m i < e) : s.Reach m i e := by
  have hn : {e | s.Reach m i e}.Nonempty := ⟨_, s.reach_rank m i⟩
  obtain ⟨b, hb, hbe⟩ := exists_lt_of_csInf_lt hn he
  obtain ⟨_, S, hS, hi, T, hT, hi', h⟩ := hb
  exact ⟨(s.err_nonneg m i).trans he.le, S, hS, hi, T, hT, hi',
    fun z y γ hγ hz _ hd hd' =>
      (h z y γ hγ hz hd hd').trans (mul_le_mul_of_nonneg_left hbe.le hd.le)⟩

end

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [GermSpecAPI]

lemma small_err (ha : A.Neutral) (hs : s.Valid m) (h : s.Action) :
    Small s (s.err (A := A) m) where
  nonneg := s.err_nonneg m
  le i := (s.reach_rank m i).err_le
  clear i hi := le_antisymm (reach_zero h ha hi).err_le (s.err_nonneg m i)
  small {X} hx := by
    refine tendsto_order.2 ⟨fun _ h => Eventually.of_forall fun f => h.trans_le
      (s.err_nonneg m ⟨X, f⟩), ?_⟩
    intro b hb
    obtain ⟨ε, hε, hε'⟩ := exists_between hb
    have ho : IsOpen {v | dist (s.act A v X) X < ε/2} :=
      isOpen_lt (hx.continuous.dist continuous_const) continuous_const
    obtain ⟨U, hU, hcl, hU'⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds
      (show dist (s.act A 1 X) X < ε/2 from by rw [hx.act_one, dist_self]; positivity))
    obtain ⟨c, hc, hmatch⟩ := hx.family.matching (ε/2) (by positivity)
    have hm := hs.pos
    let T := c / m / 4
    have hT : 0 < T := by unfold T; positivity
    filter_upwards [Profile.eventually_thin_mem hU hT] with f hf
    obtain ⟨hfu, hf⟩ := Profile.thin_one.mp hf
    refine lt_of_le_of_lt (Reach.err_le ⟨hε.le, _, ho,
      (closure_minimal hfu hcl).trans hU', T, hT, hf, ?_⟩) hε'
    intro z y γ hγ hz d hd hd'
    rw [show m * (4 * scale z * T) = c * scale z by unfold T; field_simp] at hd'
    have h1 := hmatch z γ hγ hd hd'
    rw [γ.distance_eq] at h1
    let v := z * (y * γ.theta s)⁻¹
    have h2 (n : ℝ) : dist (s.act A (z * (γ.theta s)⁻¹ * tauBack n) X)
        (s.act A (y * tauBack n) X) = dist (s.act A v X) X := by
      rw [show z * (γ.theta s)⁻¹ * tauBack n = v * (y * tauBack n)
        by simp [v, mul_assoc], h.act_mul hx, h.dist_act (hx.act_core _) hx]
    apply (dist_triangle _ _ _).trans
    rw [show d * ε = d * (ε/2) + d * (ε/2) by ring]
    refine add_le_add h1 (((hγ.good hs.places).dist_bar_le ..).trans ?_)
    simp only [h2, γ.lim_const, max_eq_left hd.le]
    exact mul_le_mul_of_nonneg_left (le_of_lt hz) hd.le

end Sample
end OAI.NumberTheory.Langlands.ArithmeticIntersections
