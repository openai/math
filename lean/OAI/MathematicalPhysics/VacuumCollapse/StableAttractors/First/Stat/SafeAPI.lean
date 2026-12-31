module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Noise
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.WW

/-!
# Overwhelming probability along noise sequences

Basics for the `safe` filter. In particular, countable completeness
(by saturation), and a polynomial union bound, give a uniform-in-price
form of the `WickOK` property.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat

set_option autoImplicit false

open scoped Sat.Tactic

open ProbabilityTheory MeasureTheory Filter

variable {N : Scale} {I : ℋ Type} [∀ [Cur], Fintype I]

theorem bd_gauss {s : ℋ (Set (I → ℝ))} {u : ℋ ℝ} {d : ℝ} (hu : N.Bd d u)
    (h : Ev ((gauss I).real s ≤ u)) : N.Bd d ((gauss I).real s) :=
  hu.mono_left (h.mono fun h => by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact h.trans (le_abs_self _))

theorem negl_gauss {s : ℋ (Set (I → ℝ))} {u : ℋ ℝ} (hu : N.Negl u)
    (h : Ev ((gauss I).real s ≤ u)) : N.Negl ((gauss I).real s) :=
  fun d => bd_gauss (hu d) h

private def big (N : Scale) (s : ℋ (Set (I → ℝ))) : Prop :=
  N.Negl ((gauss I).real sᶜ)

private theorem big_univ : big N (Set.univ : ℋ (Set (I → ℝ))) := by
  unfold big
  simpa using (Scale.Negl.zero (K := N) (E := ℝ))

private theorem big_inter {s t : ℋ (Set (I → ℝ))} (hs : big N s) (ht : big N t) :
    big N (s ∩ t) := by
  unfold big at *
  refine negl_gauss (hs.add ht) (Ev.all ?_)
  intro
  rw [Set.compl_inter]
  exact measureReal_union_le _ _

theorem safe_iff {P : (ℋ (I → ℝ)) → Prop} :
    Filter.Eventually P (safe N I) ↔
      ∃ s : ℋ (Set (I → ℝ)), N.Negl ((gauss I).real sᶜ) ∧
        ∀ x : ℋ (I → ℝ), Ev (x ∈ s) → P x := by
  let S := {s : ℋ (Set (I → ℝ)) | big N s}
  let f (s : ℋ (Set (I → ℝ))) := principal {x : ℋ (I → ℝ) | Ev (x ∈ s)}
  have hS : S.Nonempty := ⟨Set.univ, big_univ⟩
  change {x | P x} ∈ ⨅ s ∈ S, f s ↔ _
  refine mem_biInf_of_directed ?_ hS
  exact fun s hs t ht => ⟨_, big_inter hs ht,
    principal_mono.mpr (fun _ h => h.mono fun h => h.1),
    principal_mono.mpr (fun _ h => h.mono fun h => h.2)⟩

theorem safe_ev_iff {p : ℋ ((I → ℝ) → Prop)} :
    (∀ᶠ x : ℋ (I → ℝ) in safe N I, Ev (p x)) ↔
      N.Negl ((gauss I).real {x | ¬p x}) := by
  rw [safe_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    have he : Ev (∀ x ∈ s, p x) := Ev.forall_dep.mpr fun x => Ev.imp_iff.mpr (h x)
    exact negl_gauss hs (he.mono fun he =>
      measureReal_mono fun x hx hxs => hx (he x hxs))
  · intro h
    exact ⟨{x | p x}, h, fun _ hx => hx⟩

theorem safe_set {s : ℋ (Set (I → ℝ))} (h : N.Negl ((gauss I).real sᶜ)) :
    ∀ᶠ x : ℋ (I → ℝ) in safe N I, Ev (x ∈ s) :=
  (safe_ev_iff (p := fun x => x ∈ s)).mpr h

instance : CountableInterFilter (safe N I) where
  countable_sInter_mem S hS h := by
    classical
    rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    let : Countable S := hS.to_subtype
    choose b hb hb' using fun i : S => (safe_iff
      (N := N) (P := fun x => @x ∈ i.val)).mp (h i.val i.property)
    have hfin (s : Finset S) :
        ∃ a : ℋ (Set (I → ℝ)), ∀ i ∈ s, big N a ∧ Ev (a ⊆ b i) := by
      obtain ⟨a, ha, h⟩ := safe_iff.mp
        ((eventually_all_finite s.finite_toSet).mpr (fun i _ => safe_set (hb i)))
      exact ⟨a, fun i hi => ⟨ha, Ev.forall_dep.mpr fun x => Ev.imp_iff.mpr
        (fun hx => h x hx i hi)⟩⟩
    obtain ⟨a, ha⟩ := Sat.compact
      (P := fun (i : S) (a : ℋ (Set (I → ℝ))) => big N a ∧ Ev (a ⊆ b i))
      (by unfold big; intro; sati) hfin
    refine (safe_set (ha ⟨u, hu⟩).1).mono fun x hx => Set.mem_sInter.mpr (fun i hi => ?_)
    exact hb' ⟨i, hi⟩ x ((hx.and (ha ⟨i, hi⟩).2).mono fun h => h.2 h.1)

instance : (safe N I).NeBot := by
  constructor
  intro h
  have hp := (safe_ev_iff (N := N) (I := I) (p := fun _ => False)).mp (by rw [h]; simp)
  have hn : ¬ N.Negl (1 : ℋ ℝ) := (N.const_mag one_ne_zero).lo.not_negl
  exact hn (by simpa using hp)

theorem gauss_compact {I : Type} [Fintype I] {s : Set (I → ℝ)} {b : ℝ}
    (h : (gauss I).real sᶜ < b) :
    ∃ t ⊆ s, IsCompact t ∧ (gauss I).real tᶜ < b := by
  let u := toMeasurable (gauss I) sᶜ
  have hu : uᶜ ⊆ s := by simpa using Set.compl_subset_compl.mpr (subset_toMeasurable (gauss I) sᶜ)
  have h' : (gauss I).real u < b := by simpa [u, Measure.real] using h
  have hm : MeasurableSet u := measurableSet_toMeasurable ..
  obtain ⟨t, ht, hc, hs⟩ := hm.compl.exists_isCompact_sdiff_lt
    (measure_ne_top (gauss I) _) (ENNReal.ofReal_pos.mpr (sub_pos.mpr h')).ne'
  refine ⟨t, ht.trans hu, hc, sub_lt_sub_iff_right ((gauss I).real u) |>.mp ?_⟩
  rw [← measureReal_sdiff (Set.subset_compl_comm.mp ht) hm, Set.sdiff_eq, Set.inter_comm]
  exact ENNReal.toReal_lt_of_lt_ofReal hs

/-- Obtain an internal compact sub-event. -/
theorem safe_compact {P : (ℋ (I → ℝ)) → Prop} (h : Filter.Eventually P (safe N I)) :
    ∃ t : ℋ (Set (I → ℝ)), (∀ [Cur], IsCompact t) ∧ N.Negl ((gauss I).real tᶜ) ∧
      ∀ x : ℋ (I → ℝ), Ev (x ∈ t) → P x := by
  obtain ⟨s, hs, h⟩ := safe_iff.mp h
  obtain ⟨L, hL, _⟩ := N.exists_bigger (fun _ => True) (by sati) (by simp)
  have he := Scale.Negl.of_boost hL (L.pow_mag (-1)).1 (by norm_num)
  choose t ht hc hm using fun [Cur] =>
    gauss_compact (s := s) (lt_add_of_pos_right _ (Real.rpow_pos_of_pos L.pos (-1)))
  exact ⟨t, @hc, negl_gauss (hs.add he) (Ev.all hm.le), fun x hx => h x (hx.mono fun h => ht h)⟩

/-- Polynomial union bound (internal predicates). -/
theorem safe_few {J : ℋ Type} [∀ [Cur], Fintype J] [∀ [Cur], Nonempty J]
    (few : Few N J) (p : ℋ (J → (I → ℝ) → Prop))
    (h : ∀ j : ℋ J, ∀ᶠ x : ℋ (I → ℝ) in safe N I, Ev (p j x)) :
    ∀ᶠ x : ℋ (I → ℝ) in safe N I, Ev (∀ j, p j x) := by
  choose j _ hj using fun [Cur] =>
    Finset.univ.exists_max_image (fun j => (gauss I).real {x | ¬p j x}) Finset.univ_nonempty
  have hn := (safe_ev_iff (p := p j)).mp (h j)
  refine (safe_ev_iff (p := fun x => ∀ j, p j x)).mpr ?_
  refine negl_gauss (hn.mul_modt few) (Ev.all ?_)
  intro
  calc
    _ ≤ (gauss I).real (⋃ j, {x | ¬p j x}) :=
      measureReal_mono fun _ hx => Set.mem_iUnion.mpr (not_forall.mp hx)
    _ ≤ _ := measureReal_iUnion_fintype_le _
    _ ≤ _ := by simpa [mul_comm] using Finset.sum_le_sum hj

/-- Uniform in any polynomial-size family of tests, each with its own price. -/
theorem WickOK.simultaneous {A P J : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype J]
    {w : ℋ ((I → ℝ) → A → ℝ)} (hw : WickOK N w)
    (few : Few N J) (m : ℋ (J → P → A → Unit → ℂ)) :
    ∀ᶠ x : ℋ (I → ℝ) in safe N I, ∀ (j : ℋ J) (d : ℝ), White N d (m j) →
      ∀ p : ℋ P, N.Bd d (∑ a, w x a * m j p a ()) := by
  by_cases hJP : (∀ [Cur], Nonempty J) ∧ (∀ [Cur], Nonempty P)
  case neg => exact Eventually.of_forall fun _ j _ _ p => (hJP ⟨⟨j⟩, ⟨p⟩⟩).elim
  obtain ⟨hJ, hP⟩ := hJP
  let good [Cur] (c b : ℝ) (j : J) (x : I → ℝ) := WW (N.val ^ c) (m j) →
    ∀ p, ‖∑ a, w x a * m j p a ()‖ ≤ N.val ^ b
  have hs : ∀ᶠ x : ℋ (I → ℝ) in safe N I,
      ∀ c b : ℚ, (c : ℝ) < b → Ev (∀ j, good c b j x) := by
    simp only [eventually_countable_forall]
    intro c b hcb
    apply safe_few few (good c b)
    intro j
    by_cases hj : Ev (WW (N.val ^ (c : ℝ)) (m j))
    · filter_upwards [hw.ww hj] with x hx
      exact Ev.imp_iff.mpr (fun _ => Ev.forall_dep.mpr (fun p => hx p _ hcb))
    · exact Eventually.of_forall (fun _ => Ev.imp_iff.mpr fun h => (hj h).elim)
  filter_upwards [hs] with x hx
  intro j d h p e he
  obtain ⟨c, hd, hc⟩ := exists_rat_btwn he
  obtain ⟨b, hcb, hb⟩ := exists_rat_btwn hc
  evt [hx c b hcb, h c hd] with h1 h2
  exact (h1 j h2 p).trans (Real.rpow_le_rpow_of_exponent_le N.one_lt.le hb.le)

/-- Uniform subpower bound on all coefficients. Use one white test
per coordinate (plus a dummy, to have a nonempty selector type). -/
theorem WickOK.bd {A : ℋ Type} [∀ [Cur], Fintype A]
    {w : ℋ ((I → ℝ) → A → ℝ)} (hw : WickOK N w) (h : Few N A) :
    ∀ᶠ x : ℋ (I → ℝ) in safe N I, N.Bd 0 (w x) := by
  classical
  let m [Cur] (j : Option A) (_ : Unit) (a : A) (_ : Unit) : ℂ :=
    if j = some a then 1 else 0
  have hf : Few N (Option A) := by
    unfold Few at *
    simpa using h.add (N.const_bd (1 : ℝ)).modt
  filter_upwards [hw.simultaneous hf m] with x hx
  have ht (j : ℋ (Option A)) : White N 0 (m j) := by
    intro d hd
    apply Ev.all
    intro
    refine (ww_const _ (m j ())).mono (le_trans ?_ (Real.one_le_rpow N.one_lt.le hd.le))
    rw [op_unique']
    cases j with
    | none => simp [m, rss]
    | some a => simp [m, rss_single]
  intro e he
  have hall : Ev (∀ j, ‖∑ a, w x a * m j () a ()‖ ≤ N.val ^ e) :=
    Ev.forall_dep.mpr (fun j => hx j 0 (ht j) () e he)
  evt [hall]
  exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg N.pos.le e)).mpr fun a => by
    simpa [m] using hall (some a)

/-- Overwhelming-probability bound from tail bounds at any positive power loss. -/
theorem safe_bd {E : ℋ (Type*)} [∀ [Cur], Norm E] (u : ℋ ((I → ℝ) → E)) {d : ℝ}
    (h : ∀ b : ℝ, d < b → N.Negl ((gauss I).real {x | N.val ^ b < ‖u x‖})) :
    ∀ᶠ x : ℋ (I → ℝ) in safe N I, N.Bd d (u x) := by
  have hs : ∀ᶠ x : ℋ (I → ℝ) in safe N I, ∀ b : ℚ, d < b → Ev (‖u x‖ ≤ N.val ^ (b : ℝ)) := by
    simp only [eventually_countable_forall]
    exact fun b hb => (safe_ev_iff (p := fun x => ‖u x‖ ≤ N.val ^ (b : ℝ))).mpr
      (by simpa using h b hb)
  filter_upwards [hs] with x hx
  intro e he
  obtain ⟨b, hd, hb⟩ := exists_rat_btwn he
  exact (hx b hd).mono fun h => h.trans (Real.rpow_le_rpow_of_exponent_le N.one_lt.le hb.le)

/-! ### Mixing independent copies -/

def weights (J : Type) [Fintype J] : Set (J → ℝ) :=
  {a | ∑ j, (a j)^2 = 1}

def mix {J I : Type} [Fintype J] (a : J → ℝ) (x : J × I → ℝ) (i : I) : ℝ :=
  ∑ j, a j * x (j, i)

/-- Grid corner labels in dimension d. -/
abbrev Corner (d : ℕ) := Fin d → Bool

theorem compact_weights (J : Type) [Fintype J] : IsCompact (weights J) := by
  refine (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro a ha
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have h : (a j)^2 ≤ 1 := ha ▸
    Finset.single_le_sum (f := fun i => (a i)^2) (by intros; positivity) (Finset.mem_univ j)
  exact abs_le_of_sq_le_sq (by simpa using h) zero_le_one

theorem continuous_mix {J I : Type} [Fintype J] :
    Continuous (fun p : (J → ℝ) × (J × I → ℝ) => mix p.1 p.2) := by
  unfold mix
  fun_prop

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat
