module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.SemialgebraicGrowth

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# AdmissibleLoops cost
-/
open _root_.Topology Filter
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B}
open HodgeMetric
attribute [local sadef] sa_splice
attribute [local sadef comp] sa_eval

omit [FiniteDimensional ℚ E] in
lemma charge_sa (B : BoundaryPair E ι) : SA Set.univ (charge B) := by
  unfold charge mass; sadef

omit [FiniteDimensional ℚ E] in
lemma charge_bound (B : BoundaryPair E ι) (x) : 2 ≤ charge B x :=
  (two_le_mass B x).trans (le_add_of_nonneg_right (by positivity))

omit [FiniteDimensional ℚ E] in
lemma charge_cap (B : BoundaryPair E ι) (r : ℝ) :
    ∃ K : Set (Yard ι), IsCompact K ∧ K ⊆ B.open.good ∧
      ∀ x ∈ B.open.good, charge B x ≤ r → x ∈ K := by
  refine ⟨Metric.closedBall 0 r ∩
      ({x | 1 ≤ ‖B.eval x‖ * r} ∩ {x | 1 ≤ ‖x none‖ * r}), ?_,?_,?_⟩
  · exact (isCompact_closedBall ..).inter_right
      ((isClosed_le continuous_const (B.continuous_eval.norm.mul continuous_const)).inter
        (isClosed_le continuous_const (by fun_prop)))
  · rintro x ⟨-,h,j⟩
    exact (B.good_open _).mpr
      ⟨norm_ne_zero_iff.mp (left_ne_zero_of_mul (one_pos.trans_le h).ne'),
       norm_ne_zero_iff.mp (left_ne_zero_of_mul (one_pos.trans_le j).ne')⟩
  · intro x m a
    obtain ⟨h,j⟩ := (B.good_open _).mp m
    unfold charge mass at a
    have u := inv_pos.mpr (norm_pos_iff.mpr h)
    have v := inv_pos.mpr (norm_pos_iff.mpr j)
    have n := norm_nonneg x
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith),
      (inv_le_iff_one_le_mul₀' (norm_pos_iff.mpr h)).mp (by linarith),
      (inv_le_iff_one_le_mul₀' (norm_pos_iff.mpr j)).mp (by linarith)⟩

namespace Cart
variable (C : Cart G)

/-- We ask Lipschitz bound on a larger interval for convenient
derivative estimate everywhere. -/
def BoundedLoops (v : G.Arena) (H : ℝ) : Prop :=
  ∀ i,
  (∀ t : I, ‖C.address v i t‖ < H ∧
    1 < H * ‖G.open.total.eval (C.address v i t)‖) ∧
  (∀ s t, (-1 ≤ s ∧ s ≤ 2) → (-1 ≤ t ∧ t ≤ 2) →
    dist (C.z v.2 i s) (C.z v.2 i t) ≤ H * dist s t)

lemma boundedLoops_sa :
    SA Set.univ (fun v : G.Arena × ℝ => C.BoundedLoops v.1 v.2) := by
  unfold BoundedLoops
  refine SA.forall_finite fun i => ?_
  have z {X : Type} [SACoord X] {p : X → G.Params} {t : X → ℝ}
      (a : SA Set.univ p) (b : SA Set.univ t) :
      SA Set.univ (fun x => C.z (p x) i (t x)) :=
    (C.sa i).comp (show SA Set.univ (fun x => (p x,t x)) from by sadef)
  unfold address
  sadef

lemma BoundedLoops.mono {C : Cart G} {v H H'} (m : C.BoundedLoops v H) (l : H ≤ H') :
    C.BoundedLoops v H' :=
  fun i => ⟨fun t => ⟨((m i).1 t).1.trans_le l,
    ((m i).1 t).2.trans_le (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩,
    fun s t a b => ((m i).2 s t a b).trans (mul_le_mul_of_nonneg_right l dist_nonneg)⟩

lemma z_smooth (p i) : ContDiff ℝ 1 (C.z p i) :=
  (C.smooth i).comp (show ContDiff ℝ 1 (fun t : ℝ => (p,t)) from by fun_prop)

lemma boundedLoops_some {v} (m : C.WeightBasis v) : ∃ H, C.BoundedLoops v H := by
  refine (show ∀ᶠ H in atTop, C.BoundedLoops v H from ?_).exists
  unfold BoundedLoops
  refine eventually_all.mpr fun i => ?_
  have a : Continuous (fun t => ‖C.address v i t‖) :=
    ((C.con_address i).comp (continuous_const.prodMk continuous_id)).norm
  have p t : 0 < ‖G.open.total.eval (C.address v i t)‖ :=
    norm_pos_iff.mpr (m i t)
  have b : Continuous (fun t => ‖G.open.total.eval (C.address v i t)‖⁻¹) :=
    (G.open.total.continuous_eval.comp
      ((C.con_address i).comp (continuous_const.prodMk continuous_id))).norm.inv₀
        fun t => (p t).ne'
  obtain ⟨r,u⟩ := (isCompact_range a).bddAbove
  obtain ⟨s,w⟩ := (isCompact_range b).bddAbove
  obtain ⟨k,l⟩ := (C.z_smooth v.2 i).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1) 2) isCompact_Icc
  filter_upwards [eventually_gt_atTop r,eventually_gt_atTop s,eventually_ge_atTop (k:ℝ)]
    with H x y z
  exact ⟨fun t => ⟨lt_of_le_of_lt (u ⟨t,rfl⟩) x,
    (inv_lt_iff_one_lt_mul₀ (p t)).mp (lt_of_le_of_lt (w ⟨t,rfl⟩) y)⟩,
    fun _ _ i j => (l.dist_le_mul _ i _ j).trans (mul_le_mul_of_nonneg_right z dist_nonneg)⟩

lemma boundedLoops_local {x p H} (m : C.BoundedLoops (x,p) H) :
    ∀ᶠ y in 𝓝 x, C.BoundedLoops (y,p) H := by
  refine eventually_all.mpr fun i => ?_
  set f := fun z : Yard ι × I => C.address (z.1,p) i z.2
  have c : Continuous f := (C.con_address i).comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have o : IsOpen {y | ∀ t, ‖f (y,t)‖ < H ∧ 1 < H * ‖G.open.total.eval (f (y,t))‖} :=
    tubeOpen ((isOpen_lt c.norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul (G.open.total.continuous_eval.comp c).norm)))
  filter_upwards [o.mem_nhds (x := x) (m i).1] with y n using ⟨n,(m i).2⟩

lemma admissibleLoops_compact {K : Set (Yard ι)} (k : IsCompact K) (u : K ⊆ B.open.good) :
    ∀ᶠ H in atTop, ∀ x ∈ K, ∃ p, C.AdmissibleLoops (x,p) ∧ C.BoundedLoops (x,p) H := by
  refine k.induction_on (p := fun S => ∀ᶠ H in atTop, ∀ x ∈ S, ∃ p,
    C.AdmissibleLoops (x,p) ∧ C.BoundedLoops (x,p) H)
    (by simp)
    (fun _ _ s h => h.mono fun _ a x m => a x (s m))
    (fun _ _ h g => (h.and g).mono fun _ a x m => m.elim (a.1 x) (a.2 x))
    (fun x m => ?_)
  obtain ⟨p,r⟩ := C.admissibleLoops_hits (u m)
  obtain ⟨H,h⟩ := C.boundedLoops_some r.lot
  have e : ∀ᶠ y in 𝓝 x, C.AdmissibleLoops (y,p) :=
    (C.admissibleLoops_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds r
  exact ⟨_, nhdsWithin_le_nhds (e.and (C.boundedLoops_local h)),
    (eventually_ge_atTop H).mono fun _ l _ a => ⟨p,a.1,a.2.mono l⟩⟩

@[local sadef]
lemma sa_BoundedLoops {X : Type} [SACoord X] {v : X → G.Arena} {r : X → ℝ}
    (m : SA Set.univ v) (n : SA Set.univ r) :
    SA Set.univ (fun x => C.BoundedLoops (v x) (r x)) :=
  C.boundedLoops_sa.comp (show SA Set.univ (fun x => (v x, r x)) from by sadef)

lemma tickets : ∃ n : ℕ, ∀ x ∈ B.open.good,
    ∃ p, C.AdmissibleLoops (x,p) ∧ C.BoundedLoops (x,p) ((charge B x)^n) := by
  refine (polynomialGrowth (fun z => ∀ x ∈ B.open.good, charge B x ≤ z.1 →
    ∃ p, C.AdmissibleLoops (x,p) ∧ C.BoundedLoops (x,p) z.2) ?_ ?_ ?_).imp fun n h x m =>
      h _ (charge_bound _ _) x m le_rfl
  · unfold Plain.good
    have r := C.admissibleLoops_sa
    have c := charge_sa B
    sadef
  · intro r
    obtain ⟨K,k,u,v⟩ := charge_cap B r
    obtain ⟨H,h⟩ := (C.admissibleLoops_compact k u).exists
    exact ⟨H,fun x m e => h _ (v x m e)⟩
  · intro _ _ _ _ s l h x m e
    obtain ⟨p,r,w⟩ := h x m (e.trans s)
    exact ⟨p,r,w.mono l⟩
