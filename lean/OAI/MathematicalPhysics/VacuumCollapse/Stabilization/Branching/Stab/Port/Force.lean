module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Payload
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

/-!
# Force classes

Some helpers for the input hypotheses used in the macro estimates.
In particular a smooth brief force has all the two-sided bounds.
-/

set_option autoImplicit false

public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.Micro
open scoped SmoothBranching.FastInstances

local notation "G" => Ten ℝ

variable {s t : ℝ} {β : Budget}

section
variable {f g : Ground G}

lemma Past.mono (h : Past t f) (hst : s ≤ t) : Past s f :=
  fun _ h' => h _ (h'.trans hst)

lemma Future.mono (h : Future s f) (hst : s ≤ t) : Future t f :=
  fun _ h' => h _ (hst.trans h')

lemma Past.shift (h : Past s f) (T : ℝ) : Past (s - T) (shiftForce T f) :=
  fun _ h' => h _ (le_sub_iff_add_le.mp h')

lemma Future.shift (h : Future s f) (T : ℝ) : Future (s - T) (shiftForce T f) :=
  fun _ h' => h _ (sub_le_iff_le_add.mp h')

lemma Past.add (h : Past s f) (k : Past s g) : Past s (f + g) := by
  intro t ht
  rw [Pi.add_apply, h _ ht, k _ ht, add_zero]

lemma Future.add (h : Future s f) (k : Future s g) : Future s (f + g) := by
  intro t ht
  rw [Pi.add_apply, h _ ht, k _ ht, add_zero]

lemma Past.smul (h : Past s f) (c : ℝ) : Past s (c • f) := by
  intro t ht
  rw [Pi.smul_apply, h _ ht, smul_zero]

lemma Future.smul (h : Future s f) (c : ℝ) : Future s (c • f) := by
  intro t ht
  rw [Pi.smul_apply, h _ ht, smul_zero]

lemma shiftForce_uncurry (T : ℝ) (f : Ground G) :
    (shiftForce T f).uncurry = fun x => f.uncurry (tx T 0 + x) := by
  funext x
  simp only [Ground.uncurry_apply, Pi.add_apply, sp_add, tx_zero, sp_tx,
    shiftForce, zero_add]
  rw [add_comm]

lemma profile_shift (h : Ha.Profile ⊤ f) (T : ℝ) : Ha.Profile ⊤ (shiftForce T f) := by
  refine ⟨?_, fun _ => h.per _⟩
  rw [shiftForce_uncurry]
  exact h.cd.comp (contDiff_const.add contDiff_id)

lemma profile_add (h : Ha.Profile ⊤ f) (k : Ha.Profile ⊤ g) :
    Ha.Profile ⊤ (f + g) :=
  ⟨h.cd.add k.cd, fun t x l => congrArg₂ (· + ·) (h.per t x l) (k.per t x l)⟩

lemma profile_smul (h : Ha.Profile ⊤ f) (c : ℝ) :
    Ha.Profile ⊤ (c • f) :=
  ⟨h.cd.const_smul c, fun t x l => congrArg (c • ·) (h.per t x l)⟩

lemma RetForce.shift (hf : RetForce f) (T : ℝ) : RetForce (shiftForce T f) := by
  obtain ⟨h, s, hs⟩ := hf
  exact ⟨profile_shift h T, _, hs.shift _⟩

lemma RetForce.add (hf : RetForce f) (hg : RetForce g) : RetForce (f + g) := by
  obtain ⟨h, s, hs⟩ := hf
  obtain ⟨k, t, ht⟩ := hg
  exact ⟨profile_add h k, min s t,
    (hs.mono (min_le_left ..)).add (ht.mono (min_le_right ..))⟩

lemma RetForce.smul (hf : RetForce f) (c : ℝ) : RetForce (c • f) := by
  obtain ⟨h, s, hs⟩ := hf
  exact ⟨profile_smul h _, _, hs.smul c⟩

lemma Brief.ret (h : Brief f) : RetForce f := ⟨h.1, h.2.1⟩

lemma Brief.shift (h : Brief f) (T : ℝ) : Brief (shiftForce T f) :=
  ⟨(h.ret.shift _).1, (h.ret.shift _).2, _, h.2.2.choose_spec.shift _⟩

lemma Brief.add (h : Brief f) (k : Brief g) : Brief (f + g) := by
  obtain ⟨s, hs⟩ := h.2.2
  obtain ⟨t, ht⟩ := k.2.2
  obtain ⟨hp, hr⟩ := h.ret.add k.ret
  exact ⟨hp, hr, max s t, (hs.mono (le_max_left ..)).add (ht.mono (le_max_right ..))⟩

lemma Brief.smul (h : Brief f) (c : ℝ) : Brief (c • f) :=
  ⟨(h.ret.smul _).1, (h.ret.smul _).2, _, h.2.2.choose_spec.smul _⟩

lemma FullForce.add {r : ℝ} (h : FullForce r f) (k : FullForce r g) :
    FullForce r (f + g) :=
  ⟨profile_add h.1 k.1, fun x => (h.2 x).add (k.2 x)⟩

lemma FullForce.smul {r : ℝ} (h : FullForce r f) (c : ℝ) : FullForce r (c • f) := by
  refine ⟨profile_smul h.1 _, fun x => ?_⟩
  simpa only [one_mul] using! (h.2 x).const_smul (Budget.base.of_bound (Bound.const c))

lemma FullForce.shift {r : ℝ} (h : FullForce r f) (T : ℝ) :
    FullForce r (shiftForce T f) := by
  refine ⟨profile_shift h.1 T, fun x => ?_⟩
  rw [shiftForce_uncurry]
  apply AllJetAt.comp_add_left
  refine (h.2 _).mono (Budget.base.of_bound ?_)
  simp only [Pi.add_apply, tx_zero, mul_add, Real.exp_add]
  exact Bound.rfl.const_mul _

private lemma wrap (x : V 4) : ∃ k : Λ 3, ‖tx 0 (grid k) + x‖ ≤ max |x 0| 1 := by
  let k : Λ 3 := fun i => -⌊sp x i⌋
  refine ⟨k, ?_⟩
  rw [← tx_sp (tx 0 (grid k) + x), norm_tx, Pi.add_apply, tx_zero,
    zero_add, Real.norm_eq_abs, sp_add, sp_tx]
  refine max_le_max le_rfl ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
  change ‖(-⌊sp x i⌋ : ℤ) + sp x i‖ ≤ 1
  rw [Real.norm_eq_abs, Int.cast_neg, neg_add_eq_sub]
  exact (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le

lemma profile_jets (h : Ha.Profile ⊤ f) (x : Hy (V 4)) (hx : x 0 ≲ 1) :
    AllJetAt β 1 f.uncurry x := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hx
  let k : Hy (Λ 3) := (wrap x).choose
  have hw : Ev (tx 0 (grid k) + x ∈ Metric.closedBall (0 : V 4) (max C 1)) := by
    filter_upwards [hC] with i hC
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (wrap x).choose_spec.trans (max_le_max hC le_rfl)
  have a : AllJetAt β 1 f.uncurry (tx 0 (grid k) + x) :=
    .of_compact (isCompact_closedBall ..) (fun _ _ => h.cd.contDiffAt) hw
  refine (a.comp_add_left _).congr (.of_forall (Eventually.of_forall fun y => ?_))
  simp only [Ground.uncurry_apply, Pi.add_apply, tx_zero, zero_add, sp_add, sp_tx]
  rw [add_comm]
  exact (h.per _ _ _).symm

lemma RetForce.tame (h : RetForce f) : TameRet β f :=
  ⟨.of_forall h.1, ⟨_, .of_forall h.2.choose_spec⟩, profile_jets h.1⟩

lemma Brief.tame (h : Brief f) : TameBrief β f :=
  ⟨h.ret.tame, _, .of_forall h.2.2.choose_spec⟩

end

section
variable {f : Hy (Ground G)}

lemma TameRet.ret (h : TameRet β f) : Ev (RetForce f) :=
  h.profile.and ((h.past.choose_spec).mono fun hs => ⟨_, hs⟩)

lemma TameBrief.brief (h : TameBrief β f) : Ev (Brief f) := by
  filter_upwards [h.ret, h.future.choose_spec] with i hr ht
  exact ⟨hr.1, hr.2, _, ht⟩

lemma TameBrief.jets_of {A : Hy ℝ} (h : TameBrief β f) (x : Hy (V 4))
    (hA : x 0 ≲ 1 → 1 ≲[β] A) : AllJetAt β A f.uncurry x := by
  by_cases hx : x 0 ≲ 1
  · exact (h.jets x hx).mono (hA hx)
  obtain ⟨s, hs⟩ := h.past
  obtain ⟨t, ht⟩ := h.future
  have he : Ev (x 0 ∉ Icc s t) := by
    refine ev_not.mpr fun h => hx (bound_one_iff.mpr ⟨max (-s) t, h.mono fun h => ?_⟩)
    exact abs_le'.mpr ⟨le_max_of_le_right h.2, le_max_of_le_left (neg_le_neg h.1)⟩
  refine AllJetAt.zero.congr ?_
  filter_upwards [hs, ht, he] with i hs ht he
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (isClosed_Icc.isOpen_compl.eventually_mem he)]
    with y hy
  by_cases h : s ≤ y 0
  · have ht' : t ≤ y 0 := le_of_not_gt fun hc => hy ⟨h, hc.le⟩
    exact congrFun (ht _ ht') _
  · exact congrFun (hs _ (le_of_not_ge h)) _

private lemma bound_exp {x : Hy ℝ} (hx : x ≲ 1) : 1 ≲ Real.exp x := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hx
  apply Bound.of_at (Real.exp C)
  filter_upwards [hC] with i hi
  rw [abs_one, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.one_le_exp_iff]
  linarith only [(abs_le.mp hi).1]

lemma Brief.full {g : Ground G} (h : Brief g) (r : ℝ) : FullForce r g :=
  ⟨h.1, fun x => h.tame.jets_of x (fun hx => Budget.base.of_bound (bound_exp (hx.const_mul _)))⟩

lemma TameBrief.full (h : TameBrief β f) (r : ℝ) : TameFull β r f :=
  ⟨h.brief.mono fun h => h.full r, fun x =>
    h.jets_of x (fun hx => β.of_bound (bound_exp (hx.const_mul _)))⟩

end

section
variable {f g : Ground G}

lemma Brief.zero : Brief 0 :=
  ⟨⟨contDiff_const, fun _ _ _ => rfl⟩, ⟨0, fun _ _ => rfl⟩, 0, fun _ _ => rfl⟩

lemma RetForce.zero : RetForce 0 := Brief.zero.ret

lemma FullForce.zero (r : ℝ) : FullForce r 0 := Brief.zero.full _

lemma RetForce.neg (h : RetForce f) : RetForce (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma RetForce.sub (h : RetForce f) (k : RetForce g) :
    RetForce (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma Brief.neg (h : Brief f) : Brief (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma Brief.sub (h : Brief f) (k : Brief g) :
    Brief (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma FullForce.neg {r : ℝ} (h : FullForce r f) : FullForce r (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma FullForce.sub {r : ℝ} (h : FullForce r f) (k : FullForce r g) :
    FullForce r (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma FullForce.tame {r : ℝ} (h : FullForce r f) : TameFull β r f :=
  ⟨.of_forall h, fun x => (h.2 x).mono_budget (Budget.base_le _)⟩

end

lemma TameFull.shift {r : ℝ} {f : Hy (Ground G)} (h : TameFull β r f) (T : Hy ℝ) :
    TameFull β r (Real.exp (-(r * T)) • shiftForce T f) := by
  refine ⟨?_, fun x => ?_⟩
  · filter_upwards [h.full] with i hi
    exact (hi.shift _).smul _
  · have a : AllJetAt β (Real.exp (r * (tx T 0 + x : V 4) 0)) (shiftForce T f).uncurry x := by
      simp only [shiftForce_uncurry]
      exact (h.jets (tx T 0 + x)).comp_add_left _
    simpa only [← Real.exp_add, Pi.add_apply, tx_zero, mul_add, neg_add_cancel_left] using!
      a.const_smul (Budget.Bound.refl (Real.exp (-(r * T))))

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port
