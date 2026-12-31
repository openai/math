module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Contract.ContractDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ParamAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.FlatLemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevEmbedding

/-!
# Contracting to repair the constraints (§Zd1.4)

This file proves `Contract.solve`. Given a parametrix at a base pair, we seek a correction
of the form `P u`, where for given cosmological constant `Λ`

`u = f + (B u - (N Λ (v + P u) - N Λ v))`

in the low residual space (here Sobolev order 6). Here `v` is the input pair (near the
base pair), and `f` is the requested change in the constraint.

* We get existence and a low order a posteriori bound by contraction on a small ball
  with a support condition. We give a Picard argument entirely in the language of
  closed-ball bounds (`HBall`).
* For the higher bounds we use the gain in regularity of the RHS. In fact we propagate
  an a posteriori bound to all orders; applying this to zero also propagates control
  of `u` itself.
* Comparing solutions from nearby inputs, we can thus control the change in correction
  via the change in the constraint defect tested with a fixed correction. This gives the
  candidate estimate of `Contract.Estimates` and, as corollaries, Lipschitz dependence
  and bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Contract

set_option autoImplicit false

open PDE Set Function Filter Topology

noncomputable section

/-! ### Picard lemma -/

@[expose] public def Adm (D : Set (V 3)) (δ : ℝ) (u : Source) : Prop :=
  HBall 6 u (2 * δ) ∧ support u ⊆ D

variable {D : Set (V 3)} {δ : ℝ}

lemma adm_zero (hδ : 0 < δ) : Adm D δ 0 :=
  ⟨HBall.zero_of_nonneg (by positivity), by rw [support_zero]; exact empty_subset _⟩

/-- This choice does not depend on the support condition. -/
def picard (F : Source → Source) : Source :=
  Classical.epsilon (fun x => MapClusterPt x atTop (fun n => F^[n] 0))

public structure Solves (D : Set (V 3)) (δ : ℝ) (F : Source → Source) (x : Source) : Prop where
  iter (n : ℕ) : Adm D δ (F^[n] 0)
  tendsto : Tendsto (fun n : ℕ => F^[n] 0) atTop (𝓝 x)
  adm : Adm D δ x
  fixed : F x = x
  low {u : Source} {a : ℝ} : Adm D δ u → HBall 6 (F u - u) a → HBall 6 (x - u) (2 * a)
  /-- The contraction bound does not require the support condition. -/
  contract {u v : Source} {a : ℝ} :
    HBall 6 u (2 * δ) → HBall 6 v (2 * δ) → HBall 6 (u - v) a →
      HBall 6 (F u - F v) (a / 2)

lemma closed_radius {u : Source} {b : ℕ → ℝ} {a : ℝ} (lim : Tendsto b atTop (𝓝 a))
    (h : ∀ n, HBall 6 u (b n)) : HBall 6 u a :=
  HBall.of_tendstoUniformly (Eventually.of_forall h)
    (fun _ hs => Eventually.of_forall fun _ _ => refl_mem_uniformity hs) lim

/-- The Picard argument. Although the iterate sequence will converge strongly, it is
convenient to first take a cluster point in the product topology and then estimate. -/
lemma picard_solves {F : Source → Source} (hδ : 0 < δ)
    (maps : ∀ {u}, Adm D δ u → Adm D δ (F u))
    (contract : ∀ {u v a}, HBall 6 u (2 * δ) → HBall 6 v (2 * δ) → HBall 6 (u - v) a →
      HBall 6 (F u - F v) (a / 2)) :
    Solves D δ F (picard F) := by
  -- The orbit has a cluster point in the product topology.
  let x := picard F
  let u (n : ℕ) := F^[n] 0
  have step (n : ℕ) : u (n + 1) = F (u n) := iterate_succ_apply' F n _
  have adm (n) : Adm D δ (u n) := by
    induction n with
    | zero => exact adm_zero hδ
    | succ n ih => rw [step]; exact maps ih
  have compact (b : ℝ) : IsCompact {z : Source | HBall 6 z b} := isCompact_hBall (by decide)
  have hc : MapClusterPt x atTop u := by
    obtain ⟨z, -, hz⟩ := (compact (2 * δ)).exists_mapClusterPt (u := u) (f := atTop)
      (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n => (adm n).1)))
    exact Classical.epsilon_spec (show ∃ y, MapClusterPt y atTop u from ⟨z, hz⟩)
  have hx : Adm D δ x := by
    refine ⟨(compact _).isClosed.mem_of_mapClusterPt hc (.of_forall fun n => (adm n).1), ?_⟩
    intro y hy
    by_contra hy'
    have closed : IsClosed {z : Source | z y = 0} :=
      isClosed_eq (continuous_apply y) continuous_const
    exact hy (closed.mem_of_mapClusterPt hc
      (.of_forall fun n => Classical.byContradiction fun hn => hy' ((adm n).2 hn)))
  -- Comparison with any approximate orbit (including u itself).
  let e (n : ℕ) : ℝ := (1 / 2) ^ n * (2 * δ + 2 * δ)
  have elim : Tendsto e atTop (𝓝 0) := by
    have pow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul] using pow.mul_const (2 * δ + 2 * δ)
  have comp {a} (v : ℕ → Source) (hv : ∀ n, Adm D δ (v n))
      (err : ∀ n, HBall 6 (F (v n) - v (n + 1)) a) (n) :
      HBall 6 (x - v n) (2 * a + e n) := by
    refine ((compact _).isClosed.preimage (continuous_id.sub continuous_const)).mem_of_mapClusterPt
      hc ((eventually_ge_atTop n).mono ?_)
    change ∀ m, n ≤ m → HBall 6 (u m - v n) (2 * a + e n)
    induction n with
    | zero =>
      intro m _
      refine ((adm m).1.sub' (hv 0).1).mono ?_
      unfold e
      rw [pow_zero, one_mul]
      exact le_add_of_nonneg_left (mul_nonneg zero_le_two (err 0).nonneg)
    | succ n ih =>
      rintro (_ | m) h
      · exact (Nat.not_succ_le_zero _ h).elim
      rw [step,
        show 2 * a + e (n + 1) = (2 * a + e n) / 2 + a by unfold e; rw [pow_succ]; ring]
      exact (contract (adm _).1 (hv _).1 (ih m (Nat.le_of_succ_le_succ h))).sub_trans (err n)
  -- Applied to the orbit, this shows convergence in strength 6. Pass to the limit.
  have conv (n) : HBall 6 (x - u n) (e n) := by
    simpa only [mul_zero, zero_add] using comp (a := 0) u adm
      (fun k => by rw [step, sub_self]; exact HBall.zero) n
  refine ⟨adm, ?_, hx, ?_, ?_, contract⟩
  · have lim : Tendsto (fun n => embConst * e n) atTop (𝓝 0) := by
      simpa only [mul_zero] using elim.const_mul embConst
    refine tendsto_pi_nhds.mpr fun y => tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    rw [dist_comm, dist_eq_norm_sub]
    exact (conv n).norm_le (by decide) y
  · apply sub_eq_zero.mp
    have lim : Tendsto (fun n => e n / 2 + e (n + 1)) atTop (𝓝 0) := by
      simpa only [comp_apply, zero_div, zero_add] using
        (elim.div_const 2).add (elim.comp (tendsto_add_atTop_nat 1))
    refine (closed_radius lim fun n => ?_).eq_zero
    refine HBall.sub_trans ?_ (conv (n + 1)).sub_swap
    rw [step]
    exact contract hx.1 (adm _).1 (conv n)
  · -- Use the constant approximate orbit.
    intro y a hy ha
    have lim : Tendsto (fun n => 2 * a + e n) atTop (𝓝 (2 * a)) := by
      simpa only [add_zero] using elim.const_add (2 * a)
    exact closed_radius lim (comp (fun _ => y) (fun _ => hy) (fun _ => ha))

lemma Solves.triangular {F G : Source → Source} {x y} (hx : Solves D δ F x)
    (hy : Solves D δ G y) {D' : Set (V 3)}
    (h : ∀ {u v}, Adm D δ u → Adm D δ v → support (u - v) ⊆ D' → support (F u - G v) ⊆ D') :
    support (x - y) ⊆ D' := by
  have iter (n : ℕ) : support (F^[n] 0 - G^[n] 0) ⊆ D' := by
    induction n with
    | zero =>
      rw [iterate_zero_apply, iterate_zero_apply, sub_self, support_zero]
      exact empty_subset _
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply']; exact h (hx.iter n) (hy.iter n) ih
  intro z hz
  by_contra hz'
  have closed : IsClosed {w : Source | w z = 0} := isClosed_eq (continuous_apply z) continuous_const
  exact hz (closed.mem_of_tendsto (hx.tendsto.sub hy.tendsto)
    (.of_forall fun n => Classical.byContradiction fun hn => hz' (iter n hn)))

/-! ### Setting up the iteration -/

@[expose] public def step (N : Pair → Source) (P : Source → Pair) (B : Source → Source)
    (v : Pair) (f u : Source) : Source :=
  f + (B u - (N (v + P u) - N v))

def Near (v₀ : Pair) (d : ℝ) (w : Pair) : Prop :=
  IsSymm w ∧ PairBall 6 (w - v₀) d

/-- Properties we arrange upon choosing the radii and solving at low order. Here `δ` is
the input radius, `d` a larger radius for Lipschitz estimates, and `U Λ v f` gives the
solution of the fixed point problem. -/
structure Ready (N : ℝ → Pair → Source) (T : Pair → Source) (Λ₀ : ℝ) (v₀ : Pair)
    (𝒟 : Set (Set (V 3))) (E : Set (V 3) → Set (V 3))
    (P : Source → Pair) (B : Source → Source)
    (d δ : ℝ) (U : ℝ → Pair → Source → Source) : Prop
    extends Parametrix T 𝒟 E (1 / 4) P B where
  base : ∃ b, PairBall 7 v₀ b
  pos : 0 < δ
  le : δ ≤ d
  lip (m : ℕ) (hm : 6 ≤ m) : ∃ C : Rate, ∀ {Λ Λ'} {v w : Pair} {p a : ℝ},
    |Λ - Λ₀| ≤ δ → |Λ' - Λ₀| ≤ δ → |Λ - Λ'| ≤ a →
    Near v₀ d v → Near v₀ d w →
    PairBall m v p → PairBall m w p →
    PairBall m (v - w) a → HBall m (N Λ v - N Λ' w) (C p * a)
  margin {D : Set (V 3)} {v f} (hv : Input v₀ D δ v f) {u} (hu : Adm D δ u) :
    Near v₀ (d - δ) (v + P u)
  solved {D : Set (V 3)} (hD : D ∈ 𝒟) {Λ} (hΛ : |Λ - Λ₀| ≤ δ)
      {v f} (hv : Input v₀ D δ v f) :
    Solves D δ (step (N Λ) P B v f) (U Λ v f)

variable {N : ℝ → Pair → Source} {T : Pair → Source} {Λ₀ Λ : ℝ} {v₀ : Pair}
  {𝒟 : Set (Set (V 3))} {E : Set (V 3) → Set (V 3)}
  {P : Source → Pair} {B : Source → Source}

lemma p_zero (hp : BasePair P B) : P 0 = 0 := by
  simpa only [sub_self] using hp.P_sub HBall.zero' HBall.zero'

lemma step_zero (hp : BasePair P B) (v : Pair) (f : Source) :
    step (N Λ) P B v f 0 = f := by
  have : B 0 = 0 := by simpa only [sub_self] using hp.B_sub HBall.zero' HBall.zero'
  simp only [step, p_zero hp, this, add_zero, sub_self]

lemma step_sub (hp : BasePair P B) {u w} (hu : HBall 6 u (2 * δ)) (hw : HBall 6 w (2 * δ)) {v f} :
    step (N Λ) P B v f u - step (N Λ) P B v f w =
      B (u - w) - (N Λ (v + P u) - N Λ (v + P w)) := by
  unfold step
  rw [add_sub_add_left_eq_sub, sub_sub_sub_comm, hp.B_sub hu hw,
    sub_sub_sub_cancel_right]

lemma prepare {b : ℝ} (hb : PairBall 7 v₀ b)
    (ho : Operator N T Λ₀ v₀) (hc : ∀ D ∈ 𝒟, IsClosed D)
    (hp : Parametrix T 𝒟 E (1 / 4) P B) :
    ∃ d δ U, Ready N T Λ₀ v₀ 𝒟 E P B d δ U := by
  obtain ⟨A, hA, pbound⟩ := hp.P_bound 6 le_rfl
  obtain ⟨d, hd, lip⟩ := ho.lip
  obtain ⟨r, hr, deriv⟩ := ho.deriv ((1 / 4) / A) (by positivity)
  -- Keep a margin so we can also test a candidate later.
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, δ + A * (2 * δ) + δ ≤ min d r := by
    refine ⟨min d r / (2 + A * 2), by positivity, ?_⟩
    set δ := min d r / (2 + A * 2)
    rw [show δ + A * (2 * δ) + δ = δ * (2 + A * 2) by ring]
    exact (div_mul_cancel₀ _ (by positivity)).le
  have hd' := le_sub_iff_add_le.mpr (le_min_iff.mp hsmall).1
  have hr' := (le_add_of_nonneg_right hδ.le).trans (le_min_iff.mp hsmall).2
  have margin {D v f} (hv : Input v₀ D δ v f) {u} (hu : HBall 6 u (2 * δ)) :
      Near v₀ (δ + A * (2 * δ)) (v + P u) := by
    refine ⟨hv.symm.add (hp.P_symm hu), ?_⟩
    rw [add_sub_right_comm]
    exact (hv.near.add (pbound hu)).lower (by decide)
  have le : δ ≤ δ + A * (2 * δ) := le_add_of_nonneg_right (by positivity)
  have hd'' := le.trans (hd'.trans (sub_le_self _ hδ.le))
  refine ⟨d, δ, fun Λ v f => picard (step (N Λ) P B v f), hp, ⟨_, hb⟩, hδ, hd'', ?_,
    fun {_ _ _} hv {_} hu => ⟨(margin hv hu.1).1, (margin hv hu.1).2.mono hd'⟩, ?_⟩
  · intro m hm
    obtain ⟨C, hC⟩ := lip m hm
    exact ⟨C, fun hΛ hΛ' ha hv hw => hC (hΛ.trans hd'') (hΛ'.trans hd'') ha hv.1 hw.1 hv.2 hw.2⟩
  intro D hD Λ hΛ v f hv
  let F := step (N Λ) P B v f
  have contract {u w a} (hu : HBall 6 u (2 * δ)) (hw : HBall 6 w (2 * δ)) (ha : HBall 6 (u - w) a) :
      HBall 6 (F u - F w) (a / 2) := by
    -- Linearized error and nonlinear remainder each cost 1/4.
    have diff : v + P u - (v + P w) = P (u - w) :=
      (add_sub_add_left_eq_sub ..).trans (hp.P_sub hu hw).symm
    have rem := deriv (hΛ.trans (le.trans hr')) (margin hv hu).1 (margin hv hw).1
      ((margin hv hu).2.mono hr') ((margin hv hw).2.mono hr')
      (show PairBall 6 (v + P u - (v + P w)) (A * a) by
        rw [diff]
        exact (pbound ha).lower (by decide))
    rw [diff, ← mul_assoc, div_mul_cancel₀ _ hA.ne'] at rem
    unfold F
    rw [step_sub hp.toBasePair hu hw, ← sub_sub_sub_cancel_right _ _ (T (P (u - w))),
      show a / 2 = 1 / 4 * a + 1 / 4 * a by ring]
    exact (hp.small ha).sub' rem
  refine picard_solves hδ ?_ contract
  intro u hu
  constructor
  · have bound := contract hu.1 (.zero_of_nonneg hu.1.nonneg) (by rw [sub_zero]; exact hu.1)
    unfold F at bound
    rw [step_zero hp.toBasePair, mul_div_cancel_left₀ _ two_ne_zero] at bound
    rw [two_mul]
    exact bound.of_sub_right hv.small
  · refine (support_add ..).trans (union_subset hv.support
      ((support_sub ..).trans (union_subset (hp.spec hD hu.1 hu.2).2.1
        (ho.locality (hc D hD) ?_))))
    rw [add_sub_cancel_left]
    exact (hp.spec hD hu.1 hu.2).1

/-! ### Bootstrap -/

variable {d : ℝ} {U : ℝ → Pair → Source → Source}
variable (r : Ready N T Λ₀ v₀ 𝒟 E P B d δ U)

namespace Ready

include r

lemma near {v f} (hv : Input v₀ D δ v f) {u} (hu : Adm D δ u) : Near v₀ d (v + P u) :=
  ⟨(r.margin hv hu).1, (r.margin hv hu).2.mono (sub_le_self _ r.pos.le)⟩

/-- A posteriori bound, propagated to all higher orders by the gain in `step`. -/
lemma posterior (m : ℕ) (hm : 6 ≤ m) :
    ∃ C : Rate, ∀ {D}, D ∈ 𝒟 → ∀ {Λ}, |Λ - Λ₀| ≤ δ → ∀ {v f}, Input v₀ D δ v f →
      ∀ {p}, PairBall (m + 1) v p → HBall m f p →
      ∀ {u}, Adm D δ u → HBall m u p →
      ∀ {a}, HBall m (step (N Λ) P B v f u - u) a →
        HBall m (U Λ v f - u) (C p * a) := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨.const 2 (by norm_num), ?_⟩
    intro D hD Λ hΛ v f hv p _ _ u hu _ a ha
    exact (r.solved hD hΛ hv).low hu ha
  | succ m hm ih =>
    obtain ⟨C, cmp⟩ := ih
    obtain ⟨A, hA, pbound⟩ := r.P_bound m hm
    obtain ⟨J, hJ, bbound⟩ := r.B_bound (m + 1) (Nat.le_succ_of_le hm)
    obtain ⟨K, lip⟩ := r.lip (m + 1) (Nat.le_succ_of_le hm)
    -- R will control the two arguments of N at order m+1.
    let R := Rate.X + Rate.const A hA.le * (C * Rate.X + Rate.X)
    refine ⟨Rate.const J hJ.le * C + K.comp R * (Rate.const A hA.le * C) + 1, ?_⟩
    intro D hD Λ hΛ v f hv p hvp hfp u hu hup a ha
    have hp := hvp.nonneg
    have hvp' := hvp.lower (Nat.le_succ _)
    have hfp' := hfp.lower (Nat.le_succ _)
    have hup' := hup.lower (Nat.le_succ _)
    have hU := r.solved hD hΛ hv
    -- First apply the previous estimate to u, and to zero.
    have diff := cmp hD hΛ hv hvp' hfp' hu hup' (ha.lower (Nat.le_succ _))
    have high : HBall m (U Λ v f) (C p * p) := by
      rw [← sub_zero (U Λ v f)]
      exact cmp hD hΛ hv hvp' hfp' (adm_zero r.pos) (HBall.zero_of_nonneg hp)
        (by rw [step_zero r.toBasePair, sub_zero]; exact hfp')
    -- This gives control at the next order for differences of the nonlinear term.
    have hN : HBall (m + 1) (N Λ (v + P (U Λ v f)) - N Λ (v + P u))
        (K (R p) * (A * (C p * a))) := by
      have ha0 : |Λ - Λ| ≤ A * (C p * a) := by
        rw [sub_self, abs_zero]
        exact mul_nonneg hA.le (mul_nonneg (C.nonneg hp) ha.nonneg)
      refine lip hΛ hΛ ha0 (r.near hv hU.adm) (r.near hv hu)
        (hvp'.add (pbound (high.mono (le_add_of_nonneg_right hp))))
        (hvp'.add (pbound (hup'.mono (le_add_of_nonneg_left (mul_nonneg (C.nonneg hp) hp))))) ?_
      rw [add_sub_add_left_eq_sub, ← r.P_sub hU.adm.1 hu.1]
      exact pbound diff
    -- Now use the fixed point equation.
    change HBall _ _ ((J * C p + K (R p) * (A * C p) + 1) * a)
    rw [add_one_mul, ← hU.fixed]
    refine HBall.sub_trans ?_ ha
    rw [step_sub r.toBasePair hU.adm.1 hu.1, add_mul, mul_assoc J, mul_assoc (K _), mul_assoc A]
    exact (bbound (diff.lower hm)).sub' hN

lemma bound (m : ℕ) (hm : 6 ≤ m) :
    ∃ H : Rate, ∀ {D}, D ∈ 𝒟 → ∀ {Λ}, |Λ - Λ₀| ≤ δ → ∀ {v f}, Input v₀ D δ v f →
      ∀ {p}, PairBall (m + 1) v p → HBall m f p → HBall m (U Λ v f) (H p) := by
  obtain ⟨C, post⟩ := r.posterior m hm
  refine ⟨C * Rate.X, ?_⟩
  intro D hD Λ hΛ v f hv p hvp hfp
  rw [← sub_zero (U Λ v f)]
  exact post hD hΛ hv hvp hfp (adm_zero r.pos) (HBall.zero_of_nonneg hfp.nonneg)
    (by rw [step_zero r.toBasePair, sub_zero]; exact hfp)

/-! ### Comparison via defects -/

lemma defect_step (Λ : ℝ) {v f} (hv : Input v₀ D δ v f) {u} (hu : Adm D δ u) :
    defect (N Λ) v f (v + P u) = step (N Λ) P B v f u - (L (P u) + B u) := by
  obtain ⟨b, hb⟩ := r.base
  obtain ⟨_, _, pbound⟩ := r.P_bound 6 le_rfl
  have bv := hv.near.of_sub_right hb
  unfold defect phi step
  rw [L_add (by decide) bv (pbound hu.1)]
  abel

lemma phi_lip (m : ℕ) (hm : 6 ≤ m) :
    ∃ K : Rate, ∀ {Λ Λ'} {v w : Pair} {p a : ℝ},
      |Λ - Λ₀| ≤ δ → |Λ' - Λ₀| ≤ δ → |Λ - Λ'| ≤ a →
      Near v₀ d v → Near v₀ d w →
      PairBall (m + 1) v p → PairBall (m + 1) w p →
      PairBall (m + 1) (v - w) a → HBall m (phi (N Λ) v - phi (N Λ') w) (K p * a) := by
  obtain ⟨C, lip⟩ := r.lip m hm
  obtain ⟨J, hJ, bound⟩ := L_bound m (le_trans (by decide) hm)
  refine ⟨Rate.const J hJ.le + C, ?_⟩
  intro Λ Λ' v w p a hΛ hΛ' haΛ hv hw hvp hwp ha
  unfold phi
  rw [add_sub_add_comm, ← L_sub (by omega) hvp hwp, Rate.add_apply, add_mul]
  exact (bound ha).add' (lip hΛ hΛ' haΛ hv hw (hvp.lower (Nat.le_succ _))
    (hwp.lower (Nat.le_succ _)) (ha.lower (Nat.le_succ _)))

/-- If we vary the input, and for the varied problem we have a candidate close in
correction and in defect, the correction produced by our solver does not change much. -/
lemma stability (m : ℕ) (hm : 6 ≤ m) :
    ∃ S : Rate, ∀ {D}, D ∈ 𝒟 → ∀ {Λ Λ'}, |Λ - Λ₀| ≤ δ → |Λ' - Λ₀| ≤ δ →
      ∀ {v f v' f'}, Input v₀ D δ v f → Input v₀ D δ v' f' →
      ∀ {p a}, PairBall (m + 1) v p → HBall m f p →
        PairBall (m + 1) v' p → HBall m f' p →
      ∀ {z'}, IsSymm z' → PairBall (m + 1) (z' - v' - P (U Λ v f)) a →
        HBall m (defect (N Λ') v' f' z' - defect (N Λ) v f (v + P (U Λ v f))) a →
        PairBall (m + 1) (P (U Λ' v' f') - P (U Λ v f)) (S p * a) := by
  obtain ⟨C, post⟩ := r.posterior m hm
  obtain ⟨A, hA, pbound⟩ := r.P_bound m hm
  obtain ⟨K, lip⟩ := r.phi_lip m hm
  -- Rates: H and J bound u and the correction. R will bound the candidate when a ≤ δ.
  obtain ⟨H, high⟩ := r.bound m hm
  let J := Rate.const A hA.le * H
  let R := Rate.const δ r.pos.le + (Rate.X + J)
  let small := Rate.const A hA.le * (C.comp (Rate.X + H) * (K.comp R + 1))
  let large := (J + J) * Rate.const δ⁻¹ (inv_nonneg.mpr r.pos.le)
  refine ⟨small + large, ?_⟩
  intro D hD Λ Λ' hΛ hΛ' v f v' f' hv hv' p a hvp hfp hvp' hfp' z' hz' ha herr
  have hp := hvp.nonneg
  let u := U Λ v f
  have hup := high hD hΛ hv hvp hfp
  have corr : PairBall (m + 1) (P u) (J p) := pbound hup
  rcases le_total δ a with hbig | hsmall
  · -- Large error: triangle inequality suffices.
    have corr' : PairBall (m + 1) (P (U Λ' v' f')) (J p) := pbound (high hD hΛ' hv' hvp' hfp')
    refine (corr'.sub corr).mono ?_
    calc
      _ = large p * δ := (inv_mul_cancel_right₀ r.pos.ne' _).symm
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (small.nonneg hp)) hbig
        r.pos.le ((small + large).nonneg hp)
  -- Transfer the defect comparison from z' to the test pair w with correction unchanged.
  have hu := (r.solved hD hΛ hv).adm
  let w := v' + P u
  rw [sub_sub] at ha
  have hw := hvp'.add corr
  have nz : Near v₀ d z' := by
    refine ⟨hz', ?_⟩
    rw [← add_sub_cancel δ d]
    exact ((ha.mono hsmall).lower (Nat.le_succ_of_le hm)).sub_trans (r.margin hv' hu).2
  have hz : PairBall (m + 1) z' (R p) := (ha.mono hsmall).of_sub_right hw
  have transfer : HBall m (phi (N Λ') z' - phi (N Λ') w) (K (R p) * a) :=
    lip hΛ' hΛ' (by rw [sub_self, abs_zero]; exact ha.nonneg)
      nz (r.near hv' hu) hz (hw.mono (le_add_of_nonneg_left r.pos.le)) ha
  have defect_diff :
      HBall m (defect (N Λ') v' f' w - defect (N Λ) v f (v + P u)) ((K (R p) + 1) * a) := by
    rw [add_one_mul]
    refine HBall.sub_trans ?_ herr
    unfold defect
    rw [sub_sub_sub_cancel_left]
    exact transfer
  -- But now the defect difference gives exactly the fixed point defect at u
  -- in the varied problem.
  rw [r.defect_step Λ' hv' hu, r.defect_step Λ hv hu, sub_sub_sub_cancel_right,
    (r.solved hD hΛ hv).fixed] at defect_diff
  have le : p ≤ p + H p := le_add_of_nonneg_right (H.nonneg hp)
  rw [← r.P_sub (r.solved hD hΛ' hv').adm.1 hu.1]
  refine (pbound (post hD hΛ' hv' (hvp'.mono le) (hfp'.mono le) hu
    (hup.mono (le_add_of_nonneg_left hp)) defect_diff)).mono ?_
  rw [← mul_assoc (C _), ← mul_assoc A]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (large.nonneg hp)) ha.nonneg

lemma corr_zero {v} (hD : D ∈ 𝒟) (hΛ : |Λ - Λ₀| ≤ δ) (hv : Input v₀ D δ v 0) : P (U Λ v 0) = 0 := by
  have hu : U Λ v 0 = 0 := by
    have low := (r.solved hD hΛ hv).low (a := 0) (adm_zero r.pos)
      (by rw [step_zero r.toBasePair, sub_zero]; exact HBall.zero)
    rw [mul_zero, sub_zero] at low
    exact low.eq_zero
  rw [hu]
  exact p_zero r.toBasePair

lemma estimates (m : ℕ) (hm : 6 ≤ m) :
    ∃ C, Estimates N Λ₀ v₀ 𝒟 δ (fun Λ v f => P (U Λ v f)) m C := by
  obtain ⟨S, stab⟩ := r.stability m hm
  obtain ⟨K, lip⟩ := r.phi_lip m hm
  obtain ⟨A, hA, pbound⟩ := r.P_bound m hm
  obtain ⟨H, high⟩ := r.bound m hm
  let R := Rate.X + Rate.const A hA.le * H
  let J := K + K.comp R
  let C := S * (J + 1)
  have le {p} (hp : 0 ≤ p) : S p ≤ C p :=
    le_mul_of_one_le_right (S.nonneg hp) (le_add_of_nonneg_left (J.nonneg hp))
  -- For Lipschitz dependence test with unchanged correction.
  have diff {D} (hD : D ∈ 𝒟) {Λ Λ'} (hΛ : |Λ - Λ₀| ≤ δ) (hΛ' : |Λ' - Λ₀| ≤ δ)
      {v f v' f'} (hv : Input v₀ D δ v f)
      (hv' : Input v₀ D δ v' f') {p a}
      (hvp : PairBall (m + 1) v p) (hfp : HBall m f p)
      (hvp' : PairBall (m + 1) v' p) (hfp' : HBall m f' p)
      (haΛ : |Λ' - Λ| ≤ a)
      (ha : PairBall (m + 1) (v' - v) a) (ha' : HBall m (f' - f) a) :
      PairBall (m + 1) (P (U Λ' v' f') - P (U Λ v f)) ((1 + C p) * a) := by
    have nv : Near v₀ d v := ⟨hv.symm, (hv.near.mono r.le).lower (by decide)⟩
    have nv' : Near v₀ d v' := ⟨hv'.symm, (hv'.near.mono r.le).lower (by decide)⟩
    suffices PairBall (m + 1) (P (U Λ' v' f') - P (U Λ v f)) (S p * (J p * a + a)) by
      rw [← add_one_mul, ← mul_assoc] at this
      exact this.mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ha.nonneg)
    have hu := (r.solved hD hΛ hv).adm
    refine stab hD hΛ hΛ' hv hv' hvp hfp hvp' hfp' (r.near hv' hu).1 ?_ ?_
    · rw [add_sub_cancel_left, sub_self]
      exact PairBall.zero_of_nonneg
        (add_nonneg (mul_nonneg (J.nonneg hvp.nonneg) ha.nonneg) ha.nonneg)
    · have corr := pbound (high hD hΛ hv hvp hfp)
      unfold defect
      rw [sub_sub_sub_comm, add_sub_add_comm, add_sub_right_comm]
      change HBall _ _ ((K p + K (R p)) * a + a)
      rw [add_mul]
      refine ((lip hΛ' hΛ haΛ nv' nv hvp' hvp ha).sub' ?_).add' ha'
      refine lip hΛ' hΛ haΛ (r.near hv' hu) (r.near hv hu) (hvp'.add corr) (hvp.add corr) ?_
      rwa [add_sub_add_right_eq_sub]
  refine ⟨1 + C, ?_, diff, ?_⟩
  · -- Compare to the solution for zero source.
    intro D hD Λ hΛ v f hv p a hvp hfp ha
    have h0 : Input v₀ D δ v 0 :=
      ⟨hv.symm, hv.near, HBall.zero_of_nonneg r.pos.le, by rw [support_zero]; exact empty_subset _⟩
    have cmp := diff (a := a) hD hΛ hΛ h0 hv hvp (HBall.zero_of_nonneg hfp.nonneg) hvp hfp
      (by rw [sub_self, abs_zero]; exact ha.nonneg)
      (by rw [sub_self]; exact PairBall.zero_of_nonneg ha.nonneg) (by rw [sub_zero]; exact ha)
    rw [r.corr_zero hD hΛ h0, sub_zero] at cmp
    exact cmp
  · intro D hD Λ Λ' hΛ hΛ' v f v' f' hv hv' p a hvp hfp hvp' hfp' z' hz' ha ha'
    have cmp := stab hD hΛ hΛ' hv hv' hvp hfp hvp' hfp' hz' ha ha'
    rw [← sub_sub, Rate.add_apply, Rate.one_apply, add_mul, one_mul]
    exact ha.sub_trans (cmp.sub_swap.mono (mul_le_mul_of_nonneg_right (le hvp.nonneg) ha.nonneg))

lemma solution (ho : Operator N T Λ₀ v₀) (hc : ∀ D ∈ 𝒟, IsClosed D) :
    Solution N Λ₀ v₀ 𝒟 E δ (fun Λ v f => P (U Λ v f)) where
  triangular {D D'} hD hD' {Λ} hΛ _ _ _ _ hv hv' sv sf := by
    have hx := r.solved hD hΛ hv
    have hy := r.solved hD hΛ hv'
    rw [← r.P_sub hx.adm.1 hy.adm.1]
    refine (r.spec hD' (hx.adm.1.sub' hy.adm.1) (hx.triangular hy ?_)).1
    intro u w hu hw s
    have spec := r.spec hD' (hu.1.sub' hw.1) s
    unfold step
    rw [add_sub_add_comm, sub_sub_sub_comm, ← r.B_sub hu.1 hw.1]
    refine (support_add ..).trans (union_subset sf
      ((support_sub ..).trans (union_subset spec.2.1 ?_)))
    rw [sub_sub_sub_comm]
    refine (support_sub ..).trans
      (union_subset (ho.locality (hc _ hD') ?_) (ho.locality (hc _ hD') sv))
    rw [add_sub_add_comm, ← r.P_sub hu.1 hw.1]
    exact (support_add ..).trans (union_subset sv spec.1)
  symm hD _ hΛ _ _ hv := r.P_symm (r.solved hD hΛ hv).adm.1
  support hD _ hΛ _ _ hv := (r.spec hD (r.solved hD hΛ hv).adm.1 (r.solved hD hΛ hv).adm.2).1
  eqn {D} hD {Λ} hΛ {v f} hv x hx := by
    have hu := (r.solved hD hΛ hv).adm
    have eqn := congrFun (r.defect_step Λ hv hu) x
    rw [(r.solved hD hΛ hv).fixed, defect, Pi.sub_apply, Pi.sub_apply,
      (r.spec hD hu.1 hu.2).2.2 hx, sub_self] at eqn
    exact (sub_eq_zero.mp eqn).symm
  estimate := r.estimates

end Ready

/-- Version of `solve` retaining the fixed-point solutions (for instance, to track a
finite-dimensional defect). -/
public theorem solveData {b : ℝ} (hb : PairBall 7 v₀ b)
    (ho : Operator N T Λ₀ v₀) (hc : ∀ D ∈ 𝒟, IsClosed D)
    (hp : Parametrix T 𝒟 E (1 / 4) P B) :
    ∃ δ > 0, ∃ U : ℝ → Pair → Source → Source,
      Solution N Λ₀ v₀ 𝒟 E δ (fun Λ v f => P (U Λ v f)) ∧
      ∀ {D}, D ∈ 𝒟 → ∀ {Λ}, |Λ - Λ₀| ≤ δ → ∀ {v f}, Input v₀ D δ v f →
        Solves D δ (step (N Λ) P B v f) (U Λ v f) := by
  obtain ⟨_, δ, _, r⟩ := prepare hb ho hc hp
  exact ⟨δ, r.pos, _, r.solution ho hc, r.solved⟩

/-- Given an approximate right inverse for the linearized problem with appropriate gain
bounds, we can solve the semilinear problem. -/
public theorem solve {b : ℝ} (hb : PairBall 7 v₀ b)
    (ho : Operator N T Λ₀ v₀) (hc : ∀ D ∈ 𝒟, IsClosed D)
    (hp : Parametrix T 𝒟 E (1 / 4) P B) :
    ∃ δ > 0, ∃ corr, Solution N Λ₀ v₀ 𝒟 E δ corr := by
  obtain ⟨δ, hδ, _, h, -⟩ := solveData hb ho hc hp
  exact ⟨δ, hδ, _, h⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Contract
