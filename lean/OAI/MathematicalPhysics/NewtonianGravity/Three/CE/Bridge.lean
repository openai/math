module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Drift
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.ResetSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
import OAI.MathematicalPhysics.NewtonianGravity.PowerBound
import OAI.MathematicalPhysics.NewtonianGravity.Three.Entire
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.NCReal
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Expand
import OAI.MathematicalPhysics.NewtonianGravity.NC.PairsNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.DerivativeAnalytic

/-!
# From through paths to nominal trails

## Control in through-path windows

* Pass component-wise bounds on lifts in a complex rectangle to `ABound`
  along an analytic chart. In calibrated laboratory parameters this gives
  `Controlled` in level gauge.
* In a `Window`, all lifts are good; contacts are bounded by telescoping
  from an anchor (`eventually_contacts`).
* Formulas for each index of `convert`: pointwise regularity and readout
  in the inner half of the laboratory parameter domain, traversal of the
  nominal slots (with bias), membership in slot regions.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE

open Metric Filter Two Final

variable {d : ℕ} {A : CB.Alphabet d} {E : CB.Engine A}
  {l : Lab E} {k : Knobs} {n : ℕ}
  {p : Macro.StrictPath E} {i : ℕ} {u v : ℝ}

/-! ### Bounds on one lift -/

section Chart

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {r B : ℝ} {x : X} {M : Lift d ℂ}

namespace Bridge

open Cplx

private theorem ab_chart {z : X → PC d}
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {f : Pairs d ℝ → Y} {φ : Pairs d ℂ → Z}
    {b : CModel Y Z} (h : Entire Pairs.model b f φ)
    (hq : ABound r (fun y => (z y).1) x u)
    (hp : ABound r (fun y => (z y).2) x v)
    (hb : ∀ a ∈ rect u v, ‖φ a‖ ≤ B) :
    ABound r (fun y => f ((pairsPC d).symm (z y))) x B := by
  let g i := Cplx.extend (fun y => (pairsPC d).symm (z y) i)
  have hg i : HolBound r (g i) (ofReal x) (Sum.elim (fun _ => u) (fun _ => v) i) := by
    cases i with
    | inl i => exact hq.apply i
    | inr i => exact hp.apply i
  let w (y : Cplx X) (i) := CModel.scalar (g i y)
  have hw (y) : w (ofReal y) = Pairs.model.inc ((pairsPC d).symm (z y)) := by
    funext i
    unfold w g
    rw [Cplx.extend_ofReal]
    rfl
  apply ABound.of_hol (g := b.symm ∘ (φ ∘ w))
  · constructor
    · intro y hy
      have hw' : AnalyticAt ℂ w y := analyticAt_pi_iff.mpr fun i =>
        (CModel.scalar.analyticAt _).comp ((hg i).analytic y hy)
      have hφ : AnalyticAt ℂ φ (w y) :=
        DifferentiableOn.analyticAt_banach h.diff.differentiableOn univ_mem
      exact (b.symm.analyticAt _).comp (hφ.comp hw')
    · intro y hy
      apply (b.symm.norm_map _).trans_le
      exact hb _ ⟨fun i =>
          (CModel.scalar.norm_map _).trans_le ((hg (.inl i)).bound y hy),
        fun i => (CModel.scalar.norm_map _).trans_le ((hg (.inr i)).bound y hy)⟩
  · intro y _
    rw [Function.comp_apply, Function.comp_apply, hw, h.match_real]
    exact b.symm_apply_apply _

theorem ab_pairsPC {f : X → Pairs d ℝ} (h : ABound r f x B) :
    ABound r (fun y => pairsPC d (f y)) x B := by
  rcases le_or_gt r 0 with hr | hr
  · unfold ABound
    constructor <;> rw [ball_eq_empty.mpr hr] <;> exact fun _ h => h.elim
  have hB := h.nonneg hr
  change ABound r (fun y => (fun i => f y (.inl i), fun i => f y (.inr i))) x B
  exact ab_pair (ABound.pi hB (fun i => h.apply (.inl i)))
    (ABound.pi hB (fun i => h.apply (.inr i)))

theorem ab_f (hM : M.Good) (s) {c : X → Loc d}
    (hq : ABound r (fun y => (c y).2.1) x u)
    (hp : ABound r (fun y => (c y).2.2) x v)
    (hb : ∀ a ∈ rect u v, ‖M.f a‖ ≤ B) :
    ABound r (fun y => (M.arr s).f (c y)) x B :=
  ab_pairsPC (ab_chart (z := fun y => (c y).2) hM.entire_f hq hp hb)

theorem ab_cot (hM : M.Good) {z : X → PC d}
    (hq : ABound r (fun y => (z y).1) x u)
    (hp : ABound r (fun y => (z y).2) x v)
    (hb : ∀ a ∈ rect u v, ‖M.cot a‖ ≤ B) :
    ABound r (fun y => M.realPart.cot ((pairsPC d).symm (z y))) x B :=
  ab_chart hM.entire_cot hq hp hb

end Bridge

open Bridge

/-- Rectangular bounds give control along an analytic chart. -/
theorem Calm.control_arr {c : X → Loc d} (h : Calm l k n) (hM : M.Good)
    (ha : ABound r (fun y => (c y).1 - l.ref) x (l.rad / 2))
    (hq : ABound r (fun y => (c y).2.1) x u)
    (hp : ABound r (fun y => (c y).2.2) x v)
    (hf : ∀ a ∈ rect u v, ‖M.f a‖ ≤ B)
    (hc : ∀ a ∈ rect u v, ‖M.cot a‖ ≤ B) :
    Controlled (l.g n) (M.arr (l.s n)) c x r B := by
  have hi {y} (hy : y ∈ ball x r) : dist (c y).1 l.ref ≤ l.rad / 2 :=
    (dist_eq_norm ..).trans_le (ha.bound y hy)
  refine ⟨fun _ hy => hM.reg_arr (h.good (hi hy)), ?_⟩
  let a (y) := (c y).1
  have hb := ab_cot (z := fun y => (c y).2) hM hq hp hc
  refine (ab_pair (ab_f (c := c) hM (l.s n) hq hp hf)
    ((ab_pair ((h.scale_comp (a := a) ha).mul hb).neg
      ((h.sj_comp (a := a) ha).mul hb)).mono (one_mul _).le)).congr ?_
  intro y hy
  exact Prod.ext rfl (Prod.ext rfl (hM.yaw_arr (h.scale_diff (hi hy)) _))

end Chart

namespace Bridge

/-! ### Good lifts, bounded contacts -/

private theorem slot_good (he : E.Spec) (t) : (E.score.slot t).act.Good :=
  (he.score.slots t).kick.good

theorem Window.good (h : Window k n p u v) (he : E.Spec) (hi : i ≤ p.len) :
    (p.loc i).Good := by
  rcases h.anchor with ha | ha
  · induction i with
    | zero => exact ha.1
    | succ i ih =>
      rw [h.on.step i hi]
      exact (slot_good he _).mul (ih (Nat.le_of_succ_le hi))
  · induction hi using Nat.decreasingInduction with
    | self => exact ha.1
    | of_succ i hi ih =>
      have h' := ((slot_good he (p.tag i)).inv).mul ih
      rwa [h.on.step i hi, inv_mul_cancel_left] at h'

private theorem chain (f : ℕ → ℂ) (N) {C M : ℝ} (hC : 0 ≤ C)
    (hs : ∀ j < N, dist (f j) (f (j + 1)) ≤ C)
    (ha : ‖f 0‖ ≤ M ∨ ‖f N‖ ≤ M) (hi : i ≤ N) :
    ‖f i‖ ≤ M + 2 * (N * C) := by
  have pref j (hj : j ≤ N) : dist (f 0) (f j) ≤ N * C :=
    calc
      _ ≤ ∑ a ∈ Finset.range j, dist (f a) (f (a + 1)) := dist_le_range_sum_dist f j
      _ ≤ ∑ _ ∈ Finset.range j, C :=
        Finset.sum_le_sum fun _ ha => hs _ ((Finset.mem_range.mp ha).trans_le hj)
      _ = j * C := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hC
  rcases ha with ha | ha
  · est [pref i hi, ha]
  · est [pref i hi, pref N le_rfl, ha]

/-- Contact bound for all slots in all windows, from path lengths. -/
@[expose] def Contacts (E : CB.Engine A) (k : Knobs) (n : ℕ) : Prop :=
  ∀ ⦃p : Macro.StrictPath E⦄ ⦃u v⦄, Window k n p u v →
    ∀ i ≤ p.len, ∀ z ∈ rect u v, ‖(p.loc i).cot z‖ ≤ scaleL n ^ k.lo 30350

theorem eventually_contacts (he : E.Spec) (k : Knobs) [k.Strong] :
    ∀ᶠ n in atTop, Contacts E k n := by
  choose c hc using fun t => (he.score.slots t).compact.exists_bound_of_continuousOn
    (slot_good he t).toExact.cot.continuous.continuousOn
  obtain ⟨D, hD⟩ := Finite.exists_le c
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  let s := k.lo 31400
  have hs : 0 < s := k.lo_pos _
  filter_upwards [big hs 2, big hs ‖C‖, eventually_gt_atTop 0] with n h2 hC' hn
  have hb : PowBase (scaleL n) s := ⟨one_lt_pow₀ one_lt_two hn.ne', h2⟩
  intro p u v h i hi z hz
  let f j := (p.loc j).cot z
  have ha : ‖f 0‖ ≤ scaleL n ^ k.lo 30400 ∨ ‖f p.len‖ ≤ scaleL n ^ k.lo 30400 :=
    h.anchor.imp (fun h => h.2 z hz) (fun h => h.2 z hz)
  have step (j) (hj : j < p.len) : dist (f j) (f (j + 1)) ≤ C := by
    unfold f
    rw [h.on.step j hj, Lift.cot_mul, dist_comm, dist_eq_norm, add_sub_cancel_left]
    exact (hc _ _ (h.on.mem j hj z hz)).trans ((hD _).trans (le_max_left _ _))
  apply (chain f _ hC step ha hi).trans
  have hl : ‖(p.len : ℝ)‖ ≤ scaleL n ^ s := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact h.length
  power_bound hb [hC', hl]
  cost

/-! ### Conversion formulas -/

@[expose] def slotIndex (fwd : Bool) (n i : ℕ) := bif fwd then i else n - (i + 1)

@[expose] def locIndex (fwd : Bool) (n i : ℕ) := bif fwd then i else n - i

theorem slotIndex_lt (fwd) (hi : i < n) : slotIndex fwd n i < n := by
  cases fwd
  · exact Nat.sub_lt (Nat.zero_le _ |>.trans_lt hi) (Nat.succ_pos _)
  · exact hi

theorem locIndex_le (fwd) (hi : i ≤ n) : locIndex fwd n i ≤ n := by
  cases fwd
  · exact Nat.sub_le ..
  · exact hi

-- Explicit signatures for predictable argument order.
section
variable (lab : Lab E) (fwd : Bool) (m : ℕ) (q : Macro.StrictPath E)

theorem convert_len : (convert lab fwd m q).len = q.len := rfl

theorem convert_tag (i) :
    (convert lab fwd m q).tag i = .inl (q.tag (slotIndex fwd q.len i)) := rfl

theorem convert_loc (i) :
    (convert lab fwd m q).loc i =
      drift lab fwd m i * (q.loc (locIndex fwd q.len i)).arr (lab.s m) := rfl

theorem convert_f (i x) :
    ((convert lab fwd m q).loc i).f x =
      ((q.loc (locIndex fwd q.len i)).arr (lab.s m)).f x := by
  rw [convert_loc, f_mul, drift_f, Arr.snd_eval]

theorem convert_start :
    (convert lab fwd m q).start = (bif fwd then q.start else q.stop).arr (lab.s m) := by
  rw [Trail.start, convert_loc, drift_zero, one_mul]
  cases fwd <;> rfl

theorem convert_stop :
    (convert lab fwd m q).stop =
      drift lab fwd m q.len * (bif fwd then q.stop else q.start).arr (lab.s m) := by
  rw [Trail.stop, convert_loc, convert_len, locIndex, Nat.sub_self]
  cases fwd <;> rfl

end

variable {x : Loc d}

theorem Window.convert_reg (h : Window k n p u v) (he : E.Spec) (hc : Calm l k n)
    (hx : dist x.1 l.ref ≤ l.rad / 2) (fwd : Bool) (hi : i ≤ p.len) :
    ((convert l fwd n p).loc i).Reg (l.g n) (l.g n) x := by
  rw [convert_loc]
  refine Arr.Reg.mul ?_ ((h.good he (locIndex_le _ hi)).reg_arr (hc.good hx))
  exact hc.drift_reg (by rw [Arr.fst_eval]; exact hx) _ _

/-- Render one prefix, from its reduced coordinate and contact value. -/
@[expose] def render (l : Lab E) (fwd : Bool) (n i : ℕ) (a : Param) (z : Pairs d ℝ) (t : ℝ) :
    PC d × ℝ × ℝ :=
  (pairsPC d z, -(l.s n a * t) + signed fwd i * l.bias n a,
    sj l n a * t - signed fwd i * bj l n a)

theorem Window.convert_readout (h : Window k n p u v) (he : E.Spec) (hc : Calm l k n)
    (hx : dist x.1 l.ref ≤ l.rad / 2) (fwd : Bool) (hi : i ≤ p.len) :
    readout (l.g n) ((convert l fwd n p).loc i) x =
      let z := (pairsPC d).symm x.2
      let m := (p.loc (locIndex fwd p.len i)).realPart
      render l fwd n i x.1 (m.f z) (m.cot z) := by
  let M := p.loc (locIndex fwd p.len i)
  have hg : M.Good := h.good he (locIndex_le _ hi)
  have hr := hg.reg_arr (x := x) (hc.good hx)
  have hx' : dist ((M.arr (l.s n)).eval x).1 l.ref ≤ l.rad / 2 := hx
  rw [readout, convert_f, convert_loc, (hc.drift_reg hx' fwd i).yaw_mul hr,
    hg.yaw_arr (hc.scale_diff hx), hc.drift_yaw hx', Arr.K_mul, drift_K]
  simp only [render, sub_eq_add_neg]
  rfl

/-! ### Traversal of nominal slots -/

private theorem locIndex_rev (hi : i < n) :
    locIndex false n i = slotIndex false n i + 1 := by
  change n - i = n - (i + 1) + 1
  omega

private theorem Window.slot_step (h : Window k n p u v) (he : E.Spec)
    (s) (fwd : Bool) (hi : i < p.len) :
    (p.loc (locIndex fwd p.len (i + 1))).arr s =
      Lab.orient fwd ((E.score.slot (p.tag (slotIndex fwd p.len i))).act.arr s) *
      (p.loc (locIndex fwd p.len i)).arr s := by
  have forward (j) (hj : j < p.len) :
      (p.loc (j + 1)).arr s =
        (E.score.slot (p.tag j)).act.arr s * (p.loc j).arr s := by
    rw [h.on.step j hj, Lift.arr_mul s (slot_good he _).real (h.good he hj.le).real]
  cases fwd
  · rw [locIndex_rev hi, forward _ (slotIndex_lt false hi)]
    exact (inv_mul_cancel_left ..).symm
  · exact forward i hi

private theorem nominal_eq (l : Lab E) (fwd) (t n) :
    l.nominal fwd t n =
      drift l fwd n 1 * Lab.orient fwd ((E.score.slot t).act.arr (l.s n)) := by
  cases fwd
  · rw [(drift_commute _ _ _ _ _).eq, drift_one]
    exact mul_inv_rev ..
  · rw [drift_one]
    rfl

theorem Window.convert_step (h : Window k n p u v) (he : E.Spec) (l : Lab E)
    (fwd : Bool) (hi : i < p.len) :
    (convert l fwd n p).loc (i + 1) =
      l.nominal fwd (p.tag (slotIndex fwd p.len i)) n * (convert l fwd n p).loc i := by
  have add : drift l fwd n (i + 1) = drift l fwd n 1 * drift l fwd n i := by
    rw [Nat.add_comm, drift_add]
  rw [convert_loc, convert_loc, add, h.slot_step he _ fwd hi,
    mul_assoc, (drift_commute _ _ _ i _).left_comm, nominal_eq, mul_assoc]

/-- Embed real offsets in strict-path coordinates. -/
@[expose] def embed (z : PC d) (i : Axis d) : ℂ :=
  (((pairsPC d).symm z i : ℝ) : ℂ)

theorem embed_mem {z : PC d} (hq : ‖z.1‖ ≤ u) (hp : ‖z.2‖ ≤ v) :
    embed z ∈ rect u v := by
  constructor <;> intro i <;> rw [embed, Complex.norm_real]
  · exact (norm_le_pi_norm z.1 i).trans hq
  · exact (norm_le_pi_norm z.2 i).trans hp

theorem embed_arr {M : Lift d ℂ} (hM : M.Real) (s) (x) :
    embed ((M.arr s).f x) = M.f (embed x.2) := by
  ext i : 1
  rw [embed, Lift.arr_f, (pairsPC d).symm_apply_apply]
  exact congrFun (hM.rel.f _).symm i

theorem Window.convert_region (h : Window k n p u v) (he : E.Spec) (l : Lab E)
    (fwd : Bool) (hi : i < p.len) (hx : embed x.2 ∈ rect u v) :
    ((convert l fwd n p).loc i).f x ∈
      Lab.region fwd (p.tag (slotIndex fwd p.len i)) := by
  let t := p.tag (slotIndex fwd p.len i)
  change embed (((convert l fwd n p).loc i).f x) ∈
    (bif fwd then (E.score.slot t).dom else (E.score.slot t).image)
  unfold t
  rw [convert_f, embed_arr (h.good he (locIndex_le fwd hi.le)).real]
  cases fwd
  · have hj := slotIndex_lt false hi
    rw [locIndex_rev hi, h.on.step _ hj]
    exact ⟨_, h.on.mem _ hj _ hx, rfl⟩
  · exact h.on.mem i hi _ hx

end Bridge
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE

end

/-!
## Access to through paths

We provide prediction lemmas by exact `RunsR` statements in arbitrary mode.
In particular, we can evaluate the converted path at varying indices on a
window. Keeping the mode lets us chain with other predictions by controlling
the error from approximate inputs separately.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE

open Filter Metric NC Two Final

variable {α : Type} {C : Ctx α} {m : NC.Mode} {d : ℕ}

/-! ### Readouts, general -/

variable {g g₁ g₂ : α → Prim d} {a b : α → Arr d} {x : α → Loc d}

theorem runs_eval (hx : RunsR m C x)
    (ha : RunsR m C (fun i => readout (g i) (a i) (x i))) :
    RunsR m C (fun i => (a i).eval (x i)) :=
  hx.fst.pair ha.fst

theorem runs_readout_mul
    (hb : RunsR m C (fun i => readout (g₂ i) (b i) ((a i).eval (x i))))
    (ha : RunsR m C (fun i => readout (g₁ i) (a i) (x i)))
    (rb : ∀ᶠ i in C.l, (b i).Reg (g₁ i) (g₂ i) ((a i).eval (x i)))
    (ra : ∀ᶠ i in C.l, (a i).Reg (g i) (g₁ i) (x i)) :
    RunsR m C (fun i => readout (g₂ i) (b i * a i) (x i)) :=
  ((RunsR.zero.pair ha.snd).add hb).congr
    ((rb.and ra).mono fun _ h => (readout_mul h.1 h.2).symm)

theorem runs_pau {z} (hz : RunsR m C z) :
    RunsR m C (fun i => pau (d := d) (z i)) := by
  have hh : RunsR m C (fun _ => (1 / 2 : ℝ)) := by nc
  refine (hh.mul (Pairs.runs_pq hz.pairsPC_symm hz.pairsPC_symm)).congr ?_
  apply Eventually.of_forall
  intro i
  dsimp only
  rw [pau, ← bil_zero_pairsPC, (pairsPC d).apply_symm_apply]

theorem runs_signed (fwd) {n} (hn : Runs m C n) :
    RunsR m C (fun i => signed fwd (n i)) := by
  cases fwd
  · exact (RunsR.real_natCast hn).neg
  · exact RunsR.real_natCast hn

/-! ### Laboratory scalar data and common frame changes -/

theorem moderate_scaleL (c : ℝ) :
    Moderate C (fun i => scaleL (C.n i) ^ c) := by
  have h1 (n) : 1 ≤ scaleL n := one_le_pow₀ one_le_two
  obtain ⟨n, hn⟩ := exists_nat_gt c
  exact ((Moderate.two_pow IsPoly.self).pow (IsPoly.const n)
    (Eventually.of_forall fun _ => zero_le_one.trans (h1 _))).mono
    (Eventually.of_forall fun _ =>
      (Real.rpow_le_rpow_of_exponent_le (h1 _) hn.le).trans_eq (Real.rpow_natCast ..))

variable {A : CB.Alphabet d} {E : CB.Engine A} {l : Lab E} {k : Knobs}

section

variable (hl : l.Good k) (ht : Tendsto C.n C.l atTop)
include hl ht

section

variable {p : α → Param} (hp : RunsR m C p)
    (hi : ∀ᶠ i in C.l, dist (p i) l.ref ≤ l.rad / 2)
include hp hi

private theorem runs_scalar {M : ℕ → ℝ} {f : ℕ → Param → ℝ}
    (hf : Lab.Parallel (fun _ => l.params) f)
    (hM : Moderate C (fun i => M (C.n i)))
    (hb : ∀ {n}, Calm l k n → ABound (3 * l.rad / 4) (f n) l.ref (M n)) :
    RunsR m C (fun i => f (C.n i) (p i)) ∧
    RunsR m C (fun i => fderiv ℝ (f (C.n i)) (p i) ej) := by
  have ha : RunsROn .nc C (fun i => f (C.n i)) (fun _ => l.params) := by
    intro β D q e y hy hy'
    have ht' : Tendsto D.n D.l atTop :=
      (ht.comp e.tendsto).congr e.n
    exact (hf ht' hy hy').congr (Eventually.of_forall fun j =>
      congrArg (fun n => f n (y j)) (e.n j).symm)
  have hg : Guarded C (fun _ => l.rad / 4) := Guarded.const (by est [hl.rad])
  have hb' : ∀ᶠ i in C.l, ball (p i) (l.rad / 4) ⊆ l.params ∧
      ABound (l.rad / 4) (f (C.n i)) (p i) (M (C.n i)) := by
    filter_upwards [hi, ht.eventually hl.calm] with i hp hc
    exact ⟨(ball_subset_ball' (by est [hp, hl.rad])).trans ball_subset_closedBall,
      (hb hc).move (by est [hp])⟩
  have he : RunsR m C (fun _ => ej) := RunsR.one.pair .zero
  exact ⟨hp.eval_analytic ha hg hM hb',
    (hp.fderiv_analytic_nc ha hg hM hb').clm_apply he⟩

theorem runs_scale : RunsR m C (fun i => l.s (C.n i) (p i)) :=
  (runs_scalar hl ht hp hi hl.predict.scale (.const 1) Calm.scale).1

theorem runs_bias : RunsR m C (fun i => l.bias (C.n i) (p i)) :=
  (runs_scalar hl ht hp hi hl.predict.bias (moderate_scaleL _) Calm.bias).1

theorem runs_sj : RunsR m C (fun i => sj l (C.n i) (p i)) :=
  (runs_scalar hl ht hp hi hl.predict.scale (.const 1) Calm.scale).2

theorem runs_bj : RunsR m C (fun i => bj l (C.n i) (p i)) :=
  (runs_scalar hl ht hp hi hl.predict.bias (moderate_scaleL _) Calm.bias).2

end

theorem runs_drift (fwd) {n} (hn : Runs m C n) (hx : RunsR m C x)
    (hi : ∀ᶠ i in C.l, dist (x i).1 l.ref ≤ l.rad / 2) :
    RunsR m C (fun i =>
      readout (l.g (C.n i)) (drift l fwd (C.n i) (n i)) (x i)) := by
  have hj := runs_signed fwd hn
  refine (hx.snd.pair ((hj.mul (runs_bias hl ht hx.fst hi)).pair
    (hj.mul (runs_bj hl ht hx.fst hi)).neg)).congr ?_
  filter_upwards [hi, ht.eventually hl.calm] with i hi hc
  rw [readout, drift_f, drift_K, hc.drift_yaw hi]

theorem runs_unit {h : α → ℝ} (hs : RunsR m C h) (hh : ∀ᶠ i in C.l, h i ≠ 0)
    (hx : RunsR m C x)
    (hi : ∀ᶠ i in C.l, dist (x i).1 l.ref ≤ l.rad / 2) :
    RunsR m C (fun i =>
      readout (l.g (C.n i)) (unit d (l.s (C.n i)) (h i)) (x i)) := by
  have hf := hs.smul hx.snd
  have hp := runs_pau hf
  refine (hf.pair (((runs_scale hl ht hx.fst hi).mul hp).pair
    ((runs_sj hl ht hx.fst hi).neg.mul hp))).congr ?_
  filter_upwards [hi, ht.eventually hl.calm, hh] with i hi hc hh
  rw [readout, unit_f _ hh, unit_K, unit_yaw hh (hc.scale_diff hi), sj]

theorem runs_unit_inv {h : α → ℝ} (hs : RunsR m C (fun i => (h i)⁻¹)) (hh : ∀ᶠ i in C.l, h i ≠ 0)
    (hx : RunsR m C x)
    (hi : ∀ᶠ i in C.l, dist (x i).1 l.ref ≤ l.rad / 2) :
    RunsR m C (fun i => readout (symmetric d (hScale (l.s (C.n i)) (h i)))
      (unit d (l.s (C.n i)) (h i))⁻¹ (x i)) := by
  have hp := runs_pau hx.snd
  refine ((hs.smul hx.snd).pair (((runs_scale hl ht hx.fst hi).mul hp).neg.pair
    ((runs_sj hl ht hx.fst hi).mul hp))).congr ?_
  filter_upwards [hi, ht.eventually hl.calm, hh] with i hi hc hh
  rw [readout, unit_inv_f _ hh, unit_inv_K _ hh, unit_inv_yaw hh (hc.good hi), sj]

theorem runs_arr {M : α → Lift d ℂ} (hM : RunsLift m C M)
    (hg : ∀ᶠ i in C.l, (M i).Good) (hx : RunsR m C x)
    (hi : ∀ᶠ i in C.l, dist (x i).1 l.ref ≤ l.rad / 2) :
    RunsR m C (fun i =>
      readout (l.g (C.n i)) ((M i).arr (l.s (C.n i))) (x i)) := by
  have hz := hx.snd.pairsPC_symm
  have hr := hg.mono fun _ hi => hi.real
  have hc := hM.real_cot hz hr
  refine ((hM.real_f hz hr).pairsPC.pair (((runs_scale hl ht hx.fst hi).mul hc).neg.pair
    ((runs_sj hl ht hx.fst hi).mul hc))).congr ?_
  filter_upwards [hi, ht.eventually hl.calm, hg] with i hi hc' hg
  rw [readout, Lift.arr_f, Lift.arr_K, hg.yaw_arr (hc'.scale_diff hi), sj]

end

/-! ### Path indices -/

namespace Bridge

variable {p : α → Macro.StrictPath E} {i : α → ℕ}

theorem access_tag (l : Lab E) (fwd : Bool)
    (hp : Macro.RunsPath m C p) (hi : Runs .nc C i)
    (hb : ∀ᶠ a in C.l, i a < (p a).len) :
    Runs m C (fun a => (convert l fwd (C.n a) (p a)).tag (i a)) := by
  have hj : Runs .nc C (fun a => slotIndex fwd (p a).len (i a)) := by
    cases fwd
    · exact hp.len.sub (hi.add (.const _))
    · exact hi
  exact (hp.tag_at hj (hb.mono fun _ => slotIndex_lt _)).inl

/-- Exact access to converted prefix readouts. The window hypothesis supplies
goodness of prefix lifts; we need no bound on the reduced input. -/
theorem access (he : E.Spec) (hl : l.Good k) (fwd : Bool)
    (ht : Tendsto C.n C.l atTop)
    (hp : Macro.RunsPath m C p) (hi : Runs .nc C i)
    (hx : RunsR m C x)
    (good : ∀ᶠ a in C.l, i a ≤ (p a).len ∧
      dist (x a).1 l.ref ≤ l.rad / 2 ∧ ∃ u v, Window k (C.n a) (p a) u v) :
    RunsR m C (fun a =>
      readout (l.g (C.n a)) ((convert l fwd (C.n a) (p a)).loc (i a)) (x a)) := by
  let M (a) := (p a).loc (locIndex fwd (p a).len (i a))
  have hj : Runs .nc C (fun a => locIndex fwd (p a).len (i a)) := by
    cases fwd
    · exact hp.len.sub hi
    · exact hi
  have hM : RunsLift m C M :=
    hp.loc_at hj (good.mono fun _ h => locIndex_le _ h.1)
  have hg : ∀ᶠ a in C.l, (M a).Good := by
    filter_upwards [good] with _ ⟨hb, _, u, v, h⟩
    exact h.good he (locIndex_le _ hb)
  have hd := good.mono fun _ h => h.2.1
  have ha := runs_arr hl ht hM hg hx hd
  have hb := runs_drift hl ht fwd hi.up (runs_eval hx ha) hd
  refine runs_readout_mul (g := fun a => l.g (C.n a)) hb ha ?_ ?_
  · filter_upwards [hd, ht.eventually hl.calm] with _ hd hc
    apply hc.drift_reg; exact hd
  · filter_upwards [hd, ht.eventually hl.calm, hg] with _ hd hc hg
    exact hg.reg_arr (hc.good hd)

end Bridge
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE

end

/-!
## Nominal trail from a through-instruction path

This is a building block in §§CE, CF, CK. We keep the exact through
lift identities along the path; at each step the difference from using
the comparison slot is a full-precision local defect. This is still true
for the scalar readouts, since the accumulated scalar adds to both sides
of that comparison and cancels (also for yaw, using primitive exactness).

The prefix contacts can be moderately large; but the *reduced* path
stays bounded by a fixed constant in our analytic tests. Hence after a
fixed shrink of the test radius, step inputs stay in a complex
neighborhood where the through accuracy applies. We do not need to
propagate a radius shrink down an induction on path length.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge

open Filter Metric Two Final

variable {d : ℕ} {A : CB.Alphabet d} {E : CB.Engine A}
  {l : Lab E} {k : Knobs} {n : ℕ} {δ : ℝ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : Macro.StrictPath E} {fwd : Bool}
  {x : X} {c : X → Loc d} {r u v : ℝ}

/-! ### Local defect -/

/-- One step done by a nominal arrow `m` from prefix `a`:
the trail condition holds if the discrepancy between actual and
nominal slots, evaluated along the prefix, is controlled. -/
private theorem step_of {T : Type} {S : Track d T} {a b m : Arr d} {t : T} {ε : ℝ}
    (eqn : b = m * a)
    (ha : ∀ y ∈ ball x r, a.Reg S.gauge S.gauge (c y))
    (hb : ∀ y ∈ ball x r, b.Reg S.gauge S.gauge (c y))
    (hd : ∀ y ∈ ball x r, a.eval (c y) ∈ S.dom t)
    (ht : ∀ z ∈ S.dom t, (S.act t).Reg S.gauge S.gauge z)
    (he : ABound r (fun y => readout S.gauge (S.act t) (a.eval (c y)) -
        readout S.gauge m (a.eval (c y))) x ε) :
    S.Step c x r ε t a b where
  reaches := hd
  regular y hy := ht _ (hd y hy)
  error := by
    refine he.neg.congr (fun y hy => ?_)
    have hm : m.Reg S.gauge S.gauge (a.eval (c y)) := by
      rw [show m = b * a⁻¹ from by rw [eqn, mul_inv_cancel_right]]
      refine Arr.Reg.mul ?_ (ha y hy).inv
      rw [Arr.eval_inv_eval]
      exact hb y hy
    dsimp only
    rw [eqn, readout_mul_sub hm (ht _ (hd y hy)) (ha y hy), neg_sub]

/-! ### Test parameters -/

private noncomputable def cap (l : Lab E) := max l.rad (E.C + 1)

private structure SetupRates (l : Lab E) (k : Knobs) (n : ℕ) (δ : ℝ) : Prop where
  engine : E.Spec
  slots : l.ThroughBounds k n
  calm : Calm l k n
  contacts : Contacts E k n
  shrink : δ ≤ 1
  small : 2 * cap l * δ ≤ l.rad / 2
  space : E.C + 1 ≤ scaleL n ^ k.lo 30350
  sum (i : ℕ) (hi : i ≤ scaleL n ^ k.lo 31400) :
    max (scaleL n ^ k.lo 30350) (i * scaleL n ^ (2 * Lab.compact k)) +
      scaleL n ^ k.lo 30350 ≤ scaleL n ^ k.lo 30300

private theorem setupRates (h : E.Spec) [k.Strong] (hl : l.Good k) :
    ∃ δ > 0, ∀ᶠ n in atTop, SetupRates l k n δ := by
  have hcap : l.rad ≤ cap l := le_max_left ..
  let δ := l.rad / (4 * cap l)
  refine ⟨δ, by unfold δ; est [hl.rad, hcap], ?_⟩
  obtain ⟨_, _, -, hlb⟩ := hl.bounds
  filter_upwards [hlb, hl.calm, eventually_contacts h k,
    big (k.lo_pos 30350) (E.C + 1), big (k.lo_pos 30350) 2, eventually_gt_atTop 0]
    with n through calm contacts space h2 hn
  refine ⟨h, through.through, calm, contacts, ?_, ?_, space, ?_⟩
  · unfold δ; est [hl.rad, hcap]
  · unfold δ; est [hl.rad, hcap]
  · intro i hi
    have hb : PowBase (scaleL n) (k.lo 30350) :=
      ⟨one_lt_pow₀ one_lt_two hn.ne', h2⟩
    have hi' : ‖(i : ℝ)‖ ≤ scaleL n ^ k.lo 31400 := by
      rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    power_bound hb [hi']
    cost

private structure Test (l : Lab E) (k : Knobs) (n : ℕ) (δ : ℝ) (p : Macro.StrictPath E)
    (c : X → Loc d) (x : X) (r u v : ℝ) : Prop extends SetupRates l k n δ where
  win : Window k n p u v
  radius : 0 < r
  par : ABound r (fun z => (c z).1 - l.ref) x (l.rad / 2)
  pos : ABound r (fun z => (c z).2.1) x u
  mom : ABound r (fun z => (c z).2.2) x v

namespace Test

variable (w : Test l k n δ p c x r u v) {i : ℕ}
include w

private theorem shrink_le : δ * r ≤ r :=
  mul_le_of_le_one_left w.radius.le w.shrink

private theorem control (fwd) (hi : i ≤ p.len) :
    Controlled (l.g n) ((convert l fwd n p).loc i) c x r (scaleL n ^ k.lo 30300) := by
  rw [convert_loc]
  let j := locIndex fwd p.len i
  let a := (p.loc j).arr (l.s n)
  have hj : j ≤ p.len := locIndex_le fwd hi
  have ha : Controlled (l.g n) a c x r (scaleL n ^ k.lo 30350) :=
    w.calm.control_arr (w.win.good w.engine hj) w.par w.pos w.mom
      (fun z hz => (w.win.on.bound _ hj z hz).trans w.space)
      (w.contacts w.win j hj)
  exact ((w.calm.drift_control (c := a.eval ∘ c) w.par ha.f_bound fwd i).mul ha).mono
    (w.sum i ((Nat.cast_le.mpr hi).trans w.win.length))

private theorem variation (fwd) (hi : i ≤ p.len) :
    let z := ((convert l fwd n p).loc i).eval ∘ c
    ABound (δ * r) (fun y => z y - z x) x (l.rad / 2) := by
  intro z
  have hb : ABound r (fun y => (z y).2) x (E.C + 1) := by
    simp only [z, Function.comp_apply, Arr.snd_eval, convert_f]
    have hj := locIndex_le fwd hi
    exact ab_f (c := c) (w.win.good w.engine hj) _ w.pos w.mom (w.win.on.bound _ hj)
  have pair : ABound r (fun y => ((z y).1 - l.ref, (z y).2)) x (cap l) :=
    (w.par.prodMk hb).mono
      (max_le_max (half_le_self w.calm.rad_pos.le) le_rfl)
  refine ((pair.variation w.shrink_le).mono ?_).congr ?_
  · rw [← mul_assoc, mul_div_cancel_right₀ _ w.radius.ne']
    exact w.small
  · exact fun y _ => Prod.ext (sub_sub_sub_cancel_right ..).symm rfl

private theorem params (y : X) (hy : y ∈ ball x r) : (c y).1 ∈ l.params :=
  mem_closedBall.mpr <| (dist_eq_norm ..).trans_le <|
    (w.par.bound y hy).trans (half_le_self w.calm.rad_pos.le)

private theorem step (fwd) (hi : i < p.len) :
    let q := convert l fwd n p
    (l.track fwd n).Step c x (δ * r) (scaleL n ^ (-k.thru))
      (q.tag i) (q.loc i) (q.loc (i + 1)) := by
  let t := p.tag (slotIndex fwd p.len i)
  let z := ((convert l fwd n p).loc i).eval ∘ c
  have reg (y) (hy : y ∈ ball x r) : (z y).2 ∈ Lab.region fwd t :=
    w.win.convert_region (x := c y) w.engine l fwd hi
      (embed_mem (w.pos.bound y hy) (w.mom.bound y hy))
  dsimp only
  rw [convert_tag]
  refine step_of (w.win.convert_step w.engine l fwd hi)
    ((w.control fwd hi.le).shrink w.shrink_le).regular
    ((w.control fwd hi).shrink w.shrink_le).regular ?_ ?_ ?_
  · intro y hy
    have hy' := ball_subset_ball w.shrink_le hy
    change z y ∈ l.domain fwd n (.inl t)
    rw [Lab.domain_eq]
    · exact w.slots.reaches fwd t _ (w.params y hy') _ (reg y hy')
        (mem_closedBall_self w.calm.rad_pos.le)
    · exact Sum.inl_ne_inr
  · intro b hb
    have hb' := l.domain_subset fwd n (.inl t) hb
    have hr : 0 < Lab.size n (-(Lab.compact k)) := by unfold Lab.size; positivity
    exact ((w.slots.bounds t).control fwd b hb').regular b (mem_ball_self hr)
  · have hx := mem_ball_self (x := x) w.radius
    have hthrough := w.slots.accurate fwd t _ (w.params x hx) _ (reg x hx)
    exact hthrough.comp_lt (f := z) (w.variation fwd hi.le)
      (half_lt_self w.calm.rad_pos)

end Test

public theorem transfers (he : E.Spec) (hl : l.Good k) [k.Strong] :
    ∃ δ > 0, ∀ᶠ n in atTop, Transfers l k δ n := by
  obtain ⟨δ, hδ, h⟩ := setupRates he hl
  refine ⟨δ, hδ, h.mono ?_⟩
  intro n hs p fwd u v win _ _ _ c x r hr ha hq hp
  have w : Test l k n δ p c x r u v := ⟨hs, win, hr, ha, hq, hp⟩
  exact ⟨fun i hi => (w.control fwd hi).shrink w.shrink_le, fun i hi => w.step fwd hi⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge
