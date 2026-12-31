module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Route

/-!
# Power decay: reduction and pricing

## Reduction to one step

Reduction of the derivative power bound on *pairs* of worlds at all modes
to decay of an auxiliary budget `Bill` for one linearized step at a time,
on a single mode pair. We decompose into modes only at the first step,
not in any auxiliary energy norm.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Filter PowerSolve
open scoped FastPack Topology

namespace BroadInversion

open ElasticDrive Extension

/-! ### Budget for a mode pair -/

/-- Supported at a pair of opposite labels. -/
def mode [Scale] (i : Label) (f : Ypk) : Prop :=
  ∀ j : Label, j ≠ i → j ≠ -i → f j = 0

/-- Measure cost at M on either mode of the pair, and even zero off the pair. -/
def Allow (i : Label) (M : ℝ) (j : Label) (C : ℝ) : Prop :=
  C = M ∨ C = 0 ∧ j ≠ i ∧ j ≠ -i

theorem Allow.atCost {i M j} : Allow i M j M := .inl rfl

theorem Allow.nonneg {i M j C} (h : Allow i M j C) (hM : 0 ≤ M) : 0 ≤ C := by
  rcases h with rfl | ⟨rfl, _⟩
  · exact hM
  · exact le_rfl

section

variable [Scale] [Challenge]

structure Fare (b : Bank) (x : Mom) (i : Label) (C : ℝ) : Prop where
  n : Grade .minus b (Label.m i) (order (Label.m i)) (x.n i) C
  j : Label.m i = 0 → Grade .minus b (Label.m i) (order (Label.m i)) (x.j i) C
  g : Minus (x.g i) (premium * C)

def Bill (i : Label) (x : Duo Rows) (M : ℝ) : Prop :=
  ∀ ⦃j C⦄, Allow i M j C → ∀ w b, Fare b (x w b) j C

/-- Hypotheses on the derivative. A crude size loss is fine (for recovering
ordinary packet norm), because we have strict decay in the auxiliary budget. -/
structure Contracts (T : Duo Rows → Duo Rows) : Prop where
  linear : LinearOn V T
  diag {x} (hx : x ∈ V) (he : x .wet = x .dry) : T x .wet = T x .dry
  step {a d x M} (hx : x ∈ V) (hM : 0 < M) (h : Bill (Label.shift a d) x M) :
    Bill (Label.shift a d) (T x) (discount * M) ∧ ‖T x‖ ≤ Real.exp 1e4 * M

end

/-! ### Mode decomposition -/

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pack.hasSum_part
    {ι κ E : Type} [Nonempty ι] [NormedAddCommGroup E]
    [IsUltrametricDist E] [CompleteSpace E]
    (f : Pack ι E) (g : ι → κ) : HasSum (fun k => f.part (g · = k)) f := by
  classical
  convert f.hasSum.tsum_fiberwise g using 1
  funext k
  rw [tsum_subtype _ (fun i => Pack.single i (f i))]
  refine ((f.part (g · = k)).hasSum.tsum_eq.symm.trans (tsum_congr fun i => ?_))
  by_cases h : g i = k <;> simp [h]

private def rep (x : ℤ × ℚ) :=
  (Set.insert_nonempty x {-x}).some

private theorem rep_neg (x) : rep (-x) = rep x := by
  simp only [rep, neg_neg, Set.pair_comm]

private theorem rep_eq (x) : rep x = x ∨ rep x = -x :=
  (Set.insert_nonempty x {-x}).some_mem

private def key (i : Label) := rep (Label.m i, i.2)

variable [Scale]

private def pick (k) (x : Ypk) := x.part (key · = k)

private theorem pick_single {w f} (hf : Packet.Good w f) (ha : Packet.Agree (Column front) f 0) (k) :
    mode (Label.shift k.1 k.2) (pick k f) := by
  rintro ⟨⟨t, a⟩, d⟩ h₁ h₂
  rw [pick, Pack.part_apply]
  split
  next hk =>
    apply Packet.wake_tl hf.macro ha
    rintro (rfl : t = 0)
    change rep (a, d) = k at hk
    subst k
    rcases rep_eq (a, d) with h | h
    · rw [h] at h₁; exact h₁ rfl
    · rw [h] at h₂
      simp [Label.shift] at h₂
  · rfl

/-! ### Initial bill

Split any unit variation as an unconditional sum, starting a bill
on each summand. Macro structure plus wake support gives horizontal
jets at unit scale on each label.
-/

private theorem pick_ok {w f} (hf : f ∈ waking w) (k) : pick k f ∈ waking w := by
  refine ⟨hf.1.part (fun i => by rw [show key (-i) = key i from rep_neg (Label.m i, i.2)]), ?_⟩
  exact (hf.2.part _).trans (.of_eq (map_zero (Pack.partL 𝓡 _)))

theorem wake_field {w f} (h : f ∈ waking w) (i : Label) :
    FieldOn (f i) :=
  (Rear.of_macro h.1.macro h.2).fieldOn i

private theorem charged {w f} (hf : f ∈ waking w) (hn : ‖f‖ ≤ 1) {k : ℤ × ℚ} {l C}
    (hc : Allow (Label.shift k.1 k.2) (Real.exp 10) l C) :
    Minus (pick k f l) C := by
  rcases hc with rfl | ⟨rfl, h₁, h₂⟩
  · have g := wake_field (pick_ok hf k) l
    have unit : ‖pick k f‖ ≤ 1 := (Pack.norm_part_le ..).trans hn
    apply g.minus
    intro y hy
    apply ((g.eval hy).energy fun _ _ =>
      (TrigonometricField.norm_apply_le ..).trans ((Pack.norm_apply_le ..).trans unit)).mono
    tfast
  · rw [pick_single hf.1 hf.2 k l h₁ h₂]
    exact .zero

private theorem split_modes [Challenge] {x} (hx : x ∈ V) (h : ‖x‖ ≤ 1) :
    ∃ p : ℤ × ℚ → Duo Rows, HasSum p x ∧
      ∀ k, p k ∈ V ∧ Bill (Label.shift k.1 k.2) (p k) (Real.exp 10) := by
  have hn w b : (x w b).n ∈ waking w.width :=
    ⟨((memV.mp hx w).1 b).n, ((memV.mp hx w).2 b).n⟩
  have hj w b : (x w b).j ∈ waking w.width :=
    ⟨((memV.mp hx w).1 b).j, ((memV.mp hx w).2 b).j⟩
  have hg w b : (x w b).g ∈ waking w.width :=
    ⟨((memV.mp hx w).1 b).g, ((memV.mp hx w).2 b).g⟩
  refine ⟨fun k w b => (pick k (x w b).n, pick k (x w b).j, pick k (x w b).g), ?_, fun k => ⟨?_, ?_⟩⟩
  · have hs (f) : HasSum (fun k => pick k f) f := Pack.hasSum_part ..
    exact Pi.hasSum.mpr fun w => Pi.hasSum.mpr fun b => (hs _).prodMk ((hs _).prodMk (hs _))
  · exact memV.mpr fun w =>
      ⟨fun b => ⟨(pick_ok (hn w b) k).1, (pick_ok (hj w b) k).1, (pick_ok (hg w b) k).1⟩,
       fun b => ⟨(pick_ok (hn w b) k).2, (pick_ok (hj w b) k).2, (pick_ok (hg w b) k).2⟩⟩
  · intro l C hc w b
    simp only [pi_norm_le_iff_of_nonneg zero_le_one, Prod.norm_def, max_le_iff] at h
    have m := charged (hg w b) (h w b).2.2 hc
    exact ⟨Grade.of_minus (charged (hn w b) (h w b).1 hc),
      fun _ => Grade.of_minus (charged (hj w b) (h w b).2.1 hc),
      m.mono (le_mul_of_one_le_left m.nonneg (Real.one_le_exp_iff.mpr (by norm_num)))⟩

section

variable [Challenge]

/-! ### From one step to powers -/

omit [Challenge] in
private theorem bound_sum {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [IsUltrametricDist X]
    {U : Submodule 𝓡 X} {T : X → X} (hl : LinearOn U T) {C : ℝ} (hC : 0 ≤ C)
    {x} (hx : x ∈ U) {κ : Type} {f : κ → X} (hs : HasSum f x)
    (h : ∀ k, f k ∈ U ∧ ‖T (f k)‖ ≤ C) : ‖T x‖ ≤ C := by
  classical
  have hv (s : Finset κ) : ∑ k ∈ s, f k ∈ U := Submodule.sum_mem U fun k _ => (h k).1
  have lim := (hl.cont x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hs, .of_forall hv⟩)
  apply le_of_tendsto' lim.norm
  intro s
  change ‖T (∑ k ∈ s, f k)‖ ≤ C
  induction s using Finset.induction_on with
  | empty => simpa [hl.zero] using hC
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, hl.add (h k).1 (hv s)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h k).2 ih)

namespace Contracts

variable {T : Duo Rows → Duo Rows}

private theorem single (h : Contracts T) {x} (hx : x ∈ V)
    {a d} (hs : Bill (Label.shift a d) x (Real.exp 10)) (n : ℕ) :
    Bill (Label.shift a d) (T^[n] x) (Real.exp (10 - n * 0.002)) := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    have g := (h.step ((h.linear.iterate n).maps hx) (Real.exp_pos _) ih).1
    rw [discount, ← Real.exp_add] at g
    rw [Function.iterate_succ_apply', Nat.cast_succ,
      show 10 - ((n : ℝ) + 1) * 0.002 = -0.002 + (10 - n * 0.002) by ring]
    exact g

private theorem ordinary (h : Contracts T) {x} (hx : x ∈ V)
    (hn : ‖x‖ ≤ 1) (n : ℕ) :
    ‖T^[n] x‖ ≤ Real.exp (1e5 - n * 0.002) := by
  cases n with
  | zero => exact hn.trans (Real.one_le_exp_iff.mpr (by norm_num))
  | succ n =>
    obtain ⟨p, hs, hp⟩ := split_modes hx hn
    apply bound_sum (h.linear.iterate _) (Real.exp_pos _).le hx hs
    intro k
    obtain ⟨hv, hb⟩ := hp k
    refine ⟨hv, ?_⟩
    rw [Function.iterate_succ_apply']
    apply (h.step ((h.linear.iterate n).maps hv) (Real.exp_pos _) (h.single hv hb n)).2.trans
    rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_succ]
    linarith only

private theorem diag_iter (h : Contracts T) {x} (hx : x ∈ V)
    (he : x .wet = x .dry) (n : ℕ) :
    T^[n] x .wet = T^[n] x .dry := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.diag ((h.linear.iterate n).maps hx) ih

private theorem duo_est {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [IsUltrametricDist X] {U : Submodule 𝓡 (Duo X)} {S : Duo X → Duo X}
    (lin : LinearOn U S)
    (pure : ∀ x ∈ U, x .wet = x .dry → S x .wet = S x .dry)
    {C : ℝ} (bound : ∀ x ∈ U, ‖x‖ ≤ 1 → ‖S x‖ ≤ C)
    {x} (hx : x ∈ U) (hn : ‖x‖ ≤ 1)
    (diag : (fun _ => x .dry) ∈ U) (hd : ‖duoDiff x‖ ≤ 1) :
    max ‖S x .dry‖ ‖duoDiff (S x)‖ ≤ C := by
  refine max_le ((norm_le_pi_norm _ _).trans (bound x hx hn)) ?_
  let y : Duo X := fun _ => x .dry
  have dy : duoDiff (S y) = 0 := by rw [duoDiff, pure y diag rfl, sub_self, smul_zero]
  let z := duoGap⁻¹ • (x - y)
  have vz : z ∈ U := U.smul_mem _ (U.sub_mem hx diag)
  have bz : ‖z‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro w
    rcases w.dry_or_wet with rfl | rfl
    · simp [z, y]
    · exact hd
  have e : x = y + duoGap • z := by rw [smul_inv_smul₀ duoGap_ne, add_sub_cancel]
  have diag' : y ∈ U := diag
  rw [e, lin.add diag' (U.smul_mem _ vz), lin.smul, duoDiff_add, dy, zero_add,
    duoDiff_smul, smul_duoDiff, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg]
  exact (max_le (norm_le_pi_norm ..) (norm_le_pi_norm ..)).trans (bound z vz bz)

theorem decay (h : Contracts T) {x} (hx : x ∈ wakeBox) (n : ℕ) :
    rowSize (T^[n] x) ≤ Real.exp (1e5 - n * 0.002) := by
  have vx := Waking.of_box hx
  have unit {w y} (hy : Rows.Box true w y) : ‖y‖ ≤ 1 :=
    hy.norm.trans (Real.exp_le_one_iff.mpr (by norm_num))
  exact duo_est (h.linear.iterate n)
    (fun _ v e => h.diag_iter v e n) (fun _ v b => h.ordinary v b n)
    (memV.mpr vx) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun w => unit (hx.1.1 w))
    (memV.mpr fun _ => Rows.waking_widen _ (vx .dry))
    (unit hx.1.2)

end Contracts

end

/-!
## Cost of the route

For the variation in geometry and pressure induced by waking moments
with budget, we have Plus energy at each label (zero off the mode
pair); the geometry variation is even graded. In particular we can
pass also to a cruder sup norm.
-/

structure Due (k : Bank) (e : Drive) (l : Label) (C : ℝ) : Prop where
  y : Grade .plus k (Label.m l) (order (Label.m l)) (e.dY l) C
  p : Plus (e.p l) (premium * C)

def Quota (k : Bank) (e : Drive) (i : Label) (M : ℝ) : Prop :=
  ∀ ⦃l C⦄, Allow i M l C → Due k e l C

variable {i l : Label} {C M : ℝ}

private theorem massE {fc fs : Ypk}
    (hc : Grade .minus .core (Label.m l) (order (Label.m l)) (fc l) C)
    (hs : Grade .minus .spin (Label.m l) (order (Label.m l)) (fs l) C) :
    GradeE (Label.m l) ((intY .core fc + intY .core fs) l) C := by
  apply (hc.integral.add hs.integral.down).traceE zero_mem_yBand
  intro x hx
  have h : (x, 0) ∈ ySlab.dom := ⟨hx, zero_mem_yBand⟩
  dsimp only
  rw [liftY_apply _ _ h, liftY_apply _ _ h]
  rfl

theorem Bill.quota [Challenge] [Reference] [ElasticOp] [Vacuum] [BendTT] [VacTT]
    {z : Duo Rows} (h : Bill i z M) (hz : z ∈ V) (w : World) (k : Bank) :
    Quota k (route z w k) i M := by
  intro l C ha
  have hc := h ha w .core
  have hs := h ha w .spin
  have hp := (VacTT.bound hz w l (massE hc.n hs.n)
    (fun hm => massE (hc.j hm) (hs.j hm))).lift
  cases k with
  | core =>
    exact ⟨(hs.n.integral.down.add hc.n.upp).neg, hp.add hc.g.pri⟩
  | spin =>
    have up := hs.n.upp
    have e := BendTT.bound hz w l (fun _ hy => up.traceE hy (fun _ _ => rfl))
    exact ⟨up.neg, hp.add ((hc.g.integral.add hs.g.pri).add e)⟩

variable {k : Bank} {e : Drive}

private theorem size (h : Due k e l C) :
    ‖e.dY l‖ ≤ Real.exp 10 * C ∧ ‖e.p l‖ ≤ Real.exp 10 * C := by
  have osc : ‖sig‖⁻¹ ^ order (Label.m l) ≤ Real.exp 10 := by
    simp only [order]
    split <;> tfast
  have plain := h.y.free [] (by simp)
  rw [div_eq_inv_mul, ← inv_pow] at plain
  exact ⟨(TrigonometricField.norm_le (fun _ hx => plain.value hx)).trans
      (mul_le_mul_of_nonneg_right osc h.y.nonneg),
    (TrigonometricField.norm_le (fun _ hx => h.p.value hx)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) h.y.nonneg)⟩

theorem Quota.mode (h : Quota k e i M) :
    mode i e.dY ∧ mode i e.p := by
  have zero l (h₁ : l ≠ i) (h₂ : l ≠ -i) : e.dY l = 0 ∧ e.p l = 0 := by
    simpa only [mul_zero, norm_le_zero_iff] using size (h (l := l) (.inr ⟨rfl, h₁, h₂⟩))
  exact ⟨fun _ a b => (zero _ a b).1, fun _ a b => (zero _ a b).2⟩

theorem Path.bound [Challenge] [Vacuum] [Reference]
    [ElasticDrive.Base] [GratingSpectrum] [Ride.Solver] [Wake.Factory]
    {w : World} {D y} (hp : Path k w D e y) (h : Quota k e i M) :
    ‖y.output‖ ≤ Real.exp 1e4 * M := by
  have hM := (h (l := i) .atCost).y.nonneg
  have hg : ‖e.gr‖ ≤ Real.exp 10 * M := by
    rw [show e.gr = 0 from hp.wake.1, norm_zero]
    positivity
  have he : ‖e‖ ≤ Real.exp 10 * M :=
    max_le hg (max_le (Pack.norm_le fun _ => (size (h .atCost)).1)
      (Pack.norm_le fun _ => (size (h .atCost)).2))
  have hy : ‖y.output‖ ≤ ‖y‖ :=
    (norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le y))
  apply ((hy.trans hp.small).trans
    (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)).trans
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) hM

end BroadInversion

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
