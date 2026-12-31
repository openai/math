module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverTrial

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonLinOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.LinTheorems

-- internal

/-!
# Source bounds from the metric equation

Contributes the TT channel, gauge channel, and edge equation. These are
estimates on explicit formulas (`Iter`) evaluated on any trial state.
In particular the edge source estimates track a single more precise
term arising from the collinear quadratic. We also give a coarse bound
on the metric residual itself, with no loss of depth.

A `Spot` includes a trial state and point in the tube. `D` is a common
weight, `D₂ e` a stronger weight (for mean fields). The estimates here
on circle fields are fused estimates; for oscillations these imply
the carrier class, by angular Poincaré (see `Fusion`).

Prices are named below (`Tcost`, etc.).
Final results at end; the proof estimates several groups of terms
in the metric equation, working up to the decomposition `decomp`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.Spot

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open ER Filter Topology

variable {P ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

variable {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)} {b : ℋ (P → Incoming)}
  {q : ℋ (P → State)} {x : ℋ (X 4)} {j : ℕ}

local notation "A" => (Fuse T p x)
local notation "ℓ" => (T.s.ℓ)
local notation "R" => (T.R)
local notation "W" => (T.s.W R x)
local notation "D" => (purse T x j)
local notation "D₂" => (double T x j)

open scoped Dominance
variable [fι : Fintype ι] (S : Spot T p g b q x j)
include fι S

/-! ## Prices -/

local notation "Tcost" => (D * ℓ ^ (0.5 : ℝ) * R ^ (10 ^ 20 : ℝ))
local notation "Gcost" => (D * ℓ ^ (-0.5 : ℝ) * R ^ (2 * 10 ^ 9 : ℝ))
local notation "Pcost" => (D₂ 1.9 * R ^ (10 ^ 25 : ℝ))
local notation "ec" => (D₂ 1.9 * ℓ * R ^ (10 ^ 14 : ℝ))
local notation "Mc" => (D / ℓ ^ 10)

-- begin internal

local notation "d" => (T.s.dep x)
local notation "F" => (fee T)
local notation "Pu" => (pRad T x j)
local notation "B₀" => (hRad T x j)
local notation "B" => (hBoost T x j)
local notation "loss" => ((R / d) ^ 1000)

-- Evaluating operators on the trial configuration at parameter v.

local notation:max op:arg "⟦" v "⟧" => (op T.s (g v) (q v))

variable (T x j) in
/-- Error target after removing `V` and `qW` from the nonlinear term. -/
def tau (i : IdS) : ℋ ℝ :=
  ec * (ℓ ^ (0.5 : ℝ) * R ^ (10 ^ 18 : ℝ) * W) ^ (2 - band i)

local notation "τ" => (tau T x j)

omit fι in
lemma paid (i : IdS) :
    Ev (0 < τ i) ∧
    T.K.g.Dom (loss * Pu ^ 2 * W ^ (2 - band i)) (τ i) ∧
    T.K.g.Dom (loss * (B * W) ^ 2) (τ i) := by
  unfold tau
  refine ⟨by dominance only [S.budget, S.twice], ?_⟩
  unfold band
  split_ifs <;> constructor <;> dominance only [S.budget, S.twice]

omit fι in
lemma paid' (i : IdS) (hi : i ≠ s(3, 3)) :
    T.K.g.Dom (loss * Pu * B * W ^ 2) (τ i) ∧
    T.K.g.Dom W (W ^ (2 - band i)) := by
  simp only [tau, band, ite_eq_right hi]
  split_ifs <;> constructor <;> dominance only [S.budget, S.twice]

/-! ## Second order principal error and algebraic terms -/

lemma principal (i : IdS) :
    (A).J (fun v z =>
      (g v).principalDiff T.s (q v).total z ((q v).total z) i) (τ i) := by
  -- Diagonal cost on total perturbation, using sharper nn control on h.
  let a : ℋ ℝ := τ i / (R ^ 8 * W ^ 2 * Pu / d)
  have hp := (S.p_i i).lift.mono (b := a) (by
    unfold a
    have h : Ev (W ^ 2 = W ^ (2 - band i) * W ^ band i) := by
      evt []
      rw [← pow_add, Nat.sub_add_cancel (band_le i)]
    dominance only [S.paid i, S.budget, h])
  have hh : (A).J (fun v z => (q v).h z i) a := by
    by_cases hi : i = s(3, 3)
    · subst i
      apply S.h_nn.mono
      unfold a
      dominance only [S.paid s(3, 3), S.budget]
    · apply (S.h.clm (entry i)).mono
      unfold a
      dominance only [S.paid' i hi, S.budget, S.paid i]
  have total_i : (A).J (fun v z => (q v).total z i) a := hp.add hh
  have he := S.principal_err total_i S.boost_total_zero.frame_gap
  apply (he.mono (b := τ i) (by unfold a; dominance only [S.budget])).congr
  evt [S.total.cat 2] with ct
  filter_upwards [ct] with z hz
  exact (principal_clm _ _ hz (entry i) _).symm

def alg (s : Span) (g : Tube) (q : State) (z : CirclePt) : Ten ℝ :=
  s.dep z.1 • g.potError s z.1 ((s.dep z.1)⁻¹ • q.total z)
    - s.dep z.1 • (g.ν' z.1 (q.total z) - g.ν z.1) • q.η z.1

lemma algebraic (i : IdS) :
    (A).J (fun v => alg⟦v⟧) (τ i) := by
  apply Phase.J.sub
  · intro t
    have hp := S.potError (L := S.sky t)
      (Gauge.Sym.smul (S.idep (S.sky t)) (S.total t))
      (by dominance only [S.budget]) (by dominance only [S.budget])
    apply (Gauge.Sym.smul (S.dep (S.sky t)) hp).mono
    dominance only [S.budget, S.paid i]
  · intro t
    apply (Gauge.Sym.smul (S.dep (S.sky t)) (Gauge.Sym.smul (S.ν'_change t)
      (S.eta.lift t))).mono
    dominance only [S.budget, S.paid i]

/-! ## First order

Split the first-order nonlinear term into `V` (mean-free and good even
at TT cost) and an error (good at cost τ). For that error, first look
at the term using only the ee part of the mean field: we need cancellation
when the output is nn and the derivative transverse. Then add in the
remaining mean field (`first_base`), then the oscillatory field (`first_k`).
-/

local notation "M" => (Ten ℝ)

variable (s : Span) (G : Tube) (Q : State) (z : CirclePt)

def Vterm (k : Fin 4) :=
  G.bmDiff s z.1 (Q.p z.1) k (cov s k Q.h z)

def V := ∑ k, Vterm s G Q z k

def firstErr :=
  (∑ k, G.bmDiff s z.1 (Q.total z) k (cov s k Q.total z)) - V s G Q z

lemma V_cost : (A).J (fun v => V⟦v⟧) Tcost := by
  intro t
  unfold V
  apply Gauge.Sym.sum
  intro k _
  apply (Gauge.Sym.eval ((S.p_zero.bm k) t) (S.cov_bound S.h k t)).mono
  dominance only [S.budget, S.speed_price k]

omit fι S in
lemma eval_i {u : ℋ (P → CirclePt → M →L[ℝ] M)} {v : ℋ (P → CirclePt → M)}
    {a r : ℋ ℝ} (hu : (A).J u a) (hv : (A).J v r) (i : IdS) :
    (A).J (fun w z => u w z (v w z) i) (a * r) :=
  fun t => (Gauge.Sym.eval (hu t) (hv t)).clm (entry i)

omit fι S in
lemma cancellation {s : Span} {g : Tube} {y : X 4} (hy : Tube.Regular s g y)
    (hf : CAt 1 (fun z => (g.frm z).inv) y) (k : Fin 2) (r v : ℝ) :
    (g.bmDiff s y (pureEE r) (tx k)) (pureEE v) s(3, 3) = 0 := by
  have h (a : ℝ) : g.bm' s y (pureEE a) (tx k) (pureEE v) s(3, 3) = 0 :=
    hy.point.bm'_transverse hf (hy.put.of_le (by decide)) k a v
  have hzero : pureEE 0 = 0 := map_zero pureL
  have h₀ := h 0
  rw [hzero, Tube.bm'_zero] at h₀
  rw [Tube.bmDiff_apply, Pi.sub_apply, h, h₀, sub_self]

abbrev lift (u : X 4 → M) : CirclePt → M := fun z => u z.1

omit fι in
lemma first_pure (k : Fin 4) (i : IdS) :
    (A).J (fun v z => (g v).bmDiff T.s z.1 ((q v).pe z.1) k
      (cov T.s k (lift (q v).pe) z) i) (τ i) := by
  have naive := eval_i (S.pe_zero.bm k) (cov_base S.pe k) i
  by_cases hi : i = s(3, 3)
  · cases k using tx_cases with
    | tx k =>
      subst i
      have hf : (A).Base (fun v y => ((g v).frm y).inv) F := S.frm_inv S.ground
      apply Phase.J.congr (f := fun _ _ => 0) (fun _ => Gauge.Sym.zero)
      evt [S.regular_around, (hf.cat 1).lift, (S.p_i s(0, 0)).lift.cat 1] with r f e
      filter_upwards [r, f, e] with z hr hf he
      have eq : cov T.s (tx k) (lift (q z.1).pe) z.2 = pureL _ :=
        cov_clm T.s (tx k) he pureL
      rw [eq]
      exact cancellation hr hf _ _ _
    | zero | last =>
      apply naive.mono
      simp only [Span.edge, Span.cap, ixt_zero, ixt_last]
      dominance only [S.budget, S.paid i]
  · apply naive.mono
    dominance only [S.budget, S.paid i, S.paid' i hi, S.spatial k, S.par_cost k]

omit fι in
lemma first_base (k : Fin 4) (i : IdS) :
    (A).J (fun v z => (g v).bmDiff T.s z.1 ((q v).p z.1) k
      (cov T.s k (lift (q v).p) z) i) (τ i) := by
  have h₁ := (eval_i (S.p_pe.bm_gap k) (cov_base S.pe k) i).mono
    (b := τ i) (by dominance only [S.budget, S.paid i, S.spatial k, S.par_cost k])
  have h₂ := (eval_i (S.p_zero.bm k) (cov_base S.rest k) i).mono
    (b := τ i) (by dominance only [S.budget, S.paid i, S.spatial k, S.par_cost k])
  apply (((S.first_pure k i).add h₁).add h₂).congr
  evt [S.mean_metric.lift.cat 1, S.pe.lift.cat 1] with c e
  filter_upwards [c, e] with z hc he
  unfold State.rest
  rw [cov_sub T.s k hc he, map_sub, sub_apply, Pi.sub_apply, Pi.sub_apply,
    add_sub_cancel, add_sub_cancel]

lemma first_k (i : IdS) (k : Fin 4) :
    (A).J (fun v z => ((g v).bmDiff T.s z.1 ((q v).total z) k (cov T.s k (q v).total z)
      - Vterm⟦v⟧ z k) i) (τ i) := by
  have h₁ := (eval_i (S.total_p.bm_gap k) (cov_base S.mean_metric k) i).mono
    (b := τ i) (by dominance only [S.budget, S.paid i, S.spatial k, S.par_cost k])
  have h₂ := (eval_i (S.total_p.bm_gap k) (S.cov_bound S.h k) i).mono
    (b := τ i) (by dominance only [S.budget, S.paid i, S.speed_price k, S.par_cost k])
  apply (((S.first_base k i).add h₁).add h₂).congr
  evt [S.mean_metric.lift.cat 1, S.h.cat 1] with c e
  filter_upwards [c, e] with z hc he
  have sum : cov T.s k (q z.1).total z.2 = _ := cov_add _ _ hc he
  simp only [sum, map_add, Vterm, sub_apply, Pi.add_apply, Pi.sub_apply, add_sub_cancel,
    add_sub_assoc]

lemma first_error (i : IdS) :
    (A).J (fun v z => firstErr⟦v⟧ z i) (τ i) := by
  intro t
  unfold firstErr V
  simp only [← Finset.sum_sub_distrib, Finset.sum_apply]
  apply Gauge.Sym.sum
  exact fun k _ => S.first_k i k t

/-! ## Quadratic estimates

Here `qN` is the normalized quadratic (including the depth factor).
We'll single out the wave contribution `qW`, which will later give the
collinear source. To bound the remaining τ error we first work in a
boosted frame; for non-nn outputs, cross over to the ordinary frame at
a well-chosen intermediate term (`qI`).
-/

def qN (s : Span) (z : CirclePt) (u : M) (m : GradTen) : M :=
  (s.dep z.1)⁻¹ • (-2 : ℝ) • Raw.quadratic u m

section
open scoped Est
omit fι
variable {u u' : ℋ (P → CirclePt → M)} {m n : ℋ (P → CirclePt → GradTen)}
  {a r : ℋ ℝ}

lemma quad_cost (hu : (A).J u 1) (hm : (A).J m a) :
    (A).J (fun v z => qN T.s z (u v z) (m v z)) (a ^ 2 / d) := by
  intro t
  unfold Box.J qN
  est_core [S.idep (S.sky t), hu t, hm t]
  dominance only

lemma quad_diff (hu : (A).J u 1) (hu' : (A).J u' 1)
    (hdu : (A).J (fun v z => u v z - u' v z) r)
    (hm : (A).J m a) (hn : (A).J n a)
    (hdm : (A).J (fun v z => m v z - n v z) (a * r)) :
    (A).J (fun v z => qN T.s z (u v z) (m v z) - qN T.s z (u' v z) (n v z))
      (a ^ 2 * r / d) := by
  intro t
  have ju : ((A).atAngle t).Duo r
      (fork (fun z => u z.1 z.2) (fun z => u' z.1 z.2)) 1 :=
    ⟨hu t, hu' t, (hdu.mono (by dominance only)) t⟩
  have jm : ((A).atAngle t).Duo r
      (fork (fun z => m z.1 z.2) (fun z => n z.1 z.2)) a :=
    ⟨hm t, hn t, hdm t⟩
  have jq := Box.Pair.diff (Box.r_quadratic ju jm)
  simp only [qN, ← smul_sub]
  apply (Gauge.Sym.smul (S.idep (S.sky t))
    (jq.clm ((-2 : ℝ) • ContinuousLinearMap.id ℝ M))).mono
  dominance only

lemma quad_step (hu : (A).J u 1)
    (hm : (A).J m a) (hn : (A).J n a)
    (hdm : (A).J (fun v z => m v z - n v z) r) (ha : Ev (0 < a)) :
    (A).J (fun v z => qN T.s z (u v z) (m v z) - qN T.s z (u v z) (n v z))
      (a * r / d) := by
  have hdu : (A).J (fun v z => u v z - u v z) (r / a) := by
    simp only [sub_self]
    exact fun _ => Gauge.Sym.zero
  apply (S.quad_diff hu hu hdu hm hn (hdm.mono (by dominance only [ha]))).mono
  dominance only

end
local notation "boost" => (inFrame (Boost.frame W))
local notation "boostD" => (gradFrame (Boost.frame W))

omit fι S in
lemma qN_boost (w : ℝ) (hw : w ≠ 0) (u : M) (m : GradTen) :
    inFrame (Boost.frame w) (qN s z (Uframe u) m) =
      qN s z (Uframe (inFrame (Boost.frame w) u)) (gradFrame (Boost.frame w) m) := by
  rw [qN, (inFrame_linear _).map_smul, (inFrame_linear _).map_smul,
    Boost.quadratic_boost hw]
  rfl

omit fι S in
lemma grad_sub (w : ℝ) (m n : GradTen) :
    gradFrame (Boost.frame w) (m - n) =
      gradFrame (Boost.frame w) m - gradFrame (Boost.frame w) n := by
  funext i
  simp only [Pi.sub_apply, Boost.grad, (inFrame_linear _).map_sub, smul_sub]

/-- Total, intermediate and wave terms. Intermediate gradient removes
the pure-ee mean (which has stronger boosted estimates). -/
def mT := G.eD s Q.total z
def mI := mT s G Q z - G.eD s (lift Q.pe) z
def mW := G.eD s Q.h z
def qT := qN s z (Uframe (Q.total z)) (mT s G Q z)
def qI := qN s z (Uframe (Q.total z)) (mI s G Q z)
def qW := qN s z (Uframe (Q.total z)) (mW s G Q z)

lemma boosted_cost {m : ℋ (P → CirclePt → GradTen)} {a : ℋ ℝ}
    (hm : (A).J (fun v z => boostD (m v z)) a) :
    (A).J (fun v z => boost (qN T.s z (Uframe ((q v).total z)) (m v z))) (a ^ 2 / d) := by
  apply (S.quad_cost S.boost_total_zero.frame hm).equal
  evt [show Ev (W ≠ 0) by dominance only [S.basic]] with hw
  exact fun _ _ => qN_boost _ _ _ hw _ _

local notation "w₂" => (wage W)

lemma wave_quad (i : IdS) :
    (A).J (fun v z => qW⟦v⟧ z i) (ec / w₂ i) := by
  apply S.unboost
  apply (S.boosted_cost S.grad_h).mono
  dominance only [S.budget, S.twice]

/-- Total minus wave, nn: both separately are small enough after boosting. -/
lemma quad_nn :
    (A).J (fun v z => qT⟦v⟧ z s(3, 3) - qW⟦v⟧ z s(3, 3))
      (τ s(3, 3)) := by
  apply Phase.J.sub
  · apply (S.unboost (S.boosted_cost S.grad_total) s(3, 3)).mono
    simp only [wage_nn]
    dominance only [S.budget, S.paid s(3, 3)]
  · apply (S.unboost (S.boosted_cost S.grad_h) s(3, 3)).mono
    simp only [wage_nn]
    dominance only [S.budget, S.paid s(3, 3)]

local notation "bmT" => (fun v z => (boostD (mT⟦v⟧ z)))
local notation "bmI" => (fun v z => (boostD (mI⟦v⟧ z)))

lemma quad_TI_boost :
    (A).J (fun v z => boost (qT⟦v⟧ z - qI⟦v⟧ z))
      (loss * Pu ^ 2) := by
  have ht : (A).J bmT (Pu * R ^ 4 * W) := S.grad_total
  have hd : (A).J (fun v z => bmT v z - bmI v z) (Pu / W ^ 2 * R ^ 4 * W) := by
    simp only [mI, grad_sub, sub_sub_cancel]
    exact S.grad_boost S.boost_pe S.pe.lift
  have hi : (A).J bmI (Pu * R ^ 4 * W) := by
    simpa only [sub_sub_cancel] using ht.sub (hd.mono (by dominance only [S.budget]))
  have hdq := S.quad_step S.boost_total_zero.frame ht hi hd (by dominance only [S.budget])
  apply (hdq.mono (b := loss * Pu ^ 2) (by dominance only [S.budget])).equal
  evt [show Ev (W ≠ 0) by dominance only [S.basic]] with hw
  intro v z
  rw [(inFrame_linear _).map_sub, qT, qI, qN_boost _ _ _ hw, qN_boost _ _ _ hw]

lemma quad_TI (i : IdS) :
    (A).J (fun v z => qT⟦v⟧ z i - qI⟦v⟧ z i) (τ i) := by
  apply (S.unboost S.quad_TI_boost i).mono
  dominance only [S.paid i, S.wage_price i]

lemma mid_diff :
    (A).J (fun v z => mI⟦v⟧ z - mW⟦v⟧ z) (Pu * R ^ 2) := by
  apply ((S.eD_base S.rest).mono (b := Pu * R ^ 2) (by dominance only)).congr
  evt [S.mean_metric.lift.cat 1, S.pe.lift.cat 1, S.h.cat 1] with c e u
  filter_upwards [c, e, u] with z hc he hu
  have sum : mT⟦z.1⟧ z.2 = _ := eD_add _ _ hc hu
  unfold mI mW State.rest
  rw [sum, eD_sub _ _ hc he, add_sub_right_comm, add_sub_cancel_right]

lemma quad_IW (i : IdS) (hi : i ≠ s(3, 3)) :
    (A).J (fun v z => qI⟦v⟧ z - qW⟦v⟧ z) (τ i) := by
  -- Both inputs priced so (input size)*(difference size)/d fits the target.
  let a : ℋ ℝ := τ i * d / (Pu * R ^ 2)
  have h : (A).J (fun v => mW⟦v⟧) a := (S.eD_bound S.h).mono (by
    unfold a
    dominance only [S.budget, S.paid' i hi])
  have u : (A).J (fun v => mI⟦v⟧) a := by
    simpa only [add_sub_cancel] using h.add (S.mid_diff.mono (by
      unfold a
      dominance only [S.budget, S.paid i]))
  apply (S.quad_step S.total_zero.frame u h S.mid_diff (by
    unfold a
    dominance only [S.budget, S.paid i])).mono
  unfold a
  dominance only

lemma quad_error (i : IdS) :
    (A).J (fun v z => qT⟦v⟧ z i - qW⟦v⟧ z i) (τ i) := by
  by_cases hi : i = s(3, 3)
  · subst i; exact S.quad_nn
  · have iw : (A).J (fun v z => qI⟦v⟧ z i - qW⟦v⟧ z i) (τ i) :=
      (S.quad_IW i hi).clm (entry i)
    simpa only [sub_add_sub_cancel] using (S.quad_TI i).add iw

/-- Nonlinear term with the mean-free first order piece V removed. -/
def rem := G.nonlinear s Q.toFields z - V s G Q z

omit fι S in
lemma remainder_split :
    rem s G Q z - qW s G Q z =
      G.principalDiff s Q.total z (Q.total z) + firstErr s G Q z + alg s G Q z +
        (qT s G Q z - qW s G Q z) := by
  have key (a b c r t v w : M) :
      a + b + c - r + t - v - w = a + (b - v) + (c - r) + (t - w) := by abel
  exact key _ _ _ _ _ _ _

lemma remainder_tau (i : IdS) :
    (A).J (fun v z => (rem⟦v⟧ z - qW⟦v⟧ z) i) (τ i) := by
  simp only [remainder_split]
  exact (((S.principal i).add (S.first_error i)).add
    ((S.algebraic i).clm (entry i))).add (S.quad_error i)

lemma remainder (i : IdS) (a : ℋ ℝ) (ha : T.K.g.Dom (τ i) a)
    (hb : T.K.g.Dom (ec / w₂ i) a) :
    (A).J (fun v z => rem⟦v⟧ z i) a := by
  simpa only [Pi.sub_apply, sub_add_cancel] using
    ((S.remainder_tau i).mono ha).add ((S.wave_quad i).mono hb)

lemma remainder_edge (i : IdS) :
    (A).J (fun v z => rem⟦v⟧ z i) (ec * W ^ (2 - band i)) := by
  apply S.remainder
  · unfold tau band
    split_ifs <;> dominance only [S.budget]
  · dominance only [S.wage_price i]

/-! ## Precise collinear term in the wave quadratic -/

/-- Wave with constraint-defect removed and TT replaced by the positive
mode. Only these two projections matter for the collinear identity. -/
def adjusted (s : Span) (G : Tube) (inp : Incoming) (Q : State) (z : CirclePt) : M :=
  onlyTT (chiefWave s G inp z) + onlyGauge (gauge (Q.h z))

local notation "u₊" => (fun v => (adjusted T.s (g v) (b v) (q v)))

lemma adjusted_bound : (A).J u₊ B₀ :=
  ((S.chiefWave_bound.mono (b := B₀) (by dominance only [S.budget])).clm onlyTTL).add
    ((S.h.clm gaugeL).clm onlyGaugeL)

omit fι in
lemma adjusted_diff : (A).J (fun v z => (q v).h z - u₊ v z)
    (D * ℓ ^ (2.5 : ℝ) * R ^ (10 ^ 22 : ℝ)) := by
  apply ((S.tt_error.clm onlyTTL).add
    ((S.h_defect.clm onlyDefectL).mono (by dominance only [S.budget]))).equal
  apply Ev.all
  intro _ v z
  simp only [adjusted, map_sub]
  have key (a b c d' w : M) (hw : a + b + c = w) :
      w - (d' + b) = a - d' + c := by rw [← hw, add_sub_right_comm, add_sub_add_right_eq_sub]
  exact key _ _ _ _ _ (ten_split _)

local notation "r₊" => (ℓ * R ^ (10 ^ 23 : ℝ))
local notation "c₊" => (D * ℓ ^ (-0.5 : ℝ) * R ^ (10 ^ 12 : ℝ))

lemma fast_diff :
    (A).J (fun v z => mW⟦v⟧ z - fast T.s (g v) (u₊ v) z) (c₊ * r₊) := by
  apply (((S.eD_bound S.adjusted_diff).mono (b := c₊ * r₊)
    (by dominance only [S.budget])).add
      ((S.eD_error S.adjusted_bound).mono (by dominance only [S.budget]))).congr
  evt [S.h.cat 1, S.adjusted_bound.cat 1] with h a
  filter_upwards [h, a] with z hh ha
  rw [eD_sub _ _ hh ha, sub_add_sub_cancel]
  rfl

lemma quad_approx : (A).J (fun v z => qW⟦v⟧ z -
    qN T.s z (Uframe 0) (fast T.s (g v) (u₊ v) z)) Pcost := by
  apply (S.quad_diff (r := r₊) (a := c₊) S.total_zero.frame (fun _ => Gauge.Sym.fixed _)
    (S.total_zero.frame_gap.mono (by dominance only [S.budget]))
    ((S.eD_bound S.h).mono (by dominance only [S.budget]))
    ((S.fast_bound S.adjusted_bound).mono (by dominance only [S.budget]))
    S.fast_diff).mono
  dominance only [S.budget, S.twice]

def named (s : Span) (G : Tube) (inp : Incoming) (y : X 4) : ℝ :=
  (fastCoef s G y) ^ 2 / s.dep y * Complex.normSq (G.chief s inp y)

omit fι S in
lemma collinear (inp : Incoming) (hc : CAt 1 (adjusted s G inp Q) z) :
    qN s z (Uframe 0) (fast s G (adjusted s G inp Q) z) s(0, 0) =
      named s G inp z.1 := by
  obtain ⟨y, t⟩ := z
  let h := Phase.spin (adjusted s G inp Q) (y, t)
  have project {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : M →L[ℝ] E)
      {f : ℝ → E} {v : E} (hf : HasDerivAt f v t)
      (he : ∀ a, L (adjusted s G inp Q (y, a)) = f a) : L h = v :=
    (L.hasFDerivAt.comp_hasDerivAt t (Phase.spin_deriv hc)).unique
      (hf.congr_of_eventuallyEq (Eventually.of_forall he))
  have hd : defect h = 0 := by
    refine project defectL (hasDerivAt_const t 0) fun a => ?_
    change defect (_ + _) = 0
    rw [defect_linear.map_add, defect_onlyTT, defect_onlyGauge, add_zero]
  have ht : tt h = Complex.I * ph t * G.chief s inp y := by
    refine project ttL ((ph_deriv t).mul_const _) fun a => ?_
    change tt (_ + _) = _
    rw [tt_linear.map_add, tt_onlyTT, tt_onlyGauge, add_zero]
    rfl
  have hf : fast s G (adjusted s G inp Q) (y, t) =
      fun i => (Pi.single 0 (fastCoef s G y) : X 4) i • h := by
    funext i
    by_cases hi : i = 0 <;> simp [fast, h, hi]
  rw [qN, Uframe, add_zero, invTen_nullTen, hf, quadratic_axis _ hd, ht]
  simp only [named, Pi.smul_apply, smul_eq_mul, pureEE, Pi.single_eq_same,
    Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_I, ph_norm, one_mul,
    div_eq_inv_mul, mul_assoc]

lemma precise :
    (A).J (fun v z => rem⟦v⟧ z s(0, 0) - named T.s (g v) (b v) z.1) Pcost := by
  have h : T.K.g.Dom (τ s(0, 0)) Pcost := by
    simp only [tau, band, ite_eq_left]
    dominance only [S.budget]
  have he : (A).J (fun v z => (qW⟦v⟧ z -
      qN T.s z (Uframe 0) (fast T.s (g v) (u₊ v) z)) s(0, 0)) Pcost :=
    S.quad_approx.clm (entry _)
  apply (((S.remainder_tau s(0, 0)).mono h).add he).congr
  evt [S.adjusted_bound.cat 1] with c
  filter_upwards [c] with z hz
  rw [Pi.sub_apply, Pi.sub_apply, sub_add_sub_cancel, collinear _ _ _ _ _ hz]

/-! ## Projection prices and crude estimate -/

lemma rem_tt :
    (A).J (fun v z => tt (rem⟦v⟧ z)) Tcost := by
  have slot (i : IdS) (hi : band i = 1) (hw : Ev (w₂ i = 1 * 1)) :
      (A).J (fun v z => rem⟦v⟧ z i) Tcost := by
    apply S.remainder
    · simp only [tau, hi]
      dominance only [S.budget, S.twice]
    · dominance only [S.budget, S.twice, hw]
  have h₁ := slot s(1, 1) (by decide) (Ev.all rfl)
  have h₂ := slot s(2, 2) (by decide) (Ev.all rfl)
  have h₃ := slot s(1, 2) (by decide) (Ev.all rfl)
  have hre := (h₁.sub h₂).clm ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  intro t
  simp only [tt, div_eq_inv_mul]
  exact (Gauge.Sym.prodMk (hre t) (h₃ t)).clm
    Complex.equivRealProdCLM.symm.toContinuousLinearMap

def namedG (s : Span) (G : Tube) (inp : Incoming) (y : X 4) : X 4 :=
  Pi.single 0 (named s G inp y)

lemma rem_gauge :
    (A).J (fun v z => gauge (rem⟦v⟧ z) - namedG T.s (g v) (b v) z.1)
      Gcost := by
  intro t
  apply Gauge.Sym.pi
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [Pi.sub_apply, gauge, namedG, Pi.single_eq_same]
    exact S.precise.mono (by dominance only [S.budget, S.twice]) t
  · have hb : band s(0, i) = 1 := by
      fin_cases i
      · exact (hi rfl).elim
      all_goals decide
    simp only [Pi.sub_apply, gauge, namedG, Pi.single_eq_of_ne hi, sub_zero]
    exact (S.remainder_edge _).mono (by simp only [hb]; dominance only [S.budget, S.twice]) t

lemma rem_crude : (A).J (fun v => rem⟦v⟧) Mc := by
  intro t
  apply Gauge.Sym.pi
  intro i
  exact (S.remainder_edge i).mono (by
    unfold band
    split_ifs <;> dominance only [S.budget, S.twice]) t

/-! ## Metric decomposition and the mean equation -/

def anchor (s : Span) (G : Tube) (Q : State) (y : X 4) : M :=
  (G.linM s).apply Q.p y - (s.dep y * G.ν y) • Q.η y

def Lh := (G.linM s).circle s Q.h z

lemma decomp : (A).Around fun z =>
    (g z.1).met T.s (q z.1).toFields z.2 =
      anchor⟦z.1⟧ z.2.1 +
        (Lh⟦z.1⟧ z.2 + V⟦z.1⟧ z.2) +
        rem⟦z.1⟧ z.2 := by
  evt [S.regular_around, S.valid_metric, S.total.cat 2, S.mean_metric.lift.cat 2,
    S.h.cat 2] with r v c p₀ h
  filter_upwards [r, v, c, p₀, h] with z hr hv hc hp hh
  have eq : ((g z.1).linM T.s).circle T.s (q z.1).total z.2 = _ :=
    Lin.circle_add _ _ hp hh
  rw [hr.met_eq hc hv, eq]
  have key (a b c n v : M) :
      a + b - c + n = a - c + (b + v) + (n - v) := by abel
  exact key _ _ _ _ _

lemma Lh_cost : (A).J (fun v => Lh⟦v⟧) Mc :=
  (S.circle S.pricedM S.h).mono (by dominance only [S.budget])

lemma anchor_cost : (A).J (fun v z => anchor⟦v⟧ z.1) Mc := by
  unfold anchor
  apply Phase.J.sub
  · exact (S.circle S.pricedM S.mean_metric.lift).mono (by dominance only [S.budget])
  have hv : (A).J (fun v z => (g v).ν z.1) (F ^ 4) := by
    simpa only [sub_sub_cancel] using S.ν'_full.sub
      (S.ν'_change.mono (by dominance only [S.budget]))
  intro t
  apply (Gauge.Sym.smul (Gauge.Sym.mul (S.dep (S.sky t)) (hv t)) (S.eta.lift t)).mono
  dominance only [S.budget]

abbrev IntAt (f : CirclePt → M) (y : X 4) : Prop :=
  IntervalIntegrable (fun t => f (y, t)) MeasureTheory.volume 0 (2 * Real.pi)

omit fι S in
lemma mean_decomp {w l v r : CirclePt → M} {y : X 4} {a : M}
    (he : ∀ t ∈ Set.uIcc 0 (2 * Real.pi), w (y, t) = a + (l (y, t) + v (y, t)) + r (y, t))
    (hl : IntAt l y) (hv : IntAt v y) (hr : IntAt r y)
    (hl₀ : Cyc.mean l y = 0) (hv₀ : Cyc.mean v y = 0) :
    a - Cyc.mean w y = -Cyc.mean r y := by
  have hc : IntAt (fun _ => a) y := intervalIntegrable_const
  unfold Cyc.mean at *
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_add
    (hc.add (hl.add hv)) hr, intervalIntegral.integral_add hc (hl.add hv),
    intervalIntegral.integral_add hl hv, intervalIntegral.integral_const, sub_zero,
    smul_add, smul_add, smul_add, inv_smul_smul₀ (by positivity), hl₀, hv₀,
    add_zero, add_zero, sub_add_cancel_left]

lemma y_eq (i : IdS) : (A).Here fun z =>
    ySrc⟦z.1⟧ z.2 i =
      -Cyc.mean (fun w => rem⟦z.1⟧ w i) z.2 := by
  evt [S.decomp.band, S.Lh_cost.integrable, S.V_cost.integrable, S.rem_crude.integrable,
    S.h.line S.h_per 2, S.h_per, S.h_mean] with e l v r c hp hm
  filter_upwards [e, l, v, r, c] with z he hl hv hr hc
  have hl₀ : Cyc.mean (Lh⟦z.1⟧) z.2 = 0 := by
    unfold Lh
    rw [Lin.mean_circle _ _ (hp _) _ hc, hm]
    exact Lin.apply_zero ..
  have hv₀ : Cyc.mean (V⟦z.1⟧) z.2 = 0 := by
    apply Eq.trans _ (mean_linear T.s z.2 (hp _) (hm _) hc
      ((g z.1).bmDiff T.s z.2 ((q z.1).p z.2)))
    exact Cyc.mean_congr fun _ => rfl
  have eq : ySrc⟦z.1⟧ z.2 = _ := mean_decomp he hl hv hr hl₀ hv₀
  rw [eq]
  change entry i (-Cyc.mean _ _) =
    -Cyc.mean (fun w => entry i (rem⟦z.1⟧ w)) _
  unfold Cyc.mean
  rw [map_neg, map_smul, (entry i).intervalIntegral_comp_comm hr]

/-! ## Oscillatory sources and triangularity

Split the metric paraxial operator `Ah` according to the three **input**
projections, denoting its three outputs (still tensors) by At, Ag, Ad.
We compare this to the diagonal blocks applied to their respective
inputs. In particular, the gauge-to-TT cross term is exactly zero;
this is why we can use a tighter source bound here for TT than gauge.
-/

def Ah := (G.metricLead s).apply s Q.h z
def At := (G.metricLead s).apply s (fun y => onlyTT (tt (Q.h y))) z
def Ag := (G.metricLead s).apply s (fun y => onlyGauge (gauge (Q.h y))) z
def Ad := (G.metricLead s).apply s (fun y => onlyDefect (defect (Q.h y))) z

section
omit fι S
variable {s G Q z}

lemma lead_sum (hc : CAt 2 Q.h z) :
    Ah s G Q z = At s G Q z + Ag s G Q z + Ad s G Q z := by
  have ht : CAt 2 (fun y => onlyTT (tt (Q.h y))) z := (hc.clm ttL).clm onlyTTL
  have hg : CAt 2 (fun y => onlyGauge (gauge (Q.h y))) z :=
    (hc.clm gaugeL).clm onlyGaugeL
  have hd : CAt 2 (fun y => onlyDefect (defect (Q.h y))) z :=
    (hc.clm defectL).clm onlyDefectL
  unfold At Ag Ad
  rw [← Lead.apply_add _ _ ht hg, ← Lead.apply_add _ _ (ht.add hg) hd]
  simp only [ten_split, Ah]

lemma tt_At (hc : CAt 2 Q.h z) :
    tt (At s G Q z) = (G.ttLead s).apply s (fun y => tt (Q.h y)) z := by
  have ht : CAt 2 (fun y => tt (Q.h y)) z := hc.clm ttL
  simpa only [tt_asCLM, onlyTT_asCLM] using! apply_block_inj (asCLM tt) (asCLM onlyTT)
    (by intro v; rw [tt_asCLM, onlyTT_asCLM, tt_onlyTT]) s (G.metricLead s) ht

lemma gauge_Ag (hc : CAt 2 Q.h z) :
    gauge (Ag s G Q z) = (G.gaugeLead s).apply s (fun y => gauge (Q.h y)) z := by
  have hg : CAt 2 (fun y => gauge (Q.h y)) z := hc.clm gaugeL
  simpa only [gauge_asCLM, onlyGauge_asCLM] using! apply_block_inj (asCLM gauge) (asCLM onlyGauge)
    (by intro v; rw [gauge_asCLM, onlyGauge_asCLM, gauge_onlyGauge]) s (G.metricLead s) hg

lemma tt_Ag (hc : CAt 2 Q.h z) (hx : Tube.Axis s G (axisKey z.1)) :
    tt (Ag s G Q z) = 0 := by
  have hg : CAt 2 (fun y => gauge (Q.h y)) z := hc.clm gaugeL
  have huv := hg.clm (asCLM onlyGauge)
  unfold Ag
  rw [← tt_asCLM, ← onlyGauge_asCLM, Lead.apply_block _ _ _ 0 huv,
    pd_clm _ _ (hg.differentiableAt (by decide))]
  simp only [tt_asCLM, onlyGauge_asCLM, zero_apply, sub_zero,
    hx.tt_row _ (defect_onlyGauge _), tt_onlyGauge, Lead.apply_zero, smul_zero,
    mul_zero, sub_zero, add_zero]

end

omit fι in
lemma axis_valid : (A).Here fun z => Tube.Axis T.s (g z.1) (axisKey z.2) := by
  evt [Inner.axis S.geo (S.valid.axis_in S.mem)] with h
  exact (show ContinuousAt (fun z : P × X 4 => (z.1, axisKey z.2)) (p, x) by
    unfold axisKey; fun_prop).eventually h

lemma paraxial_gap :
    (A).J (fun v z => Lh⟦v⟧ z - Ah⟦v⟧ z) Tcost := by
  apply (fuse_h S.valid S.mem (S.wave_m.parax S.valid S.h_bound).2 j).mono
  dominance only [carrier_rate T x j 1.5 (10 ^ 10), S.budget]

lemma Ad_cost : (A).J (fun v => Ad⟦v⟧) Tcost := by
  apply (fuse_h S.valid S.mem (S.lead_m (h_clm S.defect_bound onlyDefectL)) j).mono
  dominance only [carrier_rate T x j 2.5 (10 ^ 11), S.budget]

lemma At_cost : (A).J (fun v => At⟦v⟧) Gcost := by
  have ht : T.H p (fun v z => tt ((q v).h z)) (carrier T 1.5 (10 ^ 9)) := by
    apply h_iff.mpr
    intro y hy k
    have hc := h_iff.mp S.chief_h y hy k
    have hd := h_iff.mp S.tt_bound y hy k
    simpa only [add_sub_cancel] using hc.add (hd.mono (by
      unfold carrier; dominance only [S.budget]))
  apply (fuse_h S.valid S.mem (S.lead_m (h_clm ht onlyTTL)) j).mono
  dominance only [carrier_rate T x j 1.5 (10 ^ 9), S.budget]

/-- The three pieces that are small even without projection. -/
def tax :=
  Ad s G Q z + (Lh s G Q z - Ah s G Q z) + V s G Q z

lemma tax_cost : (A).J (fun v => tax⟦v⟧) Tcost :=
  (S.Ad_cost.add S.paraxial_gap).add S.V_cost

lemma decomp' : (A).Around fun z =>
    (g z.1).met T.s (q z.1).toFields z.2 =
      anchor⟦z.1⟧ z.2.1 +
        (At⟦z.1⟧ z.2 + Ag⟦z.1⟧ z.2) +
        tax⟦z.1⟧ z.2 + rem⟦z.1⟧ z.2 := by
  evt [S.decomp, S.h.cat 2] with e c
  filter_upwards [e, c] with z he hc
  have key (a b c l v r : M) :
      a + (l + v) + r = a + b + (c + (l - (b + c)) + v) + r := by abel
  rw [he, tax, lead_sum hc]
  exact key ..

omit S fι in
lemma negJ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℋ (P → CirclePt → E)} {a : ℋ ℝ} (h : (A).J u a) :
    (A).J (fun v z => -u v z) a := fun t => Gauge.Sym.neg (h t)

-- end internal

/-! ## Conclusions (prices near top) -/

/-- Coarse bound for the full metric residual. -/
public theorem met_bound : (A).J (fun v => (g v).met T.s (q v).toFields) Mc := /-impl-/
  ((S.anchor_cost.add (S.Lh_cost.add (S.V_cost.mono
    (by dominance only [S.budget])))).add S.rem_crude).congr S.decomp

/-- Bound for the metric edge source, by band. -/
public theorem y_edge (i : IdS) :
    (A).Base (fun v y => ySrc T.s (g v) (q v) y i) (ec * W ^ (2 - band i)) := /-impl-/
  (Gauge.Sym.neg (S.remainder_edge i).mean).congr (S.y_eq i)

/-- Leading collinear term in the ee component of the edge source. -/
public theorem y_precise :
    (A).Base (fun v y => ySrc T.s (g v) (q v) y s(0, 0) +
        (fastCoef T.s (g v) y) ^ 2 / T.s.dep y *
          Complex.normSq ((g v).chief T.s (b v) y)) Pcost := /-impl-/ by
  have h := (S.remainder_edge s(0, 0)).mean_sub S.precise
  apply (Gauge.Sym.neg h).congr
  evt [S.y_eq s(0, 0)] with he
  filter_upwards [he] with z hz
  rw [hz, Cyc.mean_base, neg_sub, neg_add_eq_sub]
  rfl

/-- Bound for the oscillatory TT source. -/
public theorem tt_src :
    (A).J (fun v => ttSrc T.s (g v) (q v)) Tcost := /-impl-/ by
  have htax : (A).J (fun v z => tt (tax⟦v⟧ z)) Tcost :=
    S.tax_cost.clm ttL
  apply (negJ (htax.add S.rem_tt)).osc_of (fun v y => -tt (anchor⟦v⟧ y))
  evt [S.decomp', S.h.cat 2, S.axis_valid.lift] with e c a
  filter_upwards [e, c, a] with z he hc ha
  have key (a b c r : ℂ) : b - (a + b + c + r) = -a + -(c + r) := by abel
  simp only [he, tt_linear.map_add, tt_Ag hc ha, add_zero]
  rw [← tt_At hc]
  exact key ..

/-- Bound for the oscillatory gauge source. -/
public theorem gauge_src :
    (A).J (fun v => gaugeSrc T.s (g v) (q v)) Gcost := /-impl-/ by
  have htax : (A).J (fun v z => gauge (tax⟦v⟧ z)) Gcost :=
    (S.tax_cost.clm gaugeL).mono (by dominance only [S.budget])
  have ht : (A).J (fun v z => gauge (At⟦v⟧ z)) Gcost :=
    S.At_cost.clm gaugeL
  apply (negJ ((ht.add htax).add S.rem_gauge)).osc_of
    (fun v y => -gauge (anchor⟦v⟧ y) - namedG T.s (g v) (b v) y)
  evt [S.decomp', S.h.cat 2] with e c
  filter_upwards [e, c] with z he hc
  have key (a b u c r n : X 4) :
      b - (a + (u + b) + c + r) = -a - n + -(u + c + (r - n)) := by abel
  simp only [he, gauge_linear.map_add]
  rw [← gauge_Ag hc]
  exact key ..

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.Spot
