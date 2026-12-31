module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveTransportOpCont -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierOffsetAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportSignDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportRicFormula
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierLift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore

/-!
# Symbol actions on curves

Coordinate differentiability is convenient for PDO equations.
Use it with strong continuity in an appropriate norm.

* Shift by Sobolev powers (`up` on vectors, `shiftM` on symbols).
* Pairing continuous, Leibniz for such curves (`Der.pair`).
* Time-dependent PDO on such curves. Work in the setting of
  `TS` (estimates along ultrafilter): get actual continuity and
  coordinate derivatives eventually. In particular, for calculus on
  just a single interval one can apply this to constant sequences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive Wave.FastMat

@[expose] public section
noncomputable section

section
namespace Wave

namespace HF

open Torus PDO
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {ι : Type}

/-! ## Weights and pairing -/

/-- Compatibility; prefer using `Torus.liftR` in applications. -/
theorem lift_eq {R : ℝ} (h : 1 ≤ R) (j : ℝ) :
    liftR R j = (Torus.liftR R j : V d ι → V d ι) := /-impl-/ by
  funext u i k
  unfold liftR Torus.liftR wtR
  rw [max_eq_right h]

theorem up_eq (j : ℝ) : up j = (Torus.liftR 1 j : V d ι → V d ι) := /-impl-/
  lift_eq le_rfl _

theorem up_zero (u : V d ι) : up 0 u = u := /-impl-/ by
  rw [up_eq, liftR_zero]

theorem up_up (j k : ℝ) (u : V d ι) : up j (up k u) = up (j+k) u := /-impl-/ by
  rw [up_eq, up_eq, up_eq, liftR_add]

theorem up_add (j : ℝ) (u v : V d ι) : up j (u+v) = up j u + up j v := /-impl-/ by
  funext i k
  exact smul_add _ (u i k) (v i k)

theorem up_sub (j : ℝ) (u v : V d ι) : up j (u-v) = up j u - up j v := /-impl-/ by
  funext i k
  exact smul_sub _ (u i k) (v i k)

variable [Fintype ι] {s t : ℝ} {u v : V d ι}

theorem has_up : (H d ι).Has s (up t u) ↔ (H d ι).Has (s+t) u := /-impl-/ by
  unfold H
  rw [up_eq, ← torR_one, has_liftR_iff]

theorem norm_up (s t : ℝ) (u : V d ι) :
    (H d ι).norm s (up t u) = (H d ι).norm (s+t) u := /-impl-/ by
  unfold H
  rw [up_eq, ← torR_one, norm_liftR]

theorem op_up (s t : ℝ) : (H d ι).Op (s+t) (H d ι) s (up t) 1 := /-impl-/ by
  unfold H
  rw [up_eq, ← torR_one]
  exact op_liftR ..

theorem rpair_comm (u v : V d ι) : rpair u v = rpair v u := /-impl-/ by
  unfold rpair
  nth_rw 1 [← Complex.conj_re]
  simp_rw [map_sum, Complex.conj_tsum, map_mul, starRingEnd_self_apply]
  simp_rw [mul_comm (u _ _)]

theorem rpair_eq (hu : (H d ι).Has s u) (hv : (H d ι).Has t v) (hs : 0 ≤ s+t) :
    rpair u v = ((H d ι).pair u v).re := /-impl-/ by
  rw [hu.pair_pi (hv.lower (neg_le_iff_add_nonneg'.mpr hs)), tsum_fintype]
  rfl

theorem opM_zero (τ : ℝ) (a : Symb d (EndMat ι)) : opM τ a 0 = 0 := /-impl-/ by
  simpa using opM_smul τ 0 a 0

theorem opM_scalar_freq [DecidableEq ι] (τ : ℝ) (f : X d → ℝ) (u : V d ι) :
    opM τ (fun z => f z.2 • (1 : EndMat ι)) u = fun i k => f (lat k) • u i k := /-impl-/ by
  rw [opM_freq τ (fun z => f z • (1 : EndMat ι))]
  funext i k
  simp [Matrix.one_apply]

theorem opM_weightM [DecidableEq ι] (τ : ℝ) {R : ℝ} (h : 1 ≤ R) (j : ℝ) :
    opM τ (weightM ι R j) = (Torus.liftR R j : V d ι → V d ι) := /-impl-/ by
  funext u
  erw [opM_scalar_freq τ (fun z => brR R z ^ j)]
  funext i k; simp [Torus.liftR, wtR, max_eq_right h]

theorem op_to_torR (R s : ℝ) :
    (H d ι).Op s ((torR d R).pi ι) s id (max 1 R ^ max s 0) := /-impl-/ by
  suffices (tor d).Op s (torR d R) s id (max 1 R ^ max s 0) from this.pi ι
  exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun h => bd_to_torR h R⟩

theorem op_of_torR (R s : ℝ) :
    ((torR d R).pi ι).Op s (H d ι) s id (max 1 R ^ max (-s) 0) := /-impl-/ by
  suffices (torR d R).Op s (tor d) s id (max 1 R ^ max (-s) 0) from this.pi ι
  exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun h => bd_of_torR h⟩

variable {I : Set ℝ} {x x' y y' : ℝ → V d ι}

/-- Sobolev continuity is insensitive to changing the low-frequency floor. -/
theorem contOn_torR (R : ℝ) :
    ((torR d R).pi ι).ContOn s x I ↔ (H d ι).ContOn s x I := /-impl-/
  ⟨(op_of_torR R s).contOn, (op_to_torR R s).contOn⟩

theorem contOn_liftR (R : ℝ) (j : ℝ) :
    (H d ι).ContOn s (fun t => Torus.liftR R j (x t)) I ↔
    (H d ι).ContOn (s+j) x I := /-impl-/ by
  rw [← contOn_torR R, ← contOn_torR R]
  refine ⟨fun h => ?_, (op_liftR ..).contOn⟩
  refine ((op_liftR d ι R (s+j) (-j)).contOn (by simpa using h)).congr fun t _ => ?_
  dsimp only
  rw [← liftR_add, neg_add_cancel, liftR_zero]

theorem contOn_up (j : ℝ) :
    (H d ι).ContOn s (fun t => up j (x t)) I ↔ (H d ι).ContOn (s+j) x I := /-impl-/ by
  rw [up_eq, contOn_liftR]

/-! ## Curve calculus -/

section
omit [Fintype ι]

theorem Der.congr (h : Der I x x') (h1 : Set.EqOn x y I) (h2 : Set.EqOn x' y' I) :
    Der I y y' := /-impl-/ by
  intro i k r hr
  rw [← h2 hr]
  exact (h i k r hr).congr (fun _ hz => by rw [h1 hz]) (by rw [h1 hr])

theorem Der.add (h : Der I x x') (g : Der I y y') : Der I (x+y) (x'+y') := /-impl-/
  fun i k r hr => (h i k r hr).add (g i k r hr)

theorem Der.sub (h : Der I x x') (g : Der I y y') : Der I (x-y) (x'-y') := /-impl-/
  fun i k r hr => (h i k r hr).sub (g i k r hr)

theorem Der.liftR (h : Der I x x') (R j : ℝ) :
    Der I (fun t => Torus.liftR R j (x t)) (fun t => Torus.liftR R j (x' t)) := /-impl-/
  fun i k r hr => (h i k r hr).const_smul (wtR R k ^ j)

theorem Der.up (h : Der I x x') (j : ℝ) :
    Der I (fun t => up j (x t)) (fun t => up j (x' t)) := /-impl-/ by
  rw [up_eq]
  exact h.liftR 1 j

end

open Filter Topology

theorem lim_pair {l : Filter ℝ} (hx : (H d ι).Lim s x l u) (hy : (H d ι).Lim t y l v)
    (hs : 0 ≤ s+t) :
    Tendsto (fun r => (H d ι).pair (x r) (y r)) l (𝓝 ((H d ι).pair u v)) := /-impl-/ by
  obtain ⟨f, a, hf, rfl, h⟩ := hx.rep
  obtain ⟨g, b, hg, rfl, k⟩ := (hy.lower (neg_le_iff_add_nonneg'.mpr hs)).rep
  rw [HScale.pair_inner]
  have h₁ := ((H d ι).encode s).continuous.continuousAt.tendsto.comp h
  have h₂ := ((H d ι).encode (-s)).continuous.continuousAt.tendsto.comp k
  apply (h₁.inner h₂).congr'
  filter_upwards [hf, hg] with r hr hr'
  rw [hr, hr', HScale.pair_inner]
  rfl

theorem continuousOn_rpair (hx : (H d ι).ContOn s x I) (hy : (H d ι).ContOn t y I)
    (hs : 0 ≤ s+t) : ContinuousOn (fun r => rpair (x r) (y r)) I := /-impl-/ by
  suffices c : ContinuousOn (fun r => (H d ι).pair (x r) (y r)) I from
    (Complex.continuous_re.comp_continuousOn c).congr fun _ hr => rpair_eq (hx.has hr) (hy.has hr) hs
  exact fun r hr => lim_pair (hx r hr) (hy r hr) hs

theorem Der.prim (h : Der I x x') (hi : I.OrdConnected) (hx' : (H d ι).ContOn s x' I) :
    (H d ι).Prim x x' I := /-impl-/
  (H d ι).prim_of_deriv hi hx'.read fun k => h k.1 k.2

theorem Der.lim_slope (h : Der I x x') (hi : I.OrdConnected) (hx : (H d ι).ContOn s x I)
    (hx' : (H d ι).ContOn s x' I) (r : ℝ) (hr : r ∈ I) :
    (H d ι).Lim s (slope x r) (𝓝[I \ {r}] r) (x' r) := /-impl-/ by
  have d₁ := (h.prim hi hx').deriv hx' hi hr (hx.has hr)
  rw [hasDerivWithinAt_iff_tendsto_slope, ← HScale.lim_val_iff] at d₁
  rw [(hx'.has hr).pack_val] at d₁
  apply d₁.congr
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [slope_def_module, slope_def_module, HScale.Space.val_smul_real]
  change _ • (((H d ι).pack _ (x a)).val - ((H d ι).pack _ (x r)).val) = _
  rw [(hx.has hr).pack_val, (hx.has ha.1).pack_val]

/-- Moving versus fixed test in a pairing, with just continuity on the other factor. -/
theorem Der.pair_moving (g : Der I y y') (hi : I.OrdConnected)
    (hx : (H d ι).ContOn s x I) (hy : (H d ι).ContOn (-s) y I)
    (hy' : (H d ι).ContOn (-s) y' I) (r : ℝ) (hr : r ∈ I) :
    HasDerivWithinAt (fun p => (H d ι).pair (x p) (y p) - (H d ι).pair (x p) (y r))
      ((H d ι).pair (x r) (y' r)) I r := /-impl-/ by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (lim_pair ((hx r hr).mono (nhdsWithin_mono r Set.sdiff_subset))
    (g.lim_slope hi hy hy' r hr) (by simp)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have e := (hx.has hz.1).pair_add_right ((hy.has hz.1).sub (hy.has hr)) (hy.has hr)
  rw [sub_add_cancel] at e
  rw [slope_def_module, slope_def_module, sub_self, sub_zero, e, add_sub_cancel_right,
    ← Complex.coe_smul, HScale.pair_smul_right, ← smul_eq_mul, Complex.coe_smul]

/-- Different levels for values and derivatives: take slopes in a lower
level where the curve is strongly differentiable; for the quantity paired
against them use continuity in the original level. -/
theorem Der.pair {s' t' : ℝ} (h : Der I x x') (g : Der I y y') (hi : I.OrdConnected)
    (hx : (H d ι).ContOn s x I) (hx' : (H d ι).ContOn s' x' I)
    (hy : (H d ι).ContOn t y I) (hy' : (H d ι).ContOn t' y' I)
    (hs : 0 ≤ s+t) (hs' : 0 ≤ s'+t) (ht' : 0 ≤ s+t')
    (r : ℝ) (hr : r ∈ I) :
    HasDerivWithinAt (fun r => (H d ι).pair (x r) (y r))
      ((H d ι).pair (x' r) (y r) + (H d ι).pair (x r) (y' r)) I r := /-impl-/ by
  have a := g.pair_moving hi hx (hy.lower (neg_le_iff_add_nonneg'.mpr hs))
    (hy'.lower (neg_le_iff_add_nonneg'.mpr ht')) r hr
  have b := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt r
    (h.pair_moving hi (hy.has hr).contOn_const (hx.lower (neg_le_iff_add_nonneg.mpr hs))
      (hx'.lower (neg_le_iff_add_nonneg.mpr hs')) r hr)
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_sub,
    HScale.pair_conj] at b
  simpa only [sub_add_cancel, add_sub_cancel] using
    (b.add_const ((H d ι).pair (x r) (y r))).fun_add a

theorem Der.rpair {s' t' : ℝ} (h : Der I x x') (g : Der I y y') (hi : I.OrdConnected)
    (hx : (H d ι).ContOn s x I) (hx' : (H d ι).ContOn s' x' I)
    (hy : (H d ι).ContOn t y I) (hy' : (H d ι).ContOn t' y' I)
    (hs : 0 ≤ s+t) (hs' : 0 ≤ s'+t) (ht' : 0 ≤ s+t')
    (r : ℝ) (hr : r ∈ I) :
    HasDerivWithinAt (fun r => rpair (x r) (y r))
      (rpair (x' r) (y r) + rpair (x r) (y' r)) I r := /-impl-/ by
  have p := h.pair g hi hx hx' hy hy' hs hs' ht' r hr
  have e z (hz : z ∈ I) := rpair_eq (hx.has hz) (hy.has hz) hs
  rw [rpair_eq (hx'.has hr) (hy.has hr) hs', rpair_eq (hx.has hr) (hy'.has hr) ht',
    ← Complex.add_re]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r p).congr e (e _ hr)

end HF
end Wave
end

namespace PDO.Plan

open Wave.HF Torus
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {P : Plan d} {ι κ : Type} [Fintype ι] [Fintype κ]
  {T : Clock} {A : ℋ ℝ} {s t m τ : ℝ}

/-! ## Instantaneous action; shift of symbols -/

section
variable {a : ℋ (Symb d (Matrix ι κ ℂ))} {x y : ℋ (V d κ)}

theorem S.opM_sub (ha : P.S m A a) (τ : ℝ)
    (hx : Ev (((torR d P.R).pi κ).Has s x)) (hy : Ev (((torR d P.R).pi κ).Has t y)) :
    Ev (opM τ a (x-y) = opM τ a x - opM τ a y) := /-impl-/ by
  obtain ⟨_, _, h⟩ := ha.opM_bound τ (min s t)
  evt [h, hx, hy]
  exact h.sub (hx.lower (min_le_left ..)) (hy.lower (min_le_right ..))

variable [DecidableEq ι] [DecidableEq κ]

theorem strong_weightM (P : Plan d) (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℝ) :
    P.Strong 1 ⊤ j 1 (weightM ι P.R j) := /-impl-/
  ((P.strong_weight j).smul (Strong.const (1 : Matrix ι ι ℂ))).relabel (add_zero _) (one_mul _)

theorem S.shiftM (ha : P.S m A a) (j : ℝ) : P.S m A (shiftM P.R j a) := /-impl-/ by
  have h := (P.strong_weightM ι j).sy.compM
    (ha.compM (P.strong_weightM κ (-j)).sy (1/2)) (1/2)
  unfold Wave.HF.shiftM
  simpa only [add_comm m, add_neg_cancel_left, one_mul, mul_one] using h

theorem S.opM_shiftM (ha : P.S m A a) (j : ℝ) (hx : Ev ((H d κ).Has s x)) :
    Ev (opM (1/2) (Wave.HF.shiftM P.R j a) x =
      Torus.liftR P.R j (opM (1/2) a (Torus.liftR P.R (-j) x))) := /-impl-/ by
  have hu : Ev (((torR d P.R).pi κ).Has s x) := by
    evt [hx]
    rwa [torR_pi_has]
  have hp := (P.strong_weightM ι j).sy
  have hn := (P.strong_weightM κ (-j)).sy
  evt [P.one_le_R, hp.opM_compM (ha.compM hn (1/2)) (1/2) hu, ha.opM_compM hn (1/2) hu]
    with hR h₁ h₂
  unfold Wave.HF.shiftM
  rw [h₁, h₂, opM_weightM _ hR, opM_weightM _ hR]

end

/-! ## Time-dependent PDO -/

variable {q : ℕ∞} {a : ℋ (ℝ → Symb d (Matrix ι κ ℂ))} {I : ℋ (Set ℝ)}
  {x x' : ℋ (ℝ → V d κ)}

open Filter Topology

local notation "H'" => (HScale.pi (torR d P.R))

theorem TS.opM_bound (ha : P.TS T q m A a) (τ s : ℝ) :
    ∃ C : ℋ ℝ, P.g.Dom C A ∧
      Ev (∀ t ∈ T.dom, (H' κ).Op s (H' ι) (s-m) (opM τ (a t)) C) := /-impl-/ by
  obtain ⟨c, hc, le⟩ := Gauge.Dom.uniform (G := P.g) (E := ℝ) (I := ℝ × V d κ)
    (p := fun tu : ℝ × V d κ => tu.1 ∈ T.dom ∧ (H' κ).Has s tu.2)
    (x := fun tu => (H' ι).norm (s-m) (opM τ (a tu.1) tu.2))
    (a := fun tu => A * (H' κ).norm s tu.2) fun tu h => by
      obtain ⟨ht, hu⟩ := Ev.and_iff.mp h
      exact (ha.eval tu.1 ht).opM_dom (k := s) (u := tu.2) τ hu
  refine ⟨c * |A|, ?_, Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_⟩
  · simpa only [one_mul] using hc.mul_real (Gauge.Dom.refl : P.g.Dom A A).abs_left
  obtain ⟨_, _, o⟩ := (ha.eval t ht).opM_bound τ s
  evt [le, ht, o]
  refine { o with bd := ?_ }
  intro x r hr
  apply (o.has hr.has).bd.mono
  have h := le.2 (t, x) ⟨ht, hr.has⟩
  rw [abs_mul, abs_of_nonneg (HScale.norm_nonneg ..), ← mul_assoc] at h
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hr.norm_le
    (mul_nonneg (zero_le_one.trans le.1) (abs_nonneg _))))

-- begin internal

omit [Fintype ι] in
private theorem basis_eval (R : ℝ) (b : Symb d (Matrix ι κ ℂ)) (j : κ × Z d) (i : ι × Z d) :
    opM τ b (((torR d R).pi κ).basis j) i.1 i.2 =
      kernel τ (entry b i.1 j.1) i.2 j.2 := by
  classical
  unfold opM
  rw [Finset.sum_apply]
  have e (c : κ) (l : Z d) :
      ((torR d R).pi κ).basis j c l = HScale.unitSeq j (c, l) := rfl
  rcases j with ⟨j, k⟩
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [op, e, HScale.unitSeq]
  · intro c _ h
    simp [op, e, HScale.unitSeq, h]

-- end internal

/-- Strong continuity after the expected loss of m. First check on basis
vectors (continuity of coefficients of the kernel; Rellich); then density. -/
theorem TS.opM_contOn (ha : P.TS T q m A a) (τ : ℝ) (hi : Ev (I ⊆ T.dom))
    (hx : Ev ((H d κ).ContOn s x I)) :
    Ev ((H d ι).ContOn (s-m) (fun t => opM τ (a t) (x t)) I) := /-impl-/ by
  obtain ⟨_, _, ho⟩ := ha.opM_bound τ s
  obtain ⟨_, _, hp⟩ := ha.opM_bound τ (s+1)
  evt [ho, hp, hi, hx, Ev.forall_finite.mpr (fun i => Ev.forall_finite.mpr
    fun j => (ha.entry i j).continuous_kernel τ)]
    with ho hp hi hx hc
  rw [← contOn_torR P.R] at hx ⊢
  refine hx.op_entries ((proper_torR d P.R).pi ι) (fun r hr => ho r (hi hr))
    (fun r hr => hp r (hi hr)) (by linarith only) fun j i => ?_
  refine ((hc i.1 j.1 i.2 j.2).mono hi).congr fun r _ => ?_
  exact basis_eval P.R (a r) j i

-- begin internal

open scoped ComplexConjugate

private def row (τ : ℝ) (b : Symb d (Matrix ι κ ℂ)) (i : ι × Z d) : V d κ :=
  opM (1-τ) (fun z => (b z).conjTranspose) ((H d ι).basis i)

omit [Fintype κ] in
private theorem row_eval (b : Symb d (Matrix ι κ ℂ)) (i j k) :
    row τ b i j k = conj (kernel τ (entry b i.1 j) i.2 k) := by
  refine (basis_eval 1 (fun z => (b z).conjTranspose) i (j, k)).trans ?_
  simpa only [sub_sub_cancel] using! kernel_star (1-τ) (entry b i.1 j) k i.2

private theorem row_ct (ha : P.TS T q m A a) (τ s : ℝ) (i : ℋ (ι × Z d)) (hi : Ev (I ⊆ T.dom)) :
    Ev ((H d κ).ContOn s (fun r => row τ (a r) i) I) := by
  rw [← add_sub_cancel_right s m]
  exact ha.conjTranspose.opM_contOn (1-τ) hi
    (Ev.all ((H d ι).fast_basis i (s+m)).contOn_const)

private theorem row_d (ha : P.TS T q m A a) (hq : 1 ≤ q) (τ : ℝ)
    (i : ℋ (ι × Z d)) (hi : Ev (I ⊆ T.dom)) :
    Ev (Der I (fun r => row τ (a r) i) (fun r => row τ (dt a r) i)) := by
  evt [Ev.forall_finite.mpr (fun p => Ev.forall_finite.mpr fun j =>
    (ha.entry p j).hasDeriv_kernel hq τ),
    ha.dts_entry 1 (by simpa), hi] with h he hi
  intro j k r hr
  simp only [row_eval]
  simp only [dts] at he
  rw [← he r (hi hr)]
  exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (h i.1 j i.2 k r (hi hr))).hasDerivWithinAt

private theorem row_pair (ha : P.TS T q m A a) (τ : ℝ)
    (i : ℋ (ι × Z d)) (hi : Ev (I ⊆ T.dom)) (hx : Ev ((H d κ).ContOn s x I)) :
    Ev (∀ r ∈ I, (H d κ).pair (row τ (a r) i) (x r) = opM τ (a r) (x r) i.1 i.2) := by
  refine Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
  have h := ha.eval r (by evt [hi, hr]; exact hi hr)
  have u : Ev ((H' κ).Has s (x r)) := by
    evt [hx, hr]
    rw [torR_pi_has]
    exact hx.has hr
  evt [h.opM_pair τ u (Ev.all ((H' ι).fast_basis i (m-s))) (by linarith only)] with e
  let : (H' ι).Solid := ⟨fun _ => rfl⟩
  erw [HScale.pair_basis] at e
  exact e.symm

-- end internal

/-- Differentiate using the pairing lemma on rows. A row (adjoint
operator applied to a basis vector) is strongly continuous in any
required level; coordinate derivatives from derivatives of the kernel. -/
theorem TS.opM_der (ha : P.TS T q m A a) (hq : 1 ≤ q) (τ : ℝ)
    (hi : Ev (I ⊆ T.dom)) (hi' : Ev I.OrdConnected) (hd : Ev (Der I x x'))
    (hx : Ev ((H d κ).ContOn s x I)) (hx' : Ev ((H d κ).ContOn t x' I)) :
    Ev (Der I (fun t => opM τ (a t) (x t))
      (fun t => opM τ (PDO.dt a t) (x t) + opM τ (a t) (x' t))) := /-impl-/ by
  have hb := ha.dt (q' := 0) (by simpa)
  unfold Der
  refine Ev.forall_iff.mpr fun i => Ev.forall_iff.mpr fun k => ?_
  evt [hi', hd, hx, hx', row_ct ha τ (max (-s) (-t)) (i, k) hi, row_ct hb τ (-s) (i, k) hi,
    row_d ha hq τ (i, k) hi, row_pair ha τ (i, k) hi hx, row_pair hb τ (i, k) hi hx,
    row_pair ha τ (i, k) hi hx'] with hi' hd hx hx' hc hc' hp e e₁ e₂
  intro r hr
  have h := hp.pair hd hi' hc hc' hx hx'
    (neg_le_iff_add_nonneg.mp (le_max_left ..)) (by simp)
    (neg_le_iff_add_nonneg.mp (le_max_right ..)) r hr
  rw [e₁ r hr, e₂ r hr] at h
  exact h.congr (fun z hz => (e z hz).symm) (e r hr).symm

end PDO.Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
