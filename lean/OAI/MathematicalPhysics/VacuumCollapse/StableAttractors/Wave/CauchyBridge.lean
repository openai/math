module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import Mathlib.Analysis.Complex.OperatorNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Gronwall -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI

-- internal

/-!
# Physical and Fourier descriptions of a classical wave

At high integer levels the states correspond by Fourier
analysis/synthesis, and classical linear pairs solve precisely when
the Fourier state solves the (unmodified) evolution equation.

* `ynorm_comparison`, `YPath.state` and `State.path_fields`.
* `LinearEq.pairEq_iff`, `LinearEq.solves_of_classical` (and real variant).

See also `Wave.Phys` for the real case and nonintegral orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Filter Set
open scoped Topology

public section
noncomputable section

open Torus

variable {ι : Type} [Fintype ι] {n : ℕ} {I : Set ℝ}

-- begin internal

/-! ## The basic correspondence

`Rel f u` means u is the Fourier transform of the continuous
periodic field f. `PairRel` says this componentwise for data.
-/

private structure Rel (f : X 3 → ℂ) (u : D 3) : Prop where
  cont : Continuous f
  per : Per f
  eqn : u = fc f

namespace Rel

variable {f g : X 3 → ℂ} {u v : D 3}

private theorem add (hf : Rel f u) (hg : Rel g v) : Rel (fun x => f x + g x) (u+v) :=
  ⟨hf.cont.add hg.cont, hf.per.add hg.per,
    by rw [hf.eqn, hg.eqn, fc_add (integrable_μ hf.cont) (integrable_μ hg.cont)]⟩

private theorem sub (hf : Rel f u) (hg : Rel g v) : Rel (fun x => f x - g x) (u-v) :=
  ⟨hf.cont.sub hg.cont, hf.per.sub hg.per,
    by rw [hf.eqn, hg.eqn, fc_sub (integrable_μ hf.cont) (integrable_μ hg.cont)]⟩

private theorem eq_iff (hf : Rel f u) (hg : Rel g v) : u = v ↔ f = g := by
  rw [hf.eqn, hg.eqn]
  exact ⟨eq_of_fc_eq hf.per hf.cont hg.per hg.cont, congrArg fc⟩

end Rel

private structure PairRel (y : YData (ι → ℂ)) (u : State ι) : Prop where
  fst : ∀ i, Rel (fun x => y.1 x i) (u.1 i)
  snd : ∀ i, Rel (fun x => y.2 x i) (u.2 i)

namespace PairRel

omit [Fintype ι]

variable {y z : YData (ι → ℂ)} {u v : State ι}

private theorem add (hy : PairRel y u) (hz : PairRel z v) : PairRel (y+z) (u+v) :=
  ⟨fun i => (hy.fst i).add (hz.fst i), fun i => (hy.snd i).add (hz.snd i)⟩

private theorem sub (hy : PairRel y u) (hz : PairRel z v) : PairRel (y-z) (u-v) :=
  ⟨fun i => (hy.fst i).sub (hz.fst i), fun i => (hy.snd i).sub (hz.snd i)⟩

private theorem eqn (h : PairRel y u) : u = y.state :=
  Prod.ext (funext fun i => (h.fst i).eqn) (funext fun i => (h.snd i).eqn)

end PairRel

private theorem rel_yhas {y : YData (ι → ℂ)} (hy : YHas n y) : PairRel y y.state :=
  ⟨fun i => ⟨(hy.1.apply i).cont, (hy.1.apply i).per, rfl⟩,
    fun i => ⟨(hy.2.apply i).cont, (hy.2.apply i).per, rfl⟩⟩

-- end internal

/-! ## Norms and paths -/

section
variable {y : YData (ι → ℂ)} {u : State ι}

theorem YHas.state (h : YHas n y) (hn : 1 ≤ n) : (Y ι).Has n y.state := /-impl-/ by
  refine Y.has_iff.mpr ⟨fun i => (h.1.apply i).fc, fun i => ?_⟩
  rw [← Nat.cast_pred hn]
  exact (h.2.apply i).fc

-- begin internal

private theorem summable_pair (hu : (Y ι).Has n u) (hn : 3 ≤ n) :
    (∀ i, Summable (u.1 i)) ∧ (∀ i, Summable (u.2 i)) := by
  have hk : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (↑(3 : ℕ) : ℝ)/2 < n - 1 := by push_cast; linarith only [hk]
  exact ⟨fun i => (hu.y1 i).tor_summable (h₂.trans (sub_lt_self _ zero_lt_one)),
    fun i => (hu.y2 i).tor_summable h₂⟩

private theorem has_syn {s} {z : D 3} (h : (tor 3).Has s z) (hz : Summable z) :
    Torus.Has s (syn z) :=
  HScale.Has.torus_complex ((fc_syn hz).symm ▸ h) (per_syn _) (continuous_syn hz)

-- end internal

theorem State.has_fields (hu : (Y ι).Has n u) (hn : 3 ≤ n) :
    YHas n u.fields := /-impl-/ by
  obtain ⟨h₁, h₂⟩ := summable_pair hu hn
  refine ⟨has_pi fun i => has_syn (hu.y1 i) (h₁ i), has_pi fun i => ?_⟩
  rw [Nat.cast_pred (by omega : 0 < n)]
  exact has_syn (hu.y2 i) (h₂ i)

theorem State.state_fields (hu : (Y ι).Has n u) (hn : 3 ≤ n) :
    u.fields.state = u := /-impl-/ by
  obtain ⟨h₁, h₂⟩ := summable_pair hu hn
  exact Prod.ext (funext fun i => fc_syn (h₁ i)) (funext fun i => fc_syn (h₂ i))

theorem YHas.state_inj {z : YData (ι → ℂ)} (hy : YHas n y) (hz : YHas n z) :
    y.state = z.state ↔ y = z := /-impl-/ by
  refine ⟨fun he => ?_, congrArg YData.state⟩
  have ay := rel_yhas hy
  have az := rel_yhas hz
  rw [he] at ay
  exact Prod.ext
    (funext fun x => funext fun i => congrFun (((ay.fst i).eq_iff (az.fst i)).mp rfl) x)
    (funext fun x => funext fun i => congrFun (((ay.snd i).eq_iff (az.snd i)).mp rfl) x)

theorem YHas.fields_state (h : YHas n y) (hn : 3 ≤ n) :
    y.state.fields = y := /-impl-/ by
  have hs := h.state (by omega)
  exact ((State.has_fields hs hn).state_inj h).mp (State.state_fields hs hn)

theorem YHas.state_sub {z : YData (ι → ℂ)} (hy : YHas n y) (hz : YHas n z) :
    (y - z).state = y.state - z.state := /-impl-/ by
  exact ((rel_yhas hy).sub (rel_yhas hz)).eqn.symm

/-- Norms comparable uniformly over positive integer levels.
The `YHas` norms were defined using Fourier norms on real projections. -/
theorem ynorm_comparison (ι : Type) [Fintype ι] :
    ∃ C > 0, ∀ (n : ℕ), 1 ≤ n → ∀ {y : YData (ι → ℂ)}, YHas n y →
      (Y ι).norm n y.state ≤ C * ynorm n y ∧
      ynorm n y ≤ C * (Y ι).norm n y.state := /-impl-/ by
  let N : ℝ := Fintype.card ι
  refine ⟨max 1 (max (2*N*2) (N*2)), lt_max_of_lt_left zero_lt_one, ?_⟩
  intro n hn y hy
  constructor
  · refine le_trans (b := 2*N*2 * _) ?_ (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left ..)) (ynorm_nonneg n y))
    rw [mul_assoc]
    refine (Y.bd (x := y.state) ?_ ?_).norm_le
    · exact fun i => ((hy.1.bd.mono (le_max_left ..)).apply i).fc
    · rw [← Nat.cast_pred hn]
      exact fun i => ((hy.2.bd.mono (le_max_right ..)).apply i).fc
  · have hs := (hy.state hn).bd
    refine le_trans (b := N*2 * _) ?_ (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_right ..)) hs.nonneg)
    rw [mul_assoc]
    refine max_le (bd_pi' ?_).le (bd_pi' ?_).le
    · exact fun i => (hs.y1 i).torus_complex (hy.1.apply i).per (hy.1.apply i).cont
    · rw [Nat.cast_pred hn]
      exact fun i => (hs.y2 i).torus_complex (hy.2.apply i).per (hy.2.apply i).cont

theorem YPath.state {y : ℝ → YData (ι → ℂ)} (hy : YPath n I y) (hn : 1 ≤ n) :
    (Y ι).ContOn n (fun t => (y t).state) I := /-impl-/ by
  obtain ⟨C, _, hC⟩ := ynorm_comparison ι
  intro t ht
  refine ⟨(hy.has t ht).state hn, eventually_nhdsWithin_of_forall
    (fun s hs => (hy.has s hs).state hn), ?_⟩
  have hd := (hy.tends t ht).const_mul C
  rw [mul_zero] at hd
  refine squeeze_zero' (.of_forall fun _ => HScale.norm_nonneg ..) ?_ hd
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← (hy.has s hs).state_sub (hy.has t ht)]
  exact (hC _ hn ((hy.has s hs).sub (hy.has t ht))).1

theorem State.path_fields {u : ℝ → State ι} (hu : (Y ι).ContOn n u I) (hn : 3 ≤ n) :
    YPath n I (fun t => (u t).fields) := /-impl-/ by
  obtain ⟨C, _, hC⟩ := ynorm_comparison ι
  have h t ht := has_fields (hu t ht).has hn
  refine ⟨h, fun t ht => ?_⟩
  have hd := (hu t ht).tendsto.const_mul C
  rw [mul_zero] at hd
  refine squeeze_zero' (.of_forall fun _ => ynorm_nonneg ..) ?_ hd
  filter_upwards [self_mem_nhdsWithin] with s hs
  have le := (hC n (by omega) ((h s hs).sub (h t ht))).2
  rwa [(h s hs).state_sub (h t ht), state_fields (hu s hs).has hn,
    state_fields (hu t ht).has hn] at le

end

/-! ## Real/complex -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (ι) in
@[expose] def valMap (L : E →L[ℝ] F) : (ι → E) →L[ℝ] (ι → F) :=
  ContinuousLinearMap.piMap fun _ => L

theorem norm_valMap_le (L : E →L[ℝ] F) : ‖valMap ι L‖ ≤ ‖L‖ := /-impl-/ by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun i =>
      (L.le_opNorm (x i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (norm_nonneg _))

theorem YHas.mapVal {y : YData (ι → E)} (hy : YHas n y) (L : E →L[ℝ] F) :
    YHas n (y.mapVal L) := /-impl-/
  hy.map (valMap ι L)

theorem YHas.ynorm_mapVal {y : YData (ι → E)} (hy : YHas n y) (L : E →L[ℝ] F) :
    ynorm n (y.mapVal L) ≤ ‖L‖ * ynorm n y := /-impl-/
  max_le
    (((hy.1.bd.mono (le_max_left ..)).clm_le _ (norm_valMap_le (ι := ι) L)).le)
    (((hy.2.bd.mono (le_max_right ..)).clm_le _ (norm_valMap_le (ι := ι) L)).le)

theorem YPath.mapVal {y : ℝ → YData (ι → E)} (hy : YPath n I y) (L : E →L[ℝ] F) :
    YPath n I (fun t => (y t).mapVal L) := /-impl-/
  hy.map (valMap ι L)

end

section
variable {y : YData (ι → ℝ)}

theorem YHas.ynorm_ofReal (h : YHas n y) :
    ynorm n (y.mapVal Complex.ofReal) = ynorm n y := /-impl-/ by
  have hc := h.mapVal Complex.ofRealCLM
  apply le_antisymm
  · simpa only [Complex.ofRealCLM_norm, one_mul] using! h.ynorm_mapVal Complex.ofRealCLM
  · simpa only [Complex.reCLM_norm, one_mul] using! hc.ynorm_mapVal Complex.reCLM

theorem YHas.realState (h : YHas n y) (hn : 1 ≤ n) :
    (Y ι).Has n y.realState := /-impl-/ by
  exact (h.mapVal Complex.ofRealCLM).state hn

theorem ynorm_real_comparison (ι : Type) [Fintype ι] :
    ∃ C > 0, ∀ (n : ℕ), 1 ≤ n → ∀ {y : YData (ι → ℝ)}, YHas n y →
      (Y ι).norm n y.realState ≤ C * ynorm n y ∧
      ynorm n y ≤ C * (Y ι).norm n y.realState := /-impl-/ by
  obtain ⟨C, hC, hc⟩ := ynorm_comparison ι
  refine ⟨C, hC, fun n hn y hy => ?_⟩
  rw [← hy.ynorm_ofReal]
  have he : y.realState = (y.mapVal Complex.ofReal).state := rfl
  rw [he]
  exact hc _ hn (hy.mapVal Complex.ofRealCLM)

theorem YPath.realState {y : ℝ → YData (ι → ℝ)} (hy : YPath n I y) (hn : 1 ≤ n) :
    (Y ι).ContOn n (fun t => (y t).realState) I := /-impl-/ by
  exact (hy.mapVal Complex.ofRealCLM).state hn

end

theorem State.fields_real {u : State ι} (hr : (Y ι).bar u = u) :
    (u.fields.mapVal Complex.re).mapVal Complex.ofReal = u.fields := /-impl-/
  Prod.ext
    (funext fun x => funext fun i =>
      ofReal_synr (congrFun (congrArg Prod.fst hr) i) x)
    (funext fun x => funext fun i =>
      ofReal_synr (congrFun (congrArg Prod.snd hr) i) x)

/-! ## Transform of the generator -/

section Equation
open Extensions
variable {A : LinearEq ι} {a b : ℝ}

-- begin internal

namespace Rel

variable {f g : X 3 → ℂ} {u v : D 3}

private theorem mul (hf : Rel f u) (hg : Rel g v) :
    Rel (fun x => f x * g x) (mulD u v) :=
  ⟨hf.cont.mul hg.cont, hf.per.mul hg.per,
    by rw [hf.eqn, hg.eqn, fc_mul (memLp_μ hf.cont _) (memLp_μ hg.cont _)]⟩

private theorem scale (hf : Rel f u) (c : ℂ) :
    Rel (fun x => c * f x) (c • u) :=
  ⟨continuous_const.mul hf.cont, fun x k => congrArg (c * ·) (hf.per x k),
    by rw [hf.eqn, fc_const_mul]⟩

private theorem sum {κ : Type} [Fintype κ] {f : κ → X 3 → ℂ} {u : κ → D 3}
    (h : ∀ i, Rel (f i) (u i)) :
    Rel (fun x => ∑ i, f i x) (∑ i, u i) := by
  refine ⟨continuous_finsetSum _ (fun i _ => (h i).cont), ?_, ?_⟩
  · exact fun x k => Finset.sum_congr rfl fun i _ => (h i).per x k
  · rw [fc_sum _ (fun i _ => integrable_μ (h i).cont)]
    exact Finset.sum_congr rfl fun i _ => (h i).eqn

private theorem pd_coord {f : X 3 → ι → ℂ} {i : ι} (h : Rel (fun x => f x i) u)
    (hd : ∀ x, CAt 1 f x) (j : Fin 3) : Rel (fun x => pd j f x i) (dp j u) := by
  have hc : ContDiff ℝ 1 (fun x => f x i) :=
    contDiff_iff_contDiffAt.mpr fun x => CAt.pi_iff.mp (hd x) i
  have he : (fun x => pd j f x i) = pd j (fun x => f x i) :=
    funext fun x => (pd_apply j (hd x).diff1 i).symm
  rw [he, h.eqn]
  exact ⟨(hc.continuous_fderiv one_ne_zero).clm_apply continuous_const,
    h.per.pd j, (fc_pd h.per hc j).symm⟩

end Rel

private theorem PairRel.gen {t : ℝ} (ha : Continuous (slice A t)) (hp : Per (slice A t))
    {y : YData (ι → ℂ)} {u : State ι} (h : PairRel y u)
    (hd : ∀ x, CAt 2 y.1 x) (hv : ∀ x, CAt 1 y.2 x) :
    PairRel (A.spatial t y) (A.gen .raw t u) := by
  have hd₁ (x) := (hd x).lower (by decide : (1 : ℕ∞) ≤ 2)
  have hd' j (x) := (hd x).pd j (by decide : (1 : ℕ∞)+1 ≤ 2)
  have hj k i : Rel (fun x => y.jet x k i) (u.jet k i) := by
    cases k with
    | none => exact h.fst i
    | some k => exact Fin.cases (h.snd i) (fun j => (h.fst i).pd_coord hd₁ j) k
  refine ⟨h.snd, fun i => ?_⟩
  have hc (P : Coeff ι → ℝ) (hP : Continuous P) :
      Rel (fun x => ↑(P (slice A t x))) (fcr (fun x => P (slice A t x))) :=
    ⟨Complex.continuous_ofReal.comp (hP.comp ha),
      fun x k => congrArg (fun z => (P z : ℂ)) (hp x k), rfl⟩
  simp only [LinearEq.spatial, Coeff.spatial, WP.spatial, Coeff.lower, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_assoc, ← Finset.mul_sum, LinearEq.gen, Mode.acc, Mode.mul]
  refine Rel.add (Rel.add (Rel.sum (fun j => Rel.sum fun k => ?_))
    (Rel.scale (Rel.sum fun j => ?_) _)) (Rel.sum (fun k => Rel.sum fun j => ?_))
  · exact (hc (fun a => a.p.c j k) (by unfold Coeff.p WP.c; fun_prop)).mul
      (((h.fst i).pd_coord hd₁ k).pd_coord (hd' k) j)
  · exact (hc (fun a => a.p.d j) (by unfold Coeff.p WP.d; fun_prop)).mul
      ((h.snd i).pd_coord hv j)
  · exact (hc (fun a => a.low k i j) (by unfold Coeff.low; fun_prop)).mul (hj k j)

private theorem rel_gen_high {t : ℝ} (ha : Continuous (slice A t)) (hp : Per (slice A t))
    {y : YData (ι → ℂ)} (hy : YHas 4 y) :
    PairRel (A.spatial t y) (A.gen .raw t y.state) :=
  (rel_yhas hy).gen ha hp
    (fun _ => (hy.1.contDiff (k := 2) (by norm_num)).contDiffAt)
    (fun _ => (hy.2.contDiff (k := 1) (by norm_num)).contDiffAt)

-- end internal

/-- Fourier conjugation of the generator (raw mode) -/
theorem LinearEq.gen_state {t : ℝ}
    (ha : Continuous (slice A t)) (hp : Torus.Per (slice A t))
    {y : YData (ι → ℂ)} (hy : YHas 4 y) :
    A.gen .raw t y.state = (A.spatial t y).state := /-impl-/ by
  exact (rel_gen_high ha hp hy).eqn

theorem YData.state_jet {y : YData (ι → ℂ)} (h : ContDiff ℝ 1 y.1) (hp : Per y.1)
    (k : Option (Fin 4)) (i : ι) :
    y.state.jet k i = fc (fun x => y.jet x k i) := /-impl-/ by
  cases k with
  | none => rfl
  | some k =>
    refine Fin.cases rfl (fun j => ?_) k
    have hr : Rel (fun x => y.1 x i) (y.state.1 i) :=
      ⟨continuous_pi_iff.mp h.continuous i, fun x l => congrFun (hp x l) i, rfl⟩
    exact (hr.pd_coord (fun _ => h.contDiffAt) j).eqn

/-! ## Coordinatewise primitive equations

For continuous periodic fields, a physical primitive corresponds to a Fourier
one by differentiating Fourier coefficients. Also use uniqueness given initial values.
-/

-- begin internal

private theorem prim_iff (hab : a < b)
    {f g : ℝ → X 3 → ℂ} {u v : ℝ → D 3}
    (hf : ∀ t ∈ Icc a b, Rel (f t) (u t))
    (hg : ∀ t ∈ Icc a b, Rel (g t) (v t))
    (hc : ContinuousOn (fun z : X 4 => g (z 0) z.tail) (slab (Icc a b))) :
    (∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r => f r x) (g t x) (Icc a b) t) ↔
      (tor 3).Prim u v (Icc a b) := by
  -- Continue g constantly in time beyond each end (ambient continuity for FTC).
  let p := projIcc a b hab.le
  let G t := g (p t)
  have eG {t} (ht : t ∈ Icc a b) : G t = g t := by simp only [G, p, projIcc_of_mem _ ht]
  have cG : Continuous (Function.uncurry G) := by
    have cp : Continuous p := continuous_projIcc
    exact (hc.comp_continuous ((cp.subtype_val.comp continuous_fst).xcons continuous_snd)
      (fun z => (p z.1).property)).congr (fun z => by
      simp only [Function.uncurry, Function.comp_apply, G, X.cons_zero, X.tail_cons])
  have c x : Continuous (fun r => G r x) := cG.comp (continuous_id.prodMk continuous_const)
  have ha := left_mem_Icc.mpr hab.le
  -- A common primitive: integrate G, then transform and differentiate.
  let F t x := f a x + ∫ r in a..t, G r x
  have dF t x : HasDerivAt (fun s => F s x) (G t x) t :=
    ((c x).integral_hasDerivAt a t).const_add _
  have rel t : Rel (F t) (fc (F t)) := by
    refine ⟨(hf _ ha).cont.add ?_, (hf _ ha).per.add ?_, rfl⟩
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x r => G r x) (cG.comp continuous_swap) a t
    · exact fun x k => intervalIntegral.integral_congr fun r _ => (hg _ (p r).property).per x k
  have eV t (ht : t ∈ Icc a b) : v t = fc (G t) := by rw [eG ht]; exact (hg t ht).eqn
  have prim : (tor 3).Prim (fun t => fc (F t)) v (Icc a b) := by
    refine HScale.prim_of_deriv _ ordConnected_Icc (fun k => ?_) (fun k t ht => ?_)
    · exact (continuous_param_fc cG k).continuousOn.congr fun t ht => congrFun (eV t ht) k
    · rw [eV _ ht]
      exact (hasDerivAt_fc univ_mem (fun r _ => (rel r).cont)
        (fun _ _ _ => cG.continuousAt) (fun t _ => dF t) k).hasDerivWithinAt
  have eq t ht := (hf t ht).eq_iff (rel t)
  -- Any solution on either side agrees with that primitive.
  constructor
  · intro h
    refine prim.congr ordConnected_Icc (fun t ht => (eq t ht).mpr (funext fun x => ?_)) .rfl
    have hsub := uIcc_subset_Icc ha ht
    refine eq_add_of_sub_eq' (Ode.ftc_uIcc (f := fun r => f r x) ?_
      ((c x).intervalIntegrable a t)).symm
    intro r hr
    rw [eG (hsub hr)]
    exact (h _ (hsub hr) x).mono hsub
  · intro h t ht x
    have e₀ : u a = fc (F a) := (eq a ha).mpr (by funext; simp [F])
    have e r (hr : r ∈ Icc a b) : f r = F r := by
      refine (eq r hr).mp (funext fun k => (h k _ ha _ hr).2.trans ?_)
      rw [e₀]
      exact (prim k _ ha _ hr).2.symm
    rw [← eG ht]
    exact (dF t x).hasDerivWithinAt.congr (fun r hr => congrFun (e r hr) x) (congrFun (e t ht) x)

-- end internal

theorem derivWithin_prod_iff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E × F} {v : E × F} {t : ℝ} :
    HasDerivWithinAt f v I t ↔
      HasDerivWithinAt (fun s => (f s).1) v.1 I t ∧
      HasDerivWithinAt (fun s => (f s).2) v.2 I t := /-impl-/ by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.prodMk h.2⟩
  · exact (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t h
  · exact (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t h

-- begin internal

private theorem pair_prim (hab : a < b) {y g : ℝ → YData (ι → ℂ)}
    {u v : ℝ → State ι} (hy : ∀ t ∈ Icc a b, PairRel (y t) (u t))
    (hg : ∀ t ∈ Icc a b, PairRel (g t) (v t))
    (hc : ContinuousOn (fun z : X 4 => (g (z 0)).value z.tail) (slab (Icc a b))) :
    (∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => (y s).value x) ((g t).value x) (Icc a b) t) ↔
      (Y ι).Prim u v (Icc a b) := by
  have e₁ i := prim_iff hab (fun t ht => (hy t ht).fst i) (fun t ht => (hg t ht).fst i)
    (continuousOn_pi.mp hc.fst i)
  have e₂ i := prim_iff hab (fun t ht => (hy t ht).snd i) (fun t ht => (hg t ht).snd i)
    (continuousOn_pi.mp hc.snd i)
  rw [Y.prim_iff]
  simp only [derivWithin_prod_iff, hasDerivWithinAt_pi]
  constructor
  · intro h
    exact ⟨fun i => (e₁ i).mp (fun t ht x => (h t ht x).1 i),
      fun i => (e₂ i).mp (fun t ht x => (h t ht x).2 i)⟩
  · exact fun ⟨h₁, h₂⟩ t ht x => ⟨fun i => (e₁ i).mpr (h₁ i) t ht x,
      fun i => (e₂ i).mpr (h₂ i) t ht x⟩

omit [Fintype ι] in
private theorem slice_cont {t} (ht : t ∈ I) (ha : ContinuousOn A (slab I)) :
    Continuous (slice A t) :=
  ha.comp_continuous (continuous_const.xcons continuous_id) (fun _ => ht)

-- end internal

/-! ## Equation correspondence -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem YPath.value {y : ℝ → YData E} (hy : YPath n I y) (hn : 3 ≤ n) :
    ContinuousOn (fun z : X 4 => (y (z 0)).value z.tail) (slab I) := /-impl-/
  (hy.fst.continuousOn (by omega)).prodMk (hy.snd.continuousOn (by omega))

variable [FiniteDimensional ℝ E]

theorem YPath.spatial_wp {y : ℝ → YData E} (hy : YPath n I y) (hn : 4 ≤ n)
    {p : X 4 → WP} (hp : ContinuousOn p (slab I)) :
    ContinuousOn (fun z => (p z).spatial (y (z 0)) z.tail) (slab I) := /-impl-/ by
  unfold WP.spatial
  have hn₁ : 3 ≤ n := by omega
  have hn₂ : 3 ≤ n-1 := by omega
  refine ContinuousOn.add (continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _
    (fun j _ => ?_))) (continuousOn_finsetSum _ fun i _ => ?_)
  · exact (continuousOn_pi.mp (continuousOn_pi.mp hp.fst i) j).smul
      (((hy.fst.pd hn₁ j).pd hn₂ i).continuousOn (by omega))
  · exact (continuousOn_const.mul (continuousOn_pi.mp hp.snd i)).smul
      ((hy.snd.pd hn₂ i).continuousOn (by omega))

theorem YPath.spatial_coeff {y : ℝ → YData (ι → E)} (hy : YPath n I y) (hn : 4 ≤ n)
    (ha : ContinuousOn A (slab I)) :
    ContinuousOn (fun z => (A z).spatial (y (z 0)) z.tail) (slab I) := /-impl-/ by
  have hj := (hy.jet (by omega)).continuousOn (by omega)
  refine (hy.spatial_wp hn ha.fst).add (continuousOn_pi.mpr fun i =>
    continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun j _ => ?_)
  exact (continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp ha.snd k) i) j).smul
    (continuousOn_pi.mp (continuousOn_pi.mp hj k) j)

end

/-- For paths at level 4 with both-row forcing at level 3, the physical pair
equation is equivalent to the primitive equation in Fourier space. -/
theorem LinearEq.pairEq_iff
    (hab : a < b) (ha : ContinuousOn A (slab (Icc a b)))
    (hs : ∀ t ∈ Icc a b, Torus.Per (slice A t))
    {y f : ℝ → YData (ι → ℂ)}
    (hy : YPath 4 (Icc a b) y) (hf : YPath 3 (Icc a b) f) :
    A.pairEq f y (Icc a b) ↔
      A.Solves .raw (Icc a b) (fun t => (y t).state) (fun t => (f t).state) := /-impl-/ by
  refine pair_prim hab (g := fun t => A.spatial t (y t) + f t)
    (fun t ht => rel_yhas (hy.has t ht))
    (fun t ht => (rel_gen_high (slice_cont ht ha) (hs t ht) (hy.has t ht)).add
      (rel_yhas (hf.has t ht))) ?_
  have hc : ContinuousOn (fun z : X 4 => (A.spatial (z 0) (y (z 0))).value z.tail)
      (slab (Icc a b)) := by
    simp only [LinearEq.spatial, YData.value, slice, X.cons_tail]
    exact (hy.value (by decide)).snd.prodMk (hy.spatial_coeff le_rfl ha)
  exact hc.add (hf.value le_rfl)

-- begin internal
-- To bring in a possibly irregular forcing f, infer its transform from the equation.

omit [Fintype ι] in
private theorem PairRel.shift {z g f : YData (ι → ℂ)} {u v : State ι}
    (hz : PairRel z u) (hg : PairRel g v) (he : z + f = g) :
    PairRel g (u + f.state) := by
  rw [eq_sub_iff_add_eq'.mpr he, ← (hg.sub hz).eqn, add_sub_cancel]
  exact hg

-- end internal

/-- A periodic classical solution satisfies the primitive equation in Fourier space,
even without higher regularity. -/
theorem LinearEq.solves_of_classical
    (hab : a < b) (ha : ContinuousOn A (slab (Icc a b)))
    (hp : ∀ t ∈ Icc a b, Torus.Per (slice A t))
    {u f : X 4 → ι → ℂ}
    (hu : COn 2 u (slab (Icc a b))) (hup : ∀ t ∈ Icc a b, Torus.Per (slice u t))
    (he : ∀ x ∈ slab (Icc a b), pds [0, 0] u x = (A x).acc u x + f x) :
    A.Solves .raw (Icc a b) (fun t => (ydata u t).state)
      (fun t => ofFields 0 (slice f t)) := /-impl-/ by
  have hy := yPath_ydata hab (by decide : 1 ≤ 2) hu hup
  have hd := hu.pd 0 (by decide : (1 : ℕ∞) + 1 ≤ 2)
  let g := ydata (pd 0 u)
  have hg : YPath 1 (Icc a b) g :=
    yPath_ydata hab le_rfl hd (fun t ht => (hy.has t ht).2.per)
  refine (pair_prim hab (g := g) (fun t ht => rel_yhas (hy.has t ht)) ?_ ?_).mp ?_
  · intro t ht
    have hz := (rel_yhas (hy.has t ht)).gen (slice_cont ht ha) (hp _ ht)
      (fun x => cAt_slice (hu (X.cons t x) ht)) (fun x => cAt_slice (hd (X.cons t x) ht))
    refine hz.shift (f := (0, slice f t)) (rel_yhas (hg.has t ht)) ?_
    refine Prod.ext (add_zero _) (funext fun x => ?_)
    change (A (X.cons t x)).spatial (ydata u t) x + _ = _
    rw [Coeff.spatial_ydata _ (hu (X.cons t x) ht)]
    exact (he (X.cons t x) ht).symm
  · simp only [g, ydata, YData.value, slice, X.cons_tail]
    exact hd.continuousOn.prodMk (hd.pd 0 (by decide : (0 : ℕ∞)+1 ≤ 1)).continuousOn
  · intro t ht x
    exact (hasDerivAt_slice ((hu (X.cons t x) ht).diff (by decide))).hasDerivWithinAt.prodMk
      (hasDerivAt_slice ((hd (X.cons t x) ht).diff1)).hasDerivWithinAt

theorem LinearEq.Solves.congr_eqOn {u v f g : ℝ → State ι} {m}
    (h : A.Solves m I u f) (hI : OrdConnected I)
    (he : EqOn v u I) (hg : EqOn g f I) :
    A.Solves m I v g := /-impl-/ by
  refine HScale.Prim.congr h hI he ?_
  filter_upwards [MeasureTheory.ae_restrict_mem hI.measurableSet] with t ht
  simp only [he ht, hg ht]

theorem ydata_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : X 4 → E} {t}
    (L : E →L[ℝ] F) (h : ∀ x, DifferentiableAt ℝ u (X.cons t x)) :
    ydata (fun z => L (u z)) t = (ydata u t).map L := /-impl-/
  Prod.ext rfl (funext fun x => pd_clm 0 L (h x))

theorem LinearEq.solves_real_of_classical
    (hab : a < b) (ha : ContinuousOn A (slab (Icc a b)))
    (hp : ∀ t ∈ Icc a b, Torus.Per (slice A t))
    {u f : X 4 → ι → ℝ}
    (hu : COn 2 u (slab (Icc a b))) (hup : ∀ t ∈ Icc a b, Torus.Per (slice u t))
    (he : ∀ x ∈ slab (Icc a b), pds [0, 0] u x = (A x).acc u x + f x) :
    A.Solves .raw (Icc a b) (fun t => (ydata u t).realState)
      (fun t => ofRealFields 0 (slice f t)) := /-impl-/ by
  let L := valMap ι Complex.ofRealCLM
  have h := solves_of_classical hab ha hp
    (u := fun z => L (u z)) (f := fun z => L (f z))
    (fun z hz => (hu z hz).clm L)
    (fun t ht x k => congrArg L (hup t ht x k))
    (fun z hz => by
      have he' : (A z).acc (fun x => L (u x)) z = L ((A z).acc u z) :=
        Coeff.acc_clm _ Complex.ofRealCLM (hu z hz)
      rw [pds_clm L [0, 0] (hu z hz), he z hz, map_add, he'])
  refine h.congr_eqOn ordConnected_Icc (fun t ht => ?_) (fun _ _ => rfl)
  dsimp only
  rw [ydata_map L (fun x => (hu (X.cons t x) ht).diff (by decide))]
  rfl

end Equation

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
