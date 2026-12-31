module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportFlowDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc -- internal
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Cosphere symbol operations

The degree-zero class is closed under smooth postcomposition. Here we collect
these and other elementary rules for `TCos`, specializing to `Cos` (lift as
constant-in-time, then take a slice). Then: phase differentiation.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Ray Set
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {I : Set ℝ} {k l : ℕ∞} {m n : ℝ}
  {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace TCos

variable {a : ℝ → Phase d → E}

theorem mono {J : Set ℝ} (ha : TCos I k m a) (h : J ⊆ I) : TCos J k m a :=
  ⟨fun _ ht => ha.hom _ (h ht), fun _ ht => ha.cat _ (h ht)⟩

theorem lower (ha : TCos I k m a) (h : l ≤ k) : TCos I l m a :=
  ⟨ha.hom, fun t ht z hz => (ha.cat t ht z hz).of_le (by exact_mod_cast h)⟩

theorem slice (ha : TCos I k m a) {t : ℝ} (ht : t ∈ I) : Cos k m (a t) := /-impl-/
  ⟨ha.hom t ht, fun z hz => (ha.cat t ht z hz).right⟩

end TCos

theorem Cos.fixed {a : Phase d → E} (ha : Cos k m a) (I : Set ℝ) :
    TCos I k m (fun _ => a) :=
  ⟨fun _ _ => ha.toHom, fun t _ z hz => (ha.cat z hz).comp (t, z) contDiffAt_snd⟩

theorem Cos.lower {a : Phase d → E} (ha : Cos k m a) (h : l ≤ k) : Cos l m a :=
  ((ha.fixed univ).lower h).slice (mem_univ (0 : ℝ))

namespace TCos
open VacuumCollapse.Extensions

variable {a : ℝ → Phase d → E} {b : ℝ → Phase d → F}

theorem zero : TCos I k m (d := d) (fun _ _ => (0 : E)) :=
  ⟨fun _ _ => ⟨fun _ _ _ _ => rfl, by simp⟩, fun _ _ _ _ => contDiffAt_const⟩

theorem const (v : E) : TCos I k 0 (d := d) (fun _ _ => v) :=
  ⟨fun _ _ => ⟨fun _ _ _ _ => rfl, by simp⟩, fun _ _ _ _ => contDiffAt_const⟩

theorem post_hom (ha : TCos I k m a) {f : E → F}
    (hf : ∀ t ∈ I, ∀ z : Phase d, z.2 ≠ 0 → CAt k f (a t z))
    (hd : ∀ c : ℝ, 0 < c → ∀ t ∈ I, ∀ z : Phase d, z.2 ≠ 0 →
      f (c ^ m • a t z) = c ^ n • f (a t z)) :
    TCos I k n (fun t z => f (a t z)) where
  hom t ht :=
    ⟨fun ξ hξ x j => congrArg f ((ha.hom t ht).per ξ hξ x j),
      fun c hc z hz => by rw [(ha.hom t ht).dil c hc z hz, hd c hc t ht z hz]⟩
  cat t ht z hz := ((hf t ht z hz).comp (t, z) (ha.cat t ht z hz) : _)

theorem post (ha : TCos I k 0 a) {f : E → F}
    (hf : ∀ t ∈ I, ∀ z : Phase d, z.2 ≠ 0 → CAt k f (a t z)) :
    TCos I k 0 (fun t z => f (a t z)) :=
  ha.post_hom hf (by simp)

theorem clm (ha : TCos I k m a) (L : E →L[ℝ] F) :
    TCos I k m (fun t z => L (a t z)) :=
  ha.post_hom (fun _ _ _ _ => L.contDiff.contDiffAt) (by simp)

theorem pair (ha : TCos I k m a) (hb : TCos I k m b) :
    TCos I k m (fun t z => (a t z, b t z)) where
  hom t ht :=
    ⟨fun ξ hξ x j => Prod.ext ((ha.hom t ht).per ξ hξ x j) ((hb.hom t ht).per ξ hξ x j),
      fun c hc z hz => Prod.ext ((ha.hom t ht).dil c hc z hz) ((hb.hom t ht).dil c hc z hz)⟩
  cat t ht z hz := (ha.cat t ht z hz).prodMk (hb.cat t ht z hz)

theorem neg (ha : TCos I k m a) :
    TCos I k m (fun t z => -a t z) :=
  ha.clm (-ContinuousLinearMap.id ℝ E)

theorem add {c : ℝ → Phase d → E} (ha : TCos I k m a) (hc : TCos I k m c) :
    TCos I k m (fun t z => a t z + c t z) :=
  (ha.pair hc).clm (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

theorem sub {c : ℝ → Phase d → E} (ha : TCos I k m a) (hc : TCos I k m c) :
    TCos I k m (fun t z => a t z - c t z) :=
  (ha.pair hc).clm (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)

theorem bilin (ha : TCos I k m a) (hb : TCos I k n b)
    (L : E →L[ℝ] F →L[ℝ] G) :
    TCos I k (m+n) (fun t z => L (a t z) (b t z)) where
  hom t ht := by
    refine ⟨fun ξ hξ x j => ?_, fun c hc z hz => ?_⟩
    · simp only [(ha.hom t ht).per ξ hξ x j, (hb.hom t ht).per ξ hξ x j]
    · rw [(ha.hom t ht).dil c hc z hz, (hb.hom t ht).dil c hc z hz,
        map_smul L, smul_apply, map_smul, Real.rpow_add hc, mul_smul]
  cat t ht z hz := ((ha.clm L).cat t ht z hz).clm_apply (hb.cat t ht z hz)

theorem bilin_fd [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (ha : TCos I k m a) (hb : TCos I k n b)
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    TCos I k (m+n) (fun t z => L (a t z) (b t z)) := /-impl-/
  ha.bilin hb L.toContinuousBilinearMap

theorem smul {r : ℝ → Phase d → ℝ} (hr : TCos I k m r) (ha : TCos I k n a) :
    TCos I k (m+n) (fun t z => r t z • a t z) :=
  hr.bilin ha (ContinuousLinearMap.lsmul ℝ ℝ)

theorem smul0 {r : ℝ → Phase d → ℝ} (hr : TCos I k 0 r) (ha : TCos I k 0 a) :
    TCos I k 0 (fun t z => r t z • a t z) := by
  simpa only [zero_add] using hr.smul ha

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
  {A : ℝ → Phase d → Matrix ι κ ℂ} {B : ℝ → Phase d → Matrix κ ρ ℂ}

theorem mm (hA : TCos I k m A) (hB : TCos I k n B) :
    TCos I k (m+n) (fun t z => A t z * B t z) := /-impl-/
  hA.bilin hB Matrix.mulRealCLM

theorem mm0 (hA : TCos I k 0 A) (hB : TCos I k 0 B) :
    TCos I k 0 (fun t z => A t z * B t z) := by
  simpa only [zero_add] using hA.mm hB

theorem conjTranspose (hA : TCos I k m A) :
    TCos I k m (fun t z => (A t z).conjTranspose) := /-impl-/
  hA.clm (LinearMap.toContinuousLinearMap (Matrix.conjTransposeLinearEquiv ι κ ℝ ℂ).toLinearMap)

end TCos

namespace Cos

variable {a : Phase d → E} {b : Phase d → F}

theorem diff {z : Phase d} (ha : Cos (k+1) m a) (hz : z.2 ≠ 0) :
    DifferentiableAt ℝ a z :=
  (ha.cat _ hz).differentiableAt (by simp)
theorem zero : Cos k m (d := d) (fun _ => (0 : E)) :=
  TCos.zero.slice (mem_univ (0 : ℝ))

theorem const (v : E) : Cos k 0 (d := d) (fun _ => v) :=
  (TCos.const v).slice (mem_univ (0 : ℝ))

theorem post (ha : Cos k 0 a) {f : E → F}
    (hf : ∀ z : Phase d, z.2 ≠ 0 → CAt k f (a z)) :
    Cos k 0 (fun z => f (a z)) :=
  ((ha.fixed _).post (fun _ _ => hf)).slice (mem_univ (0 : ℝ))

theorem clm (ha : Cos k m a) (L : E →L[ℝ] F) :
    Cos k m (fun z => L (a z)) :=
  ((ha.fixed _).clm L).slice (mem_univ (0 : ℝ))

theorem pair (ha : Cos k m a) (hb : Cos k m b) :
    Cos k m (fun z => (a z, b z)) :=
  ((ha.fixed _).pair (hb.fixed _)).slice (mem_univ (0 : ℝ))

theorem neg (ha : Cos k m a) : Cos k m (fun z => -a z) :=
  (ha.fixed _).neg.slice (mem_univ (0 : ℝ))

theorem add {c : Phase d → E} (ha : Cos k m a) (hc : Cos k m c) :
    Cos k m (fun z => a z + c z) :=
  ((ha.fixed _).add (hc.fixed _)).slice (mem_univ (0 : ℝ))

theorem sub {c : Phase d → E} (ha : Cos k m a) (hc : Cos k m c) :
    Cos k m (fun z => a z - c z) :=
  ((ha.fixed _).sub (hc.fixed _)).slice (mem_univ (0 : ℝ))

theorem bilin (ha : Cos k m a) (hb : Cos k n b)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Cos k (m+n) (fun z => L (a z) (b z)) :=
  ((ha.fixed _).bilin (hb.fixed _) L).slice (mem_univ (0 : ℝ))

theorem smul {r : Phase d → ℝ} (hr : Cos k m r) (ha : Cos k n a) :
    Cos k (m+n) (fun z => r z • a z) :=
  ((hr.fixed _).smul (ha.fixed _)).slice (mem_univ (0 : ℝ))

theorem smul0 {r : Phase d → ℝ} (hr : Cos k 0 r) (ha : Cos k 0 a) :
    Cos k 0 (fun z => r z • a z) :=
  ((hr.fixed _).smul0 (ha.fixed _)).slice (mem_univ (0 : ℝ))

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
  {A : Phase d → Matrix ι κ ℂ} {B : Phase d → Matrix κ ρ ℂ}

theorem mm (hA : Cos k m A) (hB : Cos k n B) :
    Cos k (m+n) (fun z => A z * B z) := /-impl-/
  ((hA.fixed _).mm (hB.fixed _)).slice (mem_univ (0 : ℝ))

theorem mm0 (hA : Cos k 0 A) (hB : Cos k 0 B) :
    Cos k 0 (fun z => A z * B z) :=
  ((hA.fixed _).mm0 (hB.fixed _)).slice (mem_univ (0 : ℝ))

theorem conjTranspose (hA : Cos k m A) : Cos k m (fun z => (A z).conjTranspose) := /-impl-/
  (hA.fixed _).conjTranspose.slice (mem_univ (0 : ℝ))

end Cos

/-! ### Phase derivatives -/

open Filter Topology

/-! Phase differentiation already respects the grading at the level of homogeneity,
independently of regularity since dilation is invertible.
-/

namespace Hom

variable {a : Phase d → E}

theorem fderiv_per (ha : Hom m a) {ξ : X d} (hξ : ξ ≠ 0) :
    Torus.Per fun x => fderiv ℝ a (x, ξ) := /-impl-/ by
  intro x j
  dsimp only
  have eq (w : Phase d) : w + (Torus.step j, 0) = (w.1+Torus.step j, w.2) :=
    Prod.ext rfl (add_zero _)
  rw [← eq (x, ξ), ← fderiv_comp_add_right]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [continuousAt_snd.eventually_ne (show (x, ξ).2 ≠ 0 from hξ)] with w hw
  rw [eq]
  exact ha.per _ hw w.1 j

theorem fderiv_dil (ha : Hom m a) {z : Phase d} {c : ℝ} (hz : z.2 ≠ 0) (hc : 0 < c)
    (v : Phase d) :
    fderiv ℝ a (Ray.dil c z) (Ray.dil c v) = c^m • fderiv ℝ a z v := /-impl-/
  fderiv_rescale_snd hc.ne'
    ((continuousAt_snd.eventually_ne hz).mono fun w hw => ha.dil c hc w hw) v

theorem pd_x (ha : Hom m a) (i : Fin d) : Hom m (pd (.inl i) a) := /-impl-/ by
  refine ⟨fun _ h x j => DFunLike.congr_fun (ha.fderiv_per h x j) _, fun c hc z hz => ?_⟩
  simpa only [Ray.dil, smul_zero] using! ha.fderiv_dil hz hc (axis (X d) i, 0)

theorem pd_freq (ha : Hom m a) (i : Fin d) : Hom (m-1) (pd (.inr i) a) := /-impl-/ by
  refine ⟨fun _ h x j => DFunLike.congr_fun (ha.fderiv_per h x j) _, fun c hc z hz => ?_⟩
  let v := axis (Phase d) (.inr i)
  have h := ha.fderiv_dil hz hc v
  rw [show Ray.dil c v = c • v from Prod.ext (smul_zero c).symm rfl, map_smul] at h
  apply smul_right_injective E hc.ne'
  dsimp only
  rw [smul_smul, Real.rpow_sub hc, Real.rpow_one, mul_div_cancel₀ _ hc.ne']
  exact h

end Hom

namespace TCos

variable {a : ℝ → Phase d → E}

theorem pd_x (ha : TCos I (k+1) m a) (i : Fin d) :
    TCos I k m (fun t => pd (.inl i) (a t)) := /-impl-/
  ⟨fun t ht => (ha.hom t ht).pd_x i, fun t ht z hz => (ha.cat t ht z hz).pd_snd _ le_rfl⟩

theorem pd_freq (ha : TCos I (k+1) m a) (i : Fin d) :
    TCos I k (m-1) (fun t => pd (.inr i) (a t)) := /-impl-/
  ⟨fun t ht => (ha.hom t ht).pd_freq i, fun t ht z hz => (ha.cat t ht z hz).pd_snd _ le_rfl⟩

theorem time (ha : TCos I (k+1) m a) (hi : IsOpen I) :
    TCos I k m (fun t z => deriv (a · z) t) := /-impl-/ by
  refine ⟨fun t ht => ⟨fun ξ hξ x j => ?_, fun c hc z hz => ?_⟩,
    fun t ht z hz => (ha.cat t ht z hz).pd_fst () le_rfl⟩
  · exact EventuallyEq.deriv_eq ((hi.eventually_mem ht).mono fun _ h => (ha.hom _ h).per ξ hξ x j)
  · have h : (a · (Ray.dil c z)) =ᶠ[𝓝 t] (fun s => c ^ m • a s z) :=
      (hi.eventually_mem ht).mono fun _ h => (ha.hom _ h).dil c hc z hz
    exact h.deriv_eq.trans (deriv_const_smul_field ..)

end TCos

theorem Cos.pd_x {a : Phase d → E} (ha : Cos (k+1) m a) (i : Fin d) :
    Cos k m (pd (.inl i) a) :=
  ((ha.fixed _).pd_x i).slice (mem_univ (0 : ℝ))

theorem Cos.pd_freq {a : Phase d → E} (ha : Cos (k+1) m a) (i : Fin d) :
    Cos k (m-1) (pd (.inr i) a) :=
  ((ha.fixed _).pd_freq i).slice (mem_univ (0 : ℝ))

theorem TCos.pi {ι : Type} [Fintype ι] {a : ι → ℝ → Phase d → E}
    (ha : ∀ i, TCos I k m (a i)) :
    TCos I k m (fun t z i => a i t z) where
  hom t ht := ⟨fun ξ hξ x j => funext fun i => ((ha i).hom t ht).per ξ hξ x j,
    fun c hc z hz => funext fun i => ((ha i).hom t ht).dil c hc z hz⟩
  cat t ht z hz := contDiffAt_pi.mpr fun i => (ha i).cat t ht z hz

theorem cos_momentum : Cos k 1 (fun z : Phase d => z.2) :=
  ⟨⟨fun _ _ _ _ => rfl, by simp [Ray.dil]⟩, fun _ _ => contDiffAt_snd⟩

theorem cos_freq_rpow (m : ℝ) : Cos k m (fun z : Phase d => freq z ^ m) := /-impl-/ by
  refine ⟨⟨fun _ _ _ _ => rfl, fun c hc z hz => ?_⟩, fun z hz => ?_⟩
  · rw [freq_dil hc.le, Real.mul_rpow hc.le (freq_pos.mpr hz).le, smul_eq_mul]
  · have h : CAt k freq z := (freq_reg hz).of_le (by exact_mod_cast le_top)
    exact h.rpow contDiffAt_const (freq_pos.mpr hz).ne'

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
