module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
public import OAI.Analysis.AsymptoticField.Taylor
public import OAI.Analysis.AsymptoticField.Derivative
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.Periodic
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Representatives
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Analytic discs with parameters

Differentiation, Taylor substitution, integration. `Disc` itself doesn't
use any near-internality, but it's frequently useful to consider nearly
internal functions indexed by a disc, with pointwise `Disc` dependence.
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section

namespace AnalyticDisc

open Filter Set Metric
open scoped Topology FastCol FastNormed

variable [Scale]

/-! ## Differentiation -/

section
namespace Disc

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y]

theorem of_eventually_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {f : ι → 𝓡 → Y} {g : 𝓡 → Y} (hf : ∀ᶠ i in l, Disc (f i))
    (h : ∀ z, ‖z‖ < 1 → Tendsto (fun i => f i z) l (𝓝 (g z))) :
    Disc g := by
  obtain ⟨_, hm, hd⟩ := exists_seq_forall_of_frequently hf.frequently
  exact of_tendsto hd fun z hz => (h z hz).comp hm

variable [CompleteSpace Y]

theorem clm_of_apply {f : 𝓡 → X →L[𝓡] Y}
    (h : ∀ x, Disc (fun z => f z x)) :
    Disc f := by
  refine of_local_bound fun r hr => ?_
  obtain ⟨A, _, hA⟩ := uniform_bound (fun v : {v : X // ‖v‖ ≤ 1} => h v.val)
    (fun z _ => ⟨‖f z‖, fun v => ((f z).le_opNorm v.val).trans
      (mul_le_of_le_one_right (norm_nonneg _) v.property)⟩) hr
  exact ⟨_, BDisc.clm_of_ball one_pos (fun v hv => hA ⟨v, hv⟩)⟩

/-- Pointwise analyticity commutes with differentiation; no uniform
bounds are needed. -/
theorem fderiv {f : 𝓡 → X → Y} {x}
    (hf : ∀ᶠ y in 𝓝 x, Disc (fun z => f z y))
    (hd : ∀ z, ‖z‖ < 1 → DifferentiableAt 𝓡 (f z) x) :
    Disc (fun z => fderiv 𝓡 (f z) x) := by
  refine clm_of_apply fun v => of_eventually_tendsto (l := 𝓝[≠] (0 : 𝓡))
    (f := fun t z => t⁻¹ • (f z (x + t • v) - f z x)) ?_ ?_
  · have : Tendsto (fun t : 𝓡 => x + t • v) (𝓝[≠] 0) (𝓝 x) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using (show Continuous fun t : 𝓡 => x + t • v by fun_prop).tendsto 0)
    exact (this.eventually hf).mono fun _ h => (const _).smul (h.sub hf.self_of_nhds)
  · intro z hz
    simpa using HasDerivAt.tendsto_slope_zero ((hd z hz).hasFDerivAt.hasLineDerivAt v)

end Disc
end

section
variable {Y : Type} {Y₀} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

namespace Disc

section

variable {X : Type} {X₀} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

theorem cd {f : 𝓡 → X → Y} {x}
    (hf : ∀ᶠ y in 𝓝 x, Disc (fun z => f z y))
    (hr : ∀ z, ‖z‖ < 1 → RegularAt (f z) x) (v) :
    Disc (fun z => dirDerivWithin univ v (f z) x) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have : CompleteSpace Y := ModelVectorSpace.complete
  simpa only [AsymptoticField.dirDerivWithin, fderivWithin_univ] using
    (fderiv hf fun z hz => (hr z hz).diff).clm_apply (const v)

theorem cds_disc_dirs {S : Set X} (hs : IsOpen S) {f : 𝓡 → X → Y}
    (hf : ∀ y ∈ S, Disc (fun z => f z y))
    (hr : ∀ z, ‖z‖ < 1 → RegularOn (f z) S)
    {vs : List (𝓡 → X)} (hvs : ∀ v ∈ vs, Disc v) {x} (hx : x ∈ S) :
    Disc (fun z => cds univ (vs.map (· z)) (f z) x) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have : CompleteSpace Y := ModelVectorSpace.complete
  induction vs generalizing x with
  | nil => exact hf x hx
  | cons v vs ih =>
    simp only [List.map_cons, AsymptoticField.cds, AsymptoticField.dirDerivWithin, fderivWithin_univ]
    refine (fderiv ?_ ?_).clm_apply (hvs v (by simp))
    · filter_upwards [hs.mem_nhds hx] with y hy
      exact ih (fun w hw => hvs _ (List.mem_cons_of_mem _ hw)) hy
    · intro z hz
      exact (((hr z hz).regAt (hs.mem_nhds hx)).cds _).diff

theorem cds_univ {S : Set X} (hs : IsOpen S) {f : 𝓡 → X → Y}
    (hr : ∀ z, ‖z‖ < 1 → RegularOn (f z) S)
    (hf : ∀ y ∈ S, Disc (fun z => f z y))
    (vs) {x} (hx : x ∈ S) :
    Disc (fun z => cds univ vs (f z) x) := by
  have h : ∀ v ∈ vs.map (fun v (_ : 𝓡) => v), Disc v := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact Disc.const w
  simpa [Function.comp_def] using Disc.cds_disc_dirs hs hf hr h hx

open scoped Matrix Matrix.Norms.Elementwise

theorem cjac {d e} {f : 𝓡 → AsymptoticVector d → Fin e → Y} {x}
    (hf : ∀ᶠ y in 𝓝 x, Disc (fun z => f z y))
    (hr : ∀ z, ‖z‖ < 1 → RegularAt (f z) x) :
    Disc (fun z => jacobianWithin univ (f z) x) := by
  exact pi fun i => pi fun j => (cd hf hr (asymptoticUnitVec j)).apply i

/-- Analytic parameter in a ball: differentiating at zero costs the
inverse ball radius, also on a derivative in the other variable. -/
theorem cds_vertical {S : Set X} (hs : IsOpen S) {f : 𝓡 → X → Y}
    {A R : ℝ} (hR : 0 < R)
    (hr : ∀ σ, ‖σ‖ < R → RegularOn (f σ) S)
    (hd : ∀ x ∈ S, RigOn (fun σ => f σ x) (ball 0 R))
    {x} (hx : x ∈ S) (vs) (b : ∀ σ, ‖σ‖ < R → ‖cds univ vs (f σ) x‖ ≤ A) :
    ‖AsymptoticField.dirDerivWithin univ 1 (fun σ => cds univ vs (f σ) x) 0‖ ≤ A / R := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have : CompleteSpace Y := ModelVectorSpace.complete
  obtain ⟨r, e⟩ := NormSurj.exists_eq (K := 𝓡) hR
  have sc z (hz : ‖z‖ < 1) : ‖r * z‖ < R := by
    rw [norm_mul, e]
    exact mul_lt_of_lt_one_right hR hz
  let g σ := cds univ vs (f σ) x
  have d : Disc (fun z => g (r * z)) :=
    Disc.cds_univ hs (fun z hz => hr _ (sc z hz))
      (fun y hy => hd y hy ((Disc.const r).mul .id)
        (fun z hz => mem_ball_zero_iff.mpr (sc z hz))) vs hx
  have de := (d.bdisc fun z hz => b _ (sc z hz)).norm_deriv_le
    (norm_zero.trans_lt zero_lt_one)
  rw [deriv_comp_mul_left r g, mul_zero, norm_smul, e] at de
  rwa [dirDerivWithin_one, derivWithin_univ, le_div_iff₀' hR]

/-! ## Substitution -/

variable [ModelVectorSpace X X₀]

/-- Taylor substitution along a disc. It suffices to control each
one-dimensional Taylor expansion separately, from a common center, and have
pointwise disc dependence near that center on a common neighborhood. No
uniform Taylor bounds are needed. -/
theorem substitute {S : Set X} (hs : IsOpen S) {f : 𝓡 → X → Y}
    (hr : ∀ z, ‖z‖ < 1 → RegularOn (f z) S)
    {U : Set X} (hu : IsOpen U) (hus : U ⊆ S) {x} (hx : x ∈ U)
    (hf : ∀ y ∈ U, Disc (fun z => f z y))
    {p : 𝓡 → X} (hp : Disc p)
    (hb : ∀ z, ‖z‖ < 1 → ∃ (t : 𝓡) (v : X) (A : ℝ), p z = x + t • v ∧ ‖t‖ < 1 ∧
      ∀ s ∈ uIcc 0 t, x + s • v ∈ S ∧
        ∀ n, ‖cds univ (List.replicate n v) (f z) (x + s • v)‖ ≤ A) :
    Disc (fun z => f z (p z)) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  let term (k : ℕ) z := cds univ (List.replicate k (p z - x)) (f z) x
  have hd (k : ℕ) : Disc (term k) := by
    have dirs : ∀ g ∈ List.replicate k (fun z => p z - x), Disc g := by
      intro g hg
      rw [(List.mem_replicate.mp hg).2]
      exact hp.sub (const x)
    simpa using cds_disc_dirs hu hf (fun z hz => (hr z hz).mono hus) dirs hx
  refine of_tendsto (l := atTop) (fun n => sum (Finset.range n)
    (fun k _ => (const (k.factorial : 𝓡)⁻¹).smul (hd k))) ?_
  intro z hz
  obtain ⟨t, v, A, he, ht, h⟩ := hb z hz
  exact (hr z hz).tendsto_taylor_open' hs he ht
    (fun s hs => (h s hs).1) (fun s hs => (h s hs).2)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [IsUltrametricDist E] [CompleteSpace E] {R : ℝ}

theorem norm_sub_center {p : 𝓡 → E} (hp : Disc p)
    (h : ∀ z, ‖z‖ < 1 → ‖p z - p 0‖ ≤ R) {z} (hz : ‖z‖ < 1) :
    ‖p z - p 0‖ ≤ ‖z‖ * R := by
  simpa using ((hp.sub (const (p 0))).bdisc h).norm_sub_le hz (by simp : ‖(0 : 𝓡)‖ < 1)
end

/-- Taylor substitution in a cap: it suffices that the moving point
stays within strictly scaled directions about a common anchor.
No uniform-in-parameter jet price is needed. -/
theorem substitute_cap {S P : Set X} (hs : IsOpen S) {f : 𝓡 → X → Y}
    {x} (hx : x ∈ S)
    (hm : ∀ v ∈ P, ∀ t : 𝓡, ‖t‖ < 1 → x + t • v ∈ S)
    (hr : ∀ z, ‖z‖ < 1 → RegularOn (f z) S)
    (hf : ∀ y ∈ S, Disc (fun z => f z y))
    (hj : ∀ z, ‖z‖ < 1 → ∃ A, ∀ y ∈ S, JetBound P (f z) y A)
    {p : 𝓡 → X} (hp : Disc p)
    (hb : ∀ z, ‖z‖ < 1 → ∃ (t : 𝓡) (v : X), ‖t‖ < 1 ∧ v ∈ P ∧ p z - x = t • v) :
    Disc (fun z => f z (p z)) := by
  refine substitute hs hr hs Subset.rfl hx hf hp ?_
  intro z hz
  obtain ⟨t, v, ht, hv, e⟩ := hb z hz
  obtain ⟨A, hA⟩ := hj z hz
  refine ⟨t, v, A, by rw [← e, add_sub_cancel], ht, fun s hs => ?_⟩
  have m := hm v hv s ((dc_norm_step hs).trans_lt ht)
  exact ⟨m, (hA _ m).bound_replicate hv⟩

theorem step_of_dilate {E : Type*} [AddCommGroup E] [Module 𝓡 E] {P : Set E} {w : E}
    (h : ∃ c : 𝓡, 1 < ‖c‖ ∧ c • w ∈ P) :
    ∃ (t : 𝓡) (v : E), ‖t‖ < 1 ∧ v ∈ P ∧ w = t • v := by
  obtain ⟨c, hc, hv⟩ := h
  have h0 := norm_pos_iff.mp (zero_lt_one.trans hc)
  exact ⟨c⁻¹, _, (norm_inv c).trans_lt (inv_lt_one_of_one_lt₀ hc), hv,
    (inv_smul_smul₀ h0 _).symm⟩

theorem compose_cjet_param {p : 𝓡 → X} (hp : Disc p) {R : ℝ} (hR : 0 < R)
    (hb : ∀ z, ‖z‖ < 1 → ‖p z - p 0‖ ≤ R)
    {f : 𝓡 → X → Y} (hr : ∀ z, ‖z‖ < 1 → RegularOn (f z) (ball (p 0) R))
    (hf : ∀ y ∈ ball (p 0) R, Disc (fun z => f z y))
    (hj : ∀ z, ‖z‖ < 1 → ∃ A, ∀ y ∈ ball (p 0) R,
      JetBound {v | ‖v‖ ≤ R} (f z) y A) :
    Disc (fun z => f z (p z)) := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  have : CompleteSpace X := ModelVectorSpace.complete
  refine substitute_cap isOpen_ball (mem_ball_self hR)
    (fun _ hv _ ht => step_ball_small hR hv ht) hr hf hj hp ?_
  intro z hz
  -- The varied point is a step of size z in an allowed direction.
  let displacement := fun w => p w - p 0
  let v := dslope displacement 0 z
  have hv : ‖v‖ ≤ R := ((hp.sub (const _)).bdisc hb).dslope_zero.norm_le hz
  exact ⟨z, v, hz, hv, by simp [v, smul_dslope_zero, displacement]⟩

theorem compose_cjet {p : 𝓡 → X} (hp : Disc p) {R : ℝ} (hR : 0 < R)
    (hb : ∀ z, ‖z‖ < 1 → ‖p z - p 0‖ ≤ R)
    {f : X → Y} (hr : RegularOn f (ball (p 0) R))
    {A} (hj : ∀ y ∈ ball (p 0) R, JetBound {v | ‖v‖ ≤ R} f y A) :
    Disc (fun z => f (p z)) := by
  exact hp.compose_cjet_param hR hb (fun _ _ => hr) (fun _ _ => const _) (fun _ _ => ⟨A, hj⟩)

end

/-! ## Integration

For both averaging operations (`ci` and `isum`) a uniform boundedness
principle gets us back to the BDisc theorem. In each case we can bound
slices, being nearly internal functions on K-sets.
-/

theorem ci {a b : 𝓡} {f : 𝓡 → 𝓡 → Y}
    (hf : ∀ t ∈ uIcc a b, Disc (fun z => f z t))
    (hni : ∀ z, ‖z‖ < 1 → NearlyInternalOn (f z) (uIcc a b)) :
    Disc (fun z => intervalIntegral a b (f z)) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine of_local_bound (fun r hr => ?_)
  obtain ⟨A, _, hA⟩ := uniform_bound (fun t : uIcc a b => hf _ t.property)
    (fun z hz => (hni z hz).interval_bounded.imp (fun _ h t => h _ t.property)) hr
  exact ⟨_, BDisc.ci (fun t ht => hA ⟨t, ht⟩)
    (fun z hz => hni _ (BDisc.norm_rescale hr hz.le))⟩

section
variable {J : Set 𝓡} {f : 𝓡 → Y} {a t d : 𝓡}

/-- If an NI integrand is analytic along a disc, its primitive is too. -/
theorem primitive (h : Disc (fun z => f (t + z * d)))
    (oo : J.OrdConnected) (hn : NearlyInternalOn f J) (ha : a ∈ J)
    (moves : ∀ z, ‖z‖ < 1 → t + z * d ∈ J) :
    Disc (fun z => AsymptoticField.intervalIntegral a (t + z * d) f) := by
  have small {s : 𝓡} (hs : s ∈ uIcc 0 1) : ‖s‖ ≤ 1 := by
    simpa using dc_norm_step hs
  have g : Disc (fun z => AsymptoticField.intervalIntegral 0 1 (fun s => f (t + s * z * d))) := by
    apply Disc.ci
    · intro s hs r hr
      have k : ‖s * r‖ < 1 := mul_comm s r ▸ BDisc.norm_rescale hr (small hs)
      simpa only [mul_assoc s r] using h (s * r) k
    · intro z hz
      exact hn.comp (by fun_prop) fun s hs =>
        moves _ (mul_comm z s ▸ BDisc.norm_rescale hz (small hs))
  refine ((Disc.const (AsymptoticField.intervalIntegral a t f)).add
    ((Disc.id.mul (.const d)).smul g)).congr ?_
  intro z hz
  have ht : t ∈ J := by simpa using moves 0 (by simp)
  have k := hn.mono (oo.uIcc_subset ht (moves z hz))
  rw [← intervalIntegral_add_adjacent (hn.mono (oo.uIcc_subset ha ht)) k,
    intervalIntegral_unit k, add_sub_cancel_left]
  simp only [mul_assoc]

end

theorem isum {a b : 𝓡} {f : 𝓡 → 𝓡 → Y}
    (hf : ∀ t ∈ irange a b, Disc (fun z => f z t))
    (hni : ∀ z, ‖z‖ < 1 → NearlyInternalOn (f z) (irange a b)) :
    Disc (fun z => isum a b (f z)) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have hb (z) (hz : ‖z‖ < 1) : ∃ A, ∀ i : irange a b, ‖f z i‖ ≤ A := by
    obtain ⟨A, h⟩ := (kSet_irange.image (hni z hz)).isBounded.exists_norm_le
    exact ⟨A, fun i => h _ ⟨_, i.property, rfl⟩⟩
  refine Disc.of_local_bound fun r hr => ?_
  obtain ⟨A, _, hA⟩ := Disc.uniform_bound (fun i : irange a b => hf _ i.property) hb hr
  exact ⟨_, BDisc.isum (fun t ht => hA ⟨t, ht⟩)
    (fun z hz => hni _ (BDisc.norm_rescale hr hz.le))⟩

theorem cubeIntegral {d : ℕ} {r : 𝓡} {f : 𝓡 → AsymptoticVector d → Y}
    (hf : ∀ x ∈ ccube d r, Disc (fun z => f z x))
    (hni : ∀ z, ‖z‖ < 1 → NearlyInternalOn (f z) (ccube d r)) :
    Disc (fun z => cubeIntegral r (f z)) := by
  induction d with
  | zero => exact hf 0 (fun i => Fin.elim0 i)
  | succ d ih =>
    unfold SpatialIntegral.cubeIntegral
    exact ci
      (fun t ht => ih (fun _ hx => hf _ (cons_mem_ccube.mpr ⟨ht, hx⟩))
        (fun z hz => NearlyInternalOn.cube_slice (hni z hz) ht))
      (fun z hz => NearlyInternalOn.cubeIntegral_slice (hni z hz))

/-- Disc analyticity of the integral; the support bound may depend
arbitrarily on `z`. -/
theorem spaceIntegral {d : ℕ} {f : 𝓡 → AsymptoticVector d → Y}
    (hf : ∀ x, Disc (fun z => f z x))
    (hs : ∀ z, ‖z‖ < 1 → Spaceable (f z)) :
    Disc (fun z => spaceIntegral (f z)) := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine of_tendsto (l := 𝓝[>] (0 : 𝓡)) (fun r => cubeIntegral (r := r⁻¹) (fun x _ => hf x)
    (fun z hz => (hs z hz).ni.mono (subset_univ _))) ?_
  exact fun z hz => tendsto_const_nhds.congr'
    (tendsto_inv_nhdsGT_zero.eventually (hs z hz).eventually_eq)

end Disc

variable {d : ℕ} {A : ℝ}

theorem BDisc.spaceIntegral {R : ℝ} (hR : 0 ≤ R) {f : 𝓡 → AsymptoticVector d → Y}
    (hf : ∀ x, BDisc (fun z => f z x) A)
    (hn : ∀ z, ‖z‖ < 1 → NearlyInternal (f z))
    (hs : ∀ z, ‖z‖ < 1 → ∀ x, R < ‖x‖ → f z x = 0) :
    BDisc (fun z => spaceIntegral (f z)) (R ^ d * A) := by
  refine (Disc.spaceIntegral (fun x => (hf x).disc)
    (fun z hz => ⟨hn z hz, _, hs z hz⟩)).bdisc fun z hz => ?_
  exact norm_spaceIntegral_le (hn z hz) hR (hs z hz) (fun x => (hf x).norm_le hz)

end

/-! ## Special functions -/

theorem bdisc_wave : BDisc wave 1 := by
  rw [show wave = fun x => cI ^ 0 * wave x by simp]
  refine BDisc.of_deriv (fun i x => cI ^ i * wave x)
    (fun i => (NearlyInternalOn.const _).mul NearlyInternalOn.id.wave) (fun i x _ => ?_)
    (fun i x _ => by simp)
  rw [pow_succ, mul_assoc]
  exact (hasDerivAt_wave x).const_mul _

/-- Composition with the plane wave when the phase stays within
one unit of its value at the origin. -/
theorem Disc.wave {f : 𝓡 → 𝓡} (hf : Disc f)
    (hb : ∀ z, ‖z‖ < 1 → ‖f z - f 0‖ ≤ 1) : Disc (fun z => wave (f z)) := by
  let g z := f z - f 0
  have hg : BDisc g 1 := (hf.sub (Disc.const _)).bdisc hb
  have h z (hz : ‖z‖ < 1) : ‖g z‖ < 1 :=
    (hf.norm_sub_center hb hz).trans_lt (by simpa)
  refine ((bdisc_wave.disc.compose_open hg.disc h).mul
    (Disc.const (AsymptoticField.wave (f 0)))).congr fun z _ => ?_
  rw [← wave_add]
  simp [g]

/-- A disc width limits all active frequencies. The coefficient
varies as a pure wave when translating along a disc. Only
`(hd x).disc` matters; no need for its uniform bound. -/
theorem pcf_cutoff_disc {f : 𝓡 → 𝓒} (hf : NearlyInternal f) (hp : Function.Periodic f 1)
    {A : ℝ} {v : 𝓡} (hd : ∀ x, BDisc (fun t => f (x + t * v)) A)
    {k : 𝓡} (hk : k ∈ cInt) (hi : 1 < ‖k * v‖) : pcf 1 f k = 0 := by
  have hm : Disc (fun t => pcf 1 (fun x => f (t * v + x)) k) := by
    simp only [pcf, inv_one, one_smul]
    refine Disc.ci (f := fun t x => cchar 1 (-k) x * f (t * v + x)) ?_ ?_
    · intro x _
      simp_rw [add_comm _ x]
      exact (Disc.const _).mul (hd x).disc
    · intro t _
      exact (NearlyInternalOn.cchar _ (.const _) .id).mul
        (hf.after ((NearlyInternalOn.const _).add NearlyInternalOn.id))
  simp_rw [pcf_translate hf hp hk] at hm
  have h : BDisc (fun t => cchar 1 k (t * v) * pcf 1 f k) ‖pcf 1 f k‖ :=
    hm.bdisc (by intros; simp)
  have b := h.norm_deriv_le (x := 0) (by simp)
  simp_rw [mul_comm _ v] at b
  rw [deriv_comp_mul_left v (fun t => cchar 1 k t * pcf 1 f k), mul_zero,
    ((hasDerivAt_cchar 1 k 0).mul_const (pcf 1 f k)).deriv, norm_smul, norm_mul,
    norm_mul, norm_cfreq] at b
  have lt : 1 < ‖v‖ * ‖k‖ := by rwa [mul_comm, ← norm_mul]
  by_contra ne
  exact (lt_mul_of_one_lt_left (norm_pos_iff.mpr ne) lt).not_ge (by simpa [mul_assoc] using b)

end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
