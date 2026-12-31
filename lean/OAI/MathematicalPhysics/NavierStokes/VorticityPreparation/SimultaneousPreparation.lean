module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion.Ideal
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion.Rapid
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion.Reduction
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Schedule

/-!
# Simultaneous preparation

Final construction and proof. We estimate the ideal loop, then
pay for tracking, rapid compression, and the nonlinear error at
the dwell; finally apply the waiting lemma and complex reduction.

## Linear preparation estimate

Paper I §2. Two Leray pullbacks with opposite motions, separated by
short diffusion. The first pullback prepares half of the target, plus a
remainder that is small but that the opposite motion could exactly use to
undo this gain. Diffusion prevents this cancellation.

We compute on one patch before projecting. Leave one copy of the seed in
the diffused profile: then after the second pullback we gain the other half.
The term carried over from the first gain is controlled by the damping lemma
of `Ideal`, including far-field amplification on all the other patches.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.ClosedMotion

open Wave Set _root_.MeasureTheory
open Filter
open scoped RealInnerProductSpace ContDiff Topology FastVector FastLp FastSob

section

private lemma transposeC_ofReal (A z) :
    transposeC A (ofRealVec ℂ z) = ofRealVec ℂ (transp A z) :=
  ofRealMat_ofRealVec ..

variable {ι : Type} {K : Set R3}

lemma Mesh.ideal_localized (m : Mesh K) (h) : Local (m.ideal h) :=
  ⟨_, m.total_compact, (m.ideal_auto h).support⟩

namespace Rate
variable {h : ι → Scale} {k : ℤ} {f : ι → X}

lemma compact_X (hc : IsCompact K)
    (hf : ∀ i x, x ∉ K → f i x = 0)
    (hh : Rate (fun i : ι × R3 => h i.1) k (fun i => f i.1 i.2)) :
    Rate h k f := by
  obtain ⟨B, _, hb⟩ := compact_bound (E := C3) hc
  obtain ⟨A, _, ha⟩ := hh
  refine mk (C := B * A) fun i => ?_
  rw [mul_assoc]
  exact hb _ (fun _ hx => by_contra fun hn => hx (hf i _ hn)) _ fun x => ha (i, x)

lemma proj (hf : Rate h k f) :
    Rate h k (fun i => P (f i)) := by
  obtain ⟨_, _, hb⟩ := P_bound
  exact hf.of_mul_le fun _ => hb _

end Rate

namespace Stencil

variable {e : Fin 3} {S : Set R3} (d : Stencil e S)

/-! ### One patch: the state after one pulse, before projection

* `token`: original velocity seed (scaled by h).
* `tint`: half the desired impulse.
* `sheet`: explicit pre-projection representative of a Leray
  pullback of token, already near tint. Used at either sign.
* `remnant`: diffused sheet less token; compare `spill` in `Ideal`.
-/

def source : Wave R3 :=
  ofCompact d.a d.a_smooth (.of_support_subset_isCompact d.compact d.a_supp)

def token (h : Scale) : Wave C3 := h.val • send (ofRealVec ℂ) d.source

def tint : Wave C3 := send (ofRealVec ℂ)
  (ofCompact d.half d.half_sm (.of_support_subset_isCompact d.compact d.half_supp))

def sheet (h : Scale) (s : ℝ) : Wave C3 := send (ofRealVec ℂ)
  (ofCompact (d.front.profile h s) (d.front.profile_sm ..)
    (.of_support_subset_isCompact d.compact (d.front.profile_supp ..)))

def remnant (h : Scale) (t : ℝ) : Wave C3 :=
  diffuse t (d.sheet h h.step) - d.token h

lemma token_apply (h x) : d.token h x = ofRealVec ℂ (h.val • d.a x) := by
  rw [map_smul]; rfl

lemma remnant_apply (h) {t} (ht : 0 < t) (x) :
    d.remnant h t x = ofRealVec ℂ (d.front.spill h t x) := by
  rw [remnant, Wave.sub_apply, diffuse_apply ht, token_apply, Front.spill, map_sub]
  congr 1
  let f := d.front.profile h h.step
  have hi : Integrable (fun y => gaussianKernel t y • f (x - y)) :=
    integrable_heat ht le_rfl (d.front.mem_profile ..) [] x
  rw [heat, ite_eq_right ht.ne', heat, ite_eq_right ht.ne']
  change (∫ y, gaussianKernel t y • ofRealVec ℂ (f (x - y))) =
    ofRealVec ℂ (∫ y, gaussianKernel t y • f (x - y))
  rw [← (ofRealVec ℂ).integral_comp_comm hi]
  simp_rw [map_smul]

lemma token_sol (h) : P (d.token h) = d.token h := by
  rw [← sol_iff, solenoidal_iff_coordDivergence ((d.token h).smooth.of_le (by simp)),
    funext (d.token_apply h)]
  refine divg_extend ℂ ?_
  funext x; rw [coordDivergence_op.const_smul, d.a_div, Pi.zero_apply, smul_zero]

variable {h : ι → Scale} {s t : ι → ℝ}

lemma sheet_apply (h s x) : d.sheet h s x = ofRealVec ℂ (d.front.profile h s x) := rfl

lemma sheet_rate (hs : ∀ i, |s i| ≤ (h i).step) :
    Rate h 1 (fun i => d.sheet (h i) (s i) - d.tint) := by
  apply Rate.compact_X d.compact
  · intro i x hx
    have hp : d.front.profile (h i) (s i) x = 0 :=
      by_contra fun hn => hx (d.front.profile_supp _ _ hn)
    have hz : d.half x = 0 := by_contra fun hn => hx (d.half_supp hn)
    rw [Wave.sub_apply, sheet_apply, tint, send_apply, ofCompact_apply, hp, hz, sub_self]
  · refine ((d.front.profile_sub_rate
      (fun i : ι × R3 => hs i.1) Prod.snd).map (ofRealVec ℂ)).congr fun i => ?_
    rw [Wave.sub_apply, map_sub]; rfl

lemma remnant_rate (ht : Diffusion h t) :
    Rate h 1 (fun i => d.remnant (h i) (t i) - d.tint) := by
  have htint : Rate h 16 (fun i => diffuse (t i) d.tint - d.tint) := by
    obtain ⟨C, hc⟩ := diffuse_small d.tint
    exact ht.length.of_mul_le (C := C) fun i => by
      simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hc _ (ht.pos i).le
  have hs (i) : |(h i).step| ≤ (h i).step := (abs_of_pos (h i).step_pos).le
  have hd : Rate h 1 (fun i => diffuse (t i) (d.sheet (h i) (h i).step - d.tint)) :=
    (d.sheet_rate hs).of_le fun i => diffuse_norm (ht.pos i).le _
  have htkn : Rate h 1 (fun i => d.token (h i)) :=
    (Rate.scale h).smul (Rate.const _ (send (ofRealVec ℂ) d.source))
  refine ((hd.add (htint.mono (by decide))).sub htkn).congr fun i => ?_
  rw [remnant, map_sub, sub_add_sub_cancel, sub_right_comm]

end Stencil

namespace Mesh

variable (m : Mesh K) (p : m.Index)

def texture := (m.stencil p).tint + (m.stencil p).tint

lemma texture_apply (x) :
    m.texture p x = shape.ψ p.2 (m.coord p x) • unitVec p.2 := by
  rw [texture, Wave.add_apply, Stencil.tint, send_apply, ofCompact_apply, Stencil.half,
    stencil_ψ, map_smul, ofRealVec_unitVec, ← add_smul, ← add_mul]
  norm_num

lemma carry_token (h : Scale) (t s) (hs : s = -h.step * t) (hd : |s| = h.step) :
    carry (m.ideal h) t ((m.stencil p).token h) =
      P ((m.stencil p).sheet h s) := by
  let d := m.stencil p
  let g := h.val • ofCompact (d.front.gauge s h.freq) (d.front.gauge_sm ..)
    (.of_support_subset_isCompact d.compact (d.front.gauge_supp ..))
  rw [carry_eq, ← sub_eq_zero, ← map_sub]
  refine kills_grad _ (send Complex.ofRealCLM g) fun x => ?_
  rw [Wave.sub_apply, pull_apply (m.ideal_localized _), Stencil.token_apply,
    transposeC_ofReal, map_smul (transp _), Stencil.sheet_apply,
    ← m.ideal_profile h p t s hs hd, smul_sub, ← map_sub]
  rw [Motion.D, sub_sub_cancel, ← grad_op.const_smul, ← grad_ofReal]
  rfl

/-- Exact formula for the gain of the linear loop. -/
lemma loop_token (h : Scale) {t} (ht : 0 ≤ t) :
    carry (m.ideal h) 1 (diffuse t (carry (m.ideal h) (-1) ((m.stencil p).token h))) =
      P ((m.stencil p).sheet h (-h.step)) +
      P (pull (m.ideal h) 1 ((m.stencil p).remnant h t)) := by
  have hd := abs_of_pos h.step_pos
  rw [m.carry_token p h (-1) _ (by simp) hd, diffuse_P ht, carry_P (m.ideal_localized h),
    ← m.carry_token p h 1 _ (by simp) ((abs_neg _).trans hd), ← carry_eq, Stencil.remnant, map_sub,
    add_sub_cancel]

variable {h : ι → Scale} {t : ι → ℝ}

/-- The remnant is barely changed by the second pullback. -/
lemma pull_remnant (ht : Diffusion h t) :
    Rate h 1 (fun i =>
      let r := (m.stencil p).remnant (h i) (t i)
      pull (m.ideal (h i)) 1 r - r) := by
  apply Rate.compact_X m.total_compact
  · intro i x hx
    rw [Wave.sub_apply, pull_out m.total_compact ((m.ideal_auto _).support) _ _ hx, sub_self]
  · let x := fun i : ι × R3 => i.2
    let H := fun i : ι × R3 => h i.1
    have u (_ : ι × R3) : |(1 : ℝ)| ≤ 1 := abs_one.le
    have herr := (m.stencil p).front.spill_pull_error (ht.comp Prod.fst)
      (m.ideal_rate (h := H) u x) ((m.ideal_deriv_rate u x).map (transpCLM ℝ))
      (m.others_cl p) (m.apart p)
      (fun i hi => m.ideal_vertical (H i) p 1 (fun hn => hi (m.ideal_others _ _ _ hn)))
    refine (herr.map (ofRealVec ℂ)).congr fun i => ?_
    rw [Wave.sub_apply, pull_apply (m.ideal_localized _), Stencil.remnant_apply _ _ (ht.pos _),
      Stencil.remnant_apply _ _ (ht.pos _), transposeC_ofReal, ← map_sub]
    rfl

lemma outbound_rate (h : ι → Scale) :
    Rate h 0 (fun i =>
      carry (m.ideal (h i)) (-1) ((m.stencil p).token (h i))) := by
  have hs i := abs_of_pos (h i).step_pos
  simp_rw [fun i => m.carry_token p (h i) (-1) _ (by simp) (hs i)]
  apply Rate.proj
  refine ((((m.stencil p).sheet_rate (fun i => (hs i).le)).mono (by decide)).add
    (Rate.const _ (m.stencil p).tint)).congr fun _ => (sub_add_cancel ..).symm

lemma loop_rate (ht : Diffusion h t) :
    Rate h 1 (fun i =>
      carry (m.ideal (h i)) 1 (diffuse (t i)
        (carry (m.ideal (h i)) (-1) ((m.stencil p).token (h i)))) - P (m.texture p)) := by
  have hs i : |-(h i).step| ≤ (h i).step :=
    ((abs_neg _).trans (abs_of_pos (h i).step_pos)).le
  refine (((m.stencil p).sheet_rate hs).add
    ((m.pull_remnant p ht).add ((m.stencil p).remnant_rate ht))).proj.congr fun i => ?_
  rw [loop_token m p _ (ht.pos i).le, texture, sub_add_sub_cancel, sub_add_sub_comm,
    map_sub, ← map_add]

end Mesh

/-! ### Summing the patches -/

namespace Request

variable (Q : Request) (m : Mesh Q.K)

lemma texture : Q.IsTexture shape m m.texture := m.texture_apply

lemma total_sub (hm : Q.Inside m) : m.total ⊆ Q.U :=
  iUnion_subset fun i => (m.patch_sub i).trans (hm _)

lemma sources (hm : Q.Inside m) :
    Q.IsFamily (fun i => (m.stencil i).source) where
  compact := ⟨_, m.total_compact, Q.total_sub m hm, fun i _ hx =>
    by_contra fun hn => hx (mem_iUnion.mpr ⟨i, (m.stencil i).a_supp hn⟩)⟩
  div i := (m.stencil i).a_div

def cost : ℝ := price (Q.meshAmplitudes m) (fun i => (m.stencil i).source)

/-- The full seed for target p. -/
def start (h : Scale) (p : Q.Z) : X :=
  Q.mosaic m (fun i => (m.stencil i).token h) p

lemma start_eq (h : Scale) :
    Q.start m h = seed (Q.meshAmplitudes m) (fun i => (m.stencil i).source) h.val := rfl

/-- Desired state just before the long wait. -/
def waypoint (p : Q.Z) : X := P (Q.mosaic m m.texture p)

/-- After forward ideal compression. -/
def outbound (h : Scale) (p : Q.Z) : X :=
  carry (m.ideal h) (-1) (Q.start m h p)

/-- After forward ideal compression and linear diffusion. -/
def paused (h : Scale) (ν : ℝ) (p : Q.Z) : X :=
  diffuse (ν * h.dwell) (Q.outbound m h p)

lemma map_mosaic (f) (p : Q.Z) (A : X →ₗ[ℂ] X) :
    A (Q.mosaic m f p) = Q.mosaic m (fun i => A (f i)) p := by
  rw [mosaic, mosaic, Amplitudes.mix, Amplitudes.mix, map_sum]
  simp_rw [map_smul]

lemma sub_mosaic (f g) (p : Q.Z) :
    Q.mosaic m f p - Q.mosaic m g p = Q.mosaic m (fun i => f i - g i) p := by
  simp [mosaic, Amplitudes.mix, smul_sub, Finset.sum_sub_distrib]

lemma start_sol (h : Scale) (p : Q.Z) : Solenoidal (Q.start m h p) := by
  rw [sol_iff, start, map_mosaic]
  simp_rw [Stencil.token_sol]

lemma mosaic_bound_H (f) (k) :
    ∃ B : ℝ, ∀ p, ‖p‖ ≤ Q.R → ‖lift k (Q.mosaic m f p)‖ ≤ B := by
  let C := Q.meshAmplitudes m
  refine ⟨∑ i, ‖C.coeff i‖ * Q.R * ‖lift k (f i)‖, fun p hp => ?_⟩
  rw [mosaic, Amplitudes.mix, map_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [lift_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right ((C.coeff i).le_of_opNorm_le_of_le le_rfl hp) (norm_nonneg _)

lemma start_bound (h k) : ∃ B, ∀ p, ‖p‖ ≤ Q.R → ‖lift k (Q.start m h p)‖ ≤ B :=
  Q.mosaic_bound_H m _ k

lemma paused_bound (h : Scale) (k) :
    ∃ B, ∀ ν ∈ Q.interval, ∀ p, ‖p‖ ≤ Q.R → ‖lift k (Q.paused m h ν p)‖ ≤ B := by
  obtain ⟨B, hb⟩ := Q.mosaic_bound_H m
    (fun i => carry (m.ideal h) (-1) ((m.stencil i).token h)) k
  refine ⟨B, fun ν hν p hp => ?_⟩
  have ht := (mul_pos (Q.positive hν) h.dwell_pos).le
  rw [paused, outbound, start, map_mosaic, lift_diffuse _ ht]
  exact (HartleySpace.norm_heat_le ht _).trans (hb p hp)

lemma mosaic_rate {h : ι → Scale} {p : ι → Q.Z} (hp : ∀ j, ‖p j‖ ≤ Q.R)
    {k} {f : ι → m.Index → X} (hf : ∀ i, Rate h k (fun j => f j i)) :
    Rate h k (fun j => Q.mosaic m (f j) (p j)) := by
  have hb : Rate h 0 p := .bounded hp
  apply Rate.sum
  intro i
  simpa only [zero_add] using ((hb.map ((Q.meshAmplitudes m).coeff i)).smul (hf i))

lemma outbound_rate (h : ι → Scale) {p : ι → Q.Z} (hp : ∀ j, ‖p j‖ ≤ Q.R) :
    Rate h 0 (fun j => Q.outbound m (h j) (p j)) := by
  simp only [outbound, start, map_mosaic]
  exact Q.mosaic_rate m hp (fun i => m.outbound_rate i h)

lemma outbound_bound :
    ∃ B, ∀ h p, ‖p‖ ≤ Q.R → ‖Q.outbound m h p‖ ≤ B := by
  obtain ⟨B, _, hb⟩ := Q.outbound_rate m Prod.fst
    (p := fun i : Scale × {p : Q.Z // ‖p‖ ≤ Q.R} => i.2) (fun i => i.2.prop)
  exact ⟨B, fun h p hp => by simpa using hb (h, ⟨p, hp⟩)⟩

theorem loop_rate
    (h : ι → Scale) {ν : ι → ℝ} {p : ι → Q.Z}
    (hν : ∀ j, ν j ∈ Q.interval) (hp : ∀ j, ‖p j‖ ≤ Q.R) :
    Rate h 1 (fun j => carry (m.ideal (h j)) 1 (Q.paused m (h j) (ν j) (p j)) -
      Q.waypoint m (p j)) := by
  simp only [paused, outbound, start, waypoint, map_mosaic, sub_mosaic]
  exact Q.mosaic_rate m hp (fun i => m.loop_rate i
    (diffusion_dwell h isCompact_Icc (fun _ => Q.positive) hν))

end Request
end

/-!
## Realizing the loop

Rates only involve the ideal motions and the low norms. Once the small
parameter h is frozen, we are free to demand arbitrarily good tracking of
the particle motion, and then arbitrarily good accuracy of the rapid-motion
approximation to Leray pullback.
-/

namespace Scale

def small : Filter Scale := comap val (𝓝[>] 0)

instance : small.NeBot := by
  rw [small, comap_neBot_iff]
  intro s hs
  obtain ⟨x, hx, hx'⟩ := Filter.nonempty_of_mem (inter_mem hs (Ioc_mem_nhdsGT one_pos))
  exact ⟨⟨x, hx'.1, hx'.2⟩, hx⟩

lemma tends : Tendsto val small (𝓝 0) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

lemma dwell_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ h in small, h.dwell ≤ ε := by
  have ht : Tendsto dwell small (𝓝 0) := by unfold dwell; simpa using tends.pow 32
  exact ht.eventually (ge_mem_nhds hε)

/-- Desired accuracy on each pulse. -/
def tol (h : Scale) := h.val ^ 10

lemma tol_pos (h : Scale) : 0 < h.tol := pow_pos h.pos _

lemma tol_le (h : Scale) : h.tol ≤ 1 := pow_le_one₀ h.pos.le h.le_one

lemma dwell_pow (h : Scale) : h.dwell ^ (5 / 16 : ℝ) = h.tol := by
  rw [dwell, ← Real.rpow_natCast_mul h.pos.le]
  norm_num [tol]

lemma cheap (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in small, h.val * B < ε :=
  (tends.mul_const B).eventually (gt_mem_nhds (by simpa using hε))

end Scale

lemma Rate.eventually {ι E : Type} [SeminormedAddCommGroup E] {h : ι → Scale} {f : ι → E}
    (hf : Rate h 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in Scale.small, ∀ i, h i = z → ‖f i‖ ≤ ε := by
  obtain ⟨C, _, hc⟩ := hf
  filter_upwards [Scale.cheap C hε] with z hz i hi
  exact (hc i).trans (by rw [hi, zpow_one, mul_comm]; exact hz.le)

lemma Mesh.excursion {K} (m : Mesh K) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ h in Scale.small, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, dist (m.ideal h t x) x ≤ d := by
  let I := Scale × Icc (0 : ℝ) 1 × R3
  have hu (i : I) : |i.2.1.val| ≤ 1 :=
    (abs_of_nonneg i.2.1.prop.1).trans_le i.2.1.prop.2
  have hb := m.ideal_rate (h := Prod.fst) hu (fun i => i.2.2)
  filter_upwards [(hb.mono (by decide)).eventually hd] with h hh t ht x
  rw [dist_eq_norm]
  exact hh (h, ⟨t, ht⟩, x) rfl

/-! ### Tracking and budget through the second pulse -/

namespace Request
variable (Q : Request)

/-- A localized excursion we are allowed to use as forward pulse. -/
structure Pulse (F : Motion) : Prop extends PotentialSynthesis.Commanded Q.S F where
  vanishes : ∃ a : ℝ, 0 < a ∧ ∀ t ∉ Icc a (1 - a), F.velocity t = 0
  localized : Local F
  small : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, dist (F t x) x ≤ Q.d / 2

/-- Tracking good enough for this scale. -/
structure Ticket (m : Mesh Q.K) (h : Scale) (F : Motion) : Prop extends Q.Pulse F where
  close : ∀ x, dist (F.D 1 x) ((m.ideal h).D 1 x) ≤ 1
  outward : ∀ p, ‖p‖ ≤ Q.R →
    ‖carry F.symm 1 (Q.start m h p) - Q.outbound m h p‖ ≤ h.tol
  inward : ∀ ν ∈ Q.interval, ∀ p, ‖p‖ ≤ Q.R →
    ‖carry F 1 (Q.paused m h ν p) - carry (m.ideal h) 1 (Q.paused m h ν p)‖ ≤ h.tol

lemma ticket (m : Mesh Q.K) (hm : Q.Inside m) :
    ∀ᶠ h in Scale.small, ∃ F, Q.Ticket m h F := by
  have hd := half_pos (half_pos Q.dpos)
  filter_upwards [m.excursion hd] with h hx
  -- Need a common compact set and H³ bound; both can depend on h.
  obtain ⟨K, hc, -, hk⟩ := Q.controls.support
  have hs := ((m.ideal_auto h).support).mono (subset_union_right (s := K))
  obtain ⟨B₁, h₁⟩ := Q.start_bound m h 3
  obtain ⟨B₂, h₂⟩ := Q.paused_bound m h 3
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, |t| ≤ 1 → Stretch (m.ideal h) t C := by
    obtain ⟨_, _, hb⟩ := m.ideal_deriv_rate
      (h := fun _ => h) (fun i : {t : ℝ // |t| ≤ 1} × R3 => i.1.prop) Prod.snd
    exact ⟨_, fun t ht x => hb (⟨t, ht⟩, x)⟩
  obtain ⟨A, ha, hA⟩ := carry_tracking (hc.union m.total_compact) C (max B₁ B₂)
  let ε := min (min 1 (Q.d / 2 / 2)) (h.tol / A)
  have hp : 0 < ε := lt_min (lt_min one_pos hd) (div_pos h.tol_pos ha)
  have he : A * ε ≤ h.tol := (le_div_iff₀' ha).mp (min_le_right ..)
  obtain ⟨F, hF⟩ := Q.track _ (m.driver_smooth h) (m.driver_div h)
    (fun x hn => m.driver_zero _ x (fun ht => hn (Q.outer (Q.total_sub m hm ht)))) ε hp
  have hsF : F.SupportedIn K := Motion.supportedIn_of_velocity (hF.start 0 le_rfl)
    (fun t => hk _ (hF.allowed t))
  have hf := hsF.mono (subset_union_left (t := m.total))
  have hpos := hF.endpoint
  have hneg := hF.endpoint_inv
  rw [← m.ideal_eq] at hpos
  rw [(m.ideal_auto h).flow_back, (m.ideal_auto h).symm] at hneg
  refine ⟨F, {
    toCommanded := hF.toCommanded
    vanishes := hF.vanishes
    localized := ⟨_, hc, hsF⟩
    small := ?_
    close := fun x => (hpos.2 x).trans ((min_le_left ..).trans (min_le_left ..))
    outward := fun p hp => (hA hf.symm hs (hC _ (by simp)) hneg.1 hneg.2 _
      ((h₁ p hp).trans (le_max_left ..))).trans he
    inward := fun ν hν p hp => (hA hf hs (hC _ (by simp)) hpos.1 hpos.2 _
      ((h₂ ν hν p hp).trans (le_max_right ..))).trans he
  }⟩
  intro t ht x
  have hb := hF.path t ht x
  rw [← m.ideal_eq] at hb
  exact (dist_triangle ..).trans ((add_le_add
    (hb.trans ((min_le_left ..).trans (min_le_right ..))) (hx t ht x)).trans_eq (add_halves _))

/-- All possible outcomes after the second pulse, allowing errors at
the pause and in implementing that pulse. -/
structure Return (m : Mesh Q.K) (B : ℝ) where
  h : Scale
  ν : ℝ
  p : Q.Z
  F : Motion
  y : X
  z : X
  viscosity : ν ∈ Q.interval
  ball : ‖p‖ ≤ Q.R
  ticket : Q.Ticket m h F
  paused : ‖y - Q.paused m h ν p‖ ≤ B * h.tol
  rapid : ‖z - carry F 1 y‖ ≤ h.tol

/-- Second pullback amplifies the allowed pause error by at most O(h⁻⁹). -/
lemma amplification (m : Mesh Q.K) (B : ℝ)
    {f : Q.Return m B → X} (hf : Rate Return.h 10 f) :
    Rate Return.h 1 (fun i => carry i.F 1 (f i)) := by
  let h := fun i : Q.Return m B × R3 => i.1.h
  have hd : Rate h (-9) (fun i => i.1.F.D 1 i.2) := by
    have hj : Rate h (-9) (fun i => (m.ideal (h i)).D 1 i.2) :=
      m.ideal_deriv_rate (fun _ => abs_one.le) _
    have he : Rate h 0 (fun i => i.1.F.D 1 i.2 - (m.ideal (h i)).D 1 i.2) :=
      .bounded fun i => by rw [← dist_eq_norm]; exact i.1.ticket.close _
    exact ((he.mono (by decide)).add hj).congr fun _ => (sub_add_cancel ..).symm
  obtain ⟨C, _, hC⟩ := hd
  obtain ⟨A, _, hA⟩ := carry_bound
  let c (i : Q.Return m B) := A * (C * i.h.val ^ (-9 : ℤ))
  have ha : Rate Return.h (-9) c :=
    (Rate.const _ A).mul ((Rate.const _ C).mul (Rate.power _ _))
  exact ha.bil hf fun i =>
    (hA i.ticket.localized (t := 1) (fun x => hC (i, x)) _).trans
      (mul_le_mul_of_nonneg_right (le_abs_self (c i)) (norm_nonneg _))

lemma quality
    (m : Mesh Q.K) (B : ℝ) {ε} (hε : 0 < ε) :
    ∀ᶠ h in Scale.small, ∀ i : Q.Return m B, i.h = h →
      ‖i.z - Q.waypoint m i.p‖ ≤ ε := by
  let h := fun i : Q.Return m B => i.h
  let u := fun i : Q.Return m B => Q.paused m i.h i.ν i.p
  have ht : Rate h 10 (fun i => i.z - carry i.F 1 i.y) :=
    .mk (C := 1) fun i => by rw [one_mul]; exact i.rapid
  have hw : Rate h 10 (fun i => i.y - u i) :=
    .mk fun i => i.paused
  have hc : Rate h 10 (fun i => carry i.F 1 (u i) - carry (m.ideal i.h) 1 (u i)) :=
    .mk (C := 1) fun i => by rw [one_mul]; exact i.ticket.inward _ i.viscosity _ i.ball
  have hl := Q.loop_rate m h Return.viscosity Return.ball
  apply Rate.eventually _ hε
  refine ((((ht.mono (by decide)).add (Q.amplification m B hw)).add
    (hc.mono (by decide))).add hl).congr fun i => ?_
  simp only [map_sub, sub_add_sub_cancel, u, h]

end Request

/-! ### The closed experiment -/

/-- Compress into [0,η], pause until b, retrace in [b,b+η]. -/
def replay (F : Motion) (η b : ℝ) :=
  (F.slot 0 η).trans (F.reverse.slot b (b + η))

lemma Local.replay {F : Motion} (h : Local F) (η b) : Local (replay F η b) :=
  let ⟨_, hc, hs⟩ := h
  ⟨_, hc, (hs.slot _ _).trans (hs.reverse.slot _ _)⟩

namespace Request.Pulse
variable {Q : Request} {F : Motion} (h : Q.Pulse F)
  {η b : ℝ} (hp : 0 < η) (hb : η < b)
include h hp

lemma left {t} (ht : t ≤ b) :
    replay F η b t = F.slot 0 η t :=
  (h.toIsMove.reverse.slot (lt_add_of_pos_right _ hp)).left _ ht

lemma vel_left {t} (ht : t ≤ b) :
    (replay F η b).velocity t = (F.slot 0 η).velocity t :=
  (h.toIsMove.reverse.slot (lt_add_of_pos_right _ hp)).velocity_left _ ht

include hb

lemma vel_right {t} (ht : b ≤ t) :
    (replay F η b).velocity t = (F.reverse.slot 0 η).velocity (t - b) := by
  rw [replay, (h.toIsMove.slot hp).velocity_right _ (hb.le.trans ht)]
  funext x; simp [Motion.velocity_slot]

lemma right {t} (ht : b ≤ t) : replay F η b t = F (1 - (t - b) / η) := by
  funext x
  rw [replay, Motion.trans_apply, h.after hp (hb.le.trans ht)]
  simp [Motion.reverse_apply]

lemma finish {t} (ht : b + η ≤ t) : replay F η b t = id := by
  rw [h.right hp hb ((le_add_of_nonneg_right hp.le).trans ht)]
  exact h.start _ (sub_nonpos.mpr ((one_le_div hp).mpr ((le_sub_iff_add_le').mpr ht)))

lemma commanded : PotentialSynthesis.Commanded Q.S (replay F η b) 0 (b + η) :=
  ((h.toCommanded.slot hp).enlarge le_rfl hb.le).seq
    (h.toCommanded.reverse.slot (lt_add_of_pos_right _ hp))
    (hp.trans hb).le (le_add_of_nonneg_right hp.le)

lemma vel_finish {t} (ht : b + η ≤ t) : (replay F η b).velocity t = 0 :=
  (h.commanded hp hb).velocity_stop t ht

omit hb in
lemma vel_pause {t} (ht : t ∈ Icc η b) : (replay F η b).velocity t = 0 := by
  rw [h.vel_left hp ht.2]
  exact (h.toIsMove.slot hp).velocity_stop t ht.1

omit hb hp in
lemma small_all (t x) : dist (F t x) x ≤ Q.d / 2 := by
  rcases le_total t 0 with ht | ht
  · rw [h.start t ht, id_eq, dist_self]; exact (half_pos Q.dpos).le
  rcases le_total 1 t with hu | hu
  · rw [h.stop t hu]
    exact h.small 1 ⟨zero_le_one, le_rfl⟩ x
  exact h.small _ ⟨ht, hu⟩ x

lemma experiment {T} (hstop : b + η ≤ T / 2) (hT : b + η < T) :
    IsExperiment Q.S T Q.d (replay F η b) where
  start := by rw [h.left hp (hp.trans hb).le, h.before hp le_rfl]
  finish := h.finish hp hb hT.le
  smooth := Motion.smooth_velocity _
  allowed := (h.commanded hp hb).allowed
  at_rest := by
    obtain ⟨c, hc, hz⟩ := h.vanishes
    refine ⟨_, lt_min (mul_pos hc hp) (hp.trans hb), fun t ht => ?_⟩
    rw [h.vel_left hp (lt_min_iff.mp ht).2.le]
    have hu := (div_lt_iff₀ hp).mpr (lt_min_iff.mp ht).1
    funext x; simp [Motion.velocity_slot, hz _ (fun z => hu.not_ge z.1)]
  stopped _ ht := h.vel_finish hp hb (hstop.trans ht)
  small t x := by
    rcases le_total t b with ht | ht
    · rw [h.left hp ht, Motion.slot_apply]
      exact h.small_all _ _
    · rw [h.right hp hb ht]; exact h.small_all _ _
  retrace := by
    refine ⟨η, b, hp, hb, hT, ?_, ?_, fun t ht => h.finish hp hb ht.1⟩
    · intro t ht
      rw [h.left hp ht.2, h.left hp hb.le, h.after hp ht.1, h.after hp le_rfl]
    · intro t ht
      rw [h.right hp hb (le_add_of_nonneg_right ht.1),
          h.left hp ((sub_le_self _ ht.1).trans hb.le), Motion.slot_apply]
      simp [sub_div, hp.ne']

end Request.Pulse

/-! ### Assembly of the four stages -/

lemma drift_congr {F G : Motion} {s t} (he : F.velocity s = G.velocity t) :
    drift F s = drift G t := by
  funext x; simp [drift, SobolevSolution.extendDrift, he]

lemma drift_zero {F : Motion} {s} (he : F.velocity s = 0) : drift F s = 0 := by
  funext x; simp [drift, SobolevSolution.extendDrift, he]

namespace Request

/-- Can evolve through the dwell and stay within budget. -/
def PauseOK (Q : Request) (m : Mesh Q.K) (B : ℝ) (h : Scale) : Prop :=
  ∃ D, ∀ ν ∈ Q.interval, ∀ p, ‖p‖ ≤ Q.R →
    ∀ x : X, ‖x - Q.outbound m h p‖ ≤ h.tol + h.tol →
      Live ν 0 x h.dwell ∧
      ‖evolve ν 0 x h.dwell - Q.paused m h ν p‖ ≤ B * h.tol ∧
      ‖lift 4 (evolve ν 0 x h.dwell)‖ ≤ D

lemma pause
    (Q : Request) (m : Mesh Q.K) :
    ∃ B, ∀ᶠ h in Scale.small, Q.PauseOK m B h := by
  obtain ⟨A, hA⟩ := Q.outbound_bound m
  obtain ⟨t, ht, C, _, hd⟩ := dwell Q.pos (1 + 1 + A)
  refine ⟨C + 2, ?_⟩
  filter_upwards [Scale.dwell_small ht] with h hsmall
  obtain ⟨D, _, hw⟩ := hd _ ⟨h.dwell_pos, hsmall⟩
  refine ⟨D, fun ν hν p hp x hx => ?_⟩
  obtain ⟨hl, herr, hb⟩ := hw ν hν.1 x ((norm_le_norm_sub_add x _).trans
    (add_le_add (hx.trans (add_le_add h.tol_le h.tol_le)) (hA _ _ hp)))
  rw [h.dwell_pow] at herr
  refine ⟨hl, ?_, hb⟩
  rw [add_mul, two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add herr ?_)
  rw [paused, ← map_sub]
  exact (diffuse_norm (mul_pos (Q.positive hν) h.dwell_pos).le _).trans hx

variable {Q : Request} {m : Mesh Q.K} {T δ ε B : ℝ} {h : Scale} {F : Motion}

lemma run
    (ready : Q.Ready shape T δ m ε)
    (ticket : Q.Ticket m h F)
    (pauseOK : Q.PauseOK m B h)
    (quality : ∀ i : Q.Return m B, i.h = h → ‖i.z - Q.waypoint m i.p‖ ≤ ε)
    (time : h.dwell ≤ T / 4) :
    ∃ G, IsExperiment Q.S T Q.d G ∧ Q.Hits T δ G (Q.start m h) := by
  obtain ⟨A, ha⟩ := Q.start_bound m h 4
  obtain ⟨D, hd⟩ := pauseOK
  have loc := ticket.localized
  have left := rapid F loc (ticket.start _ le_rfl) Q.a Q.b A h.tol Q.pos h.tol_pos
  have right := rapid F.reverse loc.reverse (ticket.reverse.start _ le_rfl)
    Q.a Q.b D h.tol Q.pos h.tol_pos
  have hT : 0 < T := by linarith only [time, h.dwell_pos]
  obtain ⟨η, hη, hl, hr⟩ := ((eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (show 0 < T / 8 by positivity))).and (left.and right)).exists
  let b := η + h.dwell
  let G := replay F η b
  have wind : Wind (drift G) := (loc.replay η b).wind
  have pulse := ticket.toPulse
  have hp := hη.1
  have hb : η < b := lt_add_of_pos_right _ h.dwell_pos
  have short : b + η ≤ T / 2 := by unfold b; linarith only [time, hη.2]
  refine ⟨G, pulse.experiment hp hb short (short.trans_lt (half_lt_self hT)), ?_⟩
  intro ν hν p hp'
  have hn := Q.positive hν
  let f := Q.start m h p
  let u := evolve ν (drift G) f

  -- forward
  have hf : Solenoidal f := Q.start_sol ..
  obtain ⟨lx, hx⟩ := hl ν hν f hf (ha p hp')
  obtain ⟨lη, ex⟩ := lx.congr hn (loc.slot _ _).wind wind
    (fun _ ht => drift_congr (pulse.vel_left hp (ht.2.trans hb.le)))
  rw [← ex] at hx

  -- pause
  obtain ⟨ld, hy, bound⟩ := hd ν hν p hp' (u η)
    ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add hx (ticket.outward p hp')))
  obtain ⟨lb, ey⟩ := lη.follow hn wind Wind.zero ld (fun s hs =>
    drift_zero (pulse.vel_pause hp ⟨le_add_of_nonneg_right hs.1, add_le_add le_rfl hs.2⟩))
  change u b = evolve ν 0 (u η) _ at ey
  rw [← ey] at hy bound

  -- reverse
  change Live ν _ f b at lb
  obtain ⟨lr, hz⟩ := hr ν hν (u b) (lb.solenoidal hn wind hf) bound
  obtain ⟨lstop, ez⟩ := lb.follow hn wind (loc.reverse.slot _ _).wind lr (fun s hs =>
    drift_congr (by simpa using pulse.vel_right hp hb (le_add_of_nonneg_right hs.1)))
  have he : F.reverse.symm 1 = F 1 := Motion.symm_eq_of_eq ticket.reverse_one
  change u (b + η) = evolve ν _ (u b) _ at ez
  rw [← ez, carry_congr loc.reverse.symm loc he] at hz

  -- final wait
  exact ready.finish (Q.texture m) hν hp' wind short lstop
    (fun _ hs => drift_zero (pulse.vel_finish hp hb (le_add_of_nonneg_right hs.1)))
    (quality ⟨h, ν, p, F, u b, u (b + η), hν, hp', ticket, hy, hz⟩ rfl)

end Request

theorem assemble : ComplexPreparation := by
  intro Q δ hδ
  filter_upwards [Q.wait shape hδ, self_mem_nhdsWithin] with T ready hT
  change 0 < T at hT
  obtain ⟨m, hm, ε, hε, ready⟩ := ready
  obtain ⟨B, pause⟩ := Q.pause m
  have cheap := Scale.cheap (Q.cost m) Q.εpos
  have time := Scale.dwell_small (show 0 < T / 4 by positivity)
  obtain ⟨h, small, short, pauseOK, quality, F, ticket⟩ :=
    (cheap.and (time.and (pause.and ((Q.quality m B hε).and (Q.ticket m hm))))).exists
  obtain ⟨G, hG, hits⟩ := Request.run ready ticket pauseOK quality short
  rw [Q.start_eq] at hits
  exact ⟨G, hG, m.Index, inferInstance, _, _, h.val, Q.sources m hm, h.pos, small, hits⟩

public theorem _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.simultaneous_preparation
    :
    SimultaneousPreparation :=
  reduce assemble

end VorticityPreparation.ClosedMotion

end

end OAI.MathematicalPhysics.NavierStokes
