module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
public import OAI.Analysis.Fourier.RectangularTorus.Periodize
public import OAI.Analysis.VectorCalculus.Complex
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.Plate
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Contract
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke

/-! # The quadratic pressure calculation

## Label velocity formula for a compact parametrix

If a field w pushes forward to curl B and U is a potential,
then near the center

`F^* biotSavart (push (periodize w)) = F^* biotSavart (curl (B + ΔU)) + F^* curl curl U`

with `biotSavart` localized chamber Biot–Savart, provided both field
and potential are supported near the physical center.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Quad
open scoped FastVector

/-! ### Casts -/

lemma asC_curl (u) : curl (asC u) = asC (curl u) :=
  funext (curl_ofRealVec ℂ u)

lemma asC_lap (u) : coordLaplacian (asC u) = asC (coordLaplacian u) := by
  funext x
  change coordLaplacian (fun y => ofRealVec ℂ (u y)) x = ofRealVec ℂ (coordLaplacian u x)
  simp only [coordLaplacian, funext (partialDeriv_ofRealVec ℂ _ _), map_sum]

lemma asC_pull (φ u) :
    pullVec φ (asC u) = asC (pullVec φ u) := by
  funext x
  simp only [asC_apply, pullVec, ofRealMat_ofRealVec, ofRealMat_real]

lemma asC_zero_at {u x} (h : u x = 0) : asC u x = 0 := by simp [asC_apply, h]

/-! ### The formula -/

section

variable {L : ℝ} {w : R3 → C3} {F : Motion} {t : ℝ}

variable [KernelTheory]

private lemma no_copy (hL : 0 < L) (hp : F.Per L)
    (hs : ∀ y, w y ≠ 0 → ‖F t y‖ ≤ L / 10) {x} (hx : ‖x‖ ≤ L / 10) :
    biotSavart L (pullVec (F.symm t) (periodize L w)) x =
      biotSavart L (pullVec (F.symm t) w) x := by
  have hw : Function.support (w ∘ F.symm t) ⊆ Metric.closedBall 0 (L / 10) :=
    fun y hy => by simpa using hs (F.symm t y) hy
  refine biotSavart_congr hL fun y hy => ?_
  have hn := norm_le_norm_sub_add y x
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have he := periodize_of_norm hL hw (x := y) (by linarith)
  simp only [periodize, Function.comp_apply, hp.symm.perShift] at he
  rw [pullVec, pullVec, periodize, he]

variable {u B : R3 → C3}

private lemma kernel_identity (hL : 0 < L) (hu : ContDiff ℝ ∞ u)
    (hs : ∀ y, u y ≠ 0 → ‖y‖ ≤ L / 10) {x} (hx : ‖x‖ ≤ L / 10) :
    biotSavart L (curl (coordLaplacian u)) x = -curl (curl u) x := by
  have hl : ContDiff ℝ 1 (coordLaplacian u) := contDiff_coordLaplacian hu (by decide)
  have he : newtonianPotential L (coordLaplacian u) =ᶠ[𝓝 x] -u := by
    rw [newtonianPotential_coordLaplacian (hu.of_le (by decide)) (.inl hL)]
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by linarith : ‖x‖ < L / 8))] with y hy
    have hz : newtonErrorOp L u y = 0 := collar_zero hy fun z hz _ => by
      by_contra hn; linarith [hs z hn]
    simp [hz]
  have hc : curl (newtonianPotential L (coordLaplacian u)) =ᶠ[𝓝 x] curl (-u) :=
    he.eventuallyEq_nhds.mono fun _ => curl_op.congr
  rw [biotSavart_curl hl (.inl hL), ← curl_newtonianPotential hl.continuous (.inl hL),
    curl_op.congr hc, curl_op.neg_pi, curl_op.neg_pi, Pi.neg_apply]

/-- Velocity induced on labels by a vorticity in labels. -/
def induced (L : ℝ) (F : Motion) (t : ℝ) (w : R3 → C3) :=
  pullVec (F t) (biotSavart L (pullVec (F.symm t) w))

/-- Velocity in labels corresponding to an impulse in chamber physical coordinates. -/
def projected (L : ℝ) (F : Motion) (t : ℝ) (B : R3 → C3) :=
  pullVec (F t) (biotSavart L (curl B))

lemma label_formula (hL : 0 < L) (hp : F.Per L)
    (hw : ∀ y, w y ≠ 0 → ‖F t y‖ ≤ L / 10)
    (hb : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u)
    (hs : ∀ y, u y ≠ 0 → ‖y‖ ≤ L / 10)
    (he : curl B = pullVec (F.symm t) w) {x} (hx : ‖F t x‖ ≤ L / 10) :
    induced L F t (periodize L w) x = projected L F t (B + coordLaplacian u) x +
      pullVec (F t) (curl (curl u)) x := by
  have hl : ContDiff ℝ ∞ (coordLaplacian u) := contDiff_coordLaplacian hu (by decide)
  rw [induced, projected, F.pullVec_apply, F.pullVec_apply, F.pullVec_apply,
    no_copy hL hp hw hx, ← he, ← map_add, biotSavart_curl_add hb hl (.inl hL),
    Pi.add_apply, kernel_identity hL hu hs hx, neg_add_cancel_right]

/-! ### Superposition -/

variable {ι : Type} {s : Finset ι} {g : ι → R3 → C3}

private lemma biot_sum (hL : 0 < L) (hg : ∀ i ∈ s, Continuous (g i)) :
    biotSavart L (∑ i ∈ s, g i) = ∑ i ∈ s, biotSavart L (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [biotSavart_zero]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Continuous (g j) := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, biotSavart_add (hg i (by simp)) _ (.inl hL),
      ih hs]
    simpa only [← Finset.sum_apply] using continuous_finsetSum s hs

lemma induced_sum (hL : 0 < L) (F t) (hg : ∀ i ∈ s, ContDiff ℝ ∞ (g i)) :
    induced L F t (∑ i ∈ s, g i) = ∑ i ∈ s, induced L F t (g i) := by
  unfold induced
  rw [pullVec_sum, biot_sum hL (fun i hi =>
    (F.symm.contDiff_pullVec t (hg i hi)).continuous), pullVec_sum]

lemma projected_sum (hL : 0 < L) (F t) (hg : ∀ i ∈ s, ContDiff ℝ ∞ (g i)) :
    projected L F t (∑ i ∈ s, g i) = ∑ i ∈ s, projected L F t (g i) := by
  have he : curl (∑ i ∈ s, g i) = ∑ i ∈ s, curl (g i) := by
    funext x
    simpa only [← Finset.sum_apply] using curl_op.sum
      (fun i hi => (hg i hi).differentiable (by simp) x)
  unfold projected
  rw [he, biot_sum hL (fun i hi =>
    (contDiff_curl (hg i hi) (k := ∞) (by simp)).continuous), pullVec_sum]

omit [KernelTheory]

lemma induced_smul (L F t) (z : ℂ) (u) :
    induced L F t (z • u) = z • induced L F t u := by
  rw [induced, pullVec_smul, biotSavart_smul, pullVec_smul, induced]

lemma projected_smul (L F t) (z : ℂ) (u) :
    projected L F t (z • u) = z • projected L F t u := by
  rw [projected, curl_op.const_smul_pi, biotSavart_smul, pullVec_smul, projected]

end

/-! ## Instantaneous prediction

At a single instant replace the velocity predicted from the
sources by the beam of (at most) the designated source near a
receptor, to high accuracy. See `Instant.predict`.

We use the parametrix and the pressure estimate from activation.
In particular, rather than bounding accumulation of far errors
from individual sources in the projected field, we project the
**single** error field, still with disjoint supports.
-/

open Metric Lens Quadratic
open scoped Classical StrokePay PocketPay

def zone (R : ℝ) : Set R3 := closedBall 0 R

structure Instant (p : Cell) (R : ℝ) (q : Depth) (F : Motion) (t : ℝ) : Prop
    extends Photo p R q F t where
  room : R ≤ p.L / 10
  guard : ∀ x ∈ zone R, ‖F t x‖ ≤ p.L / 10
  per : F.Per p.L
  view : ∃ P ∈ Icc 1 (p.E ^ strokeTiny),
    q.View p .quad P (zone R) F t (sidePer p.L)

/-- Source label curl, including its vorticity unit. -/
def source (p : Cell) (W : R3 → R3) (c : R3) : VF :=
  p.unit • p.pack c (asC W)

variable {p : Cell} {R : ℝ} {q : Depth} {F : Motion} {t : ℝ} {W I : R3 → R3}

lemma here_jet [Cash p] {k σ c x v A}
    (h : JetBoundAt k σ p.h v (cell p c x) A) :
    JetBoundAt k σ 1 (here p c v) x (‖p.h⁻¹‖ * A) := by
  rw [← mul_one p.h] at h
  exact (cell_jet h).const_smul _

section Geometry
variable [Cash p] {c x : R3}

lemma Site.central (hc : Site R c) (hr : 1 ≤ R) (hx : ‖x‖ ≤ p.E ^ 100) :
    cell p c x ∈ zone R :=
  mem_closedBall_zero_iff.mpr ((hc.buffer hr hx).trans (by pay))

lemma Site.patch_subset (hc : Site R c) (hr : 1 ≤ R) :
    patch p c ⊆ zone R := by
  intro y hy
  rw [← cell_uncell (p := p) c y]
  exact hc.central hr (by pay [hy.1])

private lemma Apart.disjoint {s} (h : Apart p c s) :
    Disjoint (patch p c) (patch p s) := by
  refine disjoint_left.mpr ?_
  intro y h₁ h₂
  have he : c - s = p.h • (uncell p s y - uncell p c y) := by
    rw [uncell, uncell, ← smul_sub, smul_inv_smul₀ (by pay)]
    abel
  rcases h with h | h
  · rw [dist_eq_norm, he] at h
    exact absurd h (not_le.mpr (by pay [h₁.1, h₂.1]))
  · rw [← PiLp.sub_apply, he, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h
    exact absurd h (not_le.mpr (by pay [h₁.2, h₂.2]))

private lemma spot (hx : ‖x‖ ≤ rim p) : cell p c x ∈ patch p c := by
  rw [patch, mem_preimage, uncell_cell]
  exact band_inner (mem_closedBall_zero_iff.mpr hx)

end Geometry
namespace Instant
variable [Cash p] (h : Instant p R q F t)

section Single
variable {c : R3}

private def wick (p : Cell) (W : R3 → R3) (c : R3) :=
  p.unit • (W ∘ uncell p c)

omit [Cash p] in
private lemma source_eq :
    source p W c = periodize p.L (asC (wick p W c)) := by
  have he : asC (wick p W c) = p.unit • (asC W ∘ uncell p c) :=
    funext fun x => map_smul (ofRealVec ℂ) p.unit (W (uncell p c x))
  rw [he, periodize_smul]
  rfl

include h

private lemma source_support (hW : Shape p.N W) (hc : Site R c) :
    Function.support (asC (wick p W c)) ⊆ zone R := by
  intro x hx
  have hm : uncell p c x ∈ Function.support W :=
    fun he => hx (asC_zero_at (by simp [wick, he]))
  rw [← cell_uncell (p := p) c x]
  exact hc.central h.range.1
    ((mem_closedBall_zero_iff.mp (hW.support (subset_tsupport _ hm))).trans (by pay))

private lemma smooth_source (hW : Shape p.N W) (hc : Site R c) :
    ContDiff ℝ ∞ (source p W c) := by
  rw [source_eq]
  exact contDiff_periodize (by pay) (by pay [h.room]) (h.source_support hW hc)
    (asC_smooth ((hW.smooth.comp (smooth_uncell p c)).const_smul p.unit))

private lemma identity [KernelTheory]
    (hc : Site R c) (hI : Drum p I) (hW : Shape p.N W) (hw : curl I = W)
    {x} (hx : x ∈ zone R) :
    induced p.L F t (source p W c) x =
      projected p.L F t (asC (residual p c q F t I)) x +
      asC (approximate p c q F t I) x := by
  rw [source_eq, residual, approximate, map_add, ← asC_lap, ← asC_pull, ← asC_curl,
    ← asC_curl]
  refine label_formula (by pay) h.per
    (fun y hy => h.guard y (h.source_support hW hc hy))
    (asC_smooth (smooth_parcel _ _ _ _ hI.smooth))
    (asC_smooth (h.toPhoto.smooth_potential hI c)) ?_ ?_ (h.guard x hx)
  · intro y hy
    have hy' := h.toPhoto.potential_supp hI hc (subset_tsupport _ (fun he => hy (asC_zero_at he)))
    rw [mem_preimage] at hy'
    simpa using h.guard _ (hc.patch_subset h.range.1 hy')
  · rw [asC_curl, curl_parcel _ _ _ hI.smooth, hw, asC_pull]
    rfl

end Single

variable {ι : Type}

private lemma jet_sum {k σ r A} {f : ι → VF} {s : Finset ι} {S : ι → Set R3}
    (hn : 0 ≤ A) (hj : ∀ i ∈ s, JetBoundOn k σ r (f i) univ A)
    (hs : ∀ i ∈ s, tsupport (f i) ⊆ S i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j)) :
    JetBoundOn k σ r (fun y => ∑ i ∈ s, f i y) univ A := by
  intro x _
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ (s : Set ι), x ∉ S i → f i y = 0 := by
    refine (eventually_all_finite s.finite_toSet).mpr fun i hi => ?_
    by_cases hx : x ∈ S i
    · simp [hx]
    have hh : x ∉ tsupport (f i) := fun hm => hx (hs i hi hm)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hh] with y hy
    exact fun _ => hy
  by_cases h : ∃ i ∈ s, x ∈ S i
  · obtain ⟨i, hi, hx⟩ := h
    refine (hj i hi x trivial).congr ?_
    filter_upwards [he] with y hy
    exact Finset.sum_eq_single_of_mem i hi fun j hj hne =>
      hy j hj (fun hjx => disjoint_left.mp (hd j hj i hi hne) hjx hx)
  · refine (JetBoundAt.zero.weaken hn).congr ?_
    filter_upwards [he] with y hy
    exact Finset.sum_eq_zero fun i hi => hy i hi (fun hx => h ⟨i, hi, hx⟩)

variable {P : ℝ} {c : ι → R3} {z : ι → ℂ} {s : Finset ι} {src : ι → Option ι}
variable (hp : Pitch p.N P) (hc : ∀ i, Site R (c i))
    (hz : ∀ i, ‖z i‖ ≤ p.E ^ (0.01 : ℝ))
    (plan : Plan p P c s src) (hI : Drum p I) (hW : Shape p.N W) (hw : curl I = W)
include h hc hz plan hI

private lemma error [KernelTheory] (hl : Stroke.LerayEstimate p)
    (i) {x} (hx : cell p (c i) x ∈ zone R) :
    JetBoundAt 1 1 1 (here p (c i) (∑ j ∈ s,
      z j • projected p.L F t (asC (residual p (c j) q F t I))))
      x (p.E ^ (-7 : ℝ)) := by
  let B j := z j • asC (residual p (c j) q F t I)
  let U := ∑ j ∈ s, B j
  have hd (j) : ContDiff ℝ ∞ (B j) :=
    (asC_smooth (h.toPhoto.smooth_residual hI _)).const_smul (z j)
  have hs (j y) (hy : y ∉ patch p (c j)) : B j (F t y) = 0 := by
    simp [B, asC_zero_at (h.toPhoto.residual_supp hI (hc j) y hy)]
  have du : ContDiff ℝ ∞ U := by
    simpa only [← Finset.sum_apply] using ContDiff.sum (s := s) (f := B) fun j _ => hd j
  have su y (hne : U (F t y) ≠ 0) : ∃ k, y + perShift p.L k ∈ zone R := by
    use 0
    simp only [perShift_zero, add_zero]
    by_contra hy
    apply hne
    simp only [U, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ =>
      hs j y (fun hm => hy ((hc j).patch_subset h.range.1 hm))
  have ju : JetBoundOn 2 1 (p.h * p.E ^ (-0.3 : ℝ)) (U ∘ F t) univ
      (short p q * p.E ^ (-8 : ℝ)) := by
    simp only [U, Function.comp_def, Finset.sum_apply]
    refine jet_sum (S := fun j => patch p (c j)) (f := fun j => B j ∘ F t)
      (by pay [h.toPhoto.pos]) ?_ ?_
      (fun i hi j hj ne => (plan.separate i hi j hj ne).disjoint)
    · intro j _ x _
      exact ((asC_jet (h.toPhoto.residual_size hI (hc j) x trivial)).const_smul (z j)).weaken
        (by pay [h.toPhoto.pos, hz j])
    · exact fun j _ => closure_minimal (fun x hx => by_contra (fun ho => hx (hs j x ho)))
        (closed_patch ..)
  obtain ⟨_, hP, hv⟩ := h.view
  have js : ContDiff ℝ ∞ (projected p.L F t U) :=
    F.contDiff_pullVec t (contDiff_biotSavart (contDiff_curl du (by simp)) (.inl (by pay [])))
  have jb := here_jet ⟨(js.of_le (by simp)).contDiffAt, hl q hP hv du su ju _ hx⟩
  simp only [← projected_smul]
  change JetBoundAt _ _ _ (here p (c i) (∑ j ∈ s, projected p.L F t (B j))) _ _
  rw [← projected_sum (by pay []) F t (fun j _ => hd j)]
  exact jb.weaken (by pay [h.toPhoto.pos])

include hp hW hw

private lemma focus {i x} (hi : i ∉ s) (hx : ‖x‖ ≤ spanN p.N) :
    JetBoundAt 1 1 1 (here p (c i) (∑ j ∈ s, z j • asC (approximate p (c j) q F t I)) -
      (src i).elim 0 z • asC (beam p P W (c i) F t)) x (p.E ^ (-40 : ℝ)) := by
  let f j := z j • asC (approximate p (c j) q F t I)
  let b := beam p P W (c i) F t
  have hz' : ∀ᶠ y in 𝓝 x, ∀ j ∈ s, src i ≠ some j → f j (cell p (c i) y) = 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by pay : ‖x‖ < rim p))] with y hy j hj ne
    have hd := (plan.isolate i hi j hj ne).disjoint
    simp [f, asC_zero_at (h.toPhoto.approximate_supp hI (hc j) _
      (Set.disjoint_left.mp hd (spot hy.le)))]
  change JetBoundAt _ _ _ (here p (c i) (∑ j ∈ s, f j) - _ • asC b) _ _
  cases hs : src i with
  | none =>
    refine (JetBoundAt.zero.weaken (by pay [])).congr ?_
    filter_upwards [hz'] with y hy
    rw [Pi.sub_apply, here, Finset.sum_apply,
      Finset.sum_eq_zero (fun j hj => hy j hj (by simp [hs]))]
    simp
  | some j =>
    obtain ⟨hj, he⟩ := plan.source i hi j hs
    have jf := (asC_jet (h.toPhoto.approximate_focus hI hp (hc j) hW hw he hx)).const_smul (z j)
    refine (jf.weaken (by pay [hz j])).congr ?_
    filter_upwards [hz'] with y hy
    rw [Pi.sub_apply, here, Finset.sum_apply, Finset.sum_eq_single_of_mem j hj
      (fun k hk ne => hy k hk (by simpa [hs] using ne.symm))]
    simp only [f, b, Pi.smul_apply, asC_apply, map_sub, map_smul, Option.elim, smul_sub,
      smul_comm p.h⁻¹ (z j)]

/-- Velocity induced by all sources, in the receptor's cell coordinates:
just the beam of its source (times signal), through one derivative,
to required precision. Also covers zero in the no-source case.

Here `z` refers to the signals: our induced vorticity input in each cell
is W times signal times unit. -/
lemma predict [KernelTheory] (hl : Stroke.LerayEstimate p)
    {i x} (hi : i ∉ s) (hx : ‖x‖ ≤ spanN p.N) :
    JetBoundAt 1 1 1 (here p (c i) (induced p.L F t (∑ j ∈ s, z j • source p W (c j))) -
      (src i).elim 0 z • asC (beam p P W (c i) F t)) x (p.E ^ (-6 : ℝ)) := by
  -- Combine projection error and model error; rewrite to see the
  -- induced velocity by superposition and `identity`.
  have hb := (h.error hc hz plan hI hl i ((hc i).central h.range.1
    (by pay [hx]))).add (h.focus hp hc hz plan hI hW hw hi hx)
  rw [induced_sum (by pay []) F t (g := fun j => z j • source p W (c j)) (fun j _ =>
    (h.smooth_source hW (hc j)).const_smul (z j))]
  refine (hb.weaken (by pay [])).congr ?_
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (by pay : ‖x‖ < p.E ^ 100))] with y hy
  have hm := (hc i).central h.range.1 hy.le
  simp only [induced_smul, Pi.sub_apply, here, Finset.sum_apply, Pi.smul_apply,
    fun j => h.identity (hc j) hI hW hw hm, smul_add, Finset.sum_add_distrib,
    add_sub_assoc]

end Instant
end VorticityPreparation.LocalizedVorticity.Quad

end

end OAI.MathematicalPhysics.NavierStokes
