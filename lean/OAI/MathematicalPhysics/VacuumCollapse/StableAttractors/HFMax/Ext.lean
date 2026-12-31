module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.CoreDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Barrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Periodic extension from horizontal cones

Use past-reading CK extension, periodic spatial folding and smooth
hyperbolicity clip. Qualitative version for the retarded solver;
also a quantitative bounded version setting up the block core.
Internal to `Core` and `Lower`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Ext

set_option autoImplicit false

open Wave Torus Set
open scoped ContDiff
open scoped Accelerate FastAdditive

variable {ι : Type}

/-! ### Derivative bounds for the uniform version -/

section
open scoped Dominance
variable {E F Id : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E Id]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {f : ℋ (E → F)}

/-- Uniform ordinary derivative bounds globally. -/
@[expose] public def Global (n : ℕ) (f : ℋ (E → F)) : Prop :=
  ∀ x : ℋ E, ordinary.Sym n f x (fun _ => 1) 1

public lemma Global.of_cbd {M : ℝ} (h : Ev (CBd n f M)) : Global n f := by
  intro x
  exact (Gauge.Sym.of_cb h x).mono (by dominance)

lemma Global.cbd [Finite Id] (h : Global n f) : ∃ M : ℝ, Ev (CBd n f M) := by
  obtain ⟨c, ⟨M, hM⟩, hc⟩ := Gauge.cb_of_sym h
  exact ⟨M, by evt [hM, hc]; exact hc.mono ((le_abs_self _).trans (by simpa using hM))⟩

lemma Global.post {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ F] (h : Global n f) {g : F → G} (hg : ContDiff ℝ ∞ g) :
    Global n (g ∘ f) := by
  intro x
  apply (h x).smooth (S := univ)
  · intro y _
    exact (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  · obtain ⟨M, hM⟩ := (h x).val
    exact (Gauge.Safe.of_compact (isCompact_closedBall (0 : F) M)
      (by evt [hM]; simpa using hM)).univ

end

/-! ### Spatial folding -/

structure Wrap where
  g : X 3 → X 3
  cd : ContDiff ℝ ∞ g
  per : Per g
  eq (x) : ‖x‖ ≤ 1 → g x = x

lemma wrapping : Nonempty Wrap := by
  let b : ContDiffBump (0 : X 3) := ⟨1, 2, by norm_num, by norm_num⟩
  let f := fun x => b x • x
  have hc : HasCompactSupport f := b.hasCompactSupport.smul_right
  refine ⟨roll f, contDiff_roll hc (b.contDiff.smul contDiff_id), per_roll _, fun x hx => ?_⟩
  have hs : Function.support f ⊆ cube 3 := by
    intro y hy
    have : b y ≠ 0 := fun he => hy (by simp [f, he])
    have hy : y ∈ Metric.ball 0 b.rOut := b.support_eq ▸ (show y ∈ Function.support b from this)
    have : ‖y‖ < 2 := by simpa using hy
    exact mem_cube_of_lt (this.trans_le Real.two_le_pi)
  rw [roll_eqOn_cube hs (mem_cube_of_lt (hx.trans_lt (by linarith only [Real.two_le_pi])))]
  simp [f, b.one_of_mem_closedBall (show x ∈ Metric.closedBall 0 1 by simpa)]

namespace Wrap
open scoped Est
variable (p : Wrap) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def atX (x : X 4) : X 4 := X.cons (x 0) (p.g x.tail)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma period (f : X 4 → E) (t : ℝ) : Per (slice (f ∘ p.atX) t) := by
  intro x k
  simp [slice, atX, p.per x k]

lemma cd_comp {n : ℕ∞} {f : X 4 → E} (h : COn n f univ) :
    COn n (f ∘ p.atX) univ := by
  intro x _
  refine ContDiffAt.comp x (h _ trivial) ?_
  have hc : ContDiff ℝ n p.g := p.cd.of_le (WithTop.coe_le_coe.mpr le_top)
  unfold atX
  apply ContDiff.contDiffAt; fun_prop

open scoped EstAuto SymbolEst.Linear in
lemma global {n : ℕ} {f : ℋ (X 4 → E)} (h : Global n f) :
    Global n (f ∘ p.atX) := by
  intro x
  refine (h (p.atX x)).comp (x := x) (f := p.atX) ?_
  obtain ⟨M, hM⟩ := p.per.cBd (k := n)
    (p.cd.of_le (WithTop.coe_le_coe.mpr le_top))
  have hp : Global n p.g := .of_cbd (Ev.all hM)
  unfold atX
  est [hp x.tail]

lemma fixed {x : X 4} (hx : x ∈ Cyl.tube 1) : p.atX x = x := by
  have hx' : ‖x.tail‖ ≤ 1 := Aug.norm_slice (D := Cyl.tube 1) Subset.rfl (t := x 0) (by simpa)
  simp [atX, p.eq _ hx']

end Wrap

/-! ### Qualitative extension -/

section
variable {D : Set (X 4)} {I : Set ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma cones_through (hd : Domain D) (hl : IsLowerSet I) :
    ∃ δ, CKCones (through D I) {w | w 0 < 0} δ (δ/4) := by
  obtain ⟨δ, hδ, h⟩ := hd.cones
  exact ⟨_, (h.mono (min_le_left δ 1)).ck_lower (by positivity) (min_le_right ..) hl⟩

public lemma dense (hd : Domain D) (hl : IsLowerSet I) :
    through D I ⊆ closure (interior (through D I)) := by
  obtain ⟨_, h⟩ := cones_through hd hl
  rw [h.lipDomain.closure_interior]
  exact subset_closure

lemma ambient (hd : Domain D) (hc : IsClosed I) (hl : IsLowerSet I)
    {f : X 4 → E} {n : ℕ∞} (hf : COn n f (through D I)) :
    ∃ g, COn n g univ ∧ EqOn g f (through D I) ∧
      ∀ a, Quiet (through D I) f a → Quiet univ g a := by
  obtain ⟨δ, h⟩ := cones_through hd hl
  have hs : IsClosed (through D I) := Aug.closed_slab hd.closed hc
  refine ⟨ckExtend _ _ _ _ f, ?_, (h.ckExtend_eqOn f).mono subset_closure, ?_⟩
  · intro x _
    have hfin (k : ℕ) (hk : k ≤ n) := h.ckExtend_cAt (x := x)
      (fun hx => ((hf x (hs.closure_subset hx)).lower hk).ckAt _)
      (hf.continuousOn.mono fun _ hy => interior_subset hy.1)
    cases n with
    | coe n => exact hfin n le_rfl
    | top =>
      exact contDiffAt_infty.mpr fun k => by simpa [CAt] using hfin k le_top
  · intro a ha x _ hx
    by_cases hm : x ∈ closure (through D I)
    · exact (h.ckExtend_eqOn f hm).trans (ha _ (hs.closure_subset hm) hx)
    · refine (h.ckExtend_congr (g := 0) hm ?_).trans (by rw [h.ckExtend_zero]; rfl)
      rintro _ ⟨hy, -, t, ht, v, hv, rfl⟩
      refine ha _ (interior_subset hy) (le_trans ?_ hx)
      change v 0 < 0 at hv
      simp [mul_nonpos_of_nonneg_of_nonpos ht.1.le hv.le]

/-- Extending in such a way that `Quiet` (at any time) is preserved. -/
public lemma periodic (hd : Domain D) (hc : IsClosed I) (hl : IsLowerSet I)
    {f : X 4 → E} {n : ℕ∞} (hf : COn n f (through D I)) :
    ∃ u, COn n u univ ∧ (∀ t, Per (slice u t)) ∧ EqOn u f (through D I) ∧
      ∀ a, Quiet (through D I) f a → Quiet univ u a := by
  obtain ⟨g, hg, he, hq⟩ := ambient hd hc hl hf
  obtain ⟨p⟩ := wrapping
  refine ⟨_, p.cd_comp hg, p.period _, fun x hx => by simpa [p.fixed (hd.sub hx.1)] using he hx,
    fun a ha x _ hx => hq _ ha (p.atX x) trivial (by simpa [Wrap.atX])⟩

@[simp] public lemma through_univ : through D univ = D := by ext; simp [through]

/-- Extending smooth coefficients, maintaining hyperbolicity. -/
public lemma coeff [Fintype ι] (hd : Domain D) {A : LinearEq ι}
    (hm : COn ⊤ A D) (hg : ∀ x ∈ D, (A x).p.Good) :
    ∃ B : LinearEq ι, COn ⊤ B univ ∧ (∀ t, Per (slice B t)) ∧ EqOn B A D ∧
      (∀ x, (B x).p.Good) := by
  have h := ambient hd isClosed_univ isLowerSet_univ
    (show COn ⊤ A _ by simpa)
  rw [through_univ] at h
  obtain ⟨f, hf, he, -⟩ := h
  have hf' : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun _ => hf _ trivial
  obtain ⟨c, hc, good, ce⟩ := WP.exists_clip_on hd.closed hf'.fst
    (fun x hx => by rw [he hx]; exact hg x hx)
  obtain ⟨p⟩ := wrapping
  let B : LinearEq ι := fun x => (c x, (f x).2)
  have hb : COn ⊤ B univ := fun _ _ => (hc.prodMk hf'.snd).contDiffAt
  refine ⟨_, p.cd_comp hb, p.period _, fun x hx => ?_, fun x => good _⟩
  rw [Function.comp_apply, p.fixed (hd.sub hx), ← he hx]
  exact Prod.ext ((ce x hx).self_of_nhds (by rw [he hx]; exact (hg x hx).1)) rfl

end

/-! ### Uniform version -/

section

/-- Clip principal coefficients, fixing those with a given margin. -/
public lemma clip_bound (m : ℝ) :
    ∃ f : WP → WP, ContDiff ℝ ∞ f ∧ (∀ p, (f p).Good) ∧
      ∀ p : WP, p.Good → (∀ ξ, ‖ξ‖ ^ 2 ≤ m * p.quad ξ) → f p = p := by
  let B := max m 1
  let S : Set WP := {p | (∀ i j, p.c i j = p.c j i) ∧
    (∀ ξ, ‖ξ‖ ^ 2 ≤ B * p.quad ξ)}
  have hc : IsClosed S := by
    simp only [S, ofPred_and, ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_).inter
      (isClosed_iInter fun ξ => isClosed_le continuous_const ?_)
    · unfold WP.c; fun_prop
    · unfold WP.c; fun_prop
    · have h := WP.continuous_quad.comp (continuous_id.prodMk (continuous_const (y := ξ)))
      exact continuous_const.mul h
  have hg : ∀ p ∈ S, p.Good :=
    fun _ hp => ⟨hp.1, WP.quad_pos_of_bound (by positivity) hp.2⟩
  obtain ⟨f, hf, good, he⟩ := WP.exists_clip_on hc contDiff_id hg
  refine ⟨f, hf, good, fun p hp hq => (he p ?_).self_of_nhds hp.1⟩
  exact ⟨hp.1, fun ξ => (hq ξ).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (hp.quad_nonneg _))⟩

variable [Fintype ι]
  {D : ℋ (Set (X 4))} {I : ℋ (Set ℝ)} {A : ℋ (LinearEq ι)}
  {δ M : ℝ} (hδ : 0 < δ) (hc : Ev (Aug.HCones D δ))
  (hb : Ev (BareAt D I A M))
include hδ hc hb

lemma ambient_global :
    ∃ F : ℋ (LinearEq ι), Global 100 F ∧ Ev (EqOn F A (through D I)) := by
  let r := min δ 1
  let back : Set (X 4) := {w | w 0 < 0}
  have hs : Ev (CKCones (through D I) back r (r/4)) := by
    evt [hc, hb]
    exact (hc.mono (min_le_left ..)).ck_lower (by positivity)
      (min_le_right ..) hb.lower
  refine ⟨ckExtend (through D I) back r (r/4) A, Global.of_cbd
    (M := ckC 4 100 * ((r/4)⁻¹)^(100+4 : ℕ) * |M| * (r⁻¹)^100) ?_, ?_⟩
  · evt [hb, hs]
    have hc := Aug.closed_slab hb.domain.closed hb.closed
    refine hs.ckExtend_cb (B := |M|) (CKBd.of_cOn (abs_nonneg M) ?_ ?_)
    · intro x hx
      have hx' : x ∈ through D I := closure_minimal interior_subset hc hx
      simpa using hb.smooth x hx'
    · exact fun w hw x hx => (hb.bd x (interior_subset hx) w hw).trans (le_abs_self _)
  · evt [hs]; exact (hs.ckExtend_eqOn _).mono subset_closure

lemma periodic_global :
    ∃ (F : ℋ (LinearEq ι)) (S : Set WP), Global 100 F ∧ IsCompact S ∧
      (∀ p ∈ S, p.Good) ∧ Ev (EqOn F A (through D I) ∧
        (∀ t, Per (slice F t)) ∧ ∀ x, (F x).p ∈ S) := by
  obtain ⟨F, hF, he⟩ := ambient_global hδ hc hb
  obtain ⟨g, hg, good, hg'⟩ := clip_bound M
  obtain ⟨p⟩ := wrapping
  let post : Coeff ι → Coeff ι := fun a => (g a.p, a.2)
  have hd : ContDiff ℝ ∞ post := (hg.comp contDiff_fst).prodMk contDiff_snd
  obtain ⟨L, hL⟩ := hF.cbd
  refine ⟨(post ∘ F) ∘ p.atX, g '' Metric.closedBall 0 L,
    p.global (hF.post hd), (isCompact_closedBall ..).image hg.continuous,
    forall_mem_image.mpr (fun x _ => good x), ?_⟩
  evt [hb, he, hL]
  refine ⟨fun x hx => ?_, p.period _, fun x => mem_image_of_mem g ?_⟩
  · simp only [Function.comp_apply, p.fixed (hb.domain.sub hx.1), he hx]
    exact Prod.ext (hg' _ (hb.good _ hx) (hb.quad _ hx)) rfl
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_fst_le _).trans (hL.le _)

/-- Setting up the uniform estimate via extension. -/
public lemma ready :
    ∃ (c : Cover) (F : ℋ (LinearEq ι)), Ready c D I F ∧ Ev (EqOn F A (through D I)) := by
  obtain ⟨c, hv⟩ := Aug.exists_uniform_cover hδ hc (by evt [hb]; exact hb.domain.sub)
  obtain ⟨F, S, hF, hs, hg, h⟩ := periodic_global hδ hc hb
  obtain ⟨N, hN⟩ := hF.cbd
  obtain ⟨L, hL, hq⟩ := exists_quad_bound hs hg
  obtain ⟨C, hC, hlow⟩ := LinearEq.low_of_COn ι
  refine ⟨c, F, ⟨max (C * max L N) N, ?_⟩, (by evt [h]; exact h.1)⟩
  evt [h, hv, hc, hb, hN]
  obtain ⟨he, hper, hs⟩ := h
  have h100 : COn 100 F univ := fun x _ => by simpa using hN.cAt x
  refine ⟨hb.domain, hv, hc.outflow hδ (fun t _ => (hper t).comp Coeff.p) ?_,
    ?_, h100, fun x w hw => (hN.bound _ hw x).trans (le_max_right ..)⟩
  · intro x hx ht
    have : F.wp x = (A x).p := congrArg Coeff.p (he ⟨hb.domain.closed.frontier_subset hx, ht⟩)
    rw [this]; exact hb.barrier x hx ht
  · refine (hlow (hL.trans (le_max_left ..)) (by simpa using h100.lower (l := 5) (by decide))
      (fun t _ => hper t) (fun x _ => hg _ (hs x)) ?_ ?_).mono (le_max_left ..)
    · exact fun x _ ξ => (hq _ (hs x) ξ).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) ((hg _ (hs x)).quad_nonneg _))
    · exact fun x _ w hw => (hN.bound _ (hw.trans (by decide)) x).trans (le_max_right ..)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Ext
