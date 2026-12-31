module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.RetAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubePath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Proof of the retarded transport lemma

The fixed-parameter estimates use variation of constants and Gronwall.
For smoothness in parameters we work with finite differences on cubes,
applying the fixed-parameter estimate repeatedly in the resulting triangular
system.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge

set_option autoImplicit false

noncomputable section
section
open scoped Extensions.Matrix
open Ultra Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix
open MeasureTheory

-- Avoid opening Micro.Box

open Micro (ampAlong ampAlong_self ampAlong_hasDerivWithinAt ampAlong_cocycle
  cmatVecL cmatMulL)

namespace Ret
open Micro.Extensions
open scoped Ultra.Grow

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section

variable {I : Set ℝ} {R R' : ℝ → Matrix ι ι ℝ} {s t : ℝ} {f f' : ℝ → ι → ℝ}

lemma amp_translate (hI : IsPreconnected I) (d : ℝ)
    (hc : ContinuousOn R ((· + d) '' I))
    (hR : EqOn R' (fun s => R (s + d)) I) (hs : s ∈ I) (ht : t ∈ I) :
    ampAlong R' s t = ampAlong R (s+d) (t+d) := by
  have cp : ContinuousOn (· + d) I := continuousOn_id.add continuousOn_const
  have mp := mapsTo_image (· + d) I
  refine Micro.ampAlong_eq hI ((hc.comp cp mp).congr hR)
    (g := fun u => ampAlong R (s+d) (u+d)) ?_ hs (ampAlong_self ..) ht
  intro u hu
  rw [hR hu]
  have hd := ampAlong_hasDerivWithinAt (hI.image _ cp) hc (mp hs) (mp hu)
  simpa only [one_smul] using! hd.scomp u ((hasDerivWithinAt_id u I).add_const d) mp

lemma translate (t d : ℝ)
    (hc : ContinuousOn R (Iic (t + d)))
    (hR : EqOn R' (fun s => R (s + d)) (Iic t))
    (hf : EqOn f' (fun s => f (s + d)) (Iic t)) :
    ret R' f' t = ret R f (t + d) := by
  have em : MeasurableEmbedding (· + d) := (Homeomorph.addRight d).measurableEmbedding
  have e : (· + d) ⁻¹' Iic (t+d) = Iic t :=
    Set.ext fun _ => add_le_add_iff_right d
  have cp : ContinuousOn R ((· + d) '' Iic t) :=
    hc.mono (image_subset_iff.mpr (le_of_eq e.symm))
  rw [ret, ret, ← (measurePreserving_add_right volume d).setIntegral_preimage_emb em _ (Iic (t+d)),
     e]
  refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
  rw [amp_translate isPreconnected_Iic d cp hR hy self_mem_Iic, hf hy]

lemma ftc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g g' : ℝ → E} (hI : IsPreconnected I)
    (hd : ∀ x ∈ I, HasDerivWithinAt g (g' x) I x)
    (hc : ContinuousOn g' I) (hs : s ∈ I) (ht : t ∈ I) :
    ∫ x in s..t, g' x = g t - g s := by
  have sub := hI.ordConnected.uIcc_subset hs ht
  have h : ContinuousOn g I := fun x hx => (hd x hx).continuousWithinAt
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (h.mono sub) ?_ (hc.mono sub).intervalIntegrable
  intro x hx
  have hn : I ∈ 𝓝 x := mem_of_superset (Icc_mem_nhds hx.1 hx.2) sub
  exact ((hd x (mem_of_mem_nhds hn)).hasDerivAt hn).hasDerivWithinAt

lemma backward (hI : IsPreconnected I) (hc : ContinuousOn R I)
    (hs : s ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (fun x => ampAlong R x t) (-(ampAlong R s t * R s)) I s := by
  -- Solve on the right and multiply by the forward propagator.
  let L := cmatMulL (ι := ι) (κ := ι) (ν := ι) (𝕜 := ℝ)
  obtain ⟨p, hp, hd⟩ := exists_homogeneous_ode hI
    ((-L.flip).continuous.comp_continuousOn hc) ht 1
  change ∀ x ∈ I, HasDerivWithinAt p (-(p x * R x)) I x at hd
  have he : EqOn (fun x => ampAlong R x t) p I := by
    intro x hx
    have hz := ftc (g := fun y => p y * ampAlong R x y) (g' := fun _ => 0)
      hI (fun y hy => by
        simpa only [neg_mul, mul_assoc, neg_add_cancel] using!
          (hd y hy).cmat_mul (ampAlong_hasDerivWithinAt hI hc hx hy))
      continuousOn_const hx ht
    rwa [ampAlong_self, hp, one_mul, mul_one, intervalIntegral.integral_zero,
      eq_comm, sub_eq_zero] at hz
  rw [show ampAlong R s t = p s from he hs]
  exact (hd s hs).congr he (he hs)

lemma back_cont (hI : IsPreconnected I) (hc : ContinuousOn R I) (ht : t ∈ I) :
    ContinuousOn (fun s => ampAlong R s t) I :=
  fun _ hs => (backward hI hc hs ht).continuousWithinAt

lemma kernel_cont (hI : IsPreconnected I) (hc : ContinuousOn R I)
    (hf : ContinuousOn f I) (ht : t ∈ I) :
    ContinuousOn (fun s => ampAlong R s t *ᵥ f s) I :=
  (cmatVecL.continuous.comp_continuousOn (back_cont hI hc ht)).clm_apply hf

-- Compare with a solution with prescribed value at one time.

lemma equation (hp : IsLowerSet I) (hc : ContinuousOn R I) (hf : ContinuousOn f I)
    (hi : ∀ t ∈ I, IntegrableOn (fun s => ampAlong R s t *ᵥ f s) (Iic t)) :
    RetEq I R f (ret R f) := by
  have hI := hp.ordConnected.isPreconnected
  intro s hs
  obtain ⟨u, he, hd⟩ := exists_linear_ode hI
    (cmatVecL.continuous.comp_continuousOn hc) hf hs (ret R f s)
  change RetEq I R f u at hd
  rw [← he]
  refine (hd s hs).congr ?_ he.symm
  intro t ht
  have hz := ftc (g := fun y => ampAlong R y t *ᵥ u y) hI
    (fun y hy => by
      simpa only [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          neg_add_cancel_left] using! (backward hI hc hy ht).cmat_vec (hd y hy))
    (kernel_cont hI hc hf ht) hs ht
  let L := cmatVecL (ampAlong R s t)
  have eq : EqOn (fun y => L (ampAlong R y s *ᵥ f y))
      (fun y => ampAlong R y t *ᵥ f y) (Iic s) := by
    intro y hy
    change ampAlong R s t *ᵥ _ = _
    rw [Matrix.mulVec_mulVec, ampAlong_cocycle hI hc (hp hy hs) hs ht]
  have hj := IntegrableOn.congr_fun (L.integrable_comp (hi s hs)) eq measurableSet_Iic
  rw [← intervalIntegral.integral_Iic_sub_Iic hj (hi t ht),
    ← setIntegral_congr_fun measurableSet_Iic eq, L.integral_comp_comm (hi s hs),
    ampAlong_self, Matrix.one_mulVec, he] at hz
  exact sub_left_inj.mp hz

lemma integrable (hp : IsLowerSet I) (hc : ContinuousOn R I) (hf : ContinuousOn f I)
    (ht : t ∈ I) {A δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s ≤ t, ‖ampAlong R s t *ᵥ f s‖ ≤ Real.exp (-δ * (t-s)) * A) :
    IntegrableOn (fun s => ampAlong R s t *ᵥ f s) (Iic t) ∧ ‖ret R f t‖ ≤ A / δ := by
  have hi := (integrableOn_exp_mul_Iic hδ t).const_mul (Real.exp (-(δ*t)) * A)
  have ha : ∀ᵐ s ∂volume.restrict (Iic t),
      ‖ampAlong R s t *ᵥ f s‖ ≤ Real.exp (-(δ*t)) * A * Real.exp (δ*s) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    rw [mul_right_comm, ← Real.exp_add, show -(δ*t)+δ*s = -δ*(t-s) by ring]
    exact h s hs
  constructor
  · exact hi.mono' (((kernel_cont hp.ordConnected.isPreconnected hc hf ht).mono
      (show Iic t ⊆ I from fun _ hs => hp hs ht)).aestronglyMeasurable measurableSet_Iic) ha
  · have hb := norm_integral_le_of_norm_le hi ha
    rwa [integral_const_mul, integral_exp_mul_Iic hδ, ← mul_div_assoc,
      mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hb

end

variable {B : Budget} {I : Hy (Set ℝ)} {a : Hy (ℝ → ℝ)}

section

variable {R : Hy (ℝ → Matrix ι ι ℝ)} {f u v : Hy (ℝ → ι → ℝ)}

lemma bound (h : Retarded B I a R) (hc : Ev (ContinuousOn f I)) (hf : RetBound B I a f) :
    Ev (∀ t ∈ I, IntegrableOn (fun s => ampAlong R s t *ᵥ f s) (Iic t)) ∧
      RetBound B I a (ret R f) := by
  obtain ⟨δ, hδ, hd⟩ := h.decay
  obtain ⟨C, hb, _, hC⟩ := B.uniform
    (fun p : ℝ × ℝ => p.2 ∈ I ∧ p.1 ≤ p.2)
    (fun p => ‖ampAlong R p.1 p.2 *ᵥ f p.1‖)
    (fun p => Real.exp (-δ * (p.2-p.1)) * a p.2)
    (by
      intro p hp
      obtain ⟨ht, hs⟩ := ev_and.mp hp
      have hs' : Ev (p.1 ∈ I) := by
        filter_upwards [h.past,ht,hs] with _ hp ht hs using hp hs ht
      change ‖cmatVecL (ampAlong R p.1 p.2) (f p.1)‖ ≲[B] _
      vgrow [hf p.1 hs', hd p.1 p.2 ht hs])
  have hi : Ev (∀ t ∈ I,
      IntegrableOn (fun s => ampAlong R s t *ᵥ f s) (Iic t) ∧
        ‖ret R f t‖ ≤ (C * a t)/δ) := by
    filter_upwards [h.past, h.cont, hc, h.pos, hC] with _ hp hr hc hpos hk
    intro t ht
    apply integrable hp hr hc ht hδ
    intro s hs
    replace hk := hk (s,t) ⟨ht,hs⟩
    dsimp only at hk
    rw [abs_of_pos (mul_pos (Real.exp_pos _) (hpos _ ht)), mul_left_comm] at hk
    exact (le_abs_self _).trans hk
  refine ⟨hi.mono fun H t ht => (H t ht).1, fun t ht => ?_⟩
  have hb' : (C * a t)/δ ≲[B] a t := by ugrow [B.bound_one.mpr hb, hδ]
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) hb'
  filter_upwards [hi,ht] with _ hi ht using (hi t ht).2

lemma solve (h : Retarded B I a R) (hc : Ev (ContinuousOn f I)) (hf : RetBound B I a f) :
    Ev (RetEq I R f (ret R f)) ∧ RetBound B I a (ret R f) := by
  obtain ⟨hi, hb⟩ := bound h hc hf
  refine ⟨?_, hb⟩
  filter_upwards [h.past, h.cont, hc, hi] with _ hp hr hc hi using equation hp hr hc hi

-- The propagated difference is constant but also integrable on a past half-line.

lemma unique (h : Retarded B I a R)
    (eu : Ev (RetEq I R f u)) (bu : RetBound B I a u)
    (ev : Ev (RetEq I R f v)) (bv : RetBound B I a v) :
    Ev (EqOn u v I) := by
  have ed : Ev (∀ t ∈ I, HasDerivWithinAt (u - v) (R t *ᵥ (u t - v t)) I t) := by
    filter_upwards [eu,ev] with _ eu ev
    intro t ht
    rw [Matrix.mulVec_sub, ← add_sub_add_right_eq_sub _ _ (f t)]
    exact (eu t ht).sub (ev t ht)
  have hc : Ev (ContinuousOn (u-v) I) :=
    ed.mono fun hd t ht => (hd t ht).continuousWithinAt
  have hd : RetBound B I a (u-v) := by
    intro t ht
    change ‖u t - v t‖ ≲[B] a t
    vgrow [bu t ht, bv t ht]
  filter_upwards [h.past, h.cont, ed, (bound h hc hd).1] with _ hp hr ed hi
  intro t ht
  have e : EqOn (fun s => ampAlong R s t *ᵥ (u-v) s) (fun _ => u t - v t) (Iic t) :=
    fun _ hs => Micro.ampAlong_mulVec hp.ordConnected.isPreconnected hr ed (hp hs ht) ht
  apply sub_eq_zero.mp
  refine (integrable_const_iff.mp ((hi t ht).congr_fun e measurableSet_Iic)).resolve_right ?_
  intro hf
  have := hf.measure_univ_lt_top
  rw [Measure.restrict_apply_univ, Real.volume_Iic] at this
  exact lt_irrefl _ this

lemma improve {r : Hy ℝ} (hr : Ev (0 < r)) (hb : r ≲[B] 1)
    (h : Retarded B I a R) (hc : Ev (ContinuousOn f I))
    (eu : Ev (RetEq I R f u)) (bu : RetBound B I a u)
    (hf : RetBound B I (fun t => a t * r) f) :
    RetBound B I (fun t => a t * r) u := by
  have h' : Retarded B I (fun t => a t * r) R := by
    obtain ⟨δ, hδ, hd⟩ := h.decay
    refine ⟨h.past, ?_, h.cont, δ, hδ, fun s t ht hs => ?_⟩
    · filter_upwards [h.pos,hr] with _ hp hr using fun _ ht => mul_pos (hp _ ht) hr
    · ugrow [hd s t ht hs]
  obtain ⟨ee,be⟩ := solve h' hc hf
  have he := unique h eu bu ee (fun t ht => (be t ht).trans (.mul_right .rfl hb))
  intro t ht
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (be t ht)
  filter_upwards [he,ht] with _ e ht
  rw [e ht]

end

/-! ## Cube estimate -/

section

omit [DecidableEq ι]
variable (R : Cu (ℝ → Matrix ι ι ℝ)) (f u : Cu (ℝ → ι → ℝ)) (m : Finset ℕ)

def rhs (t : ℝ) : ι → ℝ :=
  cdif m (R t *ᵥ u t + f t) - vertex m R t *ᵥ cdif m (u t)

lemma rhs_sum (t : ℝ) :
    rhs R f u m t =
      (∑ s ∈ m.powerset.erase m, cdif (m \ s) (cshift s (R t)) *ᵥ cdif s (u t)) +
        cdif m (f t) := by
  have bi : Biadditive (fun x : ι → ℝ => fun M : Matrix ι ι ℝ => M *ᵥ x) :=
    ⟨fun _ _ _ => Matrix.mulVec_add .., fun _ _ _ => Matrix.add_mulVec ..⟩
  rw [rhs, cdif_add, cdif_bilinear bi m (u t) (R t),
    ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self _),
    Finset.sdiff_self, cdif_empty, vertex_cshift, Finset.empty_union, add_assoc]
  exact add_sub_cancel_left _ _

-- Same equation for a mixed difference with end-vertex coefficient
-- and source modified as in rhs_sum (discrete Leibniz rule).

lemma cube_eq {J : Set ℝ}
    (h : OnCube m (RetEq J R f u ∧ ContinuousOn R J ∧ ContinuousOn f J)) :
    RetEq J (vertex m R) (rhs R f u m) (fun t => cdif m (u t)) ∧
      ContinuousOn (rhs R f u m) J := by
  have he : RetEq J (vertex m R) (rhs R f u m) (fun t => cdif m (u t)) := by
    intro t ht
    rw [rhs, add_sub_cancel]
    exact hasDerivWithinAt_cdif fun _ hc => (h hc).1 t ht
  have hr : ContinuousOn (vertex m R) J := (h.vertex Finset.Subset.rfl).2.1
  have hu : ContinuousOn (fun t => cdif m (u t)) J :=
    fun t ht => (he t ht).continuousWithinAt
  refine ⟨he, ContinuousOn.sub ?_ ((cmatVecL.continuous.comp_continuousOn hr).clm_apply hu)⟩
  intro t ht
  apply tendsto_cdif (x := fun s => R s *ᵥ u s + f s)
  intro _ hc
  obtain ⟨eq, cr, cf⟩ := h hc
  have cu : ContinuousOn u J := fun _ hs => (eq _ hs).continuousWithinAt
  exact (((cmatVecL.continuous.comp_continuousOn cr).clm_apply cu).add cf) t ht

end

lemma short_sum {E α : Type} [NormedAddCommGroup E] [Nonempty α]
    {A : Hy ℝ} {s : Hy (Finset α)} {N : ℕ} {g : Hy (α → E)} (hs : Ev (s.card ≤ N))
    (h : ∀ x : Hy α, Ev (x ∈ s) → ‖g x‖ ≲[B] A) :
    ‖∑ x ∈ s, g x‖ ≲[B] A := by
  obtain ⟨C, hC, hp, hb⟩ := B.uniform (· ∈ s) (fun x => ‖g x‖) (fun _ => A) h
  have h' : (N : ℝ) * (C * |A|) ≲[B] A := by ugrow [B.bound_one.mpr hC]
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) h'
  filter_upwards [hp,hb,hs] with _ hp hb hs
  refine (norm_sum_le_of_le s (fun x hx => (le_abs_self _).trans (hb x hx))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

lemma step_prod (b : Box) {s m : Finset ℕ} (hs : s ⊆ m) :
    b.step (m \ s) * b.step s = b.step m :=
  Finset.prod_sdiff hs

lemma card_ps {n : ℕ} {m : Finset ℕ} (hm : m.card ≤ n) :
    m.powerset.card ≤ 2^n := by
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) hm

lemma cdif_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : HC E} {m : Hy (Finset ℕ)} {A : Hy ℝ} {n : ℕ} (hm : Ev (m.card ≤ n))
    (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ m) → ‖vertex s x‖ ≲[B] A) :
    ‖cdif m x‖ ≲[B] A := by
  unfold cdif
  apply short_sum (hm.mono card_ps)
  intro s hs
  simpa only [norm_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow,
    norm_neg, norm_one, one_pow, one_mul] using h s (hs.mono Finset.mem_powerset.mp)

-- Gain the product of edge lengths, by induction on dimension.
-- Each correction to the source is the product of lower differences
-- of u and differences of R on complementary axes. Crucially, our u
-- already belongs to the uniqueness class for the new equation even
-- before gaining these small factors; cf. improve.
-- Here "lower" applies to the u factor; we also allow the top difference of R.

lemma cube_bound {b : Hy Box} {R : HC (ℝ → Matrix ι ι ℝ)}
    {f u : HC (ℝ → ι → ℝ)}
    (he : Ev (b.At (RetEq I R f u ∧ ContinuousOn R I ∧ ContinuousOn f I)))
    (hr : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → Retarded B I a (vertex s R))
    (hu : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → RetBound B I a (vertex s u))
    (hR : ∀ t : Hy ℝ, Ev (t ∈ I) → b.N (R t) ≲[B] 1)
    (hf : ∀ t : Hy ℝ, Ev (t ∈ I) → b.N (f t) ≲[B] a t)
    {n : ℕ} {m : Hy (Finset ℕ)} (hm : Ev (m ⊆ b.axes)) (hd : Ev (m.card < n)) :
    RetBound B I (fun t => a t * b.step m) (fun t => cdif m (u t)) := by
  induction n generalizing m with
  | zero => exact (ev_const.mp (hd.mono (Nat.not_lt_zero _))).elim
  | succ n ih =>
  have hd' : Ev (m.card ≤ n) := hd.mono Nat.le_of_lt_succ
  have hp : Ev (0 < b.step m) := .of_forall (b.step_pos _)
  have hb : b.step m ≲[B] 1 :=
    .of_le (hp.mono (fun h => h.le)) (.of_forall (b.step_le_one _))
  have he' : Ev (RetEq I (vertex m R) (rhs R f u m) (fun t => cdif m (u t)) ∧
      ContinuousOn (rhs R f u m) I) := by
    filter_upwards [he,hm] with _ he hm using cube_eq R f u m (he.subset hm)
  obtain ⟨ee,hc⟩ := ev_and.mp he'
  apply improve hp hb (hr m hm) hc ee
  · exact fun t ht => cdif_bound hd' fun s hs =>
      hu s (by filter_upwards [hs,hm] with _ hs hm using hs.trans hm) t ht
  intro t ht
  have h₁ : ‖cdif m (f t)‖ ≲[B] a t * b.step m := (hf t ht).N_cdif hm
  simp only [rhs_sum]
  suffices ‖∑ s ∈ m.powerset.erase m,
      cdif (m \ s) (cshift s (R t)) *ᵥ cdif s (u t)‖ ≲[B] a t * b.step m by
    vgrow [this, h₁]
  apply short_sum (hd'.mono (fun h => Finset.card_erase_le.trans (card_ps h)))
  intro s hs
  have hsm : Ev (s ⊆ m) := hs.mono fun h => Finset.mem_powerset.mp (Finset.mem_erase.mp h).2
  have hs' : Ev (s ⊆ b.axes) := by
    filter_upwards [hsm,hm] with _ hs hm using hs.trans hm
  have hl : Ev (s.card < n) := by
    filter_upwards [hs,hsm,hd'] with _ hs hsm hd
    exact (Finset.card_lt_card (lt_of_le_of_ne hsm (Finset.mem_erase.mp hs).1)).trans_le hd
  have HU : ‖cdif s (u t)‖ ≲[B] a t * b.step s := ih hs' hl t ht
  have HR' : b.N (cshift s (R t)) ≲[B] 1 :=
    Budget.Bound.trans
      (.of_le (.of_forall (b.N_nonneg _)) (hs'.mono fun h => b.N_cshift_le h _)) (hR t ht)
  have Hm : Ev (m \ s ⊆ b.axes) := hm.mono fun h => Finset.sdiff_subset.trans h
  have HR := HR'.N_cdif Hm
  have e : Ev (b.step (m \ s) * b.step s = b.step m) := hsm.mono (step_prod b)
  change ‖cmatVecL (cdif (m \ s) (cshift s (R t))) (cdif s (u t))‖ ≲[B] _
  vgrow [HR, HU, e]

/-! ## Jets via cubes -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Hy (Set X)} {x : Hy X} {A : Hy ℝ} {f : Hy (X → E)}

lemma within {V : Set X} (ho : IsOpen V) {x : X} (hx : x ∈ V) {f : X → E} {k : ℕ} :
    iteratedFDerivWithin ℝ k f V x = iteratedFDeriv ℝ k f x := by
  rw [← univ_inter V, iteratedFDerivWithin_inter_open ho hx, iteratedFDerivWithin_univ]

lemma cube_of_jet {b : Hy Box} {y : HC X} {n : ℕ}
    (ho : Ev (IsOpen U)) (hv : Ev (Convex ℝ U))
    (hf : ∀ z : Hy X, Ev (z ∈ U) → AllJetAt B A f z)
    (hd : Ev (b.dim ≤ n)) (ha : Ev (b.Aff 1 y)) (hu : Ev (b.At (y ∈ U))) :
    b.N (f y) ≲[B] A := by
  obtain ⟨C, hb, _, hc⟩ := jetAt_uniform B (· ∈ U)
    (fun _ => n) (fun _ => A) (fun _ => f) id (fun z hz => hf z hz n)
  apply Budget.Bound.N_intro
  · refine Budget.Bound.trans ?_ (.const (2^n))
    exact .of_le (.of_forall (by intro; positivity))
      (hd.mono fun h => pow_le_pow_right₀ (by norm_num) h)
  intro s hs
  have hbound : C * |A| * b.step s ≲[B] A * b.step s := by ugrow [hb]
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) hbound
  filter_upwards [ho,hv,hc,hd,ha,hu,hs] with _ ho hv hc hd ha hu hs
  have cd : ContDiffOn ℝ n f U := fun _ hx => (hc _ hx).1.contDiffWithinAt
  have he := axBound_of_contDiffOn hv ho.uniqueDiffOn cd (M := fun _ => C * |A|)
    (by
      intro k hk z hz
      rw [within ho hz]
      exact jnorm_le_iff.mp (hc _ hz).2 k hk)
    1 1 (b.withAxes s) ((Finset.card_le_card hs).trans hd) (b.withAxes s).mesh_le_one
    y (ha.withAxes hs) (hu.subset hs)
  simpa only [one_pow, mul_one] using! he

lemma jet_of_cube [CompleteSpace E] (ho : Ev (IsOpen U)) (hx : Ev (x ∈ U))
    (hf : ∀ (n : ℕ) (b : Hy Box) (y : HC X), Ev (b.dim ≤ n) →
      Ev (b.Aff 1 y) → Ev (b.At (y ∈ U)) →
      ‖cdif b.axes (f y)‖ ≲[B] A * b.step b.axes) :
    AllJetAt B A f x := by
  intro k
  obtain ⟨C, hb, _, hc⟩ := B.uniform
    (fun p : Box × Cu X => p.1.dim ≤ k+1 ∧ p.1.Aff 1 p.2 ∧ p.1.At (p.2 ∈ U))
    (fun p => ‖cdif p.1.axes (f p.2)‖) (fun p => A * p.1.step p.1.axes) (by
      intro p hp
      obtain ⟨h₁, hp⟩ := ev_and.mp hp
      obtain ⟨h₂, h₃⟩ := ev_and.mp hp
      exact hf (k+1) p.1 p.2 h₁ h₂ h₃)
  have hb' : C * |A| ≲[B] A := .mul_left (B.bound_one.mpr hb) (.abs .rfl)
  apply JetAt.of_bound hb'
  filter_upwards [ho,hx,hc] with _ ho hx hc
  have h : AxBound (k+1) U 1 1 (fun _ => C * |A|) f := by
    intro b hd _ y ha hu
    replace hc := hc (b,y) ⟨hd,ha,hu⟩
    dsimp only at hc
    rw [abs_mul, abs_of_pos (b.step_pos _), ← mul_assoc] at hc
    exact (le_abs_self _).trans hc
  refine ⟨(h.contDiffOn one_pos one_pos (.inl ho) (Nat.lt_succ_self k)).contDiffAt
    (ho.mem_nhds hx), jnorm_le_iff.mpr (fun i hi => ?_)⟩
  rw [← within ho hx]
  simpa only [one_pow, div_one] using
    h.deriv_le one_pos one_pos (.inl ho) (Nat.lt_succ_of_le hi) hx

end

lemma jet {R : Hy (X → ℝ → Matrix ι ι ℝ)} {f : Hy (X → ℝ → ι → ℝ)}
    {x : Hy X} {U : Hy (Set X)} (hx : Ev (U ∈ 𝓝 x))
    (h : ∀ y : Hy X, Ev (y ∈ U) → Retarded B I a (R y))
    (hc : ∀ y : Hy X, Ev (y ∈ U) → Ev (ContinuousOn (f y) I))
    (hR : ∀ y : Hy X, Ev (y ∈ U) → ∀ s : Hy ℝ, Ev (s ∈ I) →
      AllJetAt B 1 (fun z => R z s) y)
    (hf : ∀ y : Hy X, Ev (y ∈ U) → ∀ s : Hy ℝ, Ev (s ∈ I) →
      AllJetAt B (a s) (fun z => f z s) y)
    (t : Hy ℝ) (ht : Ev (t ∈ I)) :
    AllJetAt B (a t) (fun z => ret (R z) (f z) t) x := by
  obtain ⟨r,hr⟩ := ev_exists.mp (hx.mono Metric.mem_nhds_iff.mp)
  obtain ⟨hp,hs⟩ := ev_and.mp hr
  have ho : Ev (IsOpen (Metric.ball x r)) := .of_forall Metric.isOpen_ball
  have hv : Ev (Convex ℝ (Metric.ball x r)) := .of_forall (by intro; exact convex_ball ..)
  apply jet_of_cube ho (hp.mono Metric.mem_ball_self)
  intro n b y hd ha hy
  have hsub (z : Hy X) (hz : Ev (z ∈ Metric.ball x r)) : Ev (z ∈ U) := by
    filter_upwards [hz,hs] with _ hz hs using hs hz
  have hy' (m : Hy (Finset ℕ)) (hm : Ev (m ⊆ b.axes)) : Ev (vertex m y ∈ U) :=
    hsub _ ((ev_at.mp hy) m hm)
  have sol (z : Hy X) (hz : Ev (z ∈ U)) := solve (h z hz) (hc z hz)
    (fun s hs => (hf z hz s hs 0).val)
  refine cube_bound (b := b) (R := R y) (f := f y) (u := ret (R y) (f y))
    ?_ (fun m hm => h _ (hy' m hm)) (fun m hm => (sol _ (hy' m hm)).2) ?_ ?_
    (.of_forall (fun h => h)) (hd.mono Nat.lt_succ_of_le) t ht
  · apply ev_at.mpr
    intro m hm
    have hz := hy' m hm
    exact ev_and.mpr ⟨(sol _ hz).1, ev_and.mpr ⟨(h _ hz).cont, hc _ hz⟩⟩
  · exact fun s hs => cube_of_jet (f := fun z => R z s) ho hv
      (fun z hz => hR z (hsub z hz) s hs) hd ha hy
  · exact fun s hs => cube_of_jet (f := fun z => f z s) ho hv
      (fun z hz => hf z (hsub z hz) s hs) hd ha hy

/-! ## Exponentially decaying perturbations -/

lemma gronwall {w q : ℝ → ℝ} {s t C δ : ℝ}
    (hst : s ≤ t) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hw : ContinuousOn w (Icc s t))
    (hq : ∀ z, HasDerivAt q (q z * δ) z) (hq0 : ∀ z, 0 ≤ q z)
    (h : ∀ z ∈ Icc s t, w z ≤ C + ∫ x in s..z, q x * w x) :
    w t ≤ C * Real.exp (q t / δ) := by
  have hs := left_mem_Icc.mpr hst
  have ht := right_mem_Icc.mpr hst
  have hc : ContinuousOn (fun x => q x * w x) (Icc s t) :=
    fun x hx => (hq x).continuousAt.continuousWithinAt.mul (hw x hx)
  -- b is the RHS of the inequality.
  obtain ⟨b, hbs, hb⟩ := exists_linear_ode (A := fun _ => 0)
    isPreconnected_Icc continuousOn_const hc hs C
  simp only [zero_apply, zero_add] at hb
  have he (x : ℝ) (hx : x ∈ Icc s t) : w x ≤ b x := by
    have := h x hx
    rwa [ftc isPreconnected_Icc hb hc hs hx, hbs, add_sub_cancel] at this
  let g x := b x * Real.exp (-(q x / δ))
  have hd (x) (hx : x ∈ Icc s t) :
      HasDerivWithinAt g (Real.exp (-(q x / δ)) * q x * (w x - b x)) (Icc s t) x := by
    convert! (hb x hx).mul (((hq x).div_const δ).neg.exp.hasDerivWithinAt) using 1
    rw [mul_div_cancel_right₀ _ hδ.ne']
    simp only [Pi.neg_apply]
    ring
  have ha : AntitoneOn g (Icc s t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
      (fun x hx => mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le (hq0 x))
        (sub_nonpos.mpr (he x (interior_subset hx))))
  refine (he t ht).trans ?_
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  refine (ha hs ht hst).trans ?_
  unfold g
  rw [hbs]
  exact mul_le_of_le_one_right hC
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (hq0 _) hδ.le)))

omit [DecidableEq ι] in
def K (ι : Type) [Fintype ι] : ℝ :=
  ‖cmatMulL (ι := ι) (κ := ι) (ν := ι) (𝕜 := ℝ)‖

omit [DecidableEq ι] in
lemma K_nonneg : 0 ≤ K ι :=
  norm_nonneg (cmatMulL (ι := ι) (κ := ι) (ν := ι) (𝕜 := ℝ))

omit [DecidableEq ι] in
lemma K_mul (x y : Matrix ι ι ℝ) :
    ‖x * y‖ ≤ K ι * ‖x‖ * ‖y‖ :=
  (cmatMulL (ι := ι) (κ := ι) (ν := ι) (𝕜 := ℝ)).le_opNorm₂ x y

-- Variation of constants and scalar Gronwall on the propagator norm
-- after dividing out the growth exponential.

lemma perturb_estimate {s t : ℝ} (hst : s ≤ t)
    {R A : ℝ → Matrix ι ι ℝ} {C D m δ : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hR : ContinuousOn R (Icc s t)) (hA : ContinuousOn A (Icc s t))
    (hr : ∀ y ∈ Icc s t, ∀ x ∈ Icc s y,
      ‖ampAlong R x y‖ ≤ C * Real.exp (m * (y-x)))
    (ha : ∀ x ∈ Icc s t, ‖A x - R x‖ ≤ D * Real.exp (-δ * (t-x))) :
    ‖ampAlong A s t‖ ≤
      (C * Real.exp (K ι^2 * C * D / δ)) * Real.exp (m * (t-s)) := by
  let P := ampAlong A s
  let e x := Real.exp (m * (x-s))
  let w x := ‖P x‖ / e x
  let q x := K ι^2 * C * D * Real.exp (-δ * (t-x))
  have hs := left_mem_Icc.mpr hst
  have dp := fun {x} (hx : x ∈ Icc s t) =>
    ampAlong_hasDerivWithinAt isPreconnected_Icc hA hs hx
  have cp : ContinuousOn P (Icc s t) := fun _ hx => (dp hx).continuousWithinAt
  have hw : ContinuousOn w (Icc s t) := cp.norm.div
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).rexp
    (fun _ _ => (Real.exp_pos _).ne')
  have dq (x) : HasDerivAt q (q x * δ) x := by
    unfold q
    convert! ((((hasDerivAt_id' x).const_sub t).const_mul (-δ)).exp).const_mul
      (K ι^2 * C * D) using 1
    ring
  rw [← div_le_iff₀ (Real.exp_pos _), show K ι^2*C*D = q t by simp [q]]
  refine gronwall hst hC hδ hw dq (fun x => by unfold q; positivity) ?_
  intro y hy
  let U x := ampAlong R x y
  let g x := U x * ((A x - R x) * P x)
  have dg (x) (hx : x ∈ Icc s t) :
      HasDerivWithinAt (fun x => U x * P x) (g x) (Icc s t) x := by
    have du := backward isPreconnected_Icc hR hx hy
    have := du.cmat_mul (dp hx)
    rw [neg_mul, mul_assoc, neg_add_eq_sub, ← mul_sub, ← sub_mul] at this
    exact this
  have cg : ContinuousOn g (Icc s t) := by
    have cu : ContinuousOn U (Icc s t) := back_cont isPreconnected_Icc hR hy
    exact (cmatMulL.continuous.comp_continuousOn cu).clm_apply
      ((cmatMulL.continuous.comp_continuousOn (hA.sub hR)).clm_apply cp)
  have eq := ftc isPreconnected_Icc dg cg hs hy
  rw [show U y = _ from ampAlong_self R y, show P s = _ from ampAlong_self A s,
    one_mul, mul_one] at eq
  change ‖P y‖ / e y ≤ _
  rw [div_le_iff₀ (show 0 < e y from Real.exp_pos _), add_mul,
    ← sub_add_cancel (P y) (U s), ← eq, add_comm]
  refine (norm_add_le _ _).trans
    (add_le_add (hr y hy s (left_mem_Icc.mpr hy.1)) ?_)
  rw [← intervalIntegral.integral_mul_const]
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun x => (dq x).continuousAt
  have sub := isPreconnected_Icc.ordConnected.uIcc_subset hs hy
  refine intervalIntegral.norm_integral_le_of_norm_le hy.1 (.of_forall ?_)
    (((cq.continuousOn.mul hw).mul continuousOn_const).mono sub).intervalIntegrable
  intro x hx
  have k0 : 0 ≤ K ι := K_nonneg
  have hx' : x ∈ Icc s t := ⟨hx.1.le, hx.2.trans hy.2⟩
  have ee : e y = e x * Real.exp (m * (y-x)) := by
    unfold e
    rw [← Real.exp_add]
    congr 1
    ring
  calc ‖g x‖
    _ ≤ _ := K_mul _ _
    _ ≤ K ι * (C * Real.exp (m * (y-x))) *
        (K ι * (D * Real.exp (-δ*(t-x))) * ‖P x‖) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (hr y hy x ⟨hx.1.le,hx.2⟩) k0)
        _ (norm_nonneg _) (by positivity)
      exact (K_mul ..).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha x hx') k0) (norm_nonneg _))
    _ = q x * w x * e y := by
      rw [ee, ← mul_assoc (q x * _), mul_assoc (q x) _ (e x)]
      rw [show w x * e x = _ from div_mul_cancel₀ ‖P x‖ (Real.exp_pos _).ne']
      unfold q
      ring

end Ret

public theorem retAPI : RetAPI where
  amp_translate h _ _ d hc e _ _ hs ht := Ret.amp_translate h d hc e hs ht
  translate := Ret.translate
  solve := Ret.solve
  unique := Ret.unique
  jet := Ret.jet
  perturb := by
    intro ι _ _ I R A m hp hc hc' hr δ hδ ha s t ht hst
    let p : Hy (ℝ × ℝ → Prop) := fun q => q.2 ∈ I ∧ q.1 ≤ q.2
    obtain ⟨C,hC,hr'⟩ := uniformizeBound p (fun q => ‖ampAlong R q.1 q.2‖)
      (fun q => Real.exp (m * (q.2-q.1))) (fun q h => by
        obtain ⟨h₁,h₂⟩ := ev_and.mp h
        exact hr q.1 q.2 h₁ h₂)
    obtain ⟨D,hD,ha'⟩ := uniformizeBound p (fun q => ‖A q.1 - R q.1‖)
      (fun q => Real.exp (-δ * (q.2-q.1))) (fun q h => by
        obtain ⟨h₁,h₂⟩ := ev_and.mp h
        exact ha q.1 q.2 h₁ h₂)
    refine ⟨C * Real.exp (Ret.K ι^2*C*D/δ), mul_pos hC (Real.exp_pos _), ?_⟩
    filter_upwards [hp,hc,hc',hr',ha',ht,hst] with _ hp hR hA h₁ h₂ ht hst
    simp only [abs_norm, abs_of_pos (Real.exp_pos _)] at h₁ h₂ ⊢
    have sub : Icc s t ⊆ I := fun _ hx => hp hx.2 ht
    exact Ret.perturb_estimate hst hC.le hD.le hδ (hR.mono sub) (hA.mono sub)
      (fun y hy x hx => h₁ (x,y) ⟨sub hy,hx.2⟩)
      (fun x hx => h₂ (x,t) ⟨ht,hx.2⟩)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Wedge.retAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge
