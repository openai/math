module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import Mathlib.Analysis.Calculus.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof.GentleLocal

/-!
# Weighted peaks

Estimates at a model sheet and their use at peaks in an internal
geometry.

* In a model, any graph-phase variation controlled in reverse
  with exponential rate .89ξ must be horizontal by normal contraction
  (`retreat`). A horizontal vector cannot decay quickly
  (`slow_line`). Nor can a difference of graph phases (`slow_point`).
  Thus also uniqueness of tracking witnesses (`Mate`).
* On an internal time segment with unlimited length, if a function is
  well-behaved over finite times but unbounded in a weighted norm,
  take a peak (necessarily at unlimited age). If around the peak
  it behaves after scaling like a graph-phase variation in some
  standard model, then we get a contradiction unless the peak is a
  limited time from the end of the segment (`Peak.line`), and even
  then the variation has to be horizontal. For an appropriate weight,
  the previous estimates are what let us do this.
* Similarly we allow a limit represented as an actual difference
  (`Peak.chord`), or an argument with a decaying weight,
  where such a peak variation cannot arise at all (`Peak.negative`).
* Also relevant blowup and scalar calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped RealArith

open Bichar Set Filter Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Variations at the sheet -/

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f : E → F} {g : F → G}

lemma chain (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) (v : E) :
    fderiv ℝ (fun y => g (f y)) x v =
      fderiv ℝ g (f x) (fderiv ℝ f x v) := by
  rw [fderiv_fun_comp x hg hf]; rfl

lemma d_exact {k : E → G} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x))
    (he : ∀ᶠ y in 𝓝 x, g (f y) = k y) (v : E) :
    fderiv ℝ g (f x) (fderiv ℝ f x v) = fderiv ℝ k x v := by
  rw [← chain hf hg, EventuallyEq.fderiv_eq he]

lemma d_pair {k : E → G} (hf : DifferentiableAt ℝ f x)
    (hk : DifferentiableAt ℝ k x) (v : E) :
    fderiv ℝ (fun y => (f y, k y)) x v = (fderiv ℝ f x v, fderiv ℝ k x v) := by
  rw [(hf.hasFDerivAt.prodMk hk.hasFDerivAt).fderiv]; rfl

end

def dir (e : Phase) := angle e.1

@[simp] lemma rad_dir (e : Phase) : rad (dir e) = 1 := rad_angle _

section Model
variable {h : Sheet} {g : Met} {P ξ s t u : ℝ} {e v : Phase}

lemma cd_dir (hx : e.1 ≠ 0) {k : ℕ∞ω} : ContDiffAt ℝ k dir e :=
  (contDiffAt_angle hx).comp e contDiffAt_fst

lemma diff_dir (hx : e.1 ≠ 0) : DifferentiableAt ℝ dir e :=
  (cd_dir (k := 1) hx).differentiableAt one_ne_zero

lemma ev_lives (ht : Lives g s e t) : ∀ᶠ f in 𝓝 e, Lives g s f t :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
    ht.eventually

section
variable [RayAPI]

lemma cd_p (ht : Lives g s e t) : ContDiffAt ℝ 1 (fun f => pRay g s f t) e :=
  (RayAPI.cd ht).1.comp e (f := fun f => (s, f, t)) (g := inputs (pRay g))
     (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

lemma diff_p (ht : Lives g s e t) : DifferentiableAt ℝ (fun f => pRay g s f t) e :=
  (cd_p ht).differentiableAt one_ne_zero

lemma p_trans (ht : Lives g s e t) (hu : Lives g s e u) (v : Phase) :
    phaseD (pRay g) t (pRay g s e t) u (phaseD (pRay g) s e t v) = phaseD (pRay g) s e u v :=
  d_exact (k := fun f => pRay g s f u) (diff_p ht) (diff_p (ht.p_iff.mpr hu))
    (((ev_lives ht).and (ev_lives hu)).mono fun _ he => he.1.p_comp he.2) v

end

structure On (h : Sheet) (g : Met) (s : ℝ) (e : Phase) : Prop where
  valid : h.Valid g
  defect : h.defect s e = 0

def Horiz (h : Sheet) (s : ℝ) (e v : Phase) : Prop :=
  fderiv ℝ (h.defect s) e v = 0

lemma on_phase (hv : h.Valid g) (s : ℝ) (x : V 3) : On h g s (h.phase s x) :=
  ⟨hv, hv.defect_phase s x⟩

namespace On

variable (H : On h g s e)
include H

lemma eq : e = h.phase s (dir e) :=
  (H.valid.defect_eq_zero ..).mp H.defect

lemma ne : e.1 ≠ 0 := by rw [H.eq]; exact H.valid.phase_ne _ _

lemma lives (t : ℝ) : Lives g s e t := by rw [H.eq]; exact H.valid.lives ..

lemma push (t : ℝ) : On h g t (pRay g s e t) := by
  rw [H.eq, H.valid.invariant]
  exact on_phase H.valid ..

lemma self : pRay g s e s = e := by
  rw [H.eq, pRay_self]
  unfold normed
  rw [phase_snd, H.valid.unit]
  simp [rescale]

lemma back (t : ℝ) : pRay g t (pRay g s e t) s = e := by
  rw [(H.lives t).p_comp (H.lives s), H.self]

lemma turn (t : ℝ) : h.step g s (dir e) t = dir (pRay g s e t) := by
  rw [step, ← H.eq]
  rfl

lemma diff_defect : DifferentiableAt ℝ (h.defect s) e :=
  ((H.valid.raw.reg_one.cd_defect s H.ne).differentiableAt one_ne_zero).comp e
    ((differentiableAt_const s).prodMk differentiableAt_id)

lemma diff_phase : DifferentiableAt ℝ (h.phase s) (dir e) :=
  ((H.valid.raw.reg_one.phase s (rad_dir e)).differentiableAt one_ne_zero).comp (dir e)
    ((differentiableAt_const s).prodMk differentiableAt_id)

lemma lift (hv : Horiz h s e v) :
    fderiv ℝ (h.phase s) (dir e) (fderiv ℝ dir e v) = v := by
  let f := fun q => h.state (s, dir q)
  have df : DifferentiableAt ℝ f e :=
    ((H.valid.raw.reg_one s (rad_dir e)).differentiableAt one_ne_zero).comp e
      ((differentiableAt_const s).prodMk (diff_dir H.ne))
  have dz := (cd_toState (k := 1) H.ne).differentiableAt one_ne_zero
  have dzf : fderiv ℝ toState e v = fderiv ℝ f e v := by
    change fderiv ℝ (fun q => toState q - f q) e v = 0 at hv
    rw [fderiv_fun_sub dz df, sub_apply, sub_eq_zero] at hv
    exact hv
  have dq := diff_dir H.ne
  have dp (z) := (cd_toPhase (k := 1) (rad_dir e) z).differentiableAt one_ne_zero
  have a := d_exact (k := id) (dq.prodMk dz) (dp _) (.of_forall recoverPhase) v
  have b := chain (dq.prodMk df) (dp _) v
  have he : toState e = f e := sub_eq_zero.mp H.defect
  rw [d_pair dq dz, dzf, he, fderiv_id] at a
  rw [d_pair dq df, a] at b
  rw [← chain dq H.diff_phase]
  exact b

lemma detect (hv : Horiz h s e v) (hz : fderiv ℝ dir e v = 0) : v = 0 := by
  rw [← H.lift hv, hz, map_zero]

lemma d_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hv : Horiz h s e v)
    {f k : Phase → F} (df : DifferentiableAt ℝ f e)
    (dk : DifferentiableAt ℝ k e)
    (hk : ∀ z, On h g s z → f z = k z) :
    fderiv ℝ f e v = fderiv ℝ k e v := by
  have a := chain H.diff_phase (g := f) (by rw [← H.eq]; exact df) (fderiv ℝ dir e v)
  have b := chain H.diff_phase (g := k) (by rw [← H.eq]; exact dk) (fderiv ℝ dir e v)
  rw [H.lift hv, ← H.eq] at a b
  rw [← a, ← b, show (fun y => f (h.phase s y)) = fun y => k (h.phase s y)
      from funext fun _ => hk _ (on_phase H.valid ..)]

variable [RayAPI]

lemma stable (hv : Horiz h s e v) : phaseD (pRay g) s e s v = v := by
  have hh := H.d_congr hv (diff_p (H.lives s)) differentiableAt_id (fun _ H' => H'.self)
  rw [fderiv_id] at hh
  exact hh

lemma quotient (t : ℝ) (v : Phase) :
    fderiv ℝ (h.defect t) (pRay g s e t) (phaseD (pRay g) s e t v) =
      h.normal g s (dir e) t (fderiv ℝ (h.defect s) e v) := by
  rw [phaseD, ← chain (diff_p (H.lives t)) (H.push t).diff_defect,
    H.valid.raw.normal_chain (e := fun a => a) s (rad_dir e) t differentiableAt_id H.eq]
  rfl

lemma hor (hv : Horiz h s e v) (t : ℝ) :
    Horiz h t (pRay g s e t) (phaseD (pRay g) s e t v) := by
  unfold Horiz at hv ⊢
  rw [H.quotient, hv, map_zero]

lemma survives (hv : Horiz h s e v) (hne : v ≠ 0) (t : ℝ) :
    phaseD (pRay g) s e t v ≠ 0 := by
  intro h0
  apply hne
  rw [← H.stable hv, ← p_trans (H.lives t) (H.lives s), h0, map_zero]

end On

/-! ## Exponential rates -/

lemma compact_on (hv : h.Valid g) (P : ℝ) :
    IsCompact {p : ℝ × Phase | p.1 ∈ Icc 0 P ∧ On h g p.1 p.2} := by
  let F := fun p : ℝ × V 3 => (p.1, h.phase p.1 p.2)
  have hc : ContinuousOn F (Icc 0 P ×ˢ {x | rad x = 1}) :=
    fun p hp => (continuousAt_fst.prodMk
      (hv.reg.phase p.1 hp.2).continuousAt).continuousWithinAt
  convert (isCompact_Icc.prod (isCompact_rad_eq 1)).image_of_continuousOn hc using 1
  apply le_antisymm
  · rintro ⟨s, e⟩ ⟨hs, he⟩
    exact ⟨(s, dir e), ⟨hs, rad_dir _⟩, Prod.ext rfl he.eq.symm⟩
  · rintro _ ⟨⟨s, x⟩, ⟨hs, _⟩, rfl⟩
    exact ⟨hs, on_phase hv ..⟩

lemma On.reduce (he : On h g s e) (hp : h.Periodic g P) :
    ∃ n : ℤ, s + n • P ∈ Icc 0 P ∧ On h g (s + n • P) e ∧
      h.defect (s + n • P) = h.defect s := by
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hp.pos s 0).exists
  rw [zero_add] at hn
  have hq : h.defect (s + n • P) = h.defect s :=
    congrArg (·.defect s) (shift_zsmul hp.sheet n)
  exact ⟨n, Ico_subset_Icc_self hn, ⟨he.valid, by rw [hq, he.defect]⟩, hq⟩

lemma defect_bound (hv : h.Valid g) (hp : h.Periodic g P) :
    ∃ C > (0 : ℝ), ∀ {s e}, On h g s e → ‖fderiv ℝ (h.defect s) e‖ ≤ C := by
  have hd : ∀ s e, On h g s e →
      ContinuousAt (fun q : ℝ × Phase => fderiv ℝ (h.defect q.1) q.2) (s, e) := by
    intro s e he
    apply (ContDiffAt.fderiv (f := fun q : ℝ × Phase => h.defect q.1) (m := 0) (n := 1)
      _ contDiffAt_snd (by simp)).continuousAt
    exact (hv.raw.reg_one.cd_defect s he.ne).comp ((s,e),e) (f := fun p => (p.1.1, p.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  obtain ⟨C, hC⟩ := (compact_on hv P).exists_bound_of_continuousOn
    (fun p hp => (hd p.1 p.2 hp.2).continuousWithinAt)
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left ..), fun {s e} he => ?_⟩
  obtain ⟨n, hn, he', hq⟩ := he.reduce hp
  rw [← hq]
  exact (hC (_, _) ⟨hn, he'⟩).trans (le_max_right ..)

lemma dir_bound (hv : h.Valid g) (hp : h.Periodic g P) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {s e}, On h g s e →
      ∀ y, dist y e ≤ δ → y.1 ≠ 0 ∧ ‖fderiv ℝ dir y‖ ≤ C := by
  let K := Prod.snd '' {p : ℝ × Phase | p.1 ∈ Icc 0 P ∧ On h g p.1 p.2}
  have hc : IsCompact K := (compact_on hv P).image continuous_snd
  have hk : K ⊆ {e | e.1 ≠ 0} := by rintro _ ⟨p, hp, rfl⟩; exact hp.2.ne
  obtain ⟨δ, hδ, hK⟩ := hc.exists_cthickening_subset_open
    (isOpen_ne_fun continuous_fst continuous_const) hk
  obtain ⟨C, hC⟩ := hc.cthickening.exists_bound_of_continuousOn fun y hy =>
    ((cd_dir (k := 1) (hK hy)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left ..), δ, hδ,
    fun {s e} he y hy => ?_⟩
  obtain ⟨n, hn, he', _⟩ := he.reduce hp
  have hmem := Metric.mem_cthickening_of_dist_le y e δ K ⟨(_, _), ⟨hn, he'⟩, rfl⟩ hy
  exact ⟨hK hmem, (hC y hmem).trans (le_max_right ..)⟩

section
variable {E : Type*} [NormedAddCommGroup E]

/-- Fast decay at a stated rate `β`, in elapsed time. -/
def Quick (β : ℝ) (z : ℝ → E) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ L in atTop, ‖z L‖ ≤ C * Real.exp (-(β*L))

namespace Quick
variable {β : ℝ} {z z' : ℝ → E}

lemma sub (hz : Quick β z) (hz' : Quick β z') :
    Quick β (fun L => z L - z' L) := by
  obtain ⟨C, hC, ha⟩ := hz
  obtain ⟨D, hD, hb⟩ := hz'
  refine ⟨C+D, by positivity, ?_⟩
  filter_upwards [ha, hb] with L ha hb
  exact (norm_sub_le ..).trans ((add_le_add ha hb).trans (add_mul ..).symm.le)

lemma tends (hz : Quick β z) (hβ : 0 < β) :
    Tendsto z atTop (𝓝 0) := by
  obtain ⟨C, _, ha⟩ := hz
  have hg := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hβ))
  exact squeeze_zero_norm' ha (by simpa using hg.const_mul C)

lemma annihilate {F : Type*} [NormedAddCommGroup F]
    (hz : Quick β z) {v : F} {C : ℝ} (hC : 0 < C)
    (hk : ∀ ε > (0 : ℝ), ∀ᶠ L in atTop,
      ‖v‖ ≤ ε * Real.exp (β*L) * C * ‖z L‖) :
    v = 0 := by
  obtain ⟨D, hD, ha⟩ := hz
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨L, ha, hb⟩ := (ha.and (hk (ε / (C*D)) (by positivity))).exists
  refine hb.trans ((mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_)
  rw [Real.exp_neg]
  apply le_of_eq
  field_simp

end Quick
end

lemma burst {f : Score} {a b : ℝ} (hd : Decay (-1) (weight (-1) a * f))
    (hab : a = - b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ s x t, rad x = 1 → s - t = L →
      f s x t ≤ ε * Real.exp (b*L) := by
  obtain ⟨T, hT⟩ := hd ε hε
  filter_upwards [eventually_ge_atTop T] with L hL s x t hx hst
  have hL' : -1 * (t-s) = L := by rw [← hst]; ring
  have ha : Real.exp (a * (-1 * (t-s))) * f s x t ≤ ε :=
    hT s x t hx (by rw [hL']; exact hL)
  rw [hL', hab, neg_mul] at ha
  rw [← neg_neg (b*L), Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _), mul_comm]
  exact ha

variable [RayAPI]

lemma retreat [BasinAPI] (H : h.Labeling g P ξ) (he : On h g s e)
    (hv : phaseD (pRay g) s e s v = v)
    (hq : Quick (-(0.89*ξ)) (fun L => phaseD (pRay g) s e (s + L) v)) :
    Horiz h s e v := by
  obtain ⟨C, hC, hD⟩ := defect_bound H.valid H.periodic
  have hd := H.gentle.gentle_normal (.inl rfl) H.valid H.periodic
  apply hq.annihilate hC
  intro ε hε
  filter_upwards [burst hd (neg_neg _).symm hε] with L hL
  have hq' := (he.push (s + L)).quotient s (phaseD (pRay g) s e (s + L) v)
  rw [p_trans (he.lives _) (he.lives _), hv, he.back] at hq'
  rw [hq', mul_assoc (_ * Real.exp _)]
  exact ((h.normal g _ _ _).le_opNorm _).trans (mul_le_mul
    (hL (s+L) _ s (rad_dir _) (by ring))
    (((fderiv ℝ (h.defect _) _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hD (he.push _)) (norm_nonneg _)))
    (norm_nonneg _) (by positivity))

lemma angular_bound (H : h.Labeling g P ξ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ t x s, rad x = 1 → (s - t = L ∨ t - s = L) →
      h.b g t x s ≤ ε * Real.exp (0.001*ξ*L) := by
  filter_upwards [burst H.gentle.slow_a (neg_mul ..) hε, burst H.gentle.slow_b (neg_mul ..) hε]
    with L ha hb t x s hx hst
  rcases hst with hst|hst
  · have hh := ha s (h.step g t x s) t (rad_step ..) hst
    rwa [a, H.valid.raw.step_inv _ hx] at hh
  · exact hb t x s hx hst

def pull (h : Sheet) (g : Met) (t s : ℝ) (y : Phase) : V 3 :=
  h.step g t (dir y) s

omit [RayAPI] in
lemma On.pull (he : On h g s e) (t : ℝ) :
    pull h g t s (pRay g s e t) = dir e := by
  rw [GentleProof.pull, (he.push t).turn, he.back]

lemma pull_bound (H : h.Labeling g P ξ)
    (he : On h g s e) (t : ℝ → ℝ) (ht : ∀ L, s - t L = L ∨ t L - s = L) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ L in atTop,
      ∀ y, dist y (pRay g s e (t L)) ≤ δ →
        DifferentiableAt ℝ (pull h g (t L) s) y ∧
        ‖fderiv ℝ (pull h g (t L) s) y‖ ≤ ε * Real.exp (0.001*ξ*L) * C := by
  obtain ⟨C, hC, δ, hδ, hd⟩ := dir_bound H.valid H.periodic
  refine ⟨C, hC, δ, hδ, fun ε hε => ?_⟩
  filter_upwards [angular_bound H hε] with L hL y hy
  obtain ⟨hne, hb⟩ := hd (he.push _) y hy
  have ds := H.valid.raw.diff_step (t L) (rad_dir y) s
  refine ⟨ds.comp y (diff_dir hne), ?_⟩
  unfold pull
  rw [fderiv_fun_comp y ds (diff_dir hne)]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul (hL (t L) _ s (rad_dir y) (ht L)) hb (norm_nonneg _) (by positivity))

lemma slow_point (H : h.Labeling g P ξ)
    (he : On h g s e) {f : Phase} (hf : On h g s f)
    (t : ℝ → ℝ) (ht : ∀ L, s - t L = L ∨ t L - s = L)
    (hq : Quick (0.001*ξ) (fun L => pRay g s e (t L) - pRay g s f (t L))) : e = f := by
  obtain ⟨C, hC, δ, hδ, hm⟩ := pull_bound H hf t ht
  suffices dir e - dir f = 0 by rw [he.eq, hf.eq, sub_eq_zero.mp this]
  apply hq.annihilate hC
  have hsmall := hq.tends (mul_pos (by norm_num) H.gentle.pos)
  intro ε hε
  filter_upwards [hm ε hε, hsmall.eventually (Metric.closedBall_mem_nhds (0 : Phase) hδ)]
    with L hm hs
  rw [dist_zero_right, ← dist_eq_norm] at hs
  rw [← he.pull (t L), ← hf.pull (t L)]
  exact (convex_closedBall (pRay g s f (t L)) δ).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hm y hy).1) (fun y hy => (hm y hy).2) (Metric.mem_closedBall_self hδ.le) hs

lemma slow_line (H : h.Labeling g P ξ)
    (he : On h g s e) (hv : Horiz h s e v)
    (t : ℝ → ℝ) (ht : ∀ L, s - t L = L ∨ t L - s = L)
    (hq : Quick (0.001*ξ) (fun L => phaseD (pRay g) s e (t L) v)) : v = 0 := by
  obtain ⟨C, hC, δ, hδ, hm⟩ := pull_bound H he t ht
  apply he.detect hv
  apply hq.annihilate hC
  intro ε hε
  filter_upwards [hm ε hε] with L hm
  obtain ⟨dp, hb⟩ := hm (pRay g s e (t L)) (by rw [dist_self]; exact hδ.le)
  have dq := diff_p (he.lives (t L))
  have ha := he.d_congr hv (dp.comp e dq (g := pull h g (t L) s)) (diff_dir he.ne)
    (fun _ H' => H'.pull _)
  rw [Function.comp_def, chain dq dp] at ha
  rw [← ha]
  exact ((fderiv ℝ _ _).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end Model

/-! ## Spans and peaks

Times run from s down to T. The span can be infinite in the
ultrapower; compare via recentering at peaks.
-/

def Late (s t : Hy ℝ) := Near atTop (s - t)
def Mid (s T t : Hy ℝ) := Ev ((t : ℝ) ∈ Icc (T : ℝ) s)

variable {s T p t : Hy ℝ}

lemma Late.big (h : Late s t) (b : ℝ) : Ev (b ≤ s - t) := near_atTop.mp h b

lemma Late.le (h : Late s t) : Ev (t ≤ s) :=
  (h.big 0).mono fun h => sub_nonneg.mp h

lemma Late.from (h : Late s t) : Mid s t s := h.le.mono fun ht => ⟨ht, le_rfl⟩

lemma Late.to (h : Late s t) : Mid s t t := h.le.mono fun ht => ⟨le_rfl, ht⟩

lemma short_of_not_late (hn : ¬ Late s t) (hle : Ev (t ≤ s)) :
    ∃ u : ℝ, Near (𝓝 u) (t - s) := by
  obtain ⟨L, hL⟩ := not_forall.mp (mt near_atTop.mpr hn)
  rw [← ev_not] at hL
  exact exists_near_of_norm_le (C := L) ((hle.and hL).mono fun ⟨hle, hL⟩ => by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact le_of_not_ge hL)

lemma Mid.after (hp : Mid s T p) (h : Late s p) {L : ℝ} (hL : 0 ≤ L) :
    Mid s T (p + L) :=
  (Ev.and hp (h.big L)).mono fun ⟨hp, hl⟩ =>
    ⟨hp.1.trans (le_add_of_nonneg_right hL), by rarith [hl]⟩

lemma Mid.before (hp : Mid s T p) (h : Late p T) {L : ℝ} (hL : 0 ≤ L) :
    Mid s T (p + -L) :=
  (Ev.and hp (h.big L)).mono fun ⟨hp, hl⟩ =>
    ⟨by rarith [hl], (add_le_of_nonpos_right (neg_nonpos.mpr hL)).trans hp.2⟩

lemma near_offset (p : Hy ℝ) (u : ℝ) : Near (𝓝 u) (p + u - p) := by
  simp only [add_sub_cancel_left]
  exact Near.const _

/-- Local weight ratio: going by d(L), the weight gains at least rate β. -/
def Gain (w : Hy (ℝ → ℝ)) (p : Hy ℝ) (d : ℝ → ℝ) (β : ℝ) :=
  ∀ᶠ L in atTop, Ev (w p ≤ w (p + d L) * Real.exp (-(β*L)))

structure Shape (w : Hy (ℝ → ℝ)) (p : Hy ℝ) (ξ : ℝ) : Prop where
  back : Gain w p id (-(0.89*ξ))
  ahead : Gain w p Neg.neg (0.001*ξ)

structure Weight (s : Hy ℝ) (w : Hy (ℝ → ℝ)) : Prop where
  cont : Ev (∀ t ≤ s, ContinuousAt w t)
  pos : Ev (∀ t ≤ s, 0 < w t)
  one : Ev (w s = 1)
  finite (t : Hy ℝ) (ht : Ev (t ≤ s)) {u : ℝ} (hn : Near (𝓝 u) (t - s)) :
    ∃ a : ℝ, Near (𝓝 a) (w t)

section
variable {E : Type*} [NormedAddCommGroup E]

/-- Control with a standard constant. -/
def Control (s T : Hy ℝ) (w : Hy (ℝ → ℝ)) (z : Hy (ℝ → E)) :=
  ∃ C : ℝ, 0 < C ∧ Ev (∀ t ∈ Icc T s, w t * ‖z t‖ ≤ C)

/-- A peak whose weighted height is unlimited. Consequently at infinite
age (if no unlimited values at bounded age). -/
structure Peak (s T : Hy ℝ) (w : Hy (ℝ → ℝ)) (z : Hy (ℝ → E)) (p : Hy ℝ) : Prop where
  mid : Mid s T p
  weight : Weight s w
  large : Near atTop (w p * ‖z p‖)
  top : Ev (∀ t ∈ Icc T s, w t * ‖z t‖ ≤ w p * ‖z p‖)
  late : Late s p

def FiniteStart (s T : Hy ℝ) (z : Hy (ℝ → E)) :=
  ∀ (t : Hy ℝ), Mid s T t → ∀ {u : ℝ}, Near (𝓝 u) (t - s) → ∃ a, Near (𝓝 a) (z t)

variable {z : Hy (ℝ → E)} {w : Hy (ℝ → ℝ)}

lemma choose_peak (hn : ¬ Control s T w z)
    (ht : Ev (T ≤ s)) (hw : Weight s w)
    (hc : Ev (∀ t ∈ Icc T s, ContinuousAt z t))
    (hz : FiniteStart s T z) :
    ∃ p, Peak s T w z p := by
  have hm : Ev (∃ p ∈ Icc T s, ∀ t ∈ Icc T s, w t * ‖z t‖ ≤ w p * ‖z p‖) := by
    filter_upwards [ht, hw.cont, hc] with i hi hw hc
    obtain ⟨p, hp, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hi)
      (f := fun t => w t * ‖z t‖) (fun t ht =>
        ((hw t ht.2).mul (hc t ht).norm).continuousWithinAt)
    exact ⟨p, hp, fun _ ht => h ht⟩
  obtain ⟨p, hp⟩ := ev_exists.mp hm
  obtain ⟨hm, ha⟩ := ev_and.mp hp
  have hb : Near atTop (w p * ‖z p‖) := by
    refine near_atTop.mpr fun C => ?_
    by_contra hc
    refine hn ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right ..), ?_⟩
    filter_upwards [ev_not.mpr hc, ha] with i hi ha t ht
    exact ((ha t ht).trans (le_of_not_ge hi)).trans (le_max_left ..)
  refine ⟨p, hm, hw, hb, ha, ?_⟩
  by_contra hn
  have he := hm.mono fun h => h.2
  obtain ⟨u, hu⟩ := short_of_not_late hn he
  obtain ⟨v, hv⟩ := hz p hm hu
  obtain ⟨a, ha⟩ := hw.finite p he hu
  exact not_tendsto_atTop_of_tendsto_nhds (ha.mul hv.norm).tendsto hb

lemma Control.quick (hc : Control s T w z)
    (ht : Late s T) (hw : Weight s w)
    {β : ℝ} (hg : Gain w s Neg.neg β)
    {Z : ℝ → E} (hZ : ∀ L : ℝ, 0 ≤ L → Near (𝓝 (Z L)) (z (s - L))) :
    Quick β Z := by
  obtain ⟨C, hC, hc⟩ := hc
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 0, hg] with L hL hg
  refine (hZ L hL).norm.le (.const _) ?_
  simp only [sub_eq_add_neg]
  filter_upwards [hg, hc, hw.one, ht.from.before ht hL] with i hg hc hone hmid
  have h := mul_le_mul_of_nonneg_right hg (norm_nonneg (z (s + -L)))
  rw [hone, one_mul, mul_right_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hc _ hmid) (Real.exp_pos _).le)

lemma extract_unit [NormedSpace ℝ E] [ProperSpace E] {x : Hy E} (hp : Ev (0 < ‖x‖)) :
    ∃ v : E, v ≠ 0 ∧ Near (𝓝 v) (‖x‖⁻¹ • x) := by
  have ha : Ev (‖‖x‖⁻¹ • x‖ = 1) := hp.mono fun he => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he), inv_mul_cancel₀ he.ne']
  obtain ⟨v, hv⟩ := exists_near_of_norm_le (ha.mono fun h => h.le)
  exact ⟨v, norm_pos_iff.mp (by rw [hv.norm.eq_of_const ha]; exact one_pos), hv⟩

namespace Peak

lemma pos (hp : Peak s T w z p) : Ev (0 < ‖z p‖) :=
  ((hp.large.ev (eventually_gt_atTop 0))).mono fun h =>
    (norm_nonneg _).lt_of_ne (by intro h0; rw [← h0, mul_zero] at h; exact lt_irrefl _ h)

variable [NormedSpace ℝ E]

lemma unit (hp : Peak s T w z p) [ProperSpace E] :
    ∃ v : E, v ≠ 0 ∧ Near (𝓝 v) (‖z p‖⁻¹ • z p) := extract_unit hp.pos

lemma quick (hp : Peak s T w z p)
    {d : ℝ → ℝ} (hm : ∀ {L : ℝ}, 0 ≤ L → Mid s T (p + d L))
    {β : ℝ} (hg : Gain w p d β)
    {a : Hy ℝ} {y : E} (hy : Near (𝓝 y) (a • z p))
    {Z : ℝ → E} (hZ : ∀ L, 0 ≤ L → Near (𝓝 (Z L)) (a • z (p + d L))) :
    Quick β Z := by
  refine ⟨‖y‖+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 0, hg] with L hL hg
  suffices ‖Z L‖ ≤ ‖y‖ * Real.exp (-(β*L)) from
    this.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le)
  refine (hZ L hL).norm.le (hy.norm.mul (.const _)) ?_
  filter_upwards [hp.top, hp.weight.pos, hm hL, hg] with i ht hw hm hg
  rw [norm_smul, norm_smul, mul_assoc]
  gcongr
  apply le_of_mul_le_mul_left _ (hw _ hm.2)
  exact (ht _ hm).trans ((mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans
    (by apply le_of_eq; ring))

lemma transmit (hp : Peak s T w z p)
    {a : Hy ℝ} {y : E} (hy : Near (𝓝 y) (a • z p)) (hy' : y ≠ 0)
    {r : ℝ} (hr : Near (𝓝 r) (w T / w p)) (hr' : 0 < r)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : F} {X : Hy F} (hx : Near (𝓝 x) (a • X)) (hx' : x ≠ 0) :
    Near atTop (w T * ‖X‖) := by
  have hy0 := norm_pos_iff.mpr hy'
  have hd : Near atTop (w p * ‖z p‖ * ((w T / w p) * (‖a • X‖ / ‖a • z p‖))) :=
    hp.large.tendsto.atTop_mul_pos (mul_pos hr' (div_pos (norm_pos_iff.mpr hx') hy0))
      (hr.mul (hx.norm.div hy.norm hy0.ne')).tendsto
  refine hd.congr ?_
  filter_upwards [hy.norm.ev_pos hy0, hp.weight.pos, hp.mid] with i hy hw hm
  have hw := hw p hm.2
  rw [norm_smul] at hy
  rw [norm_smul, norm_smul]
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hy.ne'
  field_simp

end Peak
end

namespace Peak

variable {h : Sheet} {g : Met} {P ξ : ℝ} {e f v : Phase}
    {z : Hy (ℝ → Phase)} {w : Hy (ℝ → ℝ)} {a : Hy ℝ}
    [RayAPI] [BasinAPI]

section
variable (hp : Peak s T w z p)
    (H : h.Labeling g P ξ) (he : On h g 0 e)
    (hv : Near (𝓝 v) (a • z p))
    (hz : ∀ u : ℝ, Near (𝓝 (phaseD (pRay g) 0 e u v)) (a • z (p + u)))

include hp H he hv hz

lemma horizontal (hb : Gain w p id (-(0.89*ξ))) : Horiz h 0 e v :=
  retreat H he ((hz 0).eq_of_eq hv (.of_forall (by simp only [add_zero, implies_true])))
    (hp.quick (hp.mid.after hp.late) hb hv (fun L _ => by simpa using hz L))

lemma line (hne : v ≠ 0) (hs : Shape w p ξ) :
    Horiz h 0 e v ∧ ∃ u : ℝ, Near (𝓝 u) (T - p) := by
  have hh := hp.horizontal H he hv hz hs.back
  refine ⟨hh, short_of_not_late (fun hl => ?_) (Ev.mono hp.mid fun hi => hi.1)⟩
  exact hne (slow_line H he hh Neg.neg (fun _ => Or.inl (by simp))
    (hp.quick (hp.mid.before hl) hs.ahead hv (fun _ _ => hz _)))

lemma negative (hb : Gain w p id (-(0.89*ξ))) (hw : Gain w p id (0.001*ξ)) :
    v = 0 :=
  slow_line H he (hp.horizontal H he hv hz hb) id (fun _ => .inr (sub_zero _))
    (hp.quick (hp.mid.after hp.late) hw hv (fun _ _ => hz _))
end

omit [BasinAPI] in
lemma chord (hp : Peak s T w z p)
    (H : h.Labeling g P ξ) (he : On h g 0 e) (hf : On h g 0 f)
    (hz : ∀ u : ℝ, Near (𝓝 (pRay g 0 e u - pRay g 0 f u)) (z (p + u)))
    (hne : e ≠ f) (hs : Shape w p ξ) :
    ∃ u : ℝ, Near (𝓝 u) (T - p) := by
  refine short_of_not_late (fun hl => ?_) (Ev.mono hp.mid fun hi => hi.1)
  apply hne
  apply slow_point H he hf Neg.neg (fun _ => Or.inl (by simp))
  exact hp.quick (hp.mid.before hl) hs.ahead (a := 1) (y := e - f)
    (by simpa only [one_smul, add_zero, he.self, hf.self] using hz 0)
    (fun _ _ => by simpa only [one_smul] using hz _)

end Peak

/-! ## Two weights

* Exponential with coefficient `b`, as used with strong comparison.
* Inverse square root of the multiplier along an auxiliary sheet
  ray. This will work in weak comparisons with varying rates.
-/

/-- An adequate positive gain in the direction of motion, a
strictly limited loss going back, and comparability over limited times. -/
structure Pace (w : Hy (ℝ → ℝ)) (p : Hy ℝ) (ξ : ℝ) : Prop extends Shape w p ξ where
  ratio (t : Hy ℝ) {u : ℝ} (hu : Near (𝓝 u) (t - p)) :
    ∃ r > (0 : ℝ), Near (𝓝 r) (w t / w p)

def rise (b s t : ℝ) := Real.exp (b*(s-t))

lemma rise_weight (b : ℝ) (s : Hy ℝ) : Weight s (rise b s) where
  cont := .of_forall (fun _ _ => by unfold rise; fun_prop)
  pos := .of_forall (fun _ _ => Real.exp_pos _)
  one := .of_forall (by simp [rise])
  finite t _ _ hn := by
    unfold rise
    have hn := hn.neg
    simp only [neg_sub] at hn
    exact ⟨_, ((Near.const b).mul hn).tendsto.rexp⟩

lemma rise_ahead (s p : Hy ℝ) {b d : ℝ} (hd : d ≤ b) :
    Gain (rise b s) p Neg.neg d := by
  filter_upwards [eventually_ge_atTop 0] with L hL
  refine .of_forall ?_
  intro i
  unfold rise
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hd hL]

lemma rise_back (s p : Hy ℝ) {b d : ℝ} (hd : b ≤ -d) :
    Gain (rise b s) p id d := by
  filter_upwards [eventually_ge_atTop 0] with L hL
  refine .of_forall ?_
  intro i
  unfold rise
  rw [id_eq, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hd hL]

lemma rise_pace (s p : Hy ℝ) {b ξ : ℝ} (lo : 0.001*ξ ≤ b) (hi : b ≤ 0.89*ξ) :
    Pace (rise b s) p ξ where
  ahead := rise_ahead _ _ lo
  back := rise_back _ _ (by simpa using hi)
  ratio t u hu := by
    refine ⟨_, Real.exp_pos (-b*u), ?_⟩
    have hn : Near (𝓝 (Real.exp (-b*_))) (Real.exp (-b*(t-p))) :=
      ((Near.const (-b)).mul hu).tendsto.rexp
    refine hn.congr (.of_forall ?_)
    intro i
    unfold rise
    rw [← Real.exp_sub]
    congr 1
    ring

section

variable [RayAPI] {h : Sheet} {g : Met} {P ξ : ℝ}

/-- Rates for a single graph multiplier in both time directions. -/
lemma m_notes (H : h.Labeling g P ξ) (s : ℝ) {x : V 3} (hx : rad x = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop,
      h.m g s x (s+ -L) ≤ ε * Real.exp ((-(0.9*ξ))*L) ∧
      h.m g s x (s+L) ≤ ε * Real.exp ((1.1*ξ)*L) := by
  filter_upwards [burst H.gentle.m_hi (neg_neg _).symm hε,
    burst H.gentle.m_lo (neg_mul ..) hε] with L ha hb
  refine ⟨ha _ _ _ hx (by ring), ?_⟩
  have hh := hb (s+L) (h.step g s x (s+L)) s (rad_step ..) (by ring)
  simpa only [Pi.inv_apply, H.valid.raw.m_inv, H.valid.raw.step_inv _ hx] using hh

lemma pace_of_freq (H : h.Labeling g P ξ) (s : ℝ) {x : V 3} (hx : rad x = 1)
    {w : Hy (ℝ → ℝ)} (hw : Ev (∀ t, 0 < w t))
    (hn : ∀ {u : ℝ} {t : Hy ℝ}, Near (𝓝 u) (t - p) →
      Near (𝓝 (Real.sqrt (h.m g s x (s+u)))) (w p / w t)) :
    Pace w p ξ := by
  have hg (d : ℝ → ℝ) (b β : ℝ) (hb : b < 2 * -β)
      (ha : ∀ᶠ L in atTop, h.m g s x (s+d L) ≤ 1 * Real.exp (b*L)) :
      Gain w p d β := by
    filter_upwards [ha, eventually_gt_atTop 0] with L hL hL0
    have hl : Real.sqrt (h.m g s x (s+d L)) < Real.exp (-(β*L)) := by
      rw [Real.sqrt_lt (H.valid.raw.m_pos ..).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
      apply lt_of_le_of_lt hL
      rw [one_mul, Real.exp_lt_exp]
      push_cast
      linarith only [mul_lt_mul_of_pos_right hb hL0]
    filter_upwards [(hn (near_offset p (d L))).ev_lt (.const _) hl, hw] with i hi hw
    exact (div_le_iff₀' (hw _)).mp hi.le
  have ha := m_notes H s hx one_pos
  refine {
    ahead := hg _ (-(0.9*ξ)) _ (by linarith only [H.gentle.pos]) (ha.mono fun _ => And.left)
    back := hg _ (1.1*ξ) _ (by linarith only [H.gentle.pos]) (ha.mono fun _ => And.right)
    ratio := ?_
  }
  intro t u hu
  have hr := Real.sqrt_pos_of_pos (H.valid.raw.m_pos s x (s+u))
  exact ⟨_, inv_pos.mpr hr, by simpa only [inv_div] using (hn hu).inv hr.ne'⟩

end

/-- A scalar version, for proving decay (e.g. of the multiplier,
after multiplication by a desired weight). It suffices that a
late value is beaten by an arbitrarily large factor coming from a
bounded time earlier. -/
lemma vanish {z : Hy (ℝ → ℝ)}
    (ht : Late s T)
    (hc : Ev (∀ t ∈ Icc T s, ContinuousAt z t))
    (hf : FiniteStart s T z)
    (hl : ∀ {p : Hy ℝ}, Mid s T p → Late s p → ∀ ε > (0 : ℝ),
      ∃ L ≥ (0 : ℝ), Ev (‖z p‖ ≤ ε * ‖z (p+L)‖)) :
    Near (𝓝 0) (z T) := by
  have hf' : Weight s (fun _ => 1) := by
    simpa only [show rise 0 = fun _ _ => 1 by funext s t; simp [rise]] using rise_weight 0 s
  have hz : Control s T (fun _ => 1) z := by
    by_contra hn
    obtain ⟨p, hp⟩ := choose_peak hn ht.le hf' hc hf
    obtain ⟨L, hL, hm⟩ := hl hp.mid hp.late _ one_half_pos
    obtain ⟨i, hpos, hpeak, hmid, h⟩ := (hp.pos.and
      (hp.top.and (Ev.and (hp.mid.after hp.late hL) hm))).exists
    linarith only [hpos, hpeak _ hmid, h]
  obtain ⟨C, hC, hz⟩ := hz
  simp only [one_mul] at hz
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨L, hL, hm⟩ := hl ht.to ht (ε/2/C) (by positivity)
  filter_upwards [hz, hm, ht.to.after ht hL] with i hz hm hi
  rw [dist_zero_right]
  calc
    _ ≤ ε/2/C * C := hm.trans (mul_le_mul_of_nonneg_left (hz _ hi) (by positivity))
    _ < _ := by rw [div_mul_cancel₀ _ hC.ne']; exact half_lt_self hε

/-! ## Blowups at peaks -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Hy (E → F)} {g : E → F} {o : E}
  {x y v w : Hy E} {a : Hy ℝ} {v₀ : E}

lemma blow (hf : TendsCAt 1 uf @f g o)
    (hx : Near (𝓝 o) x) (hy : Near (𝓝 o) y)
    (hv : Near (𝓝 v₀) (a • (x-y))) :
    Near (𝓝 (fderiv ℝ g o v₀)) (a • (f x - f y)) := by
  apply ((Near.const (fderiv ℝ g o)).clm_apply hv).trans_dist
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C, hC, hb⟩ := hv.bounded
  filter_upwards [hf.uf_linear hx hy (div_pos hε hC), hb] with i hi hb
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm,
      map_smul, ← smul_sub, norm_smul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) ?_
  rw [mul_left_comm, ← norm_smul]
  exact (mul_lt_mul_of_pos_left hb (div_pos hε hC)).trans_eq (div_mul_cancel₀ _ hC.ne')

lemma pushD (hf : TendsCAt 1 uf @f g o)
    (hx : Near (𝓝 o) x) (hv : Near (𝓝 v₀) (a • v)) :
    Near (𝓝 (fderiv ℝ g o v₀)) (a • fderiv ℝ f x v) := by
  simpa only [map_smul] using ((hf.fderiv_right (m := 0) (by simp)).uf_near hx).clm_apply hv

lemma blowD (hf : TendsCAt 2 uf @f g o)
    (hx : Near (𝓝 o) x) (hy : Near (𝓝 o) y)
    (hv : Near (𝓝 v₀) (a • (v-w)))
    (he : Near (𝓝 0) (‖a‖ * ‖x-y‖ * ‖v‖)) :
    Near (𝓝 (fderiv ℝ g o v₀)) (a • (fderiv ℝ f x v - fderiv ℝ f y w)) := by
  apply (pushD (hf.of_le (by decide)) hy hv).trans_dist
  have hd := hf.fderiv_right (m := 1) (by decide)
  obtain ⟨C, hc⟩ := exists_gt ‖fderiv ℝ (fderiv ℝ g) o‖
  change Tendsto _ _ _
  have he' := (Near.const C).mul he
  rw [mul_zero] at he'
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he'.tendsto
  filter_upwards [hd.uf_secant hx hy hc] with i hi
  rw [dist_eq_norm, dist_eq_norm] at hi
  rw [dist_comm, dist_eq_norm, ← smul_sub, norm_smul, map_sub,
    sub_sub_sub_cancel_right, ← sub_apply, ← mul_assoc, ← mul_assoc,
    mul_comm C ‖a‖, mul_assoc ‖a‖ C, mul_assoc ‖a‖]
  gcongr
  exact ((fderiv ℝ f x - fderiv ℝ f y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

end

/-! ## Witness on the graph

For a ray (or variation), characterize a tracking graph phase
(or horizontal vector) by fast approach. -/

section
variable (h : Sheet) (g : Met) (ξ : ℝ)

def Parallel (s : ℝ) (e f : Phase) :=
  Quick (0.001*ξ) (fun L => pRay g s e (s-L) - pRay g s f (s-L))

structure Mate (s : ℝ) (e f : Phase) : Prop where
  on : On h g s f
  tracks : Parallel g ξ s e f

structure MateD (s : ℝ) (e f v w : Phase) : Prop where
  mate : Mate h g ξ s e f
  horiz : Horiz h s f w
  tracks : Quick (0.001*ξ) (fun L => phaseD (pRay g) s e (s-L) v -
    phaseD (pRay g) s f (s-L) w)
end

section
variable {h : Sheet} {g : Met} {P ξ s : ℝ}
    {e f f' v w w' : Phase}

lemma Parallel.left (h : Parallel g ξ s e f) (h' : Parallel g ξ s e f') :
    Parallel g ξ s f f' := by
  unfold Parallel at *
  simpa only [sub_sub_sub_cancel_left] using h'.sub h

variable [RayAPI]

lemma Mate.unique (hf : Mate h g ξ s e f) (H : h.Labeling g P ξ)
    (hf' : Mate h g ξ s e f') : f = f' :=
  slow_point H hf.on hf'.on (fun L => s-L)
    (fun _ => Or.inl (by ring)) (hf.tracks.left hf'.tracks)

lemma MateD.unique (hw : MateD h g ξ s e f v w) (H : h.Labeling g P ξ)
    (hw' : MateD h g ξ s e f v w') : w = w' := by
  have hh : Horiz h s f (w-w') := by
    unfold Horiz
    rw [map_sub, hw.horiz, hw'.horiz, sub_zero]
  apply sub_eq_zero.mp
  apply slow_line H hw.mate.on hh (fun L => s-L) (fun _ => Or.inl (by ring))
  simpa only [map_sub, sub_sub_sub_cancel_left] using hw'.tracks.sub hw.tracks

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof
