module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.SharpEstimatesInMovingFrame
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Entropy


open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.LP

open Filter Set
open scoped Topology ContDiff FastVector

/-- Unpriced bound, uniform where we read derivatives. -/
def Limited {E : Type} [NormedAddCommGroup E] (s : Segment) (f : Field E) : Prop :=
  ∃ C, ∀ t ∈ Ico s.a s.b, ∀ x, ‖f t x‖ ≤ C

lemma limited {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ} {s : Segment}
    {f : Field E} (hL : 0 < L) (h : CxRPer 0 L f s.I) : Limited s f :=
  LocalizedVorticity.Passive.Entropy.bound_of_cxRPer h hL

namespace Energy

open scoped RealInnerProductSpace
open LocalizedVorticity.Passive Entropy

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {R : Room}

/-- At a proposed size A covering value and diffusion-scale gradients:
tiny flux defect j−d, mildly priced reaction g. -/
def Coercive (R : Room) (u : E) (d j : Fin 3 → E) (g : E) : Prop :=
  ∀ {A}, 1 ≤ A → ‖u‖ ≤ A → (∀ i, ‖d i‖ ≤ A) →
    (∀ i, ‖j i - d i‖ ≤ R.q ^ 4 * A) ∧ ⟪u, g⟫ ≤ 1e-10 * A ^ 2

variable {L : ℝ}

/-- Read u' as time derivative. Coercivity for div-form diffusion,
allowing also a solenoidal transport term. -/
def Slice (R : Room) (L σ : ℝ) (u u' : R3 → E) : Prop :=
  ∃ (v : R3 → R3) (J : Fin 3 → R3 → E),
    SpatiallyPeriodic 1 L v ∧ coordDivergence v = 0 ∧ (∀ i, SpatiallyPeriodic 1 L (J i)) ∧
    ∀ x, Coercive R (u x) (fun i => σ • partialDeriv i u x) (fun i => J i x)
      (u' x + advect v u x - ∑ i, σ • partialDeriv i (J i) x)

private theorem toEntropy {σ} {u u' : R3 → E} (h : Slice R L σ u u') :
    Entropy.Slice R L (1 / 2) 1 1 u u' := by
  obtain ⟨v, J, hv, hz, hJ, hj⟩ := h
  let Y (i : Fin 3) (_ : R3) := σ • (unitVec i : R3)
  have hfrozen (b : R3 → R3) : advect b (1 : R3 → ℝ) = 0 := by ext; simp [advect_eq_fderiv]
  refine ⟨v, Y, J, hv, hz, hfrozen v, fun _ => ⟨contDiff_const, fun _ _ => rfl⟩,
    fun _ => ?_, hJ,
    fun x => .inl (fun i => congrFun (hfrozen (Y i)) x), fun x _ => ?_⟩
  · ext; simp [coordDivergence, partialDeriv, Y]
  · have hy (i) (g : R3 → E) : advect (Y i) g x = σ • partialDeriv i g x := by
      simp [advect_eq_fderiv, partialDeriv, Y]
    simp_rw [hy]
    intro A ha hu hd
    obtain ⟨hf, hg⟩ := hj x ha (by simpa using hu) hd
    exact ⟨fun i => by pay [ha, hf i], by pay [ha, hg]⟩

variable {s : Segment}

-- With no diffusion there is no upper bound on the test power:
-- we can choose the entropy room as large as needed.
private lemma Slice.dry {u u' : R3 → E} (h : Slice R L 0 u u') (S : Room) :
    Slice S L 0 u u' := by
  obtain ⟨v, _, hv, hz, _, h⟩ := h
  refine ⟨v, 0, hv, hz, fun _ => ⟨contDiff_const, fun _ _ => rfl⟩, ?_⟩
  simp only [zero_smul, Finset.sum_const_zero] at *
  intro x A ha hu hd
  exact ⟨fun _ => by simp; pay [ha], (h x ha hu hd).2⟩

/-- Test at power ≍ q⁻² when log M = X and q⁻¹ = 8e6 X. -/
def scaleRoom {X M : ℝ} (hx : (2 : ℝ) ^ 2048 ≤ X) (hm : M = Real.exp X) : Room where
  q := (8e6 * X)⁻¹
  M := M
  pos := by pay [hx]
  small := by pay [hx]
  inv_le := by rw [hm]; pay [hx, Real.add_one_le_exp (X / 2)]
  slow := by
    rw [hm, ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast; pay [hx]

def bankRoom (p : TierBudgets) (i : ℕ) := scaleRoom (by pay []) (p.bond_eq i)

private lemma wide (C : ℝ) : ∃ S : Room, C ≤ S.M := by
  let X := max (2 ^ 2048) C
  refine ⟨scaleRoom (le_max_left ..) (rfl : _ = Real.exp X), (le_max_right (2 ^ 2048) _).trans ?_⟩
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp X)

/-- **No spike**, with material drift and mild reaction. -/
theorem bound {σ} {u u' : Field E} (hs : s.Good) (hL : L ∈ Icc R.M⁻¹ R.M)
    (hu : CxPer 1 L u s.I) (hu' : Limited s u') (hd : HasDtR u u' s.I)
    (hi : ∀ x, ‖u s.a x‖ ≤ 1 / 4)
    (hg : σ ≠ 0 → ∀ t ∈ Ico s.a s.b, ∀ y, ‖fderiv ℝ (u t) y‖ ≤ R.M ^ 2048)
    (hb : ∀ t ∈ Ico s.a s.b, Slice R L σ (u t) (u' t)) :
    ∀ t ∈ s.I, ∀ x, ‖u t x‖ ≤ 1 := by
  intro t ht x
  rcases hs.le.eq_or_lt with he | hlt
  · have : t = s.a := le_antisymm (by rw [he]; exact ht.2) ht.1
    rw [this]; pay [hi x]
  -- Suffices to work at any time before the right endpoint.
  change ‖u t x‖ ∈ Iic 1
  have hc := ((hd x).cont t ht).norm.mono Ico_subset_Icc_self
  refine closure_minimal ?_ isClosed_Iic
    (hc.mem_closure_image (by rw [closure_Ico hlt.ne]; exact ht))
  rintro _ ⟨r, hr, rfl⟩
  have hr' := Ico_subset_Icc_self hr
  have hc' : SpatiallyPeriodic 1 L (1 : R3 → ℝ) := ⟨contDiff_const, fun _ _ => rfl⟩
  have hz : Budget s.a s.b (fun _ => 1) := by
    refine ⟨fun _ _ => le_rfl, id, fun _ => 1, continuousOn_id,
      fun t ht => ⟨hs.lo.trans ht.1, ht.2.trans (hs.hi.trans (by norm_num))⟩,
      fun t _ => ⟨hasDerivAt_id t, by norm_num⟩⟩
  -- Choose the test power. In the inviscid case,
  -- since there's no flux we can choose as large as needed
  -- to make the gradient condition free.
  have : ∃ S : Room, L ∈ Icc S.M⁻¹ S.M ∧
      (∀ t ∈ Ico s.a s.b, Slice S L σ (u t) (u' t)) ∧
      ∀ y, ‖fderiv ℝ (u r) y‖ ≤ S.M ^ 2048 := by
    by_cases e : σ ≠ 0
    · exact ⟨R, hL, hb, hg e _ hr⟩
    push Not at e; subst σ
    have hp := (inv_pos.mpr R.M_pos).trans_le hL.1
    obtain ⟨S, hS⟩ := wide (max R.M (bcNorm 1 (u r)))
    exact ⟨S, ⟨by pay [hS, hL.1], by pay [hS, hL.2]⟩,
      fun _ hu => (hb _ hu).dry _, fun y => by
        pay [hS, ((hu.slice _ hr').jetOn hp y trivial).fderiv_le one_pos le_rfl]⟩
  obtain ⟨S, hL', hb', hg'⟩ := this
  exact (no_spike hL' ⟨by pay, le_rfl⟩ hu hu' hd hz hc' (fun _ => ⟨zero_le_one, le_rfl⟩)
    (fun t ht => toEntropy (hb' t (Ioo_subset_Ico_self ht)))
    (fun y _ => (hi y).trans (by norm_num))
    hr' (fun y _ => hg' y) (x := x) (fun _ _ => rfl)).le

end Energy

/-! ## Pointwise directional derivative and time paths -/

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {L t : ℝ} {x : R3} {s : Segment} {f f' g : Field E} {u : Field F}

structure Reads (f : Field E) (t : ℝ) (x : R3) : Prop where
  space : DifferentiableAt ℝ (f t) x
  time : DifferentiableWithinAt ℝ (fun a => f a x) (Ici t) t

/-- Formal linear combination of right and spatial derivatives. -/
def sweep (f : Field E) (t : ℝ) (x : R3) (c : ℝ) (v : R3) :=
  c • derivWithin (fun a => f a x) (Ici t) t + fderiv ℝ (f t) x v

lemma sweep_const (z : E) (t x c v) :
    sweep (fun _ _ => z) t x c v = 0 := by simp [sweep]

lemma sweep_pd (f : Field E) (t x i) :
    sweep f t x 0 (unitVec i) = partialDeriv i (f t) x := by
  simp [sweep, partialDeriv]

lemma swept (hf : HasDtR f f' s.I) (ht : t ∈ Ico s.a s.b) (v : R3 → R3) (x) :
    sweep f t x 1 (v x) = f' t x + advect v (f t) x := by
  rw [advect_eq_fderiv, sweep, one_smul, ((hf x).right ht).derivWithin (uniqueDiffWithinAt_Ici _)]

lemma Reads.prod (hf : Reads f t x) (hu : Reads u t x) :
    Reads (fun a y => (f a y, u a y)) t x :=
  ⟨hf.space.prodMk hu.space, hf.time.prodMk hu.time⟩

lemma sweep_comp (hf : Reads f t x) {A : E → F} {A' : E →L[ℝ] F}
    (h : HasFDerivAt A A' (f t x)) (c v) :
    sweep (fun a y => A (f a y)) t x c v = A' (sweep f t x c v) := by
  unfold sweep
  have hd := (h.comp_hasDerivWithinAt t hf.time.hasDerivWithinAt).derivWithin
    (uniqueDiffWithinAt_Ici t)
  have hs := (h.comp x hf.space.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd hs
  rw [hd, hs, map_add, map_smul]
  rfl

lemma sweep_map (hf : Reads f t x) (A : E →L[ℝ] F) (c v) :
    sweep (fun a y => A (f a y)) t x c v = A (sweep f t x c v) :=
  sweep_comp hf A.hasFDerivAt c v

lemma sweep_prod (hf : Reads f t x) (hu : Reads u t x) (c v) :
    sweep (fun a y => (f a y, u a y)) t x c v = (sweep f t x c v, sweep u t x c v) :=
  Prod.ext (sweep_map (hf.prod hu) (.fst ..) c v).symm
    (sweep_map (hf.prod hu) (.snd ..) c v).symm

lemma sweep_bilin (hf : Reads f t x) (hu : Reads u t x) (A : E →L[ℝ] F →L[ℝ] G) (c v) :
    sweep (fun a y => A (f a y) (u a y)) t x c v =
      A (sweep f t x c v) (u t x) + A (f t x) (sweep u t x c v) := by
  refine (sweep_comp (hf.prod hu) (A.isBoundedBilinearMap.hasFDerivAt _) c v).trans ?_
  rw [sweep_prod hf hu]
  exact add_comm _ _

/-- Enough regularity for the entropy test; composes. -/
structure Track (s : Segment) (L : ℝ) (f : Field E) : Prop where
  reg : CxPer 1 L f s.I
  evolves : ∃ f' : Field E, Limited s f' ∧ HasDtR f f' s.I

lemma Track.read (hf : Track s L f) (ht : t ∈ Ico s.a s.b) (x) : Reads f t x := by
  obtain ⟨_, _, hd⟩ := hf.evolves
  exact ⟨(hf.reg.slice t (Ico_subset_Icc_self ht)).smooth.differentiable one_ne_zero x,
    ((hd x).right ht).differentiableWithinAt⟩

omit [NormedSpace ℝ E] in
lemma Limited.add (hf : Limited s f) (hg : Limited s g) : Limited s (f + g) :=
  have ⟨a, ha⟩ := hf
  have ⟨b, hb⟩ := hg
  ⟨a + b, fun t ht x => (norm_add_le ..).trans (add_le_add (ha t ht x) (hb t ht x))⟩

lemma Limited.app {m : Field (E →L[ℝ] F)} (hm : Limited s m) (hf : Limited s f) :
    Limited s (fun t x => m t x (f t x)) :=
  have ⟨a, ha⟩ := hm
  have ⟨b, hb⟩ := hf
  ⟨a * b, fun t ht x => by pay [ha t ht x, hb t ht x]⟩

lemma Track.add (hf : Track s L f) (hg : Track s L g) :
    Track s L (f + g) := by
  obtain ⟨_, hf', hd⟩ := hf.evolves
  obtain ⟨_, hg', he⟩ := hg.evolves
  exact ⟨hf.reg.add hg.reg, _, hf'.add hg', hd.add he⟩

lemma Track.comp (hf : Track s L f) (hL : 0 < L) {A : E → F} (h : ContDiff ℝ 1 A) :
    Track s L (fun t x => A (f t x)) := by
  obtain ⟨_, hf', hd⟩ := hf.evolves
  have hc : CxPer 1 L (fun t x => A (f t x)) s.I :=
    ⟨hf.reg.toSpatialContDiffOn.postcomp _ h, fun t ht i x => by rw [hf.reg.per t ht]⟩
  have hdA : CxPer 0 L (fun t x => fderiv ℝ A (f t x)) s.I :=
    ⟨(hf.reg.of_le zero_le_one).toSpatialContDiffOn.postcomp _ (h.fderiv_right (by simp)),
      fun t ht i x => by rw [hf.reg.per t ht]⟩
  refine ⟨hc, _, (limited hL (hdA.cxRPer hL isCompact_Icc)).app hf',
    fun x => ⟨hc.continuousOn_apply x, fun t ht => ?_⟩⟩
  exact (h.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivWithinAt t
    ((hd x).deriv t ht)

lemma Track.map (hf : Track s L f) (hL : 0 < L) (A : E →L[ℝ] F) :
    Track s L (fun t x => A (f t x)) :=
  hf.comp hL A.contDiff

lemma Track.prod (hf : Track s L f) (hu : Track s L u) (hL : 0 < L) :
    Track s L (fun t x => (f t x, u t x)) := by
  convert (hf.map hL (.inl ℝ E F)).add (hu.map hL (.inr ℝ E F)) using 1
  ext <;> simp

lemma Track.bilin (hf : Track s L f) (hu : Track s L u) (hL : 0 < L)
    (A : E →L[ℝ] F →L[ℝ] G) :
    Track s L (fun t x => A (f t x) (u t x)) :=
  (hf.prod hu hL).comp hL A.isBoundedBilinearMap.contDiff

end

/-! ## Pair energy -/

namespace Energy

open scoped RealInnerProductSpace
open LocalizedVorticity.Passive

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Row budget: compare at any provisional amplitude A covering fields
and diffusion-scale gradients. Reaction is dissipative up to a small
fraction of A. -/
structure Budget (R : Room) (σ : ℝ) (f : Field E) (J : Fin 3 → R3 → E)
    (t : ℝ) (x v : R3) (A : ℝ) : Prop where
  flux (i) : ‖J i x - σ • partialDeriv i (f t) x‖ ≤ R.q ^ 5 * A
  reaction :
    ⟪f t x, sweep f t x 1 v - ∑ i, σ • partialDeriv i (J i) x⟫ ≤ 1e-12 * A ^ 2

structure Amplitude (σ : ℝ) (f : Field E) (t : ℝ) (x : R3) (A : ℝ) : Prop where
  field : ‖f t x‖ ≤ A
  grad (i) : ‖σ • partialDeriv i (f t) x‖ ≤ A

/-- Coercivity for a pair of rows, allowing small cross-coupling. -/
def BudgetPair (R : Room) (L σ : ℝ) (f g : Field E) (t : ℝ) : Prop :=
  ∃ (v : R3 → R3) (J K : Fin 3 → R3 → E),
    SpatiallyPeriodic 1 L v ∧ coordDivergence v = 0 ∧
    (∀ i, SpatiallyPeriodic 1 L (J i)) ∧ (∀ i, SpatiallyPeriodic 1 L (K i)) ∧
    (∀ x A, 1 ≤ A → Amplitude σ f t x A → Amplitude σ g t x A →
      Budget R σ f J t x (v x) A ∧ Budget R σ g K t x (v x) A)

structure Admitted (R : Room) (s : Segment) (L σ : ℝ) (f : Field E) : Prop where
  track : Track s L f
  initial (x) : ‖f s.a x‖ ≤ 1 / 8
  crude : σ ≠ 0 → ∀ t ∈ Ico s.a s.b, ∀ x i, ‖partialDeriv i (f t) x‖ ≤ R.M

private def stack (x y : E) : WithLp 2 (E × E) := .toLp 2 (x, y)

omit [InnerProductSpace ℝ E] in
@[local trop_rule] private lemma norm_stack (x y : E) :
    Tropical.Trop.Trigger ‖stack x y‖ (‖stack x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  WithLp.prod_norm_sq_eq_of_L2 (stack x y)

private lemma sweep_stack {f g : Field E} {t x}
    (hf : Reads f t x) (hg : Reads g t x) (c v) :
    sweep (fun t x => stack (f t x) (g t x)) t x c v =
      stack (sweep f t x c v) (sweep g t x c v) :=
  (sweep_map (hf.prod hg)
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap c v).trans
    (by rw [sweep_prod hf hg]; rfl)

variable {R : Room} {s : Segment} {L σ : ℝ} {f g : Field E}

private lemma per_stack {f g : R3 → E}
    (hf : SpatiallyPeriodic 1 L f) (hg : SpatiallyPeriodic 1 L g) :
    SpatiallyPeriodic 1 L (fun x => stack (f x) (g x)) :=
  ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.contDiff.comp
    (hf.smooth.prodMk hg.smooth),
    fun i x => by rw [hf.per, hg.per]⟩

private lemma pd_stack {f g : R3 → E}
    (hf : SpatiallyPeriodic 1 L f) (hg : SpatiallyPeriodic 1 L g) (i x) :
    partialDeriv i (fun y => stack (f y) (g y)) x = stack
      (partialDeriv i f x) (partialDeriv i g x) := by
  have hp := ((hf.smooth.differentiable one_ne_zero x).hasFDerivAt.prodMk
    (hg.smooth.differentiable one_ne_zero x).hasFDerivAt)
  have hd := ((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.hasFDerivAt.comp x hp).fderiv
  exact DFunLike.congr_fun hd (unitVec i)

private lemma smul_stack (a : ℝ) (x y : E) :
    a • stack x y = stack (a • x) (a • y) := rfl

omit [InnerProductSpace ℝ E] in
private lemma sub_stack (x y x' y' : E) :
    stack x y - stack x' y' = stack (x - x') (y - y') := rfl

omit [InnerProductSpace ℝ E] in
private lemma sum_stack (f g : Fin 3 → E) :
    ∑ i, stack (f i) (g i) = stack (∑ i, f i) (∑ i, g i) := by
  simp only [Fin.sum_univ_three]
  rfl

private lemma pair_slice {t} {u' : Field (WithLp 2 (E × E))}
    (hf : Track s L f) (hg : Track s L g)
    (hd : HasDtR (fun t x => stack (f t x) (g t x)) u' s.I)
    (ht : t ∈ Ico s.a s.b) (hb : BudgetPair R L σ f g t) :
    Slice R L σ (fun x => stack (f t x) (g t x)) (u' t) := by
  obtain ⟨v, J, K, hv, hz, hJ, hK, h⟩ := hb
  refine ⟨v, fun i x => stack (J i x) (K i x), hv, hz,
    fun i => per_stack (hJ i) (hK i), fun x => ?_⟩
  have ht' := Ico_subset_Icc_self ht
  rw [← swept hd ht v, sweep_stack (hf.read ht x) (hg.read ht x)]
  simp_rw [pd_stack (hJ _) (hK _), pd_stack (hf.reg.slice _ ht') (hg.reg.slice _ ht'),
    smul_stack, sum_stack, sub_stack]
  intro A ha hu hd'
  obtain ⟨hf', hg'⟩ := h x A ha
    ⟨by pay [hu], fun i => by pay [hd' i]⟩
    ⟨by pay [hu], fun i => by pay [hd' i]⟩
  refine ⟨fun i => ?_, ?_⟩
  · rw [sub_stack]; pay [ha, hf'.flux i, hg'.flux i]
  · rw [WithLp.prod_inner_apply]
    exact (add_le_add hf'.reaction hg'.reaction).trans (by pay [ha])

/-- Pair energy estimate, used for sharp frame transport and also
to gain derivatives in the viscous setting. -/
theorem pair_bound (hs : s.Good) (hL : L ∈ Icc R.M⁻¹ R.M)
    (hf : Admitted R s L σ f) (hg : Admitted R s L σ g)
    (hb : ∀ t ∈ Ico s.a s.b, BudgetPair R L σ f g t) :
    ∀ t ∈ s.I, ∀ x, ‖f t x‖ ≤ 1 ∧ ‖g t x‖ ≤ 1 := by
  have hLp := (inv_pos.mpr R.M_pos).trans_le hL.1
  have hu : Track s L (fun t x => stack (f t x) (g t x)) :=
    (hf.track.prod hg.track hLp).map hLp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap
  obtain ⟨_, hu', hd⟩ := hu.evolves
  intro t ht x
  suffices ‖stack (f t x) (g t x)‖ ≤ 1 by constructor <;> pay [this]
  refine bound hs hL hu.reg hu' hd (fun y => by pay [hf.initial y, hg.initial y]) ?_
    (fun t h => pair_slice hf.track hg.track hd h (hb t h)) t ht x
  intro wet t ht x
  refine ContinuousLinearMap.opNorm_le_bound _ (by pay []) fun v => ?_
  rw [← advect_eq_fderiv (fun _ => v)]
  have ht' := Ico_subset_Icc_self ht
  simp_rw [advect, pd_stack (hf.track.reg.slice _ ht') (hg.track.reg.slice _ ht')]
  refine le_trans (norm_sum_le_of_le _ (n := fun _ => 2 * R.M * ‖v‖)
    fun i _ => by pay [hf.crude wet t ht x i, hg.crude wet t ht x i, PiLp.norm_apply_le v i]) ?_
  simp only [Fin.sum_univ_three]; pay []

end Energy

end VorticityPreparation.LayerGeneration.Phys.LP

end

end OAI.MathematicalPhysics.NavierStokes
