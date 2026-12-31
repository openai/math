module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Edge.LinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamFT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPrincipal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinElementary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import Mathlib.MeasureTheory.Group.Integral

/-!
# Resolution into parabolic bands

The model (selected principal contribution) reconstructs the source modulo
a slow term. This uses a compact Fourier reconstruction in the displacement.
The non-selected cones of bands above the working cap see negligible input
because there are no fast tangential frequencies in the source.
We also estimate the defect upon applying the wave *principal* part to a
band parametrix.

We lift this through the grade decomposition and prove the Edge-step claims.
Besides the principal contribution this includes the grade-sensitive
contraction estimate and Taylor subtraction on axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Edge

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

open scoped Dominance Price

open Filter MeasureTheory
open scoped Topology
open Torus (ft ift cvol)

structure Bump (f : X 4 → ℂ) : Prop where
  cont : Continuous f
  supp : HasCompactSupport f

lemma Bump.integrable {f : X 4 → ℂ} (h : Bump f) : Integrable f :=
  h.cont.integrable_of_hasCompactSupport h.supp

lemma Bump.mul {f g : X 4 → ℂ} (hf : Bump f) (hg : Continuous g) : Bump (fun ξ ↦ f ξ * g ξ) :=
  ⟨hf.cont.mul hg, hf.supp.mul_right⟩

/-! ## Fourier realization -/

/-- Source localized in a window about x. -/
def lens (s : Span) (f : X 4 → ℂ) (x y : X 4) :=
  spatial s (-y) * f (x+y)

lemma lens_zero (s : Span) (f : X 4 → ℂ) (x : X 4) : lens s f x 0 = f x := by
  obtain ⟨_, h, k⟩ := lowBall_eq_one 4
  simp [lens, spatial, k 0 (by simpa using h.le)]

section
variable {s : Span} {x : X 4} {f : X 4 → ℂ} {b : Symbol}
  (hf : Bump (lens s f x)) (hb : Bump (b x))
include hf hb

lemma trial_fourier (v : X 4) :
    trials s b f x (0, v) = ift (fun ξ ↦ b x ξ * ft (lens s f x) ξ) v := by
  unfold trials
  rw [← integral_add_left_eq_self _ x]
  simp only [add_zero, add_sub_add_left_eq_sub, sub_add_cancel_left]
  exact (Torus.ift_mul_ft hb.integrable hf.integrable v).symm

lemma op_fourier : op (spatial s) b f x = cvol 4 • ∫ ξ, b x ξ * ft (lens s f x) ξ := by
  simpa [show ((0, 0) : Pair) = 0 from rfl, trials_origin, ift, Torus.wave_zero]
    using trial_fourier hf hb 0

end

lemma param_contract {s : Span} {a : X 4 → Mat 4} {f : X 4 → ℂ} {m : ℝ} {x : X 4}
    (hf : Bump (lens s f x)) (hp : Bump (param s a m x)) (hb : Bump (mainTerm s a m x)) :
    ∑ i, ∑ j, a x i j • pds [i, j] (fun v ↦ trials s (param s a m) f x (0, v)) 0 =
      op (spatial s) (mainTerm s a m) f x := by
  have h := hp.mul (Torus.continuous_ft hf.integrable)
  rw [funext (trial_fourier hf hp), Torus.principal_ift _ h.cont h.supp, op_fourier hf hb]
  simp [ift, Torus.wave_zero, Complex.real_smul, mainTerm, prin, mul_assoc]

open Box

variable {P E ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Test ι} {p : ℋ P} {x : ℋ (X 4)} {M : ℋ ℝ} {L : ℋ (P → Lin E)}
  {A : ℋ (X 4 → ℝ)} {f : ℋ (P → X 4 → ℂ)} {i : Fin 3}

omit [Fintype ι] in
private lemma double {K : Scale} {D : Box K ι} {I J : Type} [Fintype I] [Fintype J]
    {f : ℋ (I → J → D.E → E)} {s : ℋ ℝ} (h : ∀ i j, D.S (f i j) s) :
    D.S (fun z ↦ ∑ i, ∑ j, f i j z) s :=
  .sum _ fun i _ ↦ .sum _ fun j _ ↦ h i j

/-! ## Localized Fourier multipliers -/

section
variable {K : Scale}

/-- A jointly smooth, locally compactly supported family. -/
structure LocalBump (D : Box K ι) (g : ℋ (D.E → X 4 → ℂ)) : Prop where
  reg (t : ℋ (X 4)) : UCAt ⊤ (Function.uncurry g) (D.x, t)
  compact : Ev (∃ U, IsCompact U ∧ ∀ᶠ z in 𝓝 D.x, Function.support (g z) ⊆ U)

omit [Fintype ι]
namespace LocalBump
variable {D : Box K ι} {g h : ℋ (D.E → X 4 → ℂ)}

lemma sub (hg : LocalBump D g) (hh : LocalBump D h) :
    LocalBump D (fun z t ↦ g z t - h z t) where
  reg t := by
    simp only [sub_eq_add_neg]
    exact (hg.reg t).add (hh.reg t).neg
  compact := by
    evt [hg.compact, hh.compact] with a b
    obtain ⟨U, hU, a⟩ := a
    obtain ⟨V, hV, b⟩ := b
    exact ⟨_, hU.union hV, (a.and b).mono fun z hz ↦
      (Function.support_sub ..).trans (Set.union_subset_union hz.1 hz.2)⟩

lemma bump (hg : LocalBump D g) : D.Near (fun z ↦ Bump (g z)) := by
  obtain ⟨U, hu⟩ := Ev.exists_iff.mp hg.compact
  obtain ⟨hc, hs⟩ := Ev.and_iff.mp hu
  have ct : D.Near (fun z ↦ ∀ t ∈ U, CAt 0 (g z) t) :=
    D.near_compact (p := fun z t ↦ CAt 0 (g z) t) 0 hc fun t _ ↦
      D.near_slice 0 _ (f := Function.uncurry g) (hg.reg t)
  evt [ct, hc, hs]
  filter_upwards [ct, hs] with z cz sz
  refine ⟨continuous_iff_continuousAt.mpr (fun (t : X 4) ↦ ?_),
    HasCompactSupport.of_support_subset_isCompact (f := g z) hc sz⟩
  by_cases h : t ∈ U
  · exact (cz t h).continuousAt
  · apply continuousAt_const (y := 0) |>.congr_of_eventuallyEq
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h] with y hy
    exact not_not.mp fun n ↦ hy (sz n)

end LocalBump

/-- Output o realized by frequency pairing against window g with multiplier b. -/
structure Rep (D : Box K ι) (g b : ℋ (D.E → X 4 → ℂ)) (o : ℋ (D.E → ℂ)) : Prop where
  window : LocalBump D g
  cut : LocalBump D b
  cost (t : ℋ (X 4)) : D.S (fun z ↦ b z t) 1
  formula : D.Near (fun z ↦ o z = cvol 4 • ∫ t, b z t * ft (g z) t)

namespace Rep
variable {D : Box K ι} {g b b' : ℋ (D.E → X 4 → ℂ)} {o o' : ℋ (D.E → ℂ)}
  (r : Rep D g b o)
include r

lemma int : D.Near (fun z ↦ Integrable (fun t ↦ b z t * ft (g z) t)) := by
  apply (r.window.bump.and r.cut.bump).imp
  evt []
  exact fun z h ↦ (h.2.mul (Torus.continuous_ft h.1.integrable)).integrable

lemma sub (r' : Rep D g b' o') :
    Rep D g (fun z t ↦ b z t - b' z t) (fun z ↦ o z - o' z) where
  window := r.window
  cut := r.cut.sub r'.cut
  cost t := (r.cost t).sub (r'.cost t)
  formula := by
    evt [r.formula, r'.formula, r.int, r'.int] with h k i j
    filter_upwards [h, k, i, j] with z h k i j
    simp only [h, k, sub_mul, integral_sub i j, smul_sub]

lemma reconstruct (c : ℋ (X 4)) (hc : Ev (∀ j, 0 < c j))
    (hw : ∀ j, K.g.Dom (1 : ℋ ℝ) (c j))
    (supp : D.Near (fun z ↦ ∀ t, g z t ≠ 0 → ∀ j, |t j| ≤ 1))
    {s : ℋ ℝ} (sym : ∀ t : ℋ (X 4), (D.more t c).S (Function.uncurry g) s)
    (N : ℋ ℝ) (pos : Ev (0 < N)) (hi : ¬ K.g.Dom N 1)
    (eq : ∀ ξ : ℋ (X 4), Ev (∀ j, |ξ j| ≤ N * c j) → D.Near (fun z ↦ b z ξ = 1)) :
    D.Tiny (fun z ↦ o z - g z 0) (s * ∏ j, c j) := by
  apply Tiny.decay N hi
  intro n
  have k := Torus.sym_cut_ft (f := Function.uncurry g) (χ := Function.uncurry b)
    (fun _ ↦ 1) c (.all fun _ ↦ zero_lt_one) hc
    (fun j ↦ by simpa using hw j) supp sym pos r.cut.reg
    r.cut.compact r.cost (Ev.forall_iff.mpr fun ξ ↦ Ev.imp_iff.mpr (eq ξ)) n
  simp only [Function.uncurry, Finset.prod_const_one, mul_one] at k
  refine (k.neg.mono (by dominance only)).congr ?_
  evt [r.formula] with h
  filter_upwards [h] with z hz
  rw [hz, neg_sub]

end Rep
end

abbrev lab (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) := chart T p x (T.s.core T.R)

lemma lab_soft (v : T.Valid) (hx : T.In x) : (lab T p x).Map (soft T p x) (fun z ↦ z) :=
  (soft T p x).pay _ (by
    rintro (j | j)
    · exact .refl
    · change T.K.g.Dom (T.s.slow _ _ j) (T.s.core _ j)
      dominance only [v.caps hx.time j])

/-! ## Displacement lens -/

section
variable (v : T.Valid) (hx : T.In x) (hf : Input T p A i f)
include v

omit [Fintype ι] in
private lemma lens_supp : Ev (∀ (h : X 4 → ℂ) x t, lens T.s h x t ≠ 0 → ‖t‖ ≤ radius T.s) := by
  evt [radius_pos v, spatial_supp v] with hp hs
  intro h x t n
  by_contra! k
  exact n (by simp [lens, hs (-t) (by rw [norm_neg]; price only [hp, k])])

include hx hf

private lemma lens_sym (n : ℕ) (t : ℋ (X 4)) :
    ((lab T p x).more t (T.s.core T.R)).S
      (fun z ↦ lens T.s (f z.1.1) z.1.2 z.2)
      (baseSize T A x n * T.s.ℓ⁻¹ ^ 2) := by
  let B := lab T p x
  let D := B.more t (T.s.core T.R)
  by_cases h : Ev (‖t‖ ≤ radius T.s)
  · have c : Close T x (x+t) := h.mono fun h ↦ by simpa using h
    have m := (B.drop t (T.s.core T.R)).thenMap ((root T p (x 3)).drop ..)
    have d (j) : D.D (fun z ↦ (z.1.2 + z.2) j) (T.s.core T.R j)⁻¹ := by
      refine Gauge.Drift.add ?_ (B.fresh_coord j (by dominance only [v.core j]))
      exact (B.drop ..).pullD ((root T p (x 3)).fresh_coord j (by dominance only [v.core j]))
    have k : D.S (fun z ↦ f z.1.1 (z.1.2 + z.2))
        (baseSize T A x n * harsh T.s T.R (x+t) i) :=
      hf.sample v hx c (Ev.all rfl) m (by evt []; exact continuousAt_fst.snd.add continuousAt_snd)
        (fun hy j ↦ (d j).mono (by dominance only [v.core j, v.caps hy.time j])) n
    have w : D.S (fun z ↦ spatial T.s (-z.2)) 1 :=
      spatial_sym v (B.fresh_d (fun j ↦ by dominance only [v.core j, v.sep])).neg
    exact ((w.clm Complex.ofRealCLM).mul k).mono
      (by dominance only [harsh_bound v (x+t) i])
  · apply Gauge.Sym.zero.congr
    evt [Ev.not_iff.mpr h, lens_supp v] with ht hs
    filter_upwards [continuousAt_snd.norm.eventually (lt_mem_nhds (lt_of_not_ge ht))]
      with z hz
    by_contra k
    exact hz.not_ge (hs _ _ _ k)

lemma lens_local :
    LocalBump (lab T p x) (fun z ↦ lens T.s (f z.1) z.2) where
  reg t := (lens_sym v hx hf 0 t).uc
  compact := by
    evt [lens_supp v] with hs
    refine ⟨_, isCompact_closedBall 0 (radius T.s), .of_forall fun _ _ h ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hs _ _ _ h

end

abbrev Realizes (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (f : ℋ (P → X 4 → ℂ)) :=
  Rep (lab T p x) (fun z ↦ lens T.s (f z.1) z.2)

namespace Tile
variable (S : Site T x M) {b : ℋ (P → Symbol)} {s : ℋ ℝ}
include S

private lemma rest : (lab T p x).Map (knob T p x) (fun z ↦ (z, 0)) :=
  (lab_soft S.v S.loc).thenMap (seat_insert ..)

lemma joint (hb : Tile T p x M b s) (ξ : ℋ (X 4)) :
    ((lab T p x).more ξ (α T.s x M)⁻¹).S (fun z ↦ b z.1.1 z.1.2 z.2) s := by
  simpa only [turn, add_zero] using ((rest S).more _ _).pull (hb.sym ξ)

lemma localized (hb : Tile T p x M b s) :
    LocalBump (lab T p x) (fun z ↦ b z.1 z.2) where
  reg t := (hb.joint S t).uc
  compact := by
    have h := (rest S).pullNear hb.supp
    simp only [add_zero] at h
    evt [h]
    refine ⟨_, isCompact_closedBall 0 ‖α T.s x M‖, ?_⟩
    filter_upwards [h] with z hz ξ hn
    rw [Metric.mem_closedBall, dist_zero_right, (pi_norm_le_iff_of_nonneg (norm_nonneg _))]
    exact fun j ↦ (hz _ hn j).trans ((le_abs_self _).trans (norm_le_pi_norm (α T.s x M) j))

lemma realizes (hb : Tile T p x M b 1) (hf : Input T p A i f) :
    Realizes T p x f (fun z ↦ b z.1 z.2)
      (fun z ↦ op (spatial T.s) (b z.1) (f z.1) z.2) where
  window := lens_local S.v S.loc hf
  cut := hb.localized S
  cost t := ((lab T p x).insert ..).pull (hb.joint S t)
  formula := by
    evt [(lens_local S.v S.loc hf).bump, (hb.localized S).bump] with h k
    exact (h.and k).mono fun z hz ↦ op_fourier hz.1 hz.2

end Tile

/-- Reconstruct by any realized multiplier equal to 1 on a power-enlarged box.
In the Fourier step we use core costs, but smallness survives restoring slow costs. -/
lemma high_cut (v : T.Valid) (hx : T.In x) (hf : Input T p A i f)
    {b : ℋ (P × X 4 → X 4 → ℂ)} {o : ℋ (P × X 4 → ℂ)}
    (r : Realizes T p x f b o)
    (N : ℋ ℝ) (pos : Ev (0 < N)) (hi : ¬ T.K.g.Dom N 1)
    (eq : ∀ ξ : ℋ (X 4), Ev (∀ j, |ξ j| ≤ N * T.s.core T.R j) →
      (soft T p x).Near (fun z ↦ b z ξ = 1))
    (n : ℕ) :
    (soft T p x).Tiny (fun z ↦ o z - f z.1 z.2) (baseSize T A x n) := by
  have supp : (lab T p x).Near (fun z ↦ ∀ t, lens T.s (f z.1) z.2 t ≠ 0 → ∀ j, |t j| ≤ 1) := by
    have hr : Ev (radius T.s ≤ 1) := by dominance only [v.sep]
    evt [hr, lens_supp v] with hr hs
    exact .of_forall fun z t ht j ↦ (norm_le_pi_norm t j).trans ((hs _ _ _ ht).trans hr)
  have cut := r.reconstruct (T.s.core T.R)
    (Ev.forall_finite.mpr fun j ↦ (v.core j).1)
    (fun j ↦ by dominance only [v.core j, v.sep]) supp (lens_sym v hx hf n) N pos hi eq
  simp only [lens_zero] at cut
  have h : (lab T p x).Tiny (fun z ↦ o z - f z.1 z.2) (baseSize T A x n) := by
    apply cut.relax (T.s.ℓ⁻¹ ^ 6) (by dominance only [v.sep])
    simp only [Fin.prod_univ_four]
    dominance +defeq only [v.sep, v.core 0, v.core 1, v.core 2, v.core 3]
  have m : ((soft T p x).up T.s.ℓ⁻¹).Map (lab T p x) (fun z ↦ z) :=
    (lab T p x).pay _ (by
      rintro (j | j)
      · change T.K.g.Dom (T.w _ j) (_ * T.w _ j)
        dominance only [v.sep]
      · change T.K.g.Dom (T.s.core _ j) (_ * T.s.slow _ _ j)
        dominance only [v.sep, v.core j, v.caps hx.time j])
  exact Tiny.down _ (by dominance only [v.sep]) (m.pullTiny h)

/-! ## Complementary bands -/

omit [Fintype ι] in
lemma ladder (v : T.Valid) {D : Box T.K ι} {F : ℋ (D.E → ℝ → E)} {r : ℋ ℝ}
    (h : ∀ M : ℋ ℝ, Band T M → D.S (fun z ↦ F z M) r) :
    D.S (fun z ↦ ∑ j ∈ Finset.range (nb T.s), F z (freq T.s j)) r := by
  apply (Gauge.sym_finsetSum_card (f := fun z j ↦ F z (freq T.s j)) _
    (fun j _ ↦ h _ (freq_band v j))).mono
  simp only [Finset.card_range]
  dominance only [nb_price v]

section
variable (s : Span) (m : ℝ)

def round : Symbol := fun y ξ ↦ disc s m y ξ
def part (f : X 4 → ℂ) := op (spatial s) (round s m) f

def select (a : X 4 → Mat 4) (f : X 4 → ℂ) :=
  op (spatial s) (mainTerm s a m) f

def reject (a : X 4 → Mat 4) (f : X 4 → ℂ) (x : X 4) :=
  part s (m*2) f x - part s m f x - select s m a f x

lemma telescope (a : X 4 → Mat 4) (f : X 4 → ℂ) (x : X 4) :
    model s a f x - f x =
    (part s (high s) f x - f x) - part s (freq s 0) f x -
      (∑ j ∈ Finset.range (nb s), reject s (freq s j) a f x) := by
  unfold reject
  rw [Finset.sum_sub_distrib]
  simp only [← freq_next]
  rw [Finset.sum_range_sub (fun j ↦ part s (freq s j) f x)]
  unfold model select high
  abel

end

section
variable (hf : Input T p A i f) (n : ℕ)
include hf

private lemma part_rep (S : Site T x M) :
    Realizes T p x f (fun z ↦ round T.s M z.2) (fun z ↦ part T.s M (f z.1) z.2) :=
  S.disc_tile.realizes S hf

private lemma last_rep (v : T.Valid) (hx : T.In x) :
    Realizes T p x f (fun z ↦ round T.s (high T.s) z.2)
      (fun z ↦ part T.s (high T.s) (f z.1) z.2) :=
  part_rep hf ⟨v, hx, freq_band v _⟩

private lemma last_tiny (v : T.Valid) (hx : T.In x) :
    (soft T p x).Tiny (fun z ↦ part T.s (high T.s) (f z.1) z.2 - f z.1 z.2) (baseSize T A x n) := by
  refine high_cut v hx hf (last_rep hf v hx) (√T.s.ℓ)⁻¹ (by dominance only [v.sep])
    (by dominance only [v.sep]) ?_ n
  intro ξ hξ
  apply (high_exact hξ v hx .refl).imp
  evt []
  intro z hz
  simp [round, hz]

variable (S : Site T x M)
include S

omit hf [Fintype ι] in
private lemma doubled : Site T x (M*2) :=
  ⟨S.v, S.loc, by dominance only [S.band], by dominance only [S.band]⟩

private lemma reject_high (w : T.Wave p L) (hi : ¬ T.K.g.Dom M T.R) :
    (soft T p x).Tiny (fun z ↦ reject T.s M (L z.1).a (f z.1) z.2) (baseSize T A x n) := by
  -- Subtract the rejection from an identity parametrix; still identity on
  -- the box, so both reconstruct f mod tiny. Thus rejection tiny.
  have r := (last_rep hf S.v S.loc).sub
    (((part_rep hf (doubled S)).sub (part_rep hf S)).sub ((S.main_tile w).realizes S hf))
  let N : ℋ ℝ := min (√T.s.ℓ)⁻¹ (√(M / T.R))
  have k : (soft T p x).Tiny (fun z ↦
      part T.s (high T.s) (f z.1) z.2 - reject T.s M (L z.1).a (f z.1) z.2 - f z.1 z.2)
      (baseSize T A x n) := by
    refine high_cut S.v S.loc hf r N (by dominance! only [S.v.sep, S.band])
      (by dominance! only [S.v.sep, S.band, hi]) ?_ n
    intro ξ hξ
    have h₁ := core_exact hξ w S hi (by dominance! only [S.v.sep, S.band])
    have h₂ := high_exact (p := p) hξ S.v S.loc (by dominance! only [S.v.sep, S.band])
    apply (h₁.and h₂).imp
    evt []
    rintro z ⟨g, b⟩
    simp [round, g, b, ann]
  simpa using (last_tiny hf n S.v S.loc).sub k

private lemma low_band {b : ℋ (P → Symbol)} (hb : Tile T p x M b 1)
    (low : T.K.g.Dom M T.R) :
    (soft T p x).S (fun z ↦ op (spatial T.s) (b z.1) (f z.1) z.2)
      (baseSize T A x n * T.R^2) := by
  apply (S.op_sym (.soft low) hb hf n).mono
  fin_cases i <;> norm_num [fee] <;> dominance +defeq only [low, S.crop_price, S.v.sep]

private lemma rejected (w : T.Wave p L) :
    (soft T p x).S (fun z ↦ reject T.s M (L z.1).a (f z.1) z.2)
      (baseSize T A x n * T.R^2) := by
  by_cases low : T.K.g.Dom M T.R
  · exact ((low_band hf n (doubled S) (doubled S).disc_tile (by dominance only [low])).sub
      (low_band hf n S S.disc_tile low)).sub (low_band hf n S (S.main_tile w) low)
  · exact (reject_high hf n S w low 1 (by dominance only)).mono
      (by dominance only [S.v.sep])

omit S

/-- The principal contributions add up to the input modulo a slow cost. -/
lemma model_soft (w : T.Wave p L) (v : T.Valid) (hx : T.In x) :
    (soft T p x).S (fun z ↦ model T.s (L z.1).a (f z.1) z.2 - f z.1 z.2)
      (baseSize T A x n * T.R^2) := by
  have R : Site T x (freq T.s 0) := ⟨v, hx, freq_band v _⟩
  simp only [telescope]
  refine .sub (.sub ?_ ?_) ?_
  · exact (last_tiny hf n v hx 1 (by dominance only)).mono (by dominance only [v.sep])
  · exact low_band hf n R R.disc_tile (by unfold freq; dominance only [v.sep])
  · exact ladder (D := soft T p x) v (F := fun z M ↦ reject T.s M (L z.1).a (f z.1) z.2)
      (fun _ hm ↦ rejected hf n ⟨v, hx, hm⟩ w)

end

/-! ## Two-trial computation -/

private lemma pd_shift (g : X 4 → ℂ) (x : X 4) (j : Fin 4) :
    pd j (fun u ↦ g (x+u)) = fun u ↦ pd j g (x+u) :=
  funext fun _ ↦ by rw [pd, fderiv_comp_add_left]; rfl

private lemma diagonal {g : Pair → ℂ} {u : X 4} (h : DifferentiableAt ℝ g (u, u)) (j : Fin 4) :
    pd j (fun v ↦ g (v, v)) u = pd (.inl j) g (u, u) + pd (.inr j) g (u, u) := by
  rw [pd_chain (f := fun v ↦ (v, v)) j h (by fun_prop),
    pd_prod (f := fun v ↦ v) (g := fun v ↦ v) _ differentiableAt_id differentiableAt_id, pd_id]
  rw [pd, pd, ← map_add, axis_inl, axis_inr]
  simp

private lemma right {g : Pair → ℂ} (h : CAt 2 g 0) (j k : Fin 4) :
    pds [.inr j, .inr k] g 0 = pds [j, k] (fun v ↦ g (0, v)) 0 :=
  (pds_right (x := 0) (y := 0) [j, k] h).symm

def mixed (g : Pair → ℂ) (j k : Fin 4) :=
  pds [.inl j, .inl k] g 0 + pds [.inr j, .inl k] g 0 + pds [.inl j, .inr k] g 0

private lemma diagonal2 {g : Pair → ℂ} (h : CAt 2 g 0) (j k : Fin 4) :
    pds [j, k] (fun v ↦ g (v, v)) 0 = mixed g j k + pds [.inr j, .inr k] g 0 := by
  have e : pd k (fun v ↦ g (v, v)) =ᶠ[𝓝 0]
      fun v ↦ pd (.inl k) g (v, v) + pd (.inr k) g (v, v) := by
    filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_id).eventually
      (h.eventually (by decide))] with u hu
    exact diagonal (hu.differentiableAt (by decide)) k
  have d (l) : DifferentiableAt ℝ (pd l g) (0, 0) :=
    (h.pd l (l := 1) (by decide)).differentiableAt (by decide)
  have d' (l) : DifferentiableAt ℝ (fun v ↦ pd l g (v, v)) 0 :=
    (d l).comp (f := fun v ↦ (v, v)) _ (by fun_prop)
  refine (pd_congr j e).trans ?_
  rw [pd_add j (d' _) (d' _), diagonal (d _), diagonal (d _), ← add_assoc]
  rfl

section
variable {s : Span} {b : Symbol} {f : X 4 → ℂ} {x : X 4}
  (h : CAt 2 (trials s b f x) 0)
include h

private lemma op_pd (j : Fin 4) :
    pd j (op (spatial s) b f) x =
      pd (.inl j) (trials s b f x) 0 + pd (.inr j) (trials s b f x) 0 := by
  have d := diagonal (u := 0) (h.differentiableAt (by decide)) j
  simp only [trials_diag, pd_shift, add_zero] at d
  exact d

private lemma op_pd₂ (j k : Fin 4) :
    pds [j, k] (op (spatial s) b f) x =
      mixed (trials s b f x) j k + pds [.inr j, .inr k] (trials s b f x) 0 := by
  simpa only [trials_diag, pds_cons, pds_nil, pd_shift, add_zero] using diagonal2 h j k

end

def paramField (s : Span) (m : ℝ) (a : X 4 → Mat 4) (f : X 4 → ℂ) :=
  op (spatial s) (param s a m) f

/-- Error of applying the principal part, relative to selected band source. -/
def glitch (s : Span) (m : ℝ) (a : X 4 → Mat 4) (f : X 4 → ℂ) (x : X 4) :=
  (∑ j, ∑ k, a x j k • pds [j, k] (paramField s m a f) x) -
    select s m a f x

private lemma glitch_eq {s : Span} {a : X 4 → Mat 4} {m : ℝ} {f : X 4 → ℂ} {x : X 4}
    (hf : Bump (lens s f x)) (hp : Bump (param s a m x)) (hb : Bump (mainTerm s a m x))
    (h : CAt 2 (trials s (param s a m) f x) 0) :
    glitch s m a f x =
      ∑ j, ∑ k, a x j k • mixed (trials s (param s a m) f x) j k := by
  simp only [glitch, paramField, op_pd₂ h, right h, smul_add, Finset.sum_add_distrib,
    param_contract hf hp hb, select, add_sub_cancel_right]

lemma rim_soft (v : T.Valid) (hx : T.In x) : (rim T p x).Map (soft T p x) (fun z ↦ z) :=
  (soft T p x).pay _ (by
    rintro (j | j)
    · exact .refl
    · change T.K.g.Dom (T.s.slow _ _ j) (T.s.edge _ _ j)
      dominance only [v.caps hx.time j])

section
variable (v : T.Valid) (hx : T.In x)
include v hx

private lemma rim_d (j : Fin 4) : (rim T p x).D (fun z ↦ z.2 j) (T.s.edge T.R x j)⁻¹ :=
  (root T p (x 3)).fresh_coord j (by dominance only [v.caps hx.time j])

private lemma rim_sample : Sample T p (rim T p x) (fun z ↦ z.1) (fun z ↦ z.2) where
  v := v
  inside := hx
  map := (root T p (x 3)).drop ..
  d j := by
    change (rim T p x).D _ (T.s.slow T.R x j)⁻¹
    exact (rim_d v hx j).mono (by dominance only [v.caps hx.time j])

end

namespace Site

variable (S : Site T x M) (w : T.Wave p L) (hf : Input T p A i f) (n : ℕ)
include S w hf
local notation "tr" => fun (z : P × X 4) ↦
  trials T.s (param T.s (Lin.a (L (Prod.fst z))) M) (f (Prod.fst z)) (Prod.snd z)
local notation "budget" => baseSize T A x n * fee T.s T.R x M i * (M^2)⁻¹

private lemma trial_reg : (rim T p x).Near (fun z ↦ CAt 2 ((tr) z) 0) := by
  have h := (rim T p x).near_slice 2 (rates T.s x M) (y := 0)
    (f := Function.uncurry (tr)) (S.trials_sym .rim (S.param_tile w) hf 0).uc
  have k := ((rim T p x).insert ..).pullNear h
  exact k

private lemma trial_jet (l : List (Fin 4 ⊕ Fin 4)) (hl : l.length ≤ 2) :
    (rim T p x).S (fun z ↦ pds l ((tr) z) 0)
      (budget * (l.map (rates T.s x M)).prod) :=
  (Gauge.sym_pairMask_iff.mp (S.trials_sym .rim (S.param_tile w) hf n)).2 l hl

private lemma trial_one (j) :
    (rim T p x).S (fun z ↦ pd j ((tr) z) 0) (budget * rates T.s x M j) := by
  simpa [pds_cons] using S.trial_jet w hf n [j] (by simp)

private lemma trial_two (j k) :
    (rim T p x).S (fun z ↦ pds [j, k] ((tr) z) 0)
      (budget * (rates T.s x M j * rates T.s x M k)) := by
  simpa using S.trial_jet w hf n [j, k] (by simp)

private lemma mixed_cost (j k) :
    (rim T p x).S (fun z ↦ mixed ((tr) z) j k)
      (budget * (α T.s x M j * α T.s x M k) * radius T.s) := by
  refine .add (.add ((S.trial_two w hf n _ _).mono ?_) ((S.trial_two w hf n _ _).mono ?_))
    ((S.trial_two w hf n _ _).mono ?_)
  all_goals
    simp only [rates, Sum.elim_inl, Sum.elim_inr]
    dominance only [S.v.sep, S.band, S.α_price j, S.α_price k]

lemma paramField_sym : (rim T p x).S (fun z ↦ paramField T.s M (L z.1).a (f z.1) z.2) budget :=
  S.op_sym .rim (S.param_tile w) hf n

lemma paramField_pd (j : Fin 4) :
    (rim T p x).S (fun z ↦ pd j (paramField T.s M (L z.1).a (f z.1)) z.2)
      (budget * α T.s x M j) := by
  have l := S.trial_one w hf n (.inl j)
  have r := S.trial_one w hf n (.inr j)
  simp only [rates, Sum.elim_inl] at l
  simp only [rates, Sum.elim_inr] at r
  refine ((l.mono ?_).add r).congr ?_
  · dominance only [S.band, S.v.sep, S.α_price j]
  · exact (S.trial_reg w hf).imp (by evt []; exact fun _ h ↦ op_pd h j)

lemma paramField_pd₂ (j k : Fin 4) :
    (rim T p x).S (fun z ↦ pds [j, k] (paramField T.s M (L z.1).a (f z.1)) z.2)
      (budget * (α T.s x M j * α T.s x M k)) := by
  have h := S.trial_two w hf n (.inr j) (.inr k)
  simp only [rates, Sum.elim_inr] at h
  refine (((S.mixed_cost w hf n j k).mono ?_).add h).congr ?_
  · dominance only [S.v.sep]
  · exact (S.trial_reg w hf).imp (by evt []; exact fun _ g ↦ op_pd₂ g j k)

lemma glitch_sym :
    (rim T p x).S (fun z ↦ glitch T.s M (L z.1).a (f z.1) z.2)
      (baseSize T A x n * fee T.s T.R x M i * radius T.s) := by
  apply Gauge.Sym.congr
    (f := fun z ↦ ∑ j, ∑ k, (L z.1).a z.2 j k • mixed ((tr) z) j k)
  · refine double (D := rim T p x) fun j k ↦ ?_
    have h := (rim_sample (p := p) S.v S.loc).princ w j k
    exact (h.sym.smul (S.mixed_cost w hf n j k)).mono
      (by dominance +defeq only [S.band, S.α_price j, S.α_price k])
  · evt [S.trial_reg w hf, (lens_local S.v S.loc hf).bump,
      ((S.param_tile w).localized S).bump, ((S.main_tile w).localized S).bump]
      with r b k m
    filter_upwards [r, b, k, m] with z h g a d
    exact glitch_eq g a d h

end Site

/-! ## Between grades -/

namespace Site
omit [Fintype ι]
variable (S : Site T x M)
include S

lemma fee_harsh (i : Fin 3) : T.K.g.Dom (fee T.s T.R x M i) (harsh T.s T.R x i) := by
  dominance only [S.crop_price]

private lemma jump {i j : Fin 3} (h : ¬ (i = 0 ∧ j = 2)) :
    T.K.g.Dom (fee T.s T.R x M i)
      (harsh T.s T.R x j * (cropped T.s T.R x M / T.R)) := by
  fin_cases i <;> fin_cases j
  all_goals try exact (h ⟨rfl, rfl⟩).elim
  all_goals norm_num [fee, harsh]
  all_goals dominance +defeq only [S.crop_price, S.v.R_pos]

private lemma leap (i j : Fin 3) :
    T.K.g.Dom (fee T.s T.R x M i)
      (harsh T.s T.R x j * (cropped T.s T.R x M / T.R)^2) := by
  by_cases h : i = 0 ∧ j = 2
  · rw [h.1, h.2]
    norm_num [fee, harsh]
    dominance +defeq only [S.crop_price, S.v.R_pos]
  · dominance only [S.jump h, S.crop_price, S.v.R_pos]

end Site

variable {g : Grades E}

lemma cut_off {i j : Fin 3} (h : j ≠ i) (e : E) : g.cut j (g.cut i e) = 0 := by
  rw [← ContinuousLinearMap.comp_apply, g.comp_zero _ _ h]
  rfl

lemma cut_cut (i : Fin 3) (e : E) : g.cut i (g.cut i e) = g.cut i e := by
  have h := sum_cut g (g.cut i e)
  rwa [Finset.sum_eq_single i (fun _ _ h ↦ cut_off h _) (by simp)] at h

def bandResidual (s : Span) (m : ℝ) (g : Grades E) (j : Fin 3) (e : ℂ →L[ℝ] E)
    (L : Lin E) (f : X 4 → ℂ) (x : X 4) :=
  g.cut j (L.apply (fun y ↦ e (paramField s m L.a f y)) x - e (select s m L.a f x))

private lemma bandResidual_eq (s : Span) (m : ℝ) (g : Grades E) (j : Fin 3)
    (e : ℂ →L[ℝ] E) (L : Lin E) (f : X 4 → ℂ) (x : X 4)
    (h : CAt 2 (paramField s m L.a f) x) :
    bandResidual s m g j e L f x =
      g.cut j (e (glitch s m L.a f x)) +
      (∑ k, g.cut j (L.b x k (e (pd k (paramField s m L.a f) x)))) +
      g.cut j (L.c x (e (paramField s m L.a f x))) := by
  let u := paramField s m L.a f
  have d (k l) : pd k (pd l (fun y ↦ e (u y))) x = e (pds [k, l] u x) := pds_clm e [k, l] h
  have c (k) : pd k (fun y ↦ e (u y)) x = e (pd k u x) :=
    pd_clm _ _ (h.differentiableAt (by decide))
  dsimp only [u] at d c
  simp only [bandResidual, Lin.apply, d, c, glitch, map_add, map_sum, map_smul, map_sub]
  abel

namespace Site

variable (S : Site T x M) (w : T.Wave p L) (tan : T.Tangential p g L)
  (hf : Input T p A i f) (n : ℕ) {e : ℂ →L[ℝ] E} (he : ∀ z, g.cut i (e z) = e z)
include S w hf

lemma band_reg : (rim T p x).Near (fun z ↦ CAt 2 (paramField T.s M (L z.1).a (f z.1)) z.2) :=
  (root T p (x 3)).near_slice 2 (T.s.edge T.R x)
    (f := fun z ↦ paramField T.s M (L z.1).a (f z.1) z.2) (S.paramField_sym w hf 0).uc

include tan he

private lemma band_first (j : Fin 3) (k : Fin 4) :
    (rim T p x).S (fun z ↦ g.cut j ((L z.1).b z.2 k
      (e (pd k (paramField T.s M (L z.1).a (f z.1)) z.2))))
      (baseSize T A x n * harsh T.s T.R x j * radius T.s) := by
  have b : (rim T p x).S (fun z ↦ (L z.1).b z.2 k)
      (T.s.R0 ^ (0.01:ℝ) * T.s.par x k) :=
    (rim_sample S.v S.loc).b_sym w k
  have paid := (b.eval ((S.paramField_pd w hf n k).clm e)).clm (g.cut j)
  by_cases h : ¬ (i = 0 ∧ j = 2)
  · exact paid.mono (by
      dominance only [S.jump h, S.crop_price, S.α_price k, S.band, S.v.sep])
  -- Special jump (0 → 2). For low M, no problem.
  -- Otherwise the R-cost directions are OK using a fresh differentiation
  -- estimate in place of the band-priced derivative above.
  -- Any other direction is transverse; then this coupling vanishes.
  by_cases low : T.K.g.Dom M T.R
  · exact paid.mono (by
      dominance only [S.leap i j, S.crop_price, S.α_price k, S.band, S.v.sep, low])
  by_cases ht : T.K.g.Dom (T.s.edge T.R x k) T.R
  · have out := (root T p (x 3)).pd_right (S.paramField_sym w hf n).drift k
    exact ((b.eval (out.clm e)).clm (g.cut j)).mono (by
      dominance only [S.leap i j, S.crop_price, S.band, S.v.sep, S.v.par S.loc.time k, low, ht])
  cases k using tx_cases
  · exact (ht .refl).elim
  · rename_i k
    obtain ⟨hi, hj⟩ := not_not.mp h
    subst i j
    apply Gauge.Sym.zero.congr
    evt [tan x S.loc] with t
    filter_upwards [t] with z hz
    rw [← he, ← ContinuousLinearMap.comp_apply ((L z.1).b z.2 (tx k)),
        ← ContinuousLinearMap.comp_apply, hz]
    rfl
  · exact (ht .refl).elim

/-- Full one-band residual: includes first- and zeroth-order coupling, re-priced
for any output grade j. -/
lemma band_residual (j : Fin 3) :
    (rim T p x).S (fun z ↦ bandResidual T.s M g j e (L z.1) (f z.1) z.2)
      (baseSize T A x n * harsh T.s T.R x j * radius T.s) := by
  have d : (rim T p x).S (fun z ↦ g.cut j (e (glitch T.s M (L z.1).a (f z.1) z.2)))
      (baseSize T A x n * harsh T.s T.R x j * radius T.s) := by
    by_cases h : j = i
    · subst j
      exact (((S.glitch_sym w hf n).clm e).clm (g.cut i)).mono
        (by dominance only [S.fee_harsh i])
    · apply Gauge.Sym.zero.congr
      evt []
      exact .of_forall fun _ ↦ by dsimp only; rw [← he, cut_off h]
  have c : (rim T p x).S (fun z ↦ (L z.1).c z.2) (T.s.R0 ^ (0.01:ℝ)) :=
    (rim_sample S.v S.loc).c_sym w
  refine ((d.add (.sum Finset.univ (fun k _ ↦ S.band_first w tan hf n he j k))).add
    (((c.eval ((S.paramField_sym w hf n).clm e)).clm (g.cut j)).mono
      (by dominance only [S.leap i j, S.crop_price, S.band, S.v.sep]))).congr ?_
  evt [S.band_reg w hf] with h
  exact h.mono fun _ hz ↦ bandResidual_eq _ _ _ _ _ _ _ _ hz

end Site

/-! ## Resummed estimates -/

namespace Input

variable (hf : Input T p A i f) (v : T.Valid) (w : T.Wave p L) (hx : T.In x) (n : ℕ)
include hf v w hx

private lemma band_reg :
    (rim T p x).Near (fun z ↦ ∀ k ∈ Finset.range (nb T.s),
      CAt 2 (paramField T.s (freq T.s k) (L z.1).a (f z.1)) z.2) := by
  have h : Ev (∀ k, ∀ᶠ z : P × X 4 in 𝓝 (p, x),
      CAt 2 (paramField T.s (freq T.s k) (L z.1).a (f z.1)) z.2) :=
    Ev.forall_iff.mpr fun _ ↦ Site.band_reg ⟨v, hx, freq_band v _⟩ w hf
  evt [h]
  exact (eventually_all_finset _).mpr (fun k _ ↦ h k)

lemma residual (tan : T.Tangential p g L) {e : ℂ →L[ℝ] E} (he : ∀ z, g.cut i (e z) = e z)
    (j : Fin 3) :
    (rim T p x).S (fun z ↦ g.cut j (
      (L z.1).apply (fun y ↦ e (raw T.s (L z.1).a (f z.1) y)) z.2 -
      e (model T.s (L z.1).a (f z.1) z.2)))
      (baseSize T A x n * harsh T.s T.R x j * radius T.s) := by
  refine (ladder (D := rim T p x) v
    (F := fun z m ↦ bandResidual T.s m g j e (L z.1) (f z.1) z.2)
    (fun _ hm ↦ Site.band_residual ⟨v, hx, hm⟩ w tan hf n he j)).congr ?_
  evt [hf.band_reg v w hx] with h
  filter_upwards [h] with z hz
  simp only [raw, model, map_sum]
  rw [((L z.1).local2 z.2).on_sum, ← Finset.sum_sub_distrib, map_sum]
  · rfl
  · exact fun k hk ↦ (hz k hk).clm e

end Input

@[price_unfold] def slack (s : Span) (R : ℝ) (x : X 4) := R / s.d (x 3)

namespace Site
variable (S : Site T x M) (w : T.Wave p L) (hf : Input T p A i f) (n : ℕ)
include S w hf

/-- Grade i wins i free derivatives on a band (allowing soft losses). -/
private lemma cheap_jet (l : List (Fin 4)) (hl : l.length ≤ i.val) :
    (rim T p x).S (fun z ↦ pds l (paramField T.s M (L z.1).a (f z.1)) z.2)
      (baseSize T A x n * slack T.s T.R x ^ 5) := by
  have d := S.v.d_size S.loc.time
  match l with
  | [] =>
    apply (S.paramField_sym w hf n).mono
    have h := S.leap i 2
    norm_num [harsh] at h
    dominance +defeq only [h, S.crop_price, S.band, S.v.sep, d]
  | [j] =>
    apply (S.paramField_pd w hf n j).mono
    have h := S.jump (i := i) (j := 2) (by rintro ⟨rfl, -⟩; simp at hl)
    norm_num [harsh] at h
    dominance +defeq only [h, S.crop_price, S.band, S.v.sep, d, S.α_price j, S.v.par S.loc.time j]
  | [j, k] =>
    apply (S.paramField_pd₂ w hf n j k).mono
    simp at hl
    rw [show i = 2 by omega]
    norm_num [fee]
    dominance +defeq only [S.band, S.v.sep, d, S.α_price j, S.v.par S.loc.time j,
      S.α_price k, S.v.par S.loc.time k]
  | _::_::_::_ => simp at hl; omega

end Site

lemma Input.raw_jet (hf : Input T p A i f) (v : T.Valid) (w : T.Wave p L) (hx : T.In x)
    (n : ℕ) (l : List (Fin 4)) (hl : l.length ≤ i.val) :
    (rim T p x).S (fun z ↦ pds l (raw T.s (L z.1).a (f z.1)) z.2)
      (baseSize T A x n * slack T.s T.R x ^ 5) := by
  refine (ladder (D := rim T p x) v
    (F := fun z m ↦ pds l (paramField T.s m (L z.1).a (f z.1)) z.2)
    (fun _ hm ↦ Site.cheap_jet ⟨v, hx, hm⟩ w hf n l hl)).congr ?_
  have hl' : (l.length : ℕ∞) ≤ 2 := by exact_mod_cast show l.length ≤ 2 by omega
  evt [hf.band_reg v w hx] with h
  exact h.mono fun _ hz ↦ pds_sum _ fun k hk ↦ (hz k hk).lower hl'

/-! ## Taylor subtractions -/

section
variable (v : T.Valid) (hx : T.In x)
include v hx

private lemma center_map : (soft T p x).Map (rim T p (center x)) (fun z ↦ (z.1, center z.2)) := by
  have d := (soft_sample T p x v hx).d
  refine ((root T p (x 3)).drop ..).pair (Ev.all rfl) (.of_inv fun j ↦ ?_)
  change (soft T p x).D (fun z ↦ center z.2 j) _
  cases j using tx_cases
  · exact d 0
  · simp only [center, axisPt, ixt_tx]
    exact .const _
  · exact d 3

private lemma xx_d : (soft T p x).D (fun z ↦ xx z.2) T.R⁻¹ := by
  refine .pi fun j ↦ ?_
  exact ((soft_sample T p x v hx).d (tx j)).mono
    (by dominance +defeq only [v.caps hx.time (tx j), v.R_pos])

private lemma xx_soft : (soft T p x).S (fun z ↦ xx z.2) 1 :=
  ((xx_d v hx).mono (by dominance only [v.sep])).sym (v.xx_bd hx)

private lemma tail_cut : (soft T p x).S (fun z ↦ lowBall (√T.s.R0 • xx z.2)) 1 :=
  lowBall_sym (drift_smul (xx_d v hx) (by dominance only [v.sep]))

omit [Fintype ι] in
private lemma width_price : T.K.g.Dom (xx x) (T.R / T.s.W T.R x) := by
  unfold Span.W
  dominance only [v.xx_bd hx, v.sep]

omit hx in
private lemma slim (h : ¬ T.K.g.Dom (T.s.W T.R x) T.R) :
    T.K.g.Dom (xx x) (radius T.s) ∧
    (rim T p x).Near (fun z ↦ lowBall (√T.s.R0 • xx z.2) = 1) := by
  unfold Span.W at h
  constructor
  · dominance only [h, v.sep]
  obtain ⟨r, hr, g⟩ := lowBall_eq_one 2
  have h' : Ev (‖√T.s.R0 • xx x‖ < r) := by dominance only [h, v.sep, hr]
  evt [h']
  have c : ContinuousAt (fun z : P × X 4 ↦ ‖√T.s.R0 • xx z.2‖) (p, x) := by
    unfold xx; fun_prop
  exact (c.eventually (gt_mem_nhds h')).mono fun _ k ↦ g _ k.le

omit hx in
private lemma tail_zero (h : ¬ T.K.g.Dom (xx x) (radius T.s)) :
    (soft T p x).Near (fun z ↦ lowBall (√T.s.R0 • xx z.2) = 0) := by
  have h' : Ev (2 < ‖√T.s.R0 • xx x‖) := by dominance only [h, v.sep]
  evt [h']
  have c : ContinuousAt (fun z : P × X 4 ↦ ‖√T.s.R0 • xx z.2‖) (p, x) := by
    unfold xx; fun_prop
  exact (c.eventually (lt_mem_nhds h')).mono fun _ k ↦ lowBall_zero k.le

private lemma offset_price : (rim T p x).S (fun z ↦ offset z.2) (T.R/T.s.W T.R x) := by
  refine offset_probe (D := rim T p x) (x := fun z ↦ z.2) (width_price v hx) fun j ↦ ?_
  have d := rim_d (p := p) v hx (tx j)
  simp only [Span.edge, Span.cap, ixt_tx] at d
  exact d.mono (by dominance +defeq only [v.W x, v.ti_size hx.time j, v.sep])

variable {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc 0 1))
include ht

omit v hx ht [Fintype ι] in
private lemma xx_radial (x : X 4) (t : ℝ) : xx (radial x t) = t • xx x :=
  by ext; simp [xx, radial, ixt_tx]

omit hx [Fintype ι] in
private lemma radial_W : T.K.g.Dom (t*T.s.W T.R (radial x t)) (T.s.W T.R x) := by
  have k : Ev (0 ≤ t) ∧ Ev (t ≤ 1) := Ev.and_iff.mp ht
  simp only [Span.W, xx_radial]
  dominance only [k, v.sep]

private lemma radial_map :
    (rim T p x).Map (rim T p (radial x t)) (fun z ↦ (z.1, radial z.2 t)) := by
  have k : Ev (0 ≤ t) ∧ Ev (t ≤ 1) := Ev.and_iff.mp ht
  refine ((root T p (x 3)).drop ..).pair (Ev.all rfl) (.of_inv fun j ↦ ?_)
  change (rim T p x).D (fun z ↦ radial z.2 t j) _
  have d := rim_d (p := p) v hx j
  have r : ∀ y t, radial y t 3 = y 3 := fun _ _ ↦ rfl
  cases j using tx_cases <;> simp only [Span.edge, Span.cap, ixt_zero, ixt_tx, ixt_last, r] at d ⊢
  case zero | last => exact d
  case tx j =>
    have s : ∀ y t, radial y t (tx j) = t • y (tx j) := by simp [radial, ixt_tx, xx]
    simp only [s]
    exact drift_smul d (by
      dominance +defeq only [k, radial_W (x := x) v ht, v.W x,
        v.W (radial x t), v.ti_size hx.time j, v.sep])

omit hx [Fintype ι] in
private lemma radial_base (small : T.K.g.Dom (xx x) (radius T.s)) (ha : Axial A) (n : ℕ) :
    T.K.g.Dom (baseSize T A (radial x t) n) (baseSize T A x n) := by
  have k : Ev (0 ≤ t) ∧ Ev (t ≤ 1) := Ev.and_iff.mp ht
  have a : Ev (A (radial x t) = A x) :=
    ha.mono fun h ↦ (h _).2.trans (h x).2.symm
  have r : T.K.g.Dom (T.s.rc (radial x t)) (T.s.rc x) := by
    apply v.rc_near_coords
    · simp only [radial, ixt_zero, sub_self]; dominance only
    · simp only [xx_radial]; dominance only [small, k, v.sep]
  dominance only [a, r]

omit hx ht [Fintype ι] in
private lemma center_base (small : T.K.g.Dom (xx x) (radius T.s)) (ha : Axial A) (n : ℕ) :
    T.K.g.Dom (baseSize T A (center x) n) (baseSize T A x n) := by
  have r : ∀ y, radial y 0 = center y := by
    intro y
    rw [← radial_eq, zero_smul, add_zero]
  simp only [← r]
  exact radial_base v (Ev.all (Set.left_mem_Icc.mpr zero_le_one)) small ha n

end

/-- Transverse Taylor gain at edge costs. -/
theorem rim_taylor (v : T.Valid) (hx : T.In x) {u : ℋ (P → X 4 → E)} {a : ℋ ℝ}
    {n : ℕ} (hn : n ≤ 2)
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc 0 1) → T.In (radial x t) →
      ∀ w : List (Fin 4), w.length ≤ n+1 →
        (rim T p (radial x t)).S (fun z ↦ pds w (u z.1) z.2) a) :
    (rim T p x).S (fun z ↦ u z.1 z.2 - poly (u z.1) z.2 n)
      ((T.R / T.s.W T.R x)^(n+1) * a) := by
  have b := rim_sample (p := p) v hx
  have k (t : ℋ ℝ) (ht : Ev (t ∈ Set.Icc 0 1)) := h t ht (b.at_radial ht).inside
  exact b.taylor (g := u) hn (offset_price v hx)
    (fun t ht ↦ (k t ht [] (by simp)).uc)
    (fun t ht l hl ↦ (radial_map v hx ht).pull (k t ht l hl.le))

namespace Input

variable (hf : Input T p A i f) (v : T.Valid) (w : T.Wave p L) (hx : T.In x) (n : ℕ)
include hf v w hx

local notation "U" => (fun q ↦ raw T.s (Lin.a (L q)) (f q))
local notation "bgt" => baseSize T A x n * slack T.s T.R x ^ 5

lemma raw_sym : (rim T p x).S (fun z ↦ U z.1 z.2) bgt :=
  hf.raw_jet v w hx n [] (by simp)

private lemma at_center (small : T.K.g.Dom (xx x) (radius T.s))
    (l : List (Fin 4)) (hl : l.length ≤ i.val) :
    (soft T p x).S (fun z ↦ pds l (U z.1) (center z.2)) bgt := by
  have a := hf.raw_jet v w (v.axis_in hx) n l hl
  refine ((center_map v hx).pull a).mono ?_
  change T.K.g.Dom (baseSize T A (center x) n * slack T.s T.R x ^ 5) _
  dominance only [center_base v small hf.size.axial n]

lemma tay_soft : (soft T p x).S (fun z ↦ tay T.s i (U z.1) z.2) bgt := by
  by_cases small : T.K.g.Dom (xx x) (radius T.s)
  · unfold tay
    apply Gauge.Sym.mono ((tail_cut v hx).smul (t := bgt) _) (by dominance only)
    split
    · exact .zero
    rename_i h₀
    refine .add (hf.at_center v w hx n small [] (by simp)) ?_
    split
    · exact .zero
    · exact .sum _ fun j _ ↦ (((xx_soft v hx).apply j).smul
        (hf.at_center v w hx n small [tx j] (by simp; omega))).mono (by dominance only)
  · apply Gauge.Sym.zero.congr
    evt [tail_zero (p := p) v small] with k
    filter_upwards [k] with z hz
    simp [tay, hz]

/-- Realize the grade target via Taylor subtraction on the axis. -/
lemma raw_sub_tay :
    (rim T p x).S (fun z ↦ U z.1 z.2 - tay T.s i (U z.1) z.2)
      ((T.R / T.s.W T.R x)^i.val * bgt) := by
  have c := (hf.raw_sym v w hx n).sub ((rim_soft v hx).pull (hf.tay_soft v w hx n))
  by_cases h : T.K.g.Dom (T.s.W T.R x) T.R
  · exact c.mono (by dominance only [v.sep, v.W x, h])
  obtain ⟨small, u⟩ := slim (p := p) v h
  by_cases k : i.val = 0
  · simpa [k] using c
  have d : (rim T p x).S (fun z ↦ U z.1 z.2 - poly (U z.1) z.2 (i.val-1))
      ((T.R / T.s.W T.R x)^(i.val-1+1) * bgt) := by
    refine rim_taylor (u := U) (n := i.val-1) (a := bgt) v hx (by omega) ?_
    intro t ht h l hl
    refine (hf.raw_jet v w h n l (by omega)).mono ?_
    change T.K.g.Dom (baseSize T A (radial x t) n * slack T.s T.R x ^ 5) _
    dominance only [radial_base v ht small hf.size.axial n]
  simp only [show i.val-1+1 = i.val by omega] at d
  apply d.congr
  evt [u]
  filter_upwards [u] with z hz
  fin_cases i
  · exact False.elim (k rfl)
  · simp [tay, hz, poly, center]
  · simp [tay, hz, poly, slope, center]

end Input

/-! ## Assembling a step -/

lemma soft_apply (w : T.Wave p L) (v : T.Valid) (hx : T.In x) {s : ℋ ℝ}
    {u : ℋ (P → X 4 → E)} (h : (soft T p x).S (fun z ↦ u z.1 z.2) s) :
    (soft T p x).S (fun z ↦ (L z.1).apply (u z.1) z.2) (s * T.R ^ 3) := by
  have b := soft_sample T p x v hx
  have d (j) := (root T p (x 3)).pd_right h.drift j
  unfold Lin.apply
  refine .add (.add (double (D := soft T p x) fun j k ↦ ?_) (.sum _ fun j _ ↦ ?_)) ?_
  · exact ((b.princ w j k).sym.smul ((root T p (x 3)).pd_right (d k).drift j)).mono
      (by dominance +defeq only [v.caps hx.time j, v.caps hx.time k, v.sep])
  · exact ((b.b_sym w j).eval (d j)).mono (by dominance +defeq only [v.caps hx.time j, v.sep])
  · exact ((b.c_sym w).eval h).mono (by dominance only [v.sep])

omit [Fintype ι] in
private lemma near_all {K : Scale} {D : Box K ι} {I : Type} [Finite I]
    {r : ℋ (D.E → I → Prop)} (h : ∀ i, D.Near (fun z ↦ r z i)) :
    D.Near (fun z ↦ ∀ i, r z i) := by
  unfold Near
  simp only [eventually_all]
  exact Ev.forall_finite.mpr h

variable [FiniteDimensional ℝ E]

namespace Sheet
variable (B : Sheet E)

lemma join (x : X 4) : B.whole B.F x = gated B.s B.f x := by
  simp only [whole, F, embed, coord, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.ofReal_re, ← map_sum, Auer.sum, cut_cut]
  exact sum_cut ..

lemma take (i : Fin 3) (x : X 4) : B.g.cut i (B.h x - B.t x) =
    ∑ j, embed B.g i j (B.H i j x - B.Y i j x) := by
  simp only [h, t, whole, ← Finset.sum_sub_distrib, ← map_sub]
  rw [map_sum, Finset.sum_eq_single i]
  · simp only [embed, map_sum, ContinuousLinearMap.comp_apply, cut_cut]
  · intro j _ n
    simp only [embed, map_sum, ContinuousLinearMap.comp_apply, cut_off (Ne.symm n),
      Finset.sum_const_zero]
  · simp

def oneError (i : Fin 3) (j : Idx E) (x : X 4) :=
  B.L.apply (fun y ↦ embed B.g i j (B.H i j y)) x - embed B.g i j (B.N i j x)

lemma err_eq (x : X 4) (r : ∀ i j, CAt 2 (B.H i j) x) : B.error x = ∑ i, ∑ j, B.oneError i j x := by
  unfold oneError
  have c (i j) := (r i j).clm (embed B.g i j)
  have l := B.L.local2 x
  simp only [error, h, m, whole, Pi.sub_apply, Finset.sum_sub_distrib]
  unfold whole
  rw [l.on_sum]
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ l.on_sum _ fun j _ ↦ c i j
  · exact fun i _ ↦ ContDiffAt.sum fun j _ ↦ c i j

lemma equation (x : X 4) (rh : CAt 2 B.h x) (rt : CAt 2 B.t x) :
    B.L.apply (B.h - B.t) x - B.f x - B.q x - B.error x = gated B.s B.f x - B.f x := by
  simp only [q, error, Pi.sub_apply]
  rw [show B.h - B.t = fun y ↦ B.h y - B.t y from rfl, B.L.apply_sub rh rt]
  abel

end Sheet

variable (w : T.Wave p L) (v : T.Valid) (tan : T.Tangential p g L) (ha : T.EdgeSize A)
  {F : ℋ (P → X 4 → E)} (hf : T.Rhs p g F A) (hx : T.In x) (n : ℕ)

local notation "B(" q ")" => Sheet.mk T.s g (L q) (F q)

include v ha hf

private lemma page (i j) : Input T p A i (fun q ↦ B(q).F i j) :=
  coord_input v hf ha i j

include w hx

private lemma h_part (i j) :
    (rim T p x).S (fun z ↦ B(z.1).H i j z.2) (baseSize T A x n * slack T.s T.R x ^ 5) :=
  (page (L := L) v ha hf i j).raw_sym v w hx n

private lemma h_size :
    (rim T p x).S (fun z ↦ B(z.1).h z.2) (baseSize T A x n * slack T.s T.R x ^ 5) :=
  double fun i j ↦ (h_part w v ha hf hx n i j).clm (embed g i j)

private lemma t_size :
    (soft T p x).S (fun z ↦ B(z.1).t z.2) (baseSize T A x n * slack T.s T.R x ^ 5) :=
  double fun i j ↦
    ((page (L := L) v ha hf i j).tay_soft v w hx n).clm (embed g i j)

lemma step_field (i : Fin 3) :
    (rim T p x).S (fun z ↦ g.cut i (B(z.1).h z.2 - B(z.1).t z.2))
      (A x * slack T.s T.R x ^ 100 / T.s.W T.R x ^ i.val * T.s.rc x ^ n) := by
  apply Gauge.Sym.congr (f := fun z ↦
    ∑ j, embed g i j (B(z.1).H i j z.2 - B(z.1).Y i j z.2))
  · exact .sum _ fun j _ ↦
      (((page (L := L) v ha hf i j).raw_sub_tay v w hx n).clm (embed g i j)).mono
        (by
          fin_cases i <;> norm_num <;>
            dominance +defeq only [v.sep, v.d_size hx.time, v.W x])
  · evt []
    exact .of_forall fun z ↦ B(z.1).take i z.2

lemma step_slow :
    (soft T p x).S (fun z ↦ B(z.1).q z.2)
      (A x * slack T.s T.R x ^ 100 * T.s.rc x ^ n) := by
  have a := soft_apply w v hx (u := fun q ↦ B(q).t) (t_size w v ha hf hx n)
  unfold Sheet.q
  simp only [Pi.sub_apply]
  refine .sub ?_ (a.mono (by dominance +defeq only [v.sep, v.d_size hx.time]))
  apply Gauge.Sym.congr (f := fun z ↦ ∑ i, ∑ j,
    embed g i j (B(z.1).N i j z.2 - B(z.1).F i j z.2))
  · exact double fun i j ↦
      ((model_soft (page (L := L) v ha hf i j) n w v hx).clm (embed g i j)).mono
        (by dominance +defeq only [v.sep, v.d_size hx.time])
  · have h (s : Sheet E) (y : X 4) :
        s.m y - gated s.s s.f y =
          ∑ i, ∑ j, embed s.g i j (s.N i j y - s.F i j y) := by
      rw [← s.join]
      simp only [map_sub, Finset.sum_sub_distrib]
      rfl
    evt []
    exact .of_forall fun z ↦ h B(z.1) z.2

include tan in
lemma step_error (j : Fin 3) :
    (rim T p x).S (fun z ↦ g.cut j (B(z.1).error z.2))
      (A x * radius T.s * T.R ^ j.val * T.s.V T.R x ^ (2 - j.val) * T.s.rc x ^ n) := by
  apply Gauge.Sym.congr (f := fun z ↦ ∑ i, ∑ k, g.cut j (B(z.1).oneError i k z.2))
  · refine double (D := rim T p x)
      (f := fun i k z ↦ g.cut j (B(z.1).oneError i k z.2)) fun i k ↦ ?_
    have c : ∀ z, g.cut i (embed g i k z) = embed g i k z := fun _ ↦ cut_cut i _
    exact ((page (L := L) v ha hf i k).residual v w hx n tan c j).mono (by dominance only)
  · have h : (rim T p x).Near (fun z ↦ ∀ i k, CAt 2 (B(z.1).H i k) z.2) :=
      near_all fun i ↦ near_all fun k ↦
        (root T p (x 3)).near_slice 2 _ (f := fun z ↦ B(z.1).H i k z.2)
          (h_part w v ha hf hx n i k).uc
    evt [h]
    filter_upwards [h] with z hz
    rw [Sheet.err_eq _ _ hz, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ map_sum ..

lemma step_equation (k : ℕ) :
    (rim T p x).S (fun z ↦
      (L z.1).apply (B(z.1).h - B(z.1).t) z.2 - F z.1 z.2 - B(z.1).q z.2 - B(z.1).error z.2)
      (A x / T.s.d (x 3) * T.K.val ^ (-(k : ℤ)) * T.s.rc x ^ n) := by
  obtain ⟨δ, hd, h⟩ := (gate_error v hf hx n).extract
  refine (h.mono (by dominance +defeq only [hd])).congr ?_
  have h₁ := (root T p (x 3)).near_slice 2 (T.s.edge T.R x) (h_size w v ha hf hx n).uc
  have h₂ := (root T p (x 3)).near_slice 2 (T.s.slow T.R x) (t_size w v ha hf hx n).uc
  evt [h₁, h₂]
  filter_upwards [h₁, h₂] with z g k
  exact Sheet.equation B(z.1) z.2 g k

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Edge
