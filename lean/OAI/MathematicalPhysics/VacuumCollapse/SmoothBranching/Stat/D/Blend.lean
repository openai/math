module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Packing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Picard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Calendar

/-!
# Mesh and interpolation at sub-resolution pitch

For the vacuum solve in V.D12, on the finite-dimensional parameter space
of our family. We want high probability on the mesh, and continuity also
between mesh points. The pitch should be finer than every power scale,
while the mesh should still have affordable cardinality for the Gaussian
probability bounds. We can insist a selected point be in the mesh, so
statistics there will not be altered by the interpolation.
We include lemmas to bound interpolated values in gauges, and a
criterion for continuity testing increments at tiny distances.

Given the successful wave estimates on the mesh, with waves compatible
at nearby mesh points, we then interpolate both the wave and the splitting
prescription. This yields the inputs to the contraction at every parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open Ultra Packing

def pitch (N : ℝ) := Real.exp (-(Real.log N ^ 2))

theorem pitch_pos (N : ℝ) : 0 < pitch N := Real.exp_pos _

theorem pitch_tiny [Freq] : Tiny (pitch Freq.N) := by
  refine tiny_iff.mpr fun m => ?_
  filter_upwards [Freq.huge.pos, Freq.huge.log.const_lt m] with _ hn hl
  rw [abs_of_pos (pitch_pos _), ← Real.log_lt_log_iff (mul_pos (pow_pos hn _) (pitch_pos _))
    zero_lt_one, Real.log_one, Real.log_mul (by positivity) (pitch_pos _).ne',
    pitch, Real.log_pow, Real.log_exp]
  nlinarith only [hl, Nat.cast_nonneg (α := ℝ) m]

private theorem pitch_card {N : ℝ} {k : ℕ} (hN : 0 < N) (hk : (k:ℝ) * 2 ≤ Real.log N)
    (hl : 4 ≤ Real.log N) :
    (1 + 2*N/pitch N)^k ≤ Real.exp (Real.log N ^ 3) := by
  let t := Real.log N
  change _ ≤ Real.exp (t ^ 3)
  change 4 ≤ t at hl
  have hp := pitch_pos N
  have h1 : 1 ≤ N := (Real.exp_log hN) ▸ Real.one_le_exp (by linarith : 0 ≤ t)
  have h2 : pitch N ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  calc
    _ ≤ (3*N/pitch N)^k := by
      gcongr
      rw [← sub_nonneg, ← sub_sub, sub_right_comm, ← sub_div]
      rw [sub_nonneg, le_div_iff₀ hp]; linarith
    _ ≤ _ := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
        Real.log_div (by positivity) hp.ne', Real.log_mul (by norm_num) hN.ne',
        pitch, Real.log_exp, Real.log_exp]
      calc
        _ ≤ (k:ℝ)*(2*t ^ 2) := by
          gcongr
          nlinarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3), hl]
        _ ≤ _ := by nlinarith

variable {A : Type*} [NormedAddCommGroup A]
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def blend (N : ℝ) (s : Finset A) (x : A) : (A → E) →ₗ[ℝ] E :=
  ∑ y ∈ s, (weight (pitch N) s x y) • LinearMap.proj y

def swing (N : ℝ) (s : Finset A) (x z : A) : ℝ :=
  ∑ y ∈ s, |weight (pitch N) s x y - weight (pitch N) s z y|

section
variable {N : ℝ} {s : Finset A} {x z : A} {K : Set A}

theorem blend_apply (f : A → E) :
    blend N s x f = ∑ y ∈ s, (weight (pitch N) s x y) • f y := by
  rw [blend, LinearMap.sum_apply]
  rfl

theorem map_blend (L : E →ₗ[ℝ] F) (f : A → E) :
    L (blend N s x f) = blend N s x (fun y => L (f y)) := by
  simp only [blend_apply, map_sum, map_smul]

theorem blend_active (f : A → E) :
    blend N s x f =
      ∑ y ∈ active (pitch N) s x, (weight (pitch N) s x y) • f y := by
  rw [blend_apply]
  exact (Finset.sum_subset active_subset fun y hy h => by rw [weight_zero hy h, zero_smul]).symm

theorem blend_congr {f g : A → E} (h : ∀ y ∈ active (pitch N) s x, f y = g y) :
    blend N s x f = blend N s x g := by
  rw [blend_active, blend_active]
  exact Finset.sum_congr rfl fun y hy => by rw [h y hy]

theorem swing_nonneg : 0 ≤ swing N s x z :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem swing_self : swing N s x x = 0 := by simp [swing]

theorem blend_exact (h : Mesh K (pitch N) s) (hx : x ∈ s) (f : A → E) :
    blend N s x f = f x := by
  rw [blend_active, h.active_eq hx, Finset.sum_singleton, h.weight_self hx, one_smul]

theorem blend_const (h : Mesh K (pitch N) s) (hx : x ∈ K) (v : E) :
    blend N s x (fun _ => v) = v := by
  rw [blend_apply, ← Finset.sum_smul, h.sum_weight hx, one_smul]

variable {p : Gauge E} {f : A → E} {r : ℝ}

theorem blend_ball (h : Mesh K (pitch N) s) (hx : x ∈ K) (hp : p.Valid)
    (hf : ∀ y ∈ active (pitch N) s x, p (f y) r) : p (blend N s x f) r := by
  have e : (∑ y ∈ active (pitch N) s x, weight (pitch N) s x y * r) = r := by
    rw [← Finset.sum_mul, h.sum_active hx, one_mul]
  rw [blend_active, ← e]
  refine hp.sum fun y hy => ?_
  simpa only [abs_of_nonneg weight_nonneg] using hp.smul (weight (pitch N) s x y) (hf y hy)

theorem blend_ball_move (hp : p.Valid)
    (hf : ∀ y, y ∈ active (pitch N) s x ∨ y ∈ active (pitch N) s z → p (f y) r) :
    p (blend N s x f - blend N s z f) (swing N s x z * r) := by
  rw [blend_apply, blend_apply, ← Finset.sum_sub_distrib, swing, Finset.sum_mul]
  refine hp.sum fun y hy => ?_
  rw [← sub_smul]
  by_cases ha : y ∈ active (pitch N) s x ∨ y ∈ active (pitch N) s z
  · exact hp.smul _ (hf y ha)
  · rw [weight_zero hy (not_or.mp ha).1, weight_zero hy (not_or.mp ha).2, sub_zero,
      zero_smul, abs_zero, zero_mul]
    exact hp.zero

end

/-- A mesh of the required size. -/
structure Grid [Freq] (K : Hy (Set A)) (s : Hy (Finset A)) : Prop where
  mesh : Ev (Mesh K (pitch Freq.N) s)
  cost : Ev ((s.card : ℝ) ≤ Real.exp (Real.log Freq.N ^ 3))

namespace Grid
open scoped Ultra.Grow

variable [Freq]
local notation "N" => Freq.N

variable {K : Hy (Set A)} {s : Hy (Finset A)} {x z y : Hy A}

theorem exists_at [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (hb : Ev (∀ x ∈ K, ‖x‖ ≤ N)) (hx : Ev (x ∈ K)) :
    ∃ s : Hy (Finset A), Grid K s ∧ Ev (x ∈ s) := by
  have hb' : Ev (∀ x ∈ K, dist x 0 ≤ N) := by simpa only [dist_zero_right]
  have : Ev (∃ s, Mesh K (pitch N) s ∧ x ∈ s) := by
    filter_upwards [hb', hx, Freq.huge.pos] with _ hb hx hn
    exact exists_mesh_at (pitch_pos _) hn.le hb hx
  obtain ⟨s, hs⟩ := ev_exists.mp this
  refine ⟨s, ⟨hs.mono And.left, ?_⟩, hs.mono And.right⟩
  filter_upwards [hs, hb', Freq.huge.pos, Freq.huge.log.const_lt (Module.finrank ℝ A * 2),
    Freq.huge.log.const_lt 4] with _ hs hb hn hk hl
  exact (hs.1.card_le hn.le hb).trans (pitch_card hn hk.le hl.le)

variable (g : Grid K s)
include g

theorem sub (hy : Ev (y ∈ s)) : Ev (y ∈ K) := by
  filter_upwards [hy, g.mesh] with _ hy m using m.sub hy

omit g in
theorem active_near (hy : Ev (y ∈ active (pitch N) s x)) :
    Ev (y ∈ s) ∧ Tiny (dist x y) := by
  refine ⟨hy.mono fun h => active_subset h, ?_⟩
  have hd : Ev (0 ≤ dist x y ∧ dist x y < pitch N) :=
    hy.mono fun h => ⟨dist_nonneg, active_dist h⟩
  fgrow [hd, pitch_tiny]

theorem exists_near (hx : Ev (x ∈ K)) :
    ∃ y : Hy A, Ev (y ∈ s) ∧ Tiny (dist x y) := by
  have hi : Ev (∃ y, y ∈ active (pitch N) s x) := by
    filter_upwards [g.mesh, hx] with _ m hx using m.active_nonempty hx
  exact (ev_exists.mp hi).imp fun _ => active_near

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [gr : GRel R b]
variable {p : Hy (Gauge E)} {f : Hy (A → E)} {v : Hy E} {r : Hy ℝ}

include gr

theorem bound (hx : Ev (x ∈ K)) (hp : EvValid p)
    (hf : ∀ y : Hy A, Ev (y ∈ s) → Tiny (dist x y) → GBound R p (f y) r) :
    GBound R p (blend N s x f) r := by
  obtain ⟨t, ht, _, h⟩ := hp.uniform_const (· ∈ active (pitch N) s x) f r
    fun y hy => hf y (active_near hy).1 (active_near hy).2
  refine ⟨t, ?_, ht⟩
  filter_upwards [g.mesh, hx, hp, h] with _ m hx hp h using blend_ball m hx hp h

theorem bound_sub (hx : Ev (x ∈ K)) (hp : EvValid p)
    (hf : ∀ y : Hy A, Ev (y ∈ s) → Tiny (dist x y) → GBound R p (f y - v) r) :
    GBound R p (blend N s x f - v) r := by
  refine (g.bound (f := f - fun _ => v) hx hp hf).congr ?_
  filter_upwards [g.mesh, hx] with _ m hx
  rw [map_sub, blend_const m hx]

omit g in
theorem bound_move (hd : Tiny (dist x z)) (hp : EvValid p)
    (hf : ∀ y : Hy A, Ev (y ∈ s) → Tiny (dist x y) → GBound R p (f y) r) :
    GBound R p (blend N s x f - blend N s z f) (swing N s x z * r) := by
  obtain ⟨t, ht, _, h⟩ := hp.uniform_const
    (fun y => y ∈ active (pitch N) s x ∨ y ∈ active (pitch N) s z) f r fun y hy => by
      rcases ev_or.mp hy with hy|hy
      · exact hf y (active_near hy).1 (active_near hy).2
      · refine hf y (active_near hy).1 ((hd.add (active_near hy).2).of_bound ?_)
        have : Ev (0 ≤ dist x y ∧ dist x y ≤ dist x z + dist z y) :=
          .of_forall ⟨dist_nonneg, dist_triangle _ _ _⟩
        ugrow [this]
  refine ⟨_, ?_, GRel.mul_right (.refl _) ht⟩
  filter_upwards [hp, h] with _ hp h using blend_ball_move hp h

omit gr

theorem fuzz {X V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (hx : Ev (x ∈ K)) {f : Hy (A → X → V)} {v : Hy (X → V)}
    (hf : ∀ y : Hy A, Ev (y ∈ s) → Tiny (dist x y) → f y ≋ v) :
    blend N s x f ≋ v := by
  intro a
  have h : blend N s x (fun y => f y a) - v a ≺₀g[poly, Gauge.ofNorm] 1 :=
    g.bound_sub hx (.of_forall Gauge.ofNorm_valid) fun y hy hxy =>
      gbound_ofNorm_iff.mpr (Or.inr ((hf y hy hxy).norm_sub a))
  have hd : dist (blend N s x f a) (v a) ≺₀[poly] 1 := by
    simp only [dist_eq_norm]
    exact gbound_ofNorm_iff.mp (h.congr (.of_forall (congrArg (· - v a)
      (map_blend (LinearMap.proj a) f).symm)))
  exact hd.elim Tiny.of_zero id

open Filter
open scoped Topology

/-- Internal continuity follows by testing tiny increments (here at an
arbitrary power compared to the test tolerance) of both point and weights. -/
theorem continuous {f : Hy (A → E)} (hp : EvValid p)
    (m : Hy ℕ)
    (h : ∀ (ε : Hy ℝ) (x z : Hy A), Ev (0 < ε) → Tiny ε → Ev (x ∈ K) → Ev (z ∈ K) →
      Ev (dist x z ≤ ε^m) → Ev (swing N s x z ≤ ε^m) → Ev (p (f z - f x) ε)) :
    Ev (∀ x ∈ K, p.Tendsto f (𝓝[K] x) (f x)) := by
  have u : Ev (∀ ε x z, ε ∈ Set.Ioc 0 (pitch N) → x ∈ K → z ∈ K → dist x z ≤ ε^m →
      swing N s x z ≤ ε^m → p (f z - f x) ε) := by
    simp only [ev_forall, ev_imp, Set.mem_Ioc, ev_and]
    intro ε x z hε
    exact h ε x z hε.1 (by fgrow [hε, pitch_tiny])
  filter_upwards [g.mesh, hp, u] with _ hg hp u x hx ε hε
  let t := min ε (pitch N)
  have ht : t ∈ Set.Ioc 0 (pitch N) := ⟨lt_min hε (pitch_pos N), min_le_right ..⟩
  have sw : ContinuousAt (swing N s x) x :=
    tendsto_finsetSum _ fun y _ => (continuousAt_const.sub (hg.continuousAt_weight hx y)).abs
  have hd : ContinuousAt (dist x) x := continuousAt_const.dist continuousAt_id
  have ha : 0 < t^m := pow_pos ht.1 _
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hd.eventually (gt_mem_nhds ((dist_self x).trans_lt ha))),
    mem_nhdsWithin_of_mem_nhds (sw.eventually (gt_mem_nhds (swing_self.trans_lt ha)))]
    with z hz hd sw
  exact hp.mono (u _ _ _ ht hx hz hd.le sw.le) (min_le_left ..)

end Grid

end

/-! ## Between-node interpolation for the vacuum solve -/

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl
open scoped Render.ModuleShortcut

local notation "N" => Freq.N

section Fade

open Set MeasureTheory

variable [Freq] {f g : Hy Tensor}

/-- Integrability along any continuous parametrization, no need to
check avoidance of zero. -/
theorem line_integrable (hf : CReg f) (i : Fin 4) :
    Ev (∀ seg : ℝ → V 4, Continuous seg →
      IntegrableOn (fun s => rpd i f (seg s)) (Ioc 0 1)) := by
  have hg := (hf.rpd (.refl _) i).scC (.of_forall le_rfl) 0
  filter_upwards [hg.mem] with _ h seg hc
  obtain ⟨_, he⟩ := h
  have hb := (scC_ball zero_lt_one).mp he _ le_rfl
  have hm : Measurable (rpd i f) :=
    measurable_of_continuousOn_compl_singleton 0 fun _ hx =>
      (hb.1.contDiffAt hx).continuousAt.continuousWithinAt
  exact Integrable.of_bound (hm.comp hc.measurable).aestronglyMeasurable _
    (.of_forall fun _ => CdBall.eval hb _)

theorem LineFade.transfer (h : LineFade f) (hf : CReg f) (hg : CReg g) (hd : f ≋ g) :
    LineFade g := by
  intro ζ hζ hζ' i x v hx hv
  let seg : Hy (ℝ → V 4) := fun s => x + (s * rad x) • v
  let u : Hy (Tensor → _) := fun w => ∫ s in Ioc (0:ℝ) 1, rpd i w (seg s)
  have hu : ‖u f‖ ≺ₛ 1 := h ζ hζ hζ' i x v hx hv
  have he : Ev (‖u f - u g‖ ≤ N⁻¹) := by
    have ht : Ev (∀ y, ‖rpd i f y - rpd i g y‖ ≤ N⁻¹) := by
      refine ev_forall.mpr fun y => ?_
      have hr := (hd.rpd hf hg i).norm_sub y
      filter_upwards [(Tiny.rel hr Freq.tame.inv).strict.lt, Freq.huge.pos] with _ h hN
      rw [abs_of_pos (inv_pos.mpr hN)] at h
      exact (le_abs_self _).trans h.le
    filter_upwards [ht, line_integrable hf i, line_integrable hg i] with _ ht hf hg
    have hc : Continuous seg := continuous_const.add
      ((continuous_id.mul continuous_const).smul continuous_const)
    unfold u
    rw [← integral_sub (hf _ hc) (hg _ hc)]
    refine (norm_setIntegral_le_of_norm_le_const (by simp) (fun s _ => ht (seg s))).trans ?_
    simp
  have hb : Ev (0 ≤ ‖u g‖ ∧ ‖u g‖ ≤ ‖u f‖ + N⁻¹) :=
    he.mono fun he => ⟨norm_nonneg _, by
      linarith only [he, norm_sub_norm_le (u g) (u f), norm_sub_rev (u f) (u g)]⟩
  change ‖u g‖ ≺ₛ 1
  dgrow [freq_hints, hu, hb]

end Fade

section Move

variable [Freq] [Later] [YSpaceAPI] {C : Hy Calendar} {t : Tune} {d d' : Hy Core} {i : ℕ}
    {y : Hy Y}

theorem Nearby.move_y (hn : Nearby C d d') (hc : Calendar.Good C) (ht : t.Good)
    (hd : Ev (d ∈ C.K)) (hd' : Ev (d' ∈ C.K)) (hi : RunLevel t i) :
    Ev (∀ y r, yG N C t.beta d i y r → yG N C t.beta d' i y (2*r)) :=
  (YSpaceAPI.move hc ht hd hd' hn hi).mono fun h _ _ hy =>
    ⟨h _ _ hy.1, (yG_valid.mono hy (by linarith only [yG_valid.nonneg hy])).2⟩

theorem BudgetY.move (hy : BudgetY C t d i y) (hn : Nearby C d d') (hc : Calendar.Good C)
    (ht : t.Good) (hd : Ev (d ∈ C.K)) (hd' : Ev (d' ∈ C.K)) (hi : RunLevel t i) :
    BudgetY C t d' i y := by
  obtain ⟨r, hy, hr⟩ := hy
  exact ⟨2*r, ((hn.move_y hc ht hd hd' hi).and hy).mono fun e => e.1 _ _ e.2,
    by fgrow [hr]⟩

end Move

variable {A : Type*} [NormedAddCommGroup A]

/-- Interpolation with macro data attached at every parameter. -/
def readPage (n : ℝ) (s : Finset A) (g : A → Page) (x : A) : Page where
  d := (g x).d
  X y := blend n s x fun a => (g a).X y
  V y := blend n s x fun a => (g a).V y

variable [Freq]

/-- Family of wave constructions over the mesh, coherent at nearby
nodes. `g` also stores the macro datum at *every* parameter. -/
structure Reel (C : Hy Calendar) (t : Tune) (K : Hy (Set A))
    (s : Hy (Finset A)) (g : Hy (A → Page)) : Prop extends Grid K s where
  cal : Calendar.Classic C
  tune : t.Good
  mem ⦃x : Hy A⦄ : Ev (x ∈ K) → Ev ((g x).d ∈ C.K)
  lip ⦃x z : Hy A⦄ : Ev (x ∈ K) → Ev (z ∈ K) →
    (g x).d - (g z).d ≲g[poly, C.macroG] dist x z
  node ⦃x : Hy A⦄ : Ev (x ∈ s) → Ready C t (g x).d (g x).X (g x).V
  sync ⦃x z : Hy A⦄ ⦃y : Hy Y⦄ :
    Ev (x ∈ s) → Ev (z ∈ s) → Tiny (dist x z) → BudgetY C t (g x).d bottomLevel y →
    (g x).X y ≋ (g z).X y

/-- Quantitative motion of the construction, to verify continuity.
We allow the wave prescription to change, at scale `τ`, and assume
that the macro data move much less even than that scale. -/
structure Page.Drift (C : Hy Calendar) (t : Tune) (D E : Hy Page) (τ : Hy ℝ) : Prop where
  pos : Ev (0 < τ)
  tiny : Tiny τ
  macro_diff : D.d - E.d ≺₀g[poly, C.macroG] τ
  wave ⦃y : Hy Y⦄ : BudgetY C t D.d bottomLevel y →
    CNice subpow N (N⁻¹*τ) (D.X y - E.X y)
  splitting ⦃y : Hy Y⦄ : BudgetY C t D.d bottomLevel y →
    D.V y - E.V y ≲g[subpow, vG N t.beta D.d t.k] τ * splitRate t

namespace Reel

variable {C : Hy Calendar} {t : Tune} {K : Hy (Set A)} {s : Hy (Finset A)}
    {g : Hy (A → Page)} (h : Reel C t K s g)
    {x z a : Hy A} {y : Hy Y}

local notation "page" => readPage N s g

include h

theorem near (hx : Ev (x ∈ K)) (hz : Ev (z ∈ K)) (ht : Tiny (dist x z)) :
    Nearby C (g x).d (g z).d :=
  (h.lip hx hz).trans_rel (Budget.StrictBound.little ht)

theorem at_node (hx : Ev (x ∈ s)) :
    Ev (page x = g x) := by
  filter_upwards [h.mesh, hx] with _ m hx
  simp only [readPage, blend_exact m hx]

omit [Freq] h in
theorem blend_poly {n : ℕ} {B : ℝ} {u : Finset A} {f : A → Y → Tensor} (z : A)
    (hf : ∀ a ∈ u, LinePoly n (f a)) :
    LinePoly n (fun y => blend B u z (fun a => f a y)) := by
  simp only [blend_apply]
  exact LinePoly.sum _ fun a ha => (hf a ha).const_smul _

theorem polynomial (x : Hy A) :
    ∃ n : ℕ, Ev (LinePoly n (page x).X ∧ LinePoly n (page x).V) := by
  obtain ⟨n, hn⟩ := uniformize
    (fun n a => a ∈ s → LinePoly n (g a).X ∧ LinePoly n (g a).V)
    (.of_forall fun _ _ _ e h ha => ⟨(h ha).1.mono e, (h ha).2.mono e⟩)
    fun a => by
      simp only [ev_imp]
      by_cases ha : Ev (a ∈ s)
      · obtain ⟨n, hn⟩ := (h.node ha).polynomial
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun e => (ha e).elim⟩
  exact ⟨n, hn.mono fun e =>
    ⟨blend_poly _ fun a ha => (e a ha).1, blend_poly _ fun a ha => (e a ha).2⟩⟩

variable [Later] [YSpaceAPI]

theorem send (hx : Ev (x ∈ K)) (hy : BudgetY C t (g x).d bottomLevel y)
    (ha : Ev (a ∈ s)) (hd : Tiny (dist x a)) :
    BudgetY C t (g a).d bottomLevel y :=
  hy.move (h.near hx (h.sub ha) hd) h.cal.toGood h.tune (h.mem hx) (h.mem (h.sub ha)) h.tune.bot_run

theorem fuzz_node (hx : Ev (x ∈ K)) (hy : BudgetY C t (g x).d bottomLevel y)
    (ha : Ev (a ∈ s)) (hd : Tiny (dist x a)) :
    (page x).X y ≋ (g a).X y := by
  refine h.toGrid.fuzz hx fun b hb hb' =>
    h.sync hb ha ?_ (h.send hx hy hb hb')
  have e : Ev (0 ≤ dist b a ∧ dist b a ≤ dist x b + dist x a) :=
    .of_forall ⟨dist_nonneg, dist_triangle_left ..⟩
  fgrow [hd, hb', e]

theorem nice (hx : Ev (x ∈ K)) (hy : BudgetY C t (g x).d bottomLevel y) :
    CNice subpow N N⁻¹ ((page x).X y) :=
  have hn : Ev (1 ≤ N) := Freq.huge.one_lt.mono fun h => h.le
  cnice_of_scC hn fun k =>
    h.toGrid.bound hx scC_evValid fun _ ha hd =>
      ((h.node ha).wave (h.send hx hy ha hd)).nice.scC hn k

theorem fade (hx : Ev (x ∈ K)) (hy : BudgetY C t (g x).d bottomLevel y) :
    LineFade ((page x).X y) := by
  obtain ⟨a, ha, hd⟩ := h.exists_near hx
  have hya := h.send hx hy ha hd
  exact ((h.node ha).fade hya).transfer
    (((h.node ha).wave hya).nice.reg subpow_le_poly Freq.tame Freq.tame.inv.1)
    ((h.nice hx hy).reg subpow_le_poly Freq.tame Freq.tame.inv.1)
    (h.fuzz_node hx hy ha hd).symm

section Split

variable [ProjectionAPI]

/-- Freeze at a node's choice of the splitting piece. -/
theorem freeze (hx : Ev (x ∈ K)) (hy : BudgetY C t (g x).d bottomLevel y)
    (ha : Ev (a ∈ s)) (hd : Tiny (dist x a)) :
    MainWave (g x).d ((page x).X y) ∧
      PaidSplit t (g x).d y ((page x).X y) ((g a).V y) :=
  have hya := h.send hx hy ha hd
  ProjectionAPI.move h.cal.toGood h.tune (h.mem (h.sub ha)) (h.mem hx)
    (h.near hx (h.sub ha) hd).symm hya ((h.node ha).wave hya) ((h.node ha).paid hya)
    (h.nice hx hy) (h.fuzz_node hx hy ha hd).symm

theorem paid (hx : Ev (x ∈ K)) (hy : BudgetY C t (g x).d bottomLevel y) :
    PaidSplit t (g x).d y ((page x).X y) ((page x).V y) where
  cost := h.toGrid.bound hx vG_evValid fun _ ha hd => (h.freeze hx hy ha hd).2.cost
  err := by
    let L : Hy (Tensor →ₗ[ℝ] Tensor) := lhsL ℝ (g x).d
    let u : Hy Tensor := residue N t.ag (g x).d (crop (cropFreq N t.beta) y) ((page x).X y)
    have he : blend N s x (fun a => u - L ((g a).V y))
        ≲g[subpow, plusG N t.k] splitRate t :=
      h.toGrid.bound hx twoG_evValid fun _ ha hd => (h.freeze hx hy ha hd).2.err
    refine he.congr ?_
    filter_upwards [h.mesh, hx] with _ m hx
    show blend _ _ _ ((fun _ => u) - _) = u - L (blend N s x (fun a => (g a).V y))
    rw [map_sub, blend_const m hx, map_blend]

theorem ready (hx : Ev (x ∈ K)) :
    Ready C t (page x).d (page x).X (page x).V where
  polynomial := h.polynomial x
  fade _ hy := h.fade hx hy
  paid _ hy := h.paid hx hy
  wave _ hy :=
    let ⟨_, ha, hd⟩ := h.exists_near hx
    (h.freeze hx hy ha hd).1

end Split

/-- Preservation of a common period. -/
theorem ready_loops {k : Hy ℕ} (hx : Ev (x ∈ K))
    (hl : ∀ a : Hy A, Ev (a ∈ s) → ReadyLoops C t (g a).d k (g a).X (g a).V) :
    ReadyLoops C t (page x).d k (page x).X (page x).V := by
  intro y hy hu
  have ha : Ev (∀ a ∈ Packing.active (pitch N) s x,
      Loops k ((g a).X y) ∧ Loops k ((g a).V y)) := by
    simp only [ev_forall, ev_imp]
    intro a he
    obtain ⟨ha, hd⟩ := Grid.active_near he
    exact hl a ha y (h.send hx hy ha hd) hu
  filter_upwards [ha] with _ ha
  simp only [Loops, readPage, map_blend]
  exact ⟨blend_congr fun a he => (ha a he).1, blend_congr fun a he => (ha a he).2⟩

theorem drift [ProjectionAPI] {ε : Hy ℝ} (hε : Ev (0 < ε)) (ht : Tiny ε)
    (hx : Ev (x ∈ K)) (hz : Ev (z ∈ K))
    (hd : Ev (dist x z ≤ ε^3)) (hs : Ev (swing N s x z ≤ ε^3)) :
    Page.Drift C t (page x) (page z) (ε^2) := by
  have hd' : dist x z ≲ ε^3 := .of_le (.of_forall dist_nonneg) hd
  have hn : Tiny (dist x z) := by fgrow [hd', ht]
  have hs' : swing N s x z ≲ₛ ε^2 := .trans
    (.of_le (.of_forall swing_nonneg) hs) (by fgrow [ht])
  have hp : Ev (1 ≤ N) := Freq.huge.one_lt.mono fun e => e.le
  refine ⟨hε.mono fun h => pow_pos h _, by fgrow [ht],
    (h.lip hx hz).trans_rel (by fgrow [hd', ht]), ?_, ?_⟩
  · intro y hy
    exact cnice_of_scC hp fun i =>
      (Grid.bound_move hn scC_evValid (f := fun a => (g a).X y) fun _ ha d =>
        ((h.node ha).wave (h.send hx hy ha d)).nice.scC hp i).trans
          ((hs'.mul (.refl _)).trans (.of_ev_eq (.of_forall (mul_comm ..))))
  · intro y hy
    exact (Grid.bound_move hn vG_evValid (f := fun a => (g a).V y) fun _ ha d =>
      (h.freeze hx hy ha d).2.cost).trans (hs'.mul (.refl _))

end Reel

/-! ## Effect on the fixed point -/

namespace Page

/-- The metric at a given input. -/
def metric (D : Page) (y : Y) :=
  D.d.g + pert (D.X y) y

/-- Crude estimates. With ample room in regularity, using just jets
and allowing polynomial losses. The force estimate on a vacuum
difference minus a model term is for the force component of a fixed
point discrepancy (the estimate below assumes the support condition). -/
class CrudeAPI : Prop where
  regular [Freq] [Later] {C : Hy Calendar} {t : Tune} {d : Hy Core} {i : ℕ}
      {y : Hy Y} {r : Hy ℝ} :
    RunLevel t i → y ≲g[poly, yG N C t.beta d i] r → y.u ≲g[poly, cdGauge (i-5)] r
  force [Freq] [Later] {C : Hy Calendar} {t : Tune} {D E : Hy Page} {j : ℕ}
      {τ : Hy ℝ} {y z : Hy Y} :
    Calendar.Good C → t.Good → Ev (D.d ∈ C.K) → Ev (E.d ∈ C.K) →
    RunLevel t j → j + 100 ≤ t.k → Drift C t D E τ →
    BudgetY C t D.d t.k y →
    CNice subpow N N⁻¹ (D.X y) → CNice subpow N N⁻¹ (E.X y) →
    (z ≲g[poly, yG N C t.beta D.d (t.k-1)] τ) →
    let f : Hy Force :=
      vacuum D.d (D.X y) y - vacuum E.d (E.X y) y - model D.d (D.X y) y.u z
    Ev (Cap C.α f.2) →
    f ≲g[poly, forceG N C.α j] τ

theorem nice_cost {x : Hy Tensor} {r : Hy ℝ} (hx : CNice subpow N r x) (k : ℕ) :
    x ≲g[poly, cdGauge k] r := by
  have hn : Ev (1 ≤ N) := Freq.huge.one_lt.mono fun h => h.le
  refine ((scC_at Freq.huge.pos (hx.scC hn k) (.of_forall le_rfl)).mono subpow_le_poly).trans ?_
  exact ((Tame.pow Freq.tame k).1.mul (.refl _)).trans (.of_ev_eq (.of_forall (one_mul _)))

variable {C : Hy Calendar} {t : Tune} {p : Hy Proposal} {pipe : Hy Pipe}
    {D E : Hy Page} {i j : ℕ} {a b : Hy Pair} {τ : Hy ℝ}

local notation "YG" => yG N C t.beta D.d
local notation "R" => radius N t.δ

theorem radius_tame : Tame R := by
  unfold radius
  exact Freq.tame.rpow_posBase Freq.huge.pos _

theorem weight_tame : Tame (weight N t) :=
  Tame.mul radius_tame (Freq.tame.rpow_posBase Freq.huge.pos _)

theorem demand_tame : Tame (demand N t) :=
  Tame.mul radius_tame (Freq.tame.rpow_posBase Freq.huge.pos _)

theorem move_input [Later] [CrudeAPI] {y z : Hy Y}
    (h : Ready C t D.d D.X D.V) (hi : RunLevel t i) (hy : BudgetY C t D.d i y)
    (hτ : Ev (0 < τ)) (hb : τ ≲ 1)
    (hz : Ev (YG i (z-y) (R*τ))) :
    D.metric z - D.metric y ≲g[poly, cdGauge (i-5)] τ := by
  obtain ⟨w, hw, he⟩ := direction hτ hz
  have hu := (CrudeAPI.regular hi (GBound.of_ball hz)).trans
    (show R*τ ≲[poly] τ by fgrow [radius_tame (t := t)])
  have hx := nice_cost (h.nice_diff (hy.bot hi) (hw.bot hi) hb) (i-5)
  refine (cd_evValid.add hu (hx.trans (by fgrow [Freq.tame]))).congr ?_
  exact he.mono fun e => by
    rw [← e, map_sub]
    unfold metric pert
    rw [add_sub_add_left_eq_sub, add_sub_add_comm]

theorem Drift.near (he : Drift C t D E τ) : Nearby C D.d E.d :=
  he.macro_diff.trans (Budget.StrictBound.bound he.tiny)

/-- The other solution can be used as an input. -/
theorem use_other [Later] [YSpaceAPI]
    (he : Drift C t D E τ)
    (h : Good C t p pipe D Form.plain t.k) (hb : Solved C t p pipe E Form.plain i 0 b) :
    In C t D i b := by
  filter_upwards [he.near.symm.move_y h.cal h.tune hb.mem h.mem hb.level,
    hb.interior, hb.inside, radius_pos t.δ] with _ hy hi hin hr
  exact ⟨yG_valid.mono (hy _ _ hi) (by linarith only [hr]), hin.2⟩

theorem cushion_zero : Cushioned t i 0 τ :=
  ⟨0, scC_evValid.zero, by simp only [sub_self]; exact scC_evValid.zero,
    by simp only [sub_self]; exact twoG_evValid.zero⟩

theorem Solved.metric_gap [Later] [CrudeAPI] [CageAPI] {F : Hy Form} {q : Hy Force}
    (ha : Solved C t p pipe D F i q a) (hj : RunLevel t j) (hji : j < i) (hin : In C t D i b)
    (hp : Ev (0 < τ)) (ht : Tiny τ) (hg : b - D.step p F q b ≲g[poly, D.pairG N C t j] τ) :
    D.metric b.1 - D.metric a.1 ≲g[poly, cdGauge (j-5)] τ := by
  obtain ⟨r, hg, hr⟩ := hg
  let ρ : Hy ℝ := 2*r + τ
  have hp' : Ev (0 < ρ) := by
    filter_upwards [hp, hg] with _ hp hg
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (pairG_valid.nonneg hg)) hp
  have hs : ρ ≲[poly] τ := by unfold ρ; fgrow [hr]
  have hs' : ρ ≲ 1 := by fgrow [ht, hs]
  have hy : Ev (YG j (b.1-a.1) (R*ρ)) := by
    filter_upwards [ha.gap hj hji hin hg, Freq.huge.pos, hp] with _ hg hn hp
    exact ((pairG_ball hn).mp (pairG_valid.mono hg (le_add_of_nonneg_right hp.le))).1
  exact (move_input ha.ready hj (ha.inside.weaken hj.pos hji.le).y hp' hs' hy).trans hs

namespace Drift

variable [Later] [YSpaceAPI]
    (he : Drift C t D E τ)
    (h : Good C t p pipe D Form.plain t.k)
    (hb : Solved C t p pipe E Form.plain t.k 0 b)
include he h hb

/-- Control the first gap from changing page. -/
theorem y_gap (hj : RunLevel t j) (hjk : j < t.k) :
    b.1 - (D.step p Form.plain 0 b).1 ≲g[poly, YG j] τ := by
  have hi : RunLevel t (j+1) := ⟨hj.1.trans (Nat.le_succ _), hjk⟩
  have hd := (use_other he h hb).weaken hi.pos hi.2
  have hcost := (h.prop.lip h.mem hb.mem hj hjk (h.ansatz hi hi.2 hd.y)
    (hb.ansatz hi hi.2 ((hb.weaken hi hi.2).inside.y))
    he.pos (Budget.StrictBound.strict he.tiny).bound he.macro_diff
    (he.wave (hd.y.bot hi)) (by simp only [sub_self]; exact cushion_zero) hd.f).1
  have hv := cost_low (C := C) hj (he.splitting (hd.y.bot hi))
  have hv' := hv.trans ((Budget.Bound.refl _).mul (slack h.tune).1.bound)
  refine (((yG_evValid.sub hv' hcost).mono subpow_le_poly).trans
    (by fgrow [demand_tame (t := t)])).congr ?_
  filter_upwards [hb.fixed] with _ hf
  conv_rhs => lhs; rw [← hf]
  simp only [step, map_sub, Form.plain_split]
  abel

variable [CrudeAPI] (hj : RunLevel t j) (hjk : j + 100 ≤ t.k)
include hj hjk

/-- The second gap, via the vacuum equation instead of estimating
the motion of the proposal error separately. -/
theorem gap : b - D.step p Form.plain 0 b ≲g[poly, D.pairG N C t j] τ := by
  refine gbound_pairG.mpr ⟨(he.y_gap h hb hj (by omega)).trans
    (by fgrow [radius_tame (t := t)]), ?_⟩
  have hin := use_other he h hb
  let f : Hy Force := D.answer Form.plain b - E.answer Form.plain b -
    model D.d (D.X b.1) b.1.u (b.1 - (D.step p Form.plain 0 b).1)
  have ef : Ev (b.2 - (D.step p Form.plain 0 b).2 = f) := by
    filter_upwards [h.force_gap (q := 0) hin, hb.equation] with _ hg he
    change E.answer Form.plain b = 0 at he
    unfold f
    rwa [he]
  have hc : Ev (Cap C.α f.2) := by
    filter_upwards [hin, h.inward .zero hin, ef] with _ hi hi' ef
    rw [← ef]
    exact (forceG_valid.sub hi.2 hi'.1.2).2.1
  have hj' : RunLevel t (t.k-1) := ⟨hj.1.trans (by omega), Nat.sub_le ..⟩
  have hf := CrudeAPI.force h.cal h.tune h.mem hb.mem hj hjk he hin.y
    (h.ready.wave (hin.y.bot hb.level)).nice hb.wave.nice
    (he.y_gap h hb hj' (by omega)) hc
  exact (hf.congr (ef.mono Eq.symm)).trans (by fgrow [weight_tame (t := t)])

omit h in
/-- Effect of page motion on the central metric. -/
theorem metric_diff [CageAPI] (ha : Solved C t p pipe D Form.plain t.k 0 a) :
    E.metric b.1 - D.metric a.1 ≲g[poly, cdGauge (j-5)] τ := by
  have h := ha.toGood
  have hin := use_other he h hb
  have hm := ha.metric_gap hj (by omega) hin he.pos he.tiny (he.gap h hb hj hjk)
  have hd := h.cal.g_lower he.macro_diff.bound (j-5)
  have hx := nice_cost (he.wave (hin.y.bot hb.level)) (j-5)
  refine (cd_evValid.sub hm (cd_evValid.add hd (hx.trans (by fgrow [Freq.tame])))).congr ?_
  refine .of_forall ?_
  intro
  unfold metric pert
  change _ - ((D.d.g - E.d.g) + _) = _
  abel

end Drift

end Page

open Page

/-- Output metric for each parameter. -/
def renderPage (n : ℝ) (C : Calendar) (t : Tune) (p : Proposal)
    (s : Finset A) (g : A → Page) (x : A) :=
  let D := readPage n s g x
  D.metric (D.central n C t p).1

namespace Reel

variable [Later] [YSpaceAPI] [ProjectionAPI]
    {C : Hy Calendar} {t : Tune} {K : Hy (Set A)} {s : Hy (Finset A)}
    {g : Hy (A → Page)} {p : Hy Proposal} {pipe : Hy Pipe}
    (h : Reel C t K s g) (hp : GoodProposal C t p pipe)

include h hp

theorem good [DefectAPI] [ModelAPI] {x : Hy A} (hx : Ev (x ∈ K)) :
    Page.Good C t p pipe (readPage N s g x) Form.plain t.k :=
  good_plain h.cal h.tune hp (h.mem hx) (h.ready hx)

open scoped Topology in
theorem render_continuous [DefectAPI] [ModelAPI] [CageAPI] [CrudeAPI]
    {i : ℕ} (hi : i + 110 ≤ t.k) :
    Ev (∀ x ∈ K, (cdGauge i).Tendsto (renderPage N C t p s g) (𝓝[K] x)
      (renderPage N C t p s g x)) := by
  let j := max bottomLevel (i+5)
  have hjk : j + 100 ≤ t.k := by
    have := h.tune.k
    have := bottom_le_aux
    omega
  have hj : RunLevel t j := ⟨le_max_left .., by omega⟩
  refine h.continuous cd_evValid 3 fun ε x z hε ht hx hz hd hs => ?_
  have hm := (h.drift hε ht hx hz hd hs).metric_diff
    (h.good hp hz).central_solved hj hjk (h.good hp hx).central_solved
  have hm' := cash cd_evValid hm (show ε^2 ≺₀[poly] ε by fgrow [ht]) (hε.mono fun h => h.le)
    zero_lt_one
  simp only [div_one] at hm'
  exact hm'.mono fun h => CdBall.lower h (by omega)

end Reel

/-! ## Testing nearby requests -/

theorem Vague.command {C : Hy Calendar} {β : ℝ} {d : Hy Core}
    {i : ℕ} {r : Hy ℝ} {y : Hy Y}
    (h : Calendar.Good C) (j : ℕ) (hy : y ≲g[poly, yG N C β d i] r) :
    y.a ≲g[poly, cdGauge j] r :=
  (gbound_yG.mp hy).2.2.2.2.1.map ((h.budget j).mono fun hi _ hx => CdBall.lower hx hi)

namespace Page.Solved

variable [Later] [CrudeAPI] [CageAPI]
    {C : Hy Calendar} {t : Tune} {p : Hy Proposal} {pipe : Hy Pipe}
    {D : Hy Page} {F : Hy Form} {i : ℕ} {a : Hy Pair}
    {P : Hy (Tensor → Y → Prop)}
    (ha : Solved C t p pipe D F i 0 a) (hi : auxLevel ≤ i)
    (htest : ∀ (z : Hy Tensor) (c : Hy Pair),
      Solved C t p pipe D F auxLevel (z,0) c → Ev (P z c.1))

include ha hi htest

local notation "J" => densityLevel
local notation "FG" => forceG N C.α
local notation "W" => weight N t
local notation "S" => demand N t

/-- Return to jets, cashing any polynomial losses at the pitch scale. -/
private theorem offer :
    Ev (∀ (r : Tensor) (s : ℝ), 0 < s → s ≤ 1 → W * s ≤ S/4 →
      FG auxLevel (r,0) (W*s) →
      ∃ y, P r y ∧
        cdGauge (J+2) (pert (D.X y) y - pert (D.X a.1) a.1) ((pitch N)⁻¹*s) ∧
        cdGauge (J+2) (y.a - a.1.a) ((pitch N)⁻¹*s)) := by
  have ha := ha.weaken ha.tune.aux_run hi
  simp only [ev_forall, ev_imp]
  intro r s hp hs he hr
  let q : Hy Force := (r,0)
  have hq : Request C t auxLevel q :=
    (hr.and he).mono fun h => forceG_valid.mono h.1 h.2
  let c : Hy Pair := D.solve N C t p F auxLevel q
  have hc : Solved C t p pipe D F auxLevel q c :=
    ha.toGood.solved bottom_lt_aux hq
  have hy := ha.compare hc ha.tune.bot_run
    bottom_lt_aux (r := s) ((hr.and Freq.huge.pos).mono fun e => by
      rw [sub_zero]
      exact forceG_mono e.2 ha.tune.bot_run.pos bottom_lt_aux.le e.1)
  have hz := move_input ha.ready ha.tune.bot_run (ha.inside.y.bot ha.level)
    (hp.mono fun h => mul_pos zero_lt_two h) (by dgrow [hp,hs]) hy
  have hb := Vague.command ha.cal (J+2) (GBound.of_ball hy)
  have hp' : Ev (0 < pitch N) := .of_forall (pitch_pos _)
  have hb' : Ev (0 ≤ (pitch N)⁻¹*s) :=
    (hp'.and hp).mono fun h => (mul_pos (inv_pos.mpr h.1) h.2).le
  have hm := cash cd_evValid hz (by dgrow [hp,hp',pitch_tiny]) hb' zero_lt_one
  have hu := cash cd_evValid hb
    (by dgrow [hp,hp',pitch_tiny,Page.radius_tame (t := t)]) hb' zero_lt_one
  simp only [metric, add_sub_add_left_eq_sub, div_one] at hm
  simp only [map_sub, div_one] at hu
  filter_upwards [hm, hu, htest _ _ hc] with _ hm hu hg
  exact ⟨_,hg,CdBall.lower hm (by rw [bottomLevel]; omega),hu⟩

/-- Perturb the request by a multiple of any regular direction.
The new unknown can be required to pass any test known for solves
on the auxiliary level, with Lipschitz closeness of the perturbation
and command. -/
theorem prox [SpaceHAPI] :
    Ev (∀ (r : Tensor), (cdGauge auxLevel).mem r →
      ∃ e > 0, ∃ H > 0, ∀ s : ℝ, 0 < s → s ≤ e →
        ∃ y, P (s • r) y ∧
          cdGauge (J+2) (pert (D.X y) y - pert (D.X a.1) a.1) (H*s) ∧
          cdGauge (J+2) (y.a - a.1.a) (H*s)) := by
  filter_upwards [ha.offer hi htest, weight_pos (t := t), demand_pos (t := t), Freq.huge.pos]
    with _ h hw hs hn r hr
  have hi : 4 ≤ auxLevel := by rw [auxLevel]; omega
  obtain ⟨B,hB⟩ : (plusG N auxLevel).mem r :=
    (twoG_mem hn (sExp_le (by omega))).mpr
      ((drop_cd_hLoc (by exact_mod_cast hi) le_rfl).mem hr)
  let L := (B+1)/W
  have hB0 := twoG_valid.nonneg hB
  have hL : 0 < L := by unfold L; positivity
  have hc : 0 < min 1 (S/4/W) := by positivity
  refine ⟨_/L, div_pos hc hL, _, mul_pos (inv_pos.mpr (pitch_pos N)) hL, ?_⟩
  intro s hp hq
  rw [le_div_iff₀' hL, le_min_iff, le_div_iff₀' hw] at hq
  simp only [mul_assoc]
  apply h _ _ (mul_pos hL hp) hq.1 hq.2
  have := twoG_valid.smul s (twoG_valid.mono hB (show B ≤ B+1 by linarith))
  rw [abs_of_pos hp] at this
  rw [← mul_assoc, show W * L = B+1 from mul_div_cancel₀ _ hw.ne', mul_comm]
  exact ⟨this, (capG_valid twoG_valid).zero_of_nonneg (by positivity)⟩

end Page.Solved

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
