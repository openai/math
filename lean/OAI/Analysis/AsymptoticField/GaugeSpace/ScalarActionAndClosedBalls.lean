module

public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.GaugeSpace.Basic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Gauges with Col scalar multiplication and closed balls

`Pay g` ensures closedness, saturation and (given a complete ambient
space) completeness. We get sharp Cauchy estimates from absolute
bounds: see `Pay.line`, `Pay.lip`, `Pay.strict`. Crucially,
no constants comparing the gauges to ambient norms enter the estimates.
We also have Picard iteration in this setting.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section

namespace GaugeSpace.Gauge

open AsymptoticField Filter Topology

variable [Scale]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Scaling limit norm bookkeeping: compatible with `𝓡` scaling;
closed balls; sharp (closed in radius); bounded. -/
structure Pay (g : Gauge X) : Prop where
  smul ⦃r s : ℝ⦄ ⦃x⦄ ⦃a : 𝓡⦄ : g.B x r → ‖a‖ ≤ Real.exp s → g.B (a • x) (r + s)
  closed (r) : IsClosed {x | g.B x r}
  radial ⦃r x⦄ : (∀ s, r < s → g.B x s) → g.B x r
  bound : ∃ C : ℝ, ∀ ⦃r x⦄, g.B x r → ‖x‖ ≤ Real.exp (r + C)

namespace Pay

variable {g : Gauge X} {x : X} {r : ℝ}

theorem cpow (g' : Pay g) (hx : g.B x r) (s) :
    g.B (cpowN s • x) (r + s) :=
  g'.smul hx (norm_cpowN _).le

theorem unit (g' : Pay g) (hx : g.B x r) {a : 𝓡} (ha : ‖a‖ ≤ 1) :
    g.B (a • x) r := by
  simpa using g'.smul hx (s := 0) (by simpa using ha)

theorem saturated (g' : Pay g) (r : ℝ) : Saturated {x | g.B x r} := by
  intro x hx
  refine g'.radial fun s hs => ?_
  have := g'.cpow (hx (cpowN (r - s)) (by simp [hs])) (s - r)
  simpa [smul_smul, ← cpowN_add] using this

theorem disk (g' : Pay g) (r : ℝ) : IsDisk {x | g.B x r} :=
  ⟨g.zero, fun _ _ => g.add, fun _ _ ha hx => g'.unit hx ha⟩

theorem box (g' : Pay g) (r : ℝ) : IsBox {x | g.B x r} := by
  obtain ⟨C, hC⟩ := g'.bound
  refine ⟨g'.disk r, g'.closed r, isBounded_iff_forall_norm_le.mpr ?_⟩
  exact ⟨_, fun _ hx => hC hx⟩

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] (g' : Pay g)
    {f : ι → X} (h : Tendsto f l (𝓝 x)) (hb : ∀ᶠ i in l, g.B (f i) r) :
    g.B x r :=
  (g'.closed r).mem_of_tendsto h hb

theorem tiny {ι : Type*} {l : Filter ι} (g' : Pay g)
    {r : ι → ℝ} (hr : Tendsto r l atBot)
    {f : ι → X} (hb : ∀ᶠ i in l, g.B (f i) (r i)) :
    Tendsto f l (𝓝 0) := by
  obtain ⟨C, hC⟩ := g'.bound
  exact squeeze_zero_norm' (hb.mono fun _ h => hC h)
    (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ hr))

theorem separated (g' : Pay g) : g.Separated :=
  fun _ h => tendsto_nhds_unique tendsto_const_nhds (g'.tiny tendsto_id (Eventually.of_forall h))

theorem complete [CompleteSpace X] (g' : Pay g) : g.Complete :=
  complete_of_closed_bounded g'.closed g'.bound

/-! ## Constructions -/

theorem shift (g' : Pay g) (t : ℝ) : Pay (g.shift t) where
  smul {r s _ _} hx ha := (g'.smul hx ha).mono (le_of_eq (add_right_comm r t s))
  closed _ := g'.closed _
  radial {r} _ hx := g'.radial fun s hs => by
    simpa only [Gauge.shift, sub_add_cancel] using hx (s - t) (lt_sub_iff_add_lt.mpr hs)
  bound := by
    obtain ⟨C, hC⟩ := g'.bound
    exact ⟨t + C, fun _ _ hx => by rw [← add_assoc]; exact hC hx⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {h : Gauge Y}

theorem prod (g' : Pay g) (h' : Pay h) : Pay (g.prod h) where
  smul _ _ _ _ hx ha := ⟨g'.smul hx.1 ha, h'.smul hx.2 ha⟩
  closed r := (g'.closed r).prod (h'.closed r)
  radial _ _ hb := ⟨g'.radial fun s hs => (hb s hs).1, h'.radial fun s hs => (hb s hs).2⟩
  bound := by
    obtain ⟨c, hc⟩ := g'.bound
    obtain ⟨d, hd⟩ := h'.bound
    exact ⟨max c d, fun _ _ hx => max_le ((hc hx.1).trans (by gcongr; exact le_max_left _ _))
      ((hd hx.2).trans (by gcongr; exact le_max_right _ _))⟩

theorem pi {ι : Type*} [Fintype ι]
    {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝓡 (Z i)]
    {g : ∀ i, Gauge (Z i)} (hg : ∀ i, Pay (g i)) :
    Pay (pi g) where
  smul _ _ _ _ hx ha i := (hg i).smul (hx i) ha
  closed r := by
    change IsClosed {x : ∀ i, Z i | ∀ i, (g i).B (x i) r}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => ((hg i).closed r).preimage (continuous_apply i)
  radial _ _ hb i := (hg i).radial fun s hs => hb s hs i
  bound := by
    choose c hc using fun i => (hg i).bound
    obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
    refine ⟨C, fun _ _ hx => (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i =>
      (hc i (hx i)).trans ?_⟩
    gcongr
    exact hC (Set.mem_range_self i)

/-- Transfer through a continuous homogeneous map that dominates
the norm. -/
theorem of_map (h' : Pay h) (f : X → Y) (cont : Continuous f)
    (linear : ∀ (a : 𝓡) x, f (a • x) = a • f x)
    (norm_le : ∀ x, ‖x‖ ≤ ‖f x‖)
    (iff : ∀ x r, g.B x r ↔ h.B (f x) r) : Pay g where
  smul _ _ _ _ hx ha := (iff ..).mpr (by rw [linear]; exact h'.smul ((iff ..).mp hx) ha)
  closed r := by
    simp_rw [iff]
    exact (h'.closed r).preimage cont
  radial _ _ hb := (iff ..).mpr (h'.radial fun s hs => (iff ..).mp (hb s hs))
  bound := by
    obtain ⟨C, hC⟩ := h'.bound
    exact ⟨C, fun _ _ hx => (norm_le _).trans (hC ((iff ..).mp hx))⟩

/-! ## Cauchy estimates -/

variable [IsUltrametricDist X] [CompleteSpace X]
variable (g' : g.Pay)
include g'

/-- Stripping the constant coefficient of an analytic disc preserves
the gauge bound. -/
theorem tail {f : 𝓡 → X} (hf : Disc f) (hb : ∀ z, ‖z‖ < 1 → g.B (f z) r) :
    Disc (dslope f 0) ∧ ∀ z, ‖z‖ < 1 → g.B (dslope f 0 z) r := by
  obtain ⟨_, hC⟩ := g'.bound
  have ht := (hf.bdisc (fun z hz => hC (hb z hz))).dslope_zero
  have nz z (hz : ‖z‖ < 1) (hne : z ≠ 0) : g.B (dslope f 0 z) r := by
    obtain ⟨_, ha, e⟩ := hf.schwarz_exact (g'.disk _) (g'.closed _) (g'.saturated _) hb hz
    rwa [(smul_right_inj hne).mp ((smul_dslope_zero f z).trans e.symm)]
  refine ⟨fun _ => ht.tate, fun z hz => ?_⟩
  rcases ne_or_eq z 0 with h | rfl
  · exact nz z hz h
  · refine g'.limit ((ht.differentiableAt hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (l := 𝓝[≠] (0 : 𝓡)) ?_
    filter_upwards [self_mem_nhdsWithin, tendsto_norm_nhdsNE_zero.eventually
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))] with z ne hz
    exact nz z hz ne

variable (h' : h.Pay) {s : ℝ} {f : Y → X} (hf : RigOn f {y | h.B y s})
  (hb : ∀ y, h.B y s → g.B (f y) r)
include h' hf hb

/-- Along one line, estimate the derivative and Taylor error. -/
private theorem estimates {a v t} (ha : h.B a s) (hv : h.B v t) :
    g.B (lineDeriv 𝓡 f a v) (r + (t - s)) ∧
    (t ≤ s → g.B (f (a + v) - f a - lineDeriv 𝓡 f a v) (r + (t - s) + (t - s))) := by
  -- Probe along a scaled line.
  let w := cpowN (s - t) • v
  have hw : h.B w s := (h'.cpow hv _).mono (by linarith only)
  have e : cpowN (t - s) • w = v := by simp [w, smul_smul, ← cpowN_add]
  have hm z (hz : ‖z‖ < 1) : h.B (a + (z : 𝓡) • w) s := ha.add (h'.unit hw hz.le)
  obtain ⟨d, b⟩ := g'.tail (hf (.line _ _) hm) (fun z hz => hb _ (hm z hz))
  -- Derivative from first tail.
  have first : g.B (lineDeriv 𝓡 f a v) (r + (t - s)) := by
    rw [← e, lineDeriv_smul, lineDeriv]
    apply g'.cpow
    simpa only [dslope_same] using b 0 (by simp)
  refine ⟨first, fun ht => ?_⟩
  rcases ht.eq_or_lt with rfl | lt
  · rw [sub_self, add_zero] at first ⊢
    rw [add_zero]
    exact ((hb _ (ha.add hv)).sub (hb _ ha)).sub first
  · -- Error from second tail.
    rw [← e, lineDeriv_smul, lineDeriv]
    have second := (g'.tail d b).2 (cpowN (t - s)) (by simp [lt])
    simpa only [smul_dslope_zero, smul_sub, dslope_same, zero_smul, add_zero]
      using g'.cpow (g'.cpow second (t - s)) (t - s)

/-- Line derivative bound from absolute bound: the factor is output
radius / input radius. -/
theorem line {a v t} (ha : h.B a s) (hv : h.B v t) :
    g.B (lineDeriv 𝓡 f a v) (r + (t - s)) :=
  (g'.estimates h' hf hb ha hv).1

/-- Lipschitz from absolute bound: same factor. -/
theorem lip {a b} (ha : h.B a s) (hb' : h.B b s)
    {t} (hab : h.B (a - b) t) :
    g.B (f a - f b) (r + (t - s)) := by
  rcases le_total t s with ht | ht
  · obtain ⟨line, err⟩ := g'.estimates h' hf hb hb' hab
    have bnd := (err ht).mono (add_le_of_nonpos_right (sub_nonpos.mpr ht))
    simpa using bnd.of_sub line
  · exact ((hb _ ha).sub (hb _ hb')).mono (le_add_of_nonneg_right (sub_nonneg.mpr ht))

/-- Strict linearization: compute a difference by the line derivative.
Error as for `lip`, times relative radius around the base point. -/
theorem strict {a u v p q} (ha : h.B a s)
    (hp : p ≤ s) (hu : h.B (u - a) p) (hv : h.B (v - a) p)
    (hq : h.B (u - v) q) :
    g.B (f u - f v - lineDeriv 𝓡 f a (u - v)) (r + (q - s) + (p - s)) := by
  -- Start with step u - v based at a.
  let w := u - v
  have hw : h.B w (min p q) := by
    rcases min_choice p q with e | e <;> rw [e]
    · exact hu.trans hv.symm
    · exact hq
  have le := (min_le_left p q).trans hp
  have tip := (g'.estimates h' hf hb ha hw).2 le
  -- Move the step from a to v: cost the mixed difference by lip twice.
  have D : RigOn (fun z => f (z + w) - f z) {z | h.B z s} :=
    fun _ d m => (hf (d.add (.const w)) (fun z hz =>
      h.add (m z hz) (hw.mono le))).sub (hf d m)
  have mix := g'.lip h' D (fun _ hz =>
      g'.lip h' hf hb (hz.add (hw.mono le)) hz (by simpa using hq))
    ((hv.mono hp).of_sub ha) ha hv
  rw [show v + w = u by simp [w]] at mix
  apply mix.trans (tip.mono _)
  gcongr
  · exact min_le_right _ _
  · exact min_le_left _ _

end Pay

/-! ## Contraction mapping in a Pay gauge -/

/-- Picard iteration conditions on a closed set of bounded diameter
in a gauge. -/
structure Picard (g : Gauge X) (set : X → Prop) (f : X → X) (a : X)
    (r d : ℝ) : Prop where
  pay : g.Pay
  pos : 0 < d
  init : set a
  closed : IsClosed {x | set x}
  step ⦃x⦄ : set x → set (f x)
  diam ⦃x y⦄ : set x → set y → g.B (x - y) r
  improve ⦃x y s⦄ : set x → set y → g.B (x - y) s → g.B (f x - f y) (s - d)

namespace Picard

variable {g : Gauge X} {set : X → Prop} {f : X → X} {a : X} {r d : ℝ}
variable (p : Picard g set f a r d)
include p

theorem unique {x y} (hx : set x) (hy : set y) (ex : f x = x) (ey : f y = y) :
    x = y := by
  apply sub_eq_zero.mp
  refine p.pay.separated fun _ => (p.diam hx hy).improve p.pos fun _ _ _ hb => ?_
  have e := p.improve hx hy hb
  rw [ex, ey] at e
  exact e.mono (le_max_right ..)

theorem runs (n : ℕ) : set (f^[n] a) := by
  induction n with
  | zero => exact p.init
  | succ n ih => rw [Function.iterate_succ_apply']; exact p.step ih

variable [CompleteSpace X]

theorem converges {y} (e : limUnder atTop (fun n => f^[n] a) = y) :
    set y ∧ f y = y ∧ Tendsto (fun n => f^[n] a) atTop (𝓝 y) := by
  let x n := f^[n] a
  have succ n : x (n + 1) = f (x n) := Function.iterate_succ_apply' ..
  let s (n : ℕ) := r - n * d
  have m : Antitone s := by
    intro i j h
    dsimp [s]
    have hd := p.pos
    gcongr
  have t : Tendsto s atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const p.pos))
  have b (n) : g.B (x (n + 1) - x n) (s n) := by
    induction n with
    | zero =>
      simpa only [s, Nat.cast_zero, zero_mul, sub_zero] using p.diam (p.runs 1) (p.runs 0)
    | succ n ih =>
      rw [show s (n + 1) = s n - d by simp [s, add_mul, ← sub_sub]]
      rw [show x (n + 1 + 1) - x (n + 1) = f (x (n + 1)) - f (x n)
        from congrArg₂ (· - ·) (succ _) (succ _)]
      exact p.improve (p.runs _) (p.runs _) ih
  obtain ⟨z, hz, bz⟩ := series_of_closed_bounded p.pay.closed p.pay.bound m t b
  rw [← e, hz.limUnder_eq]
  have q := p.closed.mem_of_tendsto hz (.of_forall p.runs)
  refine ⟨q, ?_, hz⟩
  have hz' : Tendsto (fun n => f (x n)) atTop (𝓝 (f z)) := by
    apply tendsto_sub_nhds_zero_iff.mp
    apply p.pay.tiny (tendsto_atBot_add_const_right _ (-d) t)
    exact .of_forall fun n => p.improve (p.runs n) q (bz n).symm
  exact tendsto_nhds_unique hz'
    (by simpa only [← succ, Function.comp_def] using hz.comp (tendsto_add_atTop_nat 1))

omit p

omit [CompleteSpace X] in
theorem ball (hg : g.Pay) (hd : 0 < d) (hb : g.B (f 0) r)
    (contract : ∀ {x y s}, g.B x r → g.B y r → g.B (x - y) s → g.B (f x - f y) (s - d)) :
    Picard g (fun x => g.B x r) f 0 r d where
  pay := hg
  pos := hd
  init := g.zero
  closed := hg.closed r
  step x hx := by
    have h := contract hx g.zero (s := r) (by rwa [sub_zero])
    exact (h.mono (sub_le_self _ hd.le)).of_sub hb
  diam _ _ hx hy := hx.sub hy
  improve _ _ _ := contract

/-- Ready for Picard iteration if a rig-analytic map lands in a
strictly smaller ball. -/
theorem analytic [IsUltrametricDist X] (hg : g.Pay) (hd : 0 < d)
    (hf : RigOn f {x | g.B x r}) (hb : ∀ x, g.B x r → g.B (f x) (r - d)) :
    Picard g (fun x => g.B x r) f 0 r d :=
  ball hg hd ((hb _ g.zero).mono (sub_le_self _ hd.le)) fun hx hy h =>
    (hg.lip hg hf hb hx hy h).mono (by linarith only)

end Picard

end GaugeSpace.Gauge

end

end OAI.Analysis.AsymptoticField
