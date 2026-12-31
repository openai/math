module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.WingPorts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Action calculus for the sensor tail

Cf. For each link phase `u`, consider action integrals on its
rays. We want a primitive for the derivative of action *confined to
the level surfaces of `u`*. Only peeled rays in pinned boxes are
used; we never continue the tail integral to other parameters.

* `TrailAt.toll_diff`: `C^k` convergence of *differences* of
  truncated actions to seams, for two plots observing the same level.
  The individual actions need not converge. The leading wing
  speed factors coincide; we can take the difference in the remaining
  factor on the exponentially small scale of the wing difference.
  This tolerates exponential costs in the mode ("echoed" fields),
  without introducing a detuning derivative on the long tail.
* `TrailAt.primitive`: use a reference depending on the phase
  level. This gives a primitive smooth jointly, suitable for genericity;
  the choice of reference will never matter in the tests.
* `Plate.Dock.invisible`: moving exit comparison. Though we do not
  have a full sloped phase, the affine one `u + s * P` behaves
  correctly on a sloping metric through the mixed derivative used in
  the kick. To compare two such phases, fix the backward emissions for
  the first one and evaluate on the exits (moving both with slope and
  with change of metric). Thus errors are transported in the
  **pre** region, where the two metrics and modes agree along the half
  ray. We only need agreement of germs along this one half ray, no
  uniform thickness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped Topology ContDiff

open SmoothBranching.Extensions

section Series

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Pointwise limit. -/
def lastTerm (f : ℕ → E → F) (y : E) : F := limUnder atTop fun n => f n y

variable {x : E} {f : ℕ → E → F} {q : ℝ}

private lemma series_zero (p : 0 < q) (r : q < 1)
    (c : ∀ᶠ y in 𝓝 x, ∀ n, ContinuousAt (f n) y)
    (h : Tendsto (fun a : ℕ × E => (q^a.1)⁻¹ • (f (a.1+1) a.2 - f a.1 a.2))
      (atTop ×ˢ 𝓝 x) (𝓝 0)) :
    ∀ᶠ y in 𝓝 x, TendsCAt 0 atTop f (lastTerm f) y := by
  let g (n : ℕ) (y : E) := (q^n)⁻¹ • (f (n+1) y - f n y)
  have s : Tendsto (fun n => g n x) atTop (𝓝 0) :=
    (h.comp (tendsto_id.prodMk tendsto_const_nhds) : _)
  obtain ⟨B, hB⟩ := s.norm.bddAbove_range
  have bp : 0 ≤ B := (norm_nonneg _).trans (hB (mem_range_self 0))
  have u : ∀ᶠ y in 𝓝 x, ∀ n, ‖g n y‖ < B+1 := by
    have l : ∀ᶠ a in atTop ×ˢ 𝓝 x, ‖g a.1 a.2‖ < B+1 :=
      h.norm.eventually (gt_mem_nhds (by rw [norm_zero]; positivity))
    obtain ⟨S,s,T,t,h⟩ := eventually_prod_iff.mp l
    obtain ⟨N,n⟩ := eventually_atTop.1 s
    have e : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.range N, ‖g k y‖ < B+1 := by
      rw [eventually_all_finset]
      intro k _
      have hg : ContinuousAt (g k) x :=
        continuousAt_const.smul ((c.self_of_nhds _).sub (c.self_of_nhds _))
      exact hg.norm.eventually_lt continuousAt_const
        ((hB (mem_range_self k)).trans_lt (lt_add_one _))
    filter_upwards [e,t] with _ he ht k
    rcases lt_or_ge k N with hk | hk
    · exact he k (Finset.mem_range.mpr hk)
    · exact h (n k hk) ht
  obtain ⟨S, ss, op, hx⟩ := mem_nhds_iff.mp (c.and u)
  have d {y : E} (hy : y ∈ S) (n : ℕ) :
      dist (f n y) (f (n+1) y) ≤ (B+1) * q^n := by
    have hp := pow_pos p n
    have k := (ss hy).2 n
    rw [dist_comm, dist_eq_norm, mul_comm, ← inv_mul_le_iff₀ hp]
    simp only [g, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] at k
    exact k.le
  have t : TendstoUniformlyOn f (lastTerm f) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h : Tendsto (fun n => (B+1) * q^n / (1-q)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one p.le r).const_mul (B+1)).div_const (1-q)
    filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn y hy
    obtain ⟨l,t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (B+1) r (d hy))
    rw [lastTerm, t.limUnder_eq, dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto q (B+1) r (d hy) t n).trans_lt hn
  have hl : ContinuousOn (lastTerm f) S :=
    t.continuousOn (Eventually.of_forall (fun n y hy =>
      ((ss hy).1 n).continuousWithinAt)).frequently
  filter_upwards [op.mem_nhds hx] with y hy
  have m := op.mem_nhds hy
  exact .zero
    ((tendstoUniformlyOnFilter_iff (hl.continuousAt m)).mp
      (t.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr m)))
    ((tendsto_snd.eventually m).mono fun _ hz => (ss hz).1 _)
    (eventually_mem_set.mpr m |>.mono fun _ hz => hl.continuousAt (op.mem_nhds hz))

/-- Geometric convergence from scaled increments. -/
theorem tendsCAt_geometric {m : ℕ} (p : 0 < q) (r : q < 1)
    (c : ∀ᶠ y in 𝓝 x, ∀ n, ContDiffAt ℝ m (f n) y)
    (h : TendsCAt m atTop (fun n => (q^n)⁻¹ • (f (n+1) - f n)) 0 x) :
    ∀ᶠ y in 𝓝 x, TendsCAt m atTop f (lastTerm f) y := by
  induction m generalizing F with
  | zero =>
    simpa only [Nat.cast_zero] using series_zero p r
      (c.mono fun _ hc n => (hc n).continuousAt) h.tendsto
  | succ m ih =>
    have dm : (m : ℕ∞ω) + 1 ≤ ↑(m+1 : ℕ) := by simp
    have v := series_zero p r (c.mono fun _ hc n => (hc n).continuousAt) h.tendsto
    let g n := fderiv ℝ (f n)
    have d : ∀ᶠ y in 𝓝 x, ∀ n, HasFDerivAt (f n) (g n y) y :=
      c.mono fun _ hc n => ((hc n).differentiableAt (by simp)).hasFDerivAt
    have u : ∀ᶠ y in 𝓝 x, TendsCAt m atTop g (lastTerm g) y := by
      apply ih (c.mono fun _ hc n => (hc n).fderiv_right dm)
      refine (h.fderiv_right dm).congr ?_ (.of_eq (by simp))
      filter_upwards [tendsto_snd.eventually d] with _ hd
      exact (((hd _).sub (hd _)).const_smul _).fderiv
    have eg : ∀ᶠ y in 𝓝 x, HasFDerivAt (lastTerm f) (lastTerm g y) y := by
      filter_upwards [u, eventually_eventually_nhds.mpr (v.and d)] with _ hu hv
      exact hasFDerivAt_of_tendstoUniformlyOnFilter
        ((tendstoUniformlyOnFilter_iff hu.contDiffAt.continuousAt).mpr hu.tendsto)
        ((tendsto_snd.eventually hv).mono fun _ ht => ht.2 _)
        (hv.mono fun _ ht => ht.1.tendsto_apply tendsto_const_nhds)
    filter_upwards [v,u,eventually_eventually_nhds.mpr d,eventually_eventually_nhds.mpr eg]
      with _ hv hu hd hg
    rw [Nat.cast_succ]
    exact .succ_of_hasFDerivAt hv.tendsto
      ((tendsto_snd.eventually hd).mono fun _ d => d _) hg hu

end Series

namespace Bichar

open scoped Matrix.Norms.Elementwise

section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
variable {ι : Type} {l : Filter ι} {k : ℕ∞ω}
variable {G M : A → Met} {Gi Mi : ι → A → Met}
variable {a : A} {s t : A → ℝ} {si ti : ι → A → ℝ} {e : A → Phase} {ei : ι → A → Phase}

theorem Lives.tends_action (h : Lives (G a) (s a) (e a) (t a))
    (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hg : Along (G a) (s a) (e a) (t a) fun z => PlotAt (k+1) l Gi G (a,z))
    (hm : Along (G a) (s a) (e a) (t a) fun z =>
      TendsCAt k l (fun i u => Mi i u.1 u.2) (fun u => M u.1 u.2) (a,z))
    (hs : TendsCAt k l si s a) (he : TendsCAt k l ei e a)
    (ht : TendsCAt k l ti t a) :
    TendsCAt k l (fun i b => action (Gi i b) (Mi i b) (si i b) (ei i b) (ti i b))
      (fun b => action (G b) (M b) (s b) (e b) (t b)) a := by
  let f (g m : A → Met) (s : A → ℝ) (e : A → Phase) (z : A × ℝ) := actionRate (g z.1) (m z.1) z.2
    (ray (g z.1) (s z.1) (e z.1) z.2)
  refine hs.integral (r := fun i => f (Gi i) (Mi i) (si i) (ei i)) (r₀ := f G M s e)
    ht ?_ hk'
  intro u hu
  have hr := (tendsCAt_fst.prodMk ((hs.fst' (y := u)).prodMk
      (he.fst'.prodMk tendsCAt_snd))).andThen
    ((h.sub hu).tends_param hk hk' (hg.sub hu)).1
  have hj := tendsCAt_fst.prodMk ((tendsCAt_snd.prodMk hr.fst).andThen
    (txCLE 3).contDiff.contDiffAt.tendsCAt)
  have z := (h.sub hu).finish
  exact ((hj.andThen ((hg u hu).tends.of_le le_self_add)).prodMk
    (hr.snd.prodMk (hj.andThen (hm u hu)))).andThen
      (cd_hamVar z.1.sliced z.2).tendsCAt

theorem Lives.cd_action (h : Lives (G a) (s a) (e a) (t a))
    (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hg : Along (G a) (s a) (e a) (t a) fun z => FamilyAt (k+1) G (a,z))
    (hm : Along (G a) (s a) (e a) (t a) fun z =>
      ContDiffAt ℝ k (fun u => M u.1 u.2) (a,z))
    (hs : ContDiffAt ℝ k s a) (he : ContDiffAt ℝ k e a)
    (ht : ContDiffAt ℝ k t a) :
    ContDiffAt ℝ k (fun b => action (G b) (M b) (s b) (e b) (t b)) a :=
  (h.tends_action (l := (⊥ : Filter Unit)) hk hk'
    (fun _ hu => (hg _ hu).plot (by simpa only [one_add_one_eq_two] using add_le_add_left hk 1))
    (fun _ hu => (hm _ hu).tendsCAt)
    hs.tendsCAt he.tendsCAt ht.tendsCAt).contDiffAt

end

theorem action_shift (a : ℝ) (g m : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    action (shift a g) (shift a m) s e t = action g m (s+a) e (t+a) := by
  unfold action
  rw [← intervalIntegral.integral_comp_add_right]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [ray_shift, actionRate, shift_tx]

theorem Lives.action_agree {s t : ℝ} {e : Phase} {g g' m m' : Met}
    (h : Lives g s e t)
    (hg : Along g s e t (fun z => g =ᶠ[𝓝 z] g'))
    (hm : Along g s e t (fun z => m =ᶠ[𝓝 z] m')) :
    (fun q : ℝ × Phase × ℝ => action g m q.1 q.2.1 q.2.2) =ᶠ[𝓝 (s,e,t)]
      (fun q => action g' m' q.1 q.2.1 q.2.2) := by
  let S := {z | g =ᶠ[𝓝 z] g' ∧ m =ᶠ[𝓝 z] m'}
  have op : IsOpen S :=
    isOpen_iff_mem_nhds.mpr fun _ hz =>
      (eventually_eventually_nhds.mpr hz.1).and (eventually_eventually_nhds.mpr hz.2)
  have tr : Through g S s e t := ⟨h, fun u hu => ⟨hg u hu, hm u hu⟩⟩
  filter_upwards [tr.eventually op] with q hq
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [((hq.sub hu).congr (fun _ hz => hz.1.symm)).2]
  rw [actionRate, actionRate, (hq.mem u hu).1.eq_of_nhds, (hq.mem u hu).2.eq_of_nhds]

end Bichar

namespace Generic
open Bichar
open scoped Matrix.Norms.Elementwise

section Weight

variable {M : ℕ}

private def scrollRaw (t : ℝ) : Tensor 0 M →ₗ[ℝ] Tensor 0 M where
  toFun x := capture _ _ (shift t x.met)
  map_add' x y := by rw [Tensor.met_add]; exact map_add _ (shift t _) (shift t _)
  map_smul' c x := by rw [Tensor.met_smul]; exact map_smul _ c (shift t x.met)

private lemma scroll_ok (t : ℝ) (x : Tensor 0 M) :
    (scrollRaw t x).met = shift t x.met ∧ ‖scrollRaw t x‖ ≤ ‖x‖ := by
  have s : Shape 0 (shift t x.met) := ⟨fun _ => x.shape.symm _, by simp⟩
  apply s.capture (x.cd.comp (contDiff_id.add contDiff_const))
  refine fun y => jnorm_le_iff.mpr fun j hj => ?_
  unfold shift
  rw [iteratedFDeriv_comp_add_right]
  exact jnorm_le_iff.mp (x.bound _) j hj

private def scroll (t : ℝ) : Tensor 0 M →L[ℝ] Tensor 0 M :=
  (scrollRaw t).mkContinuous 1 fun x => by simpa using (scroll_ok t x).2

private lemma scroll_tends {ρ : ℕ → ℝ} (t : ℕ → ℝ) (h : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n => ρ n • scroll (M := M) (t n)) atTop (𝓝 0) := by
  have : Tendsto (fun n => ‖ρ n‖) atTop (𝓝 0) := by simpa using h.norm
  refine squeeze_zero_norm (fun n => ?_) this
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((scroll _).opNorm_le_bound zero_le_one
    (fun x => by rw [one_mul]; exact (scroll_ok _ _).2))

private lemma tends_scroll_term {ρ : ℕ → ℝ} (t : ℕ → ℝ) (h : Tendsto ρ atTop (𝓝 0))
    {f : V 4 → ℝ} (hf : ContDiff ℝ M f) (x : Tensor 0 M × V 4) :
    TendsCAt M atTop (fun n z => (ρ n * f z.2) • shift (t n) z.1.met z.2) 0 x := by
  have u : TendsCAt M atTop (fun n z => ((ρ n • scroll (t n)) z.1).met z.2)
      (fun z => ((0 : Tensor 0 M →L[ℝ] Tensor 0 M) z.1).met z.2) x :=
    (((tendsCAt_const (scroll_tends t h)).clm_apply tendsCAt_fst).prodMk tendsCAt_snd).andThen
      (Tensor.met_cd _ _).contDiffAt.tendsCAt
  refine ((hf.comp contDiff_snd).contDiffAt.tendsCAt.smul u).congr (.of_forall ?_) (.of_forall ?_)
  · intro z
    simp only [smul_apply, Tensor.met_smul, Pi.smul_apply, Function.comp_apply]
    rw [mul_comm, mul_smul, ← (scroll_ok _ _).1]; rfl
  · simp

/-- Joint regularity of echoed fields after a damping beating
the cosh weight removed from the tensor. -/
lemma tends_echo_unmask {ρ t : ℕ → ℝ}
    (h : Tendsto (fun n => ρ n * Real.exp (t n)) atTop (𝓝 0))
    (k : Tendsto (fun n => ρ n * Real.exp (-(t n))) atTop (𝓝 0))
    (x : Tensor 0 M × V 4) :
    TendsCAt M atTop (fun n z =>
      (ρ n • shift (t n) (fun y => Real.cosh (y 0) • z.1.met y)) z.2) 0 x := by
  have a := tends_scroll_term t h (f := (fun z => Real.exp (z 0) / 2)) (by fun_prop) x
  have b := tends_scroll_term t k (f := (fun z => Real.exp (-(z 0)) / 2)) (by fun_prop) x
  refine (a.add b).congr (.of_forall ?_) (.of_forall (fun _ => zero_add _))
  rintro ⟨n,m,z⟩
  dsimp [shift]
  rw [← add_smul, ← mul_smul]
  congr 1
  rw [Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add]
  ring

end Weight

/-! ## Wing increments -/

namespace Sense

open Hb hiding Phase

def edge (s : End) (p : ℝ) (i : ℤ) (n : ℕ) : ℝ :=
  s.reach i n * p

lemma edge_succ (s : End) (p : ℝ) (i : ℤ) (n : ℕ) :
    edge s p i (n+1) = signed s p + edge s p i n := by
  cases s <;> simp [edge, End.reach, signed] <;> ring

def toll (p : ℝ) (s : End) (c : Cell) (g m : Met) (a : Address) (n : ℕ) : ℝ :=
  action g m a.x.1 (a.loaded c p g s 0) (edge s p a.i n)

def clockSpeed (p : ℝ) (s : End) (c : Cell) (σ : ℝ) : ℝ :=
  p * deriv (c.chart.clock s 0) σ

def wingRate (p : ℝ) (s : End) (c : Cell) (g m : Met) (x : Wing) : ℝ :=
  action g m 0 (c.dir (s.embed x)) (signed s p) / c.pitch (s.embed x)

section
variable {p : ℝ} {s : End} {c : Cell} {g m : Met} {a : Address}
variable [CellAPI]

lemma seam_fact (hc : c.Valid p g) (ha : a.Valid c p g s) :
    Lives g a.x.1 (a.loaded c p g s 0) (a.i * p) ∧
    0 < c.load p s 0 (s.embed a.x.2) ∧
    ray g a.x.1 (a.loaded c p g s 0) (a.i * p) =
      rescale (c.load p s 0 (s.embed a.x.2)) (c.dir (s.embed a.x.2)) := by
  have lp : 0 < c.load p s 0 (s.embed a.x.2) := by
    apply hc.facts.load_pos
    · rw [End.norm_embed]
      exact ha.good.bound.le
    · rw [End.embed_apply, fst_wing]
      exact ha.onClock ⟨le_rfl, hc.chart.bound.le⟩
  unfold Address.loaded
  refine ⟨(lives_rescale lp).mpr ha.good.lives.rev, lp, ?_⟩
  rw [show a.u s = _ from (s.embed_apply _).symm, ray_rescale lp, ha.good.lives.back]
  rfl

omit [CellAPI] in
lemma edge_period (h : Function.Periodic g (tx p 0)) (s : End) (i n) :
    shift (edge s p i n) g = g := by
  have e : tx (edge s p i n) (0 : V 3) = s.reach i n • tx p 0 := by
    simpa only [edge, smul_zero, Int.cast_smul_eq_zsmul] using tx_smul p (0 : V 3) (s.reach i n)
  unfold shift
  rw [e]
  exact funext (h.zsmul _)

variable [TailAPI]

lemma edge_fact (hc : c.Pinned p g) (ha : a.Valid c p g s) (n : ℕ) :
    let x := a.onWing c p g s n
    Lives g a.x.1 (a.loaded c p g s 0) (edge s p a.i n) ∧
    0 < c.load p s 0 (s.embed x) ∧
    ray g a.x.1 (a.loaded c p g s 0) (edge s p a.i n) =
      rescale (c.load p s 0 (s.embed x)) (c.dir (s.embed x)) := by
  have h := (hc.tail.peeled ha).shift (s.later_reach a.i n)
  rw [← h.loaded]
  exact seam_fact hc.valid h.valid

/-- Exact increment formula, with an arbitrary extra scaling on
the background variation. -/
lemma toll_increment (hc : c.Pinned p g) (ha : a.Valid c p g s)
    (hm : Continuous m) (n : ℕ) (ρ : ℝ) :
    let x := a.onWing c p g s n
    ρ * (toll p s c g m a (n+1) - toll p s c g m a n) =
      clockSpeed p s c x.1 * wingRate p s c g (ρ • shift (edge s p a.i n) m) x := by
  dsimp only [toll]
  obtain ⟨hl, hp, he⟩ := edge_fact hc ha n
  rw [← hl.action_comp (edge_fact hc ha (n+1)).1
      (fun _ _ => hm.continuousAt) (fun _ _ => hm.continuousAt),
    add_sub_cancel_left, he, action_rescale hp]
  have hs (e : Phase) := action_shift (edge s p a.i n) g m 0 e (signed s p)
  simp only [edge_period hc.per, zero_add, ← edge_succ] at hs
  rw [← hs, wingRate, action_smul, Cell.load]
  simp only [End.embed_apply, fst_wing, clockSpeed]
  ring
end

/-! ## Smooth wing asymptotics -/

lemma bridge_lives [BridgeAPI] {c : Cell} {p : ℝ} {g : Met}
    (h : c.Pinned p g) (s : End) : Lives g 0 (c.dir 0) (signed s p) := by
  have b := h.valid.bridge h.zero
  cases s
  · exact b.lives
  · have h₁ : Lives (shift p g) 0 (c.dir 0) (-p) := by
      rw [lives_shift, zero_add, neg_add_cancel, ← b.fixed]
      exact b.lives.rev
    rwa [show shift p g = g from funext h.per] at h₁

/-- Enough pinching for use with cosh weight. -/
structure Rapid (p : ℝ) (c : Cell) : Prop where
  hs : ∀ v, v ≠ 0 → ‖c.chart.blocks.1 v‖ < Real.exp (-(4*p)) * ‖v‖
  hu : ∀ v, v ≠ 0 → Real.exp (4*p) * ‖v‖ < ‖c.chart.blocks.2 v‖

lemma Rapid.of_pinched {c : Cell} {p r d : ℝ}
    (h : Pinched r d p c.chart.blocks) (hp : 0 < p) (hr : 4 ≤ r - d) :
    Rapid p c := by
  have l := mul_le_mul_of_nonneg_right hr hp.le
  constructor
  · exact fun v hv => (h.stable v hv).2.trans_le
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _))
  · exact fun v hv => lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr l) (norm_nonneg _)) (h.unstable v hv).1

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure FieldsAt (k : ℕ) (G M : E → Met) (y : E) : Prop where
  symm (x z) : (G x z).IsSymm
  metric (z) : ContDiffAt ℝ k (fun q => G q.1 q.2) (y,z)
  mode (z) : ContDiffAt ℝ k (fun q => M q.1 q.2) (y,z)

namespace FieldsAt

variable {k : ℕ} {G M : E → Met} {y : E}

lemma family (h : FieldsAt k G M y) {z} {m : ℕ∞ω} (hm : m ≤ k)
    (hz : Sliced (G y z)) : FamilyAt m G (y,z) :=
  ⟨(h.metric _).of_le hm, ((h.metric z).continuousAt.eventually hz.eventually_symm).mono
    fun _ h' => h' (h.symm ..)⟩

lemma continuous (h : FieldsAt k G M y) : Continuous (M y) :=
  continuous_iff_continuousAt.mpr fun z =>
    ((h.mode z).comp z (contDiffAt_const.prodMk contDiffAt_id)).continuousAt

lemma precomp {x : F} {f : F → E} (h : FieldsAt k G M (f x))
    (hf : ContDiffAt ℝ k f x) : FieldsAt k (G ∘ f) (M ∘ f) x :=
  ⟨fun _ _ => h.symm ..,
    fun z => cdComp ((hf.comp (x,z) contDiffAt_fst).prodMk contDiffAt_snd) (h.metric _),
    fun z => cdComp ((hf.comp (x,z) contDiffAt_fst).prodMk contDiffAt_snd) (h.mode _)⟩

end FieldsAt

def hush (p : ℝ) (n : ℕ) := Real.exp (-(2*p)*n)

def echoed (p : ℝ) (s : End) (i : ℤ) (n : ℕ) (m : Met) : Met :=
  hush p n • shift (edge s p i n) m

/-- Inputs sufficient for convergence of toll differences in C^k. -/
structure TrailAt (k : ℕ) (p : ℝ) (C : E → Cell) (G M : E → Met) (x : E) : Prop where
  order : 1 ≤ k
  plot : TendsCellAt (k+3) (⊥ : Filter Unit) (fun _ => C) C x
  pinned : ∀ᶠ y in 𝓝 x, (C y).Pinned p (G y)
  fields : ∀ᶠ y in 𝓝 x, FieldsAt (k+3) G M y
  rapid : Rapid p (C x)
  echo (s i z) : TendsCAt (k+1) atTop
    (fun n q => echoed p s i n (M q.1) q.2) 0 (x,z)

variable {k : ℕ} {p : ℝ} {C : E → Cell} {G M : E → Met} {x : E}
namespace TrailAt

lemma precomp {y : F} {f : F → E} (h : TrailAt k p C G M (f y))
    (hf : ContDiffAt ℝ (k+3 : ℕ) f y) :
    TrailAt k p (C ∘ f) (G ∘ f) (M ∘ f) y := by
  refine ⟨h.order, h.plot.precomp hf.tendsCAt, hf.continuousAt.eventually h.pinned, ?_, h.rapid, ?_⟩
  · filter_upwards [hf.continuousAt.eventually h.fields, hf.eventually (by simp [-Nat.cast_add])]
      with _ g hf using g.precomp hf
  · intro s i z
    have df : ContDiffAt ℝ (k+1) f y := hf.of_le (by norm_cast; omega)
    exact (df.tendsCAt.fst'.prodMk tendsCAt_snd).andThen (h.echo s i z)

variable (h : TrailAt k p C G M x)
include h

lemma center : (C x).Pinned p (G x) := h.pinned.self_of_nhds
lemma pos : 0 < p := h.center.valid.pos

variable [CellAPI]

lemma dir : ContDiffAt ℝ (k+3 : ℕ) (fun z => (C z.1).dir z.2) (x,0) :=
  have v := h.center.valid.chart
  (h.plot.cellPlot.dir (by rw [norm_zero]; exact (v.pos.trans v.larger).le)).contDiffAt

lemma pitch : ContDiffAt ℝ (k+1) (fun z => (C z.1).pitch z.2) (x,0) := by
  have dd : ContDiffAt ℝ (k+1) (fun z => fderiv ℝ (C z.1).dir z.2) (x,0) := by
    apply ContDiffAt.fderiv (f := fun z : E × BP => (C z.1).dir) (n := (k+3 : ℕ))
      _ contDiffAt_snd (by norm_cast; omega)
    exact (cdComp (x := ((x,(0 : BP)),(0 : BP))) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
      h.dir : _)
  have t := (h.dir.of_le (m := k+1) (by norm_cast; omega)).prodMk
    (dd.clm_apply (contDiffAt_const (c := longitudinal)))
  exact cdComp t (g := fun z => taut z.1 z.2) (by unfold taut dotProduct; fun_prop)

variable [BridgeAPI] [CompleteSpace E]

lemma tends_wingRate (s : End) (i : ℤ) :
    TendsCAt (k+1) atTop
      (fun n z => wingRate p s (C z.1) (G z.1) (echoed p s i n (M z.1)) z.2)
      0 (x,0) := by
  -- first work in BP
  have l := bridge_lives h.center s
  let A (m : E → Met) (z : E × BP) :=
    action (G z.1) (m z.1) 0 ((C z.1).dir z.2) (signed s p)
  have ta : TendsCAt (k+1) atTop
      (fun n => A (fun y => echoed p s i n (M y))) (A 0) (x,0) := by
    refine Lives.tends_action l (by norm_cast; omega) (by simp) ?_ ?_
      tendsCAt_fixed ((h.dir.of_le (by norm_cast; omega)).tendsCAt) tendsCAt_fixed
    · have f := h.fields.self_of_nhds.precomp
        (x := (x,(0 : BP))) (f := Prod.fst) contDiffAt_fst
      exact fun _ hu => (f.family (by norm_cast; omega)
        (l.sub hu).finish.1.sliced).plot (by norm_cast; omega)
    · intro t _
      let z := event (G x) 0 ((C x).dir 0) t
      exact ((tendsCAt_fst.fst.prodMk tendsCAt_snd).andThen
        (x := ((x,(0 : BP)),z)) (h.echo s i z) : _)
  have hp := h.center.valid.facts.pitch_pos (u := 0)
    (by rw [norm_zero]; exact h.center.valid.chart.pos.le)
  have t := ta.div h.pitch.tendsCAt hp.ne'
  rw [← s.embed.map_zero] at t
  exact ((tendsCAt_fst.prodMk (tendsCAt_snd.clm _)).andThen t).congr (.of_forall fun _ => rfl)
    (.of_forall fun _ => by simp [A])

end TrailAt

structure Flight (k : ℕ) (p : ℝ) (s : End) (i : ℤ)
    (C : E → Cell) (G : E → Met) (x : E) (a : E → Address) : Prop where
  valid : ∀ᶠ y in 𝓝 x, (a y).i = i ∧ (a y).Valid (C y) p (G y) s
  coord : ContDiffAt ℝ k (fun y => (a y).x) x
  loaded : ContDiffAt ℝ k (fun y => (a y).loaded (C y) p (G y) s 0) x

namespace TrailAt

variable [CompleteSpace E]
variable {s : End} {i : ℤ} {a b : E → Address} (h : TrailAt k p C G M x)
include h

lemma decay [ShrinkAPI] (ha : Flight k p s i C G x a) :
    let u := fun n y => (a y).onWing (C y) p (G y) s n
    WingDecay k x (4*p) u (fun n y => clockSpeed p s (C y) (u n y).1) :=
  (h.plot.of_le (by omega)).wingDecay
    ((h.pinned.and ha.valid).mono fun _ hv => ⟨hv.1,hv.2.2⟩)
    ha.coord.snd (by have := h.pos; positivity) h.rapid.hs h.rapid.hu

variable [CellAPI] [TailAPI]

lemma cd_toll (ha : Flight k p s i C G x a) :
    ∀ᶠ z in 𝓝 x, ∀ n, ContDiffAt ℝ k
      (fun y => toll p s (C y) (G y) (M y) (a y) n) z := by
  filter_upwards [h.pinned, h.fields, eventually_eventually_nhds.mpr ha.valid,
    ha.coord.eventually (by simp), ha.loaded.eventually (by simp)] with z hz f v ax al n
  have l := (edge_fact hz v.self_of_nhds.2 n).1
  exact l.cd_action (by exact_mod_cast h.order) (by simp)
    (fun _ hu => f.family (by norm_cast; omega) (l.sub hu).finish.1.sliced)
    (fun _ _ => (f.mode _).of_le (by norm_cast; omega))
    ax.fst al (contDiffAt_const (c := edge s p i n) |>.congr_of_eventuallyEq
      (v.mono fun y hy => congrArg (fun j => edge s p j n) hy.1))

omit h [CellAPI] [TailAPI] in
private lemma estimate_id (p : ℝ) (n : ℕ) (a₀ a₁ b₀ b₁ r w v : ℝ)
    (ea : hush p n * (a₁ - a₀) = r * w)
    (eb : hush p n * (b₁ - b₀) = r * v) :
    Real.exp (-p*n) * r * (Real.exp (4*p*n) • (w - v)) =
      (Real.exp (-p)^n)⁻¹ • ((a₁ - b₁) - (a₀ - b₀)) := by
  have e : Real.exp (-p*n) * Real.exp (4*p*n) * hush p n = (Real.exp (-p)^n)⁻¹ := by
    rw [hush, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; ring
  rw [← e]
  simp only [smul_eq_mul]
  linear_combination
    (Real.exp (-p*n) * Real.exp (4*p*n)) * eb - (Real.exp (-p*n) * Real.exp (4*p*n)) * ea

variable [BridgeAPI] [ShrinkAPI]

theorem toll_diff (ha : Flight k p s i C G x a) (hb : Flight k p s i C G x b)
    (hv : ∀ᶠ y in 𝓝 x, (a y).value (C y) p s 0 = (b y).value (C y) p s 0) :
    let f (n : ℕ) (y : E) :=
      toll p s (C y) (G y) (M y) (a y) n - toll p s (C y) (G y) (M y) (b y) n
    ∀ᶠ y in 𝓝 x, TendsCAt k atTop f (lastTerm f) y := by
  refine tendsCAt_geometric (Real.exp_pos (-p)) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h.pos))
    (((h.cd_toll ha).and (h.cd_toll hb)).mono fun _ hz n => (hz.1 n).sub (hz.2 n)) ?_
  have da := h.decay ha
  have db := h.decay hb
  let u n y := (a y).onWing (C y) p (G y) s n
  let v n y := (b y).onWing (C y) p (G y) s n
  have agree : ∀ᶠ y in 𝓝 x, ∀ n, (u n y).1 = (v n y).1 := by
    filter_upwards [h.pinned, ha.valid, hb.valid, hv] with y hy ha hb hv using
      Address.onWing_fst_eq hy ha.2 hb.2 (ha.1.trans hb.1.symm) hv
  have gap : TendsCAt k atTop
      (fun (n : ℕ) y => Real.exp (4*p*n) • ((y,u n y) - (y,v n y))) 0 x := by
    refine ((tendsCAt_fixed (c := (0 : E))).prodMk
      ((tendsCAt_fixed (c := (0 : ℝ))).prodMk (da.decay.sub db.decay))).congr ?_ ?_
    · filter_upwards [tendsto_snd.eventually agree] with z hz
      exact Prod.ext (by simp) (Prod.ext (by simp [hz]) (smul_sub ..).symm)
    · exact .of_forall fun _ => Prod.ext rfl (Prod.ext rfl (sub_self _))
  have t := (tendsCAt_id.prodMk db.zero).smul_sub_post
    (tendsCAt_id.prodMk da.zero) gap (h.tends_wingRate s i) le_rfl (by simp)
  refine ((da.speed h.pos).mul t).congr ?_ (.of_forall fun _ => zero_mul _)
  filter_upwards [tendsto_snd.eventually (h.pinned.and ((ha.valid.and hb.valid).and
    (agree.and h.fields)))] with z hz
  rcases z with ⟨n,y⟩
  rcases hz with ⟨hy,⟨ha,hb⟩,e,f⟩
  apply estimate_id
  · have t := toll_increment hy ha.2 f.continuous n (hush p n)
    rw [ha.1] at t
    exact t
  · have t := toll_increment hy hb.2 f.continuous n (hush p n)
    dsimp only at e hb t
    unfold u v at e
    rw [hb.1, ← e] at t
    exact t

end TrailAt

lemma tends_echoed {N : ℕ} {m : E → Tensor 0 N} {k : ℕ∞ω}
    (hm : ContDiffAt ℝ k m x) (le : k ≤ N)
    (hp : 0 < p) (s : End) (i : ℤ) (z : V 4) :
    TendsCAt k atTop (fun n q => echoed p s i n
      (fun y => Real.cosh (y 0) • (m q.1).met y) q.2) 0 (x,z) := by
  have t (b : ℝ) (hb : |b| ≤ 1) :
      Tendsto (fun n => hush p n * Real.exp (b * edge s p i n)) atTop (𝓝 0) := by
    have hn : -(2*p) + signed s b * p < 0 := by
      have h : signed s b ≤ 1 := by
        cases s
        · exact (le_abs_self b).trans hb
        · exact (neg_le_abs b).trans hb
      linarith [mul_le_of_le_one_left hp.le h]
    have e := Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hn)
    rw [← zero_mul (Real.exp (b*i*p))]
    refine (e.mul_const _).congr (fun n => ?_)
    dsimp [hush]
    rw [← Real.exp_add, ← Real.exp_add]
    cases s <;> simp [edge, signed, End.reach] <;> ring
  have u := tends_echo_unmask (t := edge s p i) (ρ := hush p)
    (by simpa using t 1 (by simp)) (by simpa using t (-1) (by simp)) (m x,z)
  exact ((hm.tendsCAt.fst' (y := z)).prodMk tendsCAt_snd).andThen (u.of_le le)

/-! ## The primitive at a cross-section -/

lemma reference [CompleteSpace E]
    {u : E → F → ℝ} (k1 : 1 ≤ (k : ℕ∞ω))
    (cd : ContDiffAt ℝ k (fun z => u z.1 z.2) (x,0))
    (su : ∃ v, fderiv ℝ (u x) 0 v = 1) :
    ∃ r : E × ℝ → F,
      ContDiffAt ℝ k r (x,u x 0) ∧ r (x,u x 0) = 0 ∧
      ∀ᶠ z in 𝓝 (x,u x 0), u z.1 (r z) = z.2 := by
  obtain ⟨v,hv⟩ := su
  let L : ℝ →L[ℝ] F := ContinuousLinearMap.toSpanSingleton ℝ v
  let R (z : (E × ℝ) × ℝ) := u z.1.1 (L z.2) - z.1.2
  have c : ContDiffAt ℝ k R ((x,u x 0),0) := by
    apply ContDiffAt.sub _ (contDiffAt_fst.snd)
    rw [← L.map_zero] at cd
    exact cdComp (contDiffAt_fst.fst.prodMk (L.contDiff.contDiffAt.comp _ contDiffAt_snd))
      (g := fun z => u z.1 z.2) (x := ((x,u x 0),0)) cd
  have du : HasFDerivAt (u x) (fderiv ℝ (u x) 0) (L 0) := by
    rw [map_zero]
    exact ((cd.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (ne_of_gt (lt_of_lt_of_le zero_lt_one k1))).hasFDerivAt
  have inv : (fderiv ℝ (fun t => R ((x,u x 0),t)) 0).IsInvertible := by
    refine ⟨.refl .., ?_⟩
    symm
    exact (((du.comp 0 L.hasFDerivAt).sub_const (u x 0)).fderiv).trans
      (ContinuousLinearMap.ext_ring (by simpa [L] using hv))
  obtain ⟨_,f,hf,he,_,hr,_⟩ := c.tendsCAt.exists_implicit (l := (⊥ : Filter Unit))
    k1 (by simp [R]) inv
  exact ⟨L ∘ f, cdComp hf.contDiffAt L.contDiff.contDiffAt, by simp [he],
    hr.mono fun _ h => sub_eq_zero.mp h⟩

/-- Local primitive of finite truncations modulo functions of `u`, as
needed for sensing and mixed probes. Only transverse first derivatives
are characterized; other derivatives can depend on normalization. -/
structure PrimitiveAt (u : F → ℝ) (A : ℕ → F → ℝ) (P : F → ℝ) (y : F) : Prop where
  df : DifferentiableAt ℝ P y
  finite (n) : DifferentiableAt ℝ (A n) y
  tendsto (v : F) : fderiv ℝ u y v = 0 →
    Tendsto (fun n => fderiv ℝ (A n) y v) atTop (𝓝 (fderiv ℝ P y v))

namespace PrimitiveAt

variable {u P : F → ℝ} {A : ℕ → F → ℝ} {y : F}

lemma congr (h : PrimitiveAt u A P y) {B : ℕ → F → ℝ}
    (e : ∀ n, A n =ᶠ[𝓝 y] B n) : PrimitiveAt u B P y :=
  ⟨h.df, fun n => (h.finite n).congr_of_eventuallyEq (e n).symm,
    fun v hv => (h.tendsto v hv).congr fun n => by rw [(e n).fderiv_eq]⟩

lemma const_smul (h : PrimitiveAt u A P y) (c : ℝ) :
    PrimitiveAt u (fun n => c • A n) (c • P) y := by
  refine ⟨h.df.const_smul _, fun n => (h.finite n).const_smul _, fun v hv => ?_⟩
  simpa only [fderiv_const_smul, h.finite, h.df, smul_apply]
    using (h.tendsto v hv).const_smul c

lemma of_tendsCAt {r : ℝ → F} (k1 : 1 ≤ (k : ℕ∞ω))
    (du : DifferentiableAt ℝ u y) (dr : DifferentiableAt ℝ r (u y))
    (da : ∀ n, DifferentiableAt ℝ (A n) y) (db : ∀ n, DifferentiableAt ℝ (A n) (r (u y)))
    (t : TendsCAt k atTop (fun n z => A n z - A n (r (u z))) P y) :
    PrimitiveAt u A P y := by
  refine ⟨(t.contDiffAt.of_le k1).differentiableAt_one, da, fun v hv => ?_⟩
  have td := t.fderiv_right (m := 0) (by simpa using k1)
  refine ((td.clm_apply (tendsCAt_fixed (c := v))).tendsto_apply tendsto_const_nhds).congr ?_
  intro n
  have chain := (da n).hasFDerivAt.sub
    ((db n).hasFDerivAt.comp y (dr.hasFDerivAt.comp y du.hasFDerivAt))
  change fderiv ℝ (A n - A n ∘ r ∘ u) y v = _
  rw [chain.fderiv]
  simp [hv]

end PrimitiveAt

lemma Flight.precomp {i : ℤ} {s : End} {a : E → Address} {f : F → E} {y : F}
    (h : Flight k p s i C G (f y) a) (hf : ContDiffAt ℝ k f y) :
    Flight k p s i (C ∘ f) (G ∘ f) y (a ∘ f) :=
  ⟨hf.continuousAt.eventually h.valid, h.coord.comp _ hf, h.loaded.comp _ hf⟩

theorem TrailAt.primitive [CellAPI] [TailAPI] [BridgeAPI] [ShrinkAPI]
    [CompleteSpace E] [CompleteSpace F]
    (h : TrailAt k p C G M x)
    {s : End} {i : ℤ} {a : E × F → Address}
    (ha : Flight k p s i (C ∘ Prod.fst) (G ∘ Prod.fst) (x,0) a)
    {u : E → F → ℝ} (cd : ContDiffAt ℝ k (fun z => u z.1 z.2) (x,0))
    (su : ∃ v, fderiv ℝ (u x) 0 v = 1)
    (val : ∀ᶠ z in 𝓝 ((x,0),(0 : F)), u z.1.1 z.1.2 = u z.1.1 z.2 →
      (a z.1).value (C z.1.1) p s 0 = (a (z.1.1,z.2)).value (C z.1.1) p s 0) :
    ∃ P : E → F → ℝ,
      ContDiffAt ℝ k (fun z => P z.1 z.2) (x,0) ∧
      ∀ᶠ z in 𝓝 (x,0), PrimitiveAt (u z.1)
        (fun n y => toll p s (C z.1) (G z.1) (M z.1) (a (z.1,y)) n) (P z.1) z.2 := by
  have k1 : 1 ≤ (k : ℕ∞ω) := by exact_mod_cast h.order
  obtain ⟨r,rc,rz,rv⟩ := reference k1 cd su
  let f (z : E × F) := (z.1,r (z.1,u z.1 z.2))
  have fc : ContDiffAt ℝ k f (x,0) := contDiffAt_fst.prodMk (cdComp (contDiffAt_fst.prodMk cd) rc)
  have ft : Tendsto f (𝓝 (x,0)) (𝓝 (x,0)) := by simpa [f,rz] using fc.continuousAt.tendsto
  have hb : Flight k p s i (C ∘ Prod.fst) (G ∘ Prod.fst) (x,0) (a ∘ f) :=
    (show Flight k p s i (C ∘ Prod.fst) (G ∘ Prod.fst) (f (x,0)) a by
      simpa [f, rz]).precomp fc
  have uk := (contDiffAt_fst.prodMk cd).continuousAt
  have ht := h.precomp (y := (x,(0 : F))) (f := Prod.fst) contDiffAt_fst
  have t := ht.toll_diff ha hb (by
    filter_upwards [(tendsto_id.prodMk_nhds ft.snd_nhds).eventually val,
      uk.eventually rv] with z hv hz using hv hz.symm)
  let A n (y : E × F) := toll p s (C y.1) (G y.1) (M y.1) (a y) n
  refine ⟨Function.curry (lastTerm (fun n y => A n y - A n (f y))), t.self_of_nhds.contDiffAt, ?_⟩
  have c := ht.cd_toll ha
  filter_upwards [c, ft.eventually c, t, cd.eventually (by simp),
      uk.eventually (rc.eventually (by simp))] with z ca cb tz du dr
  have slice {A : E × F → ℝ} {y : F} (d : ContDiffAt ℝ k A (z.1,y)) :
      DifferentiableAt ℝ (fun w => A (z.1,w)) y :=
    (d.of_le k1).differentiableAt_one.comp _ (differentiableAt_const _ |>.prodMk differentiableAt_id)
  refine .of_tendsCAt (r := fun b => r (z.1,b)) k1 (slice du)
    ((dr.of_le k1).differentiableAt_one.comp _
      (differentiableAt_const _ |>.prodMk differentiableAt_id))
    (fun n => slice (ca n)) (fun n => slice (cb n)) ?_
  exact ((tendsCAt_fixed (c := z.1)).prodMk (tendsCAt_id (x := z.2))).andThen tz

namespace PrimitiveAt

variable {u P : F → ℝ} {A : ℕ → F → ℝ} {y : F}

lemma left (h : PrimitiveAt u A P y) {u' : F → ℝ}
    (e : u =ᶠ[𝓝 y] u') : PrimitiveAt u' A P y :=
  ⟨h.df, h.finite, fun v hv => h.tendsto v (by rwa [e.fderiv_eq])⟩

lemma add (h : PrimitiveAt u A P y) {f : F → ℝ}
    (d : DifferentiableAt ℝ f y) : PrimitiveAt u (fun n => A n + f) (P + f) y := by
  refine ⟨h.df.add d, fun n => (h.finite n).add d, fun v hv => ?_⟩
  simpa only [fderiv_add, d, h.df, h.finite, add_apply]
    using (h.tendsto v hv).add_const (fderiv ℝ f y v)

lemma precomp {f : E → F} (h : PrimitiveAt u A P (f x))
    (du : DifferentiableAt ℝ u (f x)) (df : DifferentiableAt ℝ f x) :
    PrimitiveAt (u ∘ f) (fun n => A n ∘ f) (P ∘ f) x := by
  refine ⟨h.df.comp x df, fun n => (h.finite n).comp x df, fun v hv => ?_⟩
  rw [fderiv_comp _ du df] at hv
  simpa only [fderiv_comp, df, h.df, h.finite, ContinuousLinearMap.comp_apply]
    using h.tendsto (fderiv ℝ f x v) hv

lemma equal_of_eventually (h : PrimitiveAt u A P y) {P' : F → ℝ} {B : ℕ → F → ℝ}
    (h' : PrimitiveAt u B P' y) (e : ∀ᶠ n in atTop, A n =ᶠ[𝓝 y] B n)
    {v : F} (hv : fderiv ℝ u y v = 0) :
    fderiv ℝ P y v = fderiv ℝ P' y v :=
  tendsto_nhds_unique ((h.tendsto v hv).congr' (e.mono fun _ hn => by rw [hn.fderiv_eq]))
    (h'.tendsto v hv)

end PrimitiveAt

/-! ## Transport comparison -/

/-- Phase on a spatial observation slice and its primitive.
`y` below is displacement from the cut center `x`. -/
structure Plate where
  g : Met
  m : Met
  u : V 3 → ℝ
  P : V 3 → ℝ

namespace Plate

variable (d : Plate)

def field (s : ℝ) : Met :=
  d.g + s • d.m

def affine (s : ℝ) (y : V 3) : ℝ :=
  d.u y + s * d.P y

def state (x y : V 3) : Phase :=
  (x + y, grad d.u y)

def wedge (x : V 3) (s : ℝ) (y : V 3) : Phase :=
  (x + y, grad (d.affine s) y)

def short (A B : ℝ) (z : Phase) : ℝ :=
  action d.g d.m A z B

def trunc (T : ℕ → ℝ) (B : ℝ) (x : V 3) (n : ℕ) (y : V 3) : ℝ :=
  d.short B (T n) (d.state x y)

def run (A B s : ℝ) (z : Phase) :=
  ray (d.field s) A z B

def emit (A B : ℝ) (x : V 3) (s : ℝ) (y : V 3) :=
  d.run B A s (d.wedge x s y)

@[simp] lemma field_zero : d.field 0 = d.g := by simp [field]
@[simp] lemma affine_zero : d.affine 0 = d.u := by funext; simp [affine]
@[simp] lemma wedge_zero (x) : d.wedge x 0 = d.state x := by funext; simp [wedge,state]
@[simp] lemma run_zero (A B z) : d.run A B 0 z = ray d.g A z B := by simp [run]
@[simp] lemma emit_zero (A B x y) : d.emit A B x 0 y = ray d.g B (d.state x y) A := by
  simp [emit]

structure Valid (k : ℕ) (T : ℕ → ℝ) (B : ℝ) (x y : V 3) : Prop where
  order : 1 ≤ k
  metric : ContDiff ℝ (k+1) d.g
  mode : ContDiff ℝ (k+1) d.m
  symm (z) : (d.g z).IsSymm
  symm_m (z) : (d.m z).IsSymm
  phase : ContDiffAt ℝ (k+1) d.u y
  primitive : ContDiffAt ℝ (k+1) d.P y
  lives (n) : Lives d.g B (d.state x y) (T n)
  reads : PrimitiveAt d.u (d.trunc T B x) d.P y

variable {d} {T : ℕ → ℝ} {A B : ℝ} {x y : V 3}

namespace Valid
variable (h : d.Valid k T B x y)
include h

lemma le : 1 ≤ (k : ℕ∞ω) := by exact_mod_cast h.order
lemma two : 2 ≤ (k : ℕ∞ω) + 1 := by have := h.order; norm_cast; omega

lemma cd_state : ContDiffAt ℝ k (d.state x) y :=
  (contDiffAt_const.add contDiffAt_id).prodMk (h.phase.grad le_rfl)

lemma cd_affine : ContDiffAt ℝ (k+1) (fun z => d.affine z.1 z.2) (0,y) :=
  (h.phase.comp (0,y) contDiffAt_snd).add (contDiffAt_fst.mul
    (h.primitive.comp (0,y) contDiffAt_snd))

lemma cd_wedge : ContDiffAt ℝ k (fun z => d.wedge x z.1 z.2) (0,y) := by
  have t : ContDiffAt ℝ k (fun z : ℝ × V 3 => fderiv ℝ (d.affine z.1) z.2) (0,y) := by
    apply ContDiffAt.fderiv (f := fun z : ℝ × V 3 => d.affine z.1) _ contDiffAt_snd le_rfl
    exact (cdComp (x := (((0:ℝ),y), y)) (contDiffAt_fst.fst.prodMk contDiffAt_snd) h.cd_affine : _)
  exact (contDiffAt_const.add contDiffAt_snd).prodMk
    (contDiffAt_pi.mpr fun _ => t.clm_apply contDiffAt_const)

lemma cd_field : ContDiff ℝ (k+1) (fun z : ℝ × V 4 => d.field z.1 z.2) :=
  (h.metric.comp contDiff_snd).add (contDiff_fst.smul (h.mode.comp contDiff_snd))

lemma family {A B : ℝ} {z : Phase} (l : Lives (d.field 0) A z B)
    {r : ℕ∞ω} (hr : r ≤ k+1) :
    Along (d.field 0) A z B (fun v => FamilyAt r d.field (0,v)) := by
  intro t ht
  refine ⟨h.cd_field.contDiffAt.of_le hr,
    (h.cd_field.contDiffAt.continuousAt.eventually
      (l.sub ht).finish.1.sliced.eventually_symm).mono ?_⟩
  exact fun q hv => hv ((h.symm _).add ((h.symm_m q.2).smul q.1))

lemma cd_run {A B : ℝ} {z : Phase} (l : Lives d.g A z B) :
    ContDiffAt ℝ k (fun q => d.run A B q.1 q.2) (0,z) := by
  rw [← d.field_zero] at l
  exact (cdComp (x := ((0:ℝ),z))
    (contDiffAt_fst.prodMk ((contDiffAt_const (c := A)).prodMk
      (contDiffAt_snd.prodMk (contDiffAt_const (c := B)))))
    (l.cd_param h.le (by simp) (h.family l le_rfl)) : _)

lemma cd_emit (l : Lives d.g B (d.state x y) A) :
    ContDiffAt ℝ k (fun q => d.emit A B x q.1 q.2) (0,y) := by
  rw [← d.wedge_zero x] at l
  exact (cdComp (contDiffAt_fst.prodMk h.cd_wedge) (h.cd_run l) : _)

/-- Emitted states evolve back exactly, also at nonzero slope. -/
lemma returns (l : Lives d.g B (d.state x y) A) :
    ∀ᶠ q in 𝓝 (0,y),
      d.run A B q.1 (d.emit A B x q.1 q.2) = d.wedge x q.1 q.2 := by
  rw [← d.field_zero, ← d.wedge_zero x] at l
  filter_upwards [((continuousAt_fst.prodMk
    (continuousAt_const.prodMk (h.cd_wedge.continuousAt.prodMk continuousAt_const))).eventually
      (l.eventually_param (h.family l h.two)))] with q hq
  exact hq.back

lemma cd_short {A B : ℝ} {z : Phase} (l : Lives d.g A z B) :
    ContDiffAt ℝ k (d.short A B) z := by
  apply l.cd_action (G := fun _ => d.g) (M := fun _ => d.m)
    h.le (by simp) _ _ contDiffAt_const contDiffAt_id contDiffAt_const
  · exact fun t hu => ⟨(h.metric.comp contDiff_snd).contDiffAt,
      (continuous_snd.tendsto (z,event d.g A z t)).eventually (l.sub hu).finish.1.sliced_near⟩
  · exact fun _ _ => (h.mode.comp contDiff_snd).contDiffAt.of_le le_self_add

end Valid

lemma var_field (d : Plate) : varMet d.field 0 1 = d.m := by
  funext z
  have t : HasDerivAt (fun s : ℝ => d.field s z) (d.m z) 0 := by
    simpa only [field, Pi.add_apply, Pi.smul_apply, one_smul] using!
      (((hasDerivAt_id' (0 : ℝ)).smul_const (d.m z)).const_add (d.g z))
  exact t.deriv

lemma cov_hit (g : Met) (t : ℝ) (e : Phase) (w : V 3) :
    cov g t e ⬝ᵥ tx 0 w = e.2 ⬝ᵥ w := by
  simp [cov, wav, dotProduct, Fin.sum_univ_succ]

/-- First variation of the short run, ending at the phase sheet at slope zero. -/
lemma Valid.variation (h : d.Valid k T B x y)
    {z : ℝ → Phase} {v : Phase} (dz : HasDerivAt z v 0)
    (l : Lives d.g A (z 0) B) (e : ray d.g A (z 0) B = d.state x y) :
    HasDerivAt (fun s => d.affine s ((d.run A B s (z s)).1 - x))
      (taut (z 0) v + (d.P y + d.short A B (z 0))) 0 := by
  obtain ⟨w,dw⟩ : ∃ w, HasDerivAt (fun s => (d.run A B s (z s)).1) w 0 :=
    ⟨_, (h.cd_run l).fst.of_le h.le |>.differentiableAt_one |>.hasFDerivAt
        |>.comp_hasDerivAt (f := fun t => (t,z t)) _ ((hasDerivAt_id' _).prodMk dz)⟩
  rw [← d.field_zero] at l
  have hv := l.variation_curve (h.family l h.two) (hasDerivAt_id' 0)
    (hasDerivAt_const 0 A) dz (hasDerivAt_const 0 B)
    ((hasDerivAt_const 0 B).tx dw)
  rw [cov_hit, cov_hit, var_field, field_zero, e] at hv

  let r (s) := (d.run A B s (z s)).1 - x
  have rz : r 0 = y := by simp [r, e, state]
  have hd (f : V 3 → ℝ) (hf : ContDiffAt ℝ (k+1) f y) :
      HasDerivAt (f ∘ r) (fderiv ℝ f y w) 0 := by
    rw [← rz] at hf ⊢
    exact ((hf.of_le le_add_self).differentiableAt_one.hasFDerivAt).comp_hasDerivAt 0
      (dw.sub_const _)
  change HasDerivAt (fun s => d.u (r s) + s * d.P (r s)) _ 0
  have t := (hd d.u h.phase).add ((hasDerivAt_id' (0 : ℝ)).mul (hd d.P h.primitive))
  change grad d.u y ⬝ᵥ w = taut (z 0) v + d.short A B (z 0) at hv
  rw [grad_dot] at hv
  rw [hv, Function.comp_apply, rz, one_mul, zero_mul, add_zero, add_assoc, add_comm (d.short ..)] at t
  exact t

def foot (d : Plate) (A B : ℝ) (x : V 3) (z : Phase) : V 3 :=
  (ray d.g A z B).1 - x

/-- Pre-launch ray hits this plate on its phase sheet, with given label. -/
structure Hit (d : Plate) (k : ℕ) (T : ℕ → ℝ) (A B : ℝ) (x : V 3)
    (z : Phase) (label : ℝ) : Prop where
  valid : d.Valid k T B x (d.foot A B x z)
  live : Lives d.g A z B
  lands : ray d.g A z B = d.state x (d.foot A B x z)
  label_eq : d.u (d.foot A B x z) = label

lemma Hit.of_lands {label} {z}
    (h : d.Valid k T B x y) (l : Lives d.g A z B)
    (e : ray d.g A z B = d.state x y) (u : d.u y = label) :
    d.Hit k T A B x z label := by
  have ey : d.foot A B x z = y := by simp [foot,e,state]
  exact ⟨by rwa [ey], l, by rwa [ey], by rwa [ey]⟩

lemma Valid.hit (h : d.Valid k T B x y) (l : Lives d.g B (d.state x y) A) :
    d.Hit k T A B x (d.emit A B x 0 y) (d.u y) := by
  rw [emit_zero]
  exact .of_lands h l.rev l.back rfl

def raw (d : Plate) (T : ℕ → ℝ) (A : ℝ) (n : ℕ) (z : Phase) : ℝ :=
  d.short A (T n) z

def corrected (d : Plate) (A B : ℝ) (x : V 3) (z : Phase) : ℝ :=
  d.P (d.foot A B x z) + d.short A B z

lemma Hit.collapses {z label} (h : d.Hit k T A B x z label) (n : ℕ) :
    d.trunc T B x n (d.foot A B x z) + d.short A B z =
      d.raw T A n z := by
  rw [add_comm, trunc, ← h.lands]
  exact h.live.action_comp (h.live.trans (by rw [h.lands]; exact h.valid.lives n))
    (fun _ _ => h.valid.mode.continuous.continuousAt)
    (fun _ _ => h.valid.mode.continuous.continuousAt)

lemma corrected_reads {z : F → Phase} {u : F → ℝ} {w : F}
    (dz : DifferentiableAt ℝ z w)
    (hits : ∀ᶠ y in 𝓝 w, d.Hit k T A B x (z y) (u y)) :
    PrimitiveAt u (fun n => d.raw T A n ∘ z) (d.corrected A B x ∘ z) w := by
  have h := hits.self_of_nhds
  have df : DifferentiableAt ℝ (d.foot A B x) (z w) := by
    have cd := ((h.valid.cd_run h.live).fst.comp (z w)
      (contDiffAt_const.prodMk contDiffAt_id)).of_le h.valid.le
    simp only [Function.comp_def, run_zero] at cd
    exact cd.differentiableAt_one.sub_const _
  have dr := h.valid.reads.precomp (f := d.foot A B x ∘ z) (x := w)
    ((h.valid.phase.of_le le_add_self).differentiableAt_one) (df.comp _ dz)
  have e : d.u ∘ d.foot A B x ∘ z =ᶠ[𝓝 w] u := hits.mono fun _ hy => hy.label_eq
  have da := ((h.valid.cd_short h.live).of_le h.valid.le).differentiableAt_one.comp _ dz
  exact ((dr.left e).add da).congr fun n => hits.mono fun _ hy => hy.collapses n

lemma raw_agree {e : Plate} {z : Phase} {n}
    (l : Lives d.g A z (T n))
    (eg : Along d.g A z (T n) (fun w => d.g =ᶠ[𝓝 w] e.g))
    (em : Along d.g A z (T n) (fun w => d.m =ᶠ[𝓝 w] e.m)) :
    d.raw T A n =ᶠ[𝓝 z] e.raw T A n :=
  ((l.action_agree eg em).comp_tendsto
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)) : _)

structure Dock (d : Plate) (k : ℕ) (T : ℕ → ℝ) (A B : ℝ) (x v : V 3) : Prop where
  valid : ∀ᶠ y in 𝓝 0, d.Valid k T B x y
  back : Lives d.g B (d.state x 0) A
  across : fderiv ℝ d.u 0 v = 0

structure Attached (d e : Plate) (k : ℕ) (T : ℕ → ℝ) (A B : ℝ) (x : V 3) : Prop where
  hits : ∀ᶠ y in 𝓝 0, e.Hit k T A B x (d.emit A B x 0 y) (d.u y)
  quiet : ∀ᶠ n in atTop, d.raw T A n =ᶠ[𝓝 (d.emit A B x 0 0)] e.raw T A n

namespace Dock

variable {v : V 3} (h : d.Dock k T A B x v)
include h

lemma base : d.Valid k T B x 0 := h.valid.self_of_nhds

lemma attached : d.Attached d k T A B x where
  hits := by
    filter_upwards [h.valid,
      h.base.cd_state.continuousAt.eventually h.back.eventually_phase]
      with _ hy hl using hy.hit hl
  quiet := .of_forall fun _ => .rfl

lemma cd : ContDiffAt ℝ k (fun q => d.emit A B x q.1 q.2) (0,0) :=
  h.base.cd_emit h.back

lemma returns : ∀ᶠ q in 𝓝 (0,0),
    d.run A B q.1 (d.emit A B x q.1 q.2) = d.wedge x q.1 q.2 :=
  h.base.returns h.back

/-- The probe-induced change of phase evaluated at the moving exit
is invisible, both at slope zero (as a germ) and for the transverse
mixed derivative at the center. -/
lemma invisible {e} (a : d.Attached e k T A B x) :
    let R s y :=
      e.affine s ((e.run A B s (d.emit A B x s y)).1 - x) - d.affine s y
    (∀ᶠ y in 𝓝 0, R 0 y = 0) ∧
      ∃ r : V 3 → ℝ,
        DifferentiableAt ℝ r 0 ∧ fderiv ℝ r 0 v = 0 ∧
        ∀ᶠ y in 𝓝 0, HasDerivAt (fun s => R s y) (r y) 0 := by
  constructor
  · filter_upwards [a.hits] with y hy
    simp only [run_zero, affine_zero]
    exact sub_eq_zero.mpr hy.label_eq
  let z := d.emit A B x 0
  have dz : DifferentiableAt ℝ z 0 :=
    (h.cd.of_le h.base.le).differentiableAt_one.comp 0
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have p := corrected_reads dz h.attached.hits
  have q := corrected_reads dz a.hits
  refine ⟨_, q.df.sub p.df, ?_, ?_⟩
  · rw [fderiv_sub q.df p.df, sub_apply, sub_eq_zero]
    exact (p.equal_of_eventually q (a.quiet.mono fun _ hn =>
      hn.comp_tendsto dz.continuousAt) h.across).symm
  have t : Tendsto (fun y : V 3 => ((0 : ℝ),y)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [h.attached.hits, a.hits, t.eventually (h.cd.eventually (by simp)),
    t.eventually (eventually_eventually_nhds.mpr h.returns)] with y p q cd ht
  have dif : DifferentiableAt ℝ (fun s => d.emit A B x s y) 0 :=
    ((cd.of_le h.base.le).differentiableAt_one.comp (f := fun s => (s,y)) (0 : ℝ)
      (differentiableAt_id.prodMk (differentiableAt_const y)) : _)
  have cmp := (q.valid.variation dif.hasDerivAt q.live q.lands).sub
    (p.valid.variation dif.hasDerivAt p.live p.lands)
  rw [add_sub_add_left_eq_sub] at cmp
  refine cmp.congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ht] with s hs
  dsimp only [Pi.sub_apply, id_eq] at hs ⊢
  simp [hs,wedge]

end Dock

def pairRaw : (V 3 →L[ℝ] V 3) →ₗ[ℝ] (V 3 →L[ℝ] V 3) where
  toFun L := LinearMap.toContinuousLinearMap
    { toFun := fun q i => q ⬝ᵥ L (Pi.single i 1)
      map_add' := fun _ _ => funext fun _ => add_dotProduct ..
      map_smul' := fun _ _ => funext fun _ => smul_dotProduct .. }
  map_add' L M := ContinuousLinearMap.ext fun q => funext fun i =>
    dotProduct_add q (L (Pi.single i 1)) (M (Pi.single i 1))
  map_smul' c L := ContinuousLinearMap.ext fun q => funext fun i =>
    dotProduct_smul c q (L (Pi.single i 1))

def pairL := LinearMap.toContinuousLinearMap pairRaw

def velocity (d : Plate) (B : ℝ) (x : V 3) (t : ℝ) : V 3 →L[ℝ] V 3 :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((phaseD (ray d.g) B (d.state x 0) t).comp (fderiv ℝ (d.state x) 0))

/-- Dual meeting wave number on spatial displacements. -/
def pull (d : Plate) (B : ℝ) (x : V 3) (t : ℝ) : V 3 →L[ℝ] V 3 :=
  pairL (d.velocity B x t)

lemma pull_apply (d : Plate) (B : ℝ) (x : V 3) (t : ℝ) (q : V 3) (i) :
    d.pull B x t q i = q ⬝ᵥ d.velocity B x t (Pi.single i 1) := rfl

lemma Valid.pull_center (h : d.Valid k T B x 0) :
    d.pull B x B = ContinuousLinearMap.id ℝ _ := by
  have hd := (h.cd_state.of_le h.le).differentiableAt_one
  have fst := hd.hasFDerivAt.fst
  have e (w) : (fderiv ℝ (d.state x) 0 w).1 = w :=
    DFunLike.congr_fun (fst.unique ((hasFDerivAt_id (𝕜 := ℝ) (0 : V 3)).const_add x)) w
  refine ContinuousLinearMap.ext fun q => funext fun i => ?_
  simp [pull_apply, velocity, phaseD, e]

lemma Valid.eventually_pull (h : d.Valid k T B x 0) :
    ∀ᶠ t in 𝓝 B, Lives d.g B (d.state x 0) t ∧ Function.Surjective (d.pull B x t) := by
  have l := (h.lives 0).sub left_mem_uIcc
  have ct : ContinuousAt (d.velocity B x) B := by
    have c : ContinuousAt (phaseD (ray d.g) B (d.state x 0)) B :=
      (continuous_phaseD l.cd1).comp (f := fun t => (B,d.state x 0,t))
        (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
    exact continuousAt_const.clm_comp (c.clm_comp continuousAt_const)
  have u : ContinuousAt (d.pull B x) B := pairL.continuous.continuousAt.comp ct
  have e : (d.pull B x B).IsInvertible := ⟨.refl .., h.pull_center.symm⟩
  filter_upwards [l.eventually_end,
    u.eventually (ContinuousLinearEquiv.isOpen.mem_nhds e)] with t ht ht'
  obtain ⟨L,e⟩ := ht'
  exact ⟨ht, by rw [← e]; exact L.surjective⟩

lemma Dock.velocity_emit {v} (h : d.Dock k T A B x v) {t}
    (l : Lives d.g B (d.state x 0) t) (w : V 3) :
    (phaseD (ray d.g) A (d.emit A B x 0 0) t
      (fderiv ℝ (d.emit A B x 0) 0 w)).1 = d.velocity B x t w := by
  have dz : HasFDerivAt (d.emit A B x 0) ((phaseD (ray d.g) B (d.state x 0) A).comp
      (fderiv ℝ (d.state x) 0)) 0 := by
    rw [show d.emit A B x 0 = _ from funext (d.emit_zero A B x)]
    exact (phaseD_deriv h.back.cd1).comp 0
      (h.base.cd_state.of_le h.base.le).differentiableAt_one.hasFDerivAt
  rw [emit_zero, dz.fderiv, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply, h.back.comp_phaseD l]
  rfl

end Plate

end Sense
end Generic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
