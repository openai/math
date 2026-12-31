module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Continue.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveCauchyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLawCalc
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveTurn
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Strip across an infinitesimal step

Away from x=0 the AP system can be evolved using x as time. Here
we rescale an infinitesimal strip in x to unit length; the
continuation step then follows from stability in the AP Cauchy
theorem (after extending the data, with estimates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Rescaled system

For AP Points change coordinates
`(v, w) → (v, y) where x = v*w = a + Δ*y`.
Δ is the (signed) step length. The new residual equals Δ times
the original one. Include a speed condition in the domain.
-/

section
namespace AP.Rescale

abbrev Params := ℝ × ℝ × ℝ -- v, physical w, and Δ

structure Speed (v w : ℝ) (u : State) : Prop where
  pos : 0 < v
  good : u.Good w 1
  speed : -(7/8) * (v*w) < u.speed w 1 * v^2

def physical (z : Params × State) : (ℝ × ℝ × ℝ) × State :=
  ((1, z.1.2.1, 1), z.2)

def law : Law Params State where
  dom := {z | Speed z.1.1 z.1.2.1 z.2}
  A i := if i = 3 then fun z =>
    z.1.1 • apLaw.A 3 (physical z) + z.1.2.1 • apLaw.A 0 (physical z)
    else fun z => z.1.2.2 • apLaw.A i (physical z)
  F z := z.1.2.2 • apLaw.F (physical z)
  H := apLaw.H

lemma sound : law.Sound := by
  have cp : ContDiff ℝ ∞ physical :=
    (contDiff_const.prodMk (contDiff_fst.snd.fst.prodMk contDiff_const)).prodMk contDiff_snd
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, fun i z dm => ?_,
    fun z dm => ?_, apLaw_sound.energy, fun i z dm => ?_⟩
  · intro z dm
    have v : ContinuousAt (fun z => z.1.1) z := continuousAt_fst.fst
    have w : ContinuousAt (fun z => z.1.2.1) z := continuousAt_fst.snd.fst
    have s := (State.continuousAt_speed dm.good).comp_of_eq
      (continuousAt_snd.prodMk (w.prodMk continuousAt_const)) rfl
    filter_upwards [v.eventually (lt_mem_nhds dm.pos),
      cp.continuous.continuousAt.eventually (apLaw_sound.op.eventually_mem dm.good),
      (continuousAt_const.mul (v.mul w)).eventually_lt (s.mul (v.pow 2)) dm.speed]
      with _ hv good speed
    exact ⟨hv, good, speed⟩
  · have ca (j) := (apLaw_sound.cdA j dm.good).comp z cp.contDiffAt
    apply ContDiffAt.contDiffWithinAt
    simp only [law]
    split
    · exact (contDiffAt_fst.fst.smul (ca 3)).add (contDiffAt_fst.snd.fst.smul (ca 0))
    · exact contDiffAt_fst.snd.snd.smul (ca i)
  · exact (contDiffAt_fst.snd.snd.smul
      ((apLaw_sound.cdF dm.good).comp z cp.contDiffAt)).contDiffWithinAt
  · have sa (j) := apLaw_sound.sym j (physical z) dm.good
    simp only [law]
    split
    · intro v w
      simp only [add_apply, smul_apply, map_add, map_smul, sa 3 v w, sa 0 v w]
    · intro v w
      simp only [smul_apply, map_smul, sa i v w]

def widen (a Δ : ℝ) (q : Pt) : Pt := ((q.v, (a + Δ*q.w)/q.v), q.u)
def slim (a Δ : ℝ) (p : Pt) : Pt := ((p.v, (p.v*p.w - a)/Δ), p.u)
def param (a Δ : ℝ) (q : Pt) : Params := (q.v, (widen a Δ q).w, Δ)

variable {a Δ : ℝ} {p q : Pt}

lemma timely {v w : ℝ} {s : State} (h : Speed v w s) (hw : 0 ≤ v*w) :
    law.Timely 0 ((v, w, Δ), s) := by
  refine ⟨h, fun x hx => ?_⟩
  have hs : -w/v < s.speed w 1 := by
    rw [div_lt_iff₀ h.pos, ← mul_lt_mul_iff_left₀ h.pos]
    linarith only [h.speed, hw]
  have e : law.graph 0 ((v, w, Δ), s) = v • apLaw.graph (-w/v) ((1, w, 1), s) := by
    rw [Law.graph, Law.graph, zero_smul, sub_zero, smul_sub, smul_smul,
      mul_div_cancel₀ _ h.pos.ne', neg_smul, sub_neg_eq_add]
    rfl
  rw [e, smul_apply, map_smul, smul_apply]
  exact mul_pos h.pos ((apLaw_timely 1 h.good hs).2 x hx)

lemma slim_widen (hv : 0 < q.v) (hd : Δ ≠ 0) : slim a Δ (widen a Δ q) = q := by
  simp [slim, widen, Pt.v, Pt.w, Pt.u, mul_div_cancel₀ _ hv.ne', mul_div_cancel_left₀ _ hd]

lemma widen_slim (hv : 0 < p.v) (hd : Δ ≠ 0) : widen a Δ (slim a Δ p) = p := by
  simp [slim, widen, Pt.v, Pt.w, Pt.u, mul_div_cancel₀ _ hd, mul_div_cancel_left₀ _ hv.ne']

lemma slim_cd (a Δ : ℝ) : ContDiff ℝ ∞ (slim a Δ) :=
  (contDiff_fst.fst.prodMk
    (((contDiff_fst.fst.mul contDiff_fst.snd).sub contDiff_const).div_const Δ)).prodMk contDiff_snd

lemma fd_slim (x : Pt) :
    fderiv ℝ (slim a Δ) p x = ((x.v, (p.v*x.w + p.w*x.v)/Δ), x.u) := by
  have v := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fst
  have w := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).snd
  have h := ((v.mul w).sub_const a).mul_const Δ⁻¹
  have g : HasFDerivAt (slim a Δ) _ p := (v.prodMk h).prodMk hasFDerivAt_snd
  rw [g.fderiv]
  simp [Pt.v, Pt.w, Pt.u, div_eq_mul_inv, ← mul_add]
  exact mul_comm ..

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jacobian on legs, scaled by Δ. -/
def shift (v w Δ : ℝ) (x : Fin 4 → Pt) : Fin 4 → Pt :=
  quad (Δ • x 0 + w • x 3) (Δ • x 1) (Δ • x 2) (v • x 3)

lemma leg_slim (hd : Δ ≠ 0) (i) :
    Δ • fderiv ℝ (slim a Δ) p (leg p i) =
      shift p.v p.w Δ (leg (slim a Δ p)) i := by
  rw [fd_slim]
  fin_cases i <;> simp [leg, shift, dv, dw, slim, Pt.v, Pt.w, Pt.u, mul_div_cancel₀ _ hd]

lemma shift_sum (v w : ℝ) (A B : Fin 4 → E →L[ℝ] E)
    (b₀ : B 0 = Δ • A 0) (b₁ : B 1 = Δ • A 1) (b₂ : B 2 = Δ • A 2)
    (b₃ : B 3 = v • A 3 + w • A 0)
    (L : Pt →L[ℝ] E) (x : Fin 4 → Pt) :
    ∑ i, B i (L (x i)) = ∑ i, A i (L (shift v w Δ x i)) := by
  simp only [Fin.sum_univ_four, b₀, b₁, b₂, b₃, shift, quad_0, quad_1, quad_2, quad_3,
    add_apply, smul_apply, map_add, map_smul]
  abel
end

variable {u : Pt → State}

/-- Undo rescaling at the level of 1-jets. -/
lemma push (hd : Δ ≠ 0) (cu : ContDiffAt ℝ 1 u q) (dm : (param a Δ q, u q) ∈ law.dom) :
    let p := widen a Δ q
    let t := u ∘ slim a Δ
    ContDiffAt ℝ 1 t p ∧ Speed p.v p.w (t p) ∧
      law.resid (param a Δ) u q = Δ • apRes 1 (fun _ => 1) t p := by
  intro p t
  have e : slim a Δ p = q := slim_widen dm.pos hd
  have ct := e.symm ▸ cu
  have c := ((slim_cd a Δ).contDiffAt (x := p)).of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)
  refine ⟨ct.comp p c, ?_, ?_⟩
  · rw [show t p = u q from congrArg u e]
    exact dm
  rw [apRes, Law.resid, Law.resid, smul_add, Finset.smul_sum]
  simp only [t, Function.comp_apply, fderiv_comp p (ct.differentiableAt one_ne_zero)
    (c.differentiableAt one_ne_zero), ContinuousLinearMap.comp_apply,
    ← map_smul, leg_slim hd, e]
  exact congrArg₂ (· + ·) (shift_sum _ _ _ _ rfl rfl rfl rfl _ _) rfl

lemma equiv_slim (a Δ : ℝ) (h : IsEquiv u) : IsEquiv (u ∘ slim a Δ) :=
  fun p hp => h (slim a Δ p) hp

/-- Compatibility with equivariance via pushing to physical coordinates. -/
lemma desc (a : ℝ) (hd : Δ ≠ 0) : law.Descends State.turnL (param a Δ) where
  inv _ _ _ _ := rfl
  cov u q c cv nz hc h := by
    have h₁ := h q (by simp)
    have h₂ := h (q.turn c) (by simp)
    obtain ⟨cu, s, e⟩ := push hd h₁.2.1 h₁.2.2
    obtain ⟨cu', s', e'⟩ := push hd h₂.2.1 h₂.2.2
    rw [e', e, map_smul]
    refine congrArg (Δ • ·) ((apLaw_descends _ (fun _ _ _ _ => rfl)).cov _
      (widen a Δ q) c (equiv_slim _ _ cv) nz hc ?_)
    intro p hp
    refine ⟨contDiffAt_const.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_const), ?_⟩
    rcases hp with rfl|hp
    · exact ⟨cu, s.good⟩
    · rw [mem_singleton_iff.mp hp]; exact ⟨cu', s'.good⟩

/-- In the limit Δ=0 the system has no transverse derivatives. -/
lemma quiet (a : ℝ) (flat : fderiv ℝ u q dw = 0) :
    law.resid (param a 0) u q = 0 := by
  simp only [Law.resid, law, param, zero_smul, add_zero]
  apply Finset.sum_eq_zero
  intro i _
  split
  · subst i
    rw [show leg q 3 = dw from rfl, flat, map_zero]
  · simp

end AP.Rescale
end

namespace Spatial.Continue
open SmoothBranching

open AP hiding Pt Box
open SmoothBranching.Ultra SmoothBranching.PDE

/-!
## Extending converging data

We extend at the interval endpoints by Seeley. The order 33
jet bounds at halo points persist, hence give convergence to
order 32 through neighborhoods.
-/

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure BoundedJet (f : Hy (E → F)) (x : Hy E) : Prop where
  cd : Ev (ContDiffAt ℝ ∞ f x)
  jet : JetAt .base 33 1 f x

lemma BoundedJet.comp {f : Hy (E → F)} {g : Hy (F → G)} {x : Hy E}
    (hg : BoundedJet g (f x)) (hf : BoundedJet f x) :
    BoundedJet (g ∘ f) x :=
  ⟨(hg.cd.and hf.cd).mono (fun h => h.1.comp _ h.2), hf.jet.comp_left hg.jet (.const _)⟩

lemma bounded_family {f : E × F → G} (hf : ContDiff ℝ ∞ f)
    {p : Hy E} {q : Hy F} {p₀ : E} {q₀ : F} (hp : Near (𝓝 p₀) p) (hq : Near (𝓝 q₀) q) :
    BoundedJet (fun y => f (p, y)) q := by
  refine ⟨.of_forall (hf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt, ?_⟩
  have c := (JetAt.of_near (k := 0) (b := .base) contDiffAt_id hp).val
  exact ((JetAt.const c).prodMk (.of_near contDiffAt_id hq)).comp_left
    (.of_near ((hf.of_le (by decide)).contDiffAt) (hp.prodMk hq)) (.const _)

lemma bounded_ext [Seeley.Theory]
    {f : Hy (E × ℝ → F)} {x : Hy E} {y : Hy ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ Seeley.touch y) → BoundedJet f (x, t)) :
    BoundedJet (Seeley.extend f) (x, y) := by
  constructor
  · have : Ev (∀ t ∈ Seeley.touch y, ContDiffAt ℝ ∞ f (x, t)) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht => (h t ht).cd
    exact this.mono fun h => Seeley.contDiffAt_extend le_rfl fun t ht =>
      (h t ht).contDiffWithinAt
  obtain ⟨C, c, pos, bound⟩ := jetAt_uniform _ (fun t => t ∈ Seeley.touch y)
    (fun _ => 33) (fun _ => 1) (fun _ => f) (fun t => (x, t)) (fun t ht => (h t ht).jet)
  have s : Seeley.cost 33 ≲[.base] 1 := .const _
  apply JetAt.of_bound (B := Seeley.cost 33 * C) (by simpa using s.mul c)
  filter_upwards [pos, bound] with _ pos bound
  refine ⟨Seeley.contDiffAt_extend (by decide)
      (fun t ht => (bound t ht).1.contDiffWithinAt),
    Seeley.jnorm_extend_le (fun t ht => (bound t ht).1.contDiffWithinAt) pos.le ?_⟩
  intro t ht
  have mem : (x, t) ∈ univ ×ˢ Ici 0 := ⟨trivial, Seeley.nonneg_of_mem ht⟩
  rw [jnormWithin_eq_jnorm (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _))
    mem (bound t ht).1]
  simpa using (bound t ht).2

def limitFn (f : Hy (E → F)) (x : E) := uf.limUnder fun i => @f i x

/-- Halo hypothesis gives uniform bounds near x. -/
lemma strong [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : Hy (E → F)} {x : E}
    (h : ∀ y : Hy E, Near (𝓝 x) y → BoundedJet f y) :
    StrongAt True 32 uf @f (limitFn f) x := by
  have cd := (eventually_prod_near (fun y => ContDiffAt ℝ ∞ f y)).mpr
    fun y hy => (h y hy).cd
  refine ⟨?_, fun _ => cd⟩
  obtain ⟨C, -, s, hs, hb⟩ := uniformizeBound_near (fun _ => True) (jnorm 33 f)
    (fun _ => 1) (fun y hy _ => Budget.bound_base.mp (h y hy).jet.bound)
  obtain ⟨A, ha, B, hB, reg⟩ := eventually_prod_iff.mp cd
  filter_upwards [eventually_eventually_nhds.mpr hB, eventually_eventually_nhds.mpr hs]
    with y hB hs
  exact TendsCAt.ascoli (k := 32) (B := C) (eventually_prod_iff.mpr
    ⟨_, ha.and hb, _, hB.and hs, fun {_} hi {y} hy =>
      ⟨(reg hi.1 hy.1).of_le (by decide),
        (le_abs_self _).trans (by simpa using hi.2 y hy.2 trivial)⟩⟩)
end

/-- All samples near a nonnegative y₀ are near y₀. -/
lemma touched {y t : Hy ℝ} {y₀ : ℝ} (h : Near (𝓝 y₀) y)
    (hy₀ : 0 ≤ y₀) (ht : Ev (t ∈ Seeley.touch y)) : Near (𝓝 y₀) t := by
  intro s hs
  have e : Ev (Seeley.touch y ⊆ s) := h.ev <| Seeley.touch_upper (by
    rw [Seeley.touch_nonneg hy₀]
    rintro _ rfl
    exact nhdsWithin_le_nhds hs)
  exact (e.and ht).mono fun h => h.1 h.2

section

variable (l r a : ℝ) (s : Raw)

abbrev Page := Q × ℝ → State

def read (r a : ℝ) (y : Q × ℝ) : Pt := ((r - y.2, a), y.1)
def reverse (w : ℝ) (y : Q × ℝ) := (y.1, w - y.2)

/-- The extension as a function of (spin frame vector, distance
to left). First extend through the right endpoint, then through
the left. Width ≥ 1 ensures that the final samples under this pair
of extensions will always be in the interval. -/
def page : Page :=
  Seeley.extend (Seeley.extend ((s ∘ Pt.ap) ∘ read r a) ∘ reverse (r-l))

def lift (l : ℝ) (u : Page) (q : AP.Pt) := u (q.u, Real.log q.v - l)

lemma equiv_page (h : IsEquiv s) : IsEquiv (lift l (page l r a s)) := by
  intro q hq c hc
  change _ = (State.turnL c).toLinearMap (page ..)
  unfold lift page
  rw [← Seeley.extend_map]
  refine Seeley.line_congr fun y _ => ?_
  dsimp only [Function.comp_apply]
  rw [← Seeley.extend_map]
  exact Seeley.line_congr fun z _ => h (read r a (q.u, z)).ap hq c hc

variable {l r a s}

lemma read_page {p : Pt} (ha : p.x = a) (ht : p.t ∈ Icc l r) :
    page l r a s (p.q, p.t - l) = s p.ap := by
  rw [page, Seeley.extend_nonneg (sub_nonneg.mpr ht.1)]
  simp only [Function.comp_apply, reverse, sub_sub_sub_cancel_right]
  rw [Seeley.extend_nonneg (sub_nonneg.mpr ht.2)]
  simp only [Function.comp_apply, read, sub_sub_cancel, ← ha]

/-- The extensions keep bounds near the closed interval. -/
lemma page_strong [Seeley.Theory] {l r₀ a₀ : ℝ} {r a : Hy ℝ}
    (hr : Near (𝓝 r₀) r) (ha : Near (𝓝 a₀) a) (wide : Ev (l + 1 ≤ r))
    {s : Hy Raw} {q : Q} {t : ℝ} (ht : t ∈ Icc l r₀)
    (h : ∀ p : Hy Pt, Near (𝓝 ((t, a₀), q)) p → Ev (p.x = a) → Ev (p.t ∈ Icc l r) →
      BoundedJet (s ∘ Pt.ap) p) :
    StrongAt True 32 uf (fun i => page l (@r i) (@a i) (@s i))
      (limitFn (page l r a s)) (q, t - l) := by
  refine strong (f := page l r a s) fun y hy => bounded_ext fun u hu => ?_
  have nu := touched hy.snd (sub_nonneg.mpr ht.1) hu
  have width := hr.sub (.const l)
  refine BoundedJet.comp (bounded_ext fun v hv => ?_)
    (bounded_family (contDiff_snd.fst.prodMk (contDiff_fst.sub contDiff_snd.snd))
      width (hy.fst.prodMk nu))
  change Ev (v ∈ Seeley.touch (r-l-u)) at hv
  have nv := touched (by simpa using width.sub nu) (sub_nonneg.mpr ht.2) hv
  have nt : Near (𝓝 t) (r - v) := by simpa using hr.sub nv
  refine BoundedJet.comp (h _ ((nt.prodMk ha).prodMk hy.fst) (.of_forall rfl) ?_)
    (bounded_family (((contDiff_fst.fst.sub contDiff_snd.snd).prodMk contDiff_fst.snd).prodMk
      contDiff_snd.fst) (hr.prodMk ha) (hy.fst.prodMk nv))
  filter_upwards [hu, hv, wide] with _ hu hv wide
  change r - v ∈ Icc l r
  refine ⟨?_, sub_le_self _ (Seeley.nonneg_of_mem hv)⟩
  rcases le_or_gt 0 (r-l-u) with hn|hn
  · rw [Seeley.touch_nonneg hn, mem_singleton_iff] at hv
    linarith only [hv, Seeley.nonneg_of_mem hu]
  · linarith only [wide, (Seeley.touch_bounds hn hv).2.1]

end

/-!
## Applying the smooth Cauchy theorem
-/

open AP.Rescale

def shell (l r : ℝ) : AP.Box := ⟨Real.exp l, Real.exp r, fun _ => 0, fun _ => 1⟩

lemma lift_quiet (l z : ℝ) (u : Page) (p : AP.Pt) :
    law.resid (param z 0) (lift l u) p = 0 := by
  apply quiet
  by_cases h : DifferentiableAt ℝ (lift l u) p
  · have d : HasDerivAt (fun y : ℝ => ((p.v, y), p.u)) dw p.w :=
      (((hasFDerivAt_const p.v p.w).prodMk (hasFDerivAt_id p.w)).prodMk
        (hasFDerivAt_const p.u p.w)).hasDerivAt
    have e := h.hasFDerivAt.comp_hasDerivAt p.w d
    exact e.unique (hasDerivAt_const p.w (lift l u p))
  · rw [fderiv_zero_of_not_differentiableAt h]
    rfl

variable {w : Wing} {A : ℝ} {seed : Seed} {b : Box}

/-- Initial data converge to the static solution near the shell,
which is based on the standard entry depth z. Safety of the
old solution gives spacelikeness there. -/
lemma shell_data [Seeley.Theory] (crit : Criterion 33 w A seed)
    (ok : b.Ok w) {z : ℝ} (hz : z ∈ stages w b)
    {a c d : Hy ℝ} {s : Hy Raw} (ha : Near (𝓝 z) a)
    (h : Ev (Step w A seed b a c d s))
    (q : AP.Pt) (hq : q ∈ (shell b.lo (b.right w z)).set) :
    let u : Hy Page := page b.lo (b.right w a) a s
    StrongAt True 32 uf (fun i => lift b.lo (@u i)) (lift b.lo (limitFn u)) q ∧
    law.Timely 0 (param z 0 q, lift b.lo (limitFn u) q) := by
  intro u
  let r : Hy ℝ := b.right w a
  have hv : 0 < q.v := (Real.exp_pos _).trans_le hq.1.1
  let t := Real.log q.v
  have ht : t ∈ Icc b.lo (b.right w z) :=
    ⟨(Real.le_log_iff_exp_le hv).mpr hq.1.1, (Real.log_le_iff_le_exp hv).mpr hq.1.2⟩
  have hr := ha.map_nhds (ok.right_cd (n := 1) (stage_depth ok hz)).continuousAt
  have wide : Ev (b.lo + 1 ≤ r) := h.mono fun g => ok.right_lower (stage_depth ok g.entry)
  have zp := stage_pos ok hz
  have old := h.mono fun g => g.old
  have enter {p : Hy Pt} (e : Ev (p.x = a)) (ht : Ev (p.t ∈ Icc b.lo r)) (ne : Ev (p.q ≠ 0)) :
      Ev ((cut b c).Within w p) := by
    filter_upwards [h, e, ht, ne] with _ g e ht ne
    rw [in_cut ok g.src, Box.Within, e]
    exact ⟨⟨stage_depth ok g.entry, ht, ne⟩, g.ac.le⟩
  have reg : StrongAt True 32 uf @u (limitFn u) (q.u, t - b.lo) := by
    refine page_strong hr ha wide ht fun p near e ht => ?_
    have hp := enter e ht (near.snd.ev_ne (.const _) hq.2.2)
    refine ⟨?_, crit.bounds old hp near hq.2.2 zp⟩
    filter_upwards [old, hp] with _ g hp
    exact (g.works.cd p hp).self_of_nhds.comp p contDiff_ap.contDiffAt
  constructor
  · refine (StrongAt.fixed (f₀ := fun p : AP.Pt => (p.u, Real.log p.v - b.lo)) ?_).andThen reg
    exact (continuousAt_fst.fst.eventually (lt_mem_nhds hv)).mono fun _ hp =>
      contDiffAt_snd.prodMk ((contDiffAt_fst.fst.log hp.ne').sub contDiffAt_const)

  -- For safety of the limit, approach with times in the interval.
  let p : Hy Pt := ((min t r, a), q.u)
  have nt : Near (𝓝 t) p.t := min_eq_left ht.2 ▸ (Near.const t).min hr
  have times : Ev (p.t ∈ Icc b.lo r) :=
    wide.mono fun g => ⟨le_min ht.1 ((lt_add_one _).le.trans g), min_le_right ..⟩
  have hp := enter (.of_forall rfl) times (.of_forall hq.2.2)
  let v := lift b.lo (limitFn u) q
  have ns : Near (𝓝 v) (s p.ap) := by
    have y := ((Near.const q.u).prodMk (nt.sub (.const _))).index_pair.map reg.tends.tendsto
    exact y.congr (times.mono fun g => read_page (p := p) rfl g)

  let W := (widen z 0 q).w
  have W_eq : W = z/q.v := by simp [W, widen, AP.Pt.w]
  have nv : Near (𝓝 q.v) p.ap.v := by
    simpa [t, Real.exp_log hv] using! nt.map_nhds Real.continuous_exp.continuousAt
  have nw : Near (𝓝 W) p.ap.w := by
    rw [W_eq]
    exact (ha.div nv hv.ne').congr (.of_forall (ap_w p).symm)

  have det := (ns.prodMk nw).map_nhds (state_det_tuple 1 _).continuousAt
  have good : v.Good W 1 :=
    ⟨one_pos, (by norm_num : (0:ℝ) < 1/2).trans_le <| (Near.const _).le det <|
      (old.and hp).mono fun g => (crit.safe g.1 p g.2).1⟩
  have speed := (ns.prodMk (nw.prodMk (.const 1))).map_nhds (State.continuousAt_speed good)
  have x : q.v * W = z := by rw [W_eq, mul_div_cancel₀ _ hv.ne']
  refine timely ⟨hv, good, ?_⟩ (zp.le.trans x.ge)
  change -(7/8) * (q.v * W) < _
  rw [x]
  calc
    _ < -(3/4) * z := by linarith only [zp]
    _ ≤ _ := ((Near.const _).mul ha).le (speed.mul (nv.pow 2))
      ((old.and hp).mono fun g => safe_point (crit.safe g.1) g.2)

lemma shell_param {z : ℝ} {a d : Hy ℝ} (ha : Near (𝓝 z) a) (hd : Near (𝓝 z) d)
    (q : AP.Pt) (hv : 0 < q.v) :
    StrongAt True 31 uf (fun i => param (@a i) (@d i - @a i)) (param z 0) q := by
  let s : Hy (ℝ × ℝ) := (a, d-a)
  have hs : Near (𝓝 (z, 0)) s := ha.prodMk (by simpa using hd.sub ha)
  have c : StrongAt True 31 uf (fun i _ => @s i) (fun _ => (z, 0)) q :=
    ⟨.of_forall fun _ => tendsCAt_const hs.tendsto, fun _ => .of_forall fun _ => contDiffAt_const⟩
  let f (x : (ℝ × ℝ) × AP.Pt) := param x.1.1 x.1.2 x.2
  refine (c.prodMk (.fixed (.of_forall fun _ => contDiffAt_id))).andThen
    (.fixed (f₀ := f) ?_)
  filter_upwards [continuousAt_snd.fst.fst.eventually (lt_mem_nhds hv)] with _ hx
  exact contDiffAt_snd.fst.fst.prodMk
    (((contDiffAt_fst.fst.add (contDiffAt_fst.snd.mul contDiffAt_snd.fst.snd)).div
      contDiffAt_snd.fst.fst hx.ne').prodMk contDiffAt_fst.snd)

/-!
## Step
-/

/-- Slimmed strip lies in the interior of the fattened shell. -/
lemma reach (ok : b.Ok w) {z : ℝ} (hz : z ∈ stages w b)
    {a d : Hy ℝ} (ha : Near (𝓝 z) a) (hd : Near (𝓝 z) d)
    (h : Ev (sign w * a < sign w * d)) {δ : ℝ} (pos : 0 < δ) :
    Ev (∀ p : Pt, b.Within w p →
      sign w * p.x ∈ Icc (sign w * a) (sign w * d) →
      ((shell b.lo (b.right w z)).fatten δ).set ∈ 𝓝 (slim a (d-a) p.ap)) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun hx => ?_
  have c := Near.const (sign w)
  have n : Near (𝓝 (sign w * z)) (sign w * p.x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (c.mul ha).tendsto (c.mul hd).tendsto hx.left hx.right
  have nx : Near (𝓝 z) p.x := by
    simpa [mul_div_cancel_left₀ _ (sign_ne w)] using n.div c (sign_ne w)
  have hi := nx.map_nhds (ok.right_cd (n := 1) (stage_depth ok hz)).continuousAt.rexp
  filter_upwards [h, hp, hx, hi.ev (gt_mem_nhds (lt_add_of_pos_right _ pos))]
    with _ h hp hx hi
  let q := slim a (d-a) p.ap
  have hv : q.v ∈ Ioo (Real.exp b.lo - δ) (Real.exp (b.right w z) + δ) :=
    ⟨(sub_lt_self _ pos).trans_le (Real.exp_le_exp.mpr hp.2.1.1),
     (Real.exp_le_exp.mpr hp.2.1.2).trans_lt hi⟩
  have hw : q.w ∈ Icc 0 1 := by
    have e : p.ap.v * p.ap.w = p.x := congrArg Pt.x (fromAP_ap p)
    change (p.ap.v*p.ap.w - a)/(d-a) ∈ Icc 0 1
    rw [e, ← mul_div_mul_left _ _ (sign_ne w), mul_sub, mul_sub]
    exact ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr h.le),
      (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hx.2 _)⟩
  have hu : q.u ≠ 0 := hp.2.2
  filter_upwards [continuousAt_fst.fst.eventually (Icc_mem_nhds hv.1 hv.2),
    continuousAt_fst.snd.eventually (Icc_mem_nhds ((sub_lt_self _ pos).trans_le hw.1)
      (hw.2.trans_lt (lt_add_of_pos_right _ pos))), continuousAt_snd.eventually_ne hu]
    with _ a b c
  exact ⟨a, b, c⟩

/-- On any infinitesimal step, the strip exists. Overall strategy:
apply smooth stability to the rescaled system, limiting solution
static in y. Slimmed points land within the region of validity.
All the limit arguments have been done above as shell data, parameter
smoothness, and reach. -/
public theorem step_strip [CauchyAPI] [Seeley.Theory]
    (crit : Criterion 33 w A seed) (v : ValidBox w A b)
    {z : ℝ} {a c d : Hy ℝ} (hz : z ∈ stages w b)
    (ha : Near (𝓝 z) a) (hd : Near (𝓝 z) d)
    {s : Hy Raw} (h : Ev (Step w A seed b a c d s)) :
    Ev (∃ t, Strip w b a d s t) := by
  have lt := h.mono fun g => g.ac.trans_le g.cd
  have ne : Ev (d - a ≠ 0) := lt.mono fun l => sub_ne_zero.mpr (ne_of_apply_ne _ l.ne')
  have tidy : (shell b.lo (b.right w z)).Tidy :=
    ⟨Real.exp_le_exp.mpr (v.box.right_gt (stage_depth v.box hz)).le,
      fun _ _ => .of_forall fun _ => contDiffAt_const,
      fun _ _ => .of_forall fun _ => contDiffAt_const⟩
  have data := shell_data crit v.box hz ha h
  obtain ⟨u, -, δ, pos, sol⟩ := CauchyAPI.cauchy sound State.spinAction tidy
    (fun q hq => shell_param ha hd q ((Real.exp_pos _).trans_le hq.1.1))
    (fun q hq => (data q hq).1) (fun q hq => (data q hq).2)
    (fun _ _ => .of_forall (lift_quiet _ _ _))
    ((ne.and h).mono fun g => ⟨desc _ g.1, equiv_page _ _ _ _ g.2.old.equiv⟩) 0
  filter_upwards [sol, reach v.box hz ha hd lt pos, h, ne, lt] with i sol cover g ne lt
  obtain ⟨cov, sol⟩ := sol
  refine ⟨u i ∘ slim a (d-a), ?_, ?_⟩
  · intro p hp left
    obtain ⟨hp, right⟩ := (in_cut v.box g.dst).mp hp
    have n := cover p hp ⟨left, right⟩
    obtain ⟨-, cd, dm, eqn, -⟩ := sol _ (mem_of_mem_nhds n)
    have r := push ne (cd.of_le (by decide)) dm
    dsimp only at r
    rw [widen_slim p.ap_v_pos ne, eqn] at r
    obtain ⟨-, speed, e⟩ := r
    refine ⟨?_, ⟨speed.good, (smul_eq_zero.mp e.symm).resolve_left ne⟩,
      equiv_slim _ _ cov p.ap hp.2.2, ?_⟩
    · filter_upwards [(slim_cd a (d-a)).continuous.continuousAt.eventually n] with p hp
      exact (sol _ hp).2.1.comp p (slim_cd _ _).contDiffAt
    · have x : p.ap.v * p.ap.w = p.x := congrArg Pt.x (fromAP_ap p)
      exact x ▸ speed.speed.le
  · intro p hp e
    have n := cover p hp (by rw [e]; exact ⟨le_rfl, lt.le⟩)
    obtain ⟨-, -, -, -, init⟩ := sol _ (mem_of_mem_nhds n)
    refine (init ?_).trans ?_
    · rw [zero_mul, sub_zero]
      have x : p.ap.v * p.ap.w = p.x := congrArg Pt.x (fromAP_ap p)
      exact show (_ - _) / _ = 0 by rw [x, e, sub_self, zero_div]
    · unfold lift
      change page _ _ _ _ (p.q, Real.log (Real.exp p.t) - b.lo) = _
      rw [Real.log_exp]
      exact read_page e (e ▸ hp.2.1)

end Spatial.Continue

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
