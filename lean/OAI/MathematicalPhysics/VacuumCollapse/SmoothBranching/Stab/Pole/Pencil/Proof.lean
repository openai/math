module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pencil
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pencil.Force
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pencil

open Stabilization

/-!
# The square border on phase data

Proof of `PencilAPI`, the abstract obstruction matrix argument
for the ordinary return (compare IV Hm5, for its reduced equation).
Only qualitative hypotheses are needed: the clean split and compactness
facts of the spectral API below the twist, surjectivity with actuator
columns, and one response per independent sensor reading. We conclude
regularity of the square border and the properties `RegularFacts` of
D (reading ↦ actuator), in
particular persistence, holomorphic dependence on twist, and the
criterion for a semisimple scalar group in the whole upper spectrum.

Differences/details:
* Here sensors are smooth and compact in time, not sky integrals.
  We don't extend to trial variations by twisted copies with jumps;
  instead we solve through a sufficiently large number of periods
  **moving the sensor into this long slab**, then multiply the reading
  by the compensating inverse twist power. On matched inputs this is
  just the given reading (`Screen.matches` in `Force`).
* `Rig` collects just the apparatus and a split at or below the twist,
  so that `alternative` (in `Fredholm`, finite-dimensional after
  removing stable part) applies. `Clear` is invertibility via
  injectivity; on this rig equivalent to `Regular`, which is tested
  on actual twisted responses, not depending on the choice of sensor row
  extension. `Ready` adds the full spectral hypotheses.
* `Ready.stable` uses `robust` in `Fredholm`: at a clean limit,
  bounded approximate null vectors of varying square borders are tight in the
  phase gauge. This takes strong continuity of rows/columns (`Force`)
  but doesn't require operator-norm continuity of wave evolution.
* `Ready.column` gives twist derivatives by differentiating individual
  solves, via the inverse bound encoded in `Robust.pull`.
  `Ready.simple` directly excludes a Jordan chain using differentiated
  bordered equations at a zero of D, so doesn't need to pass to a pole
  bound for the resolvent. `Ready.semi` also includes a shortcut for
  identifying the scalar group if its dimension is already known.

This doesn't concern the hypotheses specific to a feedback construction
or the subsequent estimates on D (e.g., avoidance at other twists via
Cauchy), nor does it seek quantitative inverse or parameter-derivative
bounds.

## The block and its interpretation

Input: seam state and actuator vector. Output: seam fault and sensor
reading. We take the shifted-slab extension for the second row; only
its restriction to zero-fault pairs needs a canonical interpretation.

This identifies regularity with invertibility via the alternative.
Also if PBH holds, realizing a basis of readings implies regularity.
-/

set_option autoImplicit false

noncomputable section

section
open Stabilization.Branching

open Stabilization SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped Cx FastInstances Topology
attribute [local instance 1002] Cx.instNormedSpaceReal

variable {d : ℕ}
variable {x : Return SymIx} {r : ℝ} {a : Emitter d} {b : Receiver d} {n : ℕ} {z : ℂ}

section

abbrev Ctrl (d : ℕ) := Cx (V d)
abbrev Space (d : ℕ) := Cx State × Ctrl d

abbrev cost (x : Return SymIx) : Gauge (Space d) :=
  (x.X 32).cx.prod Gauge.ofNorm

abbrev legal (x : Return SymIx) : Submodule ℂ (Space d) :=
  dom (p := x.X 32) Shop.state_valid

theorem legal_mem {q : Space d} :
    q ∈ legal x ↔ (cost x).mem q := by
  rw [Conv.prod_mem Shop.state_valid.cx Gauge.ofNorm_valid]
  exact ⟨fun h => ⟨h, _, le_rfl⟩, fun h => h.1⟩

def border (x : Return SymIx) (a : Emitter d) (b : Receiver d)
    (n : ℕ) (z : ℂ) : Module.End ℂ (Space d) :=
  let v := LinearMap.fst ℂ (Cx State) (Ctrl d)
  let f := (a.send x.P z).comp (LinearMap.snd ℂ (Cx State) (Ctrl d))
  (((res x.A z).comp v) - (Cx.map x.kick).comp f).prod
    ((z ^ n)⁻¹ • (row x b n).comp (v.prod f))

theorem border_fst (q : Space d) :
    (border x a b n z q).1 =
    res x.A z q.1 - Cx.map x.kick (a.send x.P z q.2) := rfl

theorem border_snd (q : Space d) :
    (border x a b n z q).2 =
    (z ^ n)⁻¹ • row x b n (q.1, a.send x.P z q.2) := rfl

theorem shape (v : Cx State) :
    (border x a b n z (v, 0)).1 = res x.A z v := by
  rw [border_fst, map_zero, map_zero, sub_zero]

structure Rig (x : Return SymIx) (r : ℝ) (a : Emitter d) (b : Receiver d)
    (n : ℕ) (z : ℂ) : Prop where
  base : x.Base r
  armed : Armed a x.P x.c
  screen : Screen b x.P n
  window : Window (x.X 32) x.A z

structure Clear (x : Return SymIx) (r : ℝ) (a : Emitter d) (b : Receiver d)
    (n : ℕ) (z : ℂ) : Prop extends Rig x r a b n z where
  inject : ∀ q ∈ legal x, border x a b n z q = 0 → q = 0

abbrev start : Cx Fields →ₗ[ℂ] Cx State :=
  Cx.map (Ground.trace 0)

abbrev Signal := Cx Fields

variable {c : Ctrl d} {u : Signal}

theorem start_pair (hu : Responds x a z c u) (w : ℂ) :
    start u w = (u w).pair 0 :=
  (hu.2 w).trace 0

theorem start_legal (hu : Responds x a z c u) : (start u, c) ∈ legal x := by
  have m (w : ℂ) : (x.X 32).mem (start u w) := by
    rw [start_pair hu]
    exact (hu.2 w).pair_mem _
  exact Shop.state_valid.cx_mem.mpr ⟨m _, m _⟩

private theorem probe {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E} {v : Cx E}
    (hv : p.cx.mem v) (w : ℂ) : p.mem (v w) :=
  ⟨_, Gauge.cx_apply hv.choose_spec w⟩

private def shift (hz : z ≠ 0) : ℂ ≃ₗ[ℝ] ℂ := (Units.mk0 z hz).mulRightLinearEquiv ℝ

theorem Clear.unique (h : Clear x r a b n z) {p q : Space d}
    (hp : p ∈ legal x) (hq : q ∈ legal x)
    (e : border x a b n z p = border x a b n z q) : p = q :=
  sub_eq_zero.mp (h.inject _ ((legal x).sub_mem hp hq) (by rw [map_sub, e, sub_self]))

namespace Rig

variable (h : Rig x r a b n z)
include h

theorem ne : z ≠ 0 := h.window.ne

variable [LabelAPI] [RunAPI]

theorem start_eq (hu : Responds x a z c u) :
    border x a b n z (start u, c) = (0, Cx.map b.read u) := by
  apply Prod.ext
  · rw [border_fst, res_apply, sub_sub, sub_eq_zero]
    have tw : x.twists (shift h.ne) u := hu.1
    refine Cx.ext fun w => ?_
    change start u (shift h.ne w) = x.A (start u w) + x.kick (a.send _ _ c w)
    rw [start_pair hu, start_pair hu, ← tw.pair, zero_add]
    exact h.base.step lo ((hu.2 w).slab h.base.pos)
  · rw [border_snd, h.screen.matches h.base hu.2 hu.1 (fun w => (start_pair hu w).symm),
      inv_smul_smul₀ (pow_ne_zero _ h.ne)]

theorem start_unique {v : Cx Fields} (hu : Responds x a z c u)
    (hv : Responds x a z c v) (e : start u = start v) : u = v :=
  DFunLike.coe_injective <| Return.twists.unique (S := shift h.ne)
    hu.1 hv.1 h.base lo hu.2 hv.2 (fun w => by rw [← start_pair hu, ← start_pair hv, e])

variable [RegAPI]

theorem maps {q : Space d} (hq : q ∈ legal x) : border x a b n z q ∈ legal x :=
  h.window.valid.cx.sub_mem (h.window.res_mem hq)
    (let m := probe (h.armed.send_mem 32 h.base.pos h.ne q.2)
     h.window.valid.cx_mem.mpr ⟨h.base.kick_mem lo h.base.high (m _),
                                 h.base.kick_mem lo h.base.high (m _)⟩)

theorem iff_surj :
    Clear x r a b n z ↔ ∀ p ∈ legal x, ∃ q ∈ legal x, border x a b n z q = p := by
  obtain ⟨_, _, hz, hs⟩ := h.window.below
  exact Iff.trans ⟨fun g => g.inject, fun hi => ⟨h, hi⟩⟩
    (alternative hs h.window.valid hz (border x a b n z) shape (fun _ => h.maps))

variable [Return.API]

theorem lift {q : Space d} (hq : q ∈ legal x) {g}
    (e : border x a b n z q = (0, g)) :
    ∃ v, Responds x a z q.2 v ∧ start v = q.1 ∧ Cx.map b.read v = g := by
  have he := congrArg Prod.fst e
  rw [border_fst, res_apply, sub_sub, sub_eq_zero] at he
  let f := a.send x.P z q.2
  obtain ⟨v, tv, hv⟩ := h.base.dynamics.glue.twisted lo h.base.high
    (S := shift h.ne) (f := f.toLinear) (v := q.1.toLinear)
    (fun w _ _ ht => probe (h.armed.send_mem 32 ht h.ne q.2) w)
    (a.send_twist h.base.pos h.ne q.2)
    (probe (v := q.1) hq)
    (fun w => DFunLike.congr_fun he.symm w)
  have hr : Responds x a z q.2 (Cx.ofLinear v) := ⟨tv, fun w => (hv w).1⟩
  have hs : start (Cx.ofLinear v) = q.1 :=
    Cx.ext fun w => (start_pair hr w).trans (hv w).2
  refine ⟨_, hr, hs, ?_⟩
  have h' := h.start_eq hr
  rw [hs, Prod.mk.eta, e] at h'
  exact congrArg Prod.snd h'.symm

theorem iff_regular : Clear x r a b n z ↔ Regular x a b z := by
  constructor
  · intro k c u hu e
    have eq := k.inject _ (start_legal hu) (by rw [h.start_eq hu, e]; rfl)
    have hc : c = 0 := congrArg Prod.snd eq
    subst c
    refine ⟨rfl, h.start_unique hu ⟨fun _ _ => rfl, ?_⟩
      (by rw [map_zero]; exact congrArg Prod.fst eq)⟩
    rw [map_zero]
    exact fun _ => Return.Global.zero
  · intro hr
    refine ⟨h, fun q hq e => ?_⟩
    obtain ⟨u, hu, hs, he⟩ := h.lift (g := 0) hq e
    obtain ⟨hc, rfl⟩ := hr hu he
    exact Prod.ext (by rw [← hs, map_zero]; rfl) hc

omit [Return.API] in
theorem via_columns (hp : PBH x a z)
    (hall : ∀ i, ∃ c u, Responds x a z c u ∧ Cx.map b.read u = column i) :
    Clear x r a b n z := by
  let W := (legal x).map (border x a b n z)
  have hc (i : Fin d) : (0, column i) ∈ W := by
    obtain ⟨_, _, hu, e⟩ := hall i
    exact ⟨_, start_legal hu, by rw [h.start_eq hu, e]⟩
  have vert (g : Ctrl d) : (0, g) ∈ W := by
    let j := LinearMap.inr ℂ (Cx State) (Ctrl d)
    change j g ∈ W
    rw [← sum_column g, map_sum]
    exact W.sum_mem fun i _ => by rw [map_smul]; exact W.smul_mem _ (hc i)
  refine h.iff_surj.mpr fun p hm => ?_
  obtain ⟨v, c, hv, e⟩ := hp p.1 hm
  let w := border x a b n z (v, c)
  have hw : w ∈ W := ⟨(v, c), hv, rfl⟩
  have he : w.1 = p.1 := by
    dsimp only [w]
    rw [border_fst, res_apply, e, add_sub_cancel_left]
  have eq : p = w + (0, p.2 - w.2) := Prod.ext
    (he.symm.trans (add_zero _).symm) (add_sub_cancel _ _).symm
  change p ∈ W
  rw [eq]
  exact W.add_mem hw (vert _)

end Rig

/-- Lift pure sensor data. -/
def lift (x : Return SymIx) (a : Emitter d) (b : Receiver d) (n : ℕ) (z : ℂ) :
    Ctrl d →ₗ[ℂ] Space d :=
  Classical.epsilon fun L => ∀ g,
    L g ∈ legal x ∧ border x a b n z (L g) = (0, g)

namespace Clear

variable [LabelAPI] [RunAPI] [RegAPI]
variable (h : Clear x r a b n z)
include h

theorem surj : ∀ p ∈ legal x, ∃ q ∈ legal x, border x a b n z q = p :=
  h.iff_surj.mp h

theorem pbh : PBH x a z := by
  intro y hy
  obtain ⟨q, hq, e⟩ := h.surj (y, 0) hy
  have he := congrArg Prod.fst e
  rw [border_fst, res_apply, sub_eq_iff_eq_add'] at he
  exact ⟨_, _, hq, he⟩

theorem solve : ∀ g, lift x a b n z g ∈ legal x ∧
    border x a b n z (lift x a b n z g) = (0, g) := by
  choose L hm he using fun g => h.surj (0, g) h.window.valid.cx.zero_mem
  let f : Ctrl d →ₗ[ℂ] Space d := {
    toFun := L
    map_add' := fun g k => h.unique (hm _) ((legal x).add_mem (hm _) (hm _)) (by
      rw [map_add, he, he, he]; exact Prod.ext (zero_add _).symm rfl)
    map_smul' := fun c g => h.unique (hm _) ((legal x).smul_mem _ (hm _)) (by
      rw [map_smul, he, he]; exact Prod.ext (smul_zero _).symm rfl) }
  exact Classical.epsilon_spec
    (p := fun f : Ctrl d →ₗ[ℂ] Space d => ∀ g, f g ∈ legal x ∧ border x a b n z (f g) = (0, g))
    ⟨f, fun g => ⟨hm g, he g⟩⟩

theorem D_eq (hu : Responds x a z c u) : D x a b z (Cx.map b.read u) = c := by
  have hm : ∃ f : Ctrl d →L[ℂ] Ctrl d,
      ∀ c' u', Responds x a z c' u' → f (Cx.map b.read u') = c' := by
    refine ⟨((LinearMap.snd ..).comp (lift x a b n z)).toContinuousLinearMap, ?_⟩
    intro c' u' hu'
    obtain ⟨hm, he⟩ := h.solve (Cx.map b.read u')
    exact congrArg Prod.snd (h.unique hm (start_legal hu') (he.trans (h.start_eq hu').symm))
  exact Classical.epsilon_spec hm c u hu

omit [RegAPI] in
theorem unique_response {v} (hu : Responds x a z c u)
    (hv : Responds x a z c v) (e : Cx.map b.read u = Cx.map b.read v) : u = v :=
  h.start_unique hu hv <| congrArg Prod.fst <|
    h.unique (start_legal hu) (start_legal hv) (by rw [h.start_eq hu, h.start_eq hv, e])

variable [Return.API]

theorem D_border {q : Space d} {g} (hq : q ∈ legal x)
    (e : border x a b n z q = (0, g)) : D x a b z g = q.2 :=
  let ⟨_, hu, _, he⟩ := h.toRig.lift hq e
  he ▸ h.D_eq hu

theorem D_lift (g : Ctrl d) : D x a b z g = (lift x a b n z g).2 :=
  h.D_border (h.solve g).1 (h.solve g).2

theorem zeroD {q : Space d} (hq : q ∈ legal x)
    (e : (border x a b n z q).1 = 0) (hD : D x a b z = 0) : q.2 = 0 := by
  rw [← h.D_border hq (Prod.ext e rfl), hD]
  rfl

theorem regular : Regular x a b z := h.iff_regular.mp h

theorem response (g : Ctrl d) : ∃ u, Responds x a z (D x a b z g) u ∧ Cx.map b.read u = g := by
  obtain ⟨hm, he⟩ := h.solve g
  obtain ⟨u, hu, _, e⟩ := h.toRig.lift hm he
  exact ⟨u, h.D_lift g ▸ hu, e⟩

theorem avoid (hi : Function.Injective (D x a b z)) :
    Green.Avoid (x.X 32) x.A z := by
  intro v hv he
  let q : Space d := (v, 0)
  have eq : (border x a b n z q).1 = 0 := (shape v).trans (sub_eq_zero.mpr he)
  exact congrArg Prod.fst (h.inject q hv (Prod.ext eq (hi
    ((h.D_border (q := q) hv (Prod.ext eq rfl)).trans (map_zero _).symm))))

theorem D_real (hr : z.im = 0) (g : V d) : (D x a b z (Cx.single g)).im = 0 := by
  obtain ⟨u, hu, e⟩ := h.response (Cx.single g)
  have he := h.D_eq (real_response hr hu 1)
  have hs : Cx.map b.read (Cx.single (u 1)) = Cx.single g := by
    have hw : b.read (u 1) = g := by
      change (Cx.map b.read u) 1 = g
      rw [e, Cx.single_apply, Complex.one_re, one_smul]
    exact Cx.ext fun w => by rw [Cx.map_apply, Cx.single_apply, map_smul, hw, Cx.single_apply]
  rw [hs] at he
  exact (congrArg Cx.im he).trans (Cx.single_im _)

end Clear

/-! ## Obtaining the window -/

variable [Return.API] [Green.Dichotomy]

theorem window (hx : x.Frozen r) (hz : Real.exp x.rate ≤ ‖z‖) :
    Window (x.X 32) x.A z :=
  let ⟨_, hs, hc⟩ := hx.spectral.clean le_rfl hx.toBase.high
  Window.of_clean hc ((Real.exp_lt_exp.mpr hs).trans_le hz)

theorem prep (h : Prepared x r a b z) : ∃ n, Rig x r a b n z := by
  obtain ⟨n, hn⟩ := Screen.exists h.sensor h.frozen.pos
  exact ⟨n, h.frozen.toBase, ⟨h.actor, h.frozen.pos, h.frozen.periodic, h.safe⟩, hn,
    window h.frozen h.above⟩

theorem pbh_test (hx : x.Frozen r) (hz : Real.exp x.rate ≤ ‖z‖)
    (ht : ∀ (n : ℕ) (L : State →ₗ[ℝ] V n), ((x.X 32).op Gauge.ofNorm).mem L →
      ∀ y, (x.X 32).cx.mem y → ∃ y', (x.X 32).cx.mem y' ∧
        Cx.map L y = Cx.map L y' ∧ Repairs x a z y') :
    PBH x a z := by
  have h := window hx hz
  obtain ⟨n, L, hL, hs⟩ := h.tests
  intro y hy
  obtain ⟨y', hy', he, v, c, hv, e⟩ := ht n L hL y hy
  obtain ⟨u, hu, eu⟩ := hs _ (h.valid.cx.sub_mem hy hy') (by rw [map_sub, he, sub_self])
  refine ⟨_, c, h.valid.cx.add_mem hv hu, ?_⟩
  rw [← res_apply, map_add, eu, res_apply, e, add_assoc, add_sub_cancel]

theorem unbordered {a : Emitter 0} (hx : x.Frozen r) (hz : Real.exp x.rate ≤ ‖z‖)
    (hp : PBH x a z) : Green.Avoid (x.X 32) x.A z := by
  refine (window hx hz).avoid (fun y hy => ?_)
  obtain ⟨v, c, hv, e⟩ := hp y hy
  have hc : c = 0 := Cx.ext fun _ => Subsingleton.elim _ _
  exact ⟨v, hv, by rw [res_apply, e, hc, map_zero, map_zero, zero_add]⟩

end

/-!
## Local stability and differentiation

For pencils near a regular one, apply `robust` and the alternative
to retain unique solvability; the matrix then varies continuously.
Its complex differentiability in the twist follows from the same
robustness applied to divided differences. We don't need to complete
the gauge domains.
-/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private theorem reconstruct :
    ∃ (k : ℕ) (p : Fin k → E) (R : (Fin k → E) →L[ℂ] E →L[ℂ] E),
      ∀ f : E →L[ℂ] E, R (fun i => f (p i)) = f := by
  let b := Module.finBasis ℂ E
  refine ⟨_, b, ((b.constr ℂ).trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap,
    fun f => ?_⟩
  exact congrArg LinearMap.toContinuousLinearMap
    (b.constr_eq ℂ (f := f.toLinearMap) (g := fun i => f (b i)) (fun _ => rfl))

private theorem near_end {f : E →L[ℂ] E} {g : Hy (E →L[ℂ] E)}
    (h : ∀ v, Near (𝓝 (f v)) (g v)) : ‖g - f‖ ≺₀ 1 := by
  obtain ⟨_, p, R, e⟩ := reconstruct (E := E)
  have h' : Near (𝓝 (fun i => f (p i))) (fun i => g (p i)) :=
    tendsto_pi_nhds.mpr (fun _ => h _)
  have t := h'.map R.continuous.continuousAt
  simp only [e, near_nhds_iff, dist_eq_norm] at t
  exact little_one_iff.mpr t

private theorem diff_end {f : ℂ → E →L[ℂ] E}
    (h : ∀ v, DifferentiableAt ℂ (fun w => f w v) z) : DifferentiableAt ℂ f z := by
  obtain ⟨_, p, R, e⟩ := reconstruct (E := E)
  have hs : DifferentiableAt ℂ (fun w i => f w (p i)) z :=
    differentiableAt_pi.mpr fun _ => h _
  simpa only [Function.comp_def, e] using R.differentiableAt.comp z hs

omit [FiniteDimensional ℂ E] in
private theorem deriv_end {f : ℂ → E →L[ℂ] E} (h : DifferentiableAt ℂ f z)
    (v : E) : deriv (fun w => f w v) z = deriv f z v := by
  rw [deriv_clm_apply h (differentiableAt_const _), deriv_const, map_zero, add_zero]
end

private theorem cost_valid : (cost (d := d) x).Valid :=
  Shop.state_valid.cx.prod Gauge.ofNorm_valid

private theorem both {q : Space d} {q' : Hy (Space d)} :
    Conv (cost x) q q' ↔ Conv (x.X 32).cx q.1 q'.1 ∧ Near (𝓝 q.2) q'.2 := by
  rw [Conv.prod Shop.state_valid.cx Gauge.ofNorm_valid, Conv.norm]

/-- Regular pencil in our spectral region. -/
structure Ready (x : Return SymIx) (r : ℝ) (a : Emitter d)
    (b : Receiver d) (n : ℕ) (z : ℂ) : Prop extends Clear x r a b n z where
  frozen : x.Frozen r
  above : Real.exp x.rate ≤ ‖z‖

namespace Ready

variable {y : Hy (Return SymIx)} {w : Hy ℂ}
variable [RegAPI] [LabelAPI] [RunAPI] [Return.API]

variable (h : Ready x r a b n z)
include h

private theorem strong (hy : x.Limit r y) (hw : Near (𝓝 z) w)
    {μ : ℝ} (hc : Green.CleanLimit (x.X 32) (x.X 32) x.A μ y.A)
    {q : Space d} {q' : Hy (Space d)} (hq : Conv (cost x) q q') :
    Conv (cost x) (border x a b n z q) (border y a b n w q') := by
  obtain ⟨v, k⟩ := both.mp hq
  have f {t} (ht : 0 < t) :
      Conv (x.c.force (32 + 1) (Set.Icc 0 t)).cx
        (a.send x.P z q.2) (a.send y.P w q'.2) := by
    apply (h.armed.send_conv _ ht h.ne hw k).congr
    filter_upwards [hy.period] with i e using by rw [e]
  have s : Near (𝓝 (z ^ n)⁻¹) (w ^ n)⁻¹ := (hw.tendsto.pow _).inv₀ (pow_ne_zero _ h.ne)
  exact both.mpr ⟨(res_conv hc hw v).sub (kick_conv h.base hy (f h.base.pos)),
    s.smul (h.screen.row_conv h.base hy v (f (h.screen.base h.base).pos))⟩

variable [Green.Dichotomy]

private theorem stable (hy : x.Limit r y) (hw : Near (𝓝 z) w) :
    Robust (cost x) (border x a b n z) (border y a b n w) ∧
      Ev (Clear y r a b n w) := by
  obtain ⟨μ, hm, hc⟩ := (h.frozen.spectral.nearby hy).clean le_rfl h.base.high (.inl h.base.room)
  have hz := (Real.exp_lt_exp.mpr hm).trans_le h.above
  have rb := robust hc hz hw ((border y a b n w).restrictScalars ℝ)
    (fun q hq => h.inject q (legal_mem.mpr hq)) (h.strong hy hw hc)
    (.of_forall shape)
  refine ⟨rb, ?_⟩
  have hw' : Ev (Real.exp μ < ‖w‖) :=
    hw.ev (continuous_norm.continuousAt.eventually (lt_mem_nhds hz))
  filter_upwards [rb.inject, hc.ev, hw', hy.base h.base, hy.period, hy.shop]
    with i hi clean ge base period shop
  have es : y.X 32 = x.X 32 := by unfold Return.X; rw [shop]
  have win := Window.of_clean clean ge
  rw [← es] at win
  exact ⟨⟨base, by rw [period, shop]; exact h.armed, period ▸ h.screen, win⟩,
    fun q hq => hi q (by rw [← es]; exact legal_mem.mp hq)⟩

theorem persist (hy : x.Limit r y) (hw : Near (𝓝 z) w) :
    Ev (Regular y a b w) ∧ ‖D y a b w - D x a b z‖ ≺₀ 1 := by
  obtain ⟨rb, hc⟩ := h.stable hy hw
  refine ⟨hc.mono (·.regular), near_end (fun g => ?_)⟩
  obtain ⟨hm, he⟩ := h.solve g
  have v : Conv (cost x) (lift x a b n z g) (lift y a b n w g) := by
    refine rb.pull (legal_mem.mp hm) ?_ ?_
    · filter_upwards [hc, hy.shop] with i hi e
      unfold cost Return.X
      rw [← e]
      exact legal_mem.mp (hi.solve g).1
    · rw [he]
      exact (Conv.const cost_valid (x := (0, g)) (legal_mem.mp h.window.valid.cx.zero_mem)).congr
        (hc.mono fun hi => (hi.solve g).2.symm)
  rw [h.D_lift g]
  exact (both.mp v).2.congr (hc.mono fun hi => (hi.D_lift g).symm)

/-! ## Fixed-input twist derivatives -/

omit [Green.Dichotomy] in
private theorem diff_row (q : Space d) :
    DifferentiableAt ℂ (fun t => (border x a b n t q).2) z := by
  simp only [border_snd]
  refine ((differentiableAt_id.fun_pow n).fun_inv (pow_ne_zero n h.ne)).fun_smul ?_
  obtain ⟨f, _, hf⟩ := h.armed.send_deriv (32 + 1) (h.screen.base h.base).pos h.ne q.2
  refine ((hasDerivAt_iff_tendsto_slope (f' := row x b n (0, f))).mpr
    (tendsto_iff_near.mpr fun w hw => ?_)).differentiableAt
  apply (h.screen.row_conv h.base h.base.limit (Conv.zero h.window.valid.cx) (hf hw)).congr
  refine .of_forall ?_
  intro i
  rw [slope_def_module, ← map_sub, ← map_smul]
  exact congrArg _ (Prod.ext (by simp) rfl)

omit [Green.Dichotomy] in
private theorem fixed {q : Space d} (hq : q ∈ legal x) :
    ∃ p : Space d, (q.2 = 0 → p.1 = q.1) ∧
      ∀ ⦃w : Hy ℂ⦄, Near (𝓝[≠] z) w →
        Conv (cost x) p (slope (fun t => border x a b n t q) z w) := by
  obtain ⟨f, he, hf⟩ : ∃ f : Signal, (q.2 = 0 → f = 0) ∧
      ∀ ⦃w : Hy ℂ⦄, Near (𝓝[≠] z) w → Conv (x.Y (32 + 1)).cx f
        ((w - z)⁻¹ • (a.send x.P w q.2 - a.send x.P z q.2)) := by
    by_cases e : q.2 = 0
    · refine ⟨0, fun _ => rfl, fun w _ => ?_⟩
      simp only [e, map_zero, sub_self, smul_zero]
      exact Conv.zero Shop.force_valid.cx
    obtain ⟨f, _, hf⟩ := h.armed.send_deriv (32 + 1) h.base.pos h.ne q.2
    exact ⟨f, fun h' => (e h').elim, @hf⟩
  let rowD := deriv (fun t => (border x a b n t q).2) z
  refine ⟨(q.1 - Cx.map x.kick f, rowD), fun e => by dsimp; rw [he e, map_zero, sub_zero], ?_⟩
  intro w hw
  rw [both]
  refine ⟨?_, hw.map (hasDerivAt_iff_tendsto_slope.mp (h.diff_row q).hasDerivAt)⟩
  have cq : Conv (x.X 32).cx q.1 q.1 := Conv.const h.window.valid.cx hq
  apply (cq.sub (kick_conv h.base h.base.limit (hf hw))).congr
  filter_upwards [hw.mem self_mem_nhdsWithin] with i hi
  rw [slope_def_module, Prod.smul_fst, Prod.fst_sub, border_fst, border_fst]
  symm
  rw [sub_sub_sub_comm, res_apply, res_apply, sub_sub_sub_cancel_right, ← sub_smul,
    smul_sub, inv_smul_smul₀ (sub_ne_zero.mpr hi), map_smul, map_sub]

/-- Differentiate against fixed sensor data. If the response needs
no actuator, the top differentiated equation has particularly simple
right hand side. -/
private theorem column {q : Space d} (hq : q ∈ legal x)
    {g} (e : border x a b n z q = (0, g)) :
    ∃ v ∈ legal x, (q.2 = 0 → (border x a b n z v).1 = -q.1) ∧
      HasDerivAt (fun t => D x a b t g) v.2 z := by
  obtain ⟨p, hp, cp⟩ := h.fixed hq
  obtain ⟨v, hv, ev⟩ : ∃ v ∈ legal x, border x a b n z v = -p := by
    obtain ⟨_, hn⟩ := exists_near (𝓝[≠] z)
    exact h.surj _ ((legal x).neg_mem (legal_mem.mpr (cp hn).mem))
  refine ⟨v, hv, fun hz => by rw [ev, Prod.fst_neg, hp hz], ?_⟩
  refine hasDerivAt_iff_tendsto_slope.mpr (tendsto_iff_near.mpr fun w hw => ?_)
  obtain ⟨rb, hc⟩ := h.stable h.base.limit (hw.mono nhdsWithin_le_nhds)
  have cs : Conv (cost x) v ((w - z)⁻¹ • (lift x a b n w g - q)) := by
    refine rb.pull (legal_mem.mp hv)
      (hc.mono fun hi => legal_mem.mp ((legal x).smul_mem _
        ((legal x).sub_mem (hi.solve g).1 hq))) ?_
    rw [ev, ← zero_sub]
    apply ((Conv.zero cost_valid).sub (cp hw)).congr
    filter_upwards [hc] with i hi
    rw [map_smul, map_sub, (hi.solve g).2, slope_def_module, e,
      zero_sub, ← smul_neg, neg_sub]
  apply (both.mp cs).2.congr
  filter_upwards [hc] with i hi
  rw [slope_def_module, hi.D_lift, h.D_border hq e]
  rfl

theorem diff : DifferentiableAt ℂ (D x a b) z := by
  refine diff_end fun g => ?_
  obtain ⟨hm, e⟩ := h.solve g
  obtain ⟨_, _, _, hd⟩ := h.column hm e
  exact hd.differentiableAt

/-- Full kernel at the matrix level and transverse derivative
exclude Jordan vectors for the ordinary return.

Indeed an eigenvector in the image of the ordinary pencil gives a
reading with zero differentiated actuator: the Jordan vector can
repair the top differentiated equation without an actuator, and all
responses already need no actuator. -/
theorem simple (hz : D x a b z = 0)
    (hi : Function.Injective ⇑(deriv (D x a b) z))
    (y : Cx State) (hy : (x.X 32).cx.mem y)
    (e : res x.A z (res x.A z y) = 0) : res x.A z y = 0 := by
  let q : Space d := (res x.A z y, 0)
  have hq : q ∈ legal x := h.window.res_mem hy
  let g := (border x a b n z q).2
  have eq : border x a b n z q = (0, g) := Prod.ext ((shape _).trans e) rfl
  obtain ⟨v, hv, ev, hd⟩ := h.column hq eq
  have hc : v.2 = 0 := by
    have hm : v + (y, 0) ∈ legal x := (legal x).add_mem hv hy
    refine (add_zero _).symm.trans (h.zeroD hm ?_ hz)
    rw [map_add, Prod.fst_add, ev rfl, shape]
    exact neg_add_cancel _
  have hg : g = 0 := hi (by rw [← deriv_end h.diff, hd.deriv, hc, map_zero])
  exact congrArg Prod.fst (h.inject q hq (by rw [eq, hg]; rfl))

end Ready

/-! ## The real semisimple frame -/

/-- Read the shifted homogeneous solution from a state. -/
private def lens (x : Return SymIx) (b : Receiver d) (n : ℕ) (z : ℂ) :
    State →ₗ[ℝ] V d :=
  (z.re ^ n)⁻¹ • (watch x b n).comp (LinearMap.inl ..)

private theorem real_smul {E : Type} [AddCommGroup E] [Module ℝ E]
    {t : ℝ} (hz : (t : ℂ) = z) (v : Cx E) : z • v = t • v := by
  rw [← hz]
  exact IsScalarTower.algebraMap_smul ℂ t v

private theorem snd_apply (hr : (z.re : ℂ) = z) (v : Cx State) (w : ℂ) :
    (border x a b n z (v, 0)).2 w = lens x b n z (v w) := by
  have hs : (((z.re ^ n)⁻¹ : ℝ) : ℂ) = (z ^ n)⁻¹ := by
    rw [Complex.ofReal_inv, Complex.ofReal_pow, hr]
  rw [border_snd, map_zero, real_smul hs, Cx.real_smul_apply, row_apply]
  rfl

private theorem single_past {v : State} (hv : v ∈ x.past) :
    Cx.single v ∈ Cx.subspace x.past :=
  fun w => by rw [Cx.single_apply]; exact x.past.smul_mem _ hv

private theorem eigen_apply (hr : (z.re : ℂ) = z) {v : Cx State}
    (hv : res x.A z v = 0) (w : ℂ) : x.A (v w) = z.re • v w := by
  rw [res_apply, real_smul hr, sub_eq_zero] at hv
  exact DFunLike.congr_fun hv.symm w

private theorem through (h : Ready x r a b n z) (hr : (z.re : ℂ) = z)
    (he : ∀ v ∈ Cx.subspace x.past, res x.A z v = 0) :
    Function.Injective ((lens x b n z).domRestrict x.past) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨v, hv⟩ e
  change lens x b n z v = 0 at e
  have eq : border x a b n z (Cx.single v, 0) = 0 :=
    Prod.ext ((shape _).trans (he _ (single_past hv))) (Cx.ext fun w => by
      rw [snd_apply hr, Cx.single_apply, map_smul, e, smul_zero]; rfl)
  obtain ⟨_, hm⟩ := Green.past_mem h.window.valid hv
  have hq := h.inject (Cx.single v, 0) ⟨_, h.window.valid.cx_single.mpr hm⟩ eq
  have hv0 : Cx.single v = 0 := congrArg Prod.fst hq
  exact Subtype.ext ((Cx.single_re v).symm.trans (congrArg Cx.re hv0))

variable [Return.API] [LabelAPI] [RunAPI]

private theorem realizes (h : Ready x r a b n z) (hr : (z.re : ℂ) = z)
    (gap : x.gap)
    (hR : x.Reads (lens x b n z))
    (act : ∀ t, x.action (lens x b n z) t = z.re • t) (t) :
    b.read (x.mode (lens x b n z) t) = t := by
  have frame := (h.frozen.spectral.atGap gap).frame hR
  let g := Cx.single t
  let u := Cx.map (x.mode (lens x b n z)) g
  have hu : Responds x a z 0 u := by
    constructor
    · intro w s
      have e : x.action (lens x b n z) (g w) = g (w * z) :=
        (act _).trans (DFunLike.congr_fun (real_smul hr g).symm w)
      have := frame.mode_twists (g w) s
      rw [e] at this
      exact this
    · rw [map_zero]
      exact fun _ => (frame.mode_global _).of_le h.base.high
  have u1 : u 1 = x.mode (lens x b n z) t :=
    congrArg _ (Cx.single_re t)
  have hs := snd_apply (x := x) (a := a) (b := b) (n := n) hr (start u) 1
  rw [h.start_eq hu, start_pair hu, u1, frame.mode_pair, frame.read_emb] at hs
  rw [← u1]
  exact hs

variable [RegAPI]

private theorem lens_onto (h : Ready x r a b n z) (hr : (z.re : ℂ) = z)
    (ha : Green.Ancient (x.X 32) (x.X 32) x.A x.rate)
    (hD : D x a b z = 0)
    (t : V d) : ∃ v ∈ x.past, lens x b n z v = t ∧ x.A v = z.re • v := by
  obtain ⟨⟨v, c⟩, hq, e⟩ := h.surj (0, Cx.single t) h.window.valid.cx.zero_mem
  have hc : c = 0 := (h.D_border hq e).symm.trans (by rw [hD]; rfl)
  subst c
  have hv : res x.A z v = 0 := (shape v).symm.trans (congrArg Prod.fst e)
  refine ⟨v 1, ha.eigen h.above hq (sub_eq_zero.mp hv) 1, ?_, eigen_apply hr hv 1⟩
  rw [← snd_apply (a := a) hr, e]
  exact Cx.single_re t

variable [Green.Dichotomy]

theorem Ready.semi (h : Ready x r a b n z)
    (hr : z.im = 0) (hz : Real.exp x.rate < ‖z‖) (hD : D x a b z = 0)
    (alt :
      (Function.Injective ⇑(deriv (D x a b) z) ∧
        ∀ w, Real.exp x.rate ≤ ‖w‖ → w ≠ z → Green.Avoid (x.X 32) x.A w) ∨
      (x.gap ∧ ∃ R : State →ₗ[ℝ] V d, x.Reads R)) :
    x.gap ∧ (∀ v ∈ x.past, x.A v = z.re • v) ∧
      ∃ R : State →ₗ[ℝ] V d, x.Reads R ∧
        (∀ t, x.action R t = z.re • t) ∧ (∀ t, b.read (x.mode R t) = t) := by
  have hr' : (z.re : ℂ) = z := Complex.ext rfl hr.symm
  obtain ⟨_, hs, hc⟩ := h.frozen.spectral.clean le_rfl h.base.high
  have ha := hc.ancient hs
  let R := lens x b n z
  have sur : Function.Surjective (R.domRestrict x.past) := fun t =>
    let ⟨v, hv, e, _⟩ := lens_onto h hr' ha hD t
    ⟨⟨v, hv⟩, e⟩
  obtain ⟨gap, inj⟩ : x.gap ∧ Function.Injective (R.domRestrict x.past) := by
    rcases alt with ⟨hi, hav⟩|⟨gap, R', hR'⟩
    · obtain ⟨gap, he⟩ := scalar h.window.valid ha hz hav (h.simple hD hi)
      exact ⟨gap, through h hr' he⟩
    · have : FiniteDimensional ℝ x.past := ha.fd
      exact ⟨gap, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (LinearEquiv.ofBijective _ hR'.bijective).finrank_eq).mpr sur⟩
  have reads : x.Reads R := by
    refine ⟨?_, Set.mapsTo_univ .., fun v hv w hw e =>
      congrArg Subtype.val (@inj ⟨v, hv⟩ ⟨w, hw⟩ e), fun t _ =>
        let ⟨v, e⟩ := sur t
        ⟨v, v.property, e⟩⟩
    obtain ⟨C, hC, hb⟩ := h.screen.bound h.base
    refine ⟨‖(z.re ^ n)⁻¹‖ * C, mul_nonneg (norm_nonneg _) hC, fun v M hv => ?_⟩
    change ‖(z.re ^ n)⁻¹ • watch x b n (v, 0)‖ ≤ _
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb v M hv) (norm_nonneg _)
  have eig (v) (hv : v ∈ x.past) : x.A v = z.re • v := by
    obtain ⟨w, hw, ew, e⟩ := lens_onto h hr' ha hD (R v)
    exact reads.bij.injOn hw hv ew ▸ e
  have act (t) : x.action R t = z.re • t := by
    change R (x.A (x.emb R t)) = _
    rw [eig _ (reads.emb_mem t), map_smul, reads.read_emb]
  exact ⟨gap, eig, R, reads, act, realizes h hr' gap reads act⟩

/-! ## Assembly -/

private theorem Ready.facts (h : Ready x r a b n z) : RegularFacts x r a b z where
  pbh := h.pbh
  response := h.response
  D_eq := h.D_eq
  unique := h.unique_response
  D_real := h.D_real
  diff := h.diff
  persist := fun {_} hy {_} hw => h.persist hy hw
  avoid := h.avoid
  semi := h.semi

public theorem api : PencilAPI where
  pbh_test := pbh_test
  unbordered := unbordered
  regular h hp hall :=
    let ⟨_, rig⟩ := prep h
    (rig.via_columns hp hall).regular
  facts h hr :=
    let ⟨_, rig⟩ := prep h
    Ready.facts ⟨rig.iff_regular.mpr hr, h.frozen, h.above⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Pole.Pencil.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pencil
