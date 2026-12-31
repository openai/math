module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Picard.PicardAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Descent

/-!
# Running the nonlinear correction

We give the last, bookkeeping step of the Picard iteration.
The contraction estimates themselves are supplied later.

Crucially the same limit on raw fields is used throughout. In each
application we are free to tune the ratio of high to low norms at
will; this both lets us absorb strictly lower errors and yields
restoration as in the C method.

## A Picard argument down a finite tower

For the nonlinear C iteration (V.C and Zb). Keep a top ball and
contract in weaker gauges; prove cube smoothness through this loss
of regularity by a filling argument.

For positive-order cube estimates we have to rule out a large top
mixed difference. Change the last vertex to make that difference
zero. The new cube is controlled in a *better* gauge by the
lower-order induction hypothesis. Thus one can evaluate a Picard
step (spending some regularity) on this cube with good control in
the target gauge. The fixed point residual at the changed vertex
then has the desired estimate, because it vanishes at all the other
vertices. Now apply the contraction in the target gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Picard

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Filter Ultra
open scoped Topology

variable {A Z : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup Z] [Module ℝ Z]
variable {p : Gauge A} {a : A} {n : ℕ} {R : ℝ}

/-- Radius expansion to allow changing one vertex of a cube. -/
def margin (n : ℕ) : ℝ := 1 + 2 ^ n

theorem margin_one (n : ℕ) : 1 ≤ margin n :=
  le_add_of_nonneg_right (by positivity)

theorem margin_mono {i j : ℕ} (h : i ≤ j) : margin i ≤ margin j :=
  add_le_add_right (pow_le_pow_right₀ (by norm_num) h) _

section Implicit

open Finset

variable {q r s : Gauge Z} {b : Box} {w : Cu Z} {c : Z}

private theorem fill_near (hq : q.Valid) (hb : b.dim ≤ n) (hne : b.axes.Nonempty)
    (hw : b.At (q (w - c) R)) :
    b.At (q (cfill b.axes w - c) (margin n * R)) := by
  have hR := hq.nonneg (hw.vertex Subset.rfl)
  have h := hq.box_cdif_of_at hw
  rw [cdif_sub, cdif_const hne, sub_zero] at h
  refine onCube_iff.mpr fun i hi => ?_
  change q (vertex i (cfill b.axes w) - c) _
  rcases eq_or_ne i b.axes with rfl | h'
  · rw [vertex_cfill, sub_right_comm]
    refine hq.mono (hq.sub (hw.vertex Subset.rfl) h) ?_
    simpa only [margin, add_mul, one_mul] using
      mul_le_mul_of_nonneg_right (margin_mono hb) hR
  · rw [← (exceptTop_cfill b.axes w).vertex_eq (Finset.ssubset_iff_subset_ne.mpr ⟨hi, h'⟩)]
    exact hq.mono (hw.vertex hi) (le_mul_of_one_le_left hR (margin_one _))

private theorem fill_box (hq : q.Valid) (hb : b.dim ≤ n) (hr : 0 ≤ R)
    (hw : ∀ i, i ⊂ b.axes → q (b.coeff i w) R) :
    q.box b (cfill b.axes w) (2 ^ n * R) := by
  refine (hq.box b).mono (hq.box_of_coeff fun i hi => ?_) <|
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb) hr
  rcases eq_or_ne i b.axes with rfl | hne
  · rw [Box.coeff, cdif_cfill, smul_zero]
    exact hq.zero_of_nonneg hr
  · have h := Finset.ssubset_iff_subset_ne.mpr ⟨hi, hne⟩
    rw [← b.coeff_congr ((exceptTop_cfill ..).subset h)]
    exact hw i h

variable {f : A × Z → Z} {z : A → Z}

private theorem smooth_of_top (hp : p.Valid) (hq : q.Valid) (ha : p.mem a)
    (h : ∀ M : ℝ, ∃ δ > 0, ∃ C : ℝ, ∀ b : Box, b.dim ≤ n → ∀ y : Cu A,
      b.At (p (y - a) δ) → p.box b y M → q (b.coeff b.axes (z y)) C) :
    p.SmoothNear q n z a := by
  refine ⟨hp, hq, ha, fun M => ?_⟩
  obtain ⟨δ, hd, C, ho⟩ := h M
  refine ⟨δ, hd, C, fun b hb y hy hym face hf =>
    ho (face.box b) ((card_le_card hf.axes).trans hb) (face.pull y)
      (fun _ _ => hf.pull hy) (hp.box_restrict hym hf)⟩

/-- Implicit cube estimate losing one level. `s` is a strong gauge;
`q` is the current and `r` a weaker gauge for difference estimates.
The last hypothesis expresses exact solution, ball invariance and
the linear bound of error by residual inside a larger strong ball.
-/
private theorem improve (hs : s.Valid) (hsr : ∀ {x t}, s x t → r x t)
    (hz : p.SmoothNear q n z a)
    (hcont : q.Tendsto z (p.around a) (z a))
    (hf : (p.prod q).SmoothNear r (n+1) f (a, z a))
    (hsol : ∀ᶠ x in p.around a, f (x, z x) = 0 ∧ s (z x) R ∧
      ∀ v, s v (margin (n+1) * R) → ∀ t, r (f (x, v)) t → r (z x - v) (2 * t)) :
    p.SmoothNear r (n+1) z a := by
  have hp := hz.src
  have hq := hz.tgt
  have hr := hf.tgt
  refine smooth_of_top hp hr hz.mem fun M => ?_
  obtain ⟨δ, hd, U, hz'⟩ := hz.boxes M
  let K := max M (2 ^ (n+1) * max U 0)
  obtain ⟨η, he, V, hf'⟩ := hf.boxes K
  have hm := lt_of_lt_of_le zero_lt_one (margin_one (n+1))
  obtain ⟨ρ, hρ, ha⟩ := hp.around_iff.mp <|
    ((hp.around_ball hd).and ((hp.around_ball he).and
      (hcont _ (div_pos he hm)))).and hsol
  refine ⟨ρ, hρ, max R (2 * V), fun b hb y hy hym => ?_⟩
  rcases b.axes.eq_empty_or_nonempty with e | hne
  · rw [e, Box.coeff_empty]
    exact hr.mono (hsr (ha _ (hy.vertex (empty_subset _))).2.2.1) (le_max_left ..)
  -- A filled cube: change the last output vertex.
  let w : Cu Z := cfill b.axes (z y)
  have hw : q.box b w K := by
    refine (hq.box b).mono (fill_box hq hb (le_max_right U 0) ?_) (le_max_right ..)
    intro i hi
    refine hq.mono ?_ (le_max_left ..)
    have hn : (b.withAxes i).dim ≤ n :=
      Nat.lt_succ_iff.mp (lt_of_lt_of_le (card_lt_card hi) hb)
    exact Gauge.box_coeff (b := b.withAxes i) (hz' (b.withAxes i) hn y
      (fun _ hj => (ha _ (hy (hj.trans hi.1))).1.1) (hp.box_subset hym hi.1))
      Finset.Subset.rfl
  have hn : b.At (q (w - z a) η) := by
    have heq := mul_div_cancel₀ η hm.ne'
    rw [← heq]
    exact fill_near hq hb hne fun _ hi => (ha _ (hy hi)).1.2.2
  have hwS : b.At (s w (margin (n+1) * R)) := by
    have h₀ : b.At (s (z y - 0) R) := by
      simp only [sub_zero]; exact fun _ hi => (ha _ (hy hi)).2.2.1
    simpa only [sub_zero] using fill_near hs hb hne h₀
  -- Evaluate the residual, then use stability at the last vertex.
  have hres := hf' b hb (y, w) (fun _ hi => ⟨(ha _ (hy hi)).1.2.1, hn hi⟩)
    (Gauge.box_prod_iff.mpr ⟨(hp.box b).mono hym (le_max_left ..), hw⟩)
  have htop := hr.box_cdif hres Finset.Subset.rfl
  have hid : cdif b.axes (f (y, w)) =
      f (vertex b.axes y, vertex b.axes w) :=
    (exceptTop_cfill b.axes (z y)).cdif_residual
      (f := fun v => f (y, v)) (fun _ hi => (ha _ (hy hi)).2.1)
  rw [hid] at htop
  have hbd := (ha _ (hy.vertex Subset.rfl)).2.2.2
    _ (hwS.vertex Subset.rfl) _ htop
  refine hr.mono (hr.coeff_iff.mpr ?_) (le_max_right ..)
  change r (vertex b.axes (z y) - vertex b.axes (cfill b.axes (z y))) _ at hbd
  rw [vertex_cfill, sub_sub_cancel, ← mul_assoc] at hbd
  exact hbd

end Implicit

/-! ## Picard tower -/

/-- One parameter. `g 0` is the strongest gauge. Contract in all the
other gauges up to `g (d+1)`. -/
structure Stage (g : ℕ → Gauge Z) (d : ℕ) (R : ℝ) (P : Z → Z) : Prop where
  preserve (x : Z) : g 0 x R → g 0 (P x) R
  contract (i : ℕ) : i ≤ d →
    ∀ x y : Z, g 0 x (margin d * R) → g 0 y (margin d * R) →
    ∀ t : ℝ, g (i+1) (x - y) t → g (i+1) (P x - P y) (t / 2)

variable [TopologicalSpace Z]

/-- Always take the same solution, independent of which gauges or
radii are used to justify convergence. -/
def limit (P : Z → Z) : Z :=
  limUnder atTop (fun i : ℕ => P^[i] 0)

omit [Module ℝ Z] in
theorem limit_zero [T2Space Z] {P : Z → Z} (h : P 0 = 0) : limit P = 0 := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr (fun i => ?_))
  exact (Function.iterate_fixed h i).symm

variable [Dilate Z]

structure Tower (g : ℕ → Gauge Z) (d : ℕ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  solid (i : ℕ) : i ≤ d+1 → Solid (g i)
  gate (i j : ℕ) : i ≤ j → j ≤ d+1 → Gate (g i) (g j)

variable [T2Space Z] {g : ℕ → Gauge Z} {d : ℕ} {P : Z → Z}

namespace Stage

variable (h : Stage g d R P) (t : Tower g d R)
include h t

theorem converges :
    Tendsto (fun i : ℕ => P^[i] 0) atTop (𝓝 (limit P)) ∧
      g 0 (limit P) R ∧ P (limit P) = limit P := by
  let S := {z | g 0 z R}
  have sw := t.solid 1 (by omega)
  have gate := t.gate 0 1 (Nat.zero_le _) (by omega)
  have big : R ≤ margin d * R := le_mul_of_one_le_left t.nonneg (margin_one _)
  have cage : (g 1).Cage S :=
    Gauge.cage_of_closed sw.valid sw.separated sw.complete
      (gate.src.zero_of_nonneg t.nonneg) (fun _ hx => ⟨_, gate.ball hx⟩)
      (fun _ _ hu ht => gate.closed ht (.of_forall hu))
  have desc : (g 1).Descent S P :=
    ⟨cage, fun x hx => h.preserve x hx,
      fun x y r hx hy => h.contract 0 (Nat.zero_le _) x y
        (gate.src.mono hx big) (gate.src.mono hy big) r⟩
  obtain ⟨z, hz, he, hz'⟩ := desc.reach
  have lim := sw.tendsto hz'
  have hi : limit P = z := lim.limUnder_eq
  rw [hi]
  exact ⟨lim, hz, he⟩

theorem bound : g 0 (limit P) R :=
  (h.converges t).2.1

theorem fixed : P (limit P) = limit P :=
  (h.converges t).2.2

theorem gap {i : ℕ} (hi : i ≤ d) {x : Z} (hx : g 0 x (margin d * R))
    {r : ℝ} (hr : g (i+1) (P x - x) r) :
    g (i+1) (limit P - x) (2 * r) := by
  have hg := t.gate 0 (i+1) (Nat.zero_le _) (Nat.succ_le_succ hi)
  let u := limit P
  have hu : g 0 u (margin d * R) :=
    hg.src.mono (h.bound t) (le_mul_of_one_le_left t.nonneg (margin_one _))
  have hb := hg.tgt.self ⟨_, hg.ball (hg.src.sub hu hx)⟩
  have add := hg.tgt.add (h.contract i hi _ _ hu hx _ hb) hr
  have : P u = u := h.fixed t
  rw [sub_add_sub_cancel, this] at add
  exact hg.tgt.mono hb (by linarith only [hg.tgt.norm_le add])

theorem shift {Q : Z → Z} (j : ℤ)
    (hc : ∀ x, g 0 x R → Q (scroll j x) = scroll j (P x)) :
    limit Q = scroll j (limit P) := by
  have hv := t.solid 0 (Nat.zero_le _)
  have ball (i : ℕ) : g 0 (P^[i] 0) R := by
    induction i with
    | zero => exact hv.valid.zero_of_nonneg t.nonneg
    | succ i hi => rw [Function.iterate_succ_apply']; exact h.preserve _ hi
  have lim := (hv.continuous_scroll j).continuousAt.tendsto.comp (h.converges t).1
  refine Tendsto.limUnder_eq (lim.congr fun i => ?_)
  change scroll j (P^[i] 0) = Q^[i] 0
  induction i with
  | zero => exact map_zero _
  | succ i hi =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hc _ (ball i), hi]

end Stage

namespace Tower

/-- The solution is cube-smooth in the weakest gauge, if the Picard
step is cube-smooth between successive gauges, near the solution. -/
theorem smooth (t : Tower g d R) (hd : 1 ≤ d) {F : A × Z → Z}
    (hs : ∀ᶠ x in p.around a, Stage g d R (fun v => F (x, v)))
    (hf : ∀ i, i ≤ d → (p.prod (g i)).SmoothNear (g (i+1)) d F
      (a, limit (fun v => F (a, v))))
    (hp : p.Valid) :
    p.SmoothNear (g (d+1)) d (fun x => limit (fun v => F (x, v))) a := by
  let z := fun x => limit (fun v => F (x, v))
  have hz : g 0 (z a) R := (hp.around_self hs).bound t
  have h0 := (t.solid 0 (Nat.zero_le _)).valid
  have big : R ≤ margin d * R := le_mul_of_one_le_left t.nonneg (margin_one _)
  have ha : p.mem a := by
    obtain ⟨_, h⟩ := (hf 0 (Nat.zero_le _)).mem
    exact ⟨_, h.1⟩
  -- Continuity by stability (compare steps at a fixed state).
  have hlim : (g 1).Tendsto z (p.around a) (z a) := by
    have hh : (p.prod (g 0)).Tendsto (fun x => (x, z a)) (p.around a) (a, z a) :=
      fun _ he => (hp.around_ball he).mono fun _ h =>
        ⟨h, show g 0 (z a - z a) _ by rw [sub_self]; exact h0.zero_of_nonneg he.le⟩
    have hval := (hf 0 (Nat.zero_le _)).tendsto hd hh
    rw [show F (a, z a) = z a from (hp.around_self hs).fixed t] at hval
    intro ε hε
    filter_upwards [hs, hval _ (half_pos hε)] with x hs' hx
    exact mul_div_cancel₀ ε (by norm_num : (2 : ℝ) ≠ 0) ▸
      hs'.gap t (Nat.zero_le d) (h0.mono hz big) hx
  -- Each order costs one more level.
  suffices hz : ∀ n, n ≤ d → p.SmoothNear (g (n+1)) n z a from hz d le_rfl
  intro n hn
  induction n with
  | zero =>
    have gate := t.gate 0 1 (Nat.zero_le _) (by omega)
    refine smooth_of_top hp gate.tgt ha fun _ => ?_
    obtain ⟨δ, hδ, hh⟩ := hp.around_iff.mp hs
    refine ⟨δ, hδ, R, fun b hb y hy _ => ?_⟩
    rw [show b.axes = ∅ from Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hb), Box.coeff_empty]
    exact gate.ball ((hh _ (hy.vertex (Finset.empty_subset _))).bound t)
  | succ n ih =>
    have hg := t.gate (n+1) (n+2) (by omega) (by omega)
    let defect := fun x => F x - x.2
    have hsmooth : (p.prod (g (n+1))).SmoothNear (g (n+2)) (n+1) defect (a, z a) := by
      have h := (hf (n+1) hn).of_le hn
      exact h.sub (((Gauge.SmoothNear.id h.src h.mem).snd hg.src).change_tgt hg.tgt hg.drop.op)
    refine improve (R := R) h0 (t.gate 0 (n+2) (by omega) (by omega)).ball
      (ih (by omega))
      ((t.gate 1 (n+1) (by omega) (by omega)).drop.tendsto hlim) hsmooth ?_
    filter_upwards [hs] with x hs'
    exact ⟨sub_eq_zero.mpr (hs'.fixed t), hs'.bound t, fun v hv _ he =>
      hs'.gap t hn
        (h0.mono hv (mul_le_mul_of_nonneg_right (margin_mono hn) t.nonneg))
        he⟩

end Tower

end

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Ultra Set Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut

/-! ## Choosing the weight and radius -/

/-- We can run the iteration with top-level factor `δ` in radius
`R`. For gas we also ask that the `R`-ball be tiny at top level.
-/
structure Funded (c : Mode) (p k D : ℕ) (K : Set Data) (s : ℕ)
    (d : Hy Data) (w : Hy Force) (δ R : Hy ℝ) : Prop
    extends Ticket c p k D K s d w where
  pos : Ev (0 < δ)
  small : δ ≺ 1
  posR : Ev (0 < R)
  smallR : R ≺ 1
  data_high : δ • d ≺₀g[dataC c (3000 + s)] 1
  low : w ≺₀g[forceH c deck] R
  high : δ • w ≺₀g[forceH c s] R
  gas : c.gas = true → R ≺ δ

variable {c : Mode} {p k D s : ℕ} {K : Set Data}
attribute [local irreducible] Gauge.box

section

variable [SpaceHAPI] {d : Hy Data} {w : Hy Force} {δ R : Hy ℝ}

omit [SpaceHAPI] in
private theorem buffer {x : Hy ℝ} (h : x ≺₀[Budget.base] 1) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ r ≺ 1 ∧ x ≺₀[Budget.base] r := by
  obtain ⟨u, hu, hp⟩ := Budget.base.exists_eps
  exact ⟨Real.sqrt (|x| + u), by ugrow [hp], by ugrow [h, hu], by ugrow [h, hp]⟩

omit [SpaceHAPI] in
private theorem tiny_factor (x y : Hy ℝ) (hp : Ev (0 < R)) (h : R ≺ 1) :
    ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≺ 1 ∧
      |δ| * x ≺₀[Budget.base] 1 ∧ |δ| * y ≺₀[Budget.base] R :=
  ⟨R ^ 2 / (1 + |x| + |y|), by ugrow [hp], by ugrow [h], by ugrow [h], by ugrow [h]⟩

theorem Ticket.fund (t : Ticket c p k D K s d w) :
    ∃ δ R : Hy ℝ, Funded c p k D K s d w δ R ∧
      (d ≲g[dataC c (3000+s)] 1 → w ≺₀g[forceH c s] 1 → R ≺ δ) := by
  have Dv : (dataC c (3000+s)).Valid := dataC_solid.valid
  have gate := forceH_gate (c := c) (base_five base_deck) (Nat.cast_le.mpr t.level.deck_le)
  by_cases h : d ≲g[dataC c (3000+s)] 1 ∧ w ≺₀g[forceH c s] 1
  · -- Bounded data and tiny residual even at high level.
    -- We can choose the weight larger than the radius.
    obtain ⟨hd, r, hwr, hr⟩ := h
    obtain ⟨R, hp, hR, hr'⟩ := buffer hr
    obtain ⟨δ, hδ, d1, hR'⟩ := buffer (Budget.strict_base.mpr hR).little
    have hw : w ≺₀g[forceH c s] R := ⟨_, hwr, hr'⟩
    have cmp : R ≺ δ := by ugrow [hR', hδ]
    have hd' := Dv.evValid.smul_left (Budget.strict_base.mpr d1).little hd
    have hw' := gate.src.evValid.smul (Budget.strict_base.mpr d1).bound hw
    simp only [one_mul] at hd' hw'
    exact ⟨δ, R, ⟨t, hδ, d1, hp, hR, hd', gate.drop.gbound hw, hw', fun _ => cmp⟩,
      fun _ _ => cmp⟩
  · -- High norms can be arbitrarily large. Make the weight as small
    -- as needed. This case does not occur in gas mode.
    obtain ⟨r, hwr, hr⟩ := t.tiny
    obtain ⟨R, hp, hR, hr'⟩ := buffer hr
    obtain ⟨u, hu⟩ := ev_exists.mp t.mem_data
    obtain ⟨v, hv⟩ := ev_exists.mp t.mem_force
    obtain ⟨δ, hδ, d1, du, dv⟩ := tiny_factor u v hp hR
    refine ⟨δ, R, ⟨t, hδ, d1, hp, hR, ⟨_, hu.mono (fun h => Dv.smul δ h), du⟩, ⟨_, hwr, hr'⟩,
      ⟨_, hv.mono (fun h => gate.src.smul δ h), dv⟩, fun hg => ?_⟩,
      fun hd hw => (h ⟨hd, hw⟩).elim⟩
    exact (h ⟨t.data_bound_gas hg, t.tiny_gas hg⟩).elim

attribute [local irreducible] GBound

theorem Funded.perturb (h : Funded c p k D K s d w δ R)
    {x : Hy (Data × Force)} (hx : x - (d, w) ≺₀g[domG c s] R) :
    Funded c p k D K s x.1 x.2 δ R := by
  have hr := (Budget.strict_base.mpr h.smallR).bound
  have hδ := (Budget.strict_base.mpr h.small).bound
  have tx := h.toTicket.perturb (hx.trans hr)
  have Dv : (dataC c (3000+s)).Valid := dataC_solid.valid
  have gate := forceH_gate (c := c) (base_five base_deck) (Nat.cast_le.mpr tx.level.deck_le)
  have hw : x.1 - d ≺₀g[dataC c (3000+s)] R ∧ x.2 - w ≺₀g[forceH c s] R :=
    (Dv.evValid.prod_iff gate.src.evValid).mp hx
  refine ⟨tx, h.pos, h.small, h.posR, h.smallR, ?_, ?_, ?_, h.gas⟩
  · have hd := Dv.evValid.smul hδ (hw.1.trans hr)
    simp only [one_mul, smul_sub] at hd
    simpa only [sub_add_cancel] using Dv.evValid.add hd h.data_high
  · simpa only [sub_add_cancel] using gate.tgt.evValid.add (gate.drop.gbound hw.2) h.low
  · have hv := gate.src.evValid.smul hδ hw.2
    simp only [one_mul, smul_sub] at hv
    simpa only [sub_add_cancel] using gate.src.evValid.add hv h.high

/-- Consequences of being funded hold locally. -/
theorem Funded.around (h : Funded c p k D K s d w δ R) {P : Hy (Data × Force → Prop)}
    (hp : ∀ x : Hy (Data × Force), x - (d, w) ≺₀g[domG c s] R → Ev (P x)) :
    Ev (∀ᶠ x in (domG c s).around (d, w), P x) := by
  have small : R * R ≺₀[Budget.base] R := by ugrow [h.smallR]
  have h' : Ev (∀ x, domG c s (x - (d, w)) (R * R) → P x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      hp x ((GBound.of_ball hx).trans_rel small)
  exact filter_all _ =>
    (domG_valid h.level.base).around_iff.mpr ⟨_, mul_pos ¡(h.posR) ¡(h.posR), ¡h'⟩

end

attribute [local irreducible] GBound

/-! ## The tower of gauges -/

def stride (D : ℕ) := 10000 * (1+D)
def upper (D s i : ℕ) := s - stride D * i
def lower : ℕ → ℕ
  | 0 => deck
  | _+1 => baseLevel

variable {i j : ℕ}

theorem upper_zero : upper D s 0 = s := by simp [upper]

theorem upper_mono (h : i ≤ j) : upper D s j ≤ upper D s i :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h) _

theorem upper_le : upper D s i ≤ s := Nat.sub_le ..

theorem stride_final : stride D * (D+1) = cost D := by
  rw [cost_eq, pow_two, ← mul_assoc, stride, Nat.add_comm 1 D]

theorem upper_final : upper D s (D+1) = s - cost D := by rw [upper, stride_final]

theorem Level.base_upper (l : Level c k D s) (h : i ≤ D+1) : baseLevel ≤ upper D s i :=
  le_trans (by rw [upper_final]; exact l.base_out) (upper_mono h)

theorem Level.step (l : Level c k D s) (h : i ≤ D) :
    stride D + upper D s (i+1) = upper D s i := by
  have le : stride D * (i+1) ≤ s := calc
    _ ≤ stride D * (D+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ h)
    _ ≤ s := by rw [stride_final]; exact (Nat.le_add_left ..).trans l.low
  unfold upper
  rw [Nat.mul_succ] at *
  omega

theorem lower_base : baseLevel ≤ lower i := by
  cases i with
  | zero => exact base_deck
  | succ _ => exact le_rfl

theorem lower_mono (h : i ≤ j) : lower j ≤ lower i := by
  cases j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact le_rfl
  | succ _ => exact lower_base

theorem Level.range (l : Level c k D s) (h : i ≤ D+1) : lower i ≤ upper D s i := by
  cases i with
  | zero => rw [upper_zero]; exact l.deck_le
  | succ _ => exact l.base_upper h

abbrev State := Ctrl × Force
abbrev Input := Data × Force

/-- Unweighted product gauge. -/
def plain (c : Mode) (k t : ℕ) : Gauge State :=
  (stateH c k t).prod (forceH c t)

abbrev XG (c : Mode) (k a u : ℕ) (δ : ℝ) :=
  mixG δ (stateH c k a) (stateH c k u)

abbrev YG (c : Mode) (a u : ℕ) (δ : ℝ) :=
  mixG δ (forceH c (a : ℝ)) (forceH c (u : ℝ))

/-- Weighting both the high norm (by `δ`) and the residual component
(by an additional factor, `M ≥ 1`). -/
def mixed (c : Mode) (k a u : ℕ) (δ M : ℝ) : Gauge State :=
  (XG c k a u δ).prod (mixG M (YG c a u δ) (YG c a u δ))

/-- Tower: the strong gauge at 0, and weaker gauges for contracting and
proving smoothness. -/
def floors (c : Mode) (k D s : ℕ) (δ M : ℝ) (i : ℕ) : Gauge State :=
  mixed c k (lower i) (upper D s i) δ M

theorem floors_zero {δ M} : floors c k D s δ M 0 = mixed c k deck s δ M := by
  rw [floors, upper_zero]; rfl

theorem floors_next {δ M} :
    floors c k D s δ M (i+1) = mixed c k baseLevel (upper D s (i+1)) δ M := rfl

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {q r : Gauge E}

private theorem gate_mix_drop (h : Gate q r) {δ : ℝ} (hp : 0 < δ) :
    Drop q (mixG δ r q) ∧ Drop (mixG δ r q) q := by
  refine ⟨⟨h.src, mixG_valid h.tgt h.src, max 1 δ, lt_max_of_lt_left one_pos, ?_⟩,
    mixG_valid h.tgt h.src, h.src, δ⁻¹, inv_pos.mpr hp, ?_⟩
  · intro x t hx
    have ht := h.src.nonneg hx
    exact ⟨h.tgt.mono (h.ball hx) (le_mul_of_one_le_left ht (le_max_left ..)),
      h.src.mono (h.src.smul _ hx) (by
        rw [abs_of_pos hp]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) ht)⟩
  · intro x t hx
    rw [← div_eq_inv_mul]
    exact ((mixG_ball_div h.src hp).mp hx).2

end

variable [SpaceHAPI]

theorem x_gate (h : baseLevel ≤ i) (h' : i ≤ j) : Gate (stateH c k j) (stateH c k i) :=
  ctrlH_gate (base_four h) (Nat.cast_le.mpr h')

theorem y_gate (h : baseLevel ≤ i) (h' : i ≤ j) : Gate (forceH c j) (forceH c i) :=
  forceH_gate (base_five h) (Nat.cast_le.mpr h')

section

variable {a u a' u' : ℕ} {δ M : ℝ}

theorem x_solid (h : baseLevel ≤ a) (h' : a ≤ u) : Solid (XG c k a u δ) :=
  (ctrlH_solid (base_four h)).mixG (ctrlH_solid (base_four (h.trans h'))) _

theorem y_solid (h : baseLevel ≤ a) (h' : a ≤ u) : Solid (YG c a u δ) :=
  (forceH_solid (base_five h)).mixG (forceH_solid (base_five (h.trans h'))) _

theorem mixed_solid (h : baseLevel ≤ a) (h' : a ≤ u) : Solid (mixed c k a u δ M) :=
  (x_solid h h').prod ((y_solid h h').mixG (y_solid h h') _)

theorem mixed_gate (h : baseLevel ≤ a) (h' : a ≤ u) (ha : a ≤ a') (hu : u ≤ u') :
    Gate (mixed c k a' u' δ M) (mixed c k a u δ M) :=
  let hy : Gate (YG c a' u' δ) (YG c a u δ) :=
    (y_gate h ha).mixG (y_gate (h.trans h') hu) _
  ((x_gate h ha).mixG (x_gate (h.trans h') hu) _).prod (hy.mixG hy _)

theorem mixed_ball (h : baseLevel ≤ a) (h' : a ≤ u) (hm : 1 ≤ M) {z : State} {r : ℝ} :
    mixed c k a u δ M z r ↔ XG c k a u δ z.1 r ∧ YG c a u δ z.2 (r / M) := by
  have y : (YG c a u δ).Valid := (y_solid h h').valid
  change XG c k a u δ z.1 r ∧ mixG M (YG c a u δ) (YG c a u δ) z.2 r ↔ _
  refine and_congr_right fun hx => ?_
  rw [mixG_ball_div y (one_pos.trans_le hm)]
  exact and_iff_right_of_imp fun hy => y.mono hy
    (div_le_self ((x_solid h h').valid.nonneg hx) hm)

namespace Level

theorem floor_drop (l : Level c k D s) (hi : i ≤ D+1) (hd : 0 < δ) (hm : 0 < M) :
    Drop (plain c k (upper D s i)) (floors c k D s δ M i) ∧
      Drop (floors c k D s δ M i) (plain c k (upper D s i)) :=
  let hx := gate_mix_drop (x_gate (c := c) (k := k) lower_base (l.range hi)) hd
  let hy := gate_mix_drop (y_gate (c := c) lower_base (l.range hi)) hd
  let hy' := gate_mix_drop (.refl hy.1.tgt) hm
  ⟨hx.1.prod (hy.1.trans hy'.1), hx.2.prod (hy'.2.trans hy.2)⟩

theorem tower (l : Level c k D s) {R : ℝ} (hr : 0 ≤ R) :
    Tower (floors c k D s δ M) D R where
  nonneg := hr
  solid _ hi := mixed_solid lower_base (l.range hi)
  gate _ _ h hj := mixed_gate lower_base (l.range hj) (lower_mono h) (upper_mono h)

end Level
end

/-! ## Local estimates required for each step, and their use -/

abbrev Step := Input × State → State

structure Ready (c : Mode) (p k D s : ℕ) (d : Hy Data) (w : Hy Force) (δ R : Hy ℝ)
    (M : ℝ) (F : Step) : Prop where
  zero : Ev (w = 0 → F ((d, w), 0) = 0)

  shift (z : Hy State) (hz : Ev (mixed c k deck s δ M z R)) :
    Ev (∀ j : ℤ, F (scroll (j * p) ((d, w), z)) = scroll (j * p) (F ((d, w), z)))

  preserve (z : Hy State) (hz : Ev (mixed c k deck s δ M z R)) :
    Ev (mixed c k deck s δ M (F ((d, w), z)) R)

  contract (i : ℕ) (hi : i ≤ D) (x y : Hy State) (t : Hy ℝ)
      (hx : Ev (mixed c k deck s δ M x (margin D * R)))
      (hy : Ev (mixed c k deck s δ M y (margin D * R)))
      (ht : Ev (floors c k D s δ M (i+1) (x - y) t)) :
    Ev (floors c k D s δ M (i+1) (F ((d, w), x) - F ((d, w), y)) (t / 2))

  smooth (z : Hy State) (hz : Ev (mixed c k deck s δ M z R)) (i : ℕ) (hi : i ≤ D) :
    Ev (((domG c s).prod (plain c k (upper D s i))).SmoothNear
      (plain c k (upper D s (i+1))) D F ((d, w), z))

/-- A map suitable for the Picard step. -/
structure Machine (c : Mode) (p k D : ℕ) (K : Set Data)
    (L : Ctrl →ₗ[ℝ] Ctrl) (F : Step) : Prop where
  solves (d : Data) (w : Force) (z : State) (hz : F ((d, w), z) = z) :
    modOp d (L z.1).1.1 z.1 + remainder d (L z.1) + w = 0
  ready {s : ℕ} {d : Hy Data} {w : Hy Force} {δ R : Hy ℝ}
      (h : Funded c p k D K s d w δ R) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : Hy Input, x - (d, w) ≺₀g[domG c s] R →
      Ready c p k D s x.1 x.2 δ R M F

variable {F : Step} {L : Ctrl →ₗ[ℝ] Ctrl} {M : ℝ}
  {d : Hy Data} {w : Hy Force} {δ R : Hy ℝ}

omit [SpaceHAPI] in
theorem Ready.stage (r : Ready c p k D s d w δ R M F) :
    Ev (Stage (floors c k D s δ M) D R (fun z => F ((d, w), z))) := by
  have h1 : Ev (∀ z, mixed c k deck s δ M z R →
      mixed c k deck s δ M (F ((d, w), z)) R) :=
    ev_forall.mpr fun z => ev_imp.mpr (r.preserve z)
  have h2 : Ev (∀ i ∈ Set.Iic D, ∀ x y,
      mixed c k deck s δ M x (margin D * R) → mixed c k deck s δ M y (margin D * R) →
      ∀ t, floors c k D s δ M (i+1) (x - y) t →
        floors c k D s δ M (i+1) (F ((d, w), x) - F ((d, w), y)) (t / 2)) :=
    (Set.finite_Iic D).eventually_all.mpr fun i hi =>
      ev_forall.mpr fun x => ev_forall.mpr fun y => ev_imp.mpr fun hx => ev_imp.mpr fun hy =>
        ev_forall.mpr fun t => ev_imp.mpr (r.contract i hi x y t hx hy)
  filter_upwards [h1, h2] with j h1 h2
  constructor
  · rw [floors_zero]
    exact h1
  · intro i hi
    rw [floors_zero]
    exact h2 i hi

theorem Ready.smooth_mixed (r : Ready c p k D s d w δ R M F)
    (l : Level c k D s) (hm : 0 < M) (hd : Ev (0 < δ))
    {z : Hy State} (hz : Ev (mixed c k deck s δ M z R)) :
    Ev (∀ i, i ≤ D →
      ((domG c s).prod (floors c k D s δ M i)).SmoothNear
        (floors c k D s δ M (i+1)) D F ((d, w), z)) := by
  refine (Set.finite_Iic D).eventually_all.mpr ?_
  intro i hi
  change i ≤ D at hi
  filter_upwards [r.smooth z hz i hi, hd] with j hx hd
  obtain ⟨g1, g2⟩ := l.floor_drop (show i ≤ D+1 by omega) hd hm
  have g3 := (l.floor_drop (Nat.succ_le_succ hi) hd hm).1
  have gv := Drop.refl (domG_valid (c := c) l.base)
  exact (hx.change_tgt g3.tgt g3.op).change_src (gv.prod g2).src
    ((gv.prod g1).mem hx.mem) (gv.prod g2).op

/-- A working Picard step suffices for the API. -/
theorem Machine.reply (h : Machine c p k D K L F) (hd : 1 ≤ D) :
    ∃ B, Reply c p k D K L B := by
  let P := fun x z => F (x, z)
  let Z := fun x => limit (P x)
  refine ⟨fun x => (Z x).1, ?_⟩
  intro s d w ticket
  obtain ⟨δ, R, t, ratio⟩ := ticket.fund
  let z : Hy State := Z (d, w)
  have l := t.level
  obtain ⟨M, hm, localReady⟩ := h.ready t
  have r := localReady (d, w) (by
    simp only [sub_self]; exact (domG_valid l.base).evValid.zero)
  have hm := one_pos.trans_le hm
  have stage := r.stage
  have tower : Ev (Tower (floors c k D s δ M) D R) :=
    t.posR.mono fun hr => l.tower hr.le
  have hz : Ev (mixed c k deck s δ M z R) := by
    filter_upwards [stage, tower] with j stage tower
    rw [← floors_zero (D := D)]
    exact stage.bound tower
  have high : Ev (stateH c k s z.1 (R/δ)) := by
    filter_upwards [hz, t.pos] with j hz hp
    exact ((mixG_ball_div (ctrlH_solid (base_four l.base)).valid hp).mp hz.1).2
  constructor
  swap
  · exact filter_all _ => h.solves d w z ((¡stage).fixed ¡tower)
  constructor
  · exact high.mono fun h => ⟨_, h⟩
  · exact (GBound.of_ball (hz.mono (fun hz => hz.1.1))).trans_rel
      (Budget.strict_base.mpr t.smallR).little
  · intro h1 h2
    exact (GBound.of_ball high).trans_rel (by ugrow [ratio h1 h2])
  · exact r.zero.mono fun hz e => congrArg Prod.fst (limit_zero (P := P (d, w)) (hz e))
  · have sh : Ev (∀ v, mixed c k deck s δ M v R → ∀ j : ℤ,
        F (scroll (j * p) ((d, w), v)) = scroll (j * p) (F ((d, w), v))) :=
      ev_forall.mpr fun v => ev_imp.mpr (r.shift v)
    filter_upwards [sh, stage, tower] with n hh stage tower j
    refine congrArg Prod.fst
      (stage.shift (Q := P (scroll (j * p) (d, w))) tower (j * p) ?_)
    rw [floors_zero]
    exact fun v hv => hh v hv j
  · have hs : Ev (∀ᶠ x in (domG c s).around (d, w), Stage (floors c k D s δ M) D R (P x)) :=
      t.around fun x tx => (localReady x tx).stage
    filter_upwards [hs, tower, r.smooth_mixed l hm t.pos hz, t.pos] with n hs tower hf hp
    have sm := tower.smooth (F := F) hd hs hf (domG_valid l.base)
    have g := (l.floor_drop le_rfl hp hm).2
    rw [upper_final] at g
    exact (sm.change_tgt g.tgt g.op).fst (ctrlH_solid (base_four l.base_out)).valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Picard
