module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Scri.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cross.AdiaCross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Problem

/-!
# Cap interior in double-null coordinates

Completes the cap-interior step, using the solution of the affine extension problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Scri

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open Set Filter Real
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-!
# Labels in the cap interior

Double null coordinates for all v before Scri. The u-labels launch from
the cut or from the center. For rays from the center we use the explicit
flat solution up to a handoff to ordinary finite-time flow. Near u=0,
the two labelings of rays agree by the formula in the Minkowski core.
-/

/-! ## Flow from a transverse curve -/

/-- An evolved family, based simply on seed points. -/
structure Family where
  n : ℕ
  U : Set (ℝ × ℝ)
  q : ℝ × ℝ → ℝ
  seed : ℝ → ℝ × ℝ
  hn : (n : ℕ∞ω) ≠ 0
  good : (ode U q).Good
  cd : ∀ t ∈ (ode U q).flowSet, ContDiffAt ℝ n (ode U q).flowMap t

namespace Family

variable (f : Family) {u s t : ℝ}

abbrev K := ode f.U f.q

def Live (u s : ℝ) := f.K.Lives (f.seed u).1 (f.seed u).2 s

def Y (z : ℝ × ℝ) := f.K.flow (f.seed z.1).1 (f.seed z.1).2 z.2

lemma seed_eq (u) : f.Y (u, (f.seed u).1) = (f.seed u).2 := f.K.flow_self ..

lemma derivAt (h : f.Live u s) :
    HasDerivAt (fun t => f.Y (u, t)) (f.q (s, f.Y (u, s))) s := f.good.hasDerivAt h

lemma mem (h : f.Live u s) : (s, f.Y (u, s)) ∈ f.U := f.good.finish h

lemma segment (h : f.Live u s) (h' : f.Live u t) : f.K.Lives s (f.Y (u, s)) t :=
  (f.good.lives_flow h).mpr h'

lemma go (h : f.Live u s) (l : f.K.Lives s (f.Y (u, s)) t) :
    f.Live u t ∧ f.Y (u, t) = f.K.flow s (f.Y (u, s)) t :=
  have h' := (f.good.lives_flow h).mp l
  ⟨h', (f.good.flow_flow h h').symm⟩

/-- The family near this label contains a regular negatively transverse
base curve. -/
def Transverse (u : ℝ) :=
  ∃ a b : ℝ → ℝ, ContDiffAt ℝ f.n a u ∧ ContDiffAt ℝ f.n b u ∧
    deriv b u < f.q (a u, b u) * deriv a u ∧
    ∀ᶠ v in 𝓝 u, f.Live v (a v) ∧ f.Y (v, a v) = b v

lemma local_Y (h : f.Transverse u) (l : f.Live u s) :
    ContDiffAt ℝ f.n f.Y (u, s) ∧ ∀ᶠ z in 𝓝 (u, s), f.Live z.1 z.2 := by
  obtain ⟨a, b, ca, cb, _, h⟩ := h
  let start (z : ℝ × ℝ) := (a z.1, b z.1, z.2)
  have c : ContDiffAt ℝ f.n start (u, s) :=
    (ca.comp _ contDiffAt_fst).prodMk ((cb.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have m : start (u, s) ∈ f.K.flowSet := by
    change f.K.Lives (a u) (b u) s
    rw [← h.self_of_nhds.2]
    exact f.segment h.self_of_nhds.1 l
  have germ : ∀ᶠ z in 𝓝 (u, s), f.Live z.1 z.2 ∧ f.Y z = f.K.flowMap (start z) := by
    filter_upwards [continuousAt_fst.eventually h,
      c.continuousAt.eventually (f.good.isOpen_flowSet.mem_nhds m)]
      with ⟨v, t⟩ ⟨lt, e⟩ h
    change f.K.Lives (a v) (b v) t at h
    change _ ∧ _ = f.K.flow (a v) (b v) t
    rw [← e] at h ⊢
    exact f.go lt h
  exact ⟨((f.cd _ m).comp _ c).congr_of_eventuallyEq (germ.mono fun _ h => h.2),
    germ.mono fun _ h => h.1⟩

lemma exists_neg (h : f.Transverse u) : ∃ s, f.Live u s ∧ du f.Y (u, s) < 0 := by
  obtain ⟨a, b, ca, cb, e, g⟩ := id h
  obtain ⟨l, y⟩ := g.self_of_nhds
  refine ⟨a u, l, ?_⟩
  have d := (f.local_Y h l).1.differentiableAt f.hn
  have q : dv f.Y (u, a u) = f.q (a u, b u) := by
    rw [← y]; exact (hasDerivAt_dv d).unique (f.derivAt l)
  have dY : HasDerivAt (fun v => f.Y (v, a v)) (deriv b u) u :=
    (cb.differentiableAt f.hn).hasDerivAt.congr_of_eventuallyEq (g.mono fun _ h => h.2)
  have de := dY.unique (d.hasFDerivAt.comp_hasDerivAt u (f := fun v => (v, a v))
    ((hasDerivAt_id' u).prodMk (ca.differentiableAt f.hn).hasDerivAt))
  rw [show (1, deriv a u) = ((1, 0) : ℝ × ℝ) + deriv a u • (0, 1) by simp,
    map_add, map_smul, smul_eq_mul] at de
  change _ = du _ _ + _ * dv _ _ at de
  rw [q] at de
  linarith

lemma du_ne (h : f.Transverse u) (l : f.Live u s) : du f.Y (u, s) ≠ 0 := by
  obtain ⟨t, k, hk⟩ := f.exists_neg h
  intro e
  have d : HasDerivAt (fun v => (s, f.Y (v, s), t)) 0 u := by
    have a := hasDerivAt_du ((f.local_Y h l).1.differentiableAt f.hn)
    rw [e] at a
    exact (hasDerivAt_const ..).prodMk (a.prodMk (hasDerivAt_const ..))
  have b := ((f.cd _ (f.segment l k)).differentiableAt f.hn).hasFDerivAt.comp_hasDerivAt u d
  rw [map_zero] at b
  refine hk.ne ((hasDerivAt_du ((f.local_Y h k).1.differentiableAt f.hn)).unique
    (b.congr_of_eventuallyEq ?_))
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (f.local_Y h l).2,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (f.local_Y h k).2]
    with v l k using (f.good.flow_flow l k).symm

lemma cont_du {G : ℝ × ℝ → ℝ} {z} (h : ContDiffAt ℝ f.n G z) :
    ContinuousAt (du G) z :=
  (h.continuousAt_fderiv f.hn).clm_apply continuousAt_const

lemma du_neg (h : f.Transverse u) (l : f.Live u s) : du f.Y (u, s) < 0 := by
  obtain ⟨t, k, hk⟩ := f.exists_neg h
  by_contra! e
  obtain ⟨r, m, hr⟩ := (f.good.isPreconnected_life (f.seed u).1 (f.seed u).2).intermediate_value
    (f := fun t => du f.Y (u, t)) k l
    (fun _ h' => ((f.cont_du (f.local_Y h h').1).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
    (show 0 ∈ Icc _ _ from ⟨hk.le, e⟩)
  exact f.du_ne h m hr

def label (σ : ℝ → ℝ) (z : ℝ × ℝ) := f.Y (z.1, σ z.2)

/-- Reparameterization in the second variable. -/
structure Coord (σ : ℝ → ℝ) (z : ℝ × ℝ) : Prop where
  live : f.Live z.1 (σ z.2)
  down : Down f.n σ z.2
  cd : ContDiffAt ℝ f.n (f.label σ) z
  neg : du (f.label σ) z < 0

lemma chart {σ : ℝ → ℝ} {z : ℝ × ℝ} (h : f.Transverse z.1) (l : f.Live z.1 (σ z.2))
    (d : Down f.n σ z.2) : ∀ᶠ t in 𝓝 z, f.Coord σ t := by
  obtain ⟨c, e⟩ := f.local_Y h l
  have cm : ContDiffAt ℝ f.n (fun z => (z.1, σ z.2)) z :=
    contDiffAt_fst.prodMk (d.cd.comp _ contDiffAt_snd)
  have cl : ContDiffAt ℝ f.n (f.label σ) z := c.comp (f := fun z => (z.1, σ z.2)) z cm
  have neg : du (f.label σ) z < 0 :=
    (((hasDerivAt_du (cl.differentiableAt f.hn)).unique
      (hasDerivAt_du (z := (z.1, σ z.2)) (c.differentiableAt f.hn))).trans_lt (f.du_neg h l))
  filter_upwards [cl.eventually (by simp), (f.cont_du cl).eventually (gt_mem_nhds neg),
    continuousAt_snd.eventually (d.eventually (by exact_mod_cast f.hn)),
    cm.continuousAt.eventually e] with t ct nt dt lt
  exact ⟨lt, dt, ct, nt⟩

lemma Coord.flow {f : Family} {σ : ℝ → ℝ} {z : ℝ × ℝ} (h : f.Coord σ z) :
    dv (f.label σ) z = f.q (σ z.2, f.label σ z) * deriv σ z.2 :=
  (hasDerivAt_dv (h.cd.differentiableAt f.hn)).unique
    ((f.derivAt h.live).comp _ h.down.derivAt)

end Family

namespace Data
variable (p : Data) {u v s t y : ℝ}

/-- At past center labels the explicit core and regular finite-time flow
hand off at y = -8, s = gate u. -/
def gate (u) := p.σ u + log (3 / 4)

lemma gate_lt (u) : p.gate u < p.σ u :=
  add_lt_of_neg_right _ (log_neg (by norm_num) (by norm_num))

lemma gate_down (h : Down p.N p.σ u) : Down p.N p.gate u :=
  ⟨h.cd.add contDiffAt_const, (h.derivAt.add_const _).deriv.trans_lt h.neg⟩

/-- Flat-space compact label before Scri. -/
def E (u) := exp (p.σ u)

lemma E_pos (u) : 0 < p.E u := exp_pos _

lemma E' (h : Down p.N p.σ u) : deriv p.E u = p.E u * deriv p.σ u := h.derivAt.exp.deriv

lemma E_down (h : Down p.N p.σ u) : Down p.N p.E u :=
  ⟨h.cd.exp, (p.E' h).trans_lt (mul_neg_of_pos_of_neg (p.E_pos _) h.neg)⟩

def core (u s) := -2 * p.E u / (p.E u - exp s)

lemma core_pos (h : s < p.σ u) : 0 < p.E u - exp s :=
  sub_pos.mpr (exp_lt_exp.mpr h)

lemma core' (h : s < p.σ u) :
    HasDerivAt (p.core u) (Pulse.flat.q (s, p.core u s)) s := by
  have n := (p.core_pos h).ne'
  refine ((hasDerivAt_const _ (-2 * p.E u)).div ((hasDerivAt_exp s).const_sub (p.E u))
    n).congr_deriv ?_
  change _ = -(p.core u s ^ 2 + 2 * p.core u s) / 2
  unfold core
  field_simp
  ring

lemma exp_gate (u) : exp (p.gate u) = p.E u * (3 / 4) := by
  rw [gate, E, exp_add, exp_log (by norm_num)]

lemma core_gate (u) : p.core u (p.gate u) = -8 :=
  (div_eq_iff (p.core_pos (p.gate_lt u)).ne').mpr (by rw [p.exp_gate]; ring)

lemma core_le (h : s ∈ Ico (p.gate u) (p.σ u)) : p.core u s ≤ -8 := by
  have l := exp_le_exp.mpr h.1
  rw [p.exp_gate] at l
  exact (div_le_iff₀ (p.core_pos h.2)).mpr (by linarith)

lemma core_cut (hu : p.J.s u = p.σ u) (hv : p.J.s v = p.σ v)
    (h : p.σ v < p.σ u) : p.J.coreY u v = p.core u (p.σ v) := by
  rw [Cut.coreY, Cut.ret, Cut.ret, hu, hv, core, E, exp_neg, exp_neg]
  have := sub_ne_zero.mpr (exp_lt_exp.mpr h).ne'
  field_simp
  rw [neg_sub_neg, div_self this]

lemma deep_left (ha : p.a = 0) (hy : y ≤ -8) : y ≤ p.W.left :=
  hy.trans (by rw [p.strip.left_past ha]; norm_num)

lemma deep (ha : p.a = 0) (hy : y ≤ -8) : p.W.covers p.a (s, y) :=
  ⟨(p.deep_left ha hy).trans (p.strip.width _).le, fun h => (h.ne' ha).elim⟩

lemma core_sol (ha : p.a = 0) (u) : p.K.Sol (p.core u) (Ico (p.gate u) (p.σ u)) := by
  intro s hs
  refine ⟨p.mem (p.deep ha (p.core_le hs)), ?_⟩
  have e : p.pulse.q (s, p.core u s) = Pulse.flat.q (s, p.core u s) :=
    (p.strip.core ha s _ (p.deep_left ha (p.core_le hs))).q_eq
  rw [e]
  exact (p.core' hs.2).hasDerivWithinAt

/-! ## Body family: start from cut or from gate -/

def family : Family where
  n := p.N
  U := p.U
  q := p.pulse.q
  seed u := if u < 0 then p.J.coords (-u) else (p.gate u, -8)
  hn := p.N'
  good := p.good
  cd := fun _ h => p.cd_K h

lemma seed_cut (hu : u < 0) : p.family.seed u = p.J.coords (-u) := ite_eq_left hu

lemma transverse_cut (hu : -u ∈ Icc p.a p.L) (h : u < 0) :
    p.family.Transverse u := by
  have h' : 0 < -u := neg_pos.mpr h
  refine ⟨fun v => p.J.s (-v), fun v => p.J.y (-v),
    (p.cut.cd_s hu).comp u contDiffAt_id.neg,
    (p.cut.cd_y hu h').comp u contDiffAt_id.neg, ?_, ?_⟩
  · rw [deriv_comp_neg, deriv_comp_neg, mul_neg, neg_lt_neg_iff, mul_comm]
    have l := (mul_pos_iff.mp (p.cut.pos hu h')).resolve_left
      (fun l => (p.cut.neg hu).not_gt l.1)
    exact sub_neg.mp l.2
  · have c : ContinuousAt (fun v => p.J.coords (-v)) u :=
      (((p.cut.cd_s hu).prodMk (p.cut.cd_y hu h')).continuousAt).comp continuousAt_id.neg
    filter_upwards [gt_mem_nhds h, c.eventually
      (isOpen_interior.mem_nhds (p.mem (p.cut.covers hu h')))] with v hv cv
    rw [Family.Live, Family.Y, p.seed_cut hv]
    exact ⟨p.good.lives_refl cv, p.K.flow_self ..⟩

/-- Agreement with the center start. -/
def Center (u : ℝ) := p.family.Live u (p.gate u) ∧ p.family.Y (u, p.gate u) = -8

lemma center (ha : p.a = 0) (hu : 0 ≤ u) : p.Center u := by
  have e : p.family.seed u = (p.gate u, -8) := ite_eq_right hu.not_gt
  rw [Center, Family.Live, Family.Y, e]
  exact ⟨p.good.lives_refl (p.mem (p.deep ha le_rfl)), p.K.flow_self ..⟩

lemma diagonal (d : Down p.N p.σ v) :
    ∀ᶠ z in 𝓝 (v, v), z.1 < z.2 →
      p.gate z.1 < p.σ z.2 ∧ p.σ z.2 < p.σ z.1 := by
  obtain ⟨I, m, h⟩ := d.local_anti p.N0
  have g : ContinuousAt (fun z => p.gate z.1) (v, v) :=
    (p.gate_down d).cont.comp (x := (v, v)) (f := Prod.fst) continuousAt_fst
  have f : ContinuousAt (fun z => p.σ z.2) (v, v) :=
    d.cont.comp (x := (v, v)) (f := Prod.snd) continuousAt_snd
  filter_upwards [continuousAt_fst.eventually m, continuousAt_snd.eventually m,
    g.eventually_lt f (p.gate_lt v)] with z h₁ h₂ hz l using ⟨hz, h h₁ h₂ l⟩

lemma zero_down (ha : p.a = 0) : Down p.N p.σ 0 :=
  p.σ_down ⟨ha.le, p.L_pos.trans p.trace.gap⟩

lemma center_zero (ha : p.a = 0) : ∀ᶠ u in 𝓝 0, p.Center u := by
  have n : Tendsto Neg.neg (𝓝 (0 : ℝ)) (𝓝 0) := by simpa using tendsto_id.neg (y := (0 : ℝ))
  have e := p.σ_cut p.L_pos.le
  filter_upwards [e, n.eventually e, n.eventually
      (eventually_nhdsWithin_iff.mp (p.cut.center ha)),
    (tendsto_id.prodMk_nhds n).eventually (p.diagonal (p.zero_down ha))]
    with u e e' y d
  rcases le_or_gt 0 u with h | h
  · exact p.center ha h
  specialize d (h.trans (neg_pos.mpr h))
  have ey : p.family.seed u = (p.σ (-u), p.core u (p.σ (-u))) := by
    rw [p.seed_cut h, Cut.coords, y (neg_pos.mpr h), neg_neg,
      p.core_cut e.symm e'.symm d.2, ← e']
  have m : p.σ (-u) ∈ Ico (p.gate u) (p.σ u) := ⟨d.1.le, d.2⟩
  have g := left_mem_Ico.mpr (p.gate_lt u)
  rw [Center, Family.Live, Family.Y, ey]
  exact ⟨p.good.lives_of_sol isPreconnected_Ico (p.core_sol ha u) m g,
    (p.good.eq_of_sol isPreconnected_Ico (p.core_sol ha u) m g).trans (p.core_gate _)⟩

lemma center_eventually (ha : p.a = 0) (hu : 0 ≤ u) : ∀ᶠ v in 𝓝 u, p.Center v := by
  rcases hu.eq_or_lt with rfl | h
  · exact p.center_zero ha
  filter_upwards [le_mem_nhds h] with _ h using p.center ha h

lemma transverse_center (ha : p.a = 0) (d : Down p.N p.σ u)
    (h : ∀ᶠ v in 𝓝 u, p.Center v) : p.family.Transverse u :=
  ⟨p.gate, fun _ => -8, (p.gate_down d).cd, contDiffAt_const, by
    rw [deriv_const]
    have q : p.family.q (p.gate u, -8) < 0 :=
      lt_of_le_of_lt (p.core_sign ha (p.deep_left ha le_rfl)) (by norm_num)
    exact mul_pos_of_neg_of_neg q (p.gate_down d).neg, h⟩

lemma center_core (ha : p.a = 0) (c : p.Center u) (hs : s ∈ Ico (p.gate u) (p.σ u)) :
    p.family.Live u s ∧ p.family.Y (u, s) = p.core u s := by
  have g := left_mem_Ico.mpr (p.gate_lt u)
  have l := p.good.lives_of_sol isPreconnected_Ico (p.core_sol ha u) g hs
  have e := p.good.eq_of_sol isPreconnected_Ico (p.core_sol ha u) g hs
  rw [p.core_gate, ← c.2] at l e
  obtain ⟨l', y⟩ := p.family.go c.1 l
  exact ⟨l', y.trans e⟩

lemma center_live (ha : p.a = 0) (c : p.Center u) (hs : s < p.σ u) :
    p.family.Live u s ∧ p.W.covers p.a (s, p.family.Y (u, s)) := by
  rcases le_or_gt (p.gate u) s with h | h
  · obtain ⟨l, e⟩ := p.center_core ha c ⟨h, hs⟩
    exact ⟨l, by rw [e]; exact p.deep ha (p.core_le ⟨h, hs⟩)⟩
  have k : p.W.covers p.a (p.gate u, p.family.Y (u, p.gate u)) := by
    rw [c.2]; exact p.deep ha le_rfl
  obtain ⟨l, e⟩ := p.family.go c.1 (p.lives k h.le)
  exact ⟨l, by rw [e]; exact p.stays k h.le⟩

/-! ## Ordering and endpoint control -/

structure Label (u : ℝ) : Prop where
  lower : -p.L ≤ u
  upper : u < p.T
  future : 0 < p.a → u ≤ -p.a

lemma Label.mono {p : Data} (hu : p.Label u) (h : v ∈ Icc (-p.L) u) : p.Label v :=
  ⟨h.1, h.2.trans_lt hu.upper, fun a => h.2.trans (hu.future a)⟩

lemma cut_label (hv : v ∈ Icc p.a p.L) : p.Label (-v) :=
  ⟨neg_le_neg hv.2, (neg_nonpos.mpr (p.cut.nonneg.trans hv.1)).trans_lt
    (p.L_pos.trans p.trace.gap), fun _ => neg_le_neg hv.1⟩

lemma past_label (ha : p.a = 0) (hu : u ∈ Ico 0 p.T) : p.Label u :=
  ⟨(neg_nonpos.mpr p.L_pos.le).trans hu.1, hu.2, fun h => (h.ne' ha).elim⟩

lemma cut_range (hu : p.Label u) (h : u < 0) : -u ∈ Icc p.a p.L := by
  constructor
  · rcases p.cut.nonneg.eq_or_lt with e | e
    · exact e.ge.trans (neg_nonneg.mpr h.le)
    · linarith [hu.future e]
  · linarith [hu.lower]

lemma past_range (hu : p.Label u) (h : 0 ≤ u) : p.a = 0 ∧ u ∈ Ico p.a p.T := by
  rcases p.cut.nonneg.eq_or_lt with e | e
  · exact ⟨e.symm, e.ge.trans h, hu.upper⟩
  · linarith [hu.future e]

lemma transverse (hu : p.Label u) : p.family.Transverse u := by
  rcases lt_or_ge u 0 with h | h
  · exact p.transverse_cut (p.cut_range hu h) h
  · obtain ⟨ha, w⟩ := p.past_range hu h
    exact p.transverse_center ha (p.σ_down w) (p.center_eventually ha h)

lemma visit (hu : p.Label u) (hv : v ∈ Ico p.a p.T) (l : -u ≤ v) (r : u < v) :
    p.family.Live u (p.σ v) ∧ p.W.covers p.a (p.σ v, p.family.Y (u, p.σ v)) := by
  rcases lt_or_ge u 0 with h | h
  · rw [Family.Live, Family.Y, p.seed_cut h]
    have n := p.cut_range hu h
    have hs := (p.σ_anti.antitoneOn ⟨n.1, n.2.trans_lt p.trace.gap⟩ hv l).trans
      (p.σ_cut n.2).self_of_nhds.le
    have c := p.cut.covers n (neg_pos.mpr h)
    exact ⟨p.lives c hs, p.stays c hs⟩
  · obtain ⟨ha, w⟩ := p.past_range hu h
    exact p.center_live ha (p.center ha h) (p.σ_anti w hv r)

lemma divider_y (s) : p.family.Y (-p.L, s) = p.y₀ s := by
  rw [Family.Y, p.seed_cut (neg_neg_of_pos p.L_pos), neg_neg, p.endpoint]
  rw [pt, p.y₀_start]
  rfl

lemma late (hv : v ∈ Ico p.L p.T) : v ∈ Ico p.a p.T := ⟨p.cut.gap.le.trans hv.1, hv.2⟩

lemma late_time (hv : v ∈ Ico p.L p.T) : p.σ v ≤ p.S :=
  (p.σ_anti.antitoneOn (p.late (left_mem_Ico.mpr p.trace.gap)) (p.late hv) hv.1).trans p.σ_L.le

lemma late_visit (hu : p.Label u) (hv : v ∈ Ico p.L p.T) (h : u < v) :
    p.family.Live u (p.σ v) ∧ p.W.covers p.a (p.σ v, p.family.Y (u, p.σ v)) :=
  p.visit hu (p.late hv) (by linarith [hu.lower, hv.1]) h

lemma order (hu : p.Label u) (hv : v ∈ Ico p.L p.T) (h : u < v)
    (ht : t ∈ Icc (-p.L) u) : p.family.Y (u, p.σ v) ≤ p.family.Y (t, p.σ v) :=
  cross_nonpos (f := fun t => p.family.Y (t, p.σ v)) ht.2 fun _ m =>
    have l := hu.mono ⟨ht.1.trans m.1, m.2⟩
    have tr := p.transverse l
    have live := (p.late_visit l hv (m.2.trans_lt h)).1
    ⟨_, hasDerivAt_du ((p.family.local_Y tr live).1.differentiableAt p.N'),
      (p.family.du_neg tr live).le⟩

lemma late_ray (hu : p.Label u) (hv : v ∈ Ico p.L p.T) (h : u < v) :
    p.Ray (fun s => p.family.Y (u, s)) (p.σ v) ∧ p.family.Y (u, p.σ v) ≤ p.y₀ (p.σ v) := by
  obtain ⟨l, c⟩ := p.late_visit hu hv h
  exact ⟨⟨c, p.family.derivAt l⟩,
    (p.order hu hv h (left_mem_Icc.mpr hu.lower)).trans (p.divider_y _).le⟩

lemma left_ray (hu : p.Label u) (hv : v ∈ Ico p.L p.T) (h : u ≤ v) (hs : s < p.σ v) :
    p.Ray (fun s => p.family.Y (u, s)) s ∧ p.family.Y (u, s) ≤ p.y₀ s := by
  obtain ⟨w, m, rfl⟩ := p.σ_surj (p.late hv) hs.le
  exact p.late_ray hu ⟨hv.1.trans m.1, m.2⟩
    (h.trans_lt (m.1.lt_of_ne (by rintro rfl; exact lt_irrefl _ hs)))

/-- All rays labeled by a compact interval fit into a single compact range
of the affine coordinate. -/
lemma labels_fit (hu : p.Label u) : ∃ B : ℝ, ∀ᶠ v in 𝓝[<] p.T, ∀ t ∈ Icc (-p.L) u,
    p.eta (p.σ v) (p.family.Y (t, p.σ v)) ∈ Icc (-B) 0 := by
  have m : max p.L u ∈ Ico p.L p.T := ⟨le_max_left .., max_lt p.trace.gap hu.upper⟩
  obtain ⟨B, h⟩ := p.ray_bound (Y := fun s => p.family.Y (u, s))
    ((eventually_lt_atBot _).mono fun _ => p.left_ray hu m (le_max_right ..))
  refine ⟨B, ?_⟩
  filter_upwards [p.σ_T.eventually h, Ico_mem_nhdsLT p.trace.gap, Ioo_mem_nhdsLT hu.upper]
    with v h hv hm t ht
  have w := (p.w_pos (p.late_time hv)).le
  exact ⟨h.trans (div_le_div_of_nonneg_right (sub_le_sub_right (p.order hu hv hm.1 ht) _) w),
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (p.late_ray (hu.mono ht) hv (ht.2.trans_lt hm.1)).2) w⟩

/-! ## Potential in the body -/

def bodyY := p.family.label p.σ

def lens : Lens := ⟨p.pulse, schwarzMass p.pulse, p.σ, p.bodyY⟩

def body : DN := p.lens.dn

lemma nN : p.n ≤ p.N := Nat.le_add_right ..

lemma nN' : (p.n : ℕ∞ω) ≤ p.N := by exact_mod_cast p.nN

lemma physical {t} (m : t ∈ p.U) : Physical p.pulse p.n t :=
  have a := (p.site m).toPhysical
  ⟨a.toRegular.mono p.nN, a.toSolves, a.nz⟩

lemma presents {z : ℝ × ℝ} (tr : p.family.Transverse z.1)
    (d : Down p.N p.σ z.2) (l : p.family.Live z.1 (p.σ z.2)) :
    p.lens.Presents p.n p.body z := by
  refine ⟨EventuallyEq.rfl, ?_⟩
  filter_upwards [p.family.chart tr l d] with t c
  exact ⟨c.down.cd.of_le p.nN', c.cd.of_le p.nN', c.down.neg, c.neg, c.flow,
    (p.physical (p.family.mem c.live)).smooth⟩

lemma body_good {z : ℝ × ℝ} (h : Triangle p.a p.T z)
    (hl : -p.L ≤ z.1) (ht : z.2 < p.T) :
    p.body.Good p.n p.T z := by
  have u : p.Label z.1 := ⟨hl, h.lt.trans ht, h.future⟩
  have v : z.2 ∈ Ico p.a p.T := by
    refine ⟨?_, ht⟩
    rcases p.cut.nonneg.eq_or_lt with e | e
    · linarith [h.lower, h.lt]
    · linarith [h.lower, h.future e]
  have l := (p.visit u v (by linarith [h.lower]) h.lt).1
  have a := p.site (p.family.mem l)
  have P := p.presents (z := z) (p.transverse u) (p.σ_down v) l
  refine ⟨⟨?_, Or.inl ⟨_, P⟩⟩, fun _ => a.R_pos, Eventually.of_forall fun _ e => (ht.ne e).elim⟩
  exact (P.good.dv_ρ (by have := p.hn; omega) a.nz).trans_lt
    (mul_neg_of_neg_of_pos P.good.neg (mul_pos a.P_pos a.R_pos))

lemma body_dark (hv : v ∈ Ico p.L p.T) : ∀ᶠ z in 𝓝 (-p.L, v), p.body.φ z = 0 := by
  have u := p.cut_label p.L_mem
  have P := p.presents (z := (-p.L, v)) (p.transverse u) (p.σ_down (p.late hv))
    (p.late_visit u hv (by linarith [p.L_pos, hv.1])).1
  have d := p.divider_dark (p.late_time hv)
  rw [← p.divider_y] at d
  change ∀ᶠ t in 𝓝 (p.lens.coords (-p.L, v)), Dark p.pulse t at d
  filter_upwards [P.2, P.good.cd.continuousAt.eventually d] with z g d using
    g.dark_iff.mpr d

lemma body_trace (hv : v ∈ Ico p.L p.T) :
    ∀ᶠ w in 𝓝 v, p.body.ρ (-p.L, w) = p.X w := by
  filter_upwards [p.σ_x hv] with w e
  change p.pulse.R (p.σ w, p.family.Y (-p.L, p.σ w)) = _
  rw [e, p.divider_y]; rfl

/-- Elementary flat field formulas. -/
structure Mink (s y : ℝ) : Prop where
  q : p.pulse.q (s, y) = Pulse.flat.q (s, y)
  R : p.pulse.R (s, y) = exp s * (-y)
  dark : Dark p.pulse (s, y)

lemma mink (ha : p.a = 0) (hy : y ≤ p.W.left) : p.Mink s y :=
  have h := p.strip.core ha s y hy
  ⟨h.q_eq, congrArg (exp s * ·) h.R_eq, fun u => by
    have e : p.W.p.gas ((s, y), u) = 0 := h.gas_eq u
    simp [pulse, Pulse.physical, e]⟩

lemma flat_pixel (g : p.lens.Good p.n (u, v))
    (d : Down p.N p.σ u) (e : Down p.N p.σ v) (l : p.σ v < p.σ u)
    (h : ∀ᶠ w in 𝓝 u, p.bodyY (w, v) = p.core w (p.σ v))
    (m : p.Mink (p.σ v) (p.bodyY (u, v))) :
    p.body (u, v) = DN.flat p.E (u, v) := by
  have dy := hasDerivAt_du (g.cd_y.differentiableAt (by
    have := p.hn; exact_mod_cast (show p.n ≠ 0 by omega)))
  have dE := (p.E_down d).derivAt
  have n : p.E u - p.E v ≠ 0 := (p.core_pos l).ne'
  have dc := (dE.const_mul (-2)).div (dE.sub_const (p.E v)) n
  have uy := dy.unique (dc.congr_of_eventuallyEq h)
  refine Pixel.ext ?_ ?_ (g.dark_iff.mpr m.dark)
  · change deriv p.σ v * du p.lens.y (u, v) =
      2 * deriv p.E u * deriv p.E v / (p.E u - p.E v) ^ 2
    rw [uy, p.E' e]
    ring
  · change p.pulse.R (p.σ v, p.bodyY (u, v)) =
      2 * p.E u * p.E v / (p.E u - p.E v)
    rw [m.R, h.self_of_nhds, core]
    unfold E
    ring

lemma axis_germ (ha : p.a = 0) (hu : u ∈ Ico 0 p.T) :
    ∀ᶠ z in 𝓝 (u, u), z.1 < z.2 →
      p.lens.Presents p.n p.body z ∧
      p.bodyY z = p.core z.1 (p.σ z.2) ∧ p.body z = DN.flat p.E z := by
  have d := p.σ_down ⟨ha.le.trans hu.1, hu.2⟩
  have c := p.center_eventually ha hu.1
  filter_upwards [p.diagonal d, continuousAt_fst.eventually c.eventually_nhds,
    continuousAt_fst.eventually (d.eventually p.N0),
    continuousAt_snd.eventually (d.eventually p.N0)] with ⟨v, w⟩ g c d₁ d₂ l
  obtain ⟨g, h⟩ := g l
  obtain ⟨live, y⟩ := p.center_core ha c.self_of_nhds ⟨g.le, h⟩
  have P := p.presents (z := (v, w)) (p.transverse_center ha d₁ c) d₂ live
  refine ⟨P, y, p.flat_pixel P.good d₁ d₂ h ?_ ?_⟩
  · filter_upwards [c, (p.gate_down d₁).cont.eventually (ge_mem_nhds g),
      d₁.cont.eventually (lt_mem_nhds h)] with _ c g h
    exact (p.center_core ha c ⟨g, h⟩).2
  · exact p.mink ha (p.deep_left ha (y.le.trans (p.core_le ⟨g.le, h⟩)))

lemma body_axis (ha : p.a = 0) (hu : u ∈ Ico 0 p.T) : p.body.Axis p.n p.T u :=
  have d := p.E_down (p.σ_down ⟨ha.le.trans hu.1, hu.2⟩)
  ⟨p.E, d.cd.of_le p.nN', d.neg, fun _ => p.E_pos _, fun e => (hu.2.ne e).elim,
    (p.axis_germ ha hu).mono fun _ h l => (h l).2.2⟩

/-! ## Matching the cut -/

lemma cut_lens {z : ℝ × ℝ} (h : p.lens.Presents p.n p.body z)
    (e : p.σ =ᶠ[𝓝 z.2] p.J.s) :
    (p.J.lens p.W.p p.bodyY).Presents p.n p.body z := by
  have E := continuousAt_snd (p := z) |>.eventually e.eventuallyEq_nhds
  constructor
  · filter_upwards [E] with t e
    simp [body, lens, Cut.lens, Lens.dn, Lens.coords, pulse, e.deriv_eq, e.self_of_nhds]
  · filter_upwards [E, h.2] with t e g
    have ec : (p.J.lens p.W.p p.bodyY).coords t = p.lens.coords t :=
      Prod.ext e.self_of_nhds.symm rfl
    have ed : deriv (p.J.lens p.W.p p.bodyY).s t.2 = deriv p.lens.s t.2 :=
      e.deriv_eq.symm
    exact ⟨g.cd_s.congr_of_eventuallyEq e.symm, g.cd_y, ed.trans_lt g.neg, g.du_neg,
      by rw [ec, ed]; exact g.flow, by rw [ec]; exact g.smooth⟩

lemma body_bottom {F : DN} (h : ∀ z : ℝ × ℝ, z.2 < p.T → F =ᶠ[𝓝 z] p.body) :
    p.J.Bottom p.W.p p.n p.a p.L F := by
  refine ⟨p.bodyY, ?_, ?_⟩
  · intro t ht hpos
    have tv : t ∈ Ico p.a p.T := ⟨ht.1, ht.2.trans_lt p.trace.gap⟩
    have l := p.cut_label ht
    have P := p.presents (z := (-t, t)) (p.transverse l) (p.σ_down tv)
      (p.visit l tv (neg_neg t).le (by linarith)).1
    refine ⟨(p.cut_lens P (p.σ_cut ht.2)).congr (h _ tv.2), ?_⟩
    filter_upwards [p.σ_cut ht.2, lt_mem_nhds hpos] with r e rpos
    change p.family.Y (-r, p.σ r) = _
    rw [e, Family.Y, p.seed_cut (neg_neg_of_pos rpos), neg_neg]
    exact p.K.flow_self ..
  · intro ha
    have e := p.σ_cut p.L_pos.le
    have l := p.L_pos.trans p.trace.gap
    filter_upwards [p.axis_germ ha (left_mem_Ico.mpr l), p.diagonal (p.zero_down ha),
      continuousAt_fst.eventually e, continuousAt_snd.eventually e.eventuallyEq_nhds,
      continuousAt_snd.eventually (gt_mem_nhds l)]
      with z g d e₁ e₂ ltT lt
    obtain ⟨P, y, _⟩ := g lt
    exact ⟨y.trans (p.core_cut e₁.symm e₂.self_of_nhds.symm (d lt).2).symm,
      (p.cut_lens P e₂).congr (h _ ltT)⟩

/-! ## Past: last rays are flat -/

/-- Continue flat fields along a dark part of the slice. -/
lemma mink_of_dark (ha : p.a = 0) (hy : p.W.covers p.a (s, y))
    (d : ∀ t ≤ y, Dark p.pulse (s, t)) : p.Mink s y := by
  have base : -4 ≤ p.W.left := (p.strip.left_past ha).ge
  rcases le_or_gt y (-4) with h | h
  · exact p.mink ha (h.trans base)
  have fix := p.strip.core ha s _ base
  have flat := p.mink (s := s) ha base
  have mem (t) (ht : t ≤ y) : (s, t) ∈ p.U :=
    p.mem ⟨ht.trans hy.1, fun l => (l.ne' ha).elim⟩
  have site := fun t ht => p.site (mem t ht)
  have const (f : ℝ → ℝ) {t} (ht : t ≤ y) (hd : ∀ v ≤ y, HasDerivAt f 0 v) :
      f t = f (-4) :=
    same_of_deriv_zero fun v hv => hd _ (hv.2.trans (max_le h.le ht))
  have ell : p.pulse.l (s, -4) = 1 / 4 := fix.l_eq.trans (by norm_num [Pulse.flat])
  have mass0 : schwarzMass p.pulse (s, -4) = 0 := by
    have P : p.pulse.P (s, -4) = 2 := fix.P_eq.trans (by norm_num [Pulse.flat])
    norm_num [schwarzMass, Pulse.A, ell, P]
  have A (t) (ht : t ≤ y) : p.pulse.A (s, t) = 1 := by
    rw [(site t ht).toPhysical.mass_eq, const (fun t => schwarzMass p.pulse (s, t)) ht, mass0]
    · ring
    · intro v hv
      have a := (site v hv).toPhysical
      exact (hasDerivAt_dv (a.cd_mass.differentiableAt p.N')).congr_deriv (by
        rw [dv, a.dm_zero p.N0 (d v hv)]; rfl)
  have lapse (t) (ht : t ≤ y) : p.pulse.l (s, t) * p.pulse.R (s, t) = exp s := by
    rw [const (fun t => p.pulse.l (s, t) * p.pulse.R (s, t)) ht, ell, flat.R]
    · ring
    · intro v hv
      obtain ⟨a, e⟩ := p.lapse_dv (mem v hv) (d v hv)
      exact (hasDerivAt_dv a).congr_deriv e
  have same (f g : ℝ → ℝ) {t} (ht : t ≤ y) (start : f (-4) = g (-4))
      (hd : ∀ v ≤ y, HasDerivAt (fun v => f v - g v) 0 v) : f t = g t :=
    sub_eq_zero.mp ((const _ ht hd).trans (sub_eq_zero.mpr start))
  have k (t) (ht : t ≤ y) : p.pulse.k (s, t) = t + 1 :=
    same (fun v => p.pulse.k (s, v)) (fun v => v + 1) ht fix.k_eq (by
      intro v hv
      have a := site v hv
      refine ((hasDerivAt_dv (a.cd_k.differentiableAt p.N')).sub
        ((hasDerivAt_id' v).add_const 1)).congr_deriv ?_
      change Pulse.dy _ _ - _ = _
      rw [a.dy_k, A v hv, (d v hv).C]; norm_num)
  refine ⟨same (fun v => p.pulse.q (s, v)) (fun v => -(v ^ 2 + 2 * v) / 2) le_rfl flat.q ?_,
    same (fun v => p.pulse.R (s, v)) (fun v => exp s * -v) le_rfl flat.R ?_, d _ le_rfl⟩
  · intro v hv
    have a := site v hv
    have dv := hasDerivAt_id' v
    refine ((hasDerivAt_dv (a.cd_q.differentiableAt p.N')).sub
      ((((dv.pow 2).add (dv.const_mul 2)).neg).div_const 2)).congr_deriv ?_
    change Pulse.dy _ _ - _ = _
    rw [a.dy_q, k v hv]; ring
  · intro v hv
    have a := site v hv
    refine ((hasDerivAt_dv (a.cd_R.differentiableAt p.N')).sub
      ((hasDerivAt_id' v).neg.const_mul _)).congr_deriv ?_
    change Pulse.dy _ _ - _ = _
    rw [a.dy_R, neg_mul, lapse v hv]; ring

/-- Far enough to the left for the fields to be flat. -/
lemma far_mink {δ C : ℝ} (ha : p.a = 0) (win : p.Window δ C) :
    ∀ᶠ s in atBot, ∀ y, p.W.covers p.a (s, y) → p.eta s y < -C → p.Mink s y := by
  filter_upwards [win.holds, eventually_le_atBot p.S] with s w hs y hy h
  apply p.mink_of_dark ha hy
  intro t ht
  have v : p.W.covers p.a (s, t) := ⟨ht.trans hy.1, fun l => (l.ne' ha).elim⟩
  by_contra d
  obtain ⟨z, k⟩ := p.hit_of_not_dark (p.mem v) d
  exact h.not_ge ((w t z v k).1.1.trans (div_le_div_of_nonneg_right
    (sub_le_sub_right ht _) (p.w_pos hs).le))

lemma gate_T : Tendsto p.gate (𝓝[<] p.T) atBot :=
  tendsto_atBot_mono (fun u => (p.gate_lt u).le) p.σ_T

structure Clear (A u : ℝ) : Prop where
  lt : u ∈ Ioo p.L p.T
  mink {s : ℝ} : s < p.σ u → p.Mink s (p.family.Y (u, s))
  far {s : ℝ} : s ≤ p.gate u → p.eta s (p.family.Y (u, s)) < -A

lemma clear {δ C A : ℝ} (ha : p.a = 0) (win : p.Window δ C) (a : C ≤ A) :
    ∀ᶠ u in 𝓝[<] p.T, p.Clear A u := by
  obtain ⟨b, hb⟩ := eventually_atBot.mp (p.far_mink ha win)
  filter_upwards [Ioo_mem_nhdsLT p.trace.gap, p.gate_T.eventually (p.ray_far A),
    p.gate_T.eventually (eventually_le_atBot b), p.gate_T.eventually p.early_ray]
    with u l g ub e
  have pu := (p.L_pos.trans l.1).le
  have r {s : ℝ} := p.left_ray (s := s) (p.past_label ha ⟨pu, l.2⟩)
    (Ioo_subset_Ico_self l) le_rfl
  have c := p.center ha pu
  have rg : 1 ≤ p.r (p.gate u) (p.family.Y (u, p.gate u)) := by
    rw [c.2, Data.r]
    linarith [e.mem.1, p.early.left_lt, p.strip.left_past ha]
  have f {s} (hs : s ≤ p.gate u) : p.eta s (p.family.Y (u, s)) < -A :=
    g (fun t => p.family.Y (u, t)) s hs
      (fun _ ht => r (ht.2.trans_lt (p.gate_lt u))) rg
  refine ⟨l, ?_, f⟩
  intro s hs
  rcases le_or_gt s (p.gate u) with h | h
  · exact hb s (h.trans ub) _ (r hs).1.covers ((f h).trans_le (neg_le_neg a))
  · rw [(p.center_core ha c ⟨h.le, hs⟩).2]
    exact p.mink ha (p.deep_left ha (p.core_le ⟨h.le, hs⟩))

lemma clear_Y {A : ℝ} (ha : p.a = 0) (h : p.Clear A u) (hs : s < p.σ u) :
    p.family.Y (u, s) = p.core u s := by
  have g : (ode univ Pulse.flat.q).Good :=
    ode_good_of_contDiff isOpen_univ (by simp [Pulse.flat]; fun_prop)
  have pu := (p.L_pos.trans h.lt.1).le
  let Y (s) := p.family.Y (u, s)
  have e : Y (p.gate u) = p.core u (p.gate u) :=
    (p.center ha pu).2.trans (p.core_gate u).symm
  refine g.unique isPreconnected_Iio ?_ ?_ (show p.gate u ∈ Iio (p.σ u) from p.gate_lt u)
    e hs
  · intro t ht
    have r := p.left_ray (p.past_label ha ⟨pu, h.lt.2⟩) (Ioo_subset_Ico_self h.lt) le_rfl ht
    exact ⟨trivial, (r.1.dy.congr_deriv (h.mink ht).q).hasDerivWithinAt⟩
  · intro t ht
    exact ⟨trivial, (p.core' ht).hasDerivWithinAt⟩

lemma tail {δ C A : ℝ} (ha : p.a = 0) (win : p.Window δ C) (a : C ≤ A) :
    ∃ r ∈ Ico p.L p.T, ∀ u ∈ Ioo r p.T,
      (∀ᶠ v in 𝓝[<] p.T, p.eta (p.σ v) (p.bodyY (u, v)) < -A) ∧
      ∀ v ∈ Ioo u p.T, p.body (u, v) = DN.flat p.E (u, v) := by
  obtain ⟨r, hr, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (p.clear ha win a)
  refine ⟨max p.L r, ⟨le_max_left .., max_lt p.trace.gap hr⟩, ?_⟩
  intro u hu
  have run := (le_max_right ..).trans_lt hu.1
  have c : p.Clear A u := h ⟨run, hu.2⟩
  refine ⟨(p.σ_T.eventually (eventually_le_atBot _)).mono (fun _ hs => c.far hs), ?_⟩
  intro v hv
  have pu := p.past_label ha ⟨(p.L_pos.trans c.lt.1).le, c.lt.2⟩
  have lt : v ∈ Ico p.L p.T := ⟨(c.lt.1.trans hv.1).le, hv.2⟩
  have l := p.late (Ioo_subset_Ico_self c.lt)
  have e := p.σ_anti l (p.late lt) hv.1
  have d := p.σ_down l
  have d' := p.σ_down (p.late lt)
  have P := p.presents (z := (u, v)) (p.transverse pu) d' (p.late_visit pu lt hv.1).1
  refine p.flat_pixel P.good d d' e ?_ (c.mink e)
  filter_upwards [Ioo_mem_nhds run hu.2, d.cont.eventually (lt_mem_nhds e)]
    with t ht e using p.clear_Y ha (h ht) e

end Data

/-!
# Completing the past tip

Reduction to a compact range of u-labels (the crown problem). For the past cap
we attach a tip by ordinary flat compactification, matching even across Scri;
compare CLK S8d. In the overlap the compact label continues smoothly, by solving
for it in terms of the reciprocal radius on one ray. Thus agreement across Scri
follows directly by vacuum uniqueness.
-/

namespace Data

variable (p : Data)

/-- Continuation through a compact range of labels, ending at u.
`A` is chosen beyond the gas bound in the affine coordinate. -/
structure Crown (A u : ℝ) (F : DN) : Prop where
  below {z} : z.2 < p.T → F z = p.body z
  good (t) : t ∈ Icc (-p.L) u → F.Good p.n p.T (t, p.T)
  extra : ContDiffAt ℝ (p.n + 1 : ℕ) F.ρ (u, p.T)
  divider : ∀ᶠ z in 𝓝 (-p.L, p.T), F.φ z = 0
  trace : ∀ᶠ v in 𝓝 p.T, F.ρ (-p.L, v) = p.X v
  dark : (∀ᶠ v in 𝓝[<] p.T, p.eta (p.σ v) (p.bodyY (u, v)) < -A) →
    ∀ᶠ z in 𝓝 (u, p.T), F.φ z = 0

/-- Finish on the rest of the domain by the body properties. -/
lemma interior {F : DN} (below : ∀ z, z.2 < p.T → F z = p.body z)
    (g : ∀ u, p.Label u → F.Good p.n p.T (u, p.T))
    (d : ∀ᶠ z in 𝓝 (-p.L, p.T), F.φ z = 0)
    (t : ∀ᶠ v in 𝓝 p.T, F.ρ (-p.L, v) = p.X v)
    (a : p.a = 0 → F.Axis p.n p.T p.T) :
    F.Interior p.W.p p.J p.n p.a p.L p.T p.X := by
  have e (z : ℝ × ℝ) (h : z.2 < p.T) : F =ᶠ[𝓝 z] p.body :=
    (continuousAt_snd.eventually (gt_mem_nhds h)).mono below
  refine ⟨?_, ?_, p.body_bottom e, ?_, ?_⟩
  · rintro ⟨u, v⟩ h l
    rcases (show v ≤ p.T from h.upper).eq_or_lt with rfl | hv
    · exact g u ⟨l, h.lt, h.future⟩
    · exact (p.body_good h l hv).congr (e _ hv)
  · intro ha v hv
    rcases hv.2.eq_or_lt with rfl | h
    · exact a ha
    · exact (p.body_axis ha ⟨hv.1, h⟩).congr (e _ h)
  · intro v hv
    rcases hv.2.eq_or_lt with rfl | h
    · exact d
    · exact ((DN.eq_φ (e (-p.L, v) h)).and (p.body_dark ⟨hv.1, h⟩)).mono
        fun _ c => c.1.trans c.2
  · intro v hv
    rcases hv.2.eq_or_lt with rfl | h
    · exact t
    · filter_upwards [gt_mem_nhds h, p.body_trace ⟨hv.1, h⟩]
        with w hw ht using (DN.eq_ρ (e (-p.L, w) hw)).self_of_nhds.trans ht

/-- Extend the flat compactifying label E through v=T, using ρ on one
overlap ray. -/
lemma tip_label {u : ℝ} {F : DN}
    (hu : u ∈ Ico p.L p.T)
    (g : F.Good p.n p.T (u, p.T))
    (c : ContDiffAt ℝ (p.n + 1 : ℕ) F.ρ (u, p.T))
    (h : ∀ v ∈ Ioo u p.T, F (u, v) = DN.flat p.E (u, v)) :
    ∃ b, Down (p.n + 1) b p.T ∧ b p.T = 0 ∧ (∀ v < p.T, b v = p.E v) ∧
      ∀ᶠ v in 𝓝 p.T, F.ρ (u, v) = (DN.flat b).ρ (u, v) := by
  let R v := F.ρ (u, v)
  let f v := p.E u * R v / (2 * p.E u + R v)
  let b v := if v < p.T then p.E v else f v
  have pos := p.E_pos u
  have zero : R p.T = 0 := g.scri.self_of_nhds rfl
  have nz : 2 * p.E u + R p.T ≠ 0 := by rw [zero]; positivity
  have cr : ContDiffAt ℝ (p.n + 1 : ℕ) R p.T :=
    c.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have ne : ∀ᶠ v in 𝓝 p.T, 2 * p.E u + R v ≠ 0 :=
    (continuousAt_const.add cr.continuousAt).eventually_ne nz
  have eq : b =ᶠ[𝓝 p.T] f := by
    filter_upwards [lt_mem_nhds hu.2, ne] with v hv ne
    unfold b
    split
    · rename_i lt
      apply (eq_div_iff ne).mpr
      have he : R v = 2 * p.E u * p.E v / (p.E u - p.E v) :=
        congrArg Pixel.ρ (h v ⟨hv, lt⟩)
      have l : p.E v < p.E u :=
        exp_lt_exp.mpr (p.σ_anti (p.late hu)
          ⟨(p.cut.gap.trans_le hu.1).le.trans (le_of_lt hv), lt⟩ hv)
      linarith [(eq_div_iff (sub_ne_zero.mpr l.ne')).mp he]
    · rfl
  have d : Down (p.n + 1) f p.T := by
    refine ⟨(contDiffAt_const.mul cr).div (contDiffAt_const.add cr) nz, ?_⟩
    have dr : HasDerivAt R (dv F.ρ (u, p.T)) p.T :=
      hasDerivAt_dv (c.differentiableAt (by exact_mod_cast Nat.succ_ne_zero p.n))
    refine (((dr.const_mul (p.E u)).div (dr.const_add _) nz).deriv.trans_lt ?_)
    rw [zero, mul_zero, zero_mul, sub_zero]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg pos g.regular.neg) (by positivity)) (by positivity)
  have db := d.congr eq
  have b₀ : b p.T = 0 := eq.self_of_nhds.trans (by simp [f, zero])
  refine ⟨b, db, b₀, fun _ l => ite_eq_left l, ?_⟩
  have l : b p.T < p.E u := b₀.trans_lt pos
  filter_upwards [eq, ne, db.cont.eventually (gt_mem_nhds l)] with v e ne lt
  change R v = 2 * b u * b v / (b u - b v)
  rw [show b u = p.E u from ite_eq_left hu.2]
  apply (eq_div_iff (sub_ne_zero.mpr (ne_of_gt lt))).mpr
  linarith [(eq_div_iff ne).mp e]

/-- Past tip attachment. -/
lemma attach {u r A : ℝ} {F : DN} (hr : r ∈ Ico p.L p.T)
    (hu : u ∈ Ioo r p.T)
    (flat : ∀ t ∈ Ioo r p.T, ∀ v ∈ Ioo t p.T, p.body (t, v) = DN.flat p.E (t, v))
    (far : ∀ᶠ v in 𝓝[<] p.T, p.eta (p.σ v) (p.bodyY (u, v)) < -A)
    (c : p.Crown A u F) :
    ∃ G : DN, G.Interior p.W.p p.J p.n p.a p.L p.T p.X := by
  have m : u ∈ Ico p.L p.T := ⟨hr.1.trans hu.1.le, hu.2⟩
  have lo : -p.L < u := by linarith [p.L_pos, m.1]
  have g := c.good u (right_mem_Icc.mpr lo.le)
  obtain ⟨b, d, b₀, e, trace⟩ := p.tip_label m g c.extra fun v hv =>
    (c.below hv.2).trans (flat _ hu _ hv)
  have eq {v} (l : v < p.T) : b =ᶠ[𝓝 v] p.E := by
    filter_upwards [gt_mem_nhds l] with _ lt using e _ lt
  have bp (t) (l : t < p.T) : 0 < b t := (e t l).symm ▸ p.E_pos t
  have bd (t) (l : t ∈ Ico p.L p.T) : Down (p.n + 1) b t :=
    have h := (p.E_down (p.σ_down (p.late l))).congr (eq l.2)
    ⟨h.cd.of_le (by exact_mod_cast (show p.n + 1 ≤ p.N by unfold N; omega)), h.neg⟩
  let H := DN.flat b
  have he (t v : ℝ) (ht : r < t) (tv : t < v) (vt : v < p.T) : F (t, v) = H (t, v) := by
    have l := tv.trans vt
    rw [c.below vt, flat t ⟨ht, l⟩ v ⟨tv, vt⟩]
    simp [H, DN.flat, (eq vt).deriv_eq, (eq l).deriv_eq, e _ vt, e _ l]
  have hn := p.hn
  have hv (t : ℝ) (ht : t ∈ Ico p.L p.T) : ∀ᶠ z in 𝓝 (t, p.T), H.Vacuum p.n 0 z := by
    have f := bd t ht
    have lt : b p.T < b t := b₀.trans_lt (bp _ ht.2)
    have ft : ContinuousAt (fun z => b z.1) (t, p.T) :=
      f.cont.comp (x := (t, p.T)) (f := Prod.fst) continuousAt_fst
    have fv : ContinuousAt (fun z => b z.2) (t, p.T) :=
      d.cont.comp (x := (t, p.T)) (f := Prod.snd) continuousAt_snd
    filter_upwards [fv.eventually_lt ft lt, ft.eventually_ne (bp _ ht.2).ne',
      continuousAt_fst.eventually (f.eventually (by omega)),
      continuousAt_snd.eventually (d.eventually (by omega))]
      with z lt ne du dv using
      DN.flat_vacuum (by omega) du.cd dv.cd du.neg dv.neg (sub_ne_zero.mpr lt.ne') ne
  have hg (t : ℝ) (ht : t ∈ Ico p.L p.T) : H.Good p.n p.T (t, p.T) :=
    ⟨DN.regular_vacuum (hv _ ht), fun l => (lt_irrefl _ l).elim,
      Eventually.of_forall fun _ _ => by simp [H, DN.ρ, DN.flat, b₀]⟩
  have overlap : F =ᶠ[𝓝 (u, p.T)] H := by
    obtain ⟨_, cf⟩ := g.regular.exists_clear (by omega) (c.dark far)
    refine cf.unique_frequently (DN.clear (by omega) (hv u m)) trace ?_
    refine Frequently.filter_mono ?_ (show 𝓝[<] p.T ≤ _ from nhdsWithin_le_nhds)
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsLT hu.2] with v hv'
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hu.1),
      continuousAt_fst.eventually_lt continuousAt_snd hv'.1,
      continuousAt_snd.eventually (gt_mem_nhds hv'.2)] with _ l tv vt using he _ _ l tv vt
  let G : DN := fun z => if u < z.1 ∧ p.T ≤ z.2 then H z else F z
  have left {t : ℝ} (l : t ≤ u) : G =ᶠ[𝓝 (t, p.T)] F := by
    rcases l.eq_or_lt with rfl | lt
    · filter_upwards [overlap] with z e; simp [G, e]
    · filter_upwards [continuousAt_fst.eventually (ge_mem_nhds lt)]
        with z l using ite_eq_right (fun h => h.1.not_ge l)
  have right {z : ℝ × ℝ} (l : u < z.1) (k : z.1 < z.2) : G z = H z := by
    by_cases w : p.T ≤ z.2
    · exact ite_eq_left ⟨l, w⟩
    · exact (ite_eq_right (fun h => w h.2)).trans (he _ _ (hu.1.trans l) k (not_le.mp w))
  refine ⟨G, p.interior (fun z l =>
    (ite_eq_right (fun h => l.not_ge h.2)).trans (c.below l)) ?_ ?_ ?_ ?_⟩
  · intro t ht
    rcases le_or_gt t u with l | l
    · exact (c.good _ ⟨ht.lower, l⟩).congr (left l)
    refine (hg _ ⟨m.1.trans l.le, ht.upper⟩).congr ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds l),
      continuousAt_fst.eventually_lt continuousAt_snd ht.upper] with _ l k using right l k
  · exact ((DN.eq_φ (left lo.le)).and c.divider).mono fun _ h => h.1.trans h.2
  · exact (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (DN.eq_ρ (left lo.le))).and
      c.trace).mono fun _ h => h.1.trans h.2
  · intro _
    refine ⟨b, d.cd.of_le (by exact_mod_cast p.n.le_succ), d.neg, bp _, fun _ => b₀, ?_⟩
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hu.2)] with _ l using right l

/-- Reduction to crown problems. -/
lemma of_crowns
    (h : ∀ δ C, p.Window δ C → ∀ u, p.Label u → ∃ F, p.Crown (C + 2) u F) :
    ∃ F : DN, F.Interior p.W.p p.J p.n p.a p.L p.T p.X := by
  obtain ⟨δ, C, win⟩ := p.window
  rcases p.cut.nonneg.eq_or_lt with ha | ha
  · obtain ⟨r, hr, t⟩ := p.tail ha.symm win (show C ≤ C + 2 by linarith)
    obtain ⟨u, hu⟩ := nonempty_Ioo.mpr hr.2
    obtain ⟨F, c⟩ := h δ C win u (p.past_label ha.symm
      ⟨p.L_pos.le.trans (hr.1.trans hu.1.le), hu.2⟩)
    exact p.attach hr hu (fun v hv => (t v hv).2) (t u hu).1 c
  · obtain ⟨F, c⟩ := h δ C win (-p.a) (p.cut_label ⟨le_rfl, p.cut.gap.le⟩)
    exact ⟨F, p.interior (fun _ => c.below)
      (fun t ht => c.good t ⟨ht.lower, ht.future ha⟩) c.divider c.trace
      (fun e => (ha.ne' e).elim)⟩

end Data

/-!
# Interior completion through Scri

Finish the cap interior, cf. CLK S8c,d. The radial continuation through
reciprocal radius zero is in an affine chart on finite ranges (one signed
range will suffice). Here we construct the new Lens around Scri, connecting
this solution to the body by agreement of evolutions.
-/

namespace Data

variable (p : Data)

/-- Continued pulse in a signed rectangle. `A` beyond the populated range
in affine coordinate, so points past that are dark in a neighborhood. -/
structure Range where
  pulse : Pulse
  mass : ℝ × ℝ → ℝ
  I : Set ℝ
  J : Set ℝ
  A : ℝ
  lo : ℝ
  hi : ℝ
  gap : -A < lo
  below : hi < 0
  open_I : IsOpen I
  open_J : IsOpen J
  conn : IsPreconnected I
  origin : ((0, 0) : ℝ × ℝ) ∈ I ×ˢ J
  smooth {z} : z ∈ I ×ˢ J → SmoothPulse pulse p.N mass z
  out {z} : z ∈ I ×ˢ J → 0 < pulse.K pulse.R z
  scri {y} : y ∈ J → pulse.R (0, y) = 0
  divider {x} : x ∈ I → pulse.q (x, 0) = 0 ∧ pulse.R (x, 0) = x
  dark {z} : z ∈ I ×ˢ J → z.2 ∉ Icc lo hi → Dark pulse z
  same {z} : z ∈ I ×ˢ J → 0 < z.1 → pulse.Same p.bar z z
  safe {z} : z ∈ I ×ˢ J → 0 < z.1 → p.old z ∈ p.U

/-! ## Short final flights -/

namespace Range

variable {p : Data} (r : p.Range)

abbrev K := ode (r.I ×ˢ r.J) r.pulse.q

lemma good : r.K.Good :=
  ode_good (r.open_I.prod r.open_J) fun _ m => OdeAt.of_contDiffAt
    ((r.smooth m).base.cd_q.of_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr p.N0))

lemma short {B : ℝ} (h : Icc (-B) 0 ⊆ r.J) :
    ∀ᶠ x in 𝓝 0, ∀ y ∈ Icc (-B) 0, r.K.Lives x y 0 := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy => ?_
  exact (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)).eventually
    (r.good.isOpen_flowSet.mem_nhds (show ((0 : ℝ), y, (0 : ℝ)) ∈ r.K.flowSet from
      r.good.lives_refl ⟨r.origin.1, h hy⟩))

end Range

/-- One final chart; changeover at a fixed v. -/
structure Cap extends p.Range where
  v₀ : ℝ
  late : v₀ ∈ Ioo p.L p.T

namespace Cap

variable {p : Data} (c : p.Cap)
variable {u v : ℝ}

abbrev x₀ := p.X c.v₀
abbrev s₀ := p.σ c.v₀

/-- Seed in affine coordinate. -/
def start (u : ℝ) := p.eta c.s₀ (p.family.Y (u, c.s₀))

def family : Family where
  n := p.N
  U := c.I ×ˢ c.J
  q := c.pulse.q
  seed u := (c.x₀, c.start u)
  hn := p.N'
  good := c.good
  cd := fun _ m => c.good.contDiffAt_flowMap m
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr p.N0) (by simp)
    (fun _ h => (c.smooth (c.good.finish (c.good.uIcc_life m h))).base.cd_q)

lemma s_le : c.s₀ ≤ p.S := p.late_time (Ioo_subset_Ico_self c.late)
lemma sx : p.x c.s₀ = c.x₀ := (p.σ_x (Ioo_subset_Ico_self c.late)).self_of_nhds.symm

/-- A label successfully makes the transition and reaches x = 0. -/
structure Reach (u : ℝ) : Prop where
  tr : p.family.Transverse u
  here : p.family.Live u c.s₀
  there : c.family.Live u 0

lemma transverse (h : c.Reach u) : c.family.Transverse u := by
  obtain ⟨d, _⟩ := p.family.local_Y h.tr h.here
  have w := p.w_pos c.s_le
  have Y : ContDiffAt ℝ p.N (fun u => p.family.Y (u, c.s₀)) u :=
    d.comp (f := fun u => (u, c.s₀)) u (contDiffAt_id.prodMk contDiffAt_const)
  have a : ContDiffAt ℝ p.N c.start u :=
    (Y.sub contDiffAt_const).div contDiffAt_const w.ne'
  refine ⟨fun _ => c.x₀, c.start, contDiffAt_const, a, ?_, ?_⟩
  · rw [deriv_const, mul_zero]
    exact (((hasDerivAt_du (d.differentiableAt p.N')).sub_const _).div_const _).deriv.trans_lt
      (div_neg_of_neg_of_pos (p.family.du_neg h.tr h.here) w)
  · have m : (c.x₀, c.start u) ∈ c.I ×ˢ c.J := c.good.start h.there
    filter_upwards [a.continuousAt.eventually (c.open_J.mem_nhds m.2)] with t ht
    exact ⟨c.good.lives_refl ⟨m.1, ht⟩, c.family.seed_eq t⟩

/-! ## Compatibility on the positive side

We check this for flights from *any* label that is live at both ends
(where each end is tested in just one of the two charts), to get
open agreement around the Scri segment.
-/

def path (u s : ℝ) := (p.x s, c.family.Y (u, p.x s))
def track (u s : ℝ) := (p.old (c.path u s)).2

lemma old_eq (u : ℝ) {s : ℝ} (h : s ≤ p.S) :
    p.old (c.path u s) = (s, c.track u s) :=
  Prod.ext (p.time_x h) rfl

lemma track_start (u : ℝ) : c.track u c.s₀ = p.family.Y (u, c.s₀) := by
  have e : c.family.Y (u, p.x c.s₀) = c.start u := by rw [c.sx]; exact c.family.seed_eq u
  simp only [track, old, path, speed, e, p.time_x c.s_le, start, eta]
  rw [mul_div_cancel₀ _ (p.w_pos c.s_le).ne', add_sub_cancel]

lemma track' {s : ℝ} (h : s ≤ p.S) (m : p.x s ∈ p.rangeX) (l : c.family.Live u (p.x s)) :
    (s, c.track u s) ∈ p.U ∧ HasDerivAt (c.track u) (p.pulse.q (s, c.track u s)) s := by
  have n : c.path u s ∈ c.I ×ˢ c.J := c.family.mem l
  rw [← c.old_eq u h]
  refine ⟨c.safe n m.1, ?_⟩
  have x : HasDerivAt p.x (p.speed (p.x s)) s := by rw [speed, p.time_x h]; exact p.x' h
  have y : HasDerivAt (fun s => c.family.Y (u, p.x s))
      (p.speed (p.x s) * (p.bar.q (c.path u s) + 0 / 2)) s := by
    rw [← (c.same n m.1).q_eq, zero_div, add_zero, mul_comm]
    exact (c.family.derivAt l).comp _ x
  have d := p.path_old (γ := c.path u) (u := 0) m (x.prodMk y)
  rw [mul_zero, zero_div, add_zero] at d
  exact d.snd

lemma track_sol {s : ℝ} (h : s ≤ c.s₀) (l : c.family.Live u (p.x s)) :
    p.K.Sol (c.track u) (Icc s c.s₀) := by
  intro t ht
  have e := ht.2.trans c.s_le
  have left := p.mono_x.monotoneOn (show s ≤ p.S from h.trans c.s_le) e ht.1
  have right := (p.mono_x.monotoneOn e c.s_le ht.2).trans c.sx.le
  have k : c.family.Live u (p.x t) :=
    c.good.uIcc_life l (show p.x t ∈ uIcc c.x₀ (p.x s) from
      mem_uIcc.mpr (Or.inr ⟨left, right⟩))
  obtain ⟨a, d⟩ := c.track' e ⟨p.x_pos e, right.trans_lt (p.X_mem c.late).2⟩ k
  exact ⟨a, d.hasDerivWithinAt⟩

def lens : Lens := ⟨c.pulse, c.mass, p.X, c.family.label p.X⟩

lemma match_old (a : p.family.Live u c.s₀) (m : v ∈ Ioo c.v₀ p.T)
    (l : c.family.Live u (p.X v)) :
    p.old (c.lens.coords (u, v)) = (p.σ v, p.bodyY (u, v)) := by
  have v' : v ∈ Ico p.L p.T := ⟨(c.late.1.trans m.1).le, m.2⟩
  have e : p.X v = p.x (p.σ v) := (p.σ_x v').self_of_nhds
  have h : p.σ v ≤ c.s₀ :=
    (p.σ_anti (p.late (Ioo_subset_Ico_self c.late)) (p.late v') m.1).le
  rw [e] at l
  have k := c.track_sol h l
  have i := left_mem_Icc.mpr h
  have j := right_mem_Icc.mpr h
  have lv := p.good.lives_of_sol isPreconnected_Icc k j i
  have eq := p.good.eq_of_sol isPreconnected_Icc k j i
  rw [c.track_start] at lv eq
  rw [show c.lens.coords (u, v) = c.path u (p.σ v) from by rw [path, ← e]; rfl,
    c.old_eq u (p.late_time v'), ← eq]
  exact Prod.ext rfl (p.family.go a lv).2.symm

variable {z : ℝ × ℝ}

def Match (z : ℝ × ℝ) := p.old (c.lens.coords z) = (p.σ z.2, p.bodyY z)

lemma match_du (g : c.lens.Good p.N z)
    (m : p.X z.2 ∈ p.rangeX) (e : ∀ᶠ t in 𝓝 z, c.Match t) :
    du p.bodyY z = p.speed (p.X z.2) * du c.lens.y z := by
  have eq : p.bodyY =ᶠ[𝓝 z] fun t => (p.old (c.lens.coords t)).2 :=
    e.mono fun _ e => (congrArg Prod.snd e).symm
  have d : ContDiffAt ℝ p.N p.bodyY z :=
    (((p.old_cd (t := c.lens.coords z) m).comp _ g.cd).snd).congr_of_eventuallyEq eq
  exact (hasDerivAt_du (d.differentiableAt p.N')).unique
    ((((hasDerivAt_du (g.cd_y.differentiableAt p.N')).const_mul _).const_add
      (p.y₀ (p.time (p.X z.2)))).congr_of_eventuallyEq
      ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually eq))

lemma match_dn (g : c.lens.Good p.N z)
    (t : c.lens.coords z ∈ c.I ×ˢ c.J)
    (v : z.2 ∈ Ioo p.L p.T) (e : ∀ᶠ t in 𝓝 z, c.Match t) :
    p.body z = c.lens.dn z := by
  have m := p.X_mem v
  have v' := Ioo_subset_Ico_self v
  have w := p.speed_pos m
  have x : deriv p.X z.2 = p.speed (p.X z.2) * deriv p.σ z.2 := by
    rw [speed, ← p.σ_time v.1.le]
    exact (((p.x' (p.late_time v')).comp _ (p.σ_down (p.late v')).derivAt).congr_of_eventuallyEq
      (p.σ_x v')).deriv
  have s := c.same t m.1
  have a : p.old (c.lens.coords z) = p.lens.coords z := e.self_of_nhds
  apply Pixel.ext
  · change deriv p.σ _ * du p.bodyY _ = deriv p.X _ * _
    rw [c.match_du g m e, x]
    ring
  · exact ((congrArg p.pulse.R a).symm.trans s.R_eq.symm)
  · ext j
    change p.pulse.f (p.lens.coords z) (-2 * j / deriv p.σ z.2) =
      c.pulse.f (c.lens.coords z) (-2 * j / deriv p.X z.2)
    rw [s.f_eq, p.bar_f m, a, x]
    suffices -2 * j / deriv p.σ z.2 =
        p.speed (p.X z.2) * (-2 * j / (p.speed (p.X z.2) * deriv p.σ z.2)) from
      congrArg (p.pulse.f _) this
    field_simp

/-! ## Germs at Scri -/

def glued : DN := fun z => if z.2 < p.T then p.body z else c.lens.dn z

structure Germ (z : ℝ × ℝ) : Prop where
  mem : c.lens.coords z ∈ c.I ×ˢ c.J
  good : c.lens.Good p.N z
  eq : c.glued z = c.lens.dn z
  eta : z.2 < p.T → p.eta (p.σ z.2) (p.bodyY z) = c.lens.y z

lemma germ (h : c.Reach u) : ∀ᶠ z in 𝓝 (u, p.T), c.Germ z := by
  have chart : ∀ᶠ z in 𝓝 (u, p.T), c.family.Coord p.X z :=
    c.family.chart (c.transverse h) (by simpa only [p.trace.at_T] using h.there)
      (p.down_X (right_mem_Icc.mpr p.trace.gap.le))
  have pos : ∀ᶠ z in 𝓝 (u, p.T), c.v₀ < z.2 :=
    continuousAt_snd.eventually (lt_mem_nhds c.late.2)
  have e : ∀ᶠ z in 𝓝 (u, p.T), z.2 < p.T → c.Match z := by
    filter_upwards [chart, pos, (continuousAt_fst.prodMk_nhds tendsto_const_nhds).eventually
      (p.family.local_Y h.tr h.here).2] with z k l a t using
      c.match_old a ⟨l, t⟩ k.live
  filter_upwards [chart, pos, e.eventually_nhds] with z k l e
  have m : c.lens.coords z ∈ c.I ×ˢ c.J := c.family.mem k.live
  have g : c.lens.Good p.N z := ⟨k.down.cd, k.cd, k.down.neg, k.neg, k.flow, c.smooth m⟩
  by_cases t : z.2 < p.T
  · have v : z.2 ∈ Ioo p.L p.T := ⟨c.late.1.trans l, t⟩
    have a := e.self_of_nhds t
    unfold Match at a
    refine ⟨m, g, (ite_eq_left t).trans (c.match_dn g m v ?_), fun _ => ?_⟩
    · filter_upwards [e, continuousAt_snd.eventually (gt_mem_nhds t)]
        with _ e t using e t
    · simpa only [a] using! p.eta_old (t := c.lens.coords z) (p.X_mem v)
  · exact ⟨m, g, ite_eq_right t, fun l => (t l).elim⟩

lemma eq (h : c.Reach u) : c.glued =ᶠ[𝓝 (u, p.T)] c.lens.dn :=
  (c.germ h).mono fun _ => Germ.eq

lemma presents (h : c.Reach u) : c.lens.Presents p.n c.glued (u, p.T) := by
  refine ⟨c.eq h, ?_⟩
  filter_upwards [c.germ h] with z h
  have g := h.good
  have s := g.smooth
  exact ⟨g.cd_s.of_le p.nN', g.cd_y.of_le p.nN', g.neg, g.du_neg, g.flow,
    s.base.mono p.nN, s.law, s.cd_mass.of_le p.nN', fun a =>
      ⟨(s.signed a).1.mono p.nN, (s.signed a).2⟩⟩

lemma good_scri (h : c.Reach u) : c.glued.Good p.n p.T (u, p.T) := by
  have m := (c.germ h).self_of_nhds
  have g := m.good
  refine DN.Good.congr ?_ (c.eq h)
  refine ⟨⟨?_, Or.inl ⟨_, (c.presents h).congr (c.eq h).symm⟩⟩, fun l => (lt_irrefl _ l).elim, ?_⟩
  · exact ((hasDerivAt_dv (g.cd_ρ.differentiableAt p.N')).unique
      (g.d_K p.N0 (g.smooth.base.cd_R.differentiableAt p.N'))).trans_lt
        (mul_neg_of_neg_of_pos g.neg (c.out m.mem))
  · filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (c.germ h)]
      with t e _
    change c.pulse.R (p.X p.T, _) = _
    rw [p.trace.at_T]
    exact c.scri e.mem.2

lemma quiet (h : c.Reach u) (m : c.lens.y (u, p.T) ∉ Icc c.lo c.hi) :
    ∀ᶠ z in 𝓝 (u, p.T), c.glued.φ z = 0 := by
  have y := (c.germ h).self_of_nhds.good.cd_y.continuousAt
  filter_upwards [c.germ h, DN.eq_φ (c.eq h),
    y.eventually (isClosed_Icc.isOpen_compl.mem_nhds m)] with z h e n using
      e.trans (h.good.dark_iff.mpr (c.dark h.mem n))

lemma zero_sol : c.K.Sol (fun _ => 0) c.I :=
  fun _ x => ⟨⟨x, c.origin.2⟩, ((hasDerivAt_const _ 0).congr_deriv
    (c.divider x).1.symm).hasDerivWithinAt⟩

lemma divider_y (h : c.Reach (-p.L)) (m : p.X v ∈ c.I) :
    c.lens.y (-p.L, v) = 0 := by
  change c.K.flow c.x₀ (c.start (-p.L)) (p.X v) = 0
  rw [show c.start (-p.L) = 0 by simp [start, p.divider_y, eta]]
  exact c.good.eq_of_sol c.conn c.zero_sol (c.good.start h.there).1 m

lemma crown (l : -p.L ≤ u) (h : ∀ t ∈ Icc (-p.L) u, c.Reach t) :
    p.Crown c.A u c.glued := by
  have a := h _ (left_mem_Icc.mpr l)
  have b := h _ (right_mem_Icc.mpr l)
  have m := (c.germ b).self_of_nhds.good
  refine ⟨fun t => ite_eq_left t, fun _ l => c.good_scri (h _ l), ?_, c.quiet a ?_, ?_, ?_⟩
  · exact (m.cd_ρ.congr_of_eventuallyEq (DN.eq_ρ (c.eq b))).of_le
      (by exact_mod_cast (show p.n + 1 ≤ p.N by unfold N; omega))
  · rw [c.divider_y a (c.germ a).self_of_nhds.mem.1]
    exact fun l => c.below.not_ge l.2
  · filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (c.germ a)]
      with v e
    simp only [id] at e
    rw [DN.ρ, e.eq]
    change c.pulse.R (p.X v, c.lens.y _) = _
    rw [c.divider_y a e.mem.1]
    exact (c.divider e.mem.1).2
  · intro far
    have n : c.lens.y (u, p.T) ≤ -c.A := by
      have t : Tendsto (fun v => (u, v)) (𝓝[<] p.T) (𝓝 (u, p.T)) :=
        tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
      apply le_of_tendsto (m.cd_y.continuousAt.tendsto.comp t)
      filter_upwards [t.eventually (c.germ b), far, self_mem_nhdsWithin]
        with v e l lt using (e.eta lt).ge.trans l.le
    exact c.quiet b (fun h => (n.trans_lt c.gap).not_ge h.1)

end Cap

lemma Range.crown (r : p.Range) {u B : ℝ} (l : p.Label u) (m : Icc (-B) 0 ⊆ r.J)
    (fit : ∀ᶠ v in 𝓝[<] p.T, ∀ t ∈ Icc (-p.L) u,
      p.eta (p.σ v) (p.family.Y (t, p.σ v)) ∈ Icc (-B) 0) :
    ∃ F, p.Crown r.A u F := by
  obtain ⟨v, f, late, lt, k⟩ := (fit.and ((eventually_mem_set.mpr (Ioo_mem_nhdsLT p.trace.gap)).and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT l.upper)).and
      ((p.X_T.mono_right nhdsWithin_le_nhds).eventually (r.short m))))).exists
  let c : p.Cap := ⟨r, v, late⟩
  refine ⟨_, c.crown l.lower fun t ht => ⟨p.transverse (l.mono ht), ?_, k _ (f t ht)⟩⟩
  exact (p.late_visit (l.mono ht) (Ioo_subset_Ico_self late) (ht.2.trans_lt lt.1)).1

/-! ## Using the continuation theorem in affine coordinates -/

lemma input {δ C L h : ℝ} (pos : 0 < L)
    (s : ∀ x ∈ Ioo 0 h, ∀ y, |y| < L → p.Safe δ C (x, y)) :
    Cross.Input p.bar p.N L h (-C) (-δ) p.mass (p.lip + C ^ 2 + 1) := by
  have lip := p.lip_pos
  have big := sq_nonneg C
  have a := fun x m => p.bar_center (s x m 0 (by simpa)).x
  exact {
    regular := fun m l => p.bar_regular (s _ m _ l).x (s _ m _ l).old
    along := fun m l => p.bar_along (s _ m _ l).x (s _ m _ l).old
    bound := fun m l => (s _ m _ l).bound.trans (by linarith)
    support := fun m l u n =>
      have g := ((s _ m _ l).gas u n).2
      ⟨g.1, g.2.trans_lt (by linarith)⟩
    band := fun m l n => ((s _ m _ l).gas _ n).1
    q := fun m => (a _ m).2.2.2.1
    k := fun m => (a _ m).2.2.2.2
    R := fun m => (a _ m).1
    l := fun m => (a _ m).2.1.trans (by ring)
    P := fun m => (a _ m).2.2.1 }

variable [Cross.API]

lemma extend {δ C L : ℝ} (w : p.Window δ C) (l : C + 1 < L) :
    ∃ r : p.Range, r.A = C + 2 ∧ r.J = Ioo (-L) L := by
  have d := w.pos
  have dc := w.width
  have L0 : 0 < L := by linarith
  obtain ⟨h, h0, s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (p.safe w L)
  obtain ⟨b, hb, q, m, a⟩ := Cross.API.extend (low := -C - 1) (high := -δ / 2)
    (by unfold N; omega) h0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (p.input L0 (fun _ x _ y => s x _ (Ioo_subset_Icc_self (abs_lt.mp y))))
  have t := fun z (k : z ∈ Ioo (-b) b ×ˢ Ioo (-L) L) =>
    a _ _ (abs_lt.mpr k.1) (abs_lt.mpr k.2)
  have x := mem_Ioo.mpr ⟨neg_lt_zero.mpr hb.1, hb.1⟩
  have y := mem_Ioo.mpr ⟨neg_lt_zero.mpr L0, L0⟩
  refine ⟨{
    pulse := q
    mass := m
    I := Ioo (-b) b
    J := Ioo (-L) L
    A := C + 2
    lo := -C - 1
    hi := -δ / 2
    gap := by linarith
    below := by linarith
    open_I := isOpen_Ioo
    open_J := isOpen_Ioo
    conn := isPreconnected_Ioo
    origin := ⟨x, y⟩
    smooth := fun k =>
      have e := t _ k
      ⟨e.base, e.law, e.cd_mass, e.signed⟩
    out := fun k => (t _ k).pos
    scri := fun k => (t (0, _) ⟨x, k⟩).zero rfl
    divider := fun k =>
      have e := t (_, 0) ⟨k, y⟩
      ⟨e.q rfl, e.R rfl⟩
    dark := fun k outside _ => by_contra fun e => outside ((t _ k).band e)
    same := fun k => (t _ k).same
    safe := fun k pos =>
      (s ⟨pos, k.1.2.trans hb.2⟩ _ (Ioo_subset_Icc_self k.2)).old }, rfl, rfl⟩

/-- Finish on any strip/cut data. -/
lemma fill : ∃ F : DN, F.Interior p.W.p p.J p.n p.a p.L p.T p.X := by
  refine p.of_crowns fun δ C w u l => ?_
  obtain ⟨B, fit⟩ := p.labels_fit l
  obtain ⟨L, h⟩ := exists_gt (max B (C + 1))
  obtain ⟨b, c⟩ := max_lt_iff.mp h
  obtain ⟨r, a, j⟩ := p.extend w c
  have pos : 0 < L := by linarith [w.pos, w.width]
  rw [← a]
  exact r.crown p l (by
    rw [j]
    exact fun _ m => ⟨(neg_lt_neg b).trans_le m.1, m.2.trans_lt pos⟩) fit

end Data

/-- The interior step of the cap construction. -/
public theorem solution [Cross.API] : ScriAPI where
  fill := by
    intro W J n a L T X hn strip cut trace
    obtain ⟨l, r, c, M, early⟩ := strip.early
    exact Data.fill ⟨W, J, n, a, L, T, X, l, r, c, M, hn, strip, early, cut, trace⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Caps.Scri.solution

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Scri
