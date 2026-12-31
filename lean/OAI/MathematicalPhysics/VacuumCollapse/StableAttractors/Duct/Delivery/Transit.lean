module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.Delivery.Exact
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysFlagAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI

/-!
# Clear-aperture transmission as matrix ODE

* `Transit`: common wrapper converting clear-aperture matrix ODE
  identities to generic Ode.prop results and estimates
* Full system: composition, qualitative regularity, and short estimates
* X, C systems: sharp long estimates, separately after stripping gain
* Normalization and factorization to reduce mixed-endpoint caps to labels
* Sharp label propagation via triangular variation of constants
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.Delivery

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open ER Fourth Ep
open scoped Matrix Matrix.Norms.Elementwise
open Set Filter Topology
open scoped EstAuto

open scoped Dominance Est VDom

/-! ## Plumbing -/

abbrev Sq (ι : Type) := Matrix ι ι ℝ
abbrev Propagator (ι : Type) := ℝ → ℝ → X 3 → Sq ι

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Interpret a matrix as a continuous linear endomorphism. -/
def op : Sq ι ≃L[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

lemma op_mul (A B : Sq ι) : op (A * B) = (op A).comp (op B) := by
  apply ContinuousLinearMap.ext
  intro w
  exact (Matrix.mulVec_mulVec w A B).symm

lemma mulVec_deriv {P : ℝ → Sq ι} {A : Sq ι} {t : ℝ}
    (h : HasDerivAt P (A * P t) t) (w : ι → ℝ) :
    HasDerivAt (fun r => P r *ᵥ w) (A *ᵥ (P t *ᵥ w)) t := by
  rw [Matrix.mulVec_mulVec]
  exact (op.toContinuousLinearMap.flip w).hasFDerivAt.comp_hasDerivAt _ h

/-- Uncurry; inputs start and end clocks followed by labels. -/
def read (P : Propagator ι) (p : Triple) := P p.1 p.2.1 p.2.2

variable [Epoch] {d : ℋ Duct} {s : ℋ Frozen} {g : ℋ TenF}
    {u v : ℋ ℝ} {x : ℋ (X 3)}

section
variable {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F]
  {p q : ℋ (E × F)}

/-- Immediate neighborhood: enough to invoke pointwise results, since a
closed-ball move from any `Here` point stays in `Here`. -/
private def Near (d : ℋ Duct) (p q : ℋ E) := Ev (dist p q ≤ |d.radius|)

/-- Turn pointwise laws on the aperture into germ laws. -/
private lemma nearby (h : Delivery d s g) {P : ℋ (E → Prop)} {p : ℋ E}
    (hp : ∀ q : ℋ E, Near d q p → Ev (P q)) :
    Ev (∀ᶠ q in 𝓝 p, P q) := by
  have H : Ev (∀ q, dist q p ≤ |d.radius| → P q) :=
    Ev.forall_iff.mpr fun q => Ev.imp_iff.mpr (hp q)
  evt [h.clear.pos, H] with pos eq
  filter_upwards [Metric.closedBall_mem_nhds p (abs_pos.mpr pos.ne')] using eq

private lemma nearer (h : Delivery d s g) {P Q : ℋ (E → Prop)} {p : ℋ E}
    (hq : Ev (∀ᶠ q in 𝓝 p, Q q)) (hp : ∀ q : ℋ E, Near d q p → Ev (Q q → P q)) :
    Ev (∀ᶠ q in 𝓝 p, P q) := by
  evt [hq, h.nearby (P := fun q => Q q → P q) hp] with hq' hp'
  exact hq'.mp hp'

omit [Epoch]
private lemma Near.fst (h : Near d p q) : Near d p.1 q.1 :=
  h.mono fun e => (le_max_left ..).trans e

private lemma Near.snd (h : Near d p q) : Near d p.2 q.2 :=
  h.mono fun e => (le_max_right ..).trans e

private lemma Near.withTime {z : ℋ (X 3)} (hx : Near d z x) (hu : Here d (X.cons u x))
    (hv : Near d v u) : Here d (X.cons v z) := by
  refine hu.add (Gauge.Dom.of_le ?_)
  unfold Near at hx hv
  evt [hx, hv] with e e'
  rw [← X.cons_sub, X.norm_cons, ← dist_eq_norm, ← dist_eq_norm]
  exact max_le e' e

private lemma Near.sameTime {z : ℋ (X 3)} (hx : Near d z x) (hu : Here d (X.cons u x)) :
    Here d (X.cons u z) :=
  hx.withTime hu (Ev.all (by simp))

end

omit [Epoch] in
/-- Route caps through an added constant clock coordinate. -/
private lemma freeze {E F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
    {p : ℋ E} {c : ℋ (ι → ℝ)} {d : ℋ (κ → ℝ)} {f : ℋ (E → F)} {t : ℝ}
    (b : ℋ ℝ) (h : K.g.Fits ⊤ f p c d) :
    K.g.Fits ⊤ (fun q => (b, f q)) p c (Sum.elim (τ t) d) :=
  (Gauge.Fits.const b).prodMk h

/-! ## Matrix ODE on the clear aperture -/

/-- A joint hypothesis for any of our propagators `P`. It requires
smooth generator `A` (per unit clock) and that each column follows it.
`_h` carries the positive radius needed later. -/
structure Transit (_h : Delivery d s g) (A : ℋ (X 4 → Sq ι)) (P : ℋ (Propagator ι)) : Prop where
  reg {q : ℋ (X 4)} : Here d q → UCAt ⊤ A q
  self {u : ℋ ℝ} {x : ℋ (X 3)} : Here d (X.cons u x) → Ev (P u u x = 1)
  law {u v : ℋ ℝ} {x : ℋ (X 3)} :
    Here d (X.cons u x) → Here d (X.cons v x) →
    Ev (∀ r ∈ uIcc u v, ∀ w, HasDerivWithinAt (fun t => P u t x *ᵥ w)
      (A (X.cons r x) *ᵥ (P u r x *ᵥ w)) (uIcc u v) r)

private lemma windows (h : Delivery d s g)
    (hu : Here d (X.cons u x)) (hv : Here d (X.cons v x)) :
    Ev (∀ r ∈ uIcc u v, Window d s g u r x) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hr => h.window hu (between hu hv hr)

/-- Full propagation: the hypothesis by the exact divergence calculation. -/
lemma transit (h : Delivery d s g) (k : Shape) : Transit h (d.gen k s g) (d.prop k s g) where
  reg hq := h.gen_uc hq k
  self hu := (h.perfect hu).mono fun hp => hp.prop_self k
  law hu hv :=
    (h.windows hu hv).mono fun e r hr w =>
      (mulVec_deriv ((e r hr).prop_deriv k) w).hasDerivWithinAt

/-- Subsidiary propagation _stripped_ of gain: by the individual ray ODE. -/
lemma Wide.side {t y : ℝ} (H : Wide d s g t y) (j : Side) :
    Transit H.toDelivery (j.G d s g) (j.P d s g) where
  reg hq := (H.G_sym hq j).uc
  self hu := (H.perfect hu).mono fun hp => j.self hp
  law hu hv := by
    evt [H.windows hu hv, H.maps hu hv] with he hm
    exact j.deriv he hm

def rhs (A : X 4 → Sq ι) (x : X 3) (r : ℝ) := op (A (X.cons r x))

namespace Transit

variable {h : Delivery d s g} {A : ℋ (X 4 → Sq ι)} {P : ℋ (Propagator ι)}
    (T : Transit h A P) (hu : Here d (X.cons u x)) (hv : Here d (X.cons v x))
include T hu hv

lemma reg_interval (n : ℕ) :
    Ev (∀ r ∈ uIcc u v, CAt n (Function.uncurry (rhs A)) (x, r)) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro r hr
  refine ((T.reg (between hu hv hr)).clm op.toContinuousLinearMap n le_top).mono fun ha => ?_
  exact ha.comp (f := fun z : X 3 × ℝ => X.cons z.2 z.1) (x, r)
    (X.contDiff_cons.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt

lemma coeff : Ev (Ode.Coeff (rhs A x) u v) := by
  refine (T.reg_interval hu hv 0).mono fun ha r hr => ?_
  exact (ha r hr).comp (f := fun t => (x, t)) _ (by fun_prop)

/-- Columnwise uniqueness now identifies this propagator with generic ODE. -/
lemma eq : Ev (op (P u v x) = Ode.prop (rhs A x) u v) := by
  evt [T.coeff hu hv, T.self hu, T.law hu hv] with hc hs hl
  apply ContinuousLinearMap.ext
  intro w
  have e := hc.eq_prop_apply (f := fun t => P u t x *ᵥ w) (fun r hr => hl r hr w)
  rw [hs, Matrix.one_mulVec] at e
  exact e

lemma mul {w : ℋ ℝ} (hw : Here d (X.cons w x)) :
    Ev (P v w x * P u v x = P u w x) := by
  evt [T.coeff hu hv, T.coeff hv hw, T.eq hu hv, T.eq hv hw, T.eq hu hw]
    with c d' uv vw uw
  apply op.injective
  rw [op_mul, uv, vw, uw]
  exact c.prop_trans d'

/-- Strengthen the identification to allow taking arbitrary derivatives. -/
lemma germ :
    Ev (read P =ᶠ[𝓝 (u, v, x)] (fun p => op.symm (Ode.prop (rhs A p.2.2) p.1 p.2.1))) :=
  h.nearby fun p n => (T.eq (n.snd.snd.withTime hu n.fst)
    (n.snd.snd.withTime hv n.snd.fst)).mono fun e => by
      dsimp only
      rw [← e]
      exact (op.symm_apply_apply _).symm

lemma uc : UCAt ⊤ (read P) (u, v, x) := by
  refine UCAt.congr ?_ (T.germ hu hv)
  intro n _
  refine (T.reg_interval hu hv n).mono fun e => ?_
  have a := (Ode.contDiffAt_prop_param e).comp
    (f := fun p : Triple => (p.2.2, p.1, p.2.1)) (u, v, x) (by fun_prop)
  exact (op.symm.contDiff.contDiffAt.comp _ a :)

lemma deriv_start : Ev (HasDerivAt (fun b => P b v x) (-(P u v x * A (X.cons u x))) u) := by
  evt [T.coeff hu hv, T.eq hu hv, T.germ hu hv] with hc he hg
  rw [← op.symm_apply_apply (-_), map_neg, op_mul, he]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (hg.comp_tendsto
    (show ContinuousAt (fun b => (b, v, x)) u by fun_prop))
  exact (op.symm.hasFDerivAt.comp_hasDerivAt u hc.hasDerivAt_left :)

/-- Cap propagation criterion: generator costs `m`; length × `m` subpower.
_assume_ the weighted bound on the propagator itself, on every oriented
subinterval. Then it satisfies this bound even with derivatives. -/
lemma sym {t y : ℝ} (m : ℋ ℝ) (w : ℋ (ℝ → ℝ))
    (hm : K.g.Dom ((v-u)*m) 1) (hmt : K.g.Dom m (K.val ^ t))
    (hw : Ev (∀ r ∈ uIcc u v, w r ≠ 0))
    (ha : ∀ r : ℋ ℝ, Ev (r ∈ uIcc u v) → K.g.Sym ⊤ A (X.cons r x) (cap t y) m)
    (hp : ∀ r : ℋ ℝ, Ev (r ∈ uIcc u v) → ∀ b : ℋ ℝ, Ev (b ∈ uIcc u r) →
      K.g.Dom (P b r x) (w r / w b)) :
    K.g.Sym ⊤ (read P) (u, v, x) (cap3 t t y) (w v / w u) := by
  have h' : K.g.Sym ⊤ (fun z => Ode.prop (rhs A z.1) z.2.1 z.2.2)
      (x, u, v) (Sum.elim (ρ y) (Sum.elim (τ t) (τ t))) (w v / w u) := by
    refine Ode.sym_prop (τ := fun _ => K.val ^ t) (m := ⊤) (.const hm) hw ?_ ?_
    · intro r hr b hb
      have h'r := between hu hv hr
      exact ((hp _ hr _ hb).clm op.toContinuousLinearMap).congr
        (T.eq (between hu h'r hb) h'r)
    · intro r hr
      have H := (ha r hr).clm op.toContinuousLinearMap
      have z := port (x, r) (Sum.elim (ρ y) (τ t))
      refine ⟨(route z.snd z.fst).postSym (H.mono hmt), ?_⟩
      exact (route (.const r) (port x (ρ y))).postDrift H.drift
  have z := port (u, v, x) (cap3 t t y)
  exact (((z.snd.snd.prodMk (z.fst.prodMk z.snd.fst)).postSym h').clm
    op.symm.toContinuousLinearMap).congr (T.germ hu hv)

/-- Cruder Gronwall criterion if we have total mass of generator bounded
in ordinary sense: don't need even orient subintervals. -/
private lemma bounded {w : ℋ (ℝ → ℝ)} (hw : Ode.Mass ordinary w u v)
    (hg : ∀ r : ℋ ℝ, Ev (r ∈ uIcc u v) → ordinary.Dom (A (X.cons r x)) (w r))
    {a b : ℋ ℝ} (ha : Ev (a ∈ uIcc u v)) (hb : Ev (b ∈ uIcc u v)) :
    K.g.Dom (P a b x) 1 := by
  have hm := hw.dom_prop (T.coeff hu hv)
    (fun r hr => (hg r hr).clm op.toContinuousLinearMap) ha hb
  exact (hm.of_ordinary.clm op.symm.toContinuousLinearMap).congr
    ((T.germ (between hu hv ha) (between hu hv hb)).mono fun e => e.self_of_nhds.symm)

end Transit

section
omit [Epoch] [DecidableEq ι]

variable {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E κ]
    {p : ℋ E} {c : ℋ (κ → ℝ)} {a b : ℋ ℝ} {A B : ℋ (E → Sq ι)}
    {w : ℋ (E → ι → ℝ)}

lemma mm (ha : K.g.Sym ⊤ A p c a) (hb : K.g.Sym ⊤ B p c b) :
    K.g.Sym ⊤ (fun z => A z * B z) p c (a*b) := by
  refine matrix_sym fun i j => ?_
  simp only [Matrix.mul_apply]
  est [entry ha, entry hb]

lemma mv (ha : K.g.Sym ⊤ A p c a) (hb : K.g.Sym ⊤ w p c b) :
    K.g.Sym ⊤ (fun z => A z *ᵥ w z) p c (a*b) := by
  apply Gauge.Sym.pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  est [entry ha]

end

/-! ## Short estimates -/

variable {t y : ℝ}

/-- Short estimates: generator costs `K^t`, interval shorter than `K^(-t)`. -/
lemma short (h : Delivery d s g) (hu : Here d (X.cons u x)) (hv : Here d (X.cons v x))
    (hy : 0.81 * a ≤ y) (ht : y ≤ t)
    (hs : ∀ r : ℋ ℝ, Ev (r ∈ uIcc u v) → Sound d (tensor g) (X.cons r x) t y)
    (hd : ¬ K.Lo (-t) (v-u)) (k : Shape) :
    K.g.Sym ⊤ (read (d.prop k s g)) (u, v, x) (cap3 t t y) 1 := by
  have gen (r : ℋ ℝ) (hr : Ev (r ∈ uIcc u v)) :=
    h.gen_sym' (between hu hv hr) (hs r hr) hy ht k
  obtain ⟨c, hc, len⟩ := Scale.not_lo_iff.mp hd
  obtain ⟨p, hp, hp'⟩ := exists_between (lt_neg.mp hc)
  have m : Ode.Mass ordinary (fun _ => K.val ^ p) u v := .const (by dominance only [len, hp'])
  simpa only [div_one] using (h.transit k).sym hu hv (K.val ^ t) (fun _ => 1)
    (by dominance only [hd]) .refl (.all fun _ _ => one_ne_zero) gen (fun r hr b hb => by
      simp only [div_one]
      exact (h.transit k).bounded hu hv m
        (fun z hz => by dominance only [(gen z hz).val, hp]) (Ode.mem_of_prefix hr hb) hr)

/-! ## Wide-aperture auxiliary estimates -/

/-- An admissible oriented subinterval: backward distance is at most ordinary. -/
structure Leg (d : ℋ Duct) (u v : ℋ ℝ) (x : ℋ (X 3)) : Prop where
  left : Here d (X.cons u x)
  right : Here d (X.cons v x)
  length : ∃ C : ℝ, Ev (u ≤ v + C)

omit [Epoch] in
lemma Leg.split (L : Leg d u v x) {r : ℋ ℝ} (hr : Ev (r ∈ uIcc u v)) :
    Leg d u r x ∧ Leg d r v x := by
  have h := between L.left L.right hr
  obtain ⟨C, e⟩ := L.length
  have t : Ev (u ≤ r + max C 0 ∧ r ≤ v + max C 0) := by
    evt [hr, e] with he eh
    rcases mem_uIcc.mp he with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨a.trans (le_add_of_nonneg_right (le_max_right ..)),
        b.trans (le_add_of_nonneg_right (le_max_right ..))⟩
    · exact ⟨eh.trans (add_le_add a (le_max_left ..)),
        (b.trans eh).trans (add_le_add_right (le_max_left ..) _)⟩
  exact ⟨⟨L.left, h, _, t.mono And.left⟩, ⟨h, L.right, _, t.mono And.right⟩⟩

private lemma lag_ord (hu : Here d (X.cons u x)) (h : Delivery d s g) :
    ordinary.Dom (d.cyl (X.cons u x) - u) 1 := by
  have a := (h.clear.sound hu).clock
  simp only [X.cons_zero] at a
  vdom [a]

namespace Wide

variable (H : Wide d s g t y) (L : Leg d u v x)
include H L

section
variable (back : Ev (v ≤ u))
include back

private lemma back_gap :
    ordinary.Dom (d.cyl (X.cons u x) - d.cyl (X.cons v x)) 1 := by
  obtain ⟨C, e⟩ := L.length
  vdom [back, e, lag_ord L.left H.toDelivery, lag_ord L.right H.toDelivery]

/-- Clock may run somewhat stretched/compressed, so it's ∫speed
we control absolutely on these back intervals. -/
private lemma back_mass : Ode.Mass ordinary (fun r => d.speed (X.cons r x)) v u := by
  have hw := H.windows L.right L.left
  have hi : Ev (IntervalIntegrable (fun r => d.speed (X.cons r x))
      MeasureTheory.volume v u) := by
    evt [hw] with hw'
    apply ContinuousOn.intervalIntegrable
    intro r hr
    have c : Continuous (fun t => X.cons t x) :=
      X.continuous_cons.comp (continuous_id.prodMk continuous_const)
    exact ((hw' r hr).right.speed.continuousAt.comp
      (f := fun t => X.cons t x) c.continuousAt).continuousWithinAt
  refine ⟨hi, (H.back_gap L back).congr ?_⟩
  evt [hw, hi, back] with hw' hi' le
  have e := Ode.ftc_uIcc (fun r hr => (hw' r hr).cyl_deriv.hasDerivWithinAt) hi'
  rw [intervalIntegral.integral_of_le le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← uIcc_of_le le] at e
  rw [← e]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun r hr =>
    (abs_of_pos (hw' r hr).right.ok.speed).symm

/-- Subsidiary generator bounded per _cylinder_ time. So its total
mass is bounded as well, and Gronwall applies. -/
private lemma backward (j : Side) : K.g.Dom (j.P d s g u v x) 1 := by
  refine (H.side j).bounded L.right L.left (H.back_mass L back) ?_
    (.all right_mem_uIcc) (.all left_mem_uIcc)
  intro r hr
  dsimp only [Side.G]
  dominance only [H.M_ord (between L.right L.left hr) j]

end

/-- Forward: pointwise bound by exact ray transmission (Exact). For
short backwards legs, this same bound holds by our Gronwall argument. -/
lemma decay (j : Side) : K.g.Dom (j.P d s g u v x) (Real.exp (-100*(v-u))) := by
  by_cases le : Ev (u ≤ v)
  · apply (H.forward L.left L.right le j).trans
    have mag := cyl_mag (H.sound L.left) (H.sound L.right) (-100)
    have e : Ev (Real.exp (-100 * (v - u)) * Real.exp (-100 * (u - v)) = 1) := by
      evt []
      rw [← Real.exp_add, ← mul_add, sub_add_sub_cancel, sub_self, mul_zero, Real.exp_zero]
    dominance only [mag, e]
  · have back : Ev (v ≤ u) := (Ev.not_iff.mpr le).mono fun e => (not_le.mp e).le
    apply (H.backward L back j).trans
    have e : Ev (1 ≤ Real.exp (-100*(v-u))) :=
      back.mono fun e => Real.one_le_exp_iff.mpr (by linarith only [e])
    dominance only [e]

/-- Thus subsidiary propagation with all cap derivatives. -/
lemma stripped (j : Side) :
    K.g.Sym ⊤ (read (j.P d s g)) (u, v, x) (cap3 t t y) (Real.exp (-100*(v-u))) := by
  simp_rw [mul_sub, Real.exp_sub]
  refine (H.side j).sym L.left L.right 1 (fun r => Real.exp (-100*r))
    (by dominance only [H.gap L.left L.right])
    (by dominance only [H.tpos]) ?_ ?_ ?_
  · evt []; exact fun _ _ => (Real.exp_pos _).ne'
  · exact fun r hr => H.G_sym (between L.left L.right hr) j
  · intro r hr b hb
    simpa only [mul_sub, Real.exp_sub] using H.decay (((L.split hr).1.split hb).2) j

end Wide

/-! ## Stripping the gain for the full system -/

/-- Propagator with gain stripped. On the subsidiary systems
this is just what we already controlled above (`Side.P`). -/
def T (d : Duct) (s : Frozen) (g : TenF) (k : Shape) : Propagator k.Idx :=
  fun u v x => (d.gain g u v x)⁻¹ • d.prop k s g u v x

section
open scoped EvRW

variable (h : Delivery d s g) (hu : Here d (X.cons u x))
include h hu

lemma T_self (k : Shape) : Ev (T d s g k u u x = 1) := by
  evt [h.perfect hu] with p
  simp [T, p.prop_self, p.gain_self]

variable (hv : Here d (X.cons v x))
include hv

lemma T_recover (k : Shape) :
    Ev (d.prop k s g u v x = d.gain g u v x • T d s g k u v x) := by
  evt [h.window hu hv] with w
  exact (smul_inv_smul₀ w.gain_pos.ne' _).symm

omit hv in
/-- Full cap estimates right at the diagonal (`u = v`). -/
lemma T_diag {t y : ℝ} (hy : 0.81 * a ≤ y) (ht : y ≤ t)
    (hs : Sound d (tensor g) (X.cons u x) t y) (k : Shape) :
    K.g.Sym ⊤ (read (T d s g k)) (u, u, x) (cap3 t t y) 1 := by
  have p := h.short hu hu hy ht (fun r hr => by
    have e : Ev (r = u) := by simpa using hr
    evrw [e]
    exact hs) (by simp_rw [sub_self]; dominance) k
  have ypos := ((mul_pos (by norm_num) apos).trans_le hy).le
  have g' := gain_sym' hs hs h hu hu ypos ht ht
  simp only [sub_self, Real.exp_zero] at g'
  have eq := (h.perfect hu).mono fun w => w.gain_self
  unfold read at p ⊢
  unfold T
  est
  all_goals try dsimp only
  all_goals dominance only [eq]

variable {w : ℋ ℝ} (hw : Here d (X.cons w x))
include hw

lemma T_comp (k : Shape) :
    Ev (T d s g k v w x * T d s g k u v x = T d s g k u w x) := by
  evt [(h.transit k).mul hu hv hw, h.perfect hu, h.perfect hv, h.perfect hw] with e a b c
  have gain_mul : d.gain g u v x * d.gain g v w x = d.gain g u w x := by
    dsimp only [gain]
    rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.sqrt_mul (div_nonneg a.flux.le b.flux.le),
      div_mul_div_cancel₀ b.flux.ne']
    rw [add_comm, sub_add_sub_cancel]
  dsimp only [T]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_inv_rev, gain_mul, e]

end

namespace Wide

variable (H : Wide d s g t y) (hu : Here d (X.cons u x)) (hv : Here d (X.cons v x))
include H hu hv

lemma T_uc (k : Shape) : UCAt ⊤ (read (T d s g k)) (u, v, x) := by
  intro n hn
  have gc := (gain_sym' (H.sound hu) (H.sound hv) H.toDelivery hu hv
    H.ypos.le H.ht H.ht).uc n hn
  evt [gc, (H.transit k).uc hu hv n hn, H.window hu hv] with gc' p w
  exact (gc'.inv w.gain_pos.ne').smul p

/-- Sharpen the two time caps from any label-only bound: vary both
endpoints by pre- and post-composing near the diagonal. -/
lemma T_sharpen {t₁ t₂ : ℝ} (h₁ : y ≤ t₁) (h₂ : y ≤ t₂)
    (s₁ : Sound d (tensor g) (X.cons u x) t₁ y)
    (s₂ : Sound d (tensor g) (X.cons v x) t₂ y) {k : Shape} {z : ℋ ℝ}
    (hl : K.g.Sym ⊤ (T d s g k u v) x (ρ y) z) :
    K.g.Sym ⊤ (read (T d s g k)) (u, v, x) (cap3 t₁ t₂ y) z := by
  have Z := port (u, v, x) (cap3 t₁ t₂ y)
  have U := (Z.fst.prodMk (freeze u Z.snd.snd)).postSym (H.T_diag hu H.hy h₁ s₁ k)
  have V := (freeze v Z.snd).postSym (H.T_diag hv H.hy h₂ s₂ k)
  have m := mm V (mm (Z.snd.snd.postSym hl) U)
  simp only [mul_one, one_mul] at m
  refine m.congr ?_
  refine H.nearby fun p n => ?_
  have z := n.snd.snd
  have l := z.withTime hu n.fst
  evt [H.T_comp l (z.sameTime hu) (z.sameTime hv) k,
    H.T_comp l (z.sameTime hv) (z.withTime hv n.snd.fst) k] with e f
  dsimp only [read]
  rw [e, f]

end Wide

/-- This is the estimate that remains: reduced system, fixed times. -/
def LabelEstimate (d : ℋ Duct) (s : ℋ Frozen) (g : ℋ TenF) (t y : ℝ)
    (u v : ℋ ℝ) (x : ℋ (X 3)) : Prop :=
  K.g.Sym ⊤ (T d s g .red u v) x (ρ y) (K.val ^ (2*t))

private def strippedSize [Cur] (k : Shape) (t u v : ℝ) :=
  match k with
  | .red => K.val ^ (2*t)
  | .c | .x => Real.exp (-100*(v-u))

namespace Wide

variable (H : Wide d s g t y) (L : Leg d u v x) (hl : LabelEstimate d s g t y u v x)
include H L hl

private lemma label (k : Shape) :
    K.g.Sym ⊤ (T d s g k u v) x (ρ y) (strippedSize k t u v) := by
  have side (j : Side) := (freeze u (freeze v (port x (ρ y)))).postSym
    (H.stripped L j)
  cases k
  case red => exact hl
  case c => exact side .c
  case x => exact side .x

/-- Finish from `LabelEstimate`: sharpen and restore gain. -/
lemma reduce {t₁ t₂ : ℝ} (h₁ : y ≤ t₁) (h₂ : y ≤ t₂)
    (s₁ : Sound d (tensor g) (X.cons u x) t₁ y)
    (s₂ : Sound d (tensor g) (X.cons v x) t₂ y) (k : Shape) :
    K.g.Sym ⊤ (read (d.prop k s g)) (u, v, x) (rates t₁ t₂ y) (size k t u v) := by
  have scalar [Cur] : size k t u v = Real.exp (v-u) * strippedSize k t u v := by
    cases k
    case red => exact mul_comm _ _
    all_goals
      dsimp only [size, strippedSize]
      rw [← Real.exp_add]
      congr 1
      ring
  simp_rw [rates_eq, scalar]
  have cap := H.T_sharpen L.left L.right h₁ h₂ s₁ s₂ (H.label L hl k)
  have gain := gain_sym' s₁ s₂ H.toDelivery L.left L.right H.ypos.le h₁ h₂
  exact (gain.smul cap).congr
    (H.nearby fun _ n => H.T_recover (n.snd.snd.withTime L.left n.fst)
      (n.snd.snd.withTime L.right n.snd.fst) k)

omit hl

lemma stripped_unit (j : Side) :
    K.g.Sym ⊤ (read (j.P d s g)) (u, v, x) (cap3 t t y) 1 := by
  obtain ⟨C, e⟩ := L.length
  refine (H.stripped L j).mono (Gauge.Dom.of_const (C := Real.exp (100*C)) (e.mono fun h => ?_))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_one, mul_one, Real.exp_le_exp]
  linarith only [h]

end Wide

/-!
## Triangular variation of constants with moving subspaces

**Extension step.** Suppose we already control propagation on a layer
(`Pass`). Take any label-dependent initial datum `f`; construct a
well-controlled trial solution `w` correct modulo the layer
(`Trial`). Then one MVT controls propagation of `f` itself,
paying the lower-layer cost and one clock derivative (`step`).

Indeed send the trial values forward to the final section (`send`).
This is like Duhamel: the derivative in the sending clock sees
just the source (transport-equation defect of the trial), transported
forward. That source lives in the layer by the trial property. We
exploit this idea with no explicit source formula: factor through a
fixed nearby section, so our diagonal cap estimates suffice to see
and control the same source (`accurate`, `factor`, `derivative`).
-/

section

abbrev Tube := ℝ × X 3

/-- Clock derivative (fixed labels). -/
def δ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Tube → E) :=
  pd (.inl ()) f

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Epoch] in
private lemma δ_deriv {f : Tube → E} {r : ℝ} {z : X 3} (h : CAt 1 f (r, z)) :
    HasDerivAt (fun t => f (t, z)) (δ f (r, z)) r :=
  (h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r z))

omit [Epoch] in
/-- Commute clock past all label derivatives. -/
private lemma δ_pds {f : Tube → E} {r : ℝ} {z : X 3} (w : List (Fin 3))
    (h : CAt ↑(w.length+1) f (r, z)) :
    HasDerivAt (fun t => pds w (fun z' => f (t, z')) z)
      (pds w (fun z' => δ f (r, z')) z) r := by
  change HasDerivAt _ (pds w (fun z => pds ([()].map Sum.inl) f (r, z)) z) r
  rw [← pds_congr _ (sliceL_eq h [()] (by simp)), pds_mixed h [()] _ (by simp [add_comm])]
  exact (h.sliceR w (m := 1) (by simp [add_comm])).diff1.hasDerivAt

omit [Epoch] in
/-- MVT on label germs, using this commutation: a bound on the
clock derivative propagates a final bound to an initial one. -/
private lemma propagate {f : ℋ (Tube → E)} {m : ℋ ℝ}
    (len : K.Bd 0 (v-u))
    (endpt : K.g.Sym ⊤ (fun z => f (v, z)) x (ρ y) m)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc u v) →
      UCAt ⊤ f (r, x) ∧ K.g.Sym ⊤ (fun z => δ f (r, z)) x (ρ y) m) :
    K.g.Sym ⊤ (fun z => f (u, z)) x (ρ y) m := by
  have a := (h u (Ev.all left_mem_uIcc)).1
  refine ⟨a.comp (f := fun z => (u, z)) (UCAt.of_ev
    (by evt []; exact contDiffAt_const.prodMk contDiffAt_id)), ?_⟩
  intro w _ _
  have l : K.g.Dom (u-v) 1 := by simpa only [Real.rpow_zero] using len.sub_flip.dom
  refine Gauge.Dom.mvt_end (f := fun r => pds w (fun z => f (r, z)) x)
    (endpt.bound w le_top) l fun r hr => ?_
  obtain ⟨c, b⟩ := h r (by evt [hr]; rwa [uIcc_comm])
  refine ⟨_, ?_, b.bound w le_top⟩
  exact (c (w.length+1) le_top).mono fun k => δ_pds w k

end

/-- A family of subspaces of the reduced state. -/
abbrev Layer := ℝ → X 3 → Submodule ℝ (Ten ℝ)

/-- Sharp fixed-clock propagation on a layer:
input label germ of size `σ` confined to this layer at start clock;
conclusion label germ at end clock paying just `K^k`. -/
def Pass (d : ℋ Duct) (s : ℋ Frozen) (g : ℋ TenF)
    (y k : ℝ) (F : ℋ Layer) : Prop :=
  ∀ {u v : ℋ ℝ} {x : ℋ (X 3)} {σ : ℋ ℝ} {f : ℋ (X 3 → Ten ℝ)},
    Leg d u v x →
    Ev (∀ᶠ z in 𝓝 x, f z ∈ F u z) →
    K.g.Sym ⊤ f x (ρ y) σ →
    K.g.Sym ⊤ (fun z => T d s g .red u v z *ᵥ f z) x (ρ y) (σ * K.val ^ k)

/-- Invariance under transport. -/
def Stable (d : ℋ Duct) (s : ℋ Frozen) (g : ℋ TenF) (F : ℋ Layer) : Prop :=
  ∀ {u v : ℋ ℝ} {x : ℋ (X 3)}, Here d (X.cons u x) → Here d (X.cons v x) →
    Ev (∀ h ∈ F u x, T d s g .red u v x *ᵥ h ∈ F v x)

/-- Trial leading term: accurate modulo a lower invariant layer `F`. -/
def Trial (d : ℋ Duct) (s : ℋ Frozen) (g : ℋ TenF) (t y : ℝ)
    (F : ℋ Layer) (σ u v : ℋ ℝ) (x : ℋ (X 3))
    (f : ℋ (X 3 → Ten ℝ)) (w : ℋ (Tube → Ten ℝ)) : Prop :=
  ∀ r : ℋ ℝ, Ev (r ∈ uIcc u v) →
    K.g.Sym ⊤ w (r, x) (cost t y) σ ∧
    Ev (∀ᶠ p in 𝓝 (r, x), w p - T d s g .red u p.1 p.2 *ᵥ f p.2 ∈ F p.1 p.2)

/-- Send a section to some fixed clock `b`. -/
private def send (d : Duct) (s : Frozen) (g : TenF)
    (w : Tube → Ten ℝ) (b : ℝ) (p : Tube) :=
  T d s g .red p.1 b p.2 *ᵥ w p

namespace Trial

omit [Epoch] in
/-- Differentiate a curve in an affine subspace. -/
private lemma δ_mem {w : Tube → Ten ℝ} {S : Submodule ℝ (Ten ℝ)}
    {r : ℝ} {x : X 3} (c : Ten ℝ)
    (h : ∀ᶠ t in 𝓝 r, w (t, x) - c ∈ S)
    (hc : CAt 1 w (r, x)) : δ w (r, x) ∈ S := by
  apply S.closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp (δ_deriv hc))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
  rw [slope_def_module, ← sub_sub_sub_cancel_right _ _ c]
  exact S.smul_mem _ (S.sub_mem ht h.self_of_nhds)

variable {F : ℋ Layer} {σ : ℋ ℝ} {f : ℋ (X 3 → Ten ℝ)} {w : ℋ (Tube → Ten ℝ)}
    (J : Trial d s g t y F σ u v x f w)
    (H : Wide d s g t y) (L : Leg d u v x)
include J H L

variable {r : ℋ ℝ} (hr : Ev (r ∈ uIcc u v))
include hr

/-- Send a trial to a nearby clock: by the short propagation
estimates (needed only on the diagonal) it keeps its size and caps. -/
private lemma diagonal :
    K.g.Sym ⊤ (send d s g w r) (r, x) (cost t y) σ := by
  have h := between L.left L.right hr
  have t' := H.T_diag h H.hy H.ht (H.sound h) .red
  have p := port (r, x) (cost t y)
  exact (mv ((p.fst.prodMk (freeze r p.snd)).postSym t') (J r hr).1).mono (by dominance)

/-- This output coincides modulo the layer (at the fixed nearby
clock) with the exact solution (there). By trial error and invariance. -/
private lemma accurate (st : Stable d s g F) :
    Ev (∀ᶠ p : Tube in 𝓝 (r, x), send d s g w r p -
      T d s g .red u r p.2 *ᵥ f p.2 ∈ F r p.2) := by
  have h := between L.left L.right hr
  refine H.nearer (J r hr).2 fun p n => ?_
  have a := n.snd.withTime h n.fst
  have b := n.snd.sameTime h
  evt [st a b, H.T_comp (n.snd.sameTime L.left) a b .red] with m e
  intro j
  rw [← e, send, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
  exact m _ j

private lemma uc : UCAt ⊤ (send d s g w v) (r, x) := by
  intro n hn
  have ht := H.T_uc (between L.left L.right hr) L.right .red
  evt [(ht.clm op.toContinuousLinearMap) n hn, (J r hr).1.uc n hn] with c w'
  exact (c.comp (f := fun p : Tube => (p.1, v, p.2)) (r, x) (by fun_prop)).clm_apply w'

/-- `send` to end clock can be factored: `send` to fixed nearby
clock `r`, then transport to end. Thus the same for its derivative,
which only acts on the first of these factors. -/
private lemma factor :
    Ev (∀ᶠ z in 𝓝 x,
      δ (send d s g w v) (r, z) =
        T d s g .red r v z *ᵥ δ (send d s g w r) (r, z)) := by
  have h := between L.left L.right hr
  have e : Ev (∀ᶠ p in 𝓝 (r, x), send d s g w v p =
      T d s g .red r v p.2 *ᵥ send d s g w r p) := by
    refine H.nearby fun p n => ?_
    evt [H.T_comp (n.snd.withTime h n.fst) (n.snd.sameTime h) (n.snd.sameTime L.right) .red] with eq
    rw [send, send, Matrix.mulVec_mulVec, eq]
  evt [e, (J.diagonal H L hr).uc 1 le_top, J.uc H L hr 1 le_top] with e c d'
  have cz : ContinuousAt (fun z => (r, z)) x := by fun_prop
  filter_upwards [cz e.eventually_nhds, cz (c.eventually (by decide)),
    cz (d'.eventually (by decide))] with z ez c₁ c₂
  have cr : ContinuousAt (fun t => (t, z)) r := by fun_prop
  exact (δ_deriv c₂).unique (((op (T d s g .red r v z)).hasFDerivAt.comp_hasDerivAt r
    (δ_deriv c₁)).congr_of_eventuallyEq (cr ez))

variable (st : Stable d s g F) {k : ℝ} (pass : Pass d s g y k F)
include st pass

/-- So use `Pass` on the derivative of the nearby `send`.
Its input costs `K^t` by `diagonal`; lies in the right layer by `accurate`. -/
private lemma derivative :
    K.g.Sym ⊤ (fun z => δ (send d s g w v) (r, z)) x (ρ y) (σ * K.val ^ (k+t)) := by
  have diag := J.diagonal H L hr
  have mem : Ev (∀ᶠ z in 𝓝 x, δ (send d s g w r) (r, z) ∈ F r z) := by
    evt [diag.uc 1 le_top, J.accurate H L hr st] with c e
    have cz : ContinuousAt (fun z => (r, z)) x := by fun_prop
    filter_upwards [cz e.eventually_nhds, cz (c.eventually (by decide))] with z ez cz'
    have cr : ContinuousAt (fun t => (t, z)) r := by fun_prop
    exact δ_mem (T d s g .red u r z *ᵥ f z) (cr ez) cz'
  have p : K.g.Sym ⊤ (δ (send d s g w r)) (r, x) (cost t y) (σ * K.val ^ t) := by
    unfold δ
    est
    exact .refl
  have q := (freeze r (port x (ρ y))).postSym p
  exact ((pass (L.split hr).2 mem q).mono (by dominance)).congr (J.factor H L hr)

omit hr

/-- Transfer an estimate across one flag extension at cost of a single
time derivative. Uses MVT on `T(r, v) w(r)`: its derivative factors
through `T(r, v)` on the lower layer, by the three-point law. -/
lemma step (hk : 0 ≤ k) (hf : K.g.Sym ⊤ f x (ρ y) σ) :
    K.g.Sym ⊤ (fun z => T d s g .red u v z *ᵥ f z) x (ρ y) (σ * K.val ^ (k+t)) := by
  have p := port x (ρ y)
  have b := (freeze v p).postSym (J.diagonal H L (Ev.all right_mem_uIcc))
  have a : K.g.Sym ⊤ (fun z => send d s g w v (u, z)) x (ρ y) (σ * K.val ^ (k+t)) :=
    propagate (f := send d s g w v) (H.gap L.left L.right) (b.mono (by dominance [H.tpos]))
      (fun _ hr => ⟨J.uc H L hr, J.derivative H L hr st pass⟩)
  -- Thus `send` at `u` is controlled. We still need to pay for any
  -- initial discrepancy of the trial: also lower-layer.
  obtain ⟨w₀, e₀⟩ := J u (Ev.all left_mem_uIcc)
  have mem : Ev (∀ᶠ z in 𝓝 x, w (u, z) - f z ∈ F u z) := by
    have self : Ev (∀ᶠ z in 𝓝 x, T d s g .red u u z = 1) :=
      H.nearby fun z n => H.T_self (n.sameTime L.left) .red
    evt [e₀, self] with e s'
    have cz : ContinuousAt (fun z => (u, z)) x := by fun_prop
    filter_upwards [cz e, s'] with z ez eq
    change w (u, z) - T d s g .red u u z *ᵥ f z ∈ F u z at ez
    rw [eq, Matrix.one_mulVec] at ez
    exact ez
  have lower := pass L mem (((freeze u p).postSym w₀).sub hf)
  refine (a.sub (lower.mono (by dominance [H.tpos]))).congr ?_
  evt []
  filter_upwards with z
  rw [send, Matrix.mulVec_sub, sub_sub_cancel]

end Trial

/-! ## Geometry of the two layers -/

open ER.Raw

/-- Pointwise flag geometry: metric, null covector, pairing covector.
When good, these define both layers with algebraic read/lift operations. -/
structure Node where
  g : Ten ℝ
  ξ : X 4
  η : X 4

private def node (d : Duct) (g : TenF) (u : ℝ) (x : X 3) : Node :=
  let p := d.emb (X.cons u x)
  ⟨g p, d.cov p, (d.k (tensor g) p 0)⁻¹ • dtCov⟩

namespace Node

variable (n : Node)
abbrev U := invTen n.g
abbrev C := symC n.U n.ξ
abbrev J := symJ n.g n.ξ
abbrev field := liftC n.g n.U n.ξ n.η
abbrev shift := readX n.U n.ξ n.η
abbrev View := Screen n.g n.ξ

/-- Pure gauge image. -/
private def pure : Submodule ℝ (Ten ℝ) :=
  LinearMap.range (IsLinearMap.mk' _ (symJ_linear n.g n.ξ))
/-- Constraint-free (constraint kernel; includes pure gauge). -/
private def free : Submodule ℝ (Ten ℝ) :=
  LinearMap.ker (IsLinearMap.mk' _ (symC_linear n.U n.ξ))

structure Good : Prop where
  cone : Action.Cone n.g n.ξ
  paired : bil n.U n.ξ n.η = 1

omit [Epoch]
variable {n}

private lemma good_node {d : Duct} {g : TenF} {u : ℝ} {x : X 3}
    (h : Perfect d g (X.cons u x)) : (node d g u x).Good := by
  refine ⟨h.cone, ?_⟩
  dsimp only [node, U]
  rw [bil_comm, ← dot_mv, smul_dotProduct, Side.mv_eq, dtCov_dot]
  exact inv_mul_cancel₀ h.ok.future.ne'

private lemma Good.inv (h : n.Good) : IsInv n.g n.U :=
  invTen_isInv_temporal h.cone.temporal

/-- Read constraint and lift: accurate modulo constraint-free. -/
private lemma Good.free (h : n.Good) {f : Ten ℝ} (w : X 4) (eq : n.C f = w) :
    n.field w - f ∈ n.free := by
  change n.C _ = 0
  unfold C field; unfold C at eq
  rw [(symC_linear n.U n.ξ).map_sub, liftC_right_of_bil h.inv h.paired, eq, sub_self]

/-- On constraint-free: TT read and lift accurate modulo pure gauge. -/
private lemma Good.pure (h : n.Good) {e : Basis2 ℝ} (he : n.View e)
    {f : Ten ℝ} (hf : f ∈ n.free) {b : Two ℝ} (eq : readTT e f = b) :
    liftTT n.g e b - f ∈ n.pure := by
  change symC n.U n.ξ f = 0 at hf
  have hn := timePartner_pair h.cone.null
    (null_spatial h.cone.temporal h.cone.null h.cone.ne).1
  refine ⟨_, (gauge_of_read_zero h.inv hn he ?_ ?_).symm⟩
  · rw [(symC_linear n.U n.ξ).map_sub, symC_lift h.inv he, hf, sub_self]
  · rw [(readTT_linear e).map_sub, readTT_lift he, eq, sub_self]

/-- On pure gauge: Lie derivative symbol identifies with vector. -/
private lemma Good.pure_form (h : n.Good) {f : Ten ℝ} (hf : f ∈ n.pure) :
    n.J (n.shift f) = f := by
  obtain ⟨v, hv⟩ := hf
  change symJ n.g n.ξ v = f at hv
  subst f
  rw [shift, readX_left_of_bil h.inv h.paired]

variable {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E κ]

/-- Pointwise caps for geometry in any parameters.
Immediately propagated through all algebraic operations. -/
structure Cap (p : ℋ E) (c : ℋ (κ → ℝ)) (z : ℋ (E → Node)) : Prop where
  g : K.g.Sym ⊤ (fun q => (z q).g) p c 1
  U : K.g.Sym ⊤ (fun q => (z q).U) p c 1
  ξ : K.g.Sym ⊤ (fun q => (z q).ξ) p c 1
  η : K.g.Sym ⊤ (fun q => (z q).η) p c 1

namespace Cap
open scoped ER.PolyEst
variable {p : ℋ E} {c : ℋ (κ → ℝ)} {z : ℋ (E → Node)} (h : Cap p c z) {σ : ℋ ℝ}
    {v : ℋ (E → X 4)} {f : ℋ (E → Ten ℝ)} {B : ℋ (E → Basis2 ℝ)}
include h

private lemma J (hv : K.g.Sym ⊤ v p c σ) :
    K.g.Sym ⊤ (fun q => (z q).J (v q)) p c σ := by
  unfold Node.J
  polyest [h.g, h.ξ, hv]

private lemma C (hv : K.g.Sym ⊤ f p c σ) :
    K.g.Sym ⊤ (fun q => (z q).C (f q)) p c σ := by
  unfold Node.C
  polyest [h.U, h.ξ, hv]

private lemma field (hv : K.g.Sym ⊤ v p c σ) :
    K.g.Sym ⊤ (fun q => (z q).field (v q)) p c σ := by
  unfold Node.field
  polyest [h.g, h.U, h.ξ, h.η, hv]

private lemma shift (hv : K.g.Sym ⊤ f p c σ) :
    K.g.Sym ⊤ (fun q => (z q).shift (f q)) p c σ := by
  unfold Node.shift
  polyest [h.U, h.ξ, h.η, hv]

private lemma lift {b : ℋ (E → Two ℝ)} (he : K.g.Sym ⊤ B p c 1)
    (hv : K.g.Sym ⊤ b p c σ) :
    K.g.Sym ⊤ (fun q => liftTT (z q).g (B q) (b q)) p c σ := by
  polyest [h.g, he, hv]

omit h in
private lemma read (he : K.g.Sym ⊤ B p c 1)
    (hv : K.g.Sym ⊤ f p c σ) :
    K.g.Sym ⊤ (fun q => readTT (B q) (f q)) p c σ := by
  polyest [he, hv]

end Cap
end Node

namespace Wide

variable (H : Wide d s g t y)
include H

private lemma caps {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E κ]
    {p : ℋ E} {c : ℋ (κ → ℝ)}
    {r : ℋ (E → ℝ)} {z : ℋ (E → X 3)}
    (h : Here d (X.cons (r p) (z p)))
    (hr : K.g.Fits ⊤ r p c (τ t)) (hz : K.g.Fits ⊤ z p c (ρ y)) :
    Node.Cap p c (fun q => node d g (r q) (z q)) := by
  have P := route hr hz
  have m := H.sound h
  refine ⟨P.postSym (g_sym m), P.postSym (u_sym m), P.postSym m.cov_pull, ?_⟩
  refine P.postSym (v := fun q => (d.k (tensor g) (d.emb q) 0)⁻¹ • dtCov) ?_
  have a := m.k_pull.apply 0
  dsimp only [Function.comp_apply] at a
  est [m.k]
  · exact m.works.mono fun w => w.future.ne'

private lemma label_caps (hu : Here d (X.cons u x)) :
    Node.Cap x (ρ y) (node d g u) :=
  H.caps (r := fun _ => u) (z := fun z => z) hu (.const u) (port x _)

private lemma tube_caps (hu : Here d (X.cons u x)) :
    Node.Cap (u, x) (cost t y) (fun q => node d g q.1 q.2) :=
  let p := port (u, x) (cost t y)
  H.caps (r := Prod.fst) (z := Prod.snd) hu p.fst p.snd

end Wide

/-- Lowest layer in the flag. -/
private def longitudinal (d : Duct) (g : TenF) : Layer :=
  fun u x => (node d g u x).pure

/-- Middle layer. -/
private def transverse (d : Duct) (g : TenF) : Layer :=
  fun u x => (node d g u x).free

/-- Putting pointwise geometry together with transmission. -/
private structure Link (d : Duct) (s : Frozen) (g : TenF) (u r : ℝ) (z : X 3) : Prop where
  left : (node d g u z).Good
  right : (node d g r z).Good
  flag : Action.Flag (node d g u z).g (node d g r z).g (node d g u z).ξ (node d g r z).ξ
    (d.parallel g u r z) 1 (T d s g .red u r z) (Side.P .c d s g u r z) (Side.P .x d s g u r z)

omit [Epoch] in
private lemma Link.free {d : Duct} {s : Frozen} {g : TenF} {u r : ℝ} {z : X 3}
    (l : Link d s g u r z) {f : Ten ℝ} (hf : f ∈ (node d g u z).free) :
    T d s g .red u r z *ᵥ f ∈ (node d g r z).free := by
  change symC (invTen _) _ _ = 0 at hf ⊢
  rw [l.flag.intertwine_C, hf, Matrix.mulVec_zero]

namespace Wide

variable (H : Wide d s g t y)
include H

private lemma link (hu : Here d (X.cons u x)) (hv : Here d (X.cons v x)) :
    Ev (∀ᶠ p in 𝓝 (v, x), Link d s g u p.1 p.2) := by
  refine H.nearby fun p n => ?_
  have a := n.snd.sameTime hu
  have b := n.snd.withTime hv n.fst
  evt [H.window a b] with w
  have f := w.flag.scale (d.gain g u p.1 p.2)⁻¹
  rw [inv_mul_cancel₀ w.gain_pos.ne'] at f
  exact ⟨Node.good_node w.left, Node.good_node w.right, f⟩

private lemma longitudinal_stable : Stable d s g (longitudinal d g) := by
  intro u v x hu hv
  evt [H.link hu hv] with l
  rintro _ ⟨w, rfl⟩
  exact ⟨_, (l.self_of_nhds.flag.intertwine_J w).symm⟩

private lemma transverse_stable : Stable d s g (transverse d g) := by
  intro u v x hu hv
  evt [H.link hu hv] with l
  exact fun _ => l.self_of_nhds.free

/-! ## Climbing the flag -/

/-- No loss on pure gauge: read the shift at input and transmit by
subsidiary propagator. -/
private lemma longitudinal_pass : Pass d s g y 0 (longitudinal d g) := by
  intro u v x σ f L he hf
  have a := (freeze u (freeze v (port x (ρ y)))).postSym
    (H.stripped_unit L .x)
  have b := (H.label_caps L.right).J (mv a ((H.label_caps L.left).shift hf))
  refine (b.mono (by dominance)).congr ?_
  evt [he, H.link L.left L.right] with e l
  have c : ContinuousAt (fun z => (v, z)) x := by fun_prop
  filter_upwards [e, c.eventually l] with z ez lz
  have eq := lz.left.pure_form ez
  have id := lz.flag.intertwine_J ((node d g u z).shift (f z))
  exact (congrArg ((T d s g .red u v z) *ᵥ ·) eq).symm.trans id

/-- Metric values safe for constructing initial screen. -/
private lemma safe (hu : Here d (X.cons u x)) :
    K.g.Safe {m | Temporal (unpack m)} (node d g u x).g := by
  have hg : ordinary.Sym ⊤ (fun _ => (node d g u x).g) x 1 1 :=
    ten_sym (.const (H.ord hu).1)
  obtain ⟨A, e⟩ := ord_le hg.val
  obtain ⟨B, e'⟩ := ord_le (H.ord hu).2.2
  have c : Continuous (unpack : Ten ℝ → Fin 4 → Fin 4 → ℝ) :=
    continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
  refine (Gauge.Safe.of_compact ((isCompact_closedBall (0 : Ten ℝ) A).inter_right
    ((isCompact_temporal 3 B).isClosed.preimage c)) ?_).mono (fun m hm => hm.2.1)
  evt [e, e', H.perfect hu] with a b p
  exact ⟨by simpa using a, p.ok.temporal, (le_abs_self _).trans b⟩

omit H [Epoch] in
/-- Find a pivot spatial index on which a unit vector is safe too. -/
private lemma pivot (z : ℋ (X 3)) (h : Ev (len z = 1)) :
    ∃ i : Fin 3, K.g.Safe {p : X 3 | p i ≠ 0} z := by
  have a : ordinary.Dom z 1 :=
    ⟨1, h.mono fun e => (norm_le_len _).trans (by rw [e]; simp)⟩
  obtain ⟨v, c⟩ := a.exists_cv
  have lv : len v = 1 := c.mem_closed (isClosed_eq continuous_len continuous_const) h
  have nz : v ≠ 0 := len_ne_zero.mp (by rw [lv]; exact one_ne_zero)
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra! e
    exact nz (funext e)
  have o : IsOpen {p : X 3 | p i ≠ 0} := isOpen_ne_fun (continuous_apply _) continuous_const
  obtain ⟨r, p, e⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hi)
  exact ⟨i, (Gauge.Safe.of_compact (isCompact_closedBall v r)
    (c.ev (Metric.closedBall_mem_nhds v p))).mono e⟩

/-- Initial screen as a label germ. No transport or derivative
conditions away from this germ. To arrange nondegeneracy in the
Gram construction we normalize the spatial frequency by a constant
(at the germ point); thus no need to differentiate its length. -/
private lemma view (hu : Here d (X.cons u x)) :
    ∃ e : ℋ (X 3 → Basis2 ℝ), K.g.Sym ⊤ e x (ρ y) 1 ∧
      Ev (∀ᶠ z in 𝓝 x, (node d g u z).View (e z)) := by
  let a : ℋ (X 3 → X 3) := fun z => X.tail (node d g u z).ξ
  let f : ℋ ℝ := len (a x)
  have mag : K.Mag 0 f := (H.sound hu).freq
  let b : ℋ (X 3 → X 3) := fun z => f⁻¹ • a z
  have ne : Ev (f ≠ 0) := by dominance only [mag]
  have hb : K.g.Sym ⊤ b x (ρ y) 1 := by
    have ha : K.g.Sym ⊤ a x (ρ y) 1 := by
      dsimp only [a]
      est [(H.label_caps hu).ξ]
    have hf : K.g.Dom (f⁻¹) 1 := by dominance only [mag]
    exact ((Gauge.Sym.const hf).smul ha).mono (by dominance)
  obtain ⟨i, safe⟩ := pivot (b x) (by
    evt [ne] with nz
    dsimp only [b, f]
    rw [len_smul, abs_inv, abs_of_nonneg (len_nonneg _), inv_mul_cancel₀ nz])
  let w : ℋ (X 3 → Ten ℝ × X 3) := fun z => ((node d g u z).g, b z)
  have cw : K.g.Sym ⊤ w x (ρ y) 1 := by
    dsimp only [w]; est [(H.label_caps hu).g]
  refine ⟨_, ((((H.safe hu).prod safe).sym
    (fun _ hz => gramScreen_smooth hz.1 hz.2)).comp (f := w) cw.drift.fits_one), ?_⟩
  evt [safe.mem, hb.uc 0 le_top, ne, H.link hu hu] with nz c fn l
  have c' := (continuous_apply i).continuousAt.comp c.continuousAt
  have cz : ContinuousAt (fun z => (u, z)) x := by fun_prop
  filter_upwards [c'.eventually_ne nz, cz.eventually l] with z hi lz
  change f⁻¹ * a z i ≠ 0 at hi
  dsimp only [Function.comp_apply, Function.uncurry, w, b]
  rw [gramScreen_smul _ _ _ (inv_ne_zero fn)]
  exact gramScreen_screen lz.left.cone.temporal (right_ne_zero_of_mul hi)

/-- Caps on parallel from clear aperture hypothesis. -/
private lemma par (hu : Here d (X.cons u x)) (hv : Here d (X.cons v x)) :
    K.g.Sym ⊤ (fun p => d.parallel g u p.1 p.2) (v, x) (cost t y) 1 := by
  have p := port (v, x) (cost t y)
  have a := (route p.fst p.snd).postSym (H.sound hv).par
  have b := (route (.const u) p.snd).postSym (H.sound hu).par_inv
  unfold parallel
  est

/-- Now propagate constraint-free tensors: use initial screen,
then trial solution from explicit TT transmission along the leg. -/
private lemma transverse_pass : Pass d s g y t (transverse d g) := by
  intro u v x σ f L he hf
  obtain ⟨e, e_cap, e_germ⟩ := H.view L.left
  let B : ℋ (Tube → Basis2 ℝ) := fun p i => (d.parallel g u p.1 p.2).mv (e p.2 i)
  let w : ℋ (Tube → Ten ℝ) := fun p =>
    liftTT (node d g p.1 p.2).g (B p) (readTT (e p.2) (f p.2))
  have trial : Trial d s g t y (longitudinal d g) σ u v x f w := by
    intro r hr
    have near := between L.left L.right hr
    have p := port (r, x) (cost t y)
    have b : K.g.Sym ⊤ B (r, x) (cost t y) 1 := by
      dsimp only [B]
      est [H.par L.left near, p.snd.postSym e_cap]
    refine ⟨(H.tube_caps near).lift b (p.snd.postSym (Node.Cap.read e_cap hf)), ?_⟩
    evt [H.link L.left near, e_germ, he] with l e' f'
    have c : ContinuousAt Prod.snd (r, x) := continuous_snd.continuousAt
    filter_upwards [l, c.eventually e', c.eventually f'] with p lz ez fz
    exact lz.right.pure (lz.flag.screen ez) (lz.free fz)
      ((lz.flag.read ez fz).trans (one_smul ℝ _))
  simpa only [zero_add] using trial.step H L H.longitudinal_stable H.longitudinal_pass le_rfl hf

/-- Finally propagate arbitrary tensors: use trial solution by
transmission of the constraint piece alone. -/
private lemma unrestricted_pass {σ : ℋ ℝ} {f : ℋ (X 3 → Ten ℝ)}
    (L : Leg d u v x) (hf : K.g.Sym ⊤ f x (ρ y) σ) :
    K.g.Sym ⊤ (fun z => T d s g .red u v z *ᵥ f z) x (ρ y) (σ * K.val ^ (2*t)) := by
  let w : ℋ (Tube → Ten ℝ) := fun p =>
    (node d g p.1 p.2).field
      (Side.P .c d s g u p.1 p.2 *ᵥ (node d g u p.2).C (f p.2))
  have trial : Trial d s g t y (transverse d g) σ u v x f w := by
    intro r hr
    have l := (L.split hr).1
    have p := port (r, x) (cost t y)
    have b := (freeze u p).postSym (H.stripped_unit l .c)
    have m := mv b (p.snd.postSym ((H.label_caps L.left).C hf))
    refine ⟨((H.tube_caps l.right).field m).mono (by dominance), ?_⟩
    evt [H.link L.left l.right] with lk
    filter_upwards [lk] with p z
    exact z.right.free _ (z.flag.intertwine_C _)
  simpa only [two_mul] using trial.step H L H.transverse_stable H.transverse_pass H.tpos.le hf

lemma label_estimate (L : Leg d u v x) : LabelEstimate d s g t y u v x := by
  refine matrix_sym fun i j => ?_
  have a : K.g.Sym ⊤ (fun _ => (Pi.single j (1 : ℝ) : Ten ℝ)) x (ρ y) 1 := by est
  simpa using (H.unrestricted_pass L a).apply i

end Wide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.Delivery
