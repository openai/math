module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.SolverIteration
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.DeriveFintype
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Radial system with trial gas

A common solver for adiabatic evolution (CLK S4–7) and signed Scri
extension (CLK S8). We use the iteration and single-row estimates, and assume a transport engine as there.

Our iteration state has **three** components `r,t,h`. Write `x` for
a given scaling factor, depending on time (1 in the adiabatic case;
possibly vanishing in the Scri case). Set

* D = 1 + xr, T = 1 + xt
* R = xD, P = D² T / x, l = −x r' / D,
* k = h − 3(P − 1/x), interpreted polynomially.

Primes denote radial (y) derivatives. (Thus D here is unrelated to
`Pulse.D`.) The radial equations become

* r'' = x D³ μ₀
* t' = 1/(2D²) − x² μ₁/2
* h' = −1/2 + (3/2) x² D² μ₁.

This choice gives double integration on the singular moment; *values*
of the state alone give k (and q by integration) and all coefficients.
Thus given a trial state we obtain a potential (`Pot`), hence a gas
according to an engine, then an updated state by quadratures alone.

* `Problem.solve`: fixed point theorem on trials infinitesimally close
  to a given model.
* `Problem.Fixed.strong`: bootstrap to full regularity on the interior
  assuming gain of regularity by the gas.
* `Problem.pulse`, `Problem.Strong.along`: conversion to the original
  variables. We still need propagation of constraints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances

namespace Sphere.Adia
open scoped RealArith
open Ultra

@[expose] public section

namespace Solver

set_option backward.isDefEq.respectTransparency false in
inductive Slot where
| r
| t
| h
deriving DecidableEq, Fintype

abbrev Triple := Slot → ℝ

def triple (r t h : ℝ) : Triple
  | .r => r
  | .t => t
  | .h => h

abbrev State := ℝ × Triple

namespace State

def D (z : State) : ℝ := 1 + z.1 * z.2 .r

def T (z : State) : ℝ := 1 + z.1 * z.2 .t

def k (z : State) : ℝ := z.2 .h - 3 * (z.D^2 * z.2 .t + z.2 .r * (1+z.D))

def region (M : ℝ) : Set State := {z | ‖z‖ ≤ M ∧ 1/M ≤ z.D}

lemma cd_slot {n : ℕ∞ω} (i : Slot) : ContDiff ℝ n (fun z : State => z.2 i) :=
  (contDiff_pi (Φ := fun z : State => z.2)).mp contDiff_snd i

lemma cd_D {n : ℕ∞ω} : ContDiff ℝ n D :=
  contDiff_const.add (contDiff_fst.mul (cd_slot .r))

lemma cd_T {n : ℕ∞ω} : ContDiff ℝ n T :=
  contDiff_const.add (contDiff_fst.mul (cd_slot .t))

lemma cd_k {n : ℕ∞ω} : ContDiff ℝ n k :=
  (cd_slot .h).sub (contDiff_const.mul
    (((cd_D.pow _).mul (cd_slot .t)).add
      ((cd_slot .r).mul (contDiff_const.add cd_D))))

lemma compact_region (M : ℝ) : IsCompact (region M) := by
  have : IsCompact {z : State | ‖z‖ ≤ M} := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : State) M
  exact this.inter_right (isClosed_le continuous_const (cd_D (n := 1)).continuous)

lemma pos {M : ℝ} (hM : 0 < M) {z} (hz : z ∈ region M) : 0 < z.D :=
  lt_of_lt_of_le (by positivity) hz.2

end State

namespace Slot

def order : Slot → ℕ
  | .r => 0
  | .t | .h => 1

def b : Slot → State → ℝ
  | .r => fun _ => 0
  | .t => fun z => 1/(2*z.D^2)
  | .h => fun _ => -(1/2)

def c : Slot → State → ℝ
  | .r => fun z => z.D^3
  | .t => fun _ => 1
  | .h => fun z => z.D^2

def σ : Slot → ℝ → ℝ
  | .r => fun x => x
  | .t => fun x => -(x^2/2)
  | .h => fun x => 3/2*x^2

variable {n : ℕ∞ω}

lemma cd_b (i : Slot) {z : State} (hz : 0 < z.D) : ContDiffAt ℝ n i.b z := by
  cases i with
  | r | h => exact contDiffAt_const
  | t =>
    exact contDiffAt_const.div
      (contDiffAt_const.mul (State.cd_D.contDiffAt.pow _)) (by positivity)

lemma cd_c (i : Slot) : ContDiff ℝ n i.c := by
  cases i with
  | r | h => exact State.cd_D.pow _
  | t => exact contDiff_const

lemma pos_c (i : Slot) {z : State} (hz : 0 < z.D) : 0 < i.c z := by
  cases i <;> simp only [c] <;> positivity

lemma cd_σ (i : Slot) : ContDiff ℝ n i.σ := by
  cases i with
  | r => exact contDiff_id
  | t => exact ((contDiff_id.pow _).div_const _).neg
  | h => exact contDiff_const.mul (contDiff_id.pow _)

end Slot

structure Size (M C : ℝ) (f : State → ℝ) : Prop where
  cont : ContinuousOn f (State.region M)
  bound {z} : z ∈ State.region M → |f z| ≤ C
  lip {z w d} : z ∈ State.region M → w ∈ State.region M →
    0 ≤ d → ‖z - w‖ ≤ M * d → |f z - f w| ≤ C * d

/-- Estimates for all coefficients on the compact state region. -/
structure Estimates (M C : ℝ) : Prop where
  one : 1 ≤ M
  le : M ≤ C
  b (i : Slot) : Size M C i.b
  c (i : Slot) : Size M C i.c
  low (i : Slot) {z} : z ∈ State.region M → 1 ≤ C * i.c z
  σ (i : Slot) {x} : |x| ≤ M → |i.σ x| ≤ C
  k : Size M C State.k
  dk {z} : z ∈ State.region M → ‖fderiv ℝ State.k z‖ * M ≤ C

section
variable {M C : ℝ}

lemma Estimates.pos (h : Estimates M C) : 0 < C :=
  lt_of_lt_of_le zero_lt_one (h.one.trans h.le)

private lemma size {f : State → ℝ} (hf : ∀ z ∈ State.region M, ContDiffAt ℝ 1 f z) :
    ∀ᶠ C in atTop, Size M C f := by
  have hl : LocallyLipschitzOn (State.region M) f := by
    intro z hz
    obtain ⟨K, U, hU, h⟩ := (hf z hz).exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, h⟩
  obtain ⟨K,hk⟩ := hl.exists_lipschitzOnWith_of_compact (State.compact_region M)
  obtain ⟨B,hb⟩ := (State.compact_region M).exists_bound_of_continuousOn hl.continuousOn
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (K*M)] with C h h'
  refine ⟨hl.continuousOn, fun hz => (hb _ hz).trans h, ?_⟩
  intro z w d hz hw hd he
  have e := hk.dist_le_mul _ hz _ hw
  rw [dist_eq_norm, dist_eq_norm] at e
  refine e.trans ((mul_le_mul_of_nonneg_left he K.coe_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h' hd

lemma estimates (hm : 1 ≤ M) : ∃ C, Estimates M C := by
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have b : ∀ᶠ C in atTop, ∀ i : Slot, Size M C i.b :=
    eventually_all.mpr fun i => size (fun _ hz => i.cd_b (State.pos hp hz))
  have c : ∀ᶠ C in atTop, ∀ i : Slot, Size M C i.c :=
    eventually_all.mpr fun i => size (fun _ _ => i.cd_c.contDiffAt)
  have low : ∀ᶠ C in atTop, ∀ i : Slot, ∀ z ∈ State.region M, 1 ≤ C * i.c z := by
    refine eventually_all.mpr fun i => ?_
    have pos z (hz : z ∈ State.region M) := i.pos_c (State.pos hp hz)
    filter_upwards [size (fun z hz => (contDiffAt_const (c := (1:ℝ))).div
      i.cd_c.contDiffAt (pos z hz).ne')] with C h z hz
    exact (div_le_iff₀ (pos z hz)).mp ((le_abs_self _).trans (h.bound hz))
  have σ : ∀ᶠ C in atTop, ∀ i : Slot, ∀ x, |x| ≤ M → |i.σ x| ≤ C := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨B,hb⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      (i.cd_σ (n := 1)).continuous.continuousOn
    filter_upwards [eventually_ge_atTop B] with C h x hx
    exact (hb x (abs_le.mp hx)).trans h
  obtain ⟨B,hb⟩ := (State.compact_region M).exists_bound_of_continuousOn
    (State.cd_k.continuous_fderiv one_ne_zero).continuousOn
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop M, b, c, low, σ,
    size (M := M) (fun _ _ => State.cd_k.contDiffAt), eventually_ge_atTop (B*M)]
    with C h b c l σ k h'
  exact ⟨hm,h,b,c,fun i _ => l i _, fun i _ => σ i _, k,
    fun hz => (mul_le_mul_of_nonneg_right (hb _ hz) hp.le).trans h'⟩

end

def Jet.pi (F : Slot → Jet ℝ) : Jet Triple where
  val t i := (F i).val t
  slope t i := (F i).slope t

lemma Jet.valid_pi {D : Box} {F : Slot → Jet ℝ} (h : ∀ i, (F i).Valid D) :
    (pi F).Valid D where
  cont := continuousOn_pi.mpr (fun i => (h i).cont)
  cont_slope := continuousOn_pi.mpr (fun i => (h i).cont_slope)
  deriv hy := hasDerivWithinAt_pi.mpr (fun i => (h i).deriv hy)

/-- Geometry and data: at the anchor `box.a` we prescribe q, the trial
variables (values `a`), and the slope d in the first component. -/
structure Problem where
  box : Box
  x : ℝ → ℝ
  q : ℝ → ℝ
  a : ℝ → Triple
  d : ℝ → ℝ

namespace Problem

variable (P : Problem) (X : Jet Triple)

structure Valid (n : ℕ) : Prop extends P.box.Regular where
  one : 1 ≤ n
  cd_anchor : ContDiff ℝ n P.box.a
  cd_x : ContDiff ℝ n P.x
  cd_q : ContDiff ℝ n P.q
  cd_a : ContDiff ℝ n P.a
  cd_d : ContDiff ℝ n P.d

def state (t : ℝ × ℝ) : State := (P.x t.1, X.val t)

def kjet : Jet ℝ where
  val t := (P.state X t).k
  slope t := fderiv ℝ State.k (P.state X t) (0,X.slope t)

def pot : Pot := (P.kjet X).pot P.box P.q

def row (i : Slot) : Row where
  b t := i.b (P.state X t)
  c t := i.c (P.state X t)
  σ s := i.σ (P.x s)

def src (g : Gas) (i : Slot) : Data := (P.row X i).src i.order g

def update (g : Gas) : Jet Triple :=
  Jet.pi fun i => anti P.box i.order (fun s => P.a s i) P.d (P.src X g i)

/-- A trial with bounded state and bounded radial derivative. -/
structure Bounded (n : ℕ) (M : ℝ) : Prop extends P.Valid n where
  jet : X.Valid P.box
  pos : 0 < M
  region : ∀ t ∈ P.box.dom, P.state X t ∈ State.region M
  bound : ∀ t ∈ P.box.dom, ‖X.slope t‖ ≤ M

def basin (W : Set (ℝ × ℝ)) : Basin Triple := ⟨P.box, X, W⟩

lemma pot_q (s : ℝ) : (P.pot X).q (s,P.box.a s) = P.q s := Jet.pot_q ..

lemma pot_k (h : P.box.Regular) {t} (ht : t ∈ P.box.dom) :
    (P.pot X).k t = (P.state X t).k := Jet.pot_k h _ _ ht

lemma val_a (g : Gas) (s : ℝ) : (P.update X g).val (s,P.box.a s) = P.a s := by
  funext i
  simp [update, Jet.pi, anti, Box.prim_a]

lemma slope_a (g : Gas) (s : ℝ) : (P.update X g).slope (s,P.box.a s) .r = P.d s := by
  simp [update, Jet.pi, anti, Slot.order, Box.prim_a]

variable {P X} {n : ℕ} {M C : ℝ}

namespace Bounded
variable (h : P.Bounded X n M)
include h

lemma D_pos {t} (ht : t ∈ P.box.dom) : 0 < (P.state X t).D :=
  State.pos h.pos (h.region _ ht)

lemma x_le (s : ℝ) : |P.x s| ≤ M :=
  (le_max_left _ _).trans (h.region (s,P.box.a s) (h.anchor s)).1

lemma cont_state : ContinuousOn (P.state X) P.box.dom :=
  ((h.cd_x.continuous.comp continuous_fst).continuousOn).prodMk h.jet.cont

lemma valid_kjet : (P.kjet X).Valid P.box where
  cont := State.cd_k (n := 1) |>.continuous.comp_continuousOn h.cont_state
  cont_slope := ((State.cd_k.continuous_fderiv one_ne_zero).comp_continuousOn h.cont_state)
    |>.clm_apply (continuousOn_const.prodMk h.jet.cont_slope)
  deriv {s y} hy :=
    (State.cd_k.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivWithinAt y
      ((hasDerivWithinAt_const y _ (P.x s)).prodMk (h.jet.deriv hy))

lemma good (hc : Estimates M C) : (P.pot X).Good (3*C) := by
  refine h.valid_kjet.pot h.toRegular h.cd_q.continuous
    (fun t ht => hc.k.bound (h.region t ht)) (fun t ht => ?_)
  refine ((fderiv ℝ State.k _).le_opNorm _).trans ((mul_le_mul_of_nonneg_left ?_
    (norm_nonneg _)).trans (hc.dk (h.region t ht)))
  exact max_le (by simpa using h.pos.le) (h.bound _ ht)

lemma cont_src {g : Gas} {Z : ℝ} (hg : Material P.box g Z) (i : Slot) :
    ContinuousOn (P.src X g i) P.box.dom :=
  ((show ContinuousOn i.b (State.region M) from fun _ hz =>
    (i.cd_b (n := 1) (State.pos h.pos hz)).continuousAt.continuousWithinAt).comp
      h.cont_state (fun _ => h.region _)).add
    (((i.cd_c (n := 1)).continuous.comp_continuousOn h.cont_state).mul
      ((((i.cd_σ.comp h.cd_x).continuous.comp continuous_fst).continuousOn).mul (hg.cont _)))

lemma valid_update {g : Gas} {Z : ℝ} (hg : Material P.box g Z) :
    (P.update X g).Valid P.box :=
  Jet.valid_pi fun i => valid_anti h.toRegular _
    (continuous_pi_iff.mp h.cd_a.continuous i) h.cd_d.continuous (h.cont_src hg _)

lemma deriv_slope {g : Gas} {Z : ℝ} (hg : Material P.box g Z)
    {s y : ℝ} (hy : y ∈ P.box.seg s) :
    HasDerivWithinAt (fun r => (P.update X g).slope (s,r) .r)
      (P.src X g .r (s,y)) (P.box.seg s) y :=
  (h.derivWithin_prim (h.cont_src hg .r) hy).const_add (P.d s)

end Bounded
end Problem
end Solver
end

/-! ## Fixed point theorem -/

namespace Solver.Problem.Bounded
variable {P : Problem} {X : Jet Triple} {n : ℕ} {M C : ℝ}
variable (h : P.Bounded X n M)
include h

private lemma sec {f : State → ℝ} (hf : Size M C f) (s : ℝ) :
    SectionBound P.box s (fun t => f (P.state X t)) C where
  bound _ hy := hf.bound (h.region _ hy)
  lip x hx y hy := hf.lip (h.region _ hx) (h.region _ hy) (abs_nonneg _) (by
    refine max_le ?_ (h.jet.lip (fun _ hr => h.bound _ hr) hx hy)
    change ‖P.x s - P.x s‖ ≤ _
    simpa using mul_nonneg h.pos.le (abs_nonneg (x-y)))

private lemma row (hc : Estimates M C) (i : Slot) : (P.row X i).Good P.box i.order C where
  le := by cases i <;> decide
  cont_b := (hc.b i).cont.comp h.cont_state (fun _ => h.region _)
  cont_c := (hc.c i).cont.comp h.cont_state (fun _ => h.region _)
  cont_σ := (i.cd_σ.comp h.cd_x).continuous
  zero := by cases i <;> simp [Slot.order, Problem.row, Slot.b]
  b := h.sec (hc.b i)
  c := h.sec (hc.c i)
  low _ ht := hc.low i (h.region _ ht)
  σ s := hc.σ i (h.x_le s)

omit h in
private lemma uniform (hc : Estimates M C) (Z B : ℝ) :
    ∃ K ≥ 0, ∀ (P : Problem) (n : ℕ) (X : Jet Triple), P.Bounded X n M →
      ∀ T g, Material P.box g Z → Grade P.box g T B → (P.update X g).Lip P.box T K := by
  choose k hk using (fun i : Slot => Row.lip_anti i.order C Z B)
  obtain ⟨c, hc'⟩ := (finite_range k).bddAbove
  have hn : 0 ≤ max 0 c := le_max_left ..
  refine ⟨_, hn, fun P n X h T g hg hB s hs x hx y hy =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hn (abs_nonneg _))).mpr fun i => ?_⟩
  exact (hk i _ h.toRegular _ (h.row hc i) _ hg _ hB (fun s => P.a s i) P.d s hs x hx y hy).trans
    (mul_le_mul_of_nonneg_right ((hc' (mem_range_self i)).trans (le_max_right ..)) (abs_nonneg _))

variable {Y X₀ : Jet Triple} {W : Set (ℝ × ℝ)} {L d : ℝ}
variable (h' : P.Bounded Y n M) (hc : Estimates M C) (hd : 0 ≤ d)
variable (he : (P.basin X₀ W).Close L d X Y)
include h' hc hd he

private lemma diff {f : State → ℝ} (hf : Size M C f) (t) (ht : t ∈ P.box.dom) :
    |f (P.state X t) - f (P.state Y t)| ≤ C*d * P.box.weight L t.1 t.2 := by
  have hn := mul_nonneg hd (P.box.weight_pos L t.1 t.2).le
  rw [mul_assoc]
  refine hf.lip (h.region _ ht) (h'.region _ ht) hn
    (le_trans ?_ (le_mul_of_one_le_left hn hc.one))
  refine max_le ?_ (he t ht)
  change ‖P.x t.1 - P.x t.1‖ ≤ _
  simpa using hn

private lemma paired (hL : 0 ≤ L) :
    Paired P.box L (C*d) (P.pot X) (P.pot Y) :=
  Jet.pot_pair h.toRegular _ (mul_nonneg hc.pos.le hd) hL (h.diff h' hc hd he hc.k)

private lemma contract {η Z : ℝ} {g g' : Gas} (rate : Row.Rate C η L)
    (hg : Material P.box g Z) (hg' : Material P.box g' Z)
    (hm : (P.basin X₀ W).Member M (P.update X g))
    (cmp : Comparison P.box L η (C*d) g g') :
    (P.basin X₀ W).Close L (d/2) (P.update X g) (P.update Y g') := by
  refine fun t ht => (pi_norm_le_iff_of_nonneg (mul_nonneg
    (by positivity) (Box.weight_pos ..).le)).mpr fun i => ?_
  have pair : Row.Pair P.box C L d (P.row X i) (P.row Y i) :=
    ⟨rfl, h.diff h' hc hd he (hc.b i), h.diff h' hc hd he (hc.c i)⟩
  exact Row.compare (a := fun s => P.a s i) (v := P.d)
    h.toRegular (h.row hc i) (h'.row hc i) hc.pos hd rate pair hg hg'
    (fun _ ht => (norm_le_pi_norm _ i).trans ((hm.bound_slope _ ht).trans hc.le)) cmp ht

end Solver.Problem.Bounded

@[expose] public section

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.trans_sub0 {E : Type} [NormedAddCommGroup E]
    {x y : Hy E} {a : E} (hx : Near (𝓝 a) x) (h : Near (𝓝 0) (y-x)) : Near (𝓝 a) y := by
  simpa only [zero_add, sub_add_cancel] using h.add hx

namespace Solver
open scoped FilterAll

lemma near_mvt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : Hy ℝ}
    {M : ℝ} (hl : Ev (|b-a| ≤ M)) (f f' : Hy (ℝ → E))
    (h : ∀ x : Hy ℝ, Ev (x ∈ uIcc a b) →
      Ev (HasDerivWithinAt f (f' x) (uIcc a b) x) ∧ Near (𝓝 0) (f' x)) :
    Near (𝓝 0) (f b - f a) := by
  obtain ⟨r,hr,hp,hb⟩ := tiny_radius
    (fun r => ∀ x ∈ uIcc a b, ‖f' x‖ ≤ r)
    (fun r hr => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      filter_all _ => (¡((h x hx).2.norm.ev_lt (.const r) (by simpa))).le)
  have hd : Ev (∀ x ∈ uIcc a b, HasDerivWithinAt f (f' x) (uIcc a b) x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).1
  have : Near (𝓝 0) (r*M) := by simpa using hr.mul (.const M)
  exact squeeze_zero_norm' (filter_all _ =>
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le ¡hd ¡hb
      (by exact convex_Icc ..) left_mem_uIcc right_mem_uIcc).trans
        (mul_le_mul_of_nonneg_left ¡hl (¡hp).le)) this.tendsto

namespace Problem

structure Model (P : Hy Problem) (n : ℕ) (M : ℝ) (X₀ : Hy (Jet Triple)) : Prop where
  width : Ev (∀ s, P.box.width s ≤ M)
  bounded : Ev (P.Bounded X₀ n (M/2))
  anchor : ∀ s : Hy ℝ, Near (𝓝 0) (P.a s - X₀.val (s,P.box.a s))

/-- Basin trial: infinitesimal deviation in value, bounded slope, exact on W. -/
abbrev Trial (P : Hy Problem) (M : ℝ) (X₀ : Hy (Jet Triple)) (W : Hy (Set (ℝ × ℝ))) :=
  Basin.Trial (P.basin X₀ W) M

/-- One emission works in the iteration. The updated slopes too must be
infinitely close; we require this of the output, not of the trial itself. -/
structure Works (P : Hy Problem) (X₀ : Hy (Jet Triple)) (W : Hy (Set (ℝ × ℝ)))
    (X : Hy (Jet Triple)) (g : Hy Gas) (Z : ℝ) : Prop where
  material : Ev (Material P.box g Z)
  slope {t : Hy (ℝ × ℝ)} : Ev (t ∈ P.box.dom) →
    Near (𝓝 0) ((P.update X g).slope t - X₀.slope t)
  exact : Ev (∀ t ∈ P.box.dom, t ∈ W → (P.update X g).val t = X₀.val t)

namespace Model
open Ultra.Extensions
variable {P : Hy Problem} {n : ℕ} {X₀ X : Hy (Jet Triple)} {M C Z : ℝ}
  {W : Hy (Set (ℝ × ℝ))}
variable (h : Model P n M X₀)
include h

lemma reg : Ev (P.box.Regular) := filter_all _ => (¡h.bounded).toRegular

lemma length {s x y : Hy ℝ} (hx : Ev (x ∈ P.box.seg s)) (hy : Ev (y ∈ P.box.seg s)) :
    Ev (|y-x| ≤ M) := filter_all _ =>
  (Box.width_ge ¡hy ¡hx).trans ((¡h.width) s)

lemma bound_trial (hx : Trial P M X₀ W X) : Ev (P.Bounded X n M) := by
  have hp : 0 < M/2 := (h.bounded.exists).choose_spec.pos
  have hr : Ev (∀ t ∈ P.box.dom, P.state X t ∈ State.region M) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨z,hz,hn⟩ := (State.compact_region (M/2)).exists_near
      (filter_all _ => (¡h.bounded).region t ¡ht)
    have hu : Near (𝓝 z) (P.state X t) := hn.fst.prodMk (hn.snd.trans_sub0 (hx.near ht))
    have hn' := hu.norm.ev_lt (.const M) (by rarith [hp, hz.1])
    have hd := (Near.const (1/M)).ev_lt (hu.map_nhds (State.cd_D (n := 1)).continuous.continuousAt)
      (lt_of_lt_of_le (one_div_lt_one_div_of_lt hp (by rarith [hp])) hz.2)
    exact filter_all _ => ⟨(¡hn').le, (¡hd).le⟩
  exact filter_all _ => ⟨(¡h.bounded).toValid, (¡hx.member).toValid,
    by rarith [hp], ¡hr, (¡hx.member).bound_slope⟩

private lemma of_near (hv : Ev (X.Valid P.box))
    (ha : ∀ s : Hy ℝ, Near (𝓝 0) (X.val (s,P.box.a s) - X₀.val (s,P.box.a s)))
    (hs : ∀ {t : Hy (ℝ × ℝ)}, Ev (t ∈ P.box.dom) → Near (𝓝 0) (X.slope t - X₀.slope t))
    (he : Ev (∀ t ∈ P.box.dom, t ∈ W → X.val t = X₀.val t)) :
    Trial P M X₀ W X := by
  have hn {t : Hy (ℝ × ℝ)} (ht : Ev (t ∈ P.box.dom)) : Near (𝓝 0) (X.val t - X₀.val t) := by
    let s : Hy ℝ := t.1
    refine (ha s).trans_sub0 (near_mvt (h.length (filter_all _ => (¡h.reg).anchor s) ht)
      (fun y => X.val (s,y) - X₀.val (s,y)) (fun y => X.slope (s,y) - X₀.slope (s,y))
      (fun y hy => ?_))
    have hm : Ev ((s,y) ∈ P.box.dom) := filter_all _ => (¡h.reg).subset ¡ht ¡hy
    refine ⟨?_, hs hm⟩
    exact filter_all _ => (((¡hv).deriv ¡hm).sub ((¡h.bounded).jet.deriv ¡hm)).mono
      ((¡h.reg).subset ¡ht)
  have hp : 0 < M/2 := h.bounded.exists.choose_spec.pos
  have bound {x y : Hy Triple} (hx : Near (𝓝 0) (x-y)) (hy : Ev (‖y‖ ≤ M/2)) :
      Ev (‖x‖ ≤ M) :=
    filter_all _ => (norm_le_norm_sub_add x y).trans
      ((add_le_add (¡(hx.norm.ev_lt (.const (M/2)) (by rwa [norm_zero]))).le ¡hy).trans (by rarith))
  have vb : Ev (∀ t ∈ P.box.dom, ‖X.val t‖ ≤ M) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => bound (hn ht)
      (filter_all _ => (le_max_right _ _).trans ((¡h.bounded).region _ ¡ht).1)
  have sb : Ev (∀ t ∈ P.box.dom, ‖X.slope t‖ ≤ M) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => bound (hs ht)
      (filter_all _ => (¡h.bounded).bound _ ¡ht)
  exact ⟨(filter_all _ => ⟨¡hv, ¡vb, ¡sb, ¡he⟩), hn⟩

lemma trial : Trial P M X₀ W X₀ :=
  h.of_near (filter_all _ => (¡h.bounded).jet)
    (fun _ => (Near.const 0).congr (.of_forall (sub_self _).symm))
    (fun _ => (Near.const 0).congr (.of_forall (sub_self _).symm)) (.of_forall (by intros; rfl))

private lemma step (hx : Trial P M X₀ W X) {g : Hy Gas}
    (hw : Works P X₀ W X g Z) : Trial P M X₀ W (P.update X g) :=
  h.of_near (filter_all _ => (¡(h.bound_trial hx)).valid_update ¡hw.material)
    (fun s => (h.anchor s).congr (.of_forall (congrArg (· - _) (P.val_a X g s).symm)))
    hw.slope hw.exact

end Model

/-- Output. A genuine fixed point for the radial update. -/
structure Fixed (P : Problem) (X : Jet Triple) (g : Gas) (n : ℕ) (M B Z : ℝ) : Prop
    extends P.Bounded X n M where
  pot_good : (P.pot X).Good B
  material : Material P.box g Z
  same : X.Same (P.update X g) P.box

theorem solve {P : Hy Problem} {n : ℕ} {M C η L Z : ℝ} {X₀ : Hy (Jet Triple)}
    {W : Hy (Set (ℝ × ℝ))}
    (h : Model P n M X₀) (hc : Estimates M C) (rate : Row.Rate C η L)
    (emit : Hy (Pot → Gas))
    (hw : ∀ X : Hy (Jet Triple), Trial P M X₀ W X → Works P X₀ W X (emit (P.pot X)) Z)
    (hb : ∀ T : Hy ℝ, ∃ K : Hy ℝ, ∀ X : Hy (Jet Triple), Trial P M X₀ W X →
      Ev (Grade P.box (emit (P.pot X)) T K))
    (cmp : ∀ X Y : Hy (Jet Triple), Trial P M X₀ W X → Trial P M X₀ W Y → ∀ d : Hy ℝ,
      Ev (Paired P.box L d (P.pot X) (P.pot Y)) →
      Ev (Comparison P.box L η d (emit (P.pot X)) (emit (P.pot Y)))) :
    ∃ X : Hy (Jet Triple), Trial P M X₀ W X ∧ Ev (P.Fixed X (emit (P.pot X)) n M (3*C) Z) := by
  have r := Basin.iterate rate.pos.le h.reg h.width (h.trial (W := W)).member
    (fun X => P.update X (emit (P.pot X))) (fun X hx => h.step hx (hw X hx)) ?_ ?_
  · obtain ⟨X,hx,hf⟩ := r
    exact ⟨X,hx,filter_all _ => ⟨¡(h.bound_trial hx), (¡(h.bound_trial hx)).good hc,
      ¡(hw X hx).material, ¡hf⟩⟩
  · intro T
    obtain ⟨K,hk⟩ := hb T
    obtain ⟨k,he⟩ := ev_exists.mp (filter_all _ => Bounded.uniform hc Z K)
    exact ⟨k,(ev_and.mp he).1, fun X hx => filter_all _ =>
      (¡he).2 P n X ¡(h.bound_trial hx) T _ ¡(hw X hx).material ¡(hk X hx)⟩
  · intro X Y hx hy d hd he
    have x := h.bound_trial hx
    have y := h.bound_trial hy
    have c := cmp X Y hx hy (C*d) (filter_all _ => (¡x).paired ¡y hc ¡hd ¡he rate.pos.le)
    exact filter_all _ => (¡x).contract ¡y hc ¡hd ¡he rate
      ¡(hw X hx).material ¡(hw Y hy).material ¡(h.step hx (hw X hx)).member ¡c

end Problem
end Solver
end

/-! ## Regularity bootstrap -/

private lemma radial_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Box} (h : D.Regular) {j : ℕ} (hj : 1 ≤ (j : ℕ∞ω))
    (u u' : ℝ × ℝ → E) (F : (ℝ × ℝ) × E → E)
    (ha : ContDiff ℝ j D.a)
    (hu : ContDiff ℝ j (fun s => u (s,D.a s)))
    (hd : ∀ s, ∀ y ∈ D.inside s, HasDerivAt (fun r => u (s,r)) (u' (s,y)) y)
    (hc : ∀ s, ∀ y ∈ D.inside s, ContDiffAt ℝ j F ((s,y),u (s,y)))
    (he : ∀ s, ∀ y ∈ D.inside s, u' (s,y) = F ((s,y),u (s,y)))
    {s y : ℝ} (hy : y ∈ D.inside s) :
    ContDiffAt ℝ j u (s,y) ∧ ContDiffAt ℝ j u' (s,y) := by
  let v (p : ℝ × ℝ × E) := ((0 : ℝ), F ((p.2.1,p.1),p.2.2))
  let z s y := (s,u (s,y))
  have g := odeC_good v
  have cv s y (hy : y ∈ D.inside s) : ContDiffAt ℝ j v (y,z s y) :=
    contDiffAt_const.prodMk ((hc s y hy).comp (y,z s y)
      ((contDiffAt_snd.fst.prodMk contDiffAt_fst).prodMk contDiffAt_snd.snd))
  have sol s : (odeC v).Sol (z s) (D.inside s) := by
    refine fun y hy => ⟨(cv s y hy).of_le hj, ?_⟩
    have dy := hd s y hy
    rw [he s y hy] at dy
    exact ((hasDerivAt_const y s).prodMk dy).hasDerivWithinAt
  have eq s y (hy : y ∈ D.inside s) :=
    g.eq_of_sol isPreconnected_Ioo (sol s) (h.inside s) hy
  have fl := g.contDiffAt_flowMap (g.lives_of_sol isPreconnected_Ioo (sol s) (h.inside s) hy)
    hj (by simp) (fun r hr => by
      have hm := h.subset_inside hy hr
      exact (eq s r hm).symm ▸ cv s r hm)
  have cd : ContDiffAt ℝ j u (s,y) := by
    refine (fl.comp (s,y)
      (((ha.comp contDiff_fst).prodMk
        ((contDiff_fst.prodMk (hu.comp contDiff_fst)).prodMk contDiff_snd)).contDiffAt)
      ).snd.congr_of_eventuallyEq ?_
    exact (h.eventually hy).mono fun _ ht => congrArg Prod.snd (eq _ _ ht).symm
  exact ⟨cd, ((hc s y hy).comp (s,y) (contDiffAt_id.prodMk cd)).congr_of_eventuallyEq
    ((h.eventually hy).mono fun _ ht => he _ _ ht)⟩

@[expose] public section

namespace Solver.Problem

def GasCd (P : Problem) (g : Gas) (j : ℕ) : Prop :=
  ∀ s, ∀ y ∈ P.box.inside s, ∀ u, ContDiffAt ℝ j g ((s,y),u)

namespace Fixed
variable {P : Problem} {X : Jet Triple} {g : Gas} {n j : ℕ} {M B Z s y : ℝ}
variable (h : P.Fixed X g n M B Z)
include h

lemma anchor_val (s : ℝ) : X.val (s,P.box.a s) = P.a s :=
  (h.same.val (h.anchor s)).trans (P.val_a ..)

lemma anchor_slope (s : ℝ) : X.slope (s,P.box.a s) .r = P.d s :=
  (congrFun (h.same.slope (h.anchor s)) _).trans (P.slope_a ..)

lemma deriv (i : Slot) (hy : y ∈ P.box.inside s) :
    HasDerivAt (fun r => X.val (s,r) i) (X.slope (s,y) i) y :=
  hasDerivAt_pi.mp (h.jet.derivAt hy) i

lemma deriv_r (hy : y ∈ P.box.inside s) :
    HasDerivAt (fun r => X.slope (s,r) .r) (P.src X g .r (s,y)) y :=
  ((h.deriv_slope h.material (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
    |>.congr_of_eventuallyEq ((eventually_mem_set.mpr (Icc_mem_nhds hy.1 hy.2)).mono
      fun r hr => congrFun (h.same.slope (show (s,r) ∈ P.box.dom from hr)) _)

lemma eq_src {i : Slot} (hi : i ≠ .r) {t} (ht : t ∈ P.box.dom) :
    X.slope t i = P.src X g i t := (congrFun (h.same.slope ht) i).trans (by cases i <;> trivial)

lemma support (hy : y ∈ P.box.inside s) :
    ∃ Z, ∀ᶠ t in 𝓝 (s,y), ∀ u, g (t,u) ≠ 0 → u ∈ Ioo 0 Z :=
  ⟨Z, (h.eventually hy).mono fun _ ht => h.material.support _ (Ioo_subset_Icc_self ht)⟩

lemma cd_moment (hg : P.GasCd g j) (hy : y ∈ P.box.inside s) (i : ℕ) :
    ContDiffAt ℝ j (moment g i) (s,y) :=
  Pulse.cd_moment (hg s y hy) (h.support hy) i

lemma cd_jet (hp : 1 ≤ (j : ℕ∞ω)) (hj : (j : ℕ∞ω) ≤ n)
    (hg : P.GasCd g j) (hy : y ∈ P.box.inside s) :
    ContDiffAt ℝ j X.val (s,y) ∧ ContDiffAt ℝ j X.slope (s,y) := by
  let z (p : (ℝ × ℝ) × State) : State := (P.x p.1.1,p.2.2)
  let f (i : Slot) p := i.b (z p) + i.c (z p) * (i.σ (z p).1 * moment g i.order p.1)
  have reg := radial_cd h.toRegular hp (fun t => (X.slope t .r,X.val t))
    (fun t => (P.src X g .r t, X.slope t))
    (fun p => (f .r p, fun i => if i = .r then p.2.1 else f i p))
    (h.cd_anchor.of_le hj) ?_ ?_ ?_ ?_ hy
  · exact ⟨reg.1.snd, reg.2.snd⟩
  · simp only [h.anchor_slope, h.anchor_val]
    exact (h.cd_d.prodMk h.cd_a).of_le hj
  · exact fun _ _ hy => (h.deriv_r hy).prodMk (h.jet.derivAt hy)
  · intro s y hy
    let p := ((s,y), X.slope (s,y) .r, X.val (s,y))
    have cz : ContDiffAt ℝ j z p :=
      (((h.cd_x.of_le hj).comp contDiff_fst.fst).prodMk contDiff_snd.snd).contDiffAt
    have hz : 0 < (z p).D := h.D_pos (Ioo_subset_Icc_self hy)
    have cf (i : Slot) : ContDiffAt ℝ j (f i) p :=
      ((i.cd_b hz).comp p cz).add ((i.cd_c.contDiffAt.comp p cz).mul
        ((i.cd_σ.contDiffAt.comp p cz.fst).mul
          ((h.cd_moment hg hy i.order).comp (f := Prod.fst) p contDiffAt_fst)))
    refine (cf .r).prodMk (contDiffAt_pi.mpr fun i => ?_)
    cases i with
    | r => exact contDiffAt_snd.fst
    | _ => exact cf _
  · intro s y hy
    refine Prod.ext rfl (funext fun i => ?_)
    dsimp only
    split
    · subst i; rfl
    · exact h.eq_src (by assumption) (Ioo_subset_Icc_self hy)

lemma smooth (hp : 1 ≤ (j : ℕ∞ω)) (hj : (j : ℕ∞ω) ≤ n)
    (hg : P.GasCd g j) (hy : y ∈ P.box.inside s) :
    (P.pot X).Smooth j (s,y) := by
  have st {r} (hr : r ∈ P.box.inside s) : ContDiffAt ℝ j (P.state X) (s,r) :=
    ((h.cd_x.of_le hj).comp contDiff_fst).contDiffAt.prodMk (h.cd_jet hp hj hg hr).1
  have ck {r} (hr : r ∈ P.box.inside s) : ContDiffAt ℝ j (P.kjet X).val (s,r) :=
    State.cd_k.contDiffAt.comp _ (st hr)
  have dm : ∀ᶠ t in 𝓝 (s,y), t ∈ P.box.dom :=
    (h.eventually hy).mono fun _ ht => Ioo_subset_Icc_self ht
  constructor
  · exact (((h.cd_q.of_le hj).comp contDiff_fst).contDiffAt.sub (Box.cd_prim
      (h.cd_anchor.of_le hj).contDiffAt
      (fun _ hr => ck (h.subset_inside hy hr)))).congr_of_eventuallyEq
        (dm.mono fun _ ht => Jet.pot_q_eq h.toRegular _ _ ht)
  · exact (ck hy).congr_of_eventuallyEq (dm.mono fun _ => Jet.pot_k h.toRegular _ _)
  · have cs : ContDiffAt ℝ j (P.kjet X).slope (s,y) :=
      ((State.cd_k.fderiv_right le_rfl).contDiffAt.comp _ (st hy)).clm_apply
        (contDiffAt_const.prodMk (h.cd_jet hp hj hg hy).2)
    exact cs.congr_of_eventuallyEq (dm.mono fun _ => Jet.pot_ky h.toRegular _ _)

end Fixed

structure Strong (P : Problem) (X : Jet Triple) (g : Gas) (n : ℕ) (M B Z : ℝ) : Prop
    extends P.Fixed X g n M B Z where
  cd : P.GasCd g n

variable {P : Problem} {X : Jet Triple} {g : Gas} {n : ℕ} {M B Z s y : ℝ}

lemma Fixed.strong (h : P.Fixed X g n M B Z)
    (gain : ∀ j : ℕ, j < n →
      (∀ s, ∀ y ∈ P.box.inside s, (P.pot X).Smooth j (s,y)) → P.GasCd g (j+1)) :
    P.Strong X g n M B Z := by
  suffices hu : ∀ j, 1 ≤ j → j ≤ n → P.GasCd g j from ⟨h, hu _ h.one le_rfl⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _ s y hy u
    simpa only [Nat.cast_one] using h.material.cd (s,y) (Ioo_subset_Icc_self hy) u
  | succ j hj ih =>
    intro hj'
    have jl := Nat.le_of_succ_le hj'
    exact gain j hj' (fun _ _ => h.smooth (by exact_mod_cast hj)
      (by exact_mod_cast jl) (ih jl))

end Solver.Problem
end

/-! ## Conversion to radial fields -/

@[expose] public section

lemma dy_deriv {f : Data} {s y : ℝ} (hf : DifferentiableAt ℝ f (s,y)) :
    HasDerivAt (fun r => f (s,r)) (Pulse.dy f (s,y)) y :=
  hf.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const y s).prodMk (hasDerivAt_id' y))

namespace Solver.Problem

def pulse (P : Problem) (X : Jet Triple) (g : Gas) : Pulse where
  q := (P.pot X).q
  k := (P.pot X).k
  R t := P.x t.1 * (P.state X t).D
  l t := -P.x t.1 * X.slope t .r / (P.state X t).D
  P t := (P.state X t).D^2 * (P.state X t).T / P.x t.1
  gas := g

namespace Strong
variable {P : Problem} {X : Jet Triple} {g : Gas} {n : ℕ} {M B Z s y : ℝ}
variable (h : P.Strong X g n M B Z)
include h

lemma hp : 1 ≤ (n : ℕ∞ω) := by exact_mod_cast h.one

lemma cd_state (hy : y ∈ P.box.inside s) :
    ContDiffAt ℝ n (P.state X) (s,y) :=
  (h.cd_x.comp contDiff_fst).contDiffAt.prodMk (h.cd_jet h.hp le_rfl h.cd hy).1

lemma cd_D (hy : y ∈ P.box.inside s) :
    ContDiffAt ℝ n (fun t => (P.state X t).D) (s,y) :=
  State.cd_D.contDiffAt.comp (s,y) (h.cd_state hy)

lemma posD (hy : y ∈ P.box.inside s) : 0 < (P.state X (s,y)).D :=
  h.D_pos (Ioo_subset_Icc_self hy)

lemma base (hy : y ∈ P.box.inside s) : (P.pulse X g).BaseRegular n (s,y) :=
  let sm := h.smooth h.hp le_rfl h.cd hy
  ⟨sm.cd_q, sm.cd_k, (h.cd_x.comp contDiff_fst).contDiffAt.mul (h.cd_D hy),
    h.cd s y hy, h.support hy⟩

lemma regular (hy : y ∈ P.box.inside s) (hx : P.x s ≠ 0) :
    (P.pulse X g).Regular n (s,y) := by
  have cs := contDiffAt_pi.mp (h.cd_jet h.hp le_rfl h.cd hy).2 .r
  have cx := (h.cd_x.comp contDiff_fst).contDiffAt (x := (s,y))
  exact ⟨h.base hy, (cx.neg.mul cs).div (h.cd_D hy) (h.posD hy).ne',
    (((h.cd_D hy).pow _).mul (State.cd_T.contDiffAt.comp (s,y) (h.cd_state hy))).div cx hx⟩

lemma nz : (n : ℕ∞ω) ≠ 0 := ne_of_gt (zero_lt_one.trans_le h.hp)

lemma dy_q (hy : y ∈ P.box.inside s) :
    Pulse.dy (P.pulse X g).q (s,y) = -(P.pulse X g).k (s,y) :=
  (dy_deriv ((h.base hy).cd_q.differentiableAt h.nz)).unique (h.pot_good.dq s y)

private lemma dD (hy : y ∈ P.box.inside s) :
    HasDerivAt (fun r => (P.state X (s,r)).D) (P.x s * X.slope (s,y) .r) y :=
  ((h.deriv .r hy).const_mul (P.x s)).const_add 1

private lemma dy_R (hy : y ∈ P.box.inside s) :
    Pulse.dy (P.pulse X g).R (s,y) = -(P.pulse X g).l (s,y) * (P.pulse X g).R (s,y) := by
  refine (dy_deriv ((h.base hy).cd_R.differentiableAt h.nz)).unique
    (((h.dD hy).const_mul (P.x s)).congr_deriv ?_)
  have hd := h.posD hy
  simp only [pulse]
  field_simp

private lemma dy_l (hy : y ∈ P.box.inside s) (hx : P.x s ≠ 0) :
    Pulse.dy (P.pulse X g).l (s,y) = (P.pulse X g).l (s,y)^2 - (P.pulse X g).D (s,y) := by
  have hd := h.posD hy
  refine (dy_deriv ((h.regular hy hx).cd_l.differentiableAt h.nz)).unique
    ((((h.deriv_r hy).const_mul (-P.x s)).div (h.dD hy) hd.ne').congr_deriv ?_)
  simp only [src, row, Row.src, Slot.b, Slot.c, Slot.σ, Slot.order, Pulse.D, Pulse.μ, pulse,
    moment, μ]
  field_simp
  rarith

private lemma dP (hy : y ∈ P.box.inside s) (hx : P.x s ≠ 0) :
    HasDerivAt (fun r => (P.pulse X g).P (s,r))
      ((1 - 2*(P.pulse X g).A (s,y) - (P.pulse X g).C (s,y))/2) y := by
  have dt : HasDerivAt (fun r => (P.state X (s,r)).T) (P.x s * X.slope (s,y) .t) y :=
    ((h.deriv .t hy).const_mul (P.x s)).const_add 1
  have hd := h.posD hy
  apply ((((h.dD hy).pow 2).mul dt).div_const (P.x s)).congr_deriv
  have ht : (s,y) ∈ P.box.dom := Ioo_subset_Icc_self hy
  rw [h.eq_src (i := .t) (by decide) ht]
  simp only [src, row, Row.src, Slot.b, Slot.c, Slot.σ, Slot.order, Pulse.A, Pulse.C, Pulse.μ,
    pulse, moment, μ, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  rarith

lemma k_eq (hy : y ∈ P.box.seg s) (hx : P.x s ≠ 0) :
    (P.pulse X g).k (s,y) = X.val (s,y) .h - 3*((P.pulse X g).P (s,y) - 1/P.x s) := by
  refine (P.pot_k X h.toRegular hy).trans ?_
  simp only [State.k, pulse, State.D, State.T, state]
  field_simp
  rarith

private lemma dy_k (hy : y ∈ P.box.inside s) (hx : P.x s ≠ 0) :
    Pulse.dy (P.pulse X g).k (s,y) =
      -2 + 3*(P.pulse X g).A (s,y) + 3*(P.pulse X g).C (s,y) := by
  apply (dy_deriv ((h.base hy).cd_k.differentiableAt h.nz)).unique
  have d := (h.deriv .h hy).sub (((h.dP hy hx).sub_const (1/P.x s)).const_mul 3)
  refine (d.congr_deriv ?_).congr_of_eventuallyEq
    ((eventually_mem_set.mpr (Icc_mem_nhds hy.1 hy.2)).mono fun _ hr => h.k_eq hr hx)
  have e : X.slope (s,y) .h = -(1/2) + 3/2*(P.pulse X g).C (s,y) := by
    refine (h.eq_src (i := .h) (t := (s,y)) (by decide) (Ioo_subset_Icc_self hy)).trans ?_
    simp only [src, row, Row.src, Slot.b, Slot.c, Slot.σ, Slot.order, Pulse.C, Pulse.μ, pulse,
      moment, μ]
    rarith
  rw [e]
  rarith

lemma along {ν : ℝ} (hy : y ∈ P.box.inside s) (hx : P.x s ≠ 0)
    (hl : (P.pulse X g).Law ν (s,y)) : (P.pulse X g).Along ν (s,y) :=
  ⟨hl, h.dy_k hy hx, h.dy_R hy, h.dy_l hy hx,
    (dy_deriv ((h.regular hy hx).cd_P.differentiableAt h.nz)).unique (h.dP hy hx)⟩

end Strong

end Solver.Problem
end
end Sphere.Adia

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
