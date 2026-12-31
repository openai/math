module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Patch

/-!
# Twice correcting a CSS solution family

Here is the nonlinear mechanism of Ab/Xb. Given the tangent and positivity
data, make the first correction to the equations, preserving a low jet of
the metric exactly. Then make a second correction, this time inserting a
new tangent at fourth order, controlling the next metric reading.

Enforcing positivity with probes is useful for simultaneous angular control.
A probe in the square-root field comes in at order **one** of the amplitude.
It contributes at order two to the brightness and hence belongs in the
first tangent equation (taken in signed brightness variables). Disjointness
also kills a cubic term here.

The corrections must have the right regularity in *all* parameters; it
suffices to do finitely many operations with losses. The retraction is
available only locally. We give a gluing argument (using that the reference
seeds are parametrized by a line). It uses just two nested retractions,
the second set up at lower regularity than the first.

This file is abstracted over the equation map. The two hypotheses are
`Smooth` (evaluation preserves regularity at the reference) and `Cover`
(locally available retractions, with a property for smoothly divisible
defects). Both at finite orders, with losses.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section

namespace Steer
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Render

structure System where
  base : ℝ → Seed
  α : ℝ
  eqn : Seed → Tensor

/-- Pass to brightness. -/
def lit (x : Seed) : Seed := (x.1, x.2 ^ 2)

/-- Tangent in brightness variables, with extra (signed-sense) brightness. -/
def bend (x t : Seed) (d : Launch) : Seed :=
  (t.1, (2:ℝ) • (x.2 * t.2) + d)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : P} {k l m : ℕ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SeedAt.lit {x : P → Seed} (hx : SeedAt 1 k x p) :
    SeedAt 2 k (fun z => lit (x z)) p := ⟨hx.fst, hx.snd.sq⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SeedAt.bend {x t : P → Seed} {d : P → Launch}
    (hx : SeedAt 1 k x p) (ht : SeedAt 1 k t p) (hd : PhaseAt 2 k d p) :
    SeedAt 2 k (fun z => bend (x z) (t z) (d z)) p :=
  ⟨ht.fst, ((hx.snd.mul ht.snd).smul contDiffAt_const).add hd⟩

namespace System
variable (s : System)

def Solves (x : Seed) : Prop := Cap s.α (s.eqn (lit x))

/-- Zero directional derivative on the region; both seeds in signed variables. -/
def Tangent (y h : Seed) : Prop :=
  ∀ w ∈ region s.α, HasDerivAt (fun t : ℝ => s.eqn (y + t • h) w) 0 0

def Admits (x t : Seed) (d : Launch) : Prop :=
  s.Tangent (lit x) (bend x t d)

/-- Regularity on evaluation. Indexed low-to-high. -/
structure Smooth (k l : ℕ) : Prop where
  le : k ≤ l
  eval {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {a : ℝ} {p : P} {y : P → Seed} :
    SeedAt 2 l y p → y p = lit (s.base a) → RegAt (k+2) (s.eqn ∘ y) p

/-- Defect on the region has a global lift divisible by a power. -/
def Defect (k m : ℕ) (y : P × ℝ → Seed) (p : P) : Prop :=
  ∃ r, RegAt k r (p, (0:ℝ)) ∧ ∀ᶠ z in 𝓝 (p, (0:ℝ)), ∀ w ∈ region s.α,
    s.eqn (y z) w = z.2 ^ m • r z w

/-- The step of correcting x by adding d preserves jets. -/
def Divides (k m : ℕ) (d : P × ℝ → Seed) (p : P) : Prop :=
  ∃ q, SeedAt 1 k q (p, (0:ℝ)) ∧ ∀ᶠ z in 𝓝 (p, (0:ℝ)), d z = z.2 ^ m • q z

structure Accepts (k m : ℕ) (x d : P × ℝ → Seed) (p : P) : Prop where
  divides : Divides k m d p
  exact_near : ∀ᶠ z in 𝓝 (p, (0:ℝ)),
    s.Solves (x z + d z) ∧ (s.Solves (x z) → d z = 0)

/-- Good local correction action at a. -/
def Can (k l : ℕ) (a : ℝ) (d : Seed → Seed) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {p : P} {m : ℕ} {x : P × ℝ → Seed},
    m ≠ 0 → SeedAt 1 l x (p, 0) → x (p, 0) = s.base a →
    s.Defect l m (lit ∘ x) p → s.Accepts k m x (d ∘ x) p

structure Cover (k l : ℕ) : Prop where
  le : k ≤ l
  cover : ∀ a : ℝ, ∃ d, ∀ᶠ b in 𝓝 a, s.Can k l b d

variable {s} {x y : P × ℝ → Seed}

/-- Restoration within a cover indexed in low-to-high regularity.
`Restore k l` means data at l can be restored at k. -/
def Restore (s : System) (k l : ℕ) : Prop :=
  ∃ i j, s.Cover k i ∧ s.Smooth i j ∧ s.Cover j l

/-- Cost for a complete correction: defect production, then restoration. -/
def Step (s : System) (k l : ℕ) : Prop :=
  ∃ j, s.Restore k j ∧ s.Smooth j l

lemma Restore.le (h : s.Restore k l) : k ≤ l := by
  obtain ⟨_, _, u, v, w⟩ := h
  exact u.le.trans (v.le.trans w.le)

lemma Step.le (h : s.Step k l) : k ≤ l := by
  obtain ⟨_, u, v⟩ := h
  exact u.le.trans v.le

lemma Defect.of_le (h : s.Defect k m x p) (hl : l ≤ k) : s.Defect l m x p := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.of_le hl, e⟩

lemma Defect.congr (h : s.Defect k m x p) (he : y =ᶠ[𝓝 (p, 0)] x) :
    s.Defect k m y p := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr, (he.and e).mono fun _ ⟨eq, h⟩ => eq.symm ▸ h⟩

lemma defect_of_solves (h : ∀ᶠ z in 𝓝 (p, 0), s.Solves (x z)) :
    s.Defect k m (lit ∘ x) p :=
  ⟨_, .zero, h.mono fun _ e w hw => (e w hw).trans (smul_zero _).symm⟩

lemma Divides.congr (h : Divides k m x p) (he : y =ᶠ[𝓝 (p, 0)] x) : Divides k m y p := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨_, hq, he.trans e⟩

lemma Divides.canonical (h : Divides k m x p) :
    SeedAt 1 k (ampQuot m x) (p, 0) ∧
    ∀ᶠ z in 𝓝 (p, (0:ℝ)), x z = z.2 ^ m • ampQuot m x z := by
  obtain ⟨q, hq, e⟩ := h
  have he := ampQuot_eventuallyEq e
    ((hq.eventually one_ne_zero).mono fun _ v => v.continuousAt)
  refine ⟨hq.congr he, ?_⟩
  filter_upwards [e, he] with z e he
  exact e.trans (by rw [he])

lemma Divides.reg (h : Divides k m x p) : SeedAt 1 k x (p, 0) := by
  obtain ⟨q, hq, e⟩ := h
  exact (hq.smul (contDiffAt_snd.pow m)).congr e

lemma Divides.base (h : Divides k m x p) (hm : m ≠ 0) : x (p, 0) = 0 := by
  obtain ⟨q, -, e⟩ := h
  simpa only [zero_pow hm, zero_smul] using e.self_of_nhds

lemma Divides.of_le (h : Divides k m x p) (hl : l ≤ k) : Divides l m x p := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨_, hq.of_le hl, e⟩

lemma Divides.add (hx : Divides k m x p) (hy : Divides k m y p) :
    Divides k m (fun z => x z + y z) p := by
  obtain ⟨q, hq, e⟩ := hx
  obtain ⟨v, hv, f⟩ := hy
  refine ⟨_, hq.add hv, ?_⟩
  filter_upwards [e, f] with z e f
  rw [e, f, smul_add]

lemma Divides.smul (h : Divides k m x p) {a : P × ℝ → ℝ} (ha : ContDiffAt ℝ k a (p, 0)) :
    Divides k m (fun z => a z • x z) p := by
  obtain ⟨q, hq, e⟩ := h
  refine ⟨_, hq.smul ha, ?_⟩
  filter_upwards [e] with z e
  rw [e, smul_comm]

lemma Accepts.congr {d d' : P × ℝ → Seed} (h : s.Accepts k m x d p)
    (he : d' =ᶠ[𝓝 (p, 0)] d) : s.Accepts k m x d' p where
  divides := h.divides.congr he
  exact_near := (he.and h.exact_near).mono fun _ ⟨eq, h⟩ => eq.symm ▸ h

/-! ## Secant rules -/

private def secant (s : System) (x y : P × ℝ → Seed) :=
  divField fun t : (P × ℝ) × ℝ => s.eqn (x t.1 + t.2 • y t.1)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private lemma secant_eq (s : System) (x y : P × ℝ → Seed) (z t w) :
    s.eqn (x z + t • y z) w = s.eqn (x z) w + t • s.secant x y (z, t) w := by
  rw [secant, divField, smul_dslope, zero_smul, add_zero, add_sub_cancel]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private lemma secant_zero {z} (h : s.Tangent (x z) (y z)) : Cap s.α (s.secant x y (z, 0)) :=
  fun w hw => by rw [secant, divField, dslope_same]; exact (h w hw).deriv

private lemma diagonal {d : (P × ℝ) × ℝ → Tensor}
    (h : RegAt k d ((p, 0), 0)) (hm : m ≠ 0) :
    RegAt k (fun z : P × ℝ => d (z, z.2 ^ m)) (p, 0) :=
  RegAt.comp (by simpa [hm]) (contDiffAt_id.prodMk (contDiffAt_snd.pow m))

variable [FiniteDimensional ℝ P] {a : ℝ}

private lemma Smooth.secant_reg (hs : s.Smooth k l)
    (hx : SeedAt 2 l x (p, 0)) (hy : SeedAt 2 l y (p, 0))
    (hb : x (p, 0) = lit (s.base a)) :
    RegAt (k+1) (s.secant x y) ((p, 0), 0) := by
  apply RegAt.divField
  apply hs.eval (a := a)
  · exact SeedAt.add (hx.comp (m := Prod.fst) (q := ((p, 0), 0)) contDiffAt_fst)
      ((hy.comp (m := Prod.fst) (q := ((p, 0), (0:ℝ))) contDiffAt_fst).smul contDiffAt_snd)
  · simpa using hb

lemma Smooth.perturb (hs : s.Smooth k l)
    (h : s.Defect k m x p) (hm : m ≠ 0)
    (hx : SeedAt 2 l x (p, 0)) (hy : SeedAt 2 l y (p, 0))
    (hb : x (p, 0) = lit (s.base a)) :
    s.Defect k m (fun z => x z + z.2 ^ m • y z) p := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨_, hr.add ((diagonal (hs.secant_reg hx hy hb) hm).of_le (Nat.le_succ _)), ?_⟩
  filter_upwards [e] with z e
  intro w hw
  rw [secant_eq, e w hw, Pi.add_apply, smul_add]

lemma Smooth.twice (hs : s.Smooth k l)
    (h : s.Defect k (m+m) x p) (hm : m ≠ 0)
    (hx : SeedAt 2 l x (p, 0)) (hy : SeedAt 2 l y (p, 0))
    (hb : x (p, 0) = lit (s.base a))
    (ht : ∀ᶠ z in 𝓝 (p, 0), s.Tangent (x z) (y z)) :
    s.Defect k (m+m) (fun z => x z + z.2 ^ m • y z) p := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨_, hr.add (diagonal (hs.secant_reg hx hy hb).divField hm), ?_⟩
  filter_upwards [e, ht] with z e ht
  intro w hw
  have eq : z.2 ^ m • divField (s.secant x y) (z, z.2 ^ m) w =
      s.secant x y (z, z.2 ^ m) w := by
    rw [divField, smul_dslope, secant_zero ht w hw, sub_zero]
  rw [secant_eq, e w hw, Pi.add_apply, smul_add, pow_add]
  congr 1
  rw [mul_smul, eq]

lemma Smooth.extra (hs : s.Smooth k l)
    (h : s.Defect k (m+1) x p) (hm : m ≠ 0)
    (hx : SeedAt 2 l x (p, 0)) (hy : SeedAt 2 l y (p, 0))
    (hb : x (p, 0) = lit (s.base a))
    (ht : ∀ᶠ q in 𝓝 p, s.Tangent (x (q, 0)) (y (q, 0))) :
    s.Defect k (m+1) (fun z => x z + z.2 ^ m • y z) p := by
  obtain ⟨r, hr, e⟩ := h
  let d z := s.secant x y (z, z.2 ^ m)
  have hd : RegAt (k+1) d (p, 0) := diagonal (hs.secant_reg hx hy hb) hm
  refine ⟨_, hr.add hd.divField, ?_⟩
  filter_upwards [e, continuous_fst.continuousAt.eventually ht] with z e ht
  intro w hw
  have hz : d (z.1, 0) w = 0 := by
    simp only [d, zero_pow hm]
    exact secant_zero ht w hw
  have eq : z.2 • divField d z w = d z w := by
    rw [divField, smul_dslope, hz, sub_zero]
  rw [secant_eq, e w hw, Pi.add_apply, smul_add, pow_succ]
  congr 1
  rw [mul_smul, eq]

/-- Conversely, two exact solutions differing at order m
give a tangent in their leading difference. -/
lemma Smooth.tangent (hs : s.Smooth k l) (hm : m ≠ 0)
    (hx : SeedAt 2 l x (p, 0)) (hy : SeedAt 2 l y (p, 0))
    (hb : x (p, 0) = lit (s.base a))
    (he : ∀ᶠ z in 𝓝 (p, 0), Cap s.α (s.eqn (x z)) ∧
      Cap s.α (s.eqn (x z + z.2 ^ m • y z))) :
    s.Tangent (x (p, 0)) (y (p, 0)) := by
  intro w hw
  have c := tendsto_pi_nhds.mp (hs.secant_reg hx hy hb).continuousAt w
  have t : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have r := tendsto_const_nhds (x := p) |>.prodMk_nhds t
  have tm := t.pow m
  rw [zero_pow hm] at tm
  have h₀ : s.secant x y ((p, 0), 0) w = 0 := by
    refine tendsto_nhds_unique (c.comp (r.prodMk_nhds tm)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, r.eventually he] with u hu e
    have h := e.2 w hw
    rw [secant_eq, e.1 w hw, zero_add] at h
    exact ((smul_eq_zero_iff_right (pow_ne_zero m hu)).mp h).symm
  rw [h₀] at c
  exact hasDerivAt_iff_tendsto_slope.mpr ((c.comp (tendsto_const_nhds.prodMk_nhds t)).congr'
    (mem_of_superset self_mem_nhdsWithin fun _ hu => dslope_of_ne _ hu))

lemma lit_add (x t : Seed) (a : ℝ) :
    lit (x + a • t) = lit x + a • bend x t (a • t.2 ^ 2) := by
  refine Prod.ext rfl ?_
  funext u v
  simp only [lit, bend, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
    Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
  ring

lemma Smooth.add (hs : s.Smooth k l)
    (h : s.Defect k m (lit ∘ x) p) (hm : m ≠ 0)
    (hx : SeedAt 1 l x (p, 0)) (hb : x (p, 0) = s.base a)
    (hy : Divides l m y p) :
    s.Defect k m (fun z => lit (x z + y z)) p := by
  obtain ⟨t, ht, e⟩ := hy
  refine (hs.perturb h hm hx.lit
    (hx.bend ht (ht.snd.sq.smul (contDiffAt_snd.pow m))) (congrArg lit hb)).congr ?_
  filter_upwards [e] with z e
  rw [e]
  exact lit_add ..

lemma Smooth.second (hs : s.Smooth k l)
    (sol : ∀ᶠ z in 𝓝 (p, 0), s.Solves (x z))
    (hx : SeedAt 1 l x (p, 0)) (hy : SeedAt 1 l y (p, 0))
    (hb : x (p, 0) = s.base a)
    (ht : ∀ᶠ q in 𝓝 p, s.Admits (x (q, 0)) (y (q, 0)) 0) :
    s.Defect k 5 (fun z => lit (x z + z.2 ^ 4 • y z)) p := by
  simp only [lit_add]
  refine hs.extra (m := 4) (defect_of_solves sol) (by decide) hx.lit
    (hx.bend hy (hy.snd.sq.smul (contDiffAt_snd.pow 4))) (congrArg lit hb) ?_
  filter_upwards [ht] with q h
  simpa [Admits] using h

/-- Seed to first order in the metric; the probe `f` enters already
to linear order in the amplitude. -/
def pulse (x y : Seed) (f : Launch) (t : ℝ) : Seed :=
  x + t • ((0, f) : Seed) + t^2 • y

lemma lit_pulse (x y : Seed) (f : Launch) (t : ℝ) (hx : x.2 * f = 0) (hy : y.2 * f = 0) :
    lit (pulse x y f t) =
      lit x + t^2 • bend x y (f^2) + t^4 • ((0, y.2 ^ 2) : Seed) := by
  apply Prod.ext
  · simp [lit, pulse, bend]
  · funext u v
    have h : x.2 u v * f u v = 0 := congrFun (congrFun hx u) v
    have g : y.2 u v * f u v = 0 := congrFun (congrFun hy u) v
    simp only [lit, pulse, bend, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
    linear_combination (2*t)*h + (2*t^3)*g

variable {f : P × ℝ → Launch}

omit [FiniteDimensional ℝ P] in
lemma pulse_reg
    (hx : SeedAt 1 l x (p, 0)) (hy : SeedAt 1 l y (p, 0)) (hf : PhaseAt 1 l f (p, 0)) :
    SeedAt 1 l (fun z => pulse (x z) (y z) (f z) z.2) (p, 0) :=
  (hx.add ((SeedAt.pair .zero hf).smul contDiffAt_snd)).add (hy.smul (contDiffAt_snd.pow _))

structure ProbeOk (s : System) (x y : Seed) (f : Launch) : Prop where
  solves : s.Solves x
  vanish : x.2 * f = 0
  joint : y.2 * f = 0
  admits : s.Admits x y (f ^ 2)

lemma Smooth.pulse_defect (hs : s.Smooth k l)
    (hx : SeedAt 1 l x (p, 0)) (hy : SeedAt 1 l y (p, 0)) (hf : PhaseAt 1 l f (p, 0))
    (hb : x (p, 0) = s.base a)
    (ht : ∀ᶠ z in 𝓝 (p, 0), s.ProbeOk (x z) (y z) (f z)) :
    s.Defect k 4 (fun z => lit (pulse (x z) (y z) (f z) z.2)) p := by
  have h := hs.twice (m := 2) (defect_of_solves (ht.mono fun _ e => e.solves))
    (by decide) hx.lit (hx.bend hy hf.sq) (congrArg lit hb) (ht.mono fun _ e => e.admits)
  refine (hs.perturb (a := a) h (by decide)
    (hx.lit.add ((hx.bend hy hf.sq).smul (contDiffAt_snd.pow 2)))
    (SeedAt.pair .zero hy.snd.sq) ?_).congr ?_
  · simp [hb]
  · filter_upwards [ht] with z e
    exact lit_pulse _ _ _ _ e.vanish e.joint

/-! ## A single global retraction with parameters -/

private def cut (u : ℝ) : ℝ := Real.smoothTransition (2*u)

private lemma cut_or (u : ℝ) : cut u = 1 ∨ cut (1-u) = 1 := by
  rcases le_total 1 (2*u) with h|h
  · exact .inl (Real.smoothTransition.one_of_one_le h)
  · exact .inr (Real.smoothTransition.one_of_one_le (by linarith))

private lemma cut_zero : cut 0 = 0 := by simp [cut]

private lemma cut_cd : ContDiff ℝ k cut :=
  (show ContDiff ℝ k Real.smoothTransition from Real.smoothTransition.contDiff).comp
    (contDiff_const.mul contDiff_id)

private def mix (v w : Seed → Seed) (u : ℝ) (x : Seed) : Seed :=
  let t := cut (1-u) • v x
  t + cut u • w (x + t)

private lemma accept_mix {i j : ℕ} (hki : k ≤ i) (hjl : j ≤ l) (hs : s.Smooth i j)
    {v w : Seed → Seed} (hv : s.Can j l a v) (hw : s.Can k i a w)
    {u : P × ℝ → ℝ} (hu : ContDiffAt ℝ l u (p, 0))
    (hm : m ≠ 0) (hx : SeedAt 1 l x (p, 0)) (hb : x (p, 0) = s.base a)
    (hd : s.Defect l m (lit ∘ x) p) :
    s.Accepts k m x (fun z => mix v w (u z) (x z)) p := by
  let t z := cut (1-u z) • v (x z)
  have cv := hv hm hx hb hd
  have hu' : ContDiffAt ℝ j u (p, 0) := hu.of_le (by exact_mod_cast hjl)
  have dt : Divides j m t p :=
    cv.divides.smul (cut_cd.contDiffAt.comp _ (contDiffAt_const.sub hu'))
  have cw := hw hm (((hx.of_le hjl).add dt.reg).of_le hs.le)
    (by rw [dt.base hm, add_zero, hb])
    (hs.add (hd.of_le (hs.le.trans hjl)) hm (hx.of_le hjl) hb dt)
  have hkj := hki.trans hs.le
  refine ⟨(dt.of_le hkj).add
    (cw.divides.smul (cut_cd.contDiffAt.comp _ (hu'.of_le (by exact_mod_cast hkj)))), ?_⟩
  filter_upwards [cv.exact_near, cw.exact_near] with z hv hw
  simp only [Function.comp_apply] at hv hw
  constructor
  · change s.Solves (x z + (t z + cut (u z) • w (x z + t z)))
    rcases cut_or (u z) with h|h
    · rw [h, one_smul, ← add_assoc]
      exact hw.1
    · have sol : s.Solves (x z + t z) := by simpa only [t, h, one_smul] using hv.1
      rw [hw.2 sol, smul_zero, add_zero]
      exact sol
  · intro e
    change t z + cut (u z) • w (x z + t z) = 0
    have ht : t z = 0 := by simp [t, hv.2 e]
    rw [hw.2 (by rw [ht, add_zero]; exact e), smul_zero, add_zero, ht]

lemma Restore.exists_corrector (h : s.Restore k l) :
    ∃ r : ℝ → Seed → Seed,
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        {p : P} {m : ℕ} {x : P × ℝ → Seed} {a : P × ℝ → ℝ},
        ContDiffAt ℝ l a (p, 0) → m ≠ 0 → SeedAt 1 l x (p, 0) →
        x (p, 0) = s.base (a (p, 0)) → s.Defect l m (lit ∘ x) p →
        s.Accepts k m x (fun z => r (a z) (x z)) p := by
  obtain ⟨i, j, c, d, e⟩ := h
  obtain ⟨r, hr⟩ := glue_real e.cover c.cover (fun v w _ => mix v w)
    (by intros; funext; simp [mix, cut_zero]) (by intros; funext; simp [mix, cut_zero])
  refine ⟨r, ?_⟩
  intro P _ _ _ p m x a ha hm hx hb hd
  obtain ⟨v, w, χ, hv, hw, hχ, -, he⟩ := hr (a (p, 0))
  have hu : ContDiffAt ℝ l (fun z => χ (a z)) (p, 0) :=
    (hχ.of_le (by exact_mod_cast (le_top : (l:ℕ∞) ≤ ⊤))).contDiffAt.comp _ ha
  refine (accept_mix c.le e.le d hv hw hu hm hx hb hd).congr ?_
  filter_upwards [ha.continuousAt.eventually he] with z he
  exact congrFun he _

/-! ## The two steps -/

/-- First expansion: `x` the unperturbed seed, `y` tangent part, `f` launch
root probe, `r` remainder of order four. -/
def first (x y : P × ℝ → Seed) (f : P × ℝ → Launch) (r : P × ℝ → Seed)
    (z : P × ℝ) : Seed :=
  pulse (x z) (y z) (f z) z.2 + z.2 ^ 4 • r z

omit [FiniteDimensional ℝ P] in
lemma first_reg {r : P × ℝ → Seed}
    (hx : SeedAt 1 k x (p, 0)) (hy : SeedAt 1 k y (p, 0)) (hf : PhaseAt 1 k f (p, 0))
    (hr : SeedAt 1 k r (p, 0)) :
    SeedAt 1 k (first x y f r) (p, 0) :=
  (pulse_reg hx hy hf).add (hr.smul (contDiffAt_snd.pow _))

/-- Given an initial choice `r` of fourth-order remainder, find a new one
so as to be on-shell. No change at any parameter/amplitude where the initial
expansion already solves the equations. -/
lemma Step.correct_first (h : s.Step k l) (a : P × ℝ → ℝ)
    (x y : P × ℝ → Seed) (f : P × ℝ → Launch) (r : P × ℝ → Seed) :
    ∃ r', ∀ p, ContDiffAt ℝ l a (p, 0) →
      SeedAt 1 l x (p, 0) → SeedAt 1 l y (p, 0) → PhaseAt 1 l f (p, 0) → SeedAt 1 l r (p, 0) →
      x (p, 0) = s.base (a (p, 0)) →
      (∀ᶠ z in 𝓝 (p, 0), s.ProbeOk (x z) (y z) (f z)) →
      SeedAt 1 k r' (p, 0) ∧
      ∀ᶠ z in 𝓝 (p, 0), s.Solves (first x y f r' z) ∧
        (s.Solves (first x y f r z) → first x y f r' z = first x y f r z) := by
  have le := h.le
  obtain ⟨j, c, u⟩ := h
  obtain ⟨d, hd⟩ := c.exists_corrector
  let add z := d (a z) (first x y f r z)
  refine ⟨fun z => r z + ampQuot 4 add z,
    fun p ha hx hy hf hr hb ht => ?_⟩
  have def0 := u.pulse_defect hx hy hf hb ht
  have def1 : s.Defect j 4 (lit ∘ first x y f r) p :=
    u.add def0 (by decide) (pulse_reg hx hy hf)
      (by simpa [pulse] using hb) ⟨r, hr, .of_forall fun _ => rfl⟩
  have got : s.Accepts k 4 (first x y f r) add p :=
    hd (ha.of_le (by exact_mod_cast u.le)) (by decide)
      ((first_reg hx hy hf hr).of_le u.le) (by simpa [first, pulse] using hb) def1
  obtain ⟨reg, eq⟩ := got.divides.canonical
  refine ⟨(hr.of_le le).add reg, ?_⟩
  filter_upwards [got.exact_near, eq] with z hz e
  rw [first, smul_add, ← e, ← add_assoc]
  exact ⟨hz.1, fun h => by rw [hz.2 h, add_zero]; rfl⟩

/-- Second expansion: `x` first corrected solution, `y` second tangent
part, `r` final remainder of order five. -/
def second (x y r : P × ℝ → Seed) (z : P × ℝ) : Seed :=
  (x z + z.2 ^ 4 • y z) + z.2 ^ 5 • r z

omit [FiniteDimensional ℝ P] in
lemma second_reg {r : P × ℝ → Seed}
    (hx : SeedAt 1 k x (p, 0)) (hy : SeedAt 1 k y (p, 0)) (hr : SeedAt 1 k r (p, 0)) :
    SeedAt 1 k (second x y r) (p, 0) :=
  (hx.add (hy.smul (contDiffAt_snd.pow _))).add (hr.smul (contDiffAt_snd.pow _))

lemma Step.correct_second (h : s.Step k l) (a : P × ℝ → ℝ) (x y : P × ℝ → Seed) :
    ∃ r, ∀ p, ContDiffAt ℝ l a (p, 0) →
      SeedAt 1 l x (p, 0) → SeedAt 1 l y (p, 0) →
      x (p, 0) = s.base (a (p, 0)) →
      (∀ᶠ z in 𝓝 (p, 0), s.Solves (x z)) →
      (∀ᶠ q in 𝓝 p, s.Admits (x (q, 0)) (y (q, 0)) 0) →
      SeedAt 1 k r (p, 0) ∧
      ∀ᶠ z in 𝓝 (p, 0), s.Solves (second x y r z) ∧ (y z = 0 → second x y r z = x z) := by
  obtain ⟨j, c, u⟩ := h
  obtain ⟨d, hd⟩ := c.exists_corrector
  let pre z := x z + z.2 ^ 4 • y z
  let add z := d (a z) (pre z)
  refine ⟨ampQuot 5 add, fun p ha hx hy hb sol ht => ?_⟩
  have got : s.Accepts k 5 pre add p :=
    hd (ha.of_le (by exact_mod_cast u.le)) (by decide)
      ((hx.add (hy.smul (contDiffAt_snd.pow 4))).of_le u.le)
      (by simpa [pre] using hb) (u.second sol hx hy hb ht)
  obtain ⟨reg, eq⟩ := got.divides.canonical
  refine ⟨reg, ?_⟩
  filter_upwards [sol, got.exact_near, eq] with z h hz e
  rw [second, ← e]
  refine ⟨hz.1, fun he => ?_⟩
  have hp : pre z = x z := by simp [pre, he]
  rw [hz.2 (by rw [hp]; exact h), add_zero]
  exact hp

/-! ## Verification criterion for the cover hypothesis -/

/-- A correction with an additional "fake stress" argument is available
near this base point. -/
def ViaFake (s : System) (k l : ℕ) (a : ℝ) (d : Seed → Seed)
    (F : Seed → Tensor → Seed) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {p : P} {x : P → Seed} {u : P → Tensor}, SeedAt 1 l x p → x p = s.base a →
    RegAt l u p → u p = 0 →
    SeedAt 1 (k+1) (fun q => F (x q) (u q)) p ∧
    ∀ᶠ q in 𝓝 p,
      F (x q) 0 = 0 ∧
      (s.Solves (x q) → d (x q) = 0) ∧
      (EqOn (s.eqn (lit (x q))) (u q) (region s.α) →
        d (x q) = F (x q) (u q) ∧ s.Solves (x q + d (x q)))

lemma ViaFake.can {d : Seed → Seed} {F : Seed → Tensor → Seed}
    (h : s.ViaFake k l a d F) : s.Can k l a d := by
  intro X _ _ _ p m x hm hx hb hd
  obtain ⟨u, hu, e⟩ := hd
  let y (w : (X × ℝ) × ℝ) := F (x w.1) (w.2 • u w.1)
  have hy : SeedAt 1 (k+1) y ((p, 0), 0) :=
    (h (hx.comp (m := Prod.fst) (q := ((p, 0), 0)) contDiffAt_fst) hb
      ((hu.comp (m := Prod.fst) (q := ((p, 0), 0)) contDiffAt_fst).smul contDiffAt_snd)
      (zero_smul ..)).1
  have spec := (h hx hb (hu.smul (contDiffAt_snd.pow m)) (by simp [hm])).2
  constructor
  · refine ⟨fun z => divSeed y (z, z.2 ^ m), ?_, ?_⟩
    · refine SeedAt.comp (by simpa [hm] using hy.divSeed)
        (contDiffAt_id.prodMk (contDiffAt_snd.pow m))
    · filter_upwards [spec, e] with z hz he
      have dy := (hz.2.2 (fun w => he w)).1
      have eq := smul_divSeed y (z, z.2 ^ m)
      simpa only [Function.comp_apply, dy, y, zero_smul, hz.1, sub_zero] using eq.symm
  · filter_upwards [spec, e] with z hz he
    exact ⟨(hz.2.2 (fun w => he w)).2, hz.2.1⟩

/-! ## Tangent algebra -/

lemma Tangent.zero (x : Seed) : s.Tangent x 0 := by
  intro w _
  simp only [smul_zero, add_zero]
  exact hasDerivAt_const _ _

lemma Tangent.smul {x h : Seed} (th : s.Tangent x h) (a : ℝ) : s.Tangent x (a • h) := by
  intro w hw
  simp only [smul_smul]
  let g (t : ℝ) := s.eqn (x + t • h) w
  have h₁ : HasDerivAt g 0 ((0:ℝ)*a) := by rw [zero_mul]; exact th w hw
  have hh := h₁.scomp 0 ((hasDerivAt_id' 0).mul_const a)
  rw [smul_zero] at hh
  exact hh

lemma Admits.zero (x : Seed) : s.Admits x 0 0 := by
  have h : bend x 0 0 = 0 := by simp [bend]
  rw [Admits, h]
  exact .zero _

lemma Admits.smul {x t : Seed} {d} (h : s.Admits x t d) (a : ℝ) :
    s.Admits x (a • t) (a • d) := by
  have e : bend x (a • t) (a • d) = a • bend x t d := by
    refine Prod.ext rfl ?_
    simp only [bend, Prod.smul_snd, mul_smul_comm, smul_add]
    rw [smul_comm]
  rw [Admits, e]
  exact Tangent.smul h _

private lemma diagonal_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × ℝ → E) (hg : DifferentiableAt ℝ g 0)
    (h : HasDerivAt (fun t => g (t, 0)) 0 0) (h' : HasDerivAt (fun t => g (0, t)) 0 0) :
    HasDerivAt (fun t => g (t, t)) 0 0 := by
  have h1 := (hg.hasFDerivAt.comp_hasDerivAt (f := fun t => (t, 0)) 0
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ 0))).unique h
  have h2 := (hg.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const _ 0).prodMk (hasDerivAt_id' _))).unique h'
  have hd : fderiv ℝ g 0 (1, 1) = 0 := by
    rw [show ((1, 1):ℝ×ℝ) = (1, 0)+(0, 1) by ext <;> simp, map_add, h1, h2, add_zero]
  nth_rw 1 [← hd]
  exact hg.hasFDerivAt.comp_hasDerivAt (f := fun t => (t, t)) 0
    ((hasDerivAt_id' _).prodMk (hasDerivAt_id' _))

lemma Smooth.add_tangent (hs : s.Smooth k l) {h₁ h₂ : Seed}
    (hx : SeedAt 2 l (fun _ => lit (s.base a)) (0 : ℝ × ℝ))
    (hh₁ : SeedAt 2 l (fun _ => h₁) (0 : ℝ × ℝ))
    (hh₂ : SeedAt 2 l (fun _ => h₂) (0 : ℝ × ℝ))
    (th₁ : s.Tangent (lit (s.base a)) h₁)
    (th₂ : s.Tangent (lit (s.base a)) h₂) :
    s.Tangent (lit (s.base a)) (h₁ + h₂) := by
  intro w hw
  let g (z : ℝ × ℝ) := s.eqn (lit (s.base a) + (z.1 • h₁ + z.2 • h₂)) w
  have hg : DifferentiableAt ℝ g 0 := by
    have h := hs.eval (a := a) (hx.add
      ((hh₁.smul contDiffAt_fst).add (hh₂.smul contDiffAt_snd))) (by simp)
    exact (h.apply w).differentiableAt (by simp)
  simp only [smul_add]
  refine diagonal_deriv g hg ?_ ?_
  · simp only [g, zero_smul, add_zero]; exact th₁ w hw
  · simp only [g, zero_smul, zero_add]; exact th₂ w hw

lemma Smooth.add_admits (hs : s.Smooth k l) {t u : Seed} {d e}
    (hx : SeedAt 1 l (fun _ => s.base a) (0 : ℝ × ℝ))
    (ht : SeedAt 1 l (fun _ => t) (0 : ℝ × ℝ))
    (hu : SeedAt 1 l (fun _ => u) (0 : ℝ × ℝ))
    (hd : PhaseAt 2 l (fun _ => d) (0 : ℝ × ℝ))
    (he : PhaseAt 2 l (fun _ => e) (0 : ℝ × ℝ))
    (th₁ : s.Admits (s.base a) t d) (th₂ : s.Admits (s.base a) u e) :
    s.Admits (s.base a) (t+u) (d+e) := by
  have h : bend (s.base a) (t+u) (d+e) = bend (s.base a) t d + bend (s.base a) u e := by
    refine Prod.ext rfl ?_
    simp only [bend, Prod.snd_add, mul_add, smul_add]
    abel
  rw [Admits, h]
  exact hs.add_tangent hx.lit (hx.bend ht hd) (hx.bend hu he) th₁ th₂

end System
end Steer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
