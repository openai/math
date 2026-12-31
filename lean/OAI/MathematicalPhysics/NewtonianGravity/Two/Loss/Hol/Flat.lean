module

public import OAI.MathematicalPhysics.NewtonianGravity.CAt
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Jet
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth families modulo flat errors

Families in a variable `s` near zero and an auxiliary variable in an open
set. `Flat f z`: the germ around (0,z) is flat in s around s=0 (for all
nearby auxiliary values). We use arbitrary-order smooth divisibility by
`s` as definition.

We need this calculus in the holonomy argument in two ways:
* continuation across a tangency;
* in place of Laurent series at the final gate, for rounding (integer
  windings) and parity. A smooth expression vanishing "on rounding"
  must be flat (`Flat.of_frequently`).

`Blurs f g z` when smooth, differing by a flat error; stable under smooth
postcomposition and auxiliary derivatives.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

open Filter Topology Asymptotics Function
open scoped FastNormed ContDiff

variable {E F G E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A smooth division by `s^n` around `(0,z)`. -/
structure Division (n : ℕ) (f g : ℝ × E → F) (z : E) : Prop where
  smooth : CAt ∞ g (0, z)
  eq : ∀ᶠ p in 𝓝 ((0 : ℝ), z), f p = p.1 ^ n • g p

def Flat (f : ℝ × E → F) (z : E) : Prop :=
  ∀ᶠ y in 𝓝 z, ∀ n, ∃ g, Division n f g y

structure Blurs (f g : ℝ × E → F) (z : E) : Prop where
  left : CAt ∞ f (0, z)
  right : CAt ∞ g (0, z)
  flat : Flat (fun p => f p - g p) z

/-! ### Filters -/

variable {z : E}

section
omit [NormedSpace ℝ E]

abbrev plus (z : E) : Filter (ℝ × E) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z

lemma tendsto_axis : Tendsto (fun y => ((0 : ℝ), y)) (𝓝 z) (𝓝 ((0 : ℝ), z)) :=
  continuousAt_const.prodMk continuousAt_id

lemma plus_le : plus z ≤ 𝓝 ((0 : ℝ), z) := by
  rw [nhds_prod_eq]
  exact prod_mono nhdsWithin_le_nhds le_rfl

lemma plus_pos : ∀ᶠ p in plus z, 0 < p.1 :=
  tendsto_fst self_mem_nhdsWithin

lemma plus_line : Tendsto (fun s => (s, z)) (𝓝[>] (0 : ℝ)) (plus z) :=
  tendsto_id.prodMk tendsto_const_nhds

lemma plus_near {P : ℝ × E → Prop} (h : ∀ᶠ p in plus z, P p) :
    ∀ᶠ y in 𝓝 z, ∀ᶠ p in plus y, P p := by
  obtain ⟨_, hs, _, ht, h⟩ := eventually_prod_iff.mp h
  exact ht.eventually_nhds.mono fun y hy => eventually_prod_iff.mpr ⟨_, hs, _, hy, h⟩

lemma tendsto_line : Tendsto (fun s => (s, z)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ), z)) :=
  plus_line.mono_right plus_le

end

variable {f g h : ℝ × E → F} {n : ℕ}

lemma Division.near (d : Division n f g z) :
    ∀ᶠ y in 𝓝 z, Division n f g y := by
  filter_upwards [tendsto_axis.eventually d.smooth.eventually,
    tendsto_axis.eventually d.eq.eventually_nhds] with y hs he using ⟨hs, he⟩

namespace Flat

lemma division (hf : Flat f z) (n : ℕ) :
    ∃ g, Division n f g z :=
  hf.self_of_nhds n

lemma smooth (hf : Flat f z) : CAt ∞ f ((0 : ℝ), z) := by
  obtain ⟨_, d⟩ := hf.division 0
  exact ((cAt_fst.pow _).smul d.smooth).congr_of_eventuallyEq d.eq

lemma near (hf : Flat f z) : ∀ᶠ y in 𝓝 z, Flat f y :=
  hf.eventually_nhds

lemma at_axis (hf : Flat f z) : f ((0 : ℝ), z) = 0 := by
  obtain ⟨_, d⟩ := hf.division 1
  exact d.eq.self_of_nhds.trans (by rw [pow_one, zero_smul])

lemma zero : Flat (fun _ => (0 : F)) z :=
  .of_forall fun _ _ => ⟨_, CAt.const, .of_forall fun _ => (smul_zero _).symm⟩

lemma congr (hf : Flat f z) (he : ∀ᶠ p in 𝓝 ((0 : ℝ), z), g p = f p) :
    Flat g z := by
  filter_upwards [hf, tendsto_axis.eventually he.eventually_nhds] with y hy he n
  obtain ⟨u, d⟩ := hy n
  exact ⟨u, d.smooth, (he.and d.eq).mono fun _ h => h.1.trans h.2⟩

lemma sub (hf : Flat f z) (hg : Flat g z) : Flat (fun p => f p - g p) z := by
  filter_upwards [hf, hg] with y hy hy' n
  obtain ⟨u, d⟩ := hy n
  obtain ⟨v, e⟩ := hy' n
  refine ⟨_, d.smooth.sub e.smooth, ?_⟩
  filter_upwards [d.eq, e.eq] with _ a b using by rw [a, b, smul_sub]

lemma add (hf : Flat f z) (hg : Flat g z) : Flat (fun p => f p + g p) z := by
  simpa only [zero_sub, sub_neg_eq_add] using hf.sub (zero.sub hg)

lemma clm {L : ℝ × E → F →L[ℝ] G} (hf : Flat f z) (hL : CAt ∞ L ((0 : ℝ), z)) :
    Flat (fun p => L p (f p)) z := by
  filter_upwards [hf, tendsto_axis.eventually hL.eventually] with y hy h n
  obtain ⟨u, d⟩ := hy n
  exact ⟨_, h.clm_apply d.smooth, d.eq.mono fun _ a => by rw [a, map_smul]⟩

lemma smul {c : ℝ × E → ℝ} (hf : Flat f z) (hc : CAt ∞ c ((0 : ℝ), z)) :
    Flat (fun p => c p • f p) z :=
  hf.clm (L := fun p => c p • ContinuousLinearMap.id ℝ F) (hc.smul CAt.const)

lemma of_smul {c : ℝ × E → ℝ} (hc : CAt ∞ c ((0 : ℝ), z)) (hz : c ((0 : ℝ), z) ≠ 0)
    (hf : Flat (fun p => c p • f p) z) :
    Flat f z :=
  (hf.smul (hc.inv hz)).congr
    ((hc.continuousAt.eventually_ne hz).mono fun _ hx => (inv_smul_smul₀ hx _).symm)

lemma pull {z' : E'} {Φ : ℝ × E' → ℝ × E} (hf : Flat f z)
    (hΦ : CAt ∞ Φ ((0 : ℝ), z')) (hz : Φ ((0 : ℝ), z') = ((0 : ℝ), z))
    {r : ℝ × E' → ℝ} (hr : CAt ∞ r ((0 : ℝ), z'))
    (he : ∀ p, (Φ p).1 = p.1 * r p) :
    Flat (f ∘ Φ) z' := by
  have ht : Tendsto (fun y => (Φ ((0 : ℝ), y)).2) (𝓝 z') (𝓝 z) :=
    (continuous_snd.tendsto ((0 : ℝ), z)).comp
      (hz ▸ hΦ.continuousAt.tendsto.comp tendsto_axis)
  filter_upwards [ht.eventually hf, tendsto_axis.eventually hΦ.eventually,
    tendsto_axis.eventually hr.eventually] with y hy a b n
  obtain ⟨u, d⟩ := hy n
  have eq : ((0 : ℝ), (Φ ((0 : ℝ), y)).2) = Φ ((0 : ℝ), y) :=
    Prod.ext ((he ((0 : ℝ), y)).trans (zero_mul _)).symm rfl
  obtain ⟨du, de⟩ := d
  rw [eq] at du de
  refine ⟨_, (b.pow n).smul (du.fun_comp _ a), ?_⟩
  filter_upwards [a.continuousAt.eventually de] with p dp
  rw [Function.comp_apply, dp, he, mul_pow, mul_smul]

lemma param {z' : E'} {ι : E' → E} (hf : Flat f (ι z'))
    (h : CAt ∞ ι z') :
    Flat (fun p => f (p.1, ι p.2)) z' :=
  hf.pull (cAt_fst.prodMk (h.fun_comp ((0 : ℝ), z') cAt_snd)) rfl
    CAt.const (fun _ => (mul_one _).symm)

lemma reflect (hf : Flat f z) : Flat (fun p => f (-p.1, p.2)) z :=
  hf.pull (cAt_fst.neg.prodMk cAt_snd) (Prod.ext (neg_zero) rfl)
    CAt.const (fun _ => (mul_neg_one _).symm)

lemma neg_sq (hf : Flat f z) : Flat (fun p => f (-(p.1 ^ 2), p.2)) z :=
  hf.pull ((cAt_fst.pow 2).neg.prodMk cAt_snd) (by simp) cAt_fst.neg
    (fun p => show -(p.1 ^ 2) = _ by rw [mul_neg, pow_two])

lemma bigO (hf : Flat f z) (n : ℕ) :
    (fun s => f (s, z)) =O[𝓝[>] (0 : ℝ)] (fun s => s ^ n) := by
  obtain ⟨g, d⟩ := hf.division n
  have h := (d.smooth.continuousAt.tendsto.comp tendsto_line).isBigO_one ℝ
  exact ((isBigO_refl (fun s => s ^ n) _).smul h).congr'
    ((tendsto_line.eventually d.eq).mono fun _ h => h.symm)
    (.of_forall fun _ => mul_one _)

/-! ### Detection by coefficients -/

lemma coeff_zero (hf : Flat f z) (d : Division n f g z) :
    g (0, z) = 0 := by
  obtain ⟨u, e⟩ := hf.division (n + 1)
  have ht : Tendsto (fun p : ℝ × E => p.1 • u p) (plus z) (𝓝 0) := by
    simpa using (cAt_fst.smul e.smooth).continuousAt.tendsto.mono_left plus_le
  apply tendsto_nhds_unique_of_eventuallyEq
    (d.smooth.continuousAt.tendsto.mono_left plus_le) ht
  filter_upwards [plus_pos, d.eq.filter_mono plus_le, e.eq.filter_mono plus_le]
    with p hp hd he
  apply smul_right_injective F (pow_ne_zero n hp.ne')
  dsimp only
  rw [← hd, he, pow_succ, mul_smul]

variable [CompleteSpace F]

private lemma secants {x : E'} {a b : E' → E}
    (ha : CAt ∞ a x) (hb : CAt ∞ b x) (he : a x = b x)
    {k : E → F} (hs : CAt ∞ k (b x)) :
    ∃ L : E' → E →L[ℝ] F, CAt ∞ L x ∧
      ∀ᶠ y in 𝓝 x, L y (b y - a y) = k (b y) - k (a y) := by
  have sec : CAt ∞ (fun p => secantL k p.1 p.2) (a x, b x) := by
    rw [he]; exact hs.secantL (by simp)
  have ht : Tendsto (fun y => (a y, b y)) (𝓝 x) (𝓝 (b x, b x)) :=
    (show Tendsto a (𝓝 x) (𝓝 (b x)) from he ▸ ha.continuousAt).prodMk_nhds hb.continuousAt
  exact ⟨_, sec.fun_comp (f := fun y => (a y, b y)) x (ha.prodMk hb),
    ht.eventually (ContDiffAt.eventually_secantL_apply hs.contDiffAt (by simp))⟩

private lemma divide (hs : CAt ∞ f (0, z)) (h : ∀ᶠ y in 𝓝 z, f (0, y) = 0) :
    ∃ u : ℝ × E → F, CAt ∞ u (0, z) ∧
      ∀ᶠ p in 𝓝 ((0 : ℝ), z), f p = p.1 • u p := by
  obtain ⟨L, hL, he⟩ := secants (x := ((0 : ℝ), z))
    (CAt.const.prodMk cAt_snd) CAt.id rfl hs
  refine ⟨_, hL.clm_apply (CAt.const (c := (1, 0))), ?_⟩
  filter_upwards [continuousAt_snd.eventually h, he] with p hp he
  have : p.1 • ((1 : ℝ), (0 : E)) = p - (0, p.2) := Prod.ext
    ((mul_one _).trans (sub_zero _).symm)
    ((smul_zero _).trans (sub_self _).symm)
  rw [← map_smul, this, he, hp, sub_zero]

/-- For flatness it suffices, locally along the axis, to rule out any nonzero
"leading coefficient". Successive smooth division by s. -/
lemma of_coeff_zero (hs : CAt ∞ f (0, z))
    (h : ∀ᶠ y in 𝓝 z, ∀ n g, Division n f g y → g (0, y) = 0) : Flat f z := by
  filter_upwards [h.eventually_nhds, tendsto_axis.eventually hs.eventually] with y h s n
  induction n with
  | zero => exact ⟨f, s, .of_forall fun _ => by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨g, d⟩ := ih
    obtain ⟨u, hu, he⟩ := divide d.smooth ((h.and d.near).mono fun _ h => h.1 _ _ h.2)
    exact ⟨u, hu, (d.eq.and he).mono fun _ h => by rw [h.1, h.2, pow_succ, mul_smul]⟩

/-- Vanishing "on rounding" implies flatness. -/
lemma of_frequently (hs : CAt ∞ f (0, z))
    (h : ∀ᶠ y in 𝓝 z, ∃ᶠ p in plus y, f p = 0) :
    Flat f z := by
  refine of_coeff_zero hs (h.mono ?_)
  intro y hy n g d
  refine tendsto_nhds_unique_of_frequently_eq
    (d.smooth.continuousAt.tendsto.mono_left plus_le) tendsto_const_nhds ?_
  refine (hy.and_eventually (plus_pos.and (d.eq.filter_mono plus_le))).mono ?_
  rintro p ⟨hp, hpos, he⟩
  exact (smul_eq_zero.mp (he.symm.trans hp)).resolve_left (pow_ne_zero n hpos.ne')

lemma of_zero (hs : CAt ∞ f (0, z)) (h : ∀ᶠ p in plus z, f p = 0) :
    Flat f z :=
  of_frequently hs ((plus_near h).mono fun _ h => h.frequently)

lemma congr_plus (hf : Flat f z) (hs : CAt ∞ g (0, z))
    (he : ∀ᶠ p in plus z, g p = f p) : Flat g z := by
  simpa only [sub_add_cancel] using
    (of_zero (hs.sub hf.smooth) (he.mono fun _ h => sub_eq_zero.mpr h)).add hf

lemma cancel_pow (hs : CAt ∞ f (0, z)) (k : ℕ)
    (h : Flat (fun p => p.1 ^ k • f p) z) :
    Flat f z := by
  refine of_coeff_zero hs (h.near.mono ?_)
  intro y h n g d
  exact h.coeff_zero (n := k + n) ⟨d.smooth, d.eq.mono fun _ he => by rw [he, pow_add, mul_smul]⟩

lemma of_sq (hs : CAt ∞ f (0, z)) (h : Flat (fun p => f (p.1 ^ 2, p.2)) z) :
    Flat f z := by
  refine of_coeff_zero hs (h.near.mono ?_)
  intro y h n g d
  let Φ (p : ℝ × E) := (p.1 ^ 2, p.2)
  have e : Φ (0, y) = (0, y) := by simp [Φ]
  have c : CAt ∞ Φ (0, y) := (cAt_fst.pow 2).prodMk cAt_snd
  have dc : CAt ∞ g (Φ (0, y)) := by rw [e]; exact d.smooth
  have ht : Tendsto Φ (𝓝 (0, y)) (𝓝 (0, y)) := by simpa only [e] using c.continuousAt.tendsto
  rw [← e]
  refine h.coeff_zero (n := 2 * n) (g := g ∘ Φ) ⟨dc.comp _ c, ?_⟩
  exact (ht.eventually d.eq).mono fun _ he => by rw [pow_mul]; exact he

omit [CompleteSpace F] in
/-- Parity projects a two-term relation. Only the second term is
assumed odd: for the first it suffices that removing a scalar
unit makes it even. -/
lemma parity {c : ℝ × E → ℝ} (hc : CAt ∞ c (0, z)) (hn : c (0, z) ≠ 0)
    (hf : ∀ s y, f (-s, y) = f (s, y))
    (hg : ∀ s y, g (-s, y) = -g (s, y))
    (h : Flat (fun p => c p • f p - g p) z) :
    Flat f z ∧ Flat g z := by
  have ff : Flat f z := by
    let c' (p : ℝ × E) := c (-p.1, p.2)
    have hc' : CAt ∞ c' (0, z) :=
      CAt.fun_comp (f := fun p : ℝ × E => (-p.1, p.2)) _
        (by simpa only [neg_zero]) (cAt_fst.neg.prodMk cAt_snd)
    refine of_smul (hc.add hc') ?_ ((h.add h.reflect).congr (.of_forall ?_))
    · simpa only [c', neg_zero, ← two_mul] using mul_ne_zero two_ne_zero hn
    · rintro ⟨s, y⟩
      rw [add_smul, hf, hg, sub_neg_eq_add, sub_add_add_cancel]
  exact ⟨ff, ((ff.smul hc).sub h).congr (.of_forall fun _ => (sub_sub_cancel ..).symm)⟩

end Flat

/-! ### Errors calculus -/

namespace Blurs

lemma eq (b : Blurs f g z) : f (0, z) = g (0, z) :=
  sub_eq_zero.mp b.flat.at_axis

lemma comp [CompleteSpace G] (b : Blurs f g z)
    {k : F → G} (hs : CAt ∞ k (f (0, z))) :
    Blurs (fun p => k (f p)) (fun p => k (g p)) z := by
  obtain ⟨L, hL, he⟩ := Flat.secants b.right b.left b.eq.symm hs
  have hs' : CAt ∞ k (g (0, z)) := by rw [← b.eq]; exact hs
  exact ⟨hs.fun_comp _ b.left, hs'.fun_comp _ b.right,
    (b.flat.clm hL).congr (he.mono fun _ h => h.symm)⟩

lemma prod {f' g' : ℝ × E → G} (b : Blurs f g z) (c : Blurs f' g' z) :
    Blurs (fun p => (f p, f' p)) (fun p => (g p, g' p)) z := by
  refine ⟨b.left.prodMk c.left, b.right.prodMk c.right, ?_⟩
  filter_upwards [b.flat, c.flat] with y hb hc n
  obtain ⟨u, hu⟩ := hb n
  obtain ⟨v, hv⟩ := hc n
  exact ⟨_, hu.smooth.prodMk hv.smooth, (hu.eq.and hv.eq).mono fun _ h => Prod.ext h.1 h.2⟩

end Blurs

section
variable {ι : Type*} [Fintype ι] {f g : ℝ × E → ι → F}

private lemma smooth_pi (h : ∀ i, CAt ∞ (fun p => f p i) (0, z)) : CAt ∞ f (0, z) :=
  (eventually_all.mpr h).mono fun _ hs => contDiffAt_pi.mpr hs

lemma Blurs.pi (h : ∀ i, Blurs (fun p => f p i) (fun p => g p i) z) :
    Blurs f g z := by
  refine ⟨smooth_pi fun i => (h i).left, smooth_pi fun i => (h i).right,
    (eventually_all.mpr (fun i => (h i).flat)).mono ?_⟩
  intro y hy n
  choose u d using fun i => hy i n
  exact ⟨fun p i => u i p, smooth_pi (fun i => (d i).smooth),
    (eventually_all.mpr (fun i => (d i).eq)).mono fun _ hp => funext hp⟩

end

/-- Partial derivative in an auxiliary direction. -/
def auxD (e : E) (f : ℝ × E → F) (p : ℝ × E) : F :=
  fderiv ℝ (fun y => f (p.1, y)) p.2 e

lemma smooth_auxD (hf : CAt ∞ f (0, z)) (e : E) :
    CAt ∞ (auxD e f) (0, z) :=
  hf.ev.mono fun _ hs => contDiff_partial (f := curry f) hs (by simp) e

private lemma sliceD {p : ℝ × E} (hf : ContDiffAt ℝ ∞ f p) (e : E) :
    Dx p.2 e (fun y => f (p.1, y)) (auxD e f p) :=
  Dx.fderiv ((hf.differentiableAt (by simp)).comp p.2
    (differentiableAt_const _ |>.prodMk differentiableAt_id)) e

lemma Flat.diff (hf : Flat f z) (e : E) : Flat (auxD e f) z := by
  filter_upwards [hf] with y hy n
  obtain ⟨g, d⟩ := hy n
  refine ⟨_, smooth_auxD d.smooth e, ?_⟩
  filter_upwards [d.smooth, d.eq.eventually_nhds] with p hs he
  have ht : Tendsto (fun x => (p.1, x)) (𝓝 p.2) (𝓝 p) :=
    continuousAt_const.prodMk continuousAt_id
  exact (((sliceD hs e).const_smul (p.1 ^ n)).congr_of_eventuallyEq (g := fun x => f (p.1, x))
    (ht.eventually he)).eq

lemma Blurs.diff (b : Blurs f g z) (e : E) :
    Blurs (auxD e f) (auxD e g) z :=
  ⟨smooth_auxD b.left _, smooth_auxD b.right _, (b.flat.diff e).congr
    ((b.left.ev.and b.right.ev).mono fun _ h =>
      ((sliceD h.1 e).sub (sliceD h.2 e)).eq.symm)⟩

/-! ### Application to curvature tests -/

open scoped Matrix.Norms.Operator

section
variable {M : ℝ → Plane → Mat} {z : Plane}

/-- Smooth family of invertibles, near the point in question. -/
structure Family (M : ℝ → Plane → Mat) (z : Plane) : Prop where
  smooth : CAt ∞ (uncurry M) (0, z)
  unit : UnitMat (M 0 z)

lemma Family.units (m : Family M z) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), z), UnitMat (M p.1 p.2) :=
  m.smooth.continuousAt.eventually m.unit.eventually

def testCurve (τ : Test) (M : ℝ → Plane → Mat) (p : ℝ × Plane) :=
  assay τ (M p.1) p.2

def rateCurve (M : ℝ → Plane → Mat) (p : ℝ × Plane) :=
  vel (M p.1) p.2

lemma Family.smooth_test (m : Family M z) (τ : Test) :
    CAt ∞ (testCurve τ M) (0, z) :=
  (m.smooth.ev.and m.units).mono fun _ h => contDiff_assay (by simp) h.1 h.2 τ

lemma Family.smooth_rate (m : Family M z) :
    CAt ∞ (rateCurve M) (0, z) :=
  (m.smooth.ev.and m.units).mono fun _ h => contDiff_vel_param (by simp) h.1 h.2

private lemma Blurs.score_cast {v w : ℝ × Plane → ℕ → Mat}
    (b : ∀ n, Blurs (fun p => v p n) (fun p => w p n) z) (τ : Test) :
    Blurs (fun p => score τ (v p)) (fun p => score τ (w p)) z := by
  have bp (u : Probe) : Blurs (fun p => u.eval (v p)) (fun p => u.eval (w p)) z := by
    induction u with
    | leaf n => exact b n
    | bracket u u' ih jh =>
      simp only [Probe.eval]
      exact (ih.prod jh).comp ((cAt_fst.mul cAt_snd).sub (cAt_snd.mul cAt_fst))
  have bc : Blurs (fun p j => (τ j).eval (v p)) (fun p j => (τ j).eval (w p)) z :=
    pi fun j => bp _
  exact bc.comp (AnalyticAt.cAt (analytic_vol _))

/-- If the rate is valued in a Lie subalgebra up to a flat error,
and a curvature score is not flat, then the subalgebra must be full. -/
lemma full_of_rate {V : ℝ × Plane → Mat} {D : Submodule ℝ Mat} {τ : Test}
    (hl : D ≤ lieSpace) (hc : LieClosed D)
    (b : Blurs (rateCurve M) V z)
    (hv : ∀ p, V p ∈ D)
    (hn : ¬ Flat (testCurve τ M) z) :
    lieSpace ≤ D := by
  -- Successive vertical derivatives of V blur the jets.
  have step {w} (h : ∀ p, w p ∈ D) (p : ℝ × Plane) :
      auxD (0, 1) w p ∈ D :=
    fderiv_mem (.of_forall fun _ => h _) _
  have lift (n : ℕ) :
      ∃ w, Blurs (fun p => jet (M p.1) n p.2) w z ∧ ∀ p, w p ∈ D := by
    induction n with
    | zero => exact ⟨_, b.diff (0, 1), step hv⟩
    | succ n ih =>
      obtain ⟨_, b, h⟩ := ih
      exact ⟨_, b.diff (0, 1), step h⟩
  choose w bw dw using lift
  have bs : Blurs (testCurve τ M) (fun p => score τ (fun n => w n p)) z :=
    Blurs.score_cast (v := fun p n => jet (M p.1) n p.2) bw τ
  by_contra h
  refine hn (bs.flat.congr (.of_forall fun p => ?_))
  have : score τ (fun n => w n p) = 0 := by
    by_contra hw
    exact h (spans_of_score_ne τ hw D hl hc (fun n => dw n p))
  rw [this, sub_zero]

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol
