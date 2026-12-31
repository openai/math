module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Entry.Warm
public import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.RealTheory
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.Conv.ColLift


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Entry

open LayerGeneration VortexLayer Analysis.AsymptoticField Filter Set Function
open scoped ContDiff FastVector FastVorticity

variable [e : Params] [Scale]

/-- Bundle the data in the hypotheses of `WarmTheorem`; in particular the
deep Euler replay `E` at varying scales. Most of Hearth needs only its "good"
properties, the zero base wind perturbation and basic scale information.
-/
structure Run where
  p : RepresentativeSequence LayerGeneration.TierBudgets
  pin : PinnedBank p
  P : RepresentativeSequence Plan
  S : Stove
  F : Fire
  seats : Seats p P S
  burns : Burns S F
  Λ : RepresentativeSequence Carriers
  s : RepresentativeSequence Scan
  echo : Echoes P Λ s S F
  k : ℕ
  hk : 500 ≤ k
  E : RepresentativeSequence Deep
  good : Ev i, (E i).Good (p i) (P i) (Λ i) k (s i)

namespace Run

variable (r : Run)

/-! ## Scales on this replay -/

abbrev DeepTime (u : RepresentativeSequence ℝ) := Ev i, u i ∈ (r.P i).deep

abbrev start : RepresentativeSequence ℝ := fun i => (r.P i).s
abbrev finish : RepresentativeSequence ℝ := fun i => (r.P i).f
abbrev L : RepresentativeSequence ℝ := fun i => (r.P i).L
abbrev R (u : RepresentativeSequence ℝ) : RepresentativeSequence ℝ := fun i => (r.P i).R (u i)

lemma start_mem : r.DeepTime r.start := by
  filter_upwards [r.seats.clear] with i h using left_mem_Icc.mpr h.ok.timeline.2.2.1

lemma finish_mem : r.DeepTime r.finish := by
  filter_upwards [r.seats.clear] with i h using right_mem_Icc.mpr h.ok.timeline.2.2.1

lemma interval : Ev i, r.start i ≤ r.finish i ∧ r.finish i - r.start i ≤ 4 := by
  filter_upwards [r.seats.clear] with i h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.ok.timeline
  refine ⟨h₃, (sub_le_sub h₄ (h₁.trans h₂)).trans ?_⟩
  norm_num [LayerGeneration.start]

lemma one_le_L : Ev i, 1 ≤ r.L i := by
  filter_upwards [r.seats.clear] with i h
  apply le_trans _ h.period
  payfund []

lemma L_pos : Ev i, 0 < r.L i :=
  r.one_le_L.mono fun _ => zero_lt_one.trans_le

lemma tierBudget_bound (j : ℕ) (hj : j ≤ 280000 := by decide) :
    PolyGrowth (fun i => (r.p i).tierBudget j) ∧ (Ev i, 1 ≤ (r.p i).tierBudget j) := by
  refine ⟨polyGrowth_iff_le_scalePower.mpr ⟨e.B 1250, ?_⟩, holds_of_all fun _ => by pay []⟩
  filter_upwards [r.pin] with i h
  rw [Real.norm_of_nonneg ((r.p i).pos j).le]
  exact (cashMono _ hj).trans h.at_280000.le

lemma loose_bound :
    PolyGrowth (fun i => (r.p i).loose) ∧ (Ev i, 1 ≤ (r.p i).loose) :=
  r.tierBudget_bound 270000

lemma poly_L : PolyGrowth r.L := by
  refine (r.tierBudget_bound 280000).1.mono' ?_
  filter_upwards [r.seats.clear, r.L_pos] with i h pos
  rw [Real.norm_of_nonneg pos.le]
  exact h.period_le

lemma depth_bound {u} (hu : r.DeepTime u) :
    Ev i, 1 ≤ r.R u i ∧ (r.p i).tierBudget 170000 ≤ r.R u i ∧
      r.R u i ≤ (r.p i).loose := by
  filter_upwards [r.seats.clear, hu] with i h ht
  obtain ⟨-, hgs, hsf, -⟩ := h.ok.timeline
  have hg := Icc_subset_Icc_left (b := (r.P i).f) hgs ht
  have hl := h.ok.anti hg (right_mem_Icc.mpr (hgs.trans hsf)) ht.2
  have hh := h.ok.anti (show _ ∈ _ from ⟨hgs, hsf⟩) hg ht.1
  refine ⟨h.ok.depth.one _ hg, le_trans ?_ hl, le_trans hh ?_⟩
  · payfund [h.ok.at_f.2, h.ok.depth.one _ (right_mem_Icc.mpr (hgs.trans hsf))]
  · exact le_trans h.ok.at_s.1 (by payfund [])

lemma depth {u} (hu : r.DeepTime u) :
    PolyGrowth (r.R u) ∧ (Ev i, 1 ≤ r.R u i) :=
  ⟨by growth [r.depth_bound hu, r.loose_bound.1],
    (r.depth_bound hu).mono fun _ => And.left⟩

lemma depth_lower {u} (hu : r.DeepTime u) : Ev i, scalePower (e.B 860) i ≤ r.R u i := by
  filter_upwards [r.depth_bound hu, r.pin] with i h hpin
  exact le_trans hpin.at_170000.symm.le h.2.1

lemma deep [Separated e] {u} (hu : r.DeepTime u) : (1 : RepresentativeSequence ℝ) ≺ r.R u := by
  have h : 0 < e.B 860 := by separate
  growth [r.depth_lower hu, lin% h]

/-!
## Smallness through the journey

The estimates of this file are Eulerian pointwise/sup estimates, on ordinary
representatives at the Paper I scales. Convenient to state them for arbitrary
points and times varied along the ultrafilter. E.g., `r.Tiny p` means `p` is
uniformly rapid on deep spacetime (cf. `Tiny.bound`); `eval p u x ≼ B` means
the value is no larger than scale B, modulo subpower factors.

`Coarse k` below concerns spatial derivatives through a fixed order k and
allows unspecified polynomial costs. It's useful for example because a tiny
field with coarse bounds through order 2 must be tiny also at order 1
(interpolation). We'll carry just a bit of derivative control this way, not
needing a full jet of stability estimates.
-/

abbrev Fields (X : Type) := RepresentativeSequence (ℝ → R3 → X)
abbrev Flow := Fields R3

/-- Evaluate on a sequence of points and times. -/
abbrev eval {X} (f : Fields X) (u : RepresentativeSequence ℝ)
    (x : RepresentativeSequence R3) := fun i => f i (u i) (x i)

lemma everywhere {P : RepresentativeSequence (ℝ → R3 → Prop)}
    (h : ∀ u, r.DeepTime u → ∀ x : RepresentativeSequence R3, Ev i, P i (u i) (x i)) :
    Ev i, ∀ t ∈ (r.P i).deep, ∀ x, P i t x :=
  holds_all.mpr fun u => holds_imp.mpr fun hu => holds_all.mpr (h u hu)

section

variable {X : Type} [SeminormedAddCommGroup X]

/-- Polynomial everywhere in spacetime. -/
def Tempered (f : Fields X) : Prop :=
  ∀ ⦃u⦄, r.DeepTime u → ∀ x, PolyGrowth (eval f u x)

/-- Rapid everywhere in spacetime. -/
def Tiny (f : Fields X) : Prop :=
  ∀ ⦃u⦄, r.DeepTime u → ∀ x, Rapid (eval f u x)

def TinyStart (f : Fields X) : Prop :=
  ∀ x, Rapid (eval f r.start x)

variable {r} {f g : Fields X}

abbrev Budget (r : Run) (f : Fields X) (B : RepresentativeSequence ℝ) :=
  Ev i, ∀ t ∈ (r.P i).deep, ∀ x, ‖f i t x‖ ≤ B i

lemma Tiny.tempered (hf : r.Tiny f) : r.Tempered f :=
  fun _ hu x => (hf hu x).polyGrowth

lemma Tempered.bound (hf : r.Tempered f) : ∃ B, PolyGrowth B ∧ r.Budget f B := by
  -- Otherwise a positive rapid δ can be found with 1/δ still not a budget.
  by_contra h
  have c : NClosed
    (fun δ : RepresentativeSequence ℝ => ¬r.Budget f δ⁻¹) := by unfold Budget; ns_closed
  obtain ⟨δ, pos, rapid, bad⟩ := NClosed.saturateRapid c (fun _ b => h ⟨_, by growth, b⟩)
  apply bad
  refine r.everywhere fun u hu x => ?_
  growth (mode := coarse) [rapid, holds_of_all pos, hf hu x]

lemma Tiny.bound (hf : r.Tiny f) : ∃ B, Rapid B ∧ r.Budget f B := by
  have c : NClosed (r.Budget f) := by unfold Budget; ns_closed
  have every a : r.Budget f (scalePower a) :=
    r.everywhere fun _ hu x => rapid_iff_le_scalePower.mp (hf hu x) a
  obtain ⟨B, _, h⟩ := NClosed.saturateRapid c (fun _ => every _)
  exact ⟨B, h⟩

lemma Tiny.add (hf : r.Tiny f) (hg : r.Tiny g) : r.Tiny (f + g) :=
  fun _ hu x => (hf hu x).add (hg hu x)

lemma tiny_zero : r.Tiny (0 : Fields X) := fun _ _ _ => Rapid.zero

lemma Tempered.sub (hf : r.Tempered f) (hg : r.Tempered g) : r.Tempered (f - g) :=
  fun _ hu x => (hf hu x).sub (hg hu x)

lemma Tiny.sub (hf : r.Tiny f) (hg : r.Tiny g) : r.Tiny (f - g) :=
  fun _ hu x => (hf hu x).sub (hg hu x)

end

/-! ## Field operations, regularity and jet bounds -/

def bsF (p : Flow) : Flow := fun i t => biotSavart (r.L i) (p i t)

def rot (p : Flow) : Flow := fun i t => curl (p i t)

/-- `BS curl` (with kernel cutoff radius tied to period). -/
abbrev proj (b : Flow) : Flow := r.bsF (rot b)

def crossF (U w : Flow) : Flow := fun i t x => cross (U i t x) (w i t x)

abbrev lieOneF (U b : Flow) : Flow := fun i t => lieOne (U i t) (b i t)

abbrev Cx (k : ℕ∞ω) (p : Flow) :=
  Ev i, CxPer k (r.L i) (p i) (r.P i).deep

abbrev CxR (k : ℕ∞ω) (p : Flow) :=
  Ev i, CxRPer k (r.L i) (p i) (r.P i).deep

abbrev Smooth (k : ℕ∞ω) (p : Flow) :=
  Ev i, ∀ t ∈ (r.P i).deep, ContDiff ℝ k (p i t)

abbrev Same (p q : Flow) :=
  Ev i, EqOn (p i) (q i) (r.P i).deep

section Algebra
variable {r} {k l : ℕ∞ω} {p q : Flow}

lemma Cx.order (hp : r.Cx k p) (h : l ≤ k := by decide) : r.Cx l p :=
  hp.mono fun _ h' => h'.of_le h

lemma CxR.order (hp : r.CxR k p) (h : l ≤ k := by decide) : r.CxR l p :=
  hp.mono fun _ h' => h'.of_le h

lemma Cx.smooth (hp : r.Cx k p) (h : l ≤ k := by decide) : r.Smooth l p :=
  (hp.order h).mono fun _ h' t ht => (h'.slice t ht).smooth

lemma CxR.smooth (hp : r.CxR k p) (h : l ≤ k := by decide) : r.Smooth l p :=
  (hp.order h).mono fun _ h' t ht => (h'.slice t ht).smooth

lemma Cx.cxR (hp : r.Cx k p) : r.CxR k p := by
  filter_upwards [hp, r.L_pos] with i h hl using h.cxRPer hl isCompact_Icc

lemma Cx.curl (hp : r.Cx (k + 1) p) (h : k ≤ ∞ := by decide) : r.Cx k (rot p) := by
  filter_upwards [hp, r.L_pos] with i h' hl using h'.lin hl .curl le_rfl h

lemma Cx.bs [KernelTheory] (hp : r.Cx k p) (h : k ≤ ∞ := by decide) :
    r.Cx k (r.bsF p) := by
  filter_upwards [hp, r.L_pos] with i h' hl using h'.biotSavart hl h

lemma Cx.sub (hp : r.Cx k p) (hq : r.Cx k q) : r.Cx k (p - q) := by
  filter_upwards [hp, hq] with i h h' using h.sub h'

lemma Cx.cross (hp : r.Cx k p) (hq : r.Cx k q) (h : k ≤ ∞ := by decide) :
    r.Cx k (crossF p q) := by
  filter_upwards [hp, hq, r.L_pos] with i h' h'' hl using h'.bil0 h'' hl .cross h

lemma Tiny.of_same (hp : r.Tiny p) (he : r.Same q p) : r.Tiny q := by
  intro u hu x
  refine (hp hu x).congr ?_
  filter_upwards [he, hu] with i h ht using congrFun (h ht).symm _

lemma Tempered.cross (hp : r.Tempered p) (hq : r.Tiny q) : r.Tiny (crossF p q) :=
  fun _ hu x => (hp hu x).mul_bound_rapid (hq hu x) (holds_of_all fun _ => norm_cross_le ..)

lemma Tiny.cross (hp : r.Tiny p) (hq : r.Tempered q) : r.Tiny (crossF p q) :=
  fun _ hu x => (hp hu x).mul_bound (hq hu x) (holds_of_all fun _ => norm_cross_le ..)

lemma bs_sub_same [KernelTheory] (hp : r.Cx k p) (hq : r.Cx l q) :
    r.Same (r.bsF p - r.bsF q) (r.bsF (p - q)) := by
  filter_upwards [hp, hq, r.L_pos] with i f g hl
  intro t ht
  exact (biotSavart_sub (f.slice t ht).smooth.continuous (g.slice t ht).smooth.continuous
    (.inl hl)).symm

end Algebra

/-- Existence of a polynomial budget for spatial jets, through fixed order. -/
def Coarse (k : ℕ) (f : Flow) : Prop :=
  ∃ B, PolyGrowth B ∧ Ev i, ∀ t ∈ (r.P i).deep, JetBoundOn k 1 1 (f i t) univ (B i)

section

variable {r} {k l : ℕ} {f g : Flow}

namespace Coarse

lemma tempered (hf : r.Coarse k f) : r.Tempered f := by
  obtain ⟨A, hA, h⟩ := hf
  intro u hu x
  have hl : Ev i, ‖eval f u x i‖ ≤ A i := by
    filter_upwards [h, hu] with i j ht using (j _ ht _ trivial).norm_le
  growth [hl, hA]

lemma order (hf : r.Coarse k f) (h : l ≤ k := by decide) : r.Coarse l f := by
  obtain ⟨A, hA, hj⟩ := hf
  exact ⟨_, hA, hj.mono fun _ j t ht => (j t ht).order h⟩

lemma sub (hf : r.Coarse k f) (hg : r.Coarse k g) : r.Coarse k (f - g) := by
  obtain ⟨A, hA, hj⟩ := hf
  obtain ⟨B, hB, hk⟩ := hg
  refine ⟨_, hA.add hB, ?_⟩
  filter_upwards [hj, hk] with i j k using fun t ht => (j t ht).sub (k t ht)

lemma cross (hf : r.Coarse k f) (hg : r.Coarse k g) :
    r.Coarse k (crossF f g) := by
  obtain ⟨A, hA, ha⟩ := hf
  obtain ⟨B, hB, hb⟩ := hg
  refine ⟨_, hA.mul hB, ?_⟩
  filter_upwards [ha, hb] with i f g using fun t ht => (f t ht).cross (g t ht)

lemma smul (hf : r.Coarse k f) {c : RepresentativeSequence ℝ} (hc : PolyGrowth c) :
    r.Coarse k (fun i => c i • f i) := by
  obtain ⟨A, hA, hj⟩ := hf
  refine ⟨fun i => ‖c i‖ * A i, by growth [hA, hc], hj.mono ?_⟩
  exact fun i j _ ht => (j _ ht).const_smul (c i)

lemma curl (hf : r.Coarse (k + 1) f) : r.Coarse k (rot f) := by
  obtain ⟨A, hA, hj⟩ := hf
  refine ⟨fun i => 3 * pdCost k 1 1 * A i, by growth [hA], hj.mono ?_⟩
  exact fun _ j _ ht => (j _ ht).curl zero_lt_one

lemma bs [KernelTheory] (hf : r.Coarse k f) : r.Coarse k (r.bsF f) := by
  obtain ⟨A, hA, hj⟩ := hf
  refine ⟨fun i => shellC 3 * newtonC * r.L i * A i,
    by growth [hA, r.poly_L], ?_⟩
  filter_upwards [hj, r.L_pos] with i j hl
  exact fun t ht => JetBoundOn.biotSavart (j t ht) hl

end Coarse

lemma Tiny.bs [KernelTheory] (hf : r.Tiny f) : r.Tiny (r.bsF f) := by
  obtain ⟨A, hA, hj⟩ := hf.bound
  intro u hu x
  have hl : Ev i, ‖eval (r.bsF f) u x i‖ ≤ shellC 3 * newtonC * r.L i * A i := by
    filter_upwards [hj, hu, r.L_pos] with i j ht hL
    exact norm_biotSavart_local hL (fun y _ => j _ ht y)
  growth [hl, hA, r.poly_L]

private lemma Tiny.jet (hf : r.Tiny f) (hg : r.Coarse 2 f) :
    ∃ B, Rapid B ∧ Ev i, ∀ t ∈ (r.P i).deep, JetBoundOn 1 1 1 (f i t) univ (B i) := by
  obtain ⟨B, hB, hb⟩ := hf.bound
  obtain ⟨A, hA, ha⟩ := hg
  refine ⟨fun i => interpCost 1 ^ (2 * 1) * √(|B i| * |A i|), by growth [hA, hB], ?_⟩
  filter_upwards [ha, hb] with i j b
  intro t ht x _
  exact (((j _ ht).weaken (le_abs_self _)).subset (subset_univ _)).interp_half
    zero_lt_one (fun y _ => (b _ ht y).trans (le_abs_self _))

lemma Tiny.curl (hf : r.Tiny f) (hg : r.Coarse 2 f) : r.Tiny (rot f) := by
  obtain ⟨A, hA, hj⟩ := hf.jet hg
  intro u hu x
  have hl : Ev i, ‖eval (rot f) u x i‖ ≤ 3 * pdCost 0 1 1 * A i := by
    filter_upwards [hj, hu] with i j ht using ((j _ ht _ trivial).curl zero_lt_one).norm_le
  growth [hl, hA]

end

lemma tiny_lie {U b} (hc : r.Coarse 2 U) (hb : r.Coarse 2 b)
    (ht : r.Tiny U) : r.Tiny (lieOneF U b) := by
  obtain ⟨A, hA, j⟩ := ht.jet hc
  obtain ⟨B, hB, k⟩ := hb.order (by decide : 1 ≤ 2)
  intro u hu x
  have h : Ev i, ‖eval (lieOneF U b) u x i‖ ≤ 2 * (3 : ℕ) * pdCost 0 1 1 * A i * B i := by
    filter_upwards [j, k, hu] with i j k m
    exact ((j _ m _ trivial).lieOne (k _ m _ trivial) zero_lt_one).norm_le
  growth [h, hA, hB]

lemma rot_sub {p q} (hp : r.Cx 2 p) (hq : r.Cx 2 q) :
    r.Same (rot p - rot q) (rot (p - q)) := by
  filter_upwards [hp.smooth (l := 1), hq.smooth (l := 1)] with i f g
  intro t ht
  funext x
  exact (curl_op.sub_pi ((f t ht).differentiable one_ne_zero x)
    ((g t ht).differentiable one_ne_zero x)).symm

lemma proj_sub [KernelTheory] {p q} (hp : r.Cx 2 p) (hq : r.Cx 2 q) :
    r.Tiny (r.proj p - r.proj q - r.proj (p - q)) := by
  refine tiny_zero.of_same ?_
  filter_upwards [r.rot_sub hp hq,
    bs_sub_same (hp.curl (k := 1)) (hq.curl (k := 1))] with i c b
  intro t ht
  change (r.proj p - r.proj q) i t - r.proj (p - q) i t = 0
  exact sub_eq_zero.mpr ((b ht).trans (congrArg (biotSavart (r.L i)) (c ht)))

/-! ## Vorticity passengers -/

/-- The deep replay velocity including ambient. -/
abbrev V : Flow := fun i => (r.E i).v (r.P i) (r.s i)

/-- Vorticity (`RideTwo`) or impulse (`RideOne`) passenger `p` with source `g`,
transported at replay velocity; e.g., `RideOne` means $(∂_t+\mathcal L_V)p=g$
for Lie derivative of a one-form. -/
abbrev RideTwo (p g : Flow) :=
  Ev i, VorticityEquation 0 (r.V i) (g i) (p i) (r.P i).deep

abbrev RideOne (p g : Flow) :=
  Ev i, Impulses 0 (r.V i) (g i) (p i) (r.P i).deep

/-- Pointwise witness form of the passenger bound. -/
private lemma vort_charge {p g : Flow} (hp : r.Cx 2 p) (he : r.RideTwo p g)
    {u} (hu : r.DeepTime u) (x) :
    ∃ v y, r.DeepTime v ∧ Ev i, ‖eval p u x i‖ ≤
      2 * (r.p i).loose * max ‖eval p r.start y i‖ ‖eval g v y i‖ := by
  suffices h : Ev i, ∃ t y, t ∈ (r.P i).deep ∧ ‖p i (u i) (x i)‖ ≤
      2 * (r.p i).loose * max ‖p i (r.start i) y‖ ‖g i t y‖ by
    nonstandard at h
    exact h
  filter_upwards [hp, he, r.good, hu] with i cx eqn good mem
  -- Otherwise normalize by the cost at x, contradict passenger stability.
  by_contra! bad
  let c := 2 * (r.p i).loose / ‖p i (u i) (x i)‖
  have atStart y : ‖c • p i (r.start i) y‖ ≤ 1 := by pay [bad _ y mem]
  have source t (ht : t ∈ (r.P i).deep) y : ‖c • g i t y‖ ≤ 1 := by pay [bad t y ht]
  have bound : ‖c • p i (u i) (x i)‖ ≤ (r.p i).loose :=
    good.passenger.vort _ _ (cx.smul_time continuousOn_const)
      (eqn.const_smul c) atStart source _ mem (x i)
  pay [bound, bad _ (x i) mem]

lemma vort_tiny {p g : Flow} (hp : r.Cx 2 p) (he : r.RideTwo p g)
    (hi : r.TinyStart p) (hg : r.Tiny g) :
    r.Tiny p := by
  intro u hu x
  obtain ⟨v, y, hv, h⟩ := r.vort_charge hp he hu x
  growth [hi y, hg hv y, h, r.loose_bound.1]

lemma vort_tempered {p g : Flow} (hp : r.Cx 2 p) (he : r.RideTwo p g)
    (hi : ∀ x, PolyGrowth (eval p r.start x)) (hg : r.Tempered g) :
    r.Tempered p := by
  intro u hu x
  obtain ⟨v, y, hv, h⟩ := r.vort_charge hp he hu x
  growth [hi y, hg hv y, h, r.loose_bound.1]

/-! ## Impulse feedback -/

section Stability

variable [Separated e] [ImpulseTheory]

/-- Thin vorticity: small, and rapid off-body. -/
structure Thin (w : Flow) : Prop where
  size {u} (hu : r.DeepTime u) (x) : eval w u x ≼ fun i => r.R u i ^ (-0.9 : ℝ)
  off {u} (hu : r.DeepTime u) (x) (hx : Ev i, x i ∉ (r.P i).body (u i)) : Rapid (eval w u x)

/-- A one-form `p` driven by its own projected velocity `U` crossed with
a thin vorticity `w`, up to rapid errors. -/
structure Feedback (p U w : Flow) : Prop where
  reg : r.Cx 2 p
  curl : r.Tempered (rot p)
  velocity : r.Tiny (U - r.proj p)
  thin : r.Thin w
  start : r.TinyStart p
  eqn : ∃ g, r.RideOne p g ∧ r.Tiny (g - crossF U w)

omit [Separated e] in
/-- Project an impulse, preserving its budget `B` modulo subpower losses.
No need to bound all derivatives polynomially: just curl. -/
private lemma vel_budget {p U w} (sys : r.Feedback p U w)
    {u B : RepresentativeSequence ℝ} (hu : r.DeepTime u)
    (hB : Ev i, 0 < B i) (hb : PolyGrowth B⁻¹)
    (h : ∀ y, Ev i, ‖eval p u y i‖ ≤ B i) (x) : eval U u x ≼ B := by
  rw [← sub_add_cancel (eval U u x) (eval (r.proj p) u x)]
  apply Growth.add
  · have err : Rapid (eval U u x - eval (r.proj p) u x) := sys.velocity hu x
    growth (mode := coarse) [err, hB, hb]
  obtain ⟨W, hW, hw⟩ := sys.curl.bound
  have h' : Ev i, ∀ y, ‖p i (u i) y‖ ≤ B i := holds_all.mpr h
  refine NearlyInternal.Conv.biotSavart_curl_growth hB hb (.refl _) r.poly_L hW ?_
  filter_upwards [r.L_pos, sys.reg.smooth (l := 1), hu, h', hw] with i hl s ht b c
  exact ⟨hl, s _ ht, .self hl, b, c _ ht⟩

/-- Bootstrap for any such coupled system: assume $M$ (at least
inverse polynomial) budgets the impulse with depth weight $R^{-2}$.
Then it actually budgets it with weight $R^{-2.2}$ (we only need
it modulo subpower losses). Key:

* Same $M/R^2$ budget (modulo subpower losses) on velocity.
* Thin vorticity supplies another $R^{-0.9}$.
* Stability of Passenger on impulse with such a source.
-/
private lemma upgrade {p U w} (h : r.Feedback p U w)
    {M : RepresentativeSequence ℝ} (hM : Ev i, 0 < M i) (hm : PolyGrowth M⁻¹)
    (hb : ∀ u, r.DeepTime u → ∀ x, Ev i, ‖eval p u x i‖ ≤ M i / r.R u i ^ 2)
    ⦃v⦄ (hv : r.DeepTime v) (y) :
    eval p v y ≼ fun i => M i / r.R v i ^ (2.20 : ℝ) := by
  have vel u (hu : r.DeepTime u) x :
      eval U u x ≼ fun i => M i / r.R u i ^ 2 :=
    r.vel_budget h hu (by growth [hM, (r.depth hu).2])
      (by growth [hm, (r.depth hu).1]) (hb u hu) x

  -- So p/M is a passenger with source cheap enough to invoke the stability
  -- of the deep replay: check the off-body budget and the global amplitude.
  obtain ⟨g, hg, tiny⟩ := h.eqn
  let c := M⁻¹
  have hi : Ev i, ∀ x, ‖c i • p i (r.start i) x‖ ≤ (r.p i).loose⁻¹ := by
    refine holds_all.mpr fun x => ?_
    growth (mode := coarse) [r.loose_bound, h.start x, hm]
  have source : Ev i, ∀ t ∈ (r.P i).deep, ∀ x,
      (x ∉ (r.P i).body t → ‖c i • g i t x‖ ≤ (r.p i).loose⁻¹) ∧
      ‖c i • g i t x‖ ≤ (r.P i).R t ^ (-2.21 : ℝ) := by
    refine r.everywhere fun u hu x => holds_and.mpr ?_
    let E := eval g u x - eval (crossF U w) u x
    have err : Rapid E := tiny hu x
    have b : Ev i, ‖eval g u x i‖ ≤ ‖E i‖ + ‖eval U u x i‖ * ‖eval w u x i‖ :=
      holds_of_all fun _ => (norm_le_norm_sub_add _ _).trans
        (add_le_add le_rfl (norm_cross_le ..))
    have vel' := vel u hu x
    constructor
    · refine holds_imp.mpr fun hx => ?_
      growth (mode := coarse) [err, b, vel', h.thin.off hu x hx, hm, r.depth hu, r.loose_bound]
    · have acc : E ≼ fun i => M i / r.R u i ^ 3 := by
        growth (mode := coarse) [err, hM, hm, r.depth hu]
      growth [acc, b, vel', h.thin.size hu x, hM, r.deep hu, (r.depth hu).2]

  have hlast : Ev i, ‖c i • eval p v y i‖ ≤ r.R v i ^ (-2.20 : ℝ) := by
    filter_upwards [h.reg, r.good, hg, hv, hi, source]
      with i cx good eqn ht start price
    exact good.passenger.impulse _ _ (cx.smul_time continuousOn_const)
      (eqn.trEq.const_smul .lieOne (c i)) start
      (fun t m x => (price t m x).1) (fun t m x => (price t m x).2) _ ht _
  growth [hlast, (r.depth hv).2, hM]

omit [Separated e] [ImpulseTheory] in
/-- Peak of the $R^2$-weighted impulse. -/
private lemma peak {p : Flow} (hp : r.Cx 2 p) :
    ∃ v y, r.DeepTime v ∧ ∀ u, r.DeepTime u → ∀ x,
      Ev i, ‖eval p u x i‖ * r.R u i ^ 2 ≤ ‖eval p v y i‖ * r.R v i ^ 2 := by
  suffices h : Ev i, ∃ t y, t ∈ (r.P i).deep ∧ ∀ s ∈ (r.P i).deep, ∀ x,
      ‖p i s x‖ * (r.P i).R s ^ 2 ≤ ‖p i t y‖ * (r.P i).R t ^ 2 by
    nonstandard at h
    exact h
  filter_upwards [hp, r.seats.clear, r.start_mem, r.L_pos] with i reg clear start pos
  let box := closure (perBox (r.L i) : Set R3)
  let cost := fun z : ℝ × R3 => ‖p i z.1 z.2‖ * (r.P i).R z.1 ^ 2
  have hcost : ContinuousOn cost ((r.P i).deep ×ˢ box) := by
    apply ContinuousOn.mul
    · exact reg.continuousOn.norm.mono (prod_mono_right (subset_univ _))
    · exact ((clear.ok.depth.smooth.continuous.comp continuous_fst).pow _).continuousOn
  obtain ⟨⟨t, y⟩, ⟨ht, _⟩, bound⟩ :=
    (isCompact_Icc.prod (isCompact_closure_perBox _)).exists_isMaxOn
      ⟨(_, 0), start, subset_closure (zero_mem_perBox pos)⟩ hcost
  refine ⟨t, y, ht, fun s hs x => ?_⟩
  obtain ⟨j, hj⟩ := exists_shift_mem_perBox pos x
  rw [← (reg.per s hs).perShift x j]
  exact bound (a := (s, x + perShift (r.L i) j)) ⟨hs, subset_closure hj⟩

/-- Rigidity of the feedback system through the deep leg. Both
impulse and projection vanish to arbitrary polynomial accuracy. -/
lemma feedback {p U w} (h : r.Feedback p U w) : r.Tiny p ∧ r.Tiny U := by
  obtain ⟨v, y, hv, peak⟩ := r.peak h.reg
  let M i := ‖eval p v y i‖ * r.R v i ^ 2
  have budget u (hu : r.DeepTime u) x : Ev i, ‖eval p u x i‖ ≤ M i / r.R u i ^ 2 := by
    filter_upwards [peak u hu x, (r.depth hu).2] with i cost hp
    exact (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hp) _)).mpr cost

  -- If peak not rapid, use its own height as budget; the upgrade
  -- contradicts attainment of the peak.
  have tiny : Rapid M := by
    by_contra bad
    have pos : Ev i, 0 < M i := by growth (mode := coarse) [bad, (r.depth hv).2]
    have inv : PolyGrowth M⁻¹ := by growth [bad]
    growth [r.upgrade h pos inv budget hv y, pos, r.deep hv, (r.depth hv).2]
  have ht : r.Tiny p := by
    intro u hu x
    growth [budget u hu x, (r.depth hu).2, tiny]
  exact ⟨ht, fun _ hu x a =>
    r.vel_budget h hu (holds_of_all (scalePower_pos a)) (by growth)
      (fun z => rapid_iff_le_scalePower.mp (ht hu z) a) x⟩

end Stability

/-! ## Euler flow -/

open Chamber

abbrev m : Flow := fun i => (r.E i).m
abbrev «ω» : Flow := rot r.m
abbrev π : Flow := fun i => (r.E i).π
abbrev H : Flow := fun i => (r.P i).H
/-- Velocity for a vorticity `w`: ambient plus induced. -/
abbrev wind (w : Flow) : Flow := r.H + r.bsF w

lemma same_V : r.Same r.V (r.wind r.ω) := by
  filter_upwards [r.echo.zero] with i h
  intro t ht
  have h₁ : (r.s i).base.ambient (r.P i) t = r.H i t := by
    change r.H i t + _ = _
    rw [h t ht, add_zero]
  funext x
  exact congrArg (· + r.bsF r.ω i t x) (congrFun h₁ x)

private lemma price_m : (10 : ℕ∞ω) ≤ ↑r.k + 3 := by
  exact_mod_cast (show 10 ≤ r.k + 3 from (by decide : 10 ≤ 500).trans
    (r.hk.trans (Nat.le_add_right _ _)))

lemma cx_m : r.Cx 10 r.m := r.good.mono fun _ h => h.m_reg.of_le r.price_m
lemma cx_ω : r.Cx 9 r.ω := r.cx_m.curl
lemma cx_π : r.Cx 10 r.π := r.good.mono fun _ h => h.π_reg.of_le r.price_m

lemma coarse_m : r.Coarse 3 r.m := ⟨_, r.loose_bound.1, r.good.mono fun _ h t ht =>
  (h.m_crude t ht).order (Nat.le_add_left ..)⟩
lemma coarse_ω : r.Coarse 2 r.ω := r.coarse_m.curl
lemma coarse_π : r.Coarse 3 r.π := ⟨_, r.loose_bound.1, r.good.mono fun _ h t ht =>
  (h.π_crude t ht).order (Nat.le_add_left ..)⟩

section
variable [KernelTheory]

lemma cx_wind {w} (hw : r.Cx 9 w) : r.CxR 9 (r.wind w) := by
  filter_upwards [r.seats.clear, hw.bs.cxR, r.L_pos] with i h f hl
  exact (h.reg.of_le (by decide)).add f hl

lemma cx_V : r.CxR 9 r.V := by
  filter_upwards [r.cx_wind r.cx_ω, r.same_V] with i h eq using h.congr eq

lemma drift {w} (hw : r.Cx 9 w) :
    r.Same (r.V - r.wind w) (r.bsF (r.ω - w)) := by
  filter_upwards [r.same_V, bs_sub_same r.cx_ω hw] with i hv eq
  intro t ht
  change r.V i t - (_ + _) = _
  rw [hv ht, ← eq ht]
  exact add_sub_add_left_eq_sub ..

lemma curl_rider {p g} (hp : r.Cx 3 p) (hg : r.CxR 1 g) (he : r.RideOne p g) :
    r.RideTwo (rot p) (rot g) := by
  filter_upwards [hp, hg, he, r.cx_V, r.L_pos] with i f h eq v hl
  exact Impulses.curl hl (BRCOn.const (0 : ℝ)) (v.of_le (by decide)) h f eq

lemma rider_ω : r.RideTwo r.ω 0 := by
  have hz : rot (0 : Flow) = 0 := by funext i t; exact curl_op.zero
  rw [← hz]
  exact r.curl_rider r.cx_m.order (holds_of_all fun _ => .zero)
    (r.good.mono fun _ h => h.m_imp)

end

/-! ## Almost nonlinear vorticity solutions -/

abbrev divergence (w : Flow) : Fields ℝ := fun i t => coordDivergence (w i t)

/-- An approximate solution ready for comparison: thin enough,
and rapid errors in divergence, equation and start values. -/
structure ApproxVort (w : Flow) : Prop where
  cx : r.Cx 9 w
  coarse : r.Coarse 2 w
  thin : r.Thin w
  div : r.Tiny (divergence w)
  eqn : ∃ g, r.Tiny g ∧ Ev i, VorticityEquation 0 (r.wind w i) (g i) (w i) (r.P i).deep
  start : r.TinyStart (r.ω - w)

omit e [Scale] in
private lemma force {v w : R3 → R3} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (x g : R3) :
    curl (fun y => cross (v y) (w y)) x + (-g - coordDivergence w x • v x) =
      0 - g - lieTwo v w x := by
  rw [curl_cross (hv.differentiable one_ne_zero _) (hw.differentiable one_ne_zero _),
    lieTwo, lieBracket]
  abel

/-- Difference equation. At velocity `V`, with velocity difference `U`,
the difference of vorticities transports as a two-form with source
curl of `U × w` plus errors, one from the equation, one from divergence. -/
private lemma rider_base [KernelTheory] {w} (h : r.ApproxVort w) :
    ∃ f, r.Tiny f ∧
      r.RideTwo (r.ω - w) (rot (crossF (r.bsF (r.ω - w)) w) + f) := by
  obtain ⟨g, hg, he⟩ := h.eqn
  let U := r.bsF (r.ω - w)
  refine ⟨fun i t x => -g i t x - divergence w i t x • U i t x, ?_, ?_⟩
  · intro u hu x
    have hv : r.Tempered U := (r.coarse_ω.sub h.coarse).bs.tempered
    growth [hg hu x, h.div hu x, hv hu x]
  have us : r.Smooth 1 U := (r.cx_ω.sub h.cx).bs.smooth
  filter_upwards [he, r.rider_ω, r.drift h.cx, us, r.cx_V.smooth (l := 1),
    (r.cx_wind h.cx).smooth (l := 1), r.cx_ω.smooth (l := 2), h.cx.smooth (l := 2)]
    with i eq rides drift u v wind curl w'
  refine (rides.difference eq v wind curl w').congr_F ?_
  intro t ht
  funext x
  have hd : r.V i t - r.wind w i t = U i t := drift ht
  beta_reduce
  rw [hd]
  exact force (u t ht) ((w' t ht).of_le (by decide)) x _

private lemma launch [KernelTheory] [RealExistCore] {g} (hg : r.Cx 9 g) :
    ∃ p, r.Cx 3 p ∧ r.RideOne p g ∧ (∀ i, p i (r.start i) = 0) := by
  refine ⟨fun i => impulse (r.L i) 0 (r.V i) (g i) (r.start i) 0, ?_⟩
  rw [← and_assoc]
  refine ⟨holds_and.mp ?_, fun i => impulse_initial⟩
  filter_upwards [hg.cxR, r.cx_V, r.interval, r.L_pos] with i g' v I hl
  exact solve_impulse_real (k := 3) (by decide) hl I.1 I.2 le_rfl v g' .zero

/-- Comparison of the deep Euler vorticity with a good approximate solution:
matches everywhere to arbitrary polynomial accuracy. -/
lemma tight [Separated e] [ImpulseTheory] [RealExistCore]
    {w} (h : r.ApproxVort w) : r.Tiny (r.ω - w) := by
  let q := r.ω - w
  let U := r.bsF q
  let g := crossF U w
  obtain ⟨f, hf, he⟩ : ∃ f, r.Tiny f ∧ r.RideTwo q (rot g + f) := r.rider_base h
  have qc : r.Cx 9 q := r.cx_ω.sub h.cx
  have qb : r.Coarse 2 q := r.coarse_ω.sub h.coarse
  have gc : r.Cx 9 g := qc.bs.cross h.cx

  -- Launch impulse p to account (exactly) for source curl g.
  obtain ⟨p, pc, pe, ps⟩ := r.launch gc
  have cc : r.Cx 2 (rot p) := pc.curl
  have ce := r.curl_rider pc gc.cxR.order pe

  -- Subtract the impulse part.
  have rest : r.Tiny (q - rot p) := by
    refine r.vort_tiny (qc.order.sub cc) ?_ ?_ hf
    · filter_upwards [he, ce, qc.smooth (l := 2), cc.smooth le_rfl] with i rq rc sq sc
      exact (rq.sub rc sq sc).congr_F (fun _ _ => funext fun _ => (add_sub_cancel_left ..).symm)
    · intro x
      refine (h.start x).congr (holds_of_all fun i => ?_)
      change q i _ _ = q i _ _ - curl (p i (r.start i)) _
      rw [ps i, curl_op.zero, Pi.zero_apply, sub_zero]

  -- Thus q and curl p match modulo rapid error. In particular curl p
  -- is polynomially bounded; we needn't propagate derivatives in the
  -- impulse equation. Also the velocity is (to rapid error) exactly
  -- the projected velocity of p. Thus we can close the feedback!
  have hfb : r.Feedback p U w := by
    refine ⟨pc.order, ?_, rest.bs.of_same (bs_sub_same qc cc), h.thin, ?_, g, pe, ?_⟩
    · rw [← sub_sub_cancel q (rot p)]
      exact qb.tempered.sub rest.tempered
    · exact fun x => Rapid.of_zero (holds_of_all fun i => congrFun (ps i) (x i))
    · exact sub_self g ▸ tiny_zero
  have gt : r.Tiny g := (r.feedback hfb).2.cross h.coarse.tempered

  -- Now at vorticity level. g stays tiny even after a curl
  -- (interpolate on g, not on p).
  exact r.vort_tiny qc.order he h.start ((gt.curl (qb.bs.cross h.coarse)).add hf)

/-! ## Almost canonical impulse solutions -/

/-- Canonical impulse variation of the deep replay, scaled by `a`. -/
abbrev sp (a : RepresentativeSequence ℝ) : Flow := fun i => a i • r.π i

/-- Zero incident variation. -/
def SoloWind := Ev i, ∀ t ∈ (r.P i).deep, (r.s i).tan.w t = 0

lemma cx_sp (a) : r.Cx 2 (r.sp a) :=
  (r.cx_π.order (l := 2)).mono fun i h => h.smul_time (continuousOn_const (c := a i))

lemma coarse_sp {a} (ha : PolyGrowth a) : r.Coarse 2 (r.sp a) :=
  (r.coarse_π.smul ha).order

lemma rot_sp (a i t) : rot (r.sp a) i t = a i • (r.E i).tangent t :=
  curl_op.const_smul_pi _ _

lemma spark [KernelTheory] (h : r.SoloWind) (a) :
    r.RideOne (r.sp a) (crossF (r.proj (r.sp a)) r.ω) := by
  filter_upwards [r.good, h] with i good hw
  refine (good.π_imp.trEq.const_smul .lieOne (a i)).congr_F ?_
  intro t ht
  funext x
  change cross (biotSavart _ (rot (r.sp a) i t) x) (r.ω i t x) =
    a i • cross ((r.s i).tan.w t x + biotSavart (r.L i) ((r.E i).tangent t) x) (r.ω i t x)
  rw [hw t ht, Pi.zero_apply, zero_add, r.rot_sp, biotSavart_smul, Pi.smul_apply, cross_smul_left]

/-- An approximate impulse variation `b`, relative to approximate
vorticity `w` (and scaled as dictated by its start values). -/
structure ApproxSpark (w : Flow) (a : RepresentativeSequence ℝ) (b : Flow) : Prop where
  cx : r.Cx 2 b
  coarse : r.Coarse 2 b
  eqn : ∃ g, r.Tiny (g - crossF (r.proj b) w) ∧
    Ev i, Impulses 0 (r.wind w i) (g i) (b i) (r.P i).deep
  start : r.TinyStart (r.sp a - b)

omit e [Scale] in
private lemma collect (u z w y g l : Flow) :
    crossF u y - g - l - crossF (u - z) w =
      crossF u (y - w) - (g - crossF z w) - l := by
  funext i t x
  simp only [crossF, Pi.sub_apply, cross_sub_left, cross_sub_right]
  abel

/-- Comparison of impulse variations: matches everywhere to arbitrary
polynomial accuracy. -/
lemma tight_spark [Separated e] [ImpulseTheory] [RealExistCore]
    {w a b} (hw : r.ApproxVort w) (hs : r.SoloWind) (ha : PolyGrowth a)
    (h : r.ApproxSpark w a b) : r.Tiny (r.sp a - b) := by
  have t := r.tight hw
  have twist : r.Tiny (lieOneF (r.V - r.wind w) b) := by
    apply (r.tiny_lie (r.coarse_ω.sub hw.coarse).bs h.coarse t.bs).of_same
    exact (r.drift hw.cx).mono fun _ eq _ ht =>
      congrArg (lieOne · _) (eq ht)
  have c := r.cx_sp a
  have d := r.coarse_sp ha
  obtain ⟨g, hg, he⟩ := h.eqn
  -- Use impulse stability directly on the difference. The velocity in
  -- the feedback is the difference of projected impulses (not the
  -- velocity difference V - wind w from transporting the fields).
  suffices fb : r.Feedback (r.sp a - b) (r.proj (r.sp a) - r.proj b) w
    from (r.feedback fb).1
  refine ⟨c.sub h.cx, (Coarse.curl (k := 1) (d.sub h.coarse)).tempered,
    r.proj_sub c h.cx, hw.thin, h.start,
    crossF (r.proj (r.sp a)) r.ω - g - lieOneF (r.V - r.wind w) b, ?_, ?_⟩
  · filter_upwards [r.spark hs a, he, r.cx_V.smooth (l := 1),
      (r.cx_wind hw.cx).smooth (l := 1), c.smooth le_rfl, h.cx.smooth le_rfl]
      with i a' b' v w' sa sb
    exact a'.trEq.difference b'.trEq .lieOne v w' sa sb
  · -- After extracting the feedback term, the errors are
    -- from ω - w, the impulse equation, and the velocity difference twist.
    rw [collect]
    exact (((d.curl (k := 1)).bs.tempered.cross t).sub hg).sub twist

end Run
end PressureFeedback.ChamberPackets.Entry

end

end OAI.MathematicalPhysics.NavierStokes
