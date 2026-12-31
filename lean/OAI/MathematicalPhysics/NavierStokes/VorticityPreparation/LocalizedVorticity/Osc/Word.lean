module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tiny
public import OAI.Analysis.AsymptoticField.Symbol.Comp
public import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
public import OAI.Analysis.VectorCalculus.Basic
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Flow

/-! # Frozen words

We carry out the synthesis for fixed nonstandard parameters. Here the cell size h is
tiny compared to our input bounds, and sub-power estimates mean we can ignore all
polynomial losses in those bounds. This regime suffices for the finitary result by a
bad sequence argument, which will take n comparable to a polynomial budget Q,
with h ≤ 1/Q.

We compare a word (physical map) with a model in cell coordinates frozen
at a physical point p. At each physical x, the first jets (in cell
variables) should agree to O(h + |x-p|), allowing sub-power losses (`Approx`).

We argue that a model (family indexed by p) can be synthesized to this
accuracy (`Make`). In general a synthesized word can only be performed in a particular
frame relative to the world, since the single shear command requires particular axes.
But crucially, zero-yaw words can be freely reoriented.
-/

open OAI.Analysis.AsymptoticField.Symbol OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Osc

open Analysis.AsymptoticField
open scoped FastVector ContDiff

variable [Scale]

/-- Cell size `h`, macroscopic taper radius `r`, word pitch `h * period`,
and output budget `Q`. The input bounds may have sub-power growth. -/
structure Regime where
  h : RepresentativeSequence ℝ
  r : RepresentativeSequence ℝ
  period : RepresentativeSequence ℝ
  Q : RepresentativeSequence ℝ
  pos : Ev i, 0 < h i
  tiny : h ≺ 1
  one_r : Ev i, 1 ≤ r i
  r_small : r ≼ 1
  period_pos : Ev i, 0 < period i
  period_up : period ≼ 1
  Q_one : Ev i, 1 ≤ Q i
  Q_large : (1 : RepresentativeSequence ℝ) ≺ Q

abbrev Map := R3 → R3
/-- Models have a physical base point indexing a map in cell coordinates. -/
abbrev Model := R3 → Map

structure Mild (f : RepresentativeSequence Map) : Prop where
  diff : Ev i, Differentiable ℝ (f i)
  jac (x : RepresentativeSequence R3) : (fun i => fderiv ℝ (f i) (x i)) ≼ 1

/-- A physical map is approximated by the model.
We permit arbitrary input errors (up to the target accuracy η). -/
structure Approx (E : Regime) (f : RepresentativeSequence Map)
    (g : RepresentativeSequence Model) : Prop where
  actual : Mild f
  model (p : RepresentativeSequence R3) : Mild (fun i => g i (p i))
  disp (x : RepresentativeSequence R3) : (fun i => f i (x i) - x i) ≼ E.h
  shift {p x y : RepresentativeSequence R3} {η : RepresentativeSequence ℝ} :
    E.h ≼ η → x - p ≼ η → x - E.h • y ≼ E.h * η →
    (fun i => f i (x i) - E.h i • g i (p i) (y i)) ≼ E.h * η ∧
    (fun i => fderiv ℝ (f i) (x i) - fderiv ℝ (g i (p i)) (y i)) ≼ η

/-- Rotation from world to local coordinates. -/
abbrev Frame := {O : R3 ≃ₗᵢ[ℝ] R3 // O.toLinearMap.det = 1}
abbrev Profile := ℝ → ℝ

/-- Beyond the support radius, with a margin so this condition survives
composition (displacements are small). -/
def Far (E : Regime) (x : RepresentativeSequence R3) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Ev i, 12 * E.r i + δ ≤ ‖x i‖

/-- Make g using a word in frame O (world → local), with length k and yaw a. -/
def Make (E : Regime) (O : Frame) (k : ℕ) (a : RepresentativeSequence Profile)
    (g : RepresentativeSequence Model) : Prop :=
  ∃ f, Approx E f g ∧
  (Ev i, Tiny (E.h i) (E.h i * E.period i) (100 * E.r i) (E.Q i) k
    (O.1 ∘ f i ∘ O.1.symm) (a i)) ∧
  (∀ x : RepresentativeSequence R3, Far E x → Ev i,
    O.1 (f i (x i)) = tinyShear (E.h i) (E.h i * E.period i) (a i) (O.1 (x i)))

variable {E : Regime} {f f' : RepresentativeSequence Map} {g g' : RepresentativeSequence Model}
  {O : Frame} {k l : ℕ} {a b : RepresentativeSequence Profile}

lemma via {V : Type*} [SeminormedAddCommGroup V]
    {x y z : RepresentativeSequence V} {η : RepresentativeSequence ℝ}
    (h : x - y ≼ η) (h' : y - z ≼ η) : x - z ≼ η := by
  simpa only [sub_add_sub_cancel] using h.add h'

private lemma error_mul {V : Type*} [NonUnitalSeminormedRing V]
    {x y z w : RepresentativeSequence V} {η : RepresentativeSequence ℝ}
    (h : x - z ≼ η) (h' : y - w ≼ η) (hx : x ≼ 1) (hw : w ≼ 1) :
    x * y - z * w ≼ η := by
  apply via (y := x * w)
  · simpa only [mul_sub, one_mul] using hx.mul h'
  · simpa only [sub_mul, mul_one] using h.mul hw

lemma Mild.comp (h : Mild f) (h' : Mild f') : Mild (fun i => f i ∘ f' i) where
  diff := (holds_and.mpr ⟨h.diff, h'.diff⟩).mono fun _ hi => hi.1.comp hi.2
  jac x := by
    have j := (h.jac (fun i => f' i (x i))).mul (h'.jac x)
    rw [one_mul] at j
    apply j.congr
    filter_upwards [h.diff, h'.diff] with i hi hi'
    exact (fderiv_comp _ (hi _) (hi' _)).symm

lemma Mild.congr (h : Mild f) (he : Ev i, f i = f' i) : Mild f' where
  diff := by filter_upwards [h.diff, he] with i hi ei; rwa [← ei]
  jac x := (h.jac x).congr (by internal i; rw [he])

lemma Approx.comp (h : Approx E f g) (h' : Approx E f' g') :
    Approx E (fun i => f i ∘ f' i) (fun i p => g i p ∘ g' i p) where
  actual := h.actual.comp h'.actual
  model p := (h.model p).comp (h'.model p)
  disp x := via (h.disp (fun i => f' i (x i))) (h'.disp x)
  shift {p x y η} hη hx hxy := by
    obtain ⟨hm, jm⟩ := h'.shift hη hx hxy
    obtain ⟨hn, jn⟩ := h.shift hη (via ((h'.disp x).trans hη) hx) hm
    refine ⟨hn, ?_⟩
    apply (error_mul jn jm (h.actual.jac _) ((h'.model p).jac y)).congr
    filter_upwards [h.actual.diff, h'.actual.diff, (h.model p).diff, (h'.model p).diff]
      with i hi hi' ji ji'
    rw [fderiv_comp _ (hi _) (hi' _), fderiv_comp _ (ji _) (ji' _)]
    rfl

lemma Approx.congr (h : Approx E f g) (he : Ev i, g i = g' i) : Approx E f g' where
  actual := h.actual
  model p := (h.model p).congr (by internal i; rw [he])
  disp := h.disp
  shift hη hx hxy := by
    obtain ⟨hm, jm⟩ := h.shift hη hx hxy
    exact ⟨hm.congr (by internal i; rw [he]), jm.congr (by internal i; rw [he])⟩

lemma Approx.far {x : RepresentativeSequence R3} (h : Approx E f g) (hx : Far E x) :
    Far E (fun i => f i (x i)) := by
  obtain ⟨δ, hδ, he⟩ := hx
  have hd : Ev i, ‖f i (x i) - x i‖ < δ / 2 := by
    growth [E.tiny, h.disp x, holds_of_all (fun _ => hδ)]
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  internal i
  linarith [norm_le_norm_add_norm_sub (f i (x i)) (x i)]

lemma Make.congr (h : Make E O k a g) (he : Ev i, g i = g' i) :
    Make E O k a g' :=
  h.imp fun _ ⟨ap, w, z⟩ => ⟨ap.congr he, w, z⟩

lemma Make.comp (h : Make E O k a g) (h' : Make E O l b g') :
    Make E O (k + l) (a + b) (fun i p => g i p ∘ g' i p) := by
  obtain ⟨f, ap, w, z⟩ := h
  obtain ⟨f', ap', w', z'⟩ := h'
  refine ⟨_, ap.comp ap', ?_, ?_⟩
  · internal i [w, w']
    have e : O.1 ∘ (f i ∘ f' i) ∘ O.1.symm =
        (O.1 ∘ f i ∘ O.1.symm) ∘ (O.1 ∘ f' i ∘ O.1.symm) := by funext; simp
    rw [e]
    exact w.comp w'
  intro x hx
  filter_upwards [z _ (ap'.far hx), z' x hx] with i hi hi'
  rw [Function.comp_apply, hi, hi', Pi.add_apply, tinyShear_add]
  rfl

lemma make_zero_iff : Make E O k 0 g ↔
    ∃ f, Approx E f g ∧
    (Ev i, Tiny (E.h i) (E.h i * E.period i) (100 * E.r i) (E.Q i) k
      (O.1 ∘ f i ∘ O.1.symm) 0) ∧
    ∀ x, Far E x → Ev i, f i (x i) = x i := by
  simp [Make]

lemma supported (z : ∀ x, Far E x → Ev i, f i (x i) = x i) :
    Ev i, ∀ x, 20 * E.r i < ‖x‖ → f i x = x := by
  nonstandard
  intro x hx
  refine z x ⟨1, one_pos, ?_⟩
  filter_upwards [hx, E.one_r] with i hi hi'
  linarith

def ident : Frame := ⟨.refl ℝ R3, LinearMap.det_id⟩

lemma Make.rotate (h : Make E O k 0 g) (O' : Frame) :
    Make E O' (k + 2) 0 g := by
  obtain ⟨f, ap, w, z⟩ := make_zero_iff.mp h
  refine make_zero_iff.mpr ⟨f, ap, ?_, z⟩
  filter_upwards [w, supported z, E.one_r] with i wi si ri
  let P := O.1.symm.trans O'.1
  have e : O'.1 ∘ f i ∘ O'.1.symm = P ∘ (O.1 ∘ f i ∘ O.1.symm) ∘ P.symm := by
    funext; simp [P]
  rw [e]
  apply wi.rotate
  · intro x hx
    rw [Function.comp_apply, Function.comp_apply, si, O.1.apply_symm_apply]
    rw [LinearIsometryEquiv.norm_map]
    linarith
  · apply (LinearMap.det_comp O'.1.toLinearMap O.1.symm.toLinearMap).trans
    rw [O'.2.trans O.2.symm]
    exact O.1.toLinearEquiv.det_mul_det_symm

section Jets

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {u : RepresentativeSequence (V → W)}

/-- Everywhere Gevrey-2 with sub-power losses. -/
def Soft (u : RepresentativeSequence (V → W)) : Prop := ∀ x, GJetAt .all 2 1 u x 1

/-- Like `Soft`, with no bound required on values. -/
def High (u : RepresentativeSequence (V → W)) : Prop := ∀ x, HAt .all 2 1 u x 1

lemma Soft.high (hu : Soft u) : High u := fun x => (hu x).toHAt

lemma High.jac (hu : High u) : Soft (fun i => fderiv ℝ (u i)) := by
  intro x
  simpa only [div_one] using (hu x).fderiv_all (holds_of_all fun _ => one_ne_zero)

lemma High.diff (hu : High u) : Ev i, Differentiable ℝ (u i) := by
  apply holds_all.mpr
  exact fun x => (hu x).differentiableAt trivial

lemma High.lip (hu : High u) {x y : RepresentativeSequence V}
    {η : RepresentativeSequence ℝ} (hxy : x - y ≼ η) :
    (fun i => u i (x i) - u i (y i)) ≼ η := by
  refine (HAt.lipschitz_segment (fun z _ => hu z) trivial
    (holds_of_all fun _ => one_ne_zero)).trans ?_
  simpa only [div_one, one_mul] using hxy.mag

lemma Soft.realize (hu : Soft u) :
    ∃ c, Slack c ∧ Ev i, ∀ k x, JetBoundAt k 2 (1 / c i) (u i) x (c i) := by
  simpa [JetBoundOn] using realize_jetOn_all (S := fun _ => Set.univ) (fun x _ => hu x)

lemma Soft.smooth (hu : Soft u) : Ev i, ContDiff ℝ ∞ (u i) := by
  obtain ⟨_, _, h⟩ := hu.realize
  internal i
  exact contDiff_infty.mpr fun n => contDiff_iff_contDiffAt.mpr fun x => (h n x).smooth

lemma Soft.paid (hu : Soft u) (E : Regime) :
    Ev i, ∀ k x, JetBoundAt k 2 (1 / E.Q i) (u i) x (E.Q i) := by
  obtain ⟨c, hc, h⟩ := hu.realize
  have hle : Ev i, c i ≤ E.Q i := by growth [E.Q_large, E.Q_one, hc.growth]
  filter_upwards [h, hle] with i hi hi' k x
  exact ((hi k x).shrink (one_div_le_one_div_of_le (hc.pos i) hi')).weaken hi'

lemma Soft.of_cost {B : RepresentativeSequence ℝ} (hB : B ≼ 1) (hp : Ev i, 0 < B i)
    (hu : Ev i, ∀ k x, JetBoundAt k 2 (B i)⁻¹ (u i) x (B i)) : Soft u := by
  intro x
  refine GJetAt.of_jetNorm fun _ _ => ⟨B⁻¹, B, by growth [hp, hB], hB, ?_⟩
  internal i
  rw [Pi.inv_apply, abs_of_pos (inv_pos.mpr hp)]
  exact hu _ _

lemma high_scale {c : RepresentativeSequence ℝ} (hc : c ≼ 1) : High (fun i (y : V) => c i • y) := by
  intro x
  have h := hc.smul (Growth.const (ContinuousLinearMap.id ℝ V))
  rw [one_mul] at h
  exact (HAt.clm h).weaken (by growth)

end Jets

lemma High.mild (hf : High f) : Mild f := ⟨hf.diff, fun x => (hf.jac x).value⟩

/-- Direct operation at cell scale with no slow variables. -/
lemma approx_scale (E : Regime) (hf : High f)
    (d : ∀ x : RepresentativeSequence R3, (fun i => f i (x i) - x i) ≼ 1) :
    Approx E (fun i x => E.h i • f i ((E.h i)⁻¹ • x)) (fun i _ => f i) := by
  have diff := hf.diff.mono fun i hi =>
    (hi.comp (differentiable_id.const_smul (E.h i)⁻¹)).const_smul (E.h i)
  have jac : Ev i, ∀ x,
      fderiv ℝ (E.h i • fun y => f i ((E.h i)⁻¹ • y)) x =
        fderiv ℝ (f i) ((E.h i)⁻¹ • x) := by
    filter_upwards [E.pos] with i hp x
    rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_inv_smul₀ hp.ne']
  refine ⟨⟨diff, fun x => ?_⟩, fun _ => hf.mild, ?_, ?_⟩
  · exact (hf.mild.jac _).congr (jac.mono fun _ hi => (hi _).symm)
  · intro x
    have j := (Growth.refl E.h).smul (d (E.h⁻¹ • x))
    rw [mul_one] at j
    apply j.congr
    filter_upwards [E.pos] with i hp
    simp [smul_sub, hp.ne', -Pi.smul_apply]
  intro p x y η _ _ hxy
  have u : E.h⁻¹ • x - y ≼ η := by
    have j := (Growth.refl E.h⁻¹).smul hxy
    apply (j.trans (by growth [E.pos])).congr
    filter_upwards [E.pos] with i hp
    simp [smul_sub, hp.ne', -Pi.smul_apply]
  refine ⟨((Growth.refl E.h).smul (hf.lip u)).congr ?_, (hf.jac.high.lip u).congr ?_⟩
  · exact holds_of_all fun _ => smul_sub ..
  · exact jac.mono fun _ hi => congrArg (· - _) (hi _).symm

structure Faces (a b : Fin 3) (O : Frame) : Prop where
  move : O.1 (unitVec a) = unitVec 0
  key (x : R3) : O.1 x 2 = x b

/-- Plane shear in world coordinates, made by one shear command. -/
lemma make_plane {a b : Fin 3} (face : Faces a b O) {t : RepresentativeSequence Profile} (ht : Soft t)
    (per : Ev i, Function.Periodic (t i) (E.period i)) :
    Make E O 1 (fun i z => t i (E.period i * z)) (fun i _ x => x + t i (x b) • unitVec a) := by
  let d : RepresentativeSequence Map := fun i x => t i (x b) • unitVec a
  let f : RepresentativeSequence Map := fun i x => E.h i • ((E.h i)⁻¹ • x + d i ((E.h i)⁻¹ • x))
  let u := fun i z => t i (E.period i * z)
  have soft : Soft d := fun x =>
    ((ht _).comp (HAt.id.map_const (EuclideanSpace.proj b))).map_const
      (.toSpanSingleton ℝ (unitVec a))
  have hu : Soft u := fun x => (ht _).comp (high_scale E.period_up x)
  have eq : Ev i, ∀ x,
      O.1 (f i x) = tinyShear (E.h i) (E.h i * E.period i) (u i) (O.1 x) := by
    filter_upwards [E.pos, E.period_pos] with i hi hi' x
    have e : E.period i * (x b / (E.h i * E.period i)) = (E.h i)⁻¹ * x b := by field_simp
    simp [f, d, tinyShear, u, face.key, face.move, e, smul_add, hi.ne', mul_smul]
  refine ⟨f, approx_scale E (f := fun i x => x + d i x) ?_ ?_, ?_,
    fun x _ => eq.mono (fun _ hi => hi _)⟩
  · exact fun x => HAt.id.add (soft.high x)
  · intro x
    simpa only [add_sub_cancel_left] using (soft x).value
  filter_upwards [eq, hu.paid E, per] with i ei ji pi
  have ei' : O.1 ∘ f i ∘ O.1.symm = tinyShear (E.h i) (E.h i * E.period i) (u i) := by
    funext
    rw [Function.comp_apply, Function.comp_apply, ei, O.1.apply_symm_apply]
  rw [ei']
  apply Tiny.shear
  exact ⟨fun z => by unfold u; rw [mul_add, mul_one, pi], ji⟩

end VorticityPreparation.LocalizedVorticity.Osc

end

/-! # Compact commands

A compact command can synthesize any frozen translation given by an
incompressible macroscopic velocity. We prove small-time Gevrey and
first-order estimates for this operation.
-/

namespace VorticityPreparation.LocalizedVorticity.Osc

open Analysis.AsymptoticField Function Set Metric
open scoped FastVector ContDiff

noncomputable section

variable [Scale]

variable {E : Regime} {v : RepresentativeSequence Map}
local notation "τ" => Real.smoothTransition

/-- Macroscopic field available for an incompressible flow. -/
public structure CompactField (E : Regime) (v : RepresentativeSequence Map) : Prop where
  soft : Soft v
  div : Ev i, ∀ x, coordDivergence (v i) x = 0
  supp : Ev i, ∀ x, 12 * E.r i < ‖x‖ → v i x = 0

private lemma clock : Soft (fun _ => deriv τ) := by
  have h : High (fun _ => τ) := fun _ => (HAt.id.smoothTransition le_rfl).toHAt
  exact fun x => (h.jac x).map_const (.apply ℝ ℝ 1)

/-- Small velocity pays for full motion cost and gives small displacement (even in jet norm). -/
private lemma estimates {F : RepresentativeSequence Motion} (m : Ev i, (F i).IsMove)
    (hv : ∀ z, GJetAt .all 2 1 (fun i => uncurry (F i).velocity) z E.h) :
    (Ev i, (F i).Bound (E.Q i)) ∧ ∀ z, GJetAt .all 2 1 (fun i => (F i).disp) z E.h := by
  obtain ⟨c, hc, h⟩ := realize_jetOn_all (S := fun _ => univ) (fun z _ => hv z)
  have cp := holds_of_all hc.pos
  simp only [Pi.one_apply, abs_one] at h
  let r := fun i => 1 / c i / 2
  let A := fun i => 3 * (c i * |E.h i|)
  have hs : Ev i, c i * |E.h i| < 1 / c i / 6 := by growth [hc.growth, cp, E.tiny]
  have jr : Ev i, ∀ k z,
      JetBoundAt k 2 (r i) (F i).disp z (A i) ∧ JetBoundAt k 2 (r i) (F i).symm.disp z (A i) := by
    internal i
    intro k z
    exact m.jetNorm_disp_small (by positivity) ((div_le_one cp).mpr (hc.one_le i))
      (fun _ _ => h _ _ trivial) hs z
  constructor
  · have hr : Ev i, 1 / E.Q i ≤ r i := by growth [hc.growth, cp, E.Q_one, E.Q_large]
    have ha : Ev i, A i ≤ E.Q i := by growth [hc.growth, E.tiny, E.Q_one, E.Q_large]
    filter_upwards [jr, hr, ha, E.Q_one] with i j h₁ h₂ q
    exact ⟨q, fun _ _ => ((j ..).1.shrink h₁).weaken h₂, fun _ _ => ((j ..).2.shrink h₁).weaken h₂⟩
  intro z
  refine GJetAt.of_jetNorm fun k _ =>
    ⟨r, A, by growth [hc.growth, cp], by growth [hc.growth], ?_⟩
  internal i [jr, cp]
  rw [abs_of_pos (by unfold r; positivity)]
  exact (jr ..).1

/-- Flow gives a variable translation: estimate first jets by the small-motion bound
(we only need O(h) Jacobian error); for values track the error and its small derivative. -/
private lemma flow_approx {F : RepresentativeSequence Motion} (m : Ev i, (F i).IsMove) (soft : Soft v)
    (vel : Ev i, ∀ t y, (F i).velocity t y = E.h i • deriv τ t • v i y)
    (j : ∀ z, GJetAt .all 2 1 (fun i => (F i).disp) z E.h) :
    Approx E (fun i => F i 1) (fun i p y => y + v i p) := by
  let f := fun i => F i 1
  have b x : GJetAt .all 2 1 (fun i y => f i y - y) x E.h :=
    (j _).comp ((HAt.const (fun _ => 1)).prodMk HAt.id)
  have act : High f := by
    intro x
    simpa only [add_sub_cancel] using
      HAt.id.add ((b x).toHAt.weaken (by growth [E.tiny] : E.h ≼ 1))
  refine ⟨act.mild, fun p => ?_, fun x => (b x).value, ?_⟩
  · apply High.mild
    exact fun _ => HAt.id.add (.const _)
  intro p x y η hη hx hxy
  constructor
  · let e := fun i t => F i t (x i) - E.h i • (y i + τ t • v i (p i))
    let d := fun i t => E.h i • deriv τ t • (v i (F i t (x i)) - v i (p i))
    have der : Ev i, ∀ t, HasDerivAt (e i) (d i t) t := by
      internal i [vel]
      intro t
      have ht : HasDerivAt τ (deriv τ t) t :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
      refine (((F i).hasDerivAt t (x i)).sub
        (((ht.smul_const (v i (p i))).const_add (y i)).const_smul (E.h i))).congr_deriv ?_
      rw [vel]; simp [d, smul_sub]
    have mv : (fun i => e i 1 - e i 0) ≼ E.h * (1 * η) *
      mag ((1 : RepresentativeSequence ℝ) - 0) := by
      refine Growth.sub_of_fderiv_bound (holds_of_all fun _ => convex_univ)
        (holds_of_all fun _ => trivial) (holds_of_all fun _ => trivial)
        (der.mono fun _ hi t _ => (hi t).differentiableAt) ?_
      intro t _
      have sm := (Growth.refl E.h).smul ((clock t).value.smul
        (soft.high.lip (via ((j (fun i => (t i, x i))).value.trans hη) hx)))
      refine sm.mono ?_
      internal i [der]
      rw [← norm_deriv_eq_norm_fderiv, (der _).deriv]
    have mv' := (mv.trans (by growth : _ ≼ E.h * η)).add hxy
    apply mv'.congr
    filter_upwards [m] with i mi
    simp [e, mi.start 0 le_rfl, -Pi.smul_apply]
  · have j := ((b x).toHAt.fderiv_all (holds_of_all fun _ => one_ne_zero)).value
    rw [div_one] at j
    apply (j.trans hη).congr
    filter_upwards [act.diff] with i hi
    apply (fderiv_fun_sub (hi _) differentiableAt_id).trans
    rw [fderiv_add_const, fderiv_id, fderiv_fun_id]

/-- Use a slowed and time-cut-off version of the flow for a cell translation. -/
public lemma CompactField.make (h : CompactField E v) (O : Frame) :
    Make E O 3 0 (fun i p y => y + v i p) := by
  apply Make.rotate (O := ident) (k := 1)
  have go : Ev i, ∃ F : Motion, F.IsMove ∧ F.SupportedIn (closedBall 0 (12 * E.r i)) ∧
      ∀ t y, F.velocity t y = E.h i • deriv τ t • v i y := by
    filter_upwards [h.soft.smooth, h.div, h.supp] with i sm dv sp
    obtain ⟨M, z, u, s⟩ := Motion.exists_velocity_supported (v := fun _ => v i)
      (sm.comp contDiff_snd) (fun _ => dv) (isCompact_closedBall 0 (12 * E.r i))
      (fun _ y hy => sp y (by simpa using hy))
    refine ⟨M.reparam (fun t => E.h i * τ t) (contDiff_const.mul Real.smoothTransition.contDiff),
      ⟨?_, ?_⟩, s.reparam _ _, ?_⟩
    · intro t ht
      simp [Real.smoothTransition.zero_of_nonpos ht, z]
    · intro t ht
      simp [Real.smoothTransition.one_of_one_le ht]
    · intro t y
      rw [Motion.velocity_reparam, deriv_const_mul_field, u, mul_smul]
  obtain ⟨F, g⟩ := holds_exists.mp go
  obtain ⟨m, t⟩ := holds_and.mp g
  obtain ⟨s, u⟩ := holds_and.mp t
  have hv z : GJetAt .all 2 1 (fun i => uncurry (F i).velocity) z E.h := by
    apply (((GJetAt.const (Growth.refl E.h)).smul
      (((clock _).comp HAt.id.fst).smul ((h.soft _).comp HAt.id.snd))).weaken (by growth)).congr
    internal i [u]
    exact Filter.Eventually.of_forall fun _ => u _ _
  obtain ⟨bound, j⟩ := estimates m hv
  refine make_zero_iff.mpr ⟨_, flow_approx m h.soft u j, ?_, ?_⟩
  · filter_upwards [m, s, bound, E.one_r] with i mi si bi hr
    exact Tiny.compact mi (si.mono (closedBall_subset_closedBall (by linarith))) bi
  rintro x ⟨δ, hδ, hx⟩
  internal i [s, hx]
  apply s
  simp; linarith

public lemma CompactField.neg (h : CompactField E v) :
    CompactField E (fun i p => -v i p) where
  soft x := (h.soft x).neg
  div := h.div.mono fun _ hi x => by simpa [coordDivergence, partialDeriv_neg] using hi x
  supp := h.supp.mono fun _ hi x hx => by simp [hi x hx]

/-! ## Prescribing one component

To make a spatially varying phase shift, we need a prescribed component
of velocity. A simple solenoidal extension works, at the cost of creating
a second copy (with opposite sign) elsewhere. The return copy won't
matter if we multiply by another factor with a disjoint return.
-/

section

omit [Scale]

def potential (a : Fin 3) (L : ℝ) (m : R3 → ℝ) (x : R3) :=
  ∫ t in L..(0 : ℝ), m (x + t • unitVec a)

/-- Hamiltonian field in the a/b axes. -/
def field (a b : Fin 3) (P : R3 → ℝ) (x : R3) : R3 :=
  partialDeriv a P x • unitVec b - partialDeriv b P x • unitVec a

lemma field_div (a b : Fin 3) {P : R3 → ℝ} (x : R3) (h : ContDiffAt ℝ 2 P x) :
    coordDivergence (field a b P) x = 0 := by
  have d (i) := (contDiffAt_partialDeriv h i (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold field
  simp_rw [coordDivergence, partialDeriv_sub _ ((d _).fun_smul (differentiableAt_const _))
    ((d _).fun_smul (differentiableAt_const _)),
    partialDeriv_smul _ (d _) (differentiableAt_const _)]
  simp [Finset.sum_sub_distrib, partialDeriv_comm a b h]

lemma field_component {a b : Fin 3} (hne : a ≠ b) (L : ℝ) {m : R3 → ℝ} (hm : Continuous m)
    (x : R3) (hd : DifferentiableAt ℝ (potential a L m) x) :
    field a b (potential a L m) x b = m x - m (x + L • unitVec a) := by
  simp [field, hne.symm, partialDeriv]
  apply (hd.hasFDerivAt.hasLineDerivAt _).unique
  let g (t : ℝ) := m (x + t • unitVec a)
  have line : (fun t : ℝ => potential a L m (x + t • unitVec a)) =
      (fun t => ∫ s in t + L..t, g s) := by
    funext t
    simpa only [g, potential, add_assoc, add_smul, add_zero] using
      intervalIntegral.integral_comp_add_left (a := L) (b := 0) g t
  rw [HasLineDerivAt, line]
  have gc : Continuous g := by fun_prop
  have p := ((hasDerivAt_id' (0 : ℝ)).add_const L).prodMk (hasDerivAt_id' 0)
  have d := intervalIntegral.integral_hasStrictFDerivAt (gc.intervalIntegrable (0 + L) 0)
    (gc.stronglyMeasurableAtFilter _ _) (gc.stronglyMeasurableAtFilter _ _)
    gc.continuousAt gc.continuousAt
  simpa [Function.comp_def, g] using
    d.hasFDerivAt.comp_hasDerivAt (f := fun t => (t + L, t)) 0 p

open scoped Topology in
lemma field_support (a b : Fin 3) {r L : ℝ} (hL : |L| ≤ 8 * r)
    {m : R3 → ℝ} (hm : ∀ p, 4 * r < ‖p‖ → m p = 0)
    (x : R3) (hx : 12 * r < ‖x‖) :
    field a b (potential a L m) x = 0 := by
  have eq : potential a L m =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    change 12 * r < ‖y‖ at hy
    have he : EqOn (fun t : ℝ => m (y + t • unitVec a)) (fun _ => 0) (uIcc L 0) := by
      intro t ht
      apply hm
      have h : ‖(t • unitVec a : R3)‖ ≤ |L| := by
        simpa [norm_smul] using abs_sub_right_of_mem_uIcc ht
      have hh := norm_sub_le (y + t • unitVec a) (t • unitVec a)
      rw [add_sub_cancel_right] at hh
      linarith
    simp [potential, intervalIntegral.integral_congr he]
  simp [field, partialDeriv_eq_of_eventuallyEq eq]

end

/-- Prescribe a component m and its return −m at an offset −L. -/
public lemma prescribe {a b : Fin 3} (hne : a ≠ b) {L : RepresentativeSequence ℝ}
    (hL : Ev i, |L i| ≤ 8 * E.r i) {m : RepresentativeSequence (R3 → ℝ)} (hm : Soft m)
    (hz : Ev i, ∀ p, 4 * E.r i < ‖p‖ → m i p = 0) :
    ∃ v, CompactField E v ∧ Ev i, ∀ p,
      v i p b = m i p - m i (p + L i • unitVec a) := by
  let P := fun i => potential a (L i) (m i)
  have hP : Soft P := by
    intro x
    refine (GJetAt.intervalIntegral_joint
      (g := fun i t y => m i (y + t • unitVec a)) (b := 0) (A := 1) ?_).weaken ?_
    · intro t _
      exact (hm _).comp (HAt.id.snd.add
        (HAt.id.fst.map_const (.toSpanSingleton ℝ (unitVec a))))
    · growth [hL, E.r_small]
  refine ⟨fun i => field a b (P i), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    have h (j l : Fin 3) :
        GJetAt .all 2 1 (fun i y => partialDeriv j (P i) y • (unitVec l : R3)) x 1 :=
      ((hP.high.jac x).map_const (.apply ℝ ℝ (unitVec j))).map_const
        (.toSpanSingleton ℝ (unitVec l))
    exact (h a b).sub (h b a)
  · exact hP.smooth.mono fun _ hi x => field_div a b x (hi.of_le (by decide)).contDiffAt
  · internal i [hL, hz]
    exact field_support a b hL hz
  · filter_upwards [hm.smooth, hP.high.diff] with i sm d p
    exact field_component hne _ sm.continuous _ (d _)

end

end VorticityPreparation.LocalizedVorticity.Osc

end OAI.MathematicalPhysics.NavierStokes
