module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIOverlay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Basics

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Probe packets with compact mixed corrector

Cf. ADS probe. To control odd fluence in the reference formation
argument we use wave packets on the conformal slab. Apart from linear
quasimodes of the two parities, we need the mixed second-order response.
Here it is crucial that a small angular width and moments of the probe
allow localization even of the *mean* cross response.

The packet contract is after calibration of the small scales and the
test palette. It supplies:

* Linear quasimodes and a mixed corrector with packet support, for the
  unsplit operator. Parameter dependence to allow later dialing.
* Carrier representation: linear waves have sine and cosine envelopes.
  In the connection and scale tractor slots the envelopes are small.
* A prescribed signal in a quadratic readout of the envelopes' rescaled
  curvature slot on scri.

Frequency here, while higher than the inverse angular width, is
"low" compared with harder waves in this construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set CEFE Ultra Years Wave.WStable
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Probe

/-! ## Operators

Simple operators splitting out the quadratic part of the mismatch.
-/

section Operators
open SmoothBranching.Extensions
open scoped PolyFamily VRing

/-- Scalar included; can regard it as degree 0. -/
abbrev Errors := ℝ × Res

/-- Exterior derivative part of mismatch. -/
def slope : Frm Raw →L[ℝ] Errors :=
  (IsLinearMap.mk' (fun (p : Frm Raw) => show Errors from
    (0, fun i => (p i).I, d₁ (fun i => (p i).A), d₂ (fun i => (p i).r), 0))
    (by poly_fam)).toContinuousLinearMap

def half (x y : Raw) : Errors := (
  x.I.dot y.I,
  tAct x.A y.I,
  two (fun i j => (x.A i).br (y.A j)) - map₂ (insertJ x.I) y.r,
  opWedge x.A y.r,
  hWedge (legs x.A) y.r
)

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (f : E → F → G)
    (h : ∀ y, IsLinearMap ℝ (fun x => f x y)) (k : ∀ x, IsLinearMap ℝ (f x)) :
    E →L[ℝ] F →L[ℝ] G :=
  (IsLinearMap.mk'
    (fun x => (IsLinearMap.mk' (f x) (k x)).toContinuousLinearMap)
    ⟨fun _ _ => ContinuousLinearMap.ext fun y => (h y).map_add ..,
     fun _ _ => ContinuousLinearMap.ext fun y => (h y).map_smul ..⟩).toContinuousLinearMap

/-- Second variation of mismatch. -/
def duet : Raw →L[ℝ] Raw →L[ℝ] Errors :=
  let b := bi half (fun _ => by poly_fam) (fun _ => by poly_fam)
  b + b.flip

lemma duet_apply (u v : Raw) : duet u v = half u v + half v u := rfl

lemma duet_symm (u v : Raw) : duet u v = duet v u := by
  rw [duet_apply, duet_apply, add_comm]

/-- Differential of mismatch at w, as an operator on variations. -/
def ripple (w y : V 4 → Raw) (x : V 4) : Errors :=
  slope (parts y x) + duet (w x) (y x)

variable {x : V 4} {w y z : V 4 → Raw}

lemma parts_add {u v : V 4 → E} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    parts (u + v) x = parts u x + parts v x :=
  funext fun _ => pd_fun_add hu hv

lemma parts_smul (c : ℝ) (u : V 4 → E) :
    parts (c • u) x = c • parts u x :=
  funext fun _ => pd_const_smul _

lemma parts_zero : parts (0 : V 4 → E) x = 0 := by
  simpa only [zero_smul] using parts_smul (x := x) 0 (0 : V 4 → E)

lemma parts_congr {u v : V 4 → E} (h : u =ᶠ[𝓝 x] v) :
    parts u x = parts v x :=
  funext fun _ => h.pd_eq

lemma ripple_congr {v : V 4 → Raw} (h : w x = v x) (k : y =ᶠ[𝓝 x] z) :
    ripple w y x = ripple v z x := by
  rw [ripple, ripple, h, k.eq_of_nhds, parts_congr k]

lemma ripple_add (hy : DifferentiableAt ℝ y x) (hz : DifferentiableAt ℝ z x) :
    ripple w (y + z) x = ripple w y x + ripple w z x := by
  simp only [ripple, parts_add hy hz, Pi.add_apply, map_add]
  exact add_add_add_comm ..

lemma ripple_smul (c : ℝ) :
    ripple w (c • y) x = c • ripple w y x := by
  simp only [ripple, parts_smul, Pi.smul_apply, map_smul, smul_add]

lemma ripple_zero : ripple w 0 x = 0 := by
  simp only [ripple, parts_zero, Pi.zero_apply, map_zero, add_zero]

lemma half_diag (x : Raw) : (2 : ℝ)⁻¹ • duet x x = half x x := by
  rw [duet_apply, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

lemma mismatch_zero_κ (hw : DifferentiableAt ℝ w x) :
    mismatch 0 w x =
      slope (parts w x) + (2 : ℝ)⁻¹ • duet (w x) (w x) := by
  have i : parts (fun t => (w t).I) x = fun i => (parts w x i).I :=
    funext fun _ => pd_fst hw
  have a : parts (fun t => (w t).A) x = fun i => (parts w x i).A :=
    funext fun _ => (pd_fst hw.snd).trans (congrArg Prod.fst (pd_snd hw))
  have r : parts (fun t => (w t).r) x = fun i => (parts w x i).r :=
    funext fun _ => (pd_snd hw.snd).trans (congrArg Prod.snd (pd_snd hw))
  rw [mismatch, sub_zero, unsplitAt, i, a, r, half_diag]
  refine Prod.ext (zero_add _).symm <| Prod.ext rfl <| Prod.ext (add_sub_assoc ..) <|
    Prod.ext ?_ ?_
  · have h : gSource (w x).I 0 = 0 := by vring
    change resG _ _ _ _ 0 = _
    rw [resG, h, add_zero]
    rfl
  · have h : hTarget (w x).I.Ω 0 = 0 := by vring
    change resH _ _ _ 0 = (0 : Tri HP) + hWedge _ _
    rw [resH, h, sub_zero, zero_add]

private lemma expand (a b c d e : E) :
    (a + b) + (2 : ℝ)⁻¹ • ((c + d) + (d + e)) =
    (a + (2 : ℝ)⁻¹ • c) + (b + d) + (2 : ℝ)⁻¹ • e := by
  rw [← add_assoc (c + d), add_assoc c, ← two_smul ℝ d,
    smul_add, smul_add _ c, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (add_assoc _ _ _).symm.trans (congrArg (· + _) (add_add_add_comm ..))

lemma mismatch_add (hw : DifferentiableAt ℝ w x) (hy : DifferentiableAt ℝ y x) :
    mismatch 0 (w + y) x =
      mismatch 0 w x + ripple w y x + (2 : ℝ)⁻¹ • duet (y x) (y x) := by
  simp only [mismatch_zero_κ (hw.add hy), mismatch_zero_κ hw, parts_add hw hy,
    ripple, Pi.add_apply, map_add, add_apply]
  rw [duet_symm (y x) (w x)]
  exact expand ..

private lemma isolate (a b c : E) :
    (2 : ℝ)⁻¹ • ((a + b + c) - (a + (-1 : ℝ) • b + c)) = b := by
  rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, neg_one_smul, sub_neg_eq_add,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

lemma ripple_of_mismatch (hw : DifferentiableAt ℝ w x) (hy : DifferentiableAt ℝ y x) :
    ripple w y x =
      (2 : ℝ)⁻¹ • (mismatch 0 (w + y) x - mismatch 0 (w + (-1 : ℝ) • y) x) := by
  rw [mismatch_add hw hy, mismatch_add hw (hy.const_smul (-1)), ripple_smul,
    Pi.smul_apply, map_smul, map_smul, smul_apply, smul_smul (-1),
    neg_mul_neg, mul_one, one_smul, isolate]

variable [InitialAPI]

def mirror : Errors →L[ℝ] Errors :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    (IsLinearMap.mk' parityRes linear_parityRes).toContinuousLinearMap

lemma mismatch_twist (hw : DifferentiableAt ℝ w (turn x)) :
    mismatch 0 (twist w) x = mirror (mismatch 0 w (turn x)) := by
  refine Prod.ext ?_ ?_
  · change (twist w x).I.dot _ - 0 = (w (turn x)).I.dot _ - 0
    rw [twist, parityRaw_I, gaugeI_dot _ parityGauge]
  · have h := unsplit_parity hw 0
    rwa [parityY_zero] at h

lemma diff_twist (hw : DifferentiableAt ℝ w (turn x)) :
    DifferentiableAt ℝ (twist w) x :=
  ((cd_parity.differentiable (by decide)) _).comp x (hw.comp x (cd_turn.differentiable (by decide) x))

lemma twist_add : twist (w + y) = twist w + twist y :=
  funext fun _ => linear_parityRaw.map_add ..

lemma twist_smul (c : ℝ) : twist (c • y) = c • twist y :=
  funext fun _ => linear_parityRaw.map_smul ..

lemma ripple_twist (hw : DifferentiableAt ℝ w (turn x)) (hy : DifferentiableAt ℝ y (turn x)) :
    ripple (twist w) (twist y) x = mirror (ripple w y (turn x)) := by
  rw [ripple_of_mismatch hw hy, ripple_of_mismatch (diff_twist hw) (diff_twist hy),
      ← twist_add, ← twist_smul, ← twist_add, map_smul, map_sub,
      mismatch_twist (hw.add hy), mismatch_twist (hw.add (hy.const_smul _))]

end Operators

/-! ## Packet contract -/

abbrev Param [Dial] := {p : Dial.V // ‖p‖ ≤ 1}

lemma compact_param [Dial] : CompactSpace Param :=
  isCompact_iff_compactSpace.mp (by
    simpa only [Metric.closedBall, dist_zero_right] using! isCompact_closedBall (0 : Dial.V) 1)

lemma nonempty_param [Dial] : Nonempty Param :=
  ⟨⟨0, by simp⟩⟩

abbrev Family [Dial] := Param → V 4 → Raw

/-- The family indexed by `false` is even, that by `true` odd. -/
structure Packet [Dial] where
  cosine : Bool → Family
  sine : Bool → Family
  mixed : Family

def Packet.wave [Dial] (w : Packet) (D : Deck) (l : ℝ) (o : Bool) : Family :=
  fun p x => Real.cos (D.ret x / l) • w.cosine o p x +
    Real.sin (D.ret x / l) • w.sine o p x

def Packet.residual [Dial] (w : Packet) (D : Deck) (b : Pattern) (l : ℝ)
    (p : Param) (x : V 4) : Errors :=
  ripple b.W (w.mixed p) x +
    duet (w.wave D l false p x) (w.wave D l true p x)

def gate (D : Deck) (U : ℝ) (x : V 4) : Prop :=
  D.phase x ∈ Icc (label (5.3 * U)) (label (5.7 * U)) ∧ |dir (sp x) 2| ≤ 0.3

def window (U : ℝ) := Icc (4.85 * U) (5.8 * U)

def angular (θ : V 3) (i : Fin 3) : V 3 := Pi.single i 1 - θ i • θ

/-- Read off rescaled curvature in two angular slots on scri.
Use θ of unit length. -/
def band (D : Deck) (b : Pattern) (u : ℝ) (θ : V 3) (y : V 4 → Raw) : Mat 3 3 :=
  let z := tx u θ
  let x := D.dock z
  let U := pd 0 D.dock z
  let T := fun i => fderiv ℝ D.dock z (tx 0 (angular θ i))
  Matrix.of fun i j =>
    let r := ∑ k, ∑ m, (U k * T i m) • (y x).r.get k m
    mdot (r.act (b.W x).I.n) ((b.W x).cof *ᵥ T j)

def intensity (A : Mat 3 3) : ℝ := ∑ i, ∑ j, (A i j) ^ 2

def Packet.signal [Dial] (w : Packet) (D : Deck) (b : Pattern) (p : Param) (u : ℝ) (θ : V 3) : ℝ :=
  intensity (band D b u θ (w.cosine false p + w.cosine true p)) +
  intensity (band D b u θ (w.sine false p + w.sine true p))

/-- Localized families. -/
structure Narrow [Dial] (D : Deck) (U : ℝ) (y : Family) : Prop where
  runs : Runs y slab
  support : ∀ᶠ x in 𝓝ˢ slab, ¬gate D U x → ∀ p, y p x = 0

structure Packet.Prepared [Dial] (D : Deck) (U l : ℝ) (w : Packet) : Prop where
  cosine (o : Bool) : Narrow D U (w.cosine o)
  sine (o : Bool) : Narrow D U (w.sine o)
  mixed : Narrow D U w.mixed
  wave (o : Bool) : Narrow D U (w.wave D l o)
  even : ∀ᶠ x in 𝓝ˢ slab, ∀ p, twist (w.wave D l false p) x = w.wave D l false p x
  odd : ∀ᶠ x in 𝓝ˢ slab, ∀ p, twist (w.wave D l true p) x = -w.wave D l true p x

/-- Carrier envelopes; only subpower cost. -/
structure Cover [Dial] (l : Hy ℝ) (y : Hy Family) : Prop where
  all (p : Hy Param) (x : Hy (V 4)) : Ev (x ∈ slab) →
    AllJetAt (.subpow 0 l⁻¹) 1 (y p) x
  small (p : Hy Param) (x : Hy (V 4)) : Ev (x ∈ slab) →
    AllJetAt .base (√l) (fun t => ((y p t).I, (y p t).A)) x

/-- Hypotheses for grading a packet. `a` is an available amplitude
scale (not included in these waves). `A` is a fixed real intensity
profile. -/
structure Packet.Good [Request] [Design] [Scene] [Dial] [Paint]
    (D : Deck) (b : Pattern) (l a : Hy ℝ) (A : ℝ → ℝ) (w : Hy Packet) : Prop where
  pos : Ev (0 < l ∧ 0 < a)
  short : l ≺[Budget.poly 0 d⁻¹] 1
  weak : a ≺[Budget.poly 0 l⁻¹] 1
  strength : 1 ≲[Budget.subpow 0 h⁻¹] a
  cont : Continuous A
  integral_pos : 0 < ∫ u in 4.85 * b.U..5.8 * b.U, A u
  prepared : Ev (Packet.Prepared D b.U l w)
  cosine (o : Bool) : Cover l (w.cosine o)
  sine (o : Bool) : Cover l (w.sine o)
  mixed (p : Hy Param) (x : Hy (V 4)) : Ev (x ∈ slab) →
    AllJetAt (.poly 0 l⁻¹) 1 (w.mixed p) x
  wave (o : Bool) (p : Hy Param) (x : Hy (V 4)) : Ev (x ∈ slab) →
    AllJetAt (.poly 0 l⁻¹) 1 (w.wave D l o p) x
  linear (o : Bool) (p : Hy Param) (x : Hy (V 4)) : Ev (x ∈ slab) →
    AllJetAt .base (a ^ 10) (ripple b.W (w.wave D l o p)) x
  residual (p : Hy Param) (x : Hy (V 4)) : Ev (x ∈ slab) →
    AllJetAt .base (a ^ 10) (w.residual D b l p) x
  signal (p : Hy Param) (θ : Hy (V 3)) (u : Hy ℝ) :
    Ev (rad θ = 1 ∧ u ∈ window b.U) →
    w.signal D b p u θ - w.signal D b p u (-θ) -
      A u * Palette.mix palette p.val (θ 2 / belt) ≲ √l

end Probe

class ProbeAPI [Request] [Design] [Scene] [Dial] [Paint] : Prop where
  launch {D : Deck} {b : Pattern} :
    D.Good → Pattern.Basic D b → Wake b.U b.rect →
      ∃ (l a : Hy ℝ) (A : ℝ → ℝ) (w : Hy Probe.Packet), Probe.Packet.Good D b l a A w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
