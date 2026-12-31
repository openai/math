module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Inlet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Bend
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Tip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.CalcXTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Channels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondELinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondKernelConstraint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StripMix
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# Echo tools (V H4.1 and J6)

We apply the full wave, gauge and Einstein operators to metric variations
with a prescribed affine defect per echo. Continued unstable homogeneous
solutions have zero output; this allows working with *pure* echoes for
the residuals in the punctured wedge. Keep FIR terms of both wave and gauge:
they sample the variation throughout every echo, but are internal and
quiet in a neighborhood of the axis.

Main constructions:
* `Pan`, and the `spray`, `smoke`, `salt`, `veil` operators. Theorems in `Pan`
  apply to these outputs given an affine echo; theorems in `Deckside` are
  pointwise operator formulas and regularity, including the C-wave identity
  near the ray (`smoke_wave`), and preparations (`veil_back`) for cutting
  stress and gauge terms into compact-time pulses.
* `Under` is an agreement relation below the lower reach barrier near the
  axis; this uses an open region so that differential operators act directly.
  `Berth` is a regular representative there.
* `Reel` periodizes a field under a given twist. This supplies
  representatives obeying the echo themselves (`Echo.berth`), and also —
  with affine twist on the unstable space — the blending coefficients for
  our initial lift of the prescribed echo defect (`tariff`).

Internal to PBH.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped ContDiff
open Filter Topology

open Aug ER Kernel Wedge
open Set

variable {c : Source.Config}

/-! ## Operators on affine echoes -/

section
variable (s : Station c)
local notation "𝕡" => s.orbit
local notation "g₀" => s.orbit.g
local notation "tub" => Cyl.tube 1
local notation "l₀" => Cyl.ell Cyl.Side.inner

/-- An augmented affine echo. We arrange the twist globally on the laboratory
tube; off-axis smoothness asserted only on this wedge. -/
structure Pan (D : Drum) (z : ℂ) (b : Bool → s.U) (x : Bool → Run c ℝ) : Prop where
  slots (i) : ContDiff ℝ ∞ (x i).slots
  reg (i) : COn c.W (x i).g tub
  clear (i) : Polite D ((x i).g ∘ (𝕡).phi)
  turn (i) : (𝕡).Same univ ((x i).shift s.L) (spin z x i + (𝕡).continued (b i))

/-- Laboratory wave residual. -/
def spray (x : Run c ℝ) : TenF := (𝕡).law.linF g₀ x.g

/-- Laboratory gauge violation. -/
def smoke (x : Run c ℝ) : VecF := (𝕡).law.linC g₀ x.g

/-- Laboratory physical stress. -/
def salt (x : Run c ℝ) : TenF := linEinPhys l₀ g₀ x.g

/-- Stress from gauge. -/
def veil (a : VecF) : TenF := (𝕡).law.B g₀ a

variable {s}
variable {x : X 4} {D : Drum} {n : ℕ∞} {z : ℂ}

section Circuit

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [AddCommGroup B] [Module ℝ B]

/-- Linear echo calculation common to several stress/gauge terms. -/
structure Circuit (L : ℝ) (n : ℕ∞) (op : (X 4 → A) → X 4 → B) : Prop where
  move (f) : shift L (op f) = op (shift L f)
  internal_eq {f g} : EqOn f g (interior tub) → EqOn (op f) (op g) (interior tub)
  add {f g} {x : X 4} (hf : COn n f tub) (hg : COn n g tub) (hx : x ∈ tub) :
    op (f + g) x = op f x + op g x
  scale (r : ℝ) (f) (x : X 4) : op (r • f) x = r • op f x

variable {L : ℝ} {op : (X 4 → A) → X 4 → B}

theorem Circuit.zero (h : Circuit L n op) : op 0 = 0 := by
  funext y; simpa using h.scale 0 0 y

lemma cOn_spin {v : Bool → X 4 → A} {S : Set (X 4)}
    (hv : ∀ i, COn n (v i) S) (z) (i) : COn n (spin z v i) S :=
  fun x hx => ((hv false x hx).const_smul _).add ((hv true x hx).const_smul _)

theorem Circuit.spin_map (h : Circuit L n op) {v : Bool → X 4 → A}
    (hv : ∀ i, COn n (v i) tub) (hx : x ∈ tub) (z) (i) :
    op (spin z v i) x = spin z (fun i => op (v i)) i x := by
  unfold spin
  rw [h.add ?_ ?_ hx, h.scale, h.scale]
  · rfl
  all_goals exact fun y hy => (hv _ y hy).const_smul _

end Circuit

namespace Deckside
open scoped Source.Config

local notation "𝕕" => s.deckPlay D

variable (h : s.Deck D)

/-! ### Deck geometry -/

lemma tub_shift (hx : x ∈ tub) (r : ℝ) : x + X.cons r 0 ∈ tub := by
  simpa [Cyl.tube_mem, Cyl.rad] using hx

lemma tub_shift_in (hx : x ∈ interior tub) (r : ℝ) : x + X.cons r 0 ∈ interior tub := by
  simpa [Cyl.tube_interior, Cyl.rad] using hx

lemma warp_phi (hs : s.Good) (x) :
    (𝕡).phi (x + X.cons s.L 0) = (𝕡).phi x + X.cons s.L 0 :=
  hs.solves.charts.phi_shift_one x

lemma warp_psi (hs : s.Good) (x) :
    (𝕡).psi (x + X.cons s.L 0) = (𝕡).psi x + X.cons s.L 0 :=
  hs.solves.charts.psi_shift_one x

section
include h

lemma landing (hx : x ∈ D.wedge) : (𝕡).phi x ∈ interior tub := by
  have hy := (h.good.solves.charts.phi_tube (R := 0.4) (by norm_num)).mpr
    (h.sound.bounded hx.1)
  rw [Cyl.tube_interior]
  exact (Cyl.tube_mem.mp hy).trans_lt (by norm_num)

lemma landing_lab {I : Set ℝ} (hx : x ∈ (𝕕).lab I) : x ∈ interior tub := by
  obtain ⟨⟨y, hy, rfl⟩, _⟩ := (Play.Charts.lab I).mp hx
  exact landing h hy

lemma landing_in (hx : x ∈ (𝕕).inside) : x ∈ interior tub :=
  landing_lab h (interior_subset hx.1)

private lemma landing_window : repeatSet s.L (𝕕).inside ⊆ interior tub := by
  rintro _ ⟨n, x, hx, rfl⟩
  exact tub_shift_in (landing_in h hx) _

lemma ray_eq (t : ℝ) : (𝕡).phi (D.axis t) = (𝕡).ray t := by
  unfold Drum.axis; rw [h.sound.center]; rfl

lemma axis_interior (t : ℝ) : (𝕡).ray t ∈ interior tub := by
  rw [← ray_eq h]
  exact landing h (h.sound.axis_mem_wedge t)

variable [c.Ready]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : X 4 → A}

lemma aboard (hf : CAt n f ((𝕡).phi x)) : CAt n (f ∘ (𝕡).phi) x :=
  hf.comp _ ((h.phi _ trivial).lower le_top)

lemma ashore (hf : CAt n (f ∘ (𝕡).phi) x) : CAt n f ((𝕡).phi x) := by
  have ch := h.good.solves.charts
  have hk : CAt n (f ∘ (𝕡).phi) ((𝕡).psi ((𝕡).phi x)) := by rwa [ch.psi_phi]
  have hh := hk.comp _ ((h.psi _ trivial).lower le_top)
  exact hh.congr_of_eventuallyEq (Eventually.of_forall fun y => (congrArg f (ch.phi_psi y)).symm)

lemma clear_g (hx : x ∈ D.wedge ∩ D.punct) : CAt ⊤ g₀ ((𝕡).phi x) :=
  interior_subset (h.lab ⟨_, hx, rfl⟩)

private lemma seamed : ∃ d, (𝕡).par.Seamed ⊤ (𝕕).inside d 0 s.L := by
  obtain ⟨_, _, hs⟩ := h.host.settings.seamed h.host.stage
  exact ⟨_, hs⟩

end

/-! ### Circuit properties -/

section
open scoped ER.PolyRel.Tactic

private lemma match_int {A : Type} {f g : X 4 → A} (he : EqOn f g (interior tub)) :
    Match (interior tub) 0 f g :=
  Match.at0_iff.mpr fun _ hx => eventually_of_mem (isOpen_interior.mem_nhds hx) fun _ hy => he hy

private lemma match_g (hs : s.Good) : Match univ s.L g₀ g₀ :=
  Match.of_eq (funext hs.solves.periodic.g)

lemma salt_wire (hs : s.Good) : Circuit s.L 2 (linEinPhys l₀ g₀) where
  move f := by
    have hi : (𝕡).par.Inner 0 s.L (s.H .inner) := hs.bg.setup.inner
    have he : Match univ s.L (grad4 l₀) (grad4 l₀) := by
      rw [← hs.bg.setup.ell .inner]
      exact .of_eq hi.periodic.grad
    have hl : FrozenLink univ s.L (Frozen.ofScale l₀) (Frozen.ofScale l₀) :=
      ⟨he.map (fun t => Raw.aux t 0 0 0), Match.zero, Match.zero⟩
    have hz : FrozenLink univ s.L 0 0 := ⟨Match.zero, Match.zero, Match.zero⟩
    exact (hl.varEin (match_g hs) hz (.shifted f)).shift_eq
  internal_eq he := ((FrozenLink.refl _).varEin (.refl _) (.refl _) (match_int he)).eqOn
  add hf hg hx := by
    unfold linEinPhys Frozen.linEin Frozen.varEin
    rw [Frozen.input_add _ (hf _ hx) (hg _ hx), (Inp.linEin_linear ..).map_add]
  scale r f y := by
    unfold linEinPhys Frozen.linEin Frozen.varEin
    rw [Frozen.input_smul, Pi.smul_apply, (Inp.linEin_linear ..).map_smul]

lemma rawB_lin (g u : Ten ℝ) (a : Aux ℝ) :
    IsLinearMap ℝ (fun v : X 4 × Mat 4 => Raw.B g u a v.1 v.2) := by
  polylinear

include h

variable [c.Ready]

private lemma link : LawLink (interior tub) 0 (𝕡).law (𝕡).law := by
  obtain ⟨_, hs⟩ := seamed h
  exact hs.localize fun _ _ _ hy => landing_window h hy.1

private lemma linkL : LawLink univ s.L (𝕡).law (𝕡).law :=
  h.host.settings.periodic.rep_link 0 h.good.pos

lemma veil_wire : Circuit s.L 1 (veil s) where
  move f := ((linkL h).B (match_g h.good) (.shifted f)).shift_eq
  internal_eq he := ((link h).B (.refl _) (match_int he)).eqOn
  add {f g y} hf hg hx := by
    have hp : COn 1 (f+g) tub := fun _ hx => (hf _ hx).add (hg _ hx)
    have e := h.good.bg.desk.B_sub hp hg hx
    rw [add_sub_cancel_right] at e
    exact (eq_sub_iff_add_eq.mp e).symm
  scale r f y := by
    have h1 : (𝕡).law.ic (r • f) = r • (𝕡).law.ic f := responseRep_smul ..
    simp only [veil, Law.B, h1, Pi.add_apply, smul_add]
    congr 1
    unfold Frozen.B
    rw [grad4_smul]
    exact (rawB_lin ..).map_smul r (f y, grad4 f y)

lemma smoke_wire : Circuit s.L 2 ((𝕡).law.linC g₀) where
  move f := ((linkL h).linC (match_g h.good) (.shifted f)).shift_eq
  internal_eq he := ((link h).linC (.refl _) (match_int he)).eqOn
  add hf hg hx := h.good.bg.desk.linC_add (hf.lower (by decide)) (hg.lower (by decide)) hx
  scale r f y := Studio.linC_smul _ _ _ _ r f y

end

/-! ### Cutting gauge terms -/

section Shuttle

lemma move_back {A B : Type} {L : ℝ} (op : (X 4 → A) → X 4 → B)
    (h : ∀ f, shift L (op f) = op (shift L f)) (f) :
    op (shift (-L) f) = shift (-L) (op f) := by
  simpa only [shift_shift, add_neg_cancel, neg_add_cancel, shift_zero] using
    congrArg (shift (-L)) (h (shift (-L) f))

variable {a b : VecF}

private lemma veil_here (s : Station c) (he : a =ᶠ[𝓝 x] b)
    (hc : s.orbit.law.ic a x = s.orbit.law.ic b x) :
    veil s a x = veil s b x := by
  have hm : Match {x} 0 a b := Match.at0_iff.mpr (by simpa using he)
  simp only [veil, Law.B, Pi.add_apply, hc]
  congr 1
  exact ((FrozenLink.refl _).B (.refl _) hm).eqOn rfl

/-- The cells touched by the interior of the two-cell span are contained
in that span. -/
private lemma same_cell {L t u : ℝ} (hl : 0 < L) {n : ℤ}
    (ht : t - n*L ∈ Ico 0 L) (hu : u ∈ Ioo 0 L)
    (hm : u + n*L ∈ Icc (-L) L) : t ∈ Icc (-L) L := by
  have h1 : -2 < (n : ℝ) := (mul_lt_mul_iff_left₀ hl).mp (by linarith [hm.1, hu.2])
  have h2 : (n : ℝ) < 1 := (mul_lt_mul_iff_left₀ hl).mp (by linarith [hm.2, hu.1])
  norm_cast at h1 h2
  rcases show n = -1 ∨ n = 0 by omega with rfl | rfl <;>
    push_cast at ht <;> constructor <;> linarith only [hl, ht.1, ht.2]

variable [c.Ready]
include h

lemma veil_here_block (he : a =ᶠ[𝓝 x] b) (hi : EqOn a b (s.deckPlay D).inside)
    (ht : x 0 ∈ Icc 0 s.L) : veil s a x = veil s b x := by
  rw [← zero_add s.L] at ht
  obtain ⟨_, hs⟩ := seamed h
  refine veil_here s he ((hs.constraint.base a ht).eq_of_nhds.trans ?_)
  rw [hs.constraint.toChannelsOn.congr hi]
  exact (hs.constraint.base b ht).eq_of_nhds.symm

/-- A two-cell assembly: the gauge stress in this block can be computed
from two shifted pieces, each of them subject to the *full* FIR. -/
lemma veil_back {b : Bool → VecF} (hb : ∀ j, ContDiff ℝ ∞ (b j)) (i)
    (hx : x ∈ tub) (ht : x 0 ∈ Icc 0 s.L)
    (he : a =ᶠ[𝓝 x] (b i + spin z (fun j => shift (-s.L) (b j)) i))
    (hi : EqOn a (b i + spin z (fun j => shift (-s.L) (b j)) i) (s.deckPlay D).inside) :
    veil s a x = veil s (b i) x + spin z (fun j => shift (-s.L) (veil s (b j))) i x := by
  have h0 : COn 1 (b i) tub := fun y _ => CAt.lower (hb i).contDiffAt le_top
  have h1 (j) : COn 1 (shift (-s.L) (b j)) tub := by
    have hc : ContDiff ℝ ∞ (shift (-s.L) (b j)) :=
      (hb j).comp (contDiff_id.add contDiff_const)
    exact fun y _ => CAt.lower hc.contDiffAt le_top
  have W := veil_wire h
  rw [veil_here_block h he hi ht, W.add h0 (cOn_spin h1 z i) hx, W.spin_map h1 hx]
  simp_rw [move_back _ W.move]

lemma veil_zero : veil s 0 = 0 := (veil_wire h).zero

/-- Cutting the gauge on two blocks also cuts its response there, because the
FIR works blockwise. -/
lemma veil_during (ha : ∀ y : X 4, y 0 ∉ Icc (-s.L) s.L → a y = 0)
    (hx : x 0 ∉ Icc (-s.L) s.L) :
    veil s a x = 0 := by
  refine (veil_here s (b := 0) ?_ ?_).trans (congrFun (veil_zero h) x)
  · exact eventually_of_mem
      (continuous_apply 0 |>.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hx))
      fun y hy => ha y hy
  let L := s.L
  let t := shiftBlock 0 L x
  have hL : 0 < L := h.good.pos
  have ht : x 0 - t ∈ Ico 0 L := by simpa only [zero_add] using shiftBlock_back 0 x hL
  obtain ⟨_, hs⟩ := seamed h
  have he : EqOn (shift t a) (shift t 0) (s.deckPlay D).inside := by
    intro y hy
    apply ha
    have hm : y 0 ∈ Ioo 0 L := by simpa only [zero_add] using hs.window y hy
    change y 0 + t ∉ Icc (-L) L
    exact fun hz => hx (same_cell hL ht hm hz)
  exact congrFun (hs.constraint.toChannelsOn.congr he) _

lemma veil_support (ha : tsupport a ⊆ (s.deckPlay D).domain) :
    tsupport (veil s a) ⊆ (s.deckPlay D).domain := by
  have hh := h.host
  have cc := hh.solves.charts
  apply closure_minimal _ (cc.domain_closed hh.stage)
  intro x hx
  by_contra hd
  obtain ⟨_, hs⟩ := seamed h
  have hm := hs.channels.mist_repeated (x := x) (t := 0) (L := s.L)
    hh.settings.noScale (by
      intro n hy
      have hz := ((Play.Charts.lab _).mp (interior_subset hy.1)).1
      exact hd ((cc.domain_shift hh.stage n).mp hz))
  have hv : veil s a x = veil s 0 x :=
    veil_here s (notMem_tsupport_iff_eventuallyEq.mp fun h => hd (ha h))
      ((hm.ic a).trans (hm.ic _).symm)
  exact hx (hv.trans (congrFun (veil_zero h) x))

end Shuttle

/-! ### Pointwise operator formulas and regularity -/

lemma accel_here {g : Ten ℝ} (ht : Temporal (unpack g)) (f : Ten ℝ) :
    CAt ⊤ (Function.uncurry accel) (g, f) :=
  accel_cAt ht.lorentz.det (by simpa [normalizer] using normalizer_ne ht) f

lemma sizeW (c : Source.Config) [c.Ready] : (3 : ℕ∞) ≤ c.W := by budget c []

local notation "β₀" => s.orbit.par.base

lemma veil_mist (hm : (𝕡).law.Mist x) (a : VecF) :
    veil s a x = (β₀).B g₀ a x := by
  unfold veil Law.B
  rw [Pi.add_apply, hm.ic, add_zero]
  unfold Frozen.B
  rw [hm.pre_a]; rfl

lemma spray_mist (hm : (𝕡).law.Mist x) (u) :
    spray s u x = (β₀).linF g₀ u.g x := hm.linF _ _

lemma smoke_mist (hm : (𝕡).law.Mist x) (u) :
    smoke s u x = (β₀).linC g₀ u.g x := hm.linC _ _

lemma frozen_a (hs : s.Good) : COn ⊤ (𝕡).frozen.a tub :=
  hs.bg.setup.inner.freeze_a hs.pos (hs.smooth _) _

variable [c.Ready]

lemma lab_reg (hs : s.Good) : COn ((c.W : ℕ∞)+1) g₀ tub :=
  hs.inner.lower (by budget c [])

lemma lab_reg3 (hs : s.Good) : COn 3 g₀ tub :=
  (lab_reg hs).lower ((sizeW _).trans le_self_add)

lemma base_a (hs : s.Good) : COn ⊤ (β₀).a tub :=
  hs.host.settings.base.cOn_a

lemma base_data (hs : s.Good) : COn ⊤ (β₀).data tub :=
  fun _ hx => ER.Ports.base_data (by rw [top_add]; exact hs.host.settings.base) hx

lemma quiet (hs : s.Good) (t : ℝ) : (𝕡).law.Mist ((𝕡).ray t) :=
  hs.host.settings.mist hs.solves.periodic.slots t

lemma salt_ca (hs : s.Good) (u : Run c ℝ) (hg : CAt (n+2) g₀ x) (hu : CAt (n+2) u.g x)
    (hx : x ∈ tub) : CAt n (salt s u) x :=
  linEinPhys_cAt hg (hs.temporal_inner hx).lorentz.det (Cyl.ell_cAt _ _) hu

variable {u : Run c ℝ}

/-- Reduced wave versus stress (on a vacuum background). -/
lemma spray_eq (hs : s.Good) (hu : COn 3 u.g tub) (hx : x ∈ tub) :
    spray s u x = accel (g₀ x) (salt s u x + veil s (smoke s u) x) :=
  (hs.bg.accel_eq u.g hx).trans
    (congrArg _ (hs.bg.lin_eq (hu.lower (by decide)) hx))

lemma spray_pull (hs : s.Good) (hu : COn 3 u.g tub) (hx : x ∈ tub) :
    unaccel (g₀ x) (spray s u x) = salt s u x + veil s (smoke s u) x := by
  rw [spray_eq hs hu hx]; exact unaccel_accel (hs.temporal_inner hx) _

lemma div_salt (hs : s.Good) (hu : COn 3 u.g tub) (hx : x ∈ tub) :
    divPhys l₀ g₀ (salt s u) x = 0 :=
  hs.bg.div_lin hu hx

lemma salt_reg (hs : s.Good) (hu : COn 3 u.g tub) : COn 1 (salt s u) tub :=
  fun _ hx => salt_ca hs _ (lab_reg3 hs _ hx) (hu _ hx) hx

section

include h

lemma smoke_ca (u : Run c ℝ) (hg : CAt (n+1) g₀ x) (hu : CAt (n+1) u.g x)
    (hx : x ∈ tub) : CAt n (smoke s u) x := by
  obtain ⟨_, hs⟩ := seamed h
  unfold smoke Law.linC
  exact Frozen.varC_cAt hg (h.good.temporal_inner hx) hu
    ((frozen_a h.good x hx).lower le_top) (CAt.lower (hs.aux.cd _).contDiffAt le_top)

lemma ic_smooth (a : VecF) : ContDiff ℝ ∞ ((𝕡).law.ic a) := by
  obtain ⟨_, hs⟩ := seamed h
  exact hs.constraint.cd _

lemma veil_ca {a : VecF} (hg : CAt n g₀ x) (ha : CAt (n+1) a x)
    (hx : x ∈ tub) : CAt n (veil s a) x := by
  have hb : CAt n ((𝕡).frozen.B g₀ a) x :=
    Frozen.B_cAt hg (h.good.temporal_inner hx) ((frozen_a h.good x hx).lower le_top) ha
  exact hb.add (CAt.lower (ic_smooth h a).contDiffAt le_top)

lemma smoke_reg (hu : COn 3 u.g tub) : COn 2 (smoke s u) tub :=
  fun _ hx => smoke_ca h _ (lab_reg3 h.good _ hx) (hu _ hx) hx

/-- On the quiet set the gauge wave equals a local operator on the
lab wave residual. -/
lemma smoke_wave (hu : COn 3 u.g tub) (hx : x ∈ interior tub) (hm : (𝕡).law.Mist x) :
    (β₀).cF g₀ (smoke s u) x =
      (-2 * normalizer (g₀ x)) •
        (β₀).div g₀ (fun y => unaccel (g₀ y) (spray s u y)) x := by
  have hs := h.good
  have hx' := interior_subset hx
  have ht := hs.temporal_inner hx'
  have hg := lab_reg3 hs x hx'
  have ha := (base_a hs x hx').lower (l := 1) le_top
  have hc := smoke_reg h hu x hx'
  have hb := Frozen.B_cAt (hg.lower (by decide)) ht ha hc
  rw [Frozen.cF_eq (hg.lower (by decide)) ht.lorentz.det ha hc]
  congr 1
  have hd : Match {x} 0 (fun y => unaccel (g₀ y) (spray s u y))
      (salt s u + (β₀).B g₀ (smoke s u)) := by
    apply Match.at0_iff.mpr
    rintro v (rfl : v = _)
    filter_upwards [mem_interior_iff_mem_nhds.mp hx, hm.ev] with y hy hm
    rw [Pi.add_apply, spray_pull hs hu hy, veil_mist hm]
  have hz : Raw.z ((β₀).a x) = grad4 l₀ x := by rw [← hs.bg.setup.ell .inner]; rfl
  rw [((FrozenLink.refl _).div (.refl _) hd).eqOn rfl,
    Frozen.div_add _ _ (salt_reg hs hu x hx') hb, Frozen.div_eq (h := salt s u) hz,
    div_salt hs hu hx', zero_add]

lemma spray_ca (hu : COn 3 u.g tub) (hx : x ∈ interior tub)
    (hg : CAt (n+2) g₀ x) (hv : CAt (n+2) u.g x) :
    CAt n (spray s u) x := by
  have hy := interior_subset hx
  have ht := h.good.temporal_inner hy
  have he := salt_ca h.good u hg hv hy
  rw [show n+2=n+1+1 from (add_assoc n 1 1).symm] at hg hv
  have hc := smoke_ca h u hg hv hy
  have hg0 := hg.lower (l := n) (le_trans le_self_add le_self_add)
  have hplus := he.add (veil_ca h hg0 hc hy)
  have hz := hg0.prodMk hplus
  have ha := CAt.lower (accel_here ht (salt s u x + veil s (smoke s u) x)) (l := n) le_top
  exact (ha.comp (g := Function.uncurry accel) x hz).congr_of_eventuallyEq
    (eventually_of_mem (mem_interior_iff_mem_nhds.mp hx)
      (fun y hy => spray_eq h.good hu hy))

lemma spray_reg (hu : COn 3 u.g tub) : COn 1 (spray s u) (interior tub) :=
  fun _ hx => spray_ca h hu hx (lab_reg3 h.good _ (interior_subset hx))
    (hu _ (interior_subset hx))

end

/-! ### Continued solutions have zero outputs -/

lemma continued_reg (hs : s.Good) (b : s.U) : COn c.W ((𝕡).continued b).g tub := by
  rw [← hs.lab_univ]; exact (hs.host.dynamics.continued b).reg.g

lemma continued_smoke (hs : s.Good) (b : s.U) :
    EqOn (smoke s ((𝕡).continued b)) 0 (interior tub) :=
  fun _ hz => hs.continued_linC b (interior_subset hz)

include h

lemma continued_salt (b : s.U) :
    EqOn (salt s ((𝕡).continued b)) 0 (interior tub) := by
  have hs := h.good
  intro x hx
  have hm := interior_subset hx
  have hl : x ∈ (𝕡).lab univ := by rwa [hs.lab_univ]
  have hz : spray s ((𝕡).continued b) x = 0 := (hs.host.dynamics.continued b).lin.wave hl
  have he := spray_pull hs ((continued_reg hs b).lower (sizeW _)) hm
  rw [hz, (unaccel_linear _).map_zero, (veil_wire h).internal_eq (continued_smoke hs _) hx,
    veil_zero h, Pi.zero_apply, add_zero] at he
  exact he.symm

end Deckside

/-! ### Pure echoes -/

open Deckside

lemma Echo.aboard {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (h : s.Deck D) {f : Bool → X 4 → A}
    (hf : ∀ i, EqOn (shift s.L (f i)) (spin z f i) (interior tub)) :
    Echo D s.L z (fun i => f i ∘ (𝕡).phi) :=
  fun _ hx i => (congrArg (f i) (warp_phi h.good _)).trans (hf i (landing h hx.1))

namespace Pan

variable [c.Ready] {b : Bool → s.U} {v : Bool → Run c ℝ}
  (e : Pan s D z b v) (h : s.Deck D)

include e

lemma reg3 (i) : COn 3 (v i).g tub := (e.reg i).lower (sizeW _)

lemma turning (hs : s.Good) (i) :
    EqOn (shift s.L (v i).g)
      (spin z (fun j => (v j).g) i + ((𝕡).continued (b i)).g) (interior tub) :=
  fun _ hx => (e.turn i).g (by rw [hs.lab_univ]; exact interior_subset hx)

include h

/-- Any covariant linear output annihilating the defect has pure echo. -/
private theorem echoes {B : Type} [AddCommGroup B] [Module ℝ B]
    {op : TenF → X 4 → B} (H : Circuit s.L 2 op)
    (i) (hz : EqOn (op ((𝕡).continued (b i)).g) 0 (interior tub)) :
    EqOn (shift s.L (op (v i).g)) (spin z (fun j => op (v j).g) i) (interior tub) := by
  have low : (2 : ℕ∞) ≤ c.W := c.two_W
  have hv (i) := (e.reg i).lower low
  intro x hx
  have hm := interior_subset hx
  rw [H.move, H.internal_eq (e.turning h.good i) hx,
    H.add (cOn_spin hv z i) ((continued_reg h.good _).lower low) hm, hz hx,
    Pi.zero_apply, add_zero]
  exact H.spin_map hv hm ..

lemma smoke_turn (i) :
    EqOn (shift s.L (smoke s (v i))) (spin z (fun j => smoke s (v j)) i) (interior tub) :=
  e.echoes h (smoke_wire h) i (continued_smoke h.good _)

lemma salt_turn (i) :
    EqOn (shift s.L (salt s (v i))) (spin z (fun j => salt s (v j)) i) (interior tub) :=
  e.echoes h (salt_wire h.good) i (continued_salt h _)

private lemma veil_turn (i) :
    EqOn (shift s.L (veil s (smoke s (v i))))
      (spin z (fun j => veil s (smoke s (v j))) i) (interior tub) := by
  have hr := veil_wire h
  intro x hx
  rw [hr.move, hr.internal_eq (e.smoke_turn h i) hx]
  exact hr.spin_map (fun j => (smoke_reg h (e.reg3 j)).lower (by decide))
    (interior_subset hx) z i

lemma spray_turn (i) :
    EqOn (shift s.L (spray s (v i))) (spin z (fun j => spray s (v j)) i) (interior tub) := by
  intro x hx
  have hy := interior_subset hx
  have hs := h.good
  have he := e.salt_turn h i hx
  have hc := e.veil_turn h i hx
  unfold shift at he hc ⊢
  have hp : g₀ (x + X.cons s.L 0) = g₀ x := hs.solves.periodic.g x
  rw [spray_eq hs (e.reg3 i) (tub_shift hy _), hp, he, hc]
  simp only [spin_apply, ← spin_add, map_spin_linear z (accel_linear _),
    ← spray_eq hs (e.reg3 _) hy]

/-- In particular the wave residual in aligned coordinates has pure echo. -/
lemma spray_echo : Echo D s.L z (fun i => spray s (v i) ∘ (𝕡).phi) :=
  .aboard h (e.spray_turn h)

lemma smoke_echo : Echo D s.L z (fun i => smoke s (v i) ∘ (𝕡).phi) :=
  .aboard h (e.smoke_turn h)

lemma ashore_reg (hx : x ∈ D.wedge ∩ D.punct) (i) :
    CAt ⊤ (v i).g ((𝕡).phi x) :=
  ashore h (e.clear i x hx)

lemma smoke_polite (i) : Polite D (smoke s (v i) ∘ (𝕡).phi) :=
  fun _ hx => aboard h (smoke_ca h _ ((clear_g h hx).lower le_top)
    ((e.ashore_reg h hx i).lower le_top) (interior_subset (landing h hx.1)))

lemma salt_polite (i) : Polite D (salt s (v i) ∘ (𝕡).phi) :=
  fun _ hx => aboard h (salt_ca h.good _ ((clear_g h hx).lower le_top)
    ((e.ashore_reg h hx i).lower le_top) (interior_subset (landing h hx.1)))

lemma spray_polite (i) : Polite D (spray s (v i) ∘ (𝕡).phi) :=
  fun _ hx => aboard h (spray_ca h (e.reg3 i) (landing h hx.1)
    ((clear_g h hx).lower le_top) ((e.ashore_reg h hx i).lower le_top))

end Pan

end

/-! ## Smooth representatives for echoes -/

/-! ### Below the cusp -/

variable {D : Drum}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {f g : X 4 → A}

lemma near_strip (hd : D.Sound) (t) :
    ∀ᶠ x in 𝓝 (D.axis t), x ∈ D.strip ↔ x ∈ D.wedge ∧ x ∉ bay D := by
  filter_upwards [cove_near hd t hd.tail_pos, near_wedge hd t] with x hx hw
  rw [hw]
  simp only [Drum.strip, Drum.band, bay, mem_ofPred, mem_Icc, and_iff_right hx.1, not_lt]
  exact and_comm

/-- Smooth on a neighborhood of the axis. -/
def Fine (D : Drum) (f : X 4 → A) :=
  ∀ t, ∀ᶠ x in 𝓝 (D.axis t), CAt ⊤ f x

/-- Regular part, agreeing in the open bay. -/
structure Berth (D : Drum) (f g : X 4 → A) : Prop where
  fine : Fine D g
  under : Under D f g

/-- Vanishing jets along axis. -/
def Dips (D : Drum) (f : X 4 → A) : Prop :=
  ∀ w t, pds w f (D.axis t) = 0

lemma Fine.tip (h : Fine D f) (t) : CAt ⊤ f (D.axis t) := (h t).self_of_nhds

lemma Fine.of_cd (h : ContDiff ℝ ∞ f) : Fine D f :=
  fun _ => Eventually.of_forall fun _ => h.contDiffAt

lemma axis_closed (D : Drum) : IsClosed (range D.axis) := by
  have he : range D.axis = {x | X.tail x = D.o} := by
    ext x; constructor
    · rintro ⟨_, rfl⟩; simp [Drum.axis]
    · intro (h : x.tail = _)
      exact ⟨x 0, by rw [Drum.axis, ← h, X.cons_tail]⟩
  rw [he]; exact isClosed_eq X.continuous_tail continuous_const

lemma Berth.extend (h : Berth D f g) :
    ∃ g, Berth D f g ∧ ContDiff ℝ ∞ g := by
  have hs : range D.axis ⊆ interior {x | CAt ⊤ g x} := by
    rintro _ ⟨t, rfl⟩; exact mem_interior_iff_mem_nhds.mpr (h.fine t)
  obtain ⟨χ, hχ, hc, hv, _⟩ := cutoff_closed (axis_closed D) isOpen_interior hs
  have ha : ContDiff ℝ ∞ (χ • g) :=
    contDiff_smul_of_tsupport hχ (fun _ hx => interior_subset (hc hx))
  refine ⟨_, ⟨.of_cd ha, h.under.trans (Under.of_near fun t => ?_)⟩, ha⟩
  filter_upwards [hv (D.axis t) ⟨_, rfl⟩] with x (hx : χ x = 1)
  change _ = χ x • g x
  rw [hx, one_smul]

/-! ### Echo-periodic representatives -/

namespace Reel

local notation "N(" t ")" => (X.cons t 0 : X 4)

open StripMix
variable {L : ℝ} {E : A ≃ᵃ[ℝ] A}

lemma N_add_back (x : X 4) (r : ℝ) : x + N(-r) + N(r) = x := by
  rw [add_assoc, ← X.cons_add_time, neg_add_cancel, X.cons_zero_zero, add_zero]

private def cell (L : ℝ) (E : A ≃ᵃ[ℝ] A) (g : X 4 → A) (i : ℤ) (x : X 4) :=
  (E ^ i) (g (x - N(i * L)))

/-- Periodize by crossfading time-shifted copies, each transformed
by the corresponding power of the desired twist. -/
private def wheel (L : ℝ) (E : A ≃ᵃ[ℝ] A) (g : X 4 → A) (x : X 4) :=
  mix (x 0 / L) fun i => cell L E g i x

private lemma next_cell (i : ℤ) (x : X 4) :
    cell L E g (1+i) (x + N(L)) = E (cell L E g i x) := by
  unfold cell
  rw [zpow_add, zpow_one, Int.cast_add, Int.cast_one, add_mul, one_mul,
    X.cons_add_time, ← sub_sub, add_sub_cancel_right]
  rfl

private lemma roll (hL : 0 < L) (x : X 4) :
    wheel L E g (x + N(L)) = E (wheel L E g x) := by
  have ht : (x + N(L)) 0 / L = x 0 / L + ↑(1 : ℤ) :=
    (add_div ..).trans (by rw [X.cons_zero, div_self hL.ne', Int.cast_one])
  unfold wheel
  rw [ht, mix_shift]
  simp only [next_cell, mix, ← AffineMap.lineMap_apply_module, E.apply_lineMap]

private lemma wheel_cd [FiniteDimensional ℝ A] (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (wheel L E g) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have ha (i : ℤ) : ContDiff ℝ ∞ ⇑(E ^ i) :=
    (AffineEquiv.toContinuousAffineEquiv (E ^ i)).toContinuousAffineMap.contDiff
  have hc (i) : ContDiffAt ℝ ∞ (cell L E g i) x :=
    ((ha i).comp (hg.comp (contDiff_id.sub contDiff_const))).contDiffAt
  have ht : ContDiffAt ℝ ∞ (fun y : X 4 => y 0 / L) x :=
    ((contDiff_apply ..).div_const _).contDiffAt
  exact (mix_cv (u := cell L E g) (fun i => CvJet.fixed (hc i) cv_const) cv_const ht).reg

private lemma cell_zero (x) : cell L E g 0 x = g x := by simp [cell]

private lemma wheel_under (hf : ∀ t, ∀ᶠ x in inlet D t, f (x + N(L)) = E (f x))
    (hg : Under D f g) : Under D f (wheel L E g) := by
  -- Agreement in each cell follows from agreement in cell 0 via the recurrence.
  let P i := Under D f (cell L E g i)
  have step (i) : P (i+1) ↔ P i := by
    rw [add_comm]
    constructor
    · intro h t
      filter_upwards [(inlet_shift D t L).eventually (h _), hf t] with x hx he
      apply E.injective
      rw [← he, ← next_cell, hx]
    · intro h t
      filter_upwards [(inlet_shift D t (-L)).eventually ((hf _).and (h _))] with x ⟨he, hx⟩
      rwa [hx, ← next_cell, N_add_back] at he
  have hp (i) : P i := by
    induction i using Int.induction_on with
    | zero => exact fun t => (hg t).mono fun _ h => h.trans (cell_zero _).symm
    | succ _ ih => exact (step _).mpr ih
    | pred _ ih => exact (step _).mp (by rwa [sub_add_cancel])
  -- Now mix: near this time only two indices are needed.
  intro t
  have ht := ((continuous_apply 0).div_const L).continuousAt (x := D.axis t)
  filter_upwards [hp ⌊t/L⌋ t, hp (⌊t/L⌋+1) t, inlet_nhds (ht.eventually (mix_local (F := A) (t/L)))]
    with x hx hy he
  rw [wheel, he, ← hx, ← hy, ← add_smul, sub_add_cancel, one_smul]

private lemma start_mix : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u : ℤ → A, mix t u = u 0 := by
  filter_upwards [mix_local (F := A) 0, gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num)] with t h ht u
  have he : wgt 0 t = 0 := Real.smoothTransition.zero_of_nonpos (by push_cast; linarith)
  rw [h, Int.floor_zero, he, sub_zero, one_smul, zero_smul, add_zero]

private lemma start : ∀ᶠ t in 𝓝 0, wheel L E g N(t) = g N(t) := by
  have ht : Tendsto (fun t => t/L) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, zero_div] using (continuousAt_id (x := (0:ℝ))).tendsto.div_const L
  filter_upwards [ht.eventually (start_mix (A := A))] with t h
  rw [wheel, X.cons_zero, h, cell_zero]

end Reel

lemma nonzero {z : ℂ} (hz : 1 ≤ ‖z‖) : z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)

variable {L : ℝ} {z : ℂ}

/-- Choose a smooth lower representative *with* the twist. -/
lemma Echo.berth [FiniteDimensional ℝ A] {u v : Bool → X 4 → A} (hu : Echo D L z u) (hd : D.Sound)
    (hl : 0 < L) (hz : 1 ≤ ‖z‖) (hv : ∀ i, Berth D (u i) (v i)) :
    ∃ w : Bool → X 4 → A, Echo D L z w ∧ ∀ i, Berth D (u i) (w i) ∧ ContDiff ℝ ∞ (w i) := by
  choose g hb hc using fun i => (hv i).extend
  let w := Reel.wheel L (spinner (nonzero hz)).toAffineEquiv (fun x i => g i x)
  have hcd : ContDiff ℝ ∞ w :=
    Reel.wheel_cd (contDiff_pi.mpr hc)
  have he : Under D (fun x i => u i x) w := by
    apply Reel.wheel_under
    · intro t
      filter_upwards [inlet_good hd t] with x hx
      exact funext (hu x hx)
    · intro t
      have he : ∀ᶠ x in inlet D t, ∀ i, u i x = g i x :=
        eventually_all.mpr fun i => (hb i).under t
      exact he.mono fun _ => funext
  refine ⟨fun i x => w x i, fun x _ i => ?_, fun i => ?_⟩
  · exact congrFun (Reel.roll hl x) i
  · have hc := contDiff_pi.mp hcd i
    exact ⟨⟨.of_cd hc, fun t => (he t).mono fun _ h => congrFun h i⟩, hc⟩

lemma Berth.dips {h : X 4 → A} (hb : Berth D f g) (hd : D.Sound)
    (ha : Berth D f h) (hf : Dips D h) : Dips D g := by
  intro w t
  have he := (hb.under.symm.trans ha.under).jets hd (hb.fine.tip t) (ha.fine.tip t)
  exact (he.jets w le_top).trans (hf w t)

/-- Smooth coefficients to lift an echo defect taking values in
the unstable space, trivial near one seam. -/
theorem tariff [FiniteDimensional ℝ A] (hl : 0 < L) (hz : 1 ≤ ‖z‖) (M : A ≃L[ℝ] A) (b : Bool → A) :
    ∃ v : ℝ → Bool → A, ContDiff ℝ ∞ v ∧ v =ᶠ[𝓝 0] 0 ∧
      ∀ t i, M (v (t+L) i) = spin z (v t) i + b i := by
  let R := LinearEquiv.piCongrRight (fun _ : Bool => M.symm.toLinearEquiv)
  -- add b on left
  let E := (spinner (nonzero hz)).toAffineEquiv.trans
    ((AffineEquiv.constVAdd ℝ _ b).trans R.toAffineEquiv)
  refine ⟨fun t => Reel.wheel L E 0 (X.cons t 0), ?_, Reel.start, ?_⟩
  · exact (Reel.wheel_cd contDiff_const).comp
      (X.contDiff_cons.comp (contDiff_id.prodMk contDiff_const))
  · intro t i
    dsimp only
    rw [X.cons_add_time, Reel.roll hl]
    rw [add_comm _ (b i)]
    exact M.apply_symm_apply _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH
