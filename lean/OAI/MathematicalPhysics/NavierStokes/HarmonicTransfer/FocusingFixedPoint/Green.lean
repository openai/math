module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CellCaps
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Memory.StreamPhaseMemoryChart
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Sync
public import OAI.Analysis.AsymptoticField.ElemJet
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FocusingFixedPoint
open Analysis.AsymptoticField Memory Packet
open scoped FastPack
variable [Scale]

/-! ## Plain rates -/

section

variable {t : 𝓡}

theorem norm_length : ‖win.hi - win.lo‖ = ‖Dawn‖ := ThroughLayer.Segment.pre.length

theorem time_neg (ht : t ∈ win.tile.dom) : t < 0 :=
  neg_pos.mp ((mul_pos (by norm_num) (cpowN_pos _)).trans_le (ThroughLayer.pre_neg_bound ht))

theorem norm_time_le (ht : t ∈ win.tile.dom) : ‖t‖ ≤ ‖Dawn‖ :=
  ThroughLayer.Segment.norm_le (s := .pre) ht

theorem norm_time_ge (ht : t ∈ win.tile.dom) : ‖emissionTimescale‖ ≤ ‖t‖ :=
  ThroughLayer.norm_pre_ge ht

def chart : Chart where
  per := 0
  B := ‖B‖
  y := yBand.radius
  base := ‖emissionTimescale‖
  mode := none
  per_big := Or.inl rfl
  one_lt_B := by rw [norm_cpowN, Real.one_lt_exp_iff]; norm_num [Ex.B, Ex.b]
  B_le := by rw [norm_cpowN, norm_cpowN, Real.exp_le_exp]; norm_num [Ex.B, Ex.b, Ex.Bc]
  cap_y := le_rfl
  y_le := yBand.radius_lt.le
  base_big := le_rfl
  base_eq _ := rfl

theorem good (ht : t ∈ win.tile.dom) : chart.Good t :=
  ⟨fun h => False.elim ((time_neg ht).not_ge h.le), fun _ =>
    le_neg.mpr ((mul_le_mul_of_nonneg_right (by norm_num) (cpowN_pos _).le).trans
      (ThroughLayer.pre_neg_bound ht))⟩

theorem chart_S (ht : t ∈ win.tile.dom) : chart.S t = ‖t‖ :=
  max_eq_left (norm_time_ge ht)

theorem chart_S_le (t) (ht : t ∈ win.tile.dom) :
    chart.S t ≤ ‖win.hi - win.lo‖ := by
  rw [chart_S ht, norm_length]
  exact norm_time_le ht

theorem chart_bar (z) : chart.bar z = z := cbar_zero _

theorem chart_b (a x) : chart.b a x = a.A x / x.2 := by
  rw [Chart.b, chart_bar]

theorem chart_branch (a x y) : chart.branch a x y = a.A y / y.2 := by
  rw [Chart.branch, chart_bar, sub_self, add_zero]

theorem chart_Z (x) :
    chart.Z x = max (chart.S x.1) (min ‖P‖ ‖x.2‖) := by
  rw [Chart.Z, chart_bar]
  rfl

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X} {f : Packet b}

theorem plain_relax {k : Key X} {a : ℝ}
    (h : Pays k f a) : Pays k (relax f) a := by
  refine ⟨h.mem, fun i => ?_⟩
  exact ((h.test i).smul _).mono
    (mul_le_of_le_one_left (h.test i).nonneg (Label.norm_inv_cr_le _))

end

/-! ## Packets with time profile only -/

abbrev Sea := Packet win.slab

def clock (f : 𝓡 → 𝓡) : Packet win.slab :=
  Pack.single 0 (TrigonometricField.fst (TrigonometricField.build win.tile fun t => (f t : 𝓒)))

structure Profile (f : 𝓡 → 𝓡) (w : 𝓡 → ℝ) : Prop where
  reg : RegularOn f win.tile.dom
  bounded : ∃ a, ∀ t ∈ win.tile.dom, w t ≤ a
  jet (t) : t ∈ win.tile.dom →
    JetBound {v | ‖v‖ ≤ ‖t‖} f t (w t)

-- We take profiles on the full local time scale ‖t‖, in particular
-- within the memory directions.

theorem dir_t_le {t : 𝓡} (ht : t ∈ win.tile.dom) :
    (chart.τ t)⁻¹ ≤ ‖t‖ := by
  rw [Chart.τ, chart_S ht, inv_div]
  exact div_le_self (norm_nonneg _) chart.B_one

namespace Profile

variable {f : 𝓡 → 𝓡} {w : 𝓡 → ℝ} {x : 𝓡 × 𝓡}

theorem fits (h : Profile f w) : win.tile.Fits (fun t => (f t : 𝓒)) := by
  obtain ⟨a, ha⟩ := h.bounded
  refine ⟨h.reg.ofReal, a, fun t ht => ((h.jet t ht).ofReal.mono_set ?_).mono (ha t ht)⟩
  exact fun _ hv => le_trans hv <| Time.cap_le.trans <| Time.radius_lt.le.trans
    (norm_time_ge ht)

private theorem pack (h : Profile f w) : OfReal (clock f) (fun x => f x.1) where
  sole := .single_zero _
  val hx := by
    rw [clock, Pack.single_self, TrigonometricField.fst_apply _ hx,
      TrigonometricField.build_apply h.fits hx.1]

theorem val (h : Profile f w) (hx : x ∈ win.slab.dom) :
    clock f 0 x = f x.1 :=
  h.pack.val hx

theorem real (h : Profile f w) : star (clock f) = clock f :=
  h.pack.real

private theorem bill (h : Profile f w) (hx : x ∈ win.slab.dom) {D : Set TZ}
    {s : Set 𝓡} (jet : JetBound s f x.1 (w x.1))
    (mem : ∀ v ∈ D, v.1 ∈ s) :
    Pays (.box D x) (clock f) (w x.1) := by
  rw [h.pack.sole.single]
  refine .single_zero hx (.box (h.pack.cjet hx ?_))
  exact jet.comp_linear (x := x) (.fst ..) fun _ hv => mem _ hv

theorem pays (h : Profile f w) (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (clock f) (w x.1) :=
  h.bill hx (h.jet _ hx.1) (fun _ hv => le_trans hv.1 (dir_t_le hx.1))

variable {s : Set 𝓡}

theorem one (h : Profile f w) (hf : ∀ t ∈ s, f t = 1) : Packet.Sync s (clock f) (1 : Sea) := by
  refine Sync.of_ev fun x hx _ ht => ?_
  rw [h.pack.ev hx, hf x.1 ht, RingHom.map_one, RingHom.map_one]

theorem zero (h : Profile f w) (hf : ∀ t ∈ s, f t = 0) : Packet.Sync s (clock f) (0 : Sea) := by
  refine Sync.of_ev fun x hx _ ht => ?_
  rw [h.pack.ev hx, hf x.1 ht, RingHom.map_zero, RingHom.map_zero]

end Profile

/-! ## Stiffness -/

/-- Coefficient of the stiffness term, before the angular-type splitting. -/
def stiff (t : 𝓡) := S * csqrt (Qcut / (Qcut - t))

def stiffness := clock stiff

variable {t : 𝓡}

theorem den_pos (ht : t ∈ win.tile.dom) : 0 < Qcut - t :=
  sub_pos.mpr ((time_neg ht).trans (cpowN_pos _))

theorem norm_den (ht : t ∈ win.tile.dom) :
    ‖Qcut - t‖ = max ‖Qcut‖ ‖t‖ := by
  rw [sub_eq_add_neg, norm_add_of_nonneg (cpowN_pos _).le
    (neg_nonneg.mpr (time_neg ht).le), norm_neg]

theorem norm_stiff (ht : t ∈ win.tile.dom) :
    ‖stiff t‖ = ‖S‖ * Real.sqrt (‖Qcut‖ / max ‖Qcut‖ ‖t‖) := by
  rw [stiff, norm_mul, norm_csqrt (div_pos (cpowN_pos _) (den_pos ht)).le, norm_div, norm_den ht]

theorem norm_stiff_pos (ht : t ∈ win.tile.dom) : 0 < ‖stiff t‖ := by
  rw [norm_stiff ht, norm_cpowN, norm_cpowN]
  positivity

theorem norm_stiff_le (ht : t ∈ win.tile.dom) : ‖stiff t‖ ≤ ‖S‖ := by
  rw [norm_stiff ht]
  exact mul_le_of_le_one_right (norm_nonneg _) <| Real.sqrt_le_one.mpr <|
    div_le_one_of_le₀ (le_max_left ..) (le_max_of_le_left (norm_nonneg _))

theorem stiff_profile : Profile stiff (‖stiff ·‖) where
  reg := RegularOn.mul (.const S) (.csqrt (.div (.const Qcut) (.sub (.const Qcut) .id)
    (fun _ ht => (den_pos ht).ne')) (fun _ ht => div_pos (cpowN_pos _) (den_pos ht)))
  bounded := ⟨_, fun _ ht => norm_stiff_le ht⟩
  jet t ht := by
    unfold stiff
    rw [norm_mul]
    exact (JetBound.const S).mul <| ((JetBound.const Qcut).div
      ((JetBound.const Qcut).sub (JetBound.id le_rfl (fun _ h => h)))
      (den_pos ht).ne' (norm_den ht).ge).csqrt
      (div_pos (cpowN_pos _) (den_pos ht)) (by rw [norm_div, norm_den ht])

theorem stiffness_apply {x} (hx : x ∈ win.slab.dom) :
    stiffness 0 x = stiff x.1 :=
  stiff_profile.val hx

/-! ## Seam cutoff -/

section

open ThroughLayer Set
variable {x : TZ}

/-- Exact agreement times. -/
abbrev seam : Set 𝓡 := {t | Overlap t}

abbrev join : Set 𝓡 := {t | Adjacent t}

theorem seam_open : IsOpen seam := Overlap.openSet

def gate : Brake ‖Dawn‖ := morningBrake 7 10

/-- Cut off equation defects. -/
def cut := clock gate.fade

private theorem cutoff_profile : Profile gate.fade (fun _ => 1) where
  reg := gate.regular_fade.mono (subset_univ _)
  bounded := ⟨_, fun _ _ => le_rfl⟩
  jet t ht := (gate.jet_fade t).mono_set (fun _ h => le_trans h (norm_time_le ht))

theorem cut_real : star cut = cut := cutoff_profile.real

theorem cut_pays (hx : x ∈ win.slab.dom) : Pays (chart.box x) cut 1 :=
  cutoff_profile.pays hx

theorem dt_cut_pays (hx : x ∈ win.slab.dom) :
    Pays (chart.box x) (dt cut) ‖Dawn‖⁻¹ := by
  let D : Set TZ := {v | ‖v‖ ≤ ‖Dawn‖} ×ˢ univ
  have hD : 0 ∈ D := ⟨by simpa using norm_dawn_pos.le, trivial⟩
  have hp : Pays (.box D x) cut 1 :=
    cutoff_profile.bill hx (gate.jet_fade _) (fun _ hv => hv.1)
  rw [← mul_one ‖Dawn‖⁻¹]
  refine (hp.pd_cost hD (inv_pos.mpr norm_dawn_pos)
    (fun u h => ⟨?_, trivial⟩)).mono_box hD fun v hv =>
      ⟨le_trans hv.1 ((dir_t_le hx.1).trans (norm_time_le hx.1)), trivial⟩
  simpa [Frame.et_base] using h

theorem dz_cut : dz cut = 0 := by
  rw [dz, cut, clock, pd_single, TrigonometricField.pd_fst_eq_zero _ (by rfl), Pack.single_zero]

theorem cut_one : Packet.Sync seam cut (1 : Sea) := by
  apply cutoff_profile.one
  intro t ht
  have hd : t < -(19 * Dawn / 20) := ht
  apply gate.fade_one
  change t ≤ 1.005 * -(7 * Dawn / 10)
  linarith only [hd, dawn_pos]

theorem cut_zero : Packet.Sync joinᶜ cut (0 : Sea) :=
  cutoff_profile.zero (fun _ ht => gate.fade_zero (le_of_not_gt ht))

theorem dt_cut_zero : Packet.Sync seam (dt cut) (0 : Sea) := by
  simpa only [dt, pd_one] using cut_one.dt seam_open

end

/-!
## Focusing column Green operator: public contract

Cf. Paper II A13.4. The algebraic stripe-tail variant uses a single
time-dependent stiffness throughout focusing. As in the paper, the
nature of the equation is elliptic; nonetheless the advancement stops
short of the incoming seam, and the propagated estimates can even
grow on shorter time scales.

The following laws suffice for the wall step; the fields can have any
low labels, with merely the plain horizontal rates.
-/

/-- Natural real linear space of forces and solutions. -/
structure FlatWall (F : Packet win.slab) : Prop where
  horizontal : Horizontal (fun x => chart.τ x.1) chart.ζ F
  zero : ∀ x ∈ win.slab.dom, ThroughLayer.Overlap x.1 → ∀ i, F i x = 0

/-- Vacuum inertia difference (outer minus inner) on low fields. -/
def inertia : Packet win.slab →L[𝓒] Packet win.slab :=
  (2 : 𝓡) • (mean - amInv)

def elastic : Packet win.slab →L[𝓒] Packet win.slab :=
  inertia.comp (dt.comp dt) - stiffness • dz.comp (dz.comp (red.comp red))

theorem inertia_apply (X : Packet win.slab) :
    inertia X = (2 : 𝓡) • (mean X - amInv X) := rfl

theorem elastic_apply (X : Packet win.slab) :
    elastic X = inertia (dt (dt X)) - stiffness * dz (dz (red (red X))) := rfl

/-- The four terms paid for by the force. `L` is an arbitrary envelope
nonincreasing in time-scale (can be jump discontinuous). -/
structure WallPaid (L : ℝ → ℝ) (X : Packet win.slab) (x : 𝓡 × 𝓡) : Prop where
  value : Pays (chart.box x) X (L ‖x.1‖)
  vel : Pays (chart.box x) (dt X) (L ‖x.1‖ / ‖x.1‖)
  acc : Pays (chart.box x) (dt (dt X)) (L ‖x.1‖ / ‖x.1‖ ^ 2)
  space : Pays (chart.box x) (dz (dz (red (red X))))
    (L ‖x.1‖ / ‖x.1‖ ^ 2 / ‖stiff x.1‖)

/-- Column solver for focusing. -/
class Green where
  green : Packet win.slab → Packet win.slab

export Green (green)

class GreenLaw [Green] : Prop where
  rig : RigOn green {F | FlatWall F}
  flat : ∀ {F}, FlatWall F → FlatWall (green F)
  solve : ∀ {F}, FlatWall F → elastic (green F) = F
  paid : ∀ {F L}, Antitone L → FlatWall F →
    (∀ x ∈ win.slab.dom, ∀ i, ‖F i x‖ ≤ L ‖x.1‖ / ‖x.1‖ ^ 2) →
    ∀ x ∈ win.slab.dom, WallPaid L (green F) x

end HarmonicTransfer.FocusingFixedPoint

end

end OAI.MathematicalPhysics.NavierStokes
