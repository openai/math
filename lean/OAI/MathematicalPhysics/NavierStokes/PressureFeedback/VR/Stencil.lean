module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Markers
public import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Oculus
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates

/-!
# Camera stencils

Once all marker inks are chosen, promote Col relations to exact real
relations for the stencils. Exterior conditions from Markers ensure
we're checking inside polynomial bounds.

Also prepare fixed-order lens data, using the stencils to recognize
the region where they will be used.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VR

open Analysis.AsymptoticField Set Filter ChamberPackets
open scoped FastCol FastVector Tariff

namespace Stencil.Crisp

private lemma gateRange : threshold 1000 ≤ 0.3 := by unfold threshold; norm_num
private lemma nested : -0.8 ≤ threshold 0 := by unfold threshold; norm_num
private lemma highRange : threshold 1000 < 0.8 := gateRange.trans_lt (by norm_num)
lemma cabin_level : (900 : ℝ) ∈ Icc 0 999 := by constructor <;> norm_num

end Stencil.Crisp

section

structure Stencil where
  C : Grid → ℝ
  A : Grid → ℝ
  B : Grid → ℝ
  W : ℝ → ℝ
  L : Lane → ℝ → ℝ
  axis : Lane → Fin 2 → ℝ
  K : Index → ℝ

namespace Stencil

open Classical in
def lane (d : Stencil) (z : ℝ) : Lane :=
  if h : ∃ a, d.L a z < 0 then h.choose else 0

lemma lane_eq (d : Stencil) {z a} (lo : d.L a z < 0)
    (hi : ∀ b, b ≠ a → 0 ≤ d.L b z) : d.lane z = a := by
  have e : ∃ a, d.L a z < 0 := ⟨a, lo⟩
  rw [lane, dite_eq_left e]
  exact of_not_not fun ne => e.choose_spec.not_ge (hi _ ne)

def Selected (d : Stencil) (z a) :=
  d.L a z ≤ -0.8 ∧ ∀ b, b ≠ a → 0.8 ≤ d.L b z

lemma Selected.eq {d : Stencil} {z a} (h : Selected d z a) : d.lane z = a :=
  d.lane_eq (h.1.trans_lt (by norm_num)) fun b ne =>
    (show (0 : ℝ) ≤ 0.8 by norm_num).trans (h.2 b ne)

def project (d : Stencil) (a : Lane) : R3 →L[ℝ] ℝ :=
  ∑ j, d.axis a j • EuclideanSpace.proj j.castSucc

lemma project_eq (d : Stencil) (a) (x) :
    d.project a x = ∑ j, d.axis a j * x j.castSucc := by simp [project]

abbrev wide (d : Stencil) (x : Grid) : ℝ := d.W (x 2)

variable [Scale] [k : Params]

def window (d : Stencil) (i : ℕ) : Window where
  C := layer i d.C
  A := layer i d.A
  B := layer i d.B
  W := layer i d.wide
  lane := d.lane
  K := d.K
  axis := d.project

abbrev cam (d : Stencil) (i) := (d.window i).camera (bills i)

structure Dyed (i) (d : Stencil) : Prop where
  C : Ink i (Shade.core.size.raw i) d.C
  A : Ink i (Shade.edge.size.raw i) d.A
  B : Ink i (Shade.edge.size.raw i) d.B
  W : Ink i (axialSize.raw i) d.W
  L (a) : Ink i (axialSize.raw i) (d.L a)

structure Calibration (s : Screen) (d : RepresentativeSequence Stencil) : Prop where
  screen : s.Ok
  ready : Ev i, (bills i).Ready
  dye : Ev i, Dyed i (d i)
  C : SMRep (fun i => (d i).C) s.C
  A : SMRep (fun i => (d i).A) s.A
  B : SMRep (fun i => (d i).B) s.B
  W : SMRep (fun i => (d i).W) s.W
  L (a) : SMRep (fun i => (d i).L a) (s.L a)
  axis (a) : Represents (fun i => (d i).axis a) (s.axis a)
  K (j) : Represents (fun i => (d i).K j) (s.K j)

/-- Real conditions at a given scale. -/
structure Crisp (i) (d : Stencil) : Prop extends Dyed i d where
  a {x} : d.A x ≤ 0.8 → d.C x ≤ -0.8 ∧ d.wide x ≤ -0.8
  b {x} : d.B x ≤ 0.8 → d.C x ≤ -0.8 ∧ 0.8 ≤ d.wide x
  lanes {z} : d.W z ≤ 0.8 → d.Selected z (d.lane z)
  low (a) : ∃ j, (fee 800 i)⁻¹ ≤ |d.axis a j|
  high (a) : ‖d.axis a‖ ≤ fee 799 i
  band (j) : fee 823 i < |d.K j| ∧ |d.K j| ≤ fee 856 i
  gap {j n} : j < n → fee 701 i * |d.K j| ≤ (bills i).ra j * |d.K n|

variable [Separated k] {s : Screen}

theorem calibrate (hs : s.Ok)
    (hr : Ev i, (bills i).Ready) :
    ∃ d, Calibration s d := by
  obtain ⟨C, c, c'⟩ := hs.c_mark.ink _ Shade.fits_core Shade.core.small
  obtain ⟨A, a, a'⟩ := hs.a_mark.ink _ Shade.fits_edge Shade.edge.small
  obtain ⟨B, b, b'⟩ := hs.b_mark.ink _ Shade.fits_edge Shade.edge.small
  obtain ⟨W, w, w'⟩ := hs.w_mark.ink _ fits_axial axial_small
  choose L l l' using fun j => (hs.l_mark j).ink _ fits_axial axial_small
  choose v hv using fun j => exists_represents (s.axis j)
  choose K hK using fun j => exists_represents (s.K j)
  refine ⟨fun i => ⟨C i, A i, B i, W i, fun j => L j i, fun j => v j i, fun j => K j i⟩,
    hs, hr, ?_, c, a, b, w, l, hv, hK⟩
  filter_upwards [c', a', b', w', holds_all_fin.mpr l'] with i ci ai bi wi li using
    ⟨ci, ai, bi, wi, li⟩

end Stencil

/-! ## Exact transfer -/

variable [Scale] [k : Params]

/-- Use the marker exterior condition in a transfer among zone levels. -/
lemma ink_lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [Model X (fun _ => E)] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [ModelNorm X (fun _ => E)]
    {f : X → 𝓡} {m : RepresentativeSequence (E → ℝ)} {size : RepresentativeSequence (E ≃L[ℝ] E)}
    (ink : Ev i, Ink i (size i) (m i)) (sm : SMRep m f)
    {x₀} (hx : Ev i, m i (x₀ i) ≤ 0.8) :
    ∃ x, Represents x₀ x ∧ f x ≤ 0.8 := by
  have hb : x₀ ≼ scalePower (k.B 625) := .of_le_scalePower <| (ink.and hx).mono fun _ h =>
    h.1.cut (h.2.trans_lt (by norm_num : (0.8 : ℝ) < 1)).ne
  obtain ⟨x, hr⟩ := poly_iff_represents (X := X) |>.mp hb.polyGrowth
  exact ⟨x, hr, (sm.repOn trivial hr).le (Represents.ofScientific ..) hx⟩

namespace Stencil.Calibration

omit k

private lemma inside {x x₀} (r : Represents x₀ x) (h : (x : 𝓡) ≤ -0.9) :
    Ev i, x₀ i ≤ -0.8 :=
  (r.lt (Represents.ofScientific ..).neg (h.trans_lt (by norm_num))).mono fun _ => le_of_lt

private lemma outside {x x₀} (r : Represents x₀ x) (h : 0.9 ≤ (x : 𝓡)) :
    Ev i, 0.8 ≤ x₀ i :=
  ((Represents.ofScientific ..).lt r (lt_of_lt_of_le (by norm_num) h)).mono fun _ => le_of_lt

open Backstage (Quote)

private lemma lower {x x₀ D C} (q : Quote D C) (r : Represents x₀ (x : 𝓡)) (h : C < ‖x‖) :
    Ev i, D i < |x₀ i| := by
  obtain ⟨u, rfl, rfl⟩ := q
  exact (represents_cpowN _).lt r.abs <| col_lt (abs_nonneg _) <| by
    rwa [norm_abs_eq_norm, norm_cpowN]

include k

variable {s : Screen} {d : RepresentativeSequence Stencil} (h : Calibration s d)
include h

lemma lane_map {z₀ z} (hz : Represents z₀ z) (hw : s.W z ≤ 0.8) :
    Ev i, (d i).Selected (z₀ i) (s.lane z) := by
  obtain ⟨inL, outL⟩ := h.screen.lane (hw.trans (by norm_num))
  exact holds_and.mpr ⟨inside ((h.L _).repOn trivial hz) inL,
    holds_all_fin.mpr fun b => holds_imp.mpr fun e =>
      outside ((h.L b).repOn trivial hz) (outL b (holds_const.mp e))⟩

lemma lanes : Ev i, ∀ z, (d i).W z ≤ 0.8 →
    (d i).Selected z ((d i).lane z) := by
  refine holds_all.mpr fun z => holds_imp.mpr fun hw => ?_
  obtain ⟨_, hz, hu⟩ := ink_lift (h.dye.mono fun _ hi => hi.W) h.W hw
  exact (h.lane_map hz hu).mono fun _ hi => hi.eq.symm ▸ hi

lemma a : Ev i, ∀ x, (d i).A x ≤ 0.8 → (d i).C x ≤ -0.8 ∧ (d i).wide x ≤ -0.8 := by
  refine holds_all.mpr fun x₀ => holds_imp.mpr fun ha => ?_
  obtain ⟨x, hx, hu⟩ := ink_lift (h.dye.mono fun _ hi => hi.A) h.A ha
  obtain ⟨hc, hw⟩ := h.screen.a (hu.trans (by norm_num))
  exact holds_and.mpr ⟨inside (h.C.repOn trivial hx) hc, inside (h.W.repOn trivial (hx 2)) hw⟩

lemma b : Ev i, ∀ x, (d i).B x ≤ 0.8 → (d i).C x ≤ -0.8 ∧ 0.8 ≤ (d i).wide x := by
  refine holds_all.mpr fun x₀ => holds_imp.mpr fun hb => ?_
  obtain ⟨x, hx, hu⟩ := ink_lift (h.dye.mono fun _ hi => hi.B) h.B hb
  obtain ⟨hc, hw⟩ := h.screen.b (hu.trans (by norm_num))
  exact holds_and.mpr ⟨inside (h.C.repOn trivial hx) hc, outside (h.W.repOn trivial (hx 2)) hw⟩

variable [Separated k]

lemma low (a) : Ev i, ∃ j, (fee 800 i)⁻¹ ≤ |(d i).axis a j| := by
  have : ∃ j, 1 ≤ ‖s.axis a j‖ := by
    by_contra! g
    exact (h.screen.axis_big a).not_lt ((pi_norm_lt_iff zero_lt_one).mpr g)
  obtain ⟨j, hj⟩ := this
  exact (lower (Quote.cost 800).inv (h.axis a j) (by trop [hj])).mono fun _ e => ⟨_, e.le⟩

lemma high (a) : Ev i, ‖(d i).axis a‖ ≤ fee 799 i :=
  ((h.axis a).eventually_lt (r := k.B 799) (by trop [h.screen.axis_big a])).mono fun _ => le_of_lt

lemma band (j) : Ev i, fee 823 i < |(d i).K j| ∧ |(d i).K j| ≤ fee 856 i := by
  obtain ⟨lo, hi⟩ := h.screen.freq j
  exact holds_and.mpr ⟨lower (Quote.cost 823) (h.K j) (by trop [lo]),
    (Quote.cost 856).scalar (h.K j) (by trop [hi])⟩

lemma gap : Ev i, ∀ j n, j < n →
    fee 701 i * |(d i).K j| ≤ (bills i).ra j * |(d i).K n| := by
  refine holds_all_fin.mpr fun j => holds_all_fin.mpr fun n => holds_imp.mpr fun e => ?_
  have g := h.screen.gap (holds_const.mp e)
  obtain ⟨r, q, t⟩ := Quote.ra j
  have rep : Represents (fun i => (bills i).ra j) (cpowN r) := q.symm ▸ represents_cpowN _
  refine (((represents_cpowN (k.B 701)).mul (h.K j).abs).lt
    (rep.mul (h.K n).abs) (col_lt (mul_nonneg (cpowN_pos _).le (abs_nonneg _)) ?_)).mono
    fun _ => le_of_lt
  rw [norm_mul, norm_mul, norm_cpowN, norm_cpowN, norm_abs_eq_norm, norm_abs_eq_norm, ← t]
  trop [g, sticker_pos j, (h.screen.freq n).1]

lemma crisp : Ev i, Crisp i (d i) := by
  filter_upwards [h.dye, h.a, h.b, h.lanes, holds_all_fin.mpr h.low,
    holds_all_fin.mpr h.high, holds_all_fin.mpr h.band, h.gap]
    with i dye a b lanes low high band gap using
    ⟨dye, fun {_} => a _, fun {_} => b _, fun {_} => lanes _, low, high, band, fun {_ _} => gap _ _⟩

end Stencil.Calibration

namespace Stencil

lemma Calibration.shows {s : Screen} {d : RepresentativeSequence Stencil} (h : Calibration s d) :
    Shows s (fun i => (d i).window i) where
  C := h.C
  A := h.A
  B := h.B
  W := h.W.comp_univ (SMRepOn.id.proj 2)
  lane hz hw := (h.lane_map hz hw).mono fun _ e => e.eq
  axis a {x₀ x} hx := by
    change Represents (fun i => (d i).project a _) _
    simp only [project_eq, dotProduct, Fin.sum_univ_two]
    exact (((h.axis a 0).mul (hx 0)).add ((h.axis a 1).mul (hx 1)))
  K := h.K

/-! ## Camera conclusions -/

namespace Crisp

variable {i : ℕ} {d : Stencil} (h : Crisp i d)
include h

lemma axis_big (a) : ∃ j : Fin 2,
    (fee 800 i)⁻¹ ≤ |d.project a (unitVec j.castSucc)| := by
  obtain ⟨j, hj⟩ := h.low a
  exact ⟨j, by simpa [project_eq, unitVec] using hj⟩

variable [Separated k] [Funded i]

lemma lane {z z'} (hz : d.W z ≤ 0.8) (t : ‖z' - z‖ ≤ (fee 812 i)⁻¹) :
    d.lane z' = d.lane z := by
  let a := d.lane z
  obtain ⟨lo, hi⟩ := h.lanes hz
  have shift b : |d.L b z' - d.L b z| ≤ 0.01 := by
    have f : Fine i ((fun _ => z') - (fun _ => z)) :=
      Fine.of_norm ((pi_norm_le_iff_of_nonneg (by bank [])).mpr fun _ => t)
    exact ((h.L b).axial.steady f).trans (by bank [])
  exact d.lane_eq (a := a) (by linarith only [lo, (abs_le.mp (shift a)).2])
    fun b ne => by linarith only [hi b ne, (abs_le.mp (shift b)).1]

lemma bound (x : R3) (hx : d.C x.ofLp ≤ 0.8) : ‖x‖ ≤ fee 650 i :=
  have c := h.C.cut (hx.trans_lt (by norm_num)).ne
  (norm_le_three_mul _ ((pi_norm_le_iff_of_nonneg (by bank [])).mp c)).trans (by bank [])

lemma axis (a) : ‖d.project a‖ ≤ fee 800 i := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by bank [])
  intro x hx
  rw [project_eq, Fin.sum_univ_two]
  have each (j) : ‖d.axis a j * x j.castSucc‖ ≤ fee 799 i := by
    bank [norm_le_pi_norm (d.axis a) j, h.high a, PiLp.norm_apply_le x j.castSucc, hx]
  bank [each 0, each 1]

variable [(bills i).Ready]

lemma window_ok : (d.window i).Ok (bills i) where
  C := h.C.ok
  A := h.A.ok
  B := h.B.ok
  W := h.W.axial.ok
  bound := h.bound
  cheap _ := h.C.slope _
  flat _ _ _ _ _ := {
    lanes := by norm_num [Window.camera]; bank []
    axis := h.axis
    axis_big := h.axis_big
    K_big := fun j => (h.band j).1
    K_le := fun j => (h.band j).2
    gap := h.gap
    C := (h.C.nest _).1
    A := (h.A.nest _).1
    B := (h.B.nest _).1
    W := (h.W.axial.nest _).1
    AC := fun _ hx => (h.a (le_trans hx highRange.le)).1.trans nested
    BC := fun _ hx => (h.b (le_trans hx highRange.le)).1.trans nested
    AW := fun _ hx => (h.a (le_trans hx highRange.le)).2.trans nested
    BW := disjoint_left.mpr fun _ hb hw =>
      highRange.not_ge ((h.b (le_trans hb highRange.le)).2.trans hw)
    cylinder := fun _ {x y} hx e => by change d.W (y 2) ≤ _; rw [e]; exact hx
    lane := fun hx _ hz => h.lane (le_trans hx highRange.le) (hz.trans (by bank []))
    compact := (isCompact_closedBall 0 (fee 650 i)).of_isClosed_subset
      (isClosed_le h.C.ok.smooth.continuous continuous_const)
      (fun _ hx => mem_closedBall_zero_iff.mpr (h.bound _ (le_trans hx highRange.le)))
  }

lemma gate_active {e j t r w x} (hx : (d.cam i e j t r w).cabinCut 900 x ≠ 0) :
    d.A x.ofLp ≤ 0.3 ∨ d.B x.ofLp ≤ 0.3 :=
  ((h.window_ok.flat ..).cabinCut_supp cabin_level
    (j := 1000) ((bills i).tick_room (by norm_num)) hx).imp
      (fun a => le_trans a gateRange) (fun b => le_trans b gateRange)

lemma gate (e j t r w) : Gate (d.cam i e j t r w) ((d.cam i e j t r w).cabinCut 900) where
  smooth := (h.A.cut_smooth _).add (h.B.cut_smooth _)
  aperture z x hx k v hv := ((h.A.aperture _ _ z x hx k v hv).add
    (h.B.aperture _ _ z x hx k v hv)).weaken (by bank [])
  on _ := (h.window_ok.flat e j t r w).cabinCut_one cabin_level

end Crisp
end Stencil

end

/-!
## The axial part of the lens

This doesn't need all-order aperture control, only fixed-order
jets, so uses the plain lifting theorem for smooth representatives.
-/

open scoped ContDiff Matrix Matrix.Norms.Elementwise

structure Glass where
  off : ℝ
  L : ℝ → Mat 2 2
  bias : ℝ → R2

def Glass.lens (v : Glass) (δ : World → R2) (m : ℝ → Index → ℤ) : Entry.Lens :=
  ⟨v.off, v.L, v.bias, δ, m⟩

namespace Glass

variable [Scale] [k : Params]

structure Cut (s : Screen) (l : Stage) (d : RepresentativeSequence Stencil)
    (v : RepresentativeSequence Glass) : Prop where
  off : Represents (fun i => (v i).off) l.off
  L {x z} : x ∈ lit s → Represents z (x 2) → MRep (fun i => (v i).L (z i)) (l.frame (x 2))
  bias {x z} : x ∈ lit s → Represents z (x 2) → VRep (fun i => (v i).bias (z i)) (l.bias (x 2))
  frame : Ev i, ∀ δ m e h edge r w,
    ((v i).lens δ m).Frame ((d i).cam i e h edge r w)

variable {s : Screen} {l : Stage} {d : RepresentativeSequence Stencil}

private def opening (s : Screen) := {z | ∃ y, s.C (mk3 y z) < 0.85}

private lemma opening_rep (hs : s.Ok) : OpenRep (opening s) := by
  have f : Regular (fun x : 𝓡 × AsymptoticVector2 => s.C (mk3 x.2 x.1)) :=
    hs.c_mark.reg.comp ((RegularOn.id.snd.prod RegularOn.id.fst).clm pair3.toContinuousLinearMap)
      (fun _ _ => trivial)
  exact OpenRep.exists_proj ((OpenRep.Iio _).preimage f.ni)

omit k in
private lemma lit_opening {x} (hx : x ∈ lit s) : x 2 ∈ opening s :=
  ⟨hor x, by rw [mk3_hor]; exact lt_of_le_of_lt hx (by norm_num)⟩

private theorem polish {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
    (j : Y ≃ₗᵢ[𝓡] Col E)
    (stamp : Stencil.Calibration s d) {a q : ℝ} (hq : a < q)
    {f : 𝓡 → Y} (h : RegularOn f (opening s))
    (jet : ∀ z ∈ opening s, JetBound {v | ‖v‖ ≤ rough⁻¹} f z (Real.exp a)) :
    ∃ g, SMRepOn g (fun z => j (f z)) (opening s) ∧ (∀ i, ContDiff ℝ ∞ (g i)) ∧
      (Ev i, ∀ x, (d i).C x ≤ 0.8 →
        JetBoundAt 400 1 (scalePower (-(0.01 * k.B 1000)) i) (g i) (x 2) (scalePower q i)) := by
  let L := j.toLinearIsometry.toContinuousLinearMap
  have op := opening_rep stamp.screen
  obtain ⟨g, sm, cd⟩ := RegOn.exists_sMRepOn (h.clm L) op
  refine ⟨g, sm, cd, holds_all.mpr fun x => holds_imp.mpr fun hx => ?_⟩
  obtain ⟨p, hp, c⟩ := ink_lift (stamp.dye.mono fun _ hd => hd.C) stamp.C hx
  have m : p 2 ∈ opening s := ⟨hor p, by rw [mk3_hor]; exact c.trans_lt (by norm_num)⟩
  refine (SMRepOn.cjet_iff_jetAt sm op.isOpen m (hp 2) 1).mp ?_ _ _ hq
  rw [Real.exp_neg]
  exact ((jet _ m).clm L).mono (mul_le_of_le_one_left (Real.exp_pos _).le
    j.toLinearIsometry.norm_toContinuousLinearMap_le)

variable [Separated k]

theorem cut (stamp : Stencil.Calibration s d) {Ω} (hp : Patch s Ω) (hl : l.Focus s Ω) :
    ∃ v, Cut s l d v := by
  have sub : opening s ⊆ l.ax := by
    rintro z ⟨y, hy⟩
    exact hl.covers (hp.on (hy.le.trans (by norm_num)))
  obtain ⟨L, sL, cL, jL⟩ := polish toMc.symm stamp (k.B_pos 799)
    (hl.frame_reg.mono sub) (fun z hz => (hl.frame (sub hz)).mono (by trop []))
  obtain ⟨b, sb, cb, jb⟩ := polish toVc.symm stamp
    (show k.B 850 < k.B 851 from Real.exp_lt_exp.mp (by trop []))
    (hl.bias_reg.mono sub) (fun _ hz => hl.bias (sub hz))
  obtain ⟨o, ho⟩ := exists_represents l.off
  refine ⟨fun i => ⟨o i, L i, b i⟩, ho,
    fun hx hz => MRep.iff_represents.mpr (sL.repOn (lit_opening hx) hz),
    fun hx hz => VRep.iff_represents.mpr (sb.repOn (lit_opening hx) hz), ?_⟩
  filter_upwards [jL, jb, stamp.crisp, eventually_funded,
    ho.eventually_lt (r := k.B 851) (by trop [hl.off])]
    with i jL jb crisp hi off δ m e h ed r w
  have t : threshold 200 ≤ 0.8 := by unfold threshold; norm_num
  refine ⟨cL i, cb i, fun x hx =>
    ⟨((jL x.ofLp (le_trans hx t)).shrink (by bank [])).weaken (by bank []),
     ((jb x.ofLp (le_trans hx t)).shrink (by bank [])).weaken (by bank [])⟩,
    (fun x hx => (jL x.ofLp (le_trans hx t)).norm_le.trans (by bank [])), ?_⟩
  intro x hx
  have u := le_trans hx t
  have n := crisp.bound x u
  refine ⟨by bank [n], ?_, ?_⟩
  · change ‖L i (x 2) (VortexLayer.hor x) + b i (x 2)‖ ≤ _
    bank [n, VortexLayer.norm_hor_le x, (jL _ u).norm_le, (jb _ u).norm_le,
      (L i (x 2)).le_opNorm (VortexLayer.hor x)]
  · change ‖x 2 + o i‖ ≤ _
    bank [off, n, PiLp.norm_apply_le x 2]

omit k [Separated k] in
private lemma rep_hor {P p} (h : VRep P p) :
    VRep (fun i => VortexLayer.hor (P i)) (hor p) := by
  intro j
  fin_cases j
  · exact h 0
  · exact h 1

omit k [Separated k] in
private lemma represents_put {P p Z z} (h : VRep P p) (hz : Represents Z z) :
    VRep (fun i => VortexLayer.put (P i) (Z i)) (mk3 p z) := by
  intro j
  fin_cases j
  · exact h 0
  · exact h 1
  · exact hz

omit [Separated k] in
theorem Cut.fit {v : RepresentativeSequence Glass}
    (cv : Cut s l d v) {δ : RepresentativeSequence (World → R2)}
    (hf : ∀ {P p}, p ∈ lit s → VRep P p →
      VRep (fun i => δ i (P i, 0)) (l.residual (p, 0))) :
    LensFit s l (fun i => (v i).lens (δ i) 0) := by
  have orig {P p} (hx : p ∈ lit s) (hp : VRep P p) :
      VRep (fun i => ((v i).lens (δ i) 0).origin (P i)) (l.origin p) :=
    VRep.add ((cv.L hx (hp 2)).apply (rep_hor hp)) (cv.bias hx (hp 2))
  exact
    { map := fun hx _ hp _ _ h => (cv.L hx (hp 2)).apply h
      origin := fun hx _ hp => orig hx hp
      sample := fun hx _ hp => represents_put (VRep.add (orig hx hp) (hf hx hp)) ((hp 2).add cv.off) }

end Glass
end PressureFeedback.VR

end

end OAI.MathematicalPhysics.NavierStokes
