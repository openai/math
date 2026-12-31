module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Link.Aperture
import OAI.MathematicalPhysics.NewtonianGravity.One.Jac
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Alignment and graph

Paper I §§L, O. At a fixed end and seat, use an affine prealignment
of absolute determinant one, so the composite from terminal ticket
coordinates to aligned coordinates has a scalar derivative at an
appropriate center. Consequently the image of a slice of fixed split
velocity is locally a graph. Also develop a reader:
where just one component in thin coordinates is available (plus the
thick coordinates), find the winding by comparing with the
straight-velocity graph.

After stretching off a mesh sheet by L, the reader on stretched
working range identifies the node.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link
open Problem Filter Set MeasureTheory
open scoped ENNReal FastNormed FastBox FastVolume

open Module
open scoped RealInnerProductSpace

variable {P : Problem}
variable {α : Type} {l : Filter α} {q : α → P.Query}
local notation "A" => fun i => Query.a (q i)
local notation "L" => fun i => Query.L (q i)
local notation "W" => fun i => Query.w (q i)

/-! ## Coordinates at a seat -/

abbrev J (P : Problem) := Ticket P.D.d

theorem dimV (P : Problem) : finrank ℝ (V P.D.d) = P.D.d := by simp [V]

theorem dimJ (P : Problem) : finrank ℝ (J P) = 2 * P.D.d := by
  rw [finrank_prod, dimV, two_mul]

section

variable (q : P.Query) (s : Side) (c : C P)

/-- Ticket at which to anchor charts: straight split velocity at
central winding, and reference free coordinate. -/
def aim : J P :=
  (star q s c (centerWind q c), (ticket q s c).2)

def origin :=
  terminal q s c (aim q s c)

def slope :=
  fderiv ℝ (terminal q s c) (aim q s c)

def gear :=
  jac (slope q s c) ^ ((↑(2 * P.D.d) : ℝ)⁻¹)

/-- Determinant-normalized frame. -/
def frame : J P →L[ℝ] P.D.Z :=
  (gear q s c)⁻¹ • slope q s c

/-- Aligned coordinates: thin then thick. -/
def align (z : P.D.Z) : J P :=
  (frame q s c).inverse (z - origin q s c)

def box (x : J P) :=
  align q s c (terminal q s c x)

theorem box_aim : box q s c (aim q s c) = 0 := by
  rw [box, align, origin, sub_self, map_zero]

/-- Transition from ticket to graph parameters
(split velocity, thick coordinate). -/
def focus (x : J P) : J P :=
  (x.1, (box q s c x).2)

theorem focus_aim :
    focus q s c (aim q s c) = ((aim q s c).1, 0) := by
  rw [focus, box_aim]
  rfl

def refocus :=
  inverseNear (focus q s c) (aim q s c)

/-- Thin coordinates in terms of split velocity and thick coordinates. -/
def graph (x : J P) :=
  (box q s c (refocus q s c x)).1

end

private theorem diagonal {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {a : α → ℝ} {f : α → E × F → E × F} {x : α → E × F} {b d : α → ℝ}
    (m : Moderate l a x) (t : Tame 3 l a x f)
    (hb : ModUnit l a b) (hd : ModUnit l a d)
    (h : ∀ᶠ i in l, ∀ v, fderiv ℝ (f i) (x i) v = (b i • v.1, d i • v.2)) :
    TameIso 3 l a x f := by
  refine ⟨by decide, m, t, ModIso.of_unit rfl t.fderiv.moderate ?_⟩
  intro v hv
  growth [hb, hd, hv, h.mono fun i hi => hi (v i)]

variable (s : Side) {j : α → ℤ} {c : α → C P}

-- Evaluate on site or on node
local notation:max f "ᵒˢ" => (fun i => f (q i) s (c i))
local notation:max f "ᵒⁿ" => (fun i => f (q i) s (j i) (c i))

namespace Site
variable (h : Site l q c)
include h

theorem aim_err :
    ModLe l A (fun i => aimᵒˢ i - ticketᵒˢ i) W := by
  change ModLe l A (fun i => (starᵒˢ i (centerWind (q i) (c i)) - (ticketᵒˢ i).1,
    (ticketᵒˢ i).2 - (ticketᵒˢ i).2)) W
  simp only [sub_self]
  exact (h.stationed s).star_err.prod ModLt.zero.le

theorem terminal_iso : TameIso 3 l A aimᵒˢ terminalᵒˢ :=
  let g := h.stationed s
  have t : TameIso 3 l A ticketᵒˢ terminalᵒˢ :=
    ⟨by decide, g.ticket, g.terminal, g.iso⟩
  t.move (h.tiny_w.of_modLe (h.aim_err s))

theorem star_tame :
    Tame 3 l A (fun i => centerWind (q i) (c i)) starᵒˢ :=
  (h.stationed s).star

theorem origin_mod : Moderate l A originᵒˢ :=
  (h.terminal_iso s).tame.moderate

theorem slope_iso : ModIso l A slopeᵒˢ :=
  (h.terminal_iso s).regular

theorem gear_unit : ModUnit l A gearᵒˢ := by
  unfold gear
  rcases P.D.hd with d | d <;> norm_num only [d] <;>
    growth [(h.slope_iso s).jac, fun i => jac_nonneg (slopeᵒˢ i)]

theorem gear_pos : ∀ᶠ i in l, 0 < gearᵒˢ i :=
  (h.slope_iso s).invertible.mono fun _ hi =>
    Real.rpow_pos_of_pos (jac_pos.mpr hi.bijective) _

theorem frame_jac : ∀ᶠ i in l, jac (frameᵒˢ i) = 1 := by
  filter_upwards [h.gear_pos s] with i hi
  have e : gearᵒˢ i ^ (2 * P.D.d) = jac (slopeᵒˢ i) :=
    Real.rpow_inv_natCast_pow (jac_nonneg _) (by have := P.D.two_le; omega)
  rw [frame, jac_smul, dimJ, abs_inv, abs_of_pos hi, ← e, inv_pow,
    inv_mul_cancel₀ (pow_pos hi _).ne']

theorem frame_iso : ModIso l A frameᵒˢ := by
  refine modIso_iff_jac.mpr ⟨?_, by growth [h.frame_jac s]⟩
  unfold frame
  growth [(h.slope_iso s).moderate, h.gear_unit s]

theorem align_tame : Tame 3 l A originᵒˢ alignᵒˢ :=
  (Tame.const (h.frame_iso s).moderate_inverse).clm_apply
    ((Tame.id (h.origin_mod s)).sub (Tame.const (h.origin_mod s)))

theorem box_tame : Tame 3 l A aimᵒˢ boxᵒˢ :=
  (h.terminal_iso s).tame.trans (h.align_tame s)

theorem box_deriv :
    ∀ᶠ i in l, HasFDerivAt (boxᵒˢ i)
      (gearᵒˢ i • ContinuousLinearMap.id ℝ (J P)) (aimᵒˢ i) := by
  filter_upwards [(h.frame_iso s).invertible, h.gear_pos s,
    (h.terminal_iso s).tame.diff] with i hi hp hD
  have e : HasFDerivAt (boxᵒˢ i)
      ((frameᵒˢ i).inverse ∘L slopeᵒˢ i) (aimᵒˢ i) :=
    (frameᵒˢ i).inverse.hasFDerivAt.comp _
      (hD.hasFDerivAt.sub_const (originᵒˢ i))
  refine e.congr_fderiv (ContinuousLinearMap.ext fun x => hi.inverse_apply_eq.mpr ?_)
  rw [smul_apply, map_smul, frame,
    smul_apply, smul_inv_smul₀ hp.ne']
  rfl

theorem focus_iso : TameIso 3 l A aimᵒˢ focusᵒˢ := by
  have m := (h.terminal_iso s).source
  have o : ModUnit l A (fun _ => (1 : ℝ)) := by growth
  refine diagonal m ((Tame.id m).fst.prod (h.box_tame s).snd) o (h.gear_unit s) ?_
  filter_upwards [h.box_deriv s] with i hi v
  unfold focus
  rw [(hasFDerivAt_fst.prodMk hi.snd).fderiv, one_smul]
  rfl

theorem graph_tame :
    Tame 3 l A (fun i => focusᵒˢ i (aimᵒˢ i)) graphᵒˢ := by
  have t := h.focus_iso s
  exact ((h.box_tame s).comp t.inverse.tame (t.solve (by simp only [sub_self]; exact .zero)).1).fst

theorem graph_left {x : α → J P} (d : Tiny l A (fun i => x i - aimᵒˢ i)) :
    ∀ᶠ i in l, graphᵒˢ i (focusᵒˢ i (x i)) = (boxᵒˢ i (x i)).1 :=
  ((h.focus_iso s).left_at d).mono fun i hi =>
    congrArg (fun t => (boxᵒˢ i t).1) hi

theorem graph_zero : ∀ᶠ i in l, graphᵒˢ i (focusᵒˢ i (aimᵒˢ i)) = 0 := by
  simpa only [box_aim] using! h.graph_left s (x := aimᵒˢ) (by simp only [sub_self]; exact .zero)

end Site

/-! ## Reader

`stamp` gives one thin coordinate and all thick coordinates at the
straight velocity, in terms of winding and free ticket coordinate.
This too has invertible diagonal derivative at the center. Thus
we can read the winding on the graph.
-/

abbrev Needle (P : Problem) := ℝ × V P.D.d

def tip (P : Problem) : V P.D.d →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

/-- Reading coordinates in the aligned frame. -/
def sensor (P : Problem) : J P →L[ℝ] Needle P :=
  (tip P).prodMap (.id ℝ _)

section

variable (q : P.Query) (s : Side) (c : C P)

def pivot : Needle P :=
  (centerWind q c, (ticket q s c).2)

def stamp (u : Needle P) :=
  sensor P (box q s c (star q s c u.1, u.2))

def twist :=
  tip P (fderiv ℝ (star q s c) (centerWind q c) 1)

theorem stamp_pivot : stamp q s c (pivot q s c) = 0 := by
  change sensor P (box q s c (aim q s c)) = 0
  rw [box_aim, map_zero]

/-- Winding estimate. -/
def sniff (u : Needle P) :=
  (inverseNear (stamp q s c) (pivot q s c) u).1

end

namespace Site
variable (h : Site l q c)
include h

theorem twist_unit : ModUnit l A twistᵒˢ := by
  have tx (x : V P.D.d) : tip P x = ⟪axis P.D.d 0, x⟫ :=
    (inner_axis_left_fin 0 x).symm
  simp only [twist, tx]
  exact (h.stationed s).twist

theorem stamp_iso : TameIso 3 l A pivotᵒˢ stampᵒˢ := by
  have m : Moderate l A pivotᵒˢ :=
    h.center_unit.moderate.prod (h.stationed s).ticket.snd
  have u : ModUnit l A (fun i => gearᵒˢ i * twistᵒˢ i) := by
    growth [h.gear_unit s, h.twist_unit s]
  refine diagonal m ?_ u (h.gear_unit s) ?_
  · have t := Tame.id (k := 3) m
    exact (Tame.const (Moderate.const (sensor P))).clm_apply
      (((t.fst.trans (h.star_tame s)).prod t.snd).trans (h.box_tame s))
  filter_upwards [(h.star_tame s).diff, h.box_deriv s] with i hd hb v
  have dt := (hd.hasFDerivAt.comp (f := Prod.fst) (pivotᵒˢ i) hasFDerivAt_fst).prodMk
    hasFDerivAt_snd
  have d := (sensor P).hasFDerivAt.comp _ (hb.comp (f := fun u : Needle P => (starᵒˢ i u.1, u.2))
    (pivotᵒˢ i) dt)
  have ds : HasFDerivAt (stampᵒˢ i) _ _ := d
  rw [ds.fderiv]
  refine Prod.ext ?_ rfl
  let e := fderiv ℝ (starᵒˢ i) (centerWind (q i) (c i))
  change tip P (gearᵒˢ i • e v.1) = gearᵒˢ i * tip P (e 1) * v.1
  have hv : e v.1 = v.1 • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [hv, map_smul, map_smul]
  vector

theorem sniff_tame : Tame 3 l A (fun _ => 0) sniffᵒˢ := by
  have t := (h.stamp_iso s).inverse.tame.fst
  simp only [stamp_pivot] at t
  exact t

end Site

/-! ## Sheets of the mesh -/

section
variable (q : P.Query) (s : Side) (j : ℤ) (c : C P)

/-- Straight velocity at a node. -/
def ray :=
  star q s c (winding q j)

/-- Mesh sheet as function of thick coordinates. -/
def sheet (y : V P.D.d) :=
  graph q s c (ray q s j c, y)

end

namespace Node
variable (h : Node l q j c)
include h

theorem ray_err :
    ModLe l A (fun i => rayᵒⁿ i - (aimᵒˢ i).1) W :=
  ((h.star_tame s).lip (h.tiny_w.of_modLe h.over)).trans h.over

theorem ray_mod : Moderate l A rayᵒⁿ := by
  growth [h.ray_err s, h.tiny_w, (h.terminal_iso s).source.fst]

variable {y : α → V P.D.d}

theorem ray_in (hy : ModLe l A y W) :
    ModLe l A (fun i => (rayᵒⁿ i, y i) - focusᵒˢ i (aimᵒˢ i)) W := by
  simp only [focus_aim]
  change ModLe l A (fun i => (rayᵒⁿ i - (aimᵒˢ i).1, y i - 0)) W
  simp only [sub_zero]
  exact (h.ray_err s).prod hy

theorem sheet_tame (hy : ModLe l A y W) :
    Tame 3 l A y sheetᵒⁿ :=
  (h.graph_tame s).comp
    ((Tame.const (h.ray_mod s)).prod (Tame.id (h.tiny_w.of_modLe hy).moderate))
    (h.tiny_w.of_modLe (h.ray_in s hy))

theorem sheet_bound (hy : ModLe l A y W) :
    ModLe l A (fun i => sheetᵒⁿ i (y i)) W := by
  have d := h.ray_in s hy
  unfold sheet
  growth [d, (h.graph_tame s).lip (h.tiny_w.of_modLe d), h.graph_zero s]

/-- On the straight-velocity graph the estimate is exact. -/
theorem sniff_sheet (hy : ModLe l A y W) :
    ∀ᶠ i in l, sniffᵒˢ i (sensor P (sheetᵒⁿ i (y i), y i)) = winding (q i) (j i) := by
  let x i := refocusᵒˢ i (rayᵒⁿ i, y i)
  let u i : Needle P := (winding (q i) (j i), (x i).2)
  obtain ⟨d, e⟩ := (h.focus_iso s).solve (h.tiny_w.of_modLe (h.ray_in s hy))
  have du : Tiny l A (fun i => u i - pivotᵒˢ i) :=
    (h.tiny_w.of_modLe h.over).prod d.snd
  filter_upwards [e, (h.stamp_iso s).left_at du] with i hi hs
  have eqx : (starᵒˢ i (u i).1, (u i).2) = x i :=
    Prod.ext (congrArg Prod.fst hi).symm rfl
  have eb : boxᵒˢ i (x i) = (sheetᵒⁿ i (y i), y i) :=
    have hy' := congrArg Prod.snd hi
    Prod.ext rfl hy'
  have er : stampᵒˢ i (u i) = sensor P (sheetᵒⁿ i (y i), y i) :=
    congrArg (sensor P) ((congrArg (boxᵒˢ i) eqx).trans eb)
  rw [← er]
  exact congrArg Prod.fst hs

end Node

/-! ## Shear and stretch

At a given node, use coordinates stretched off the graph by L
in thin directions.
-/

section
variable (q : P.Query) (s : Side) (j : ℤ) (c : C P)

/-- Aligned to stretched. -/
def shear (t : J P) : J P :=
  (q.L • (t.1 - sheet q s j c t.2), t.2)

/-- Stretched to aligned. -/
def relief (r : J P) : J P :=
  (q.L⁻¹ • r.1 + sheet q s j c r.2, r.2)

theorem relief_shear (t) :
    relief q s j c (shear q s j c t) = t := by
  dsimp only [relief, shear]
  rw [inv_smul_smul₀ q.L_pos.ne', sub_add_cancel]

theorem shear_relief (r) :
    shear q s j c (relief q s j c r) = r := by
  dsimp only [shear, relief]
  rw [add_sub_cancel_right, smul_inv_smul₀ q.L_pos.ne']

/-- Virtual to stretched coordinates. -/
def project (z : P.D.Z) :=
  shear q s j c (align q s c z)

/-- Stretched to virtual. -/
def display (r : J P) :=
  origin q s c + frame q s c (relief q s j c r)

theorem align_display (hf : (frame q s c).IsInvertible) (r) :
    align q s c (display q s j c r) = relief q s j c r := by
  rw [align, hf.inverse_apply_eq, display, add_sub_cancel_left]

theorem project_display (hf : (frame q s c).IsInvertible) (r) :
    project q s j c (display q s j c r) = r := by
  rw [project, align_display _ _ _ _ hf, shear_relief]

theorem display_project (hf : (frame q s c).IsInvertible) (z) :
    display q s j c (project q s j c z) = z := by
  rw [display, project, relief_shear, align, hf.self_apply_inverse, add_sub_cancel]

/-- Estimate for node integer from the reading. -/
def readout (u : Needle P) :=
  sniff q s c u / pitch q

end

section
variable (l q j c)

/-- At a node. Working range for stretched coordinates. -/
structure Rapid (r : α → J P) : Prop extends Node l q j c where
  short : Moderate l A r
  narrow : ModLe l A (fun i => (r i).2) W

end

namespace Rapid

variable {r : α → J P} (h : Rapid l q j c r)
include h

theorem relief_bound : ModLe l A (fun i => reliefᵒⁿ i (r i)) W := by
  unfold relief
  growth [h.narrow, h.sheet_bound s h.narrow, h.short.fst, h.spanP]

theorem sensor_bound : ModLe l A (fun i => sensor P (reliefᵒⁿ i (r i))) W := by
  growth [h.relief_bound s]

/-- In stretched working range, the node integer can be recovered
by rounding. -/
theorem readout_err :
    Tiny l A (fun i => readoutᵒˢ i (sensor P (reliefᵒⁿ i (r i))) - (j i : ℝ)) := by
  let u i := sensor P (reliefᵒⁿ i (r i))
  let v i := sensor P (sheetᵒⁿ i (r i).2, (r i).2)
  have m : Tiny l A (fun i => u i - 0) := by
    simp only [sub_zero]
    exact h.tiny_w.of_modLe (h.sensor_bound s)
  have d : ModLe l A (fun i => v i - u i) (fun i => (q i).L⁻¹) := by
    simp only [v, u, ← map_sub, relief, Prod.mk_sub_mk, sub_self, sub_add_eq_sub_sub_swap]
    growth [h.short.fst]
  have td : Tiny l A (fun i => v i - u i) := by growth [d, h.sep]
  have lip := ((h.sniff_tame s).move m).lip td
  have e : ∀ᶠ i in l, readoutᵒˢ i (u i) - (j i : ℝ) =
      -(sniffᵒˢ i (v i) - sniffᵒˢ i (u i)) / pitch (q i) := by
    filter_upwards [h.sniff_sheet s h.narrow] with i hi
    have eq : sniffᵒˢ i (v i) = j i * pitch (q i) := hi
    unfold readout
    vector [eq, pitch_pos (q i)]
  change Tiny l A (fun i => readoutᵒˢ i (u i) - (j i : ℝ))
  growth [d, lip, e, h.spanP, fun i => pitch_pos (q i)]

/-- Stability under superpolynomial errors. -/
theorem stable {z : α → P.D.Z}
    (hz : Tiny l L (fun i => z i - displayᵒⁿ i (r i))) :
    Tiny l L (fun i => projectᵒⁿ i (z i) - r i) := by
  let t i := alignᵒˢ i (z i)
  let d i := t i - reliefᵒⁿ i (r i)
  have ed : ∀ᶠ i in l,
      d i = (frameᵒˢ i).inverse (z i - displayᵒⁿ i (r i)) := by
    filter_upwards [(h.frame_iso s).invertible] with i hi
    dsimp only [d, t]
    rw [← align_display _ _ _ _ hi, align, align, ← map_sub, sub_sub_sub_cancel_right]
  have td : Tiny l L d := by growth [hz, ed, (h.frame_iso s).moderate_inverse, h.sep]
  have snd : Tiny l A (fun i => (t i).2 - (r i).2) :=
    td.snd.scale h.sep.subscale
  have lip : ModLe l A (fun i => sheetᵒⁿ i (t i).2 - sheetᵒⁿ i (r i).2)
      (fun i => (d i).2) :=
    (h.sheet_tame s h.narrow).lip snd
  have e (i) : projectᵒⁿ i (z i) - r i =
      ((q i).L • ((d i).1 - (sheetᵒⁿ i (t i).2 - sheetᵒⁿ i (r i).2)), (d i).2) := by
    change shearᵒⁿ i (t i) - _ = _
    refine Prod.ext ?_ rfl
    dsimp only [shear, d, relief, Prod.fst_sub]
    vector [(q i).L_pos]
  growth [lip, td.fst, td.snd, e, h.sep]

end Rapid

end OAI.MathematicalPhysics.NewtonianGravity.One.Link
