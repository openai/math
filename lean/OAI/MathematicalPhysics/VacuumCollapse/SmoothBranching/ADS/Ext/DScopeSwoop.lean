module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Stave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide

/-!
# Localizing pen movement on a directed segment

For footprint arguments (ADS: propagation rule, aperture tests).
From guard to switches, canvas stays high by convexity,
so both points are lit. At the input point the relevant directional
guard is 1. Hence the corresponding pair of *central* positions follows
a `Swoop`. The actual reading is close to these central positions
even with strip offset.

Main entry points:

* `Rotate.Trail.swoop` for center movement
* `Stave.Face.lamp`, `Pen.Snap.Roll.swoop` with price of offset drift
* `D.Scope.Fenced`, `Dark`, `Whole` for use on a zone
* `Pen.Snap.Ready.lamp`, `.swoop` requiring only readiness

Movement constraints of a free pen should usually be turned back into
movement constraints of the actual pen (`Snap.roll_free`) **before**
passing to `Swoop`, which pays attention to direction guards.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

public section

open DSL ZoomCalc Stave
open D.Geo (Swoop Lamp)

variable [Zoom] {w : Wing K} {r : Gear} {g : K4 → Wing.M4} {a : Coord K} {z s : K}

namespace Rotate

private theorem shinePos (root : Flash w a) : 0 < w.shine a.1 :=
  lt_of_lt_of_le (by norm_num) root.shine

theorem Trail.flash_input (move : Trail w a s) (ctl : w.Aperture r)
    (root : Flash w a) : Flash w (a.1, s) := by
  refine ⟨root.shine, ?_⟩
  obtain ⟨u, v, cu, cv, hu, hv⟩ := ctl.switch (shinePos root)
  have mono := ctl.mono (shinePos root)
  rcases move with ⟨ahead, h⟩ | ⟨behind, h⟩
  · have hi : s < v := mono.reflect_lt (hv.symm ▸ h)
    apply le_trans _ (ctl.between _ ahead hi.le)
    rw [cv]
    exact le_min root.canvas (by norm_num)
  · have lo : u < s := mono.reflect_lt (hu.symm ▸ h)
    apply le_trans _ (ctl.between _ lo.le behind)
    rw [cu]
    exact le_min (by norm_num) root.canvas

private theorem flashLight (root : Flash w a) (ctl : w.Aperture r) :
    w.chart.light a = 1 :=
  ctl.light (lt_of_lt_of_le (by norm_num) root.canvas)

private theorem flashLit (root : Flash w a) (ctl : w.Aperture r) : w.Lit a :=
  ⟨1, one_pos, by rw [map_one, flashLight root ctl]⟩

theorem Trail.swoop (move : Trail w a s) (ctl : w.Aperture r) (root : Flash w a) :
    Swoop w (w.chart.pos (a.1, s)) (w.chart.pos a) := by
  have inp := move.flash_input ctl root
  refine ⟨a.1, s, a.2, ?_, ?_, rfl, rfl, ?_⟩
  · rw [flashLight inp ctl]
    exact one_pos
  · change 0 < w.chart.light a
    rw [flashLight root ctl]
    exact one_pos
  rcases move with ⟨ahead, h⟩ | ⟨behind, h⟩
  · exact .inr ⟨ahead, by
      rw [ctl.guard_plus (flashLit inp ctl) (shinePos inp) h.ne]; exact one_pos⟩
  · exact .inl ⟨behind, by
      rw [ctl.guard_minus (flashLit inp ctl) (shinePos inp) h.ne']; exact one_pos⟩

theorem Flash.lamp (root : Flash w a) (rich : w.Rich r g) (z : K) :
    Lamp w (w.chart.pos a) ∧ Price (r.pitch - 2 * r.b) (w.hit z a - w.chart.pos a) := by
  constructor
  · exact ⟨a, by rw [flashLight root rich.aperture]; exact one_pos, rfl⟩
  · have skew : Price (r.pitch - r.b) (w.enter z a - a) := by
      rw [Wing.enter, add_sub_cancel_left]
      exact rich.diagram.skew _ _
    have slack : r.b < r.pitch - r.b := by
      linarith only [rich.valid.η_nonneg, rich.valid.η_le, rich.valid.lt_pitch]
    rw [two_mul, ← sub_sub]
    exact (rich.motion (flashLit root rich.aperture) (skew.high slack) skew).pos

end Rotate

open Rotate

variable {stave : Stave K} {e : Bool}

theorem Stave.Face.illum (face : stave.Face e z a) : Flash (stave.wing e) a := by
  constructor
  · by_contra! short
    refine face.shine ⟨1 / 4, by norm_num, ?_⟩
    rw [map_div₀, map_one, map_ofNat]
    linarith only [short]
  · by_contra! short
    refine face.canvas ⟨1 / 10, by norm_num, ?_⟩
    rw [map_div₀, map_one, map_ofNat]
    linarith only [short]

theorem Stave.Face.lamp (face : stave.Face e z a) (rich : Stave.Rich r g stave) :
    Lamp (stave.wing e) ((stave.wing e).chart.pos a) ∧
    Price (r.pitch - 2 * r.b) ((stave.wing e).hit z a - (stave.wing e).chart.pos a) :=
  face.illum.lamp (rich.pen e) z

namespace Pen.Snap

variable {staff : Staff} {p : Snap staff K} {x y : K4}

theorem Roll.swoop (roll : p.Roll x y) (rich : Stave.Rich r g p.stave) :
    ∃ e xc yc, Swoop (p.stave.wing e) yc xc ∧
      Price (r.pitch - 2 * r.b) (x - xc) ∧ Price (r.pitch - 2 * r.b) (y - yc) := by
  obtain ⟨_, e, z, a, s, rfl, rfl, ⟨face, _⟩, dir⟩ := roll
  have ctl := (rich.pen e).aperture
  have move : Trail (p.stave.wing e) a s := by
    rcases dir with ⟨behind, h⟩ | ⟨ahead, h⟩
    · exact .inr ⟨behind.le, (ctl.hinge _).1.lt_of_ne h.symm⟩
    · exact .inl ⟨ahead.le, (ctl.hinge _).2.lt_of_ne h⟩
  exact ⟨e, _, _, move.swoop ctl face.illum, (face.lamp rich).2,
    ((move.flash_input ctl face.illum).lamp (rich.pen e) z).2⟩

namespace Ready

variable [Stave.Theory] {k : Key}

/-- Rich gear with drift fee under budget. -/
theorem footing (h : p.Ready k) :
    ∃ r : Gear, Stave.Rich r p.nom p.stave ∧ k.w 0 < r.pitch - 2 * r.b := by
  obtain ⟨_, _, r, _, _, _, v, ok, rfl⟩ := h
  refine ⟨r, ok.good.stave.rich v, ?_⟩
  rw [ok.aligned.pitch]
  linarith only [ok.aligned.entry, k.pos 0, k.gap 0 20000 (by decide) (by decide)]

theorem lamp (h : p.Ready k) (face : p.stave.Face e z a) :
    Lamp (p.stave.wing e) ((p.stave.wing e).chart.pos a) ∧
    High (k.w 0) ((p.stave.wing e).hit z a - (p.stave.wing e).chart.pos a) := by
  obtain ⟨_, rich, slack⟩ := h.footing
  obtain ⟨lamp, drift⟩ := face.lamp rich
  exact ⟨lamp, drift.high slack⟩

theorem swoop (h : p.Ready k) (roll : p.Roll x y) :
    ∃ e xc yc, Swoop (p.stave.wing e) yc xc ∧
      High (k.w 0) (x - xc) ∧ High (k.w 0) (y - yc) := by
  obtain ⟨_, rich, slack⟩ := h.footing
  obtain ⟨e, xc, yc, sw, m, n⟩ := roll.swoop rich
  exact ⟨e, xc, yc, sw, m.high slack, n.high slack⟩

end Ready
end Pen.Snap

namespace D.Scope

/-! ## Zonal predicates

Here `U` will typically be an annular depth zone, perhaps restricted
to some aperture halo. Our footprint results on the **central**
geometry, together with finite price room, pay for tile offset
motion in the recovery and symmetry arguments.
-/

/-- Width of a zone. -/
@[expose] def Room (u : ℝ) (U : Set K4) : Prop :=
  ∀ x ∈ U, disc u x ⊆ U

/-- Traps segments backwards. -/
@[expose] def Fenced (w : Wing K) (U : Set K4) : Prop :=
  ∀ ⦃x y⦄, Swoop w y x → x ∈ U → y ∈ U

/-- No light. -/
@[expose] def Dark (w : Wing K) (U : Set K4) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ¬ Lamp w x

/-- No end taper. -/
@[expose] def Whole (w : Wing K) (U : Set K4) : Prop :=
  ∀ ⦃a⦄, w.chart.pos a ∈ U → 0 < w.chart.light a → 0 < w.shine a.1 → w.canvas a = 1

variable {u u' : ℝ} {U V : Set K4}

theorem Room.mono (h : Room u U) (le : u ≤ u') : Room u' U :=
  fun x hx _ hy => h x hx (High.mono hy le)

theorem Room.inter (h : Room u U) (h' : Room u V) : Room u (U ∩ V) :=
  fun x hx _ hy => ⟨h x hx.1 hy, h' x hx.2 hy⟩

theorem Room.eq (h : Room u U) {x y : K4} (near : High u (x - y)) :
    x ∈ U ↔ y ∈ U :=
  ⟨fun hx => h x hx (show High u (y - x) by rw [← neg_sub]; exact near.neg),
   fun hy => h y hy near⟩

theorem Fenced.inter (h : Fenced w U) (h' : Fenced w V) : Fenced w (U ∩ V) :=
  fun _ _ sw hx => ⟨h sw hx.1, h' sw hx.2⟩

theorem Dark.fenced (h : Dark w U) : Fenced w U :=
  fun _ _ sw hx => (h hx sw.lamp_stop).elim

theorem Dark.whole (h : Dark w U) : Whole w U :=
  fun a ha light _ => (h ha ⟨a, light, rfl⟩).elim

theorem Dark.sub (h : Dark w U) (sub : V ⊆ U) : Dark w V :=
  fun _ hx => h (sub hx)

theorem Whole.sub (h : Whole w U) (sub : V ⊆ U) : Whole w V :=
  fun _ ha => h (sub ha)

theorem Fenced.trail (h : Fenced w U) (room : Room u U)
    (rich : w.Rich r g) (le : u < r.pitch - 2 * r.b)
    (root : Flash w a) (hx : w.hit z a ∈ U) (move : Trail w a s) :
    w.hit z (a.1, s) ∈ U :=
  (room.eq (((move.flash_input rich.aperture root).lamp rich z).2.high le)).mpr <|
    h (move.swoop rich.aperture root) ((room.eq ((root.lamp rich z).2.high le)).mp hx)

theorem Dark.no_flash (h : Dark w U) (room : Room u U)
    (rich : w.Rich r g) (le : u < r.pitch - 2 * r.b)
    (hx : w.hit z a ∈ U) : ¬ Flash w a := by
  intro root
  obtain ⟨lamp, drift⟩ := root.lamp rich z
  exact h ((room.eq (drift.high le)).mp hx) lamp

theorem Whole.canvas (h : Whole w U) (room : Room u U)
    (rich : w.Rich r g) (le : u < r.pitch - 2 * r.b)
    (root : Flash w a) (hx : w.hit z a ∈ U) :
    w.canvas a = 1 :=
  h ((room.eq ((root.lamp rich z).2.high le)).mp hx)
    (by rw [flashLight root rich.aperture]; exact one_pos)
    (shinePos root)

end D.Scope

namespace Pen.Snap.Ready

open D.Scope
variable [Stave.Theory] {k : Key} {staff : Staff} {p : Snap staff K} {U : Set K4}

theorem stable_of_fenced (ready : p.Ready k)
    (room : Room (k.w 0) U) (fenced : ∀ i, Fenced (p.stave.wing i) U) :
    p.Stable U := by
  intro x y hx roll
  obtain ⟨i, _, _, move, h, g⟩ := ready.swoop roll
  exact (room.eq g).mpr (fenced i move ((room.eq h).mp hx))

theorem not_face_of_dark (ready : p.Ready k)
    (room : Room (k.w 0) U) (dark : Dark (p.stave.wing e) U)
    (hx : (p.stave.wing e).hit z a ∈ U) : ¬ p.stave.Face e z a := by
  intro face
  obtain ⟨lamp, drift⟩ := ready.lamp face
  exact dark ((room.eq drift).mp hx) lamp

theorem clean_of_whole (ready : p.Ready k)
    (room : Room (k.w 0) U) (whole : ∀ i, Whole (p.stave.wing i) U)
    {x : K4} (hx : x ∈ U) : p.Clean x := by
  obtain ⟨_, rich, le⟩ := ready.footing
  rintro i z a rfl face
  rw [(whole i).canvas room (rich.pen i) le face.illum hx]
  norm_num

end Pen.Snap.Ready

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
