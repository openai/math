module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.MarshalCoupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeSwoop

/-!
# Movement and retirement in synthetic calls

A step of backward propagation has central displacement plus end
offsets. On wide zones this lets us reduce footprint checks for
effective calls to purely central ones. The width can be that of
the docket **or** that of the year of the pen; the latter case
matters at a renewal.

See `Marshal.Docket.Ready.secure` et al.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

public section

open Ultra ZoomCalc
open D.Scope

namespace Room.Marshal

/-- No taper in the area. -/
@[expose] def Smooth [Zoom] (w : Wing K) (U : Set K4) : Prop :=
  ∀ a, 0 < w.chart.light a → 0 < w.shine a.1 → 0 < w.canvas a →
    w.canvas a ≤ 0.94 → w.chart.pos a ∉ U

end Room.Marshal

open Room.Marshal

namespace Pen.Snap.Ready

variable [Zoom] [Stave.Theory] {k : Key} {s : Staff} {p : Snap s K} {U : Set K4}

theorem black (ready : p.Ready k) (room : Avg.Wide (k.w 0) U)
    (dark : ∀ e, Dark (p.stave.wing e) U) : Black p.stave U := by
  obtain ⟨_, rich, le⟩ := ready.footing
  intro e a f z _ h
  exact (dark e).no_flash room (rich.pen e) le h f

theorem expired (ready : p.Ready k) (room : Avg.Wide (k.w 0) U)
    (dark : ∀ e, Dark (p.stave.wing e) U) : Expired p.stave U :=
  fun e _ _ h hx => ready.not_face_of_dark room (dark e) hx h

theorem clean (ready : p.Ready k) (room : Avg.Wide (k.w 0) U)
    (smooth : ∀ e, Smooth (p.stave.wing e) U) {x} (hx : x ∈ U) : p.Clean x := by
  obtain ⟨_, rich, _⟩ := ready.footing
  rintro e z a rfl f
  obtain ⟨_, delta⟩ := ready.lamp f
  have hs := f.illum
  have lit := (rich.pen e).aperture.light (lt_of_lt_of_le (by norm_num) hs.canvas)
  apply le_trans (by norm_num : (2:K)/5 ≤ 0.94)
  exact le_of_not_ge fun h =>
    smooth e a (lit.symm ▸ one_pos)
      (lt_of_lt_of_le (by norm_num) hs.shine)
      (lt_of_lt_of_le (by norm_num) hs.canvas)
      h ((D.Scope.Room.eq room delta).mp hx)

end Pen.Snap.Ready

namespace Room.Marshal.Docket.Ready

variable [Request] [Design] [Forecast] [Zoom] [Pen.Press] [Pen.Chief]
  [Stave.Theory] [CouponTheory]
  {d : Docket} {s : Crown.Stand} {a : Year.Cell} {U : Set K4} {v : K}

theorem secure (h : d.Ready) (ha : a ∈ d.cells s)
    (wide : Avg.Wide d.top U)
    (central : ∀ e, Fenced ((d.stave s a v).wing e) U) :
    (d.snap v s a).Stable U :=
  (h.snap v ha).stable_of_fenced (D.Scope.Room.mono wide (Roster.Valid.snap_width h.toValid _ _))
    central

theorem black (h : d.Ready) (ha : a ∈ d.cells s)
    (wide : Avg.Wide d.top U)
    (central : ∀ e, Dark ((d.stave s a v).wing e) U) :
    Black (d.stave s a v) U :=
  (h.snap v ha).black (D.Scope.Room.mono wide (Roster.Valid.snap_width h.toValid _ _))
    central

theorem expired (h : d.Ready) (ha : a ∈ d.cells s)
    (wide : Avg.Wide d.top U)
    (central : ∀ e, Dark ((d.stave s a v).wing e) U) :
    Expired (d.stave s a v) U :=
  (h.snap v ha).expired (D.Scope.Room.mono wide (Roster.Valid.snap_width h.toValid _ _))
    central

theorem clean (h : d.Ready) (ha : a ∈ d.cells s)
    (wide : Avg.Wide d.top U)
    (central : ∀ e, Smooth ((d.stave s a v).wing e) U) {x} (hx : x ∈ U) :
    (d.snap v s a).Clean x :=
  (h.snap v ha).clean (D.Scope.Room.mono wide (Roster.Valid.snap_width h.toValid _ _))
    central hx

theorem secure' (h : d.Ready) (ha : a ∈ d.cells s)
    (wide : Avg.Wide (d.year s).B0 U)
    (central : ∀ e, Fenced ((d.stave s a v).wing e) U) :
    (d.snap v s a).Stable U :=
  (h.snap v ha).stable_of_fenced (D.Scope.Room.mono wide ((d.year s).width_bounds _ _).1)
    central

theorem black' (h : d.Ready) (ha : a ∈ d.cells s)
    (wide : Avg.Wide (d.year s).B0 U)
    (central : ∀ e, Dark ((d.stave s a v).wing e) U) :
    Black (d.stave s a v) U :=
  (h.snap v ha).black (D.Scope.Room.mono wide ((d.year s).width_bounds _ _).1)
    central

theorem expired' (h : d.Ready) (ha : a ∈ d.cells s)
    (wide : Avg.Wide (d.year s).B0 U)
    (central : ∀ e, Dark ((d.stave s a v).wing e) U) :
    Expired (d.stave s a v) U :=
  (h.snap v ha).expired (D.Scope.Room.mono wide ((d.year s).width_bounds _ _).1)
    central

theorem clean' (h : d.Ready) (ha : a ∈ d.cells s)
    (wide : Avg.Wide (d.year s).B0 U)
    (central : ∀ e, Smooth ((d.stave s a v).wing e) U) {x} (hx : x ∈ U) :
    (d.snap v s a).Clean x :=
  (h.snap v ha).clean (D.Scope.Room.mono wide ((d.year s).width_bounds _ _).1)
    central hx

end Room.Marshal.Docket.Ready

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
