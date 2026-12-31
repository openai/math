module

public import OAI.Geometry.PlaneColoring.Angular.Zones
public import OAI.Geometry.PlaneColoring.Angular.SweepHypotheses

/-! Open cell on each side of a gap; piecewise constant and regular. -/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD
open Filter _root_.Topology Set

theorem cell_open (i : SlotId) (side : Bool) :
    cell (openGap i) side = i := by
  revert i side; decide

theorem isOpen_open (i : SlotId) : isOpenGap (openGap i) := by
  revert i; decide

theorem open_cell (d : GapI) (side : Bool) (h : isOpenGap d) :
    openGap (cell d side) = d := by
  revert d side; decide

theorem nudge_go (g : GI) (a : Ang) (side : Bool) (e : ℝ) :
    nudge a (side ^^ g.rev) e = go g a (if side then e else -e) := by
  cases h : g.rev <;> cases side <;> simp [nudge, go, Frame.sgn, h]

private theorem diff_small (g : GI) (b : Ang) (side : Bool) (e : ℝ) (he : e ∈ Ioo (0:ℝ) 1) :
    diff g b (go g b (if side then e else -e)) = (if side then 1 else 11) := by
  cases side with
  | true => exact (diff_one ..).mpr ⟨_, he, rfl⟩
  | false =>
    have : diff g (go g b (-e)) b = 1 := by
      rw [diff_one]
      exact ⟨_, he, by rw [← go_add, neg_add_cancel, go_zero]⟩
    change diff g b (go g b (-e)) = 11
    rw [diff_swap, this]
    rfl

private theorem exact_cell (i : SlotId) (hi : i.valid) (side : Bool) (d : GapI)
    (h : feasible (exactGap i) (if side then 1 else 11) d) :
    d = openGap (cell (exactGap i) side) := by
  revert i side d; decide

theorem nudge_diff (g : GI) (a b : Ang) (side : Bool) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      diff g a (nudge b (side ^^ g.rev) e) = openGap (cell (diff g a b) side) := by
  simp only [nudge_go]
  obtain ⟨i, hi, h|h⟩ := gap_cases _ (diff_valid g a b)
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with e he
    rw [h]
    have hf := diff_feasible g a b (go g b (if side then e else -e))
    rw [h, diff_small _ _ _ _ he] at hf
    exact exact_cell _ hi _ _ hf
  · rw [h, cell_open]
    obtain ⟨x, ⟨h1,h2⟩, rfl⟩ := (diff_open _ _ _ hi).mp h
    have hpos : 0 < min x (1-x) := lt_min h1 (sub_pos.mpr h2)
    filter_upwards [Ioo_mem_nhdsGT hpos] with e he
    rw [← go_add, diff_open _ _ _ hi]
    refine ⟨_, ?_, rfl⟩
    obtain ⟨_, he'⟩ := he
    obtain ⟨_, _⟩ := lt_min_iff.mp he'
    split <;> constructor <;> linarith

variable {H : Cover}

theorem RegularKey.of_settles {K : Type} {s : Score H} {rev : Bool} {f : Ang → Bool → K}
    (h : ∀ a side, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ u, f (nudge a (side ^^ rev) e) u = f a side) :
    RegularKey s rev f := by
  intro t
  refine .of_forall fun _ => ?_
  have hev := (h t rev).and (h t (!rev))
  rw [show (rev ^^ rev) = false from by cases rev <;> rfl,
      show ((!rev) ^^ rev) = true from by cases rev <;> rfl] at hev
  obtain ⟨d, hd, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have near : ∀ᶠ x in 𝓝 t,
      (x < t → ∀ u, f x u = f t rev) ∧ (t < x → ∀ u, f x u = f t (!rev)) := by
    change 0 < d at hd
    have nh : Ioo (t-d) (t+d) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [nh] with x hx
    obtain ⟨_,_⟩ := hx
    constructor <;> intro hxt
    · have he : t-x ∈ Ioo 0 d := ⟨by linarith, by linarith⟩
      simpa [nudge, ← AddCircle.coe_add] using (hs he).1
    · have he : x-t ∈ Ioo 0 d := ⟨by linarith, by linarith⟩
      simpa [nudge, ← AddCircle.coe_add] using (hs he).2
  refine (near.prod_nhds near).mono ?_
  rintro ⟨x,y⟩ ⟨⟨xl,xr⟩,⟨yl,yr⟩⟩ xy (yt|tx) _
  · change y ≤ t at yt
    rw [xl (xy.trans_le yt)]
    rcases yt.lt_or_eq with lt|rfl
    · exact (yl lt _).symm
    · rfl
  · change t ≤ x at tx
    rw [yr (tx.trans_lt xy)]
    rcases tx.lt_or_eq with lt|rfl
    · exact xr lt _
    · rfl

theorem regular_cell (s : Score H) (g : GI) (a : Ang) :
    RegularKey s g.rev (fun b side => cell (diff g a b) side) :=
  .of_settles fun b side => (nudge_diff g a b side).mono fun _ h u => by rw [h, cell_open]

variable {K A M : Type}

namespace Params
variable (p : Params K A M)

theorem isOpen_openZone (k : K) (c : Cells) :
    p.isOpenZone k (p.openZone k c) := by
  unfold isOpenZone openZone
  cases p.useA k <;> cases p.useB k <;> simp [isOpen_open]

theorem cells_open_cells (k : K) (z : Zone) (side u : Bool) :
    p.cells k (p.openZone k (p.cells k z side)) u = p.cells k z side := by
  unfold cells openZone
  cases p.useA k <;> cases p.useB k <;> simp [cell_open]

end Params

namespace Setup
variable {s : Score H} (w : Setup s K A M)

theorem nudge_zone (c : w.Config) (a : Ang) (side : Bool) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      w.zone (w.key c) (w.read c (nudge a (side ^^ (w.ambient c).rev) e)) =
      w.openZone (w.key c) (w.cells (w.key c) (w.zone (w.key c) (w.read c a)) side) := by
  filter_upwards [nudge_diff (w.ambient c) (w.pinA c) a side,
                  nudge_diff (w.ambient c) (w.pinB c) a side] with e ha hb
  rw [w.zone_ok, w.zone_ok, Params.openZone, Params.cells, ha, hb]
  cases w.useA (w.key c) <;> cases w.useB (w.key c) <;> rfl

theorem regular_cells (c : w.Config) :
    RegularKey s (w.ambient c).rev
      (fun a side => w.cells (w.key c) (w.zone (w.key c) (w.read c a)) side) :=
  .of_settles fun a side => (w.nudge_zone c a side).mono fun _ h _ => by
    rw [h, Params.cells_open_cells]

theorem open_cells_read (c : w.Config) (a : Ang) (side : Bool)
    (h : w.isOpenZone (w.key c) (w.zone (w.key c) (w.read c a))) :
    w.openZone (w.key c) (w.cells (w.key c) (w.zone (w.key c) (w.read c a)) side) =
    w.zone (w.key c) (w.read c a) := by
  rw [w.zone_ok] at h ⊢
  rw [Params.isOpenZone, Bool.and_eq_true] at h
  rw [Params.openZone, Params.cells, Zone.mk.injEq]
  obtain ⟨ha,hb⟩ := h
  constructor
  · cases e : w.useA (w.key c)
    · rfl
    · exact open_cell (diff (w.ambient c) (w.pinA c) a) side (by simpa [e] using ha)
  · cases e : w.useB (w.key c)
    · rfl
    · exact open_cell (diff (w.ambient c) (w.pinB c) a) side (by simpa [e] using hb)

end Setup
end OAI.Geometry.PlaneColoring.Angular
