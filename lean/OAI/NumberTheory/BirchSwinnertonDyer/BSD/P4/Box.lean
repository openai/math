module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellStamp

/-!
# Beads in family windows

A fixed bead specification at an axis of a window gives a tray with
leg cut. Evaluated at nominal background leg twist this gives boxes
with bead addresses. This holds uniformly in all light windows.

`Bead.hub` is the universal unary window, on the minimal constant
budget. It steps to each such choice of axis. Its own trays/boxes are
also given with literally the supplied word (avoiding reaxising unit).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat Log LegTwist

variable (C : Context)

namespace Bead

/-- Unary hub with minimal supports. -/
abbrev hub : WX C where
  α := C.model.axes
  I := Unit
  b := Budget.basic 0
  B x := {
    k := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim ..⟩
    s := C.model.pool x
    mem := fun _ => C.model.mem_pool x }
  allows x := ⟨fun _ => x.2, fun _ => Set.Subset.rfl⟩

theorem hub_light : (hub C).b.Light := Budget.light_basic _

@[simp] theorem hub_k (x : C.model.axes) (i) :
    (hub C).k x i = (x : ℝ) := rfl

@[simp] theorem hub_range (x : C.model.axes) :
    (hub C).range x = {(x : ℝ)} :=
  Set.range_const

@[simp] theorem hub_support (x : C.model.axes) :
    (hub C).support x = C.model.pool x := rfl

end Bead

open Bead

variable {C}

namespace WX

variable (W : WX C) (h : W.b.Light) (r : W.I) (s : Spec) (w : Wrd Unit)

/-- Window axis as a model axis. -/
@[instance_reducible]
def beadX (i : W.α) : C.model.axes := ⟨W.k i r, (W.allows i).mem r⟩

@[simp] theorem coe_beadX (i) : (W.beadX r i : ℝ) = W.k i r := rfl

/-- Family of beads in a window. -/
@[instance_reducible]
def beadAt (i : W.α) : Bead C := s.on C (W.beadX r i)

@[simp] theorem beadAt_spec (i) : (W.beadAt r s i).toSpec = s := rfl
@[simp] theorem beadAt_x (i) : (W.beadAt r s i).x = W.beadX r i := rfl

theorem beadAt_mem (i) : ((W.beadAt r s i).x : ℝ) ∈ W.range i := ⟨r, rfl⟩

theorem beadAt_support (i) : (W.beadAt r s i).support ⊆ W.support i := (W.allows i).pool r

/-- Step from the hub, at the given axis. -/
@[instance_reducible]
def beadStep : (hub C).Step W where
  r := W.beadX r
  e := ⟨fun _ => r, fun _ _ _ => Subsingleton.elim ..⟩
  sub i := ⟨(W.allows i).pool r, fun _ => rfl⟩
  linLe := h.linLe_iff.mpr (.const _ (Bound.scale 0 * (1 + |(0 : ℝ)|)))

@[simp] theorem beadStep_r : (W.beadStep h r).r = W.beadX r := rfl
@[simp] theorem beadStep_e (u) : (W.beadStep h r).e u = r := rfl

@[simp] theorem beadX_hub (x) :
    (hub C).beadX () x = x := rfl

@[simp] theorem beadAt_hub (x) :
    (hub C).beadAt () s x = s.on C x := rfl

theorem Covers.exists_beadAt {W : WX C} {B : Bead C} {i : W.α}
    (h : W.Covers {(B.x : ℝ)} i) :
    ∃ r, W.beadAt r B.toSpec i = B := by
  obtain ⟨r, hr⟩ := h.subset (Set.mem_singleton (B.x : ℝ))
  exact ⟨r, Bead.ext rfl rfl (Subtype.ext hr)⟩

/-- Bead cutting leg. -/
@[instance_reducible]
def beadCut (τ : ℕ := 1) : Cut W.T :=
  ⟨oneLeg r (ClosedLeg.const h (τ • s.leg)),
    map_nonneg _ (map_nonneg _ (nsmul_nonneg s.leg_pos.le _))⟩

theorem coe_beadCut (τ) :
    (W.beadCut h r s τ).val = oneLeg r (ClosedLeg.const h (τ • s.leg)) := rfl

theorem coe_beadCut_one :
    (W.beadCut h r s).val = oneLeg r (ClosedLeg.const h s.leg) := by
  rw [coe_beadCut, one_smul]

theorem stamp_beadCut (τ i) :
    (W.stamp i).cut (W.beadCut h r s τ) = (W.beadAt r s i).cut τ :=
  Subtype.ext (stamp_oneLeg ..)

/-- Nominal background. -/
def beadBase (L : Leg) : W.T :=
  base W.ref + oneLeg r (ClosedLeg.const h L)

@[simp] theorem beadBase_zero :
    W.beadBase h r 0 = base W.ref := by simp [beadBase]

theorem beadBase_neg :
    W.beadBase h r (-s.leg) = base W.ref - (W.beadCut h r s).val := by
  rw [beadBase, map_neg, map_neg, ← sub_eq_add_neg, coe_beadCut_one]

theorem stamp_beadBase (L i) :
    W.stamp i (W.beadBase h r L) = base C.R.ref + oneLeg (W.k i r) L := by
  rw [beadBase, TMap.add, stamp_base, stamp_oneLeg]; rfl

/-- Tray for a bead supported at the given axis. -/
@[instance_reducible]
def beadTray (τ : ℕ := 1) : W.Tray where
  w _ := w.reaxis fun _ => r
  ps := [W.beadCut h r s τ]

theorem beadTray_valid (τ) :
    W.Valid (W.beadTray h r s w τ).w :=
  C.model.valid h W.allows (.const ..)

/-- Box for a bead without extra background. -/
@[instance_reducible]
def beadBox (τ : ℕ := 1) : W.Box :=
  (W.beadTray h r s w τ).box (base W.ref)

theorem beadTray_addr (τ) {d L} (hd : d = W.beadBase h r L) (i) :
    ((W.beadTray h r s w τ).box d).addr i = (W.beadAt r s i).cell w τ L := by
  subst d
  refine TCell.ext (WW.reaxis_reaxis ..) ?_ (W.stamp_beadBase ..)
  exact congrArg (fun c => ({c} : Multiset _)) (W.stamp_beadCut ..)

theorem beadBox_addr (τ i) :
    (W.beadBox h r s w τ).addr i = (W.beadAt r s i).cell w τ :=
  W.beadTray_addr h r s w τ (W.beadBase_zero ..).symm i

namespace Step

variable {W} {V : WX C} (t : W.Step V) (k : V.b.Light)

theorem tm_beadCut (τ) :
    t.tm.cut (W.beadCut h r s τ) = V.beadCut k (t.e r) s τ :=
  Subtype.ext (t.tm_oneLeg ..)

theorem tm_beadBase (L) :
    t.tm (W.beadBase h r L) = V.beadBase k (t.e r) L := by
  rw [beadBase, TMap.add, tm_base, tm_oneLeg]; rfl

theorem match_beadTray (τ) :
    t.MatchTray (W.beadTray h r s w τ) (V.beadTray k (t.e r) s w τ) where
  w := funext fun _ => WW.reaxis_reaxis ..
  ps := List.Perm.of_eq (congrArg (fun c => [c]) (t.tm_beadCut ..))

theorem match_beadBox (τ) :
    t.MatchBox (W.beadBox h r s w τ) (V.beadBox k (t.e r) s w τ) :=
  (t.match_beadTray h r s w k τ).box (t.tm_base)

end Step
end WX

variable (C)

namespace Bead

/-- Hub cut. -/
abbrev hubCut (s : Spec) (τ : ℕ := 1) : Cut (hub C).T :=
  (hub C).beadCut (hub_light C) () s τ

/-- Hub nominal background. -/
abbrev hubBase (L : Leg) : (hub C).T := (hub C).beadBase (hub_light C) () L

variable (s : Spec) (w : Wrd Unit)

/-- Tray on the hub with literally the supplied word. -/
@[instance_reducible]
def tray (τ : ℕ := 1) : (hub C).Tray where
  w _ := w
  ps := [hubCut C s τ]

/-- Hub box without extra background. -/
@[instance_reducible]
def box (τ : ℕ := 1) : (hub C).Box :=
  (tray C s w τ).box (base (hub C).ref)

theorem tray_eq (τ) :
    tray C s w τ = (hub C).beadTray (hub_light C) () s w τ :=
  WX.Tray.ext (funext fun _ => (WW.reaxis_id w).symm) rfl

theorem tray_addr (τ) {d L} (hd : d = hubBase C L) (x) :
    ((tray C s w τ).box d).addr x = (s.on C x).cell w τ L := by
  rw [tray_eq]; exact (hub C).beadTray_addr _ () s w τ hd x

theorem box_addr (τ x) :
    (box C s w τ).addr x = (s.on C x).cell w τ :=
  tray_addr _ _ _ _ ((hub C).beadBase_zero ..).symm _

theorem hub_valid : (hub C).Valid (fun _ => w) :=
  C.model.valid (hub_light C) (hub C).allows (.const ..)

end Bead

variable {C}

namespace WX

variable (W : WX C) (h : W.b.Light) (r : W.I) (s : Spec) (w : Wrd Unit)

theorem beadStep_hubCut (τ) :
    (W.beadStep h r).tm.cut (hubCut C s τ) = W.beadCut h r s τ :=
  (W.beadStep h r).tm_beadCut ..

theorem beadStep_hubBase (L) :
    (W.beadStep h r).tm (hubBase C L) = W.beadBase h r L :=
  (W.beadStep h r).tm_beadBase ..

theorem match_beadTray (τ) :
    (W.beadStep h r).MatchTray (tray C s w τ) (W.beadTray h r s w τ) := by
  rw [tray_eq]
  exact (W.beadStep h r).match_beadTray ..

theorem match_beadBox (τ) :
    (W.beadStep h r).MatchBox (box C s w τ) (W.beadBox h r s w τ) :=
  (W.match_beadTray h r s w τ).box (W.beadStep h r).tm_base

theorem ext_of_single_cut (i : W.α) (hone : Subsingleton W.α) {x y : W.Box} {p}
    (hp : y.ps = [p]) (ha : x.addr i = y.addr i) : x = y := by
  obtain ⟨hw,hps,hd⟩ := TCell.ext_iff.mp ha
  have hw' : x.w = y.w := by
    funext j; rw [hone.elim j i]; exact WW.reaxis_injective (W.k i) hw
  have he : x.ps.Perm y.ps := Multiset.coe_eq_coe.mp
    (Multiset.map_injective (W.stamp_cut_injective i hone) hps)
  have hps' : x.ps = y.ps := by simpa [hp] using he
  exact Box.ext hw' hps' (W.stamp_injective i hone hd)

/-- A box seeing this address in a singleton cover is of bead form. -/
theorem eq_bead_of_cover {i : W.α} {B : Bead C} (hc : W.Covers {(B.x : ℝ)} i)
    {x : W.Box} {w τ L} (ha : x.addr i = B.cell w τ L) :
    ∃ r, W.beadAt r B.toSpec i = B ∧
      x = (W.beadTray h r B.toSpec w τ).box (W.beadBase h r L) := by
  obtain ⟨r, hr⟩ := hc.exists_beadAt
  refine ⟨r,hr,W.ext_of_single_cut i hc.one rfl ?_⟩
  rw [ha, beadTray_addr _ _ _ _ _ _ rfl, hr]

end WX

namespace Bead

theorem cell_fits (B : Bead C) (w τ L) :
    (B.cell w τ L).Fits C.R.ref {(B.x : ℝ)} := by
  obtain ⟨s,x⟩ := B
  rw [show (⟨s,x⟩ : Bead C) = s.on C x from rfl, ← tray_addr C s w τ rfl x]
  rw [Spec.on_x, ← hub_range]; exact WX.Box.fits ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
