module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetBasic

/-!
# Tube domains for estimates

A drum keeps fixed the *largest* tube, where the smooth fields live.
An element of `d.Time` specifies a prefix (possibly of length zero).
The indices are never quotiented. The order `s ≤ t` means *eventual*
`s.val ≤ t.val`, so `s ≤ t ∧ t ≤ s` needn't imply `s = t`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open Set SmoothBranching.Ultra

structure Drum where
  tube : Hy Tube
  top : Hy ℝ
  pos : ∀ [UIdx], 0 < top
  good : ∀ [UIdx], tube.Good top

namespace Drum
open SmoothBranching

variable (d : Drum)

def zone : Zone where
  set := d.tube.dom d.top
  nonempty := d.good.nonempty
  compact := fun [_] => d.tube.isCompact_dom
  dense := fun [_] => (d.good.closure_core d.pos).ge.trans
    (closure_mono (d.tube.isOpen_core.subset_interior_iff.mpr d.tube.core_subset))

structure Time where
  val : Hy ℝ
  mem : ∀ [UIdx], val ∈ Icc 0 d.top

instance : Zero d.Time := ⟨⟨0, d.good.zero_mem⟩⟩

def last : d.Time := ⟨d.top, d.good.top_mem⟩

def clip (t : Hy ℝ) : d.Time :=
  ⟨max 0 (min t d.top), ⟨le_max_left _ _, max_le d.pos.le (min_le_right _ _)⟩⟩

@[simp] lemma zero_val [UIdx] : (0 : d.Time).val = (0 : ℝ) := rfl

@[simp] lemma last_val [UIdx] : d.last.val = (d.top : ℝ) := rfl

lemma clip_eq (t : Hy ℝ) [UIdx] (ht : t ∈ Icc 0 d.top) :
    (d.clip @t).val = (t : ℝ) := by
  simp only [clip, min_eq_left ht.2, max_eq_right ht.1]

namespace Time

variable {d} {r s t : d.Time}

instance : Preorder d.Time where
  le s t := Ev (s.val ≤ t.val)
  le_refl _ := Ev.of_forall le_rfl
  le_trans _ _ _ h g := (Ev.and h g).mono fun h => h.1.trans h.2

lemma le_iff : s ≤ t ↔ Ev (s.val ≤ t.val) := Iff.rfl

instance : Std.Total (α := d.Time) (· ≤ ·) :=
  ⟨fun _ _ => ev_or.mp (Ev.of_forall (le_total _ _))⟩

lemma lt_iff : s < t ↔ Ev (s.val < t.val) := by
  rw [lt_iff_le_not_ge, le_iff, le_iff, ← ev_not, ← ev_and]
  exact ⟨fun h => h.mono (fun h => lt_of_not_ge h.2), fun h => h.mono (fun h => ⟨h.le, not_le_of_gt h⟩)⟩

lemma nonneg (t : d.Time) : 0 ≤ t := le_iff.mpr (Ev.of_forall t.mem.1)

lemma le_last (t : d.Time) : t ≤ d.last := le_iff.mpr (Ev.of_forall t.mem.2)

lemma good (t : d.Time) [UIdx] : d.tube.Good t.val := d.good.mono t.mem

lemma dom_sub (t : d.Time) [UIdx] : d.tube.dom t.val ⊆ d.zone.set := d.tube.dom_mono t.mem.2

lemma face_sub (t : d.Time) [UIdx] : d.tube.face t.val ⊆ d.zone.set := d.tube.face_subset t.mem

end Time

/-! ### Distinguished coordinate fields -/

def jt : Jet d.zone ℝ :=
  Jet.of _ (fun z => z 0) (fun _ => (contDiff_apply ℝ ℝ 0).contDiffAt)

def jx : Jet d.zone ℝ :=
  Jet.of _ x (fun z => contDiffAt_x (d.good.x_lt z.2))

def jang : Jet d.zone (V 3) :=
  Jet.of _ ang (fun z => contDiffAt_ang (d.good.x_lt z.2))

@[simp] lemma jt_apply [UIdx] (z : d.zone.Loc) : d.jt z = z.val 0 := rfl

@[simp] lemma jx_apply [UIdx] (z : d.zone.Loc) : d.jx z = x z.val := rfl

@[simp] lemma jang_apply [UIdx] (z : d.zone.Loc) : d.jang z = ang z.val := rfl

end Drum

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
