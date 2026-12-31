module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutCore
public import OAI.NumberTheory.Langlands.CostWindow

/-!
# Height and observation on untyped arrays

Notation `h.cut X`, `W.cut X`, etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections.Packet
open scoped ENNReal

namespace RawPP.Height

variable {S : PP Mat}

/-- Height on a cut. -/
def cut (h : S.Height) : Cut S → ℝ≥0∞ :=
  Cut.lift fun _ p => h p

/-- Constant predicate for this height. -/
def Flat (h : S.Height) (X : Cut S) : Prop := h.cut X = 0

/-- Constant interval for this height. -/
def FlatI (h : S.Height) (I : Ivl S) : Prop := h.Flat I.lo ∧ h.Flat I.hi

end RawPP.Height

variable {R : Type} [AddCommGroup R] [PartialOrder R] [Mul R]
  {S T : RankPP Mat R}

namespace Obs

variable (o : Obs S T)

/-- Observe an untyped cut. -/
def cut : Cut S → Cut T :=
  Cut.lift fun e p => Cut.place e (o.sp p)

@[simp] theorem cut_place {a : Mat} (e : Frame a) (p : S.pred a) :
    o.cut (Cut.place e p) = Cut.place e (o.sp p) := by
  rw [cut, Cut.lift_place]
  intro a b e f h p
  dsimp only
  symm
  apply Cut.eq_of_le_of_rk_ge
  · rw [← Cut.place_expand h (o.sp p), Cut.place_le_place]
    exact o.inc _ le_rfl
  · rw [Cut.rk_place, Cut.rk_place, o.len, o.len,
      ← Cut.rk_place f, Cut.place_expand h, Cut.rk_place]

@[simp] theorem rk_cut (X : Cut S) : (o.cut X).rk = o.scale * X.rk := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  rw [cut_place, Cut.rk_place, Cut.rk_place, o.len]

private theorem map_id {S : PP Mat} {a : Mat} (p : S.pred a) :
    S.map (aid _) p = p := by
  rw [S.eq_iff]
  simp [S.model.mem_map]

theorem cut_mono : Monotone o.cut := by
  intro X Y
  obtain ⟨a, e, p, q, rfl, rfl⟩ := X.exists_joint Y
  rw [cut_place, cut_place, Cut.place_le_place, Cut.place_le_place]
  intro h
  rw [← map_id p] at h
  have h' := o.inc _ h
  rwa [map_id] at h'

/-- Observe interval endpoints. -/
def interval (I : Ivl S) : Ivl T := ⟨o.cut I.lo, o.cut I.hi, o.cut_mono I.le⟩

@[simp] theorem interval_lo (I : Ivl S) : (o.interval I).lo = o.cut I.lo := rfl
@[simp] theorem interval_hi (I : Ivl S) : (o.interval I).hi = o.cut I.hi := rfl

/-- Gap of observations. -/
def cutGap (X Y : Cut S) : R := (o.cut X).gap (o.cut Y)

/-- Bonus (intersection excess). -/
def cutBonus (X Y : Cut S) : R :=
  (o.cut X ⊓ o.cut Y).rk - (o.cut (X ⊓ Y)).rk

end Obs
end OAI.NumberTheory.Langlands
