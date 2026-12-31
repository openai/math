module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stabilize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Roll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Cash
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.StabilizeBasic
import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Printing normalized unit cuts on a given placed word
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter
open scoped Topology NNReal ENNReal

namespace Duet
variable {K : WordKit} {w : Word} (T : K.Stabilization) (h : K.Height) (e : w.Placement)

/-- Normalized copy as unit cut (key zero). -/
def dot (x : Row K w) : Cut T.space := Cut.place (.single 0) (T.put e x)

/-- Raw word can match bid price if allowed a penalty for missing part of X
instead of the hard covering constraint. -/
def Ticket (X : Cut T.space) : Prop :=
  ∀ {d a : ℝ}, 0 ≤ d → 0 ≤ a → ∀ ε : ℝ, 0 < ε → ∃ (x : Row K w) (c : ℝ),
    Pays (h w x) c ∧
    c + d * (dot T e x).rk + a * X.gap (dot T e x) ≤ (T.gauge h).bid d X + ε

/-- Raw approximants on this word for a specific target (which needn't
itself come from a raw predicate). -/
def Prints (P : Row K w → Prop) (X : Cut T.space) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x, P x ∧ dist (dot T e x) X ≤ ε ∧ Pays (h w x) (c + ε)

/-- At stated stabilized cost (if finite). -/
def Press (X : Cut T.space) : Prop :=
  (T.gauge h).Paid X → Prints T h e (fun _ => True) X ((T.gauge h).cash X)

theorem dot_top : dot T e ⊤ = Cut.unit := by
  rw [dot, RawPP.Hom.app_top]; rfl

variable (x y : Row K w)

theorem dot_meet : dot T e (x ⊓ y) = dot T e x ⊓ dot T e y := by
  rw [dot, RawPP.Hom.app_inf, Cut.place_inf]; rfl

theorem dot_join : dot T e (x ⊔ y) = dot T e x ⊔ dot T e y := by
  rw [dot, RawPP.Hom.app_sup, Cut.place_sup]; rfl

theorem dot_mono : Monotone (dot T e) := by
  intro _ _ k
  rw [← inf_eq_left, ← dot_meet, inf_eq_left.mpr k]

theorem dot_le : dot T e x ≤ Cut.unit := (dot_mono T e le_top).trans_eq (dot_top ..)

theorem dot_rk : (dot T e x).rk = (K.sys w).len x := by
  rw [dot, Cut.rk_place, T.len_put]

theorem dot_dist : dist (dot T e x) (dot T e y) = dist x y := by
  rw [dot, dot, Cut.dist_place, T.dist_put]

theorem dot_cyl {u : Word} (f : u.Ar w) (z : Row K u) :
    dot T e (K.cyl f z) = dot T (e.pull f) z := by
  rw [dot, T.put_cyl]; rfl

theorem dot_upper : (T.gauge h).cut (dot T e x) ≤ h w x := by
  rw [dot, RawPP.Height.cut_place]
  exact T.upper ..

theorem dot_flat (k : h w x = 0) : (T.gauge h).Flat (dot T e x) :=
  le_antisymm ((dot_upper ..).trans_eq k) bot_le

theorem dot_smul (g : Sym) : g • dot T e x = dot T (g • e) x := by
  rw [dot, Cut.smul_place, T.smul_put, dot]
  have s : g • Frame.single 0 = Frame.single (Key.rename g 0) := Frame.ext fun _ => rfl
  rw [s, map_zero]

theorem dot_support : Supports e.range (dot T e x) := by
  intro g hg
  rw [dot_smul, e.supports g hg]

variable {h x} {c : ℝ}

theorem Pays.atDot (p : Pays (h w x) c) : Pays ((T.gauge h).cut (dot T e x)) c :=
  p.sub (dot_upper ..)

theorem Pays.paid (p : Pays (h w x) c) : (T.gauge h).Paid (dot T e x) :=
  (T.gauge h).paid_of_le (p.atDot T e).le

theorem Pays.cash (p : Pays (h w x) c) : (T.gauge h).cash (dot T e x) ≤ c :=
  (p.atDot T e).toReal_le

end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
