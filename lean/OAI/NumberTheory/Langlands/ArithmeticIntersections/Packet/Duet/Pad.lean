module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Dot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Placement
public import OAI.NumberTheory.Langlands.PacketSplit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftPassive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis

/-!
# Passive cap at an independent placement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set
open scoped ENNReal

namespace Duet
variable {K : WordKit} {u v : Word} {h : K.Height}
variable {T : K.Stabilization} {i : u.Placement} {j : v.Placement}

theorem meet_tensor {S : Space} {X Y : Cut S} (x : X ≤ Cut.unit) (y : Y ≤ Cut.unit) :
    X ⊓ Y = X ⊗ᵤ Y := by
  have d : DirectKeys {0} {0} := by
    rintro ⟨_, _⟩ ⟨a, b⟩ ⟨_, _⟩ ⟨c, e⟩ _
    simp at a b c e
    subst_vars; rfl
  have eq := Cut.inf_tensor_inf_of (Cut.le_unit.mp x) Cut.in_unit Cut.in_unit (Cut.le_unit.mp y) d
  rw [inf_eq_left.mpr x, inf_eq_right.mpr y, Cut.tensor_unit, Cut.unit_tensor] at eq
  exact eq.symm

theorem off (i : u.Placement) (v : Word) : ∃ j : v.Placement, Disjoint i.range j.range := by
  obtain ⟨p, rfl⟩ := i.extend (u.inl v)
  refine ⟨p.pull (u.inr v), disjoint_left.mpr ?_⟩
  rintro _ ⟨a, rfl⟩ ⟨b, eq⟩
  have : Sum.inr b = Sum.inl a := p.injective eq
  contradiction

theorem active_apart (d : Disjoint i.range j.range) {X : Cut T.space}
    (s : Supports i.range X) (y : Row K v) :
    Apart (dot T j y) X := ⟨_, _, j.local_range, i.local_range, dot_support T j y, s, d.symm⟩

theorem dot_bare (x : Row K u) : (dot T i x).Bare :=
  Cut.bare_unit.of_le (dot_le ..)

theorem dot_bot : dot T i ⊥ = ⊥ := by
  rw [dot, RawPP.Hom.app_bot]
  simp

theorem dot_miss (x y : Row K u) : (dot T i x).gap (dot T i y) = miss x y := by
  rw [Cut.gap_def, ← dot_meet, dot_rk, dot_rk]
  rfl

namespace Cap

variable (C : Cap h v)
variable (T) (j) in
theorem dot_split : (T.gauge h).Split (dot T j C.cell) := by
  obtain ⟨z, f, dis, eq⟩ := C.split
  refine (T.gauge h).split_unit.of_slice (dot_flat _ _ _ _ C.flat)
    ⟨dot T j z, dot_flat _ _ _ _ f, ?_, ?_⟩
  · rw [← dot_join, eq, dot_top]
  · rw [disjoint_iff, ← dot_meet, dis.eq_bot, dot_bot]

theorem dot_pad (d : Disjoint i.range j.range) (x : Row K u) :
    dot T (i.pair j d) (C.pad x) = dot T i x ⊓ dot T j C.cell := by
  rw [pad, dot_meet, dot_cyl, dot_cyl]
  rfl

variable {X : Cut T.space}

theorem pad_rk (d : Disjoint i.range j.range) (s : Supports i.range X) (b : X ≤ Cut.unit) :
    (X ⊓ dot T j C.cell).rk = X.rk * C.scale := by
  rw [meet_tensor b (dot_le ..), Cut.rk_tensor (dot_bare _) (active_apart d s _), dot_rk]

theorem size_pad (T : K.Stabilization) (i : u.Placement) (x : Row K u) :
    size (C.pad x) = size x * C.scale := by
  obtain ⟨j, d⟩ := off i v
  rw [size, size, ← dot_rk T (i.pair j d), C.dot_pad,
    C.pad_rk d (dot_support T i x) (dot_le ..), dot_rk]

theorem pad_cash (d : Disjoint i.range j.range) (s : Supports i.range X) (b : X ≤ Cut.unit) :
    (T.gauge h).cash (X ⊓ dot T j C.cell) = C.scale * (T.gauge h).cash X := by
  rw [meet_tensor b (dot_le ..), Space.Gauge.cash,
    (T.gauge h).cut_tensor (C.dot_split T j) (dot_bare _) (active_apart d s _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Cut.rk_nonneg _), dot_rk]
  rfl

theorem pad_soft (d : Disjoint i.range j.range) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : Row K u) :
    (T.gauge h).soft a b (dot T (i.pair j d) (C.pad x)) =
      C.scale * (T.gauge h).soft a b (dot T i x) := by
  rw [C.dot_pad, meet_tensor (dot_le ..) (dot_le ..),
    (T.gauge h).soft_tensor ha hb (C.dot_split T j) (dot_bare _)
      (active_apart d (dot_support T i x) _), dot_rk]

end Cap
end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
