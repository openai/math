module

public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Calculus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space

/-!
# Amplify a passive cut

Amplification of a cut on the unit into an interval `I`, i.e., cylinder
from the unit instead of from `I`. We typically do this for cuts apart
from `I`. Trace against any `x` in the interval, also apart from the passive cut,
is multiplicative. Thus distributivity rules that can be applied to these
combinations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open ArithmeticIntersections.Packet

variable {S : Space}

/-- Unit cylinder in an interval. -/
def amp (I : Ivl S) (x : Cut S) : Cut S := Ivl.unit.cyl I x

@[simp]
theorem amp_unit (I : Ivl S) : amp I Cut.unit = I.hi :=
  (Ivl.cyl_hi Ivl.unit I).trans (congrArg Ivl.hi (Ivl.unit_tensor I))

@[simp]
theorem amp_bot (I : Ivl S) : amp I ⊥ = I.lo :=
  (Ivl.cyl_lo Ivl.unit I).trans (congrArg Ivl.lo (Ivl.unit_tensor I))

theorem amp_eq (I : Ivl S) (x : Cut S) : amp I x = (I.hi ⊗ᵤ x) ⊔ I.lo := by
  rw [amp, ← I.rect_hi_left, Ivl.rect, Ivl.tensor_unit]

theorem amp_mono (I : Ivl S) : Monotone (amp I) :=
  Ivl.cyl_mono ..

/-- `x` is a passive cut: on the unit, apart from interval `I`. -/
structure Passive (I : Ivl S) (x : Cut S) : Prop where
  has : Ivl.unit.Has x
  d : Apart I x

namespace Passive

variable {I : Ivl S} {x y z w : Cut S}

theorem unit : Passive I Cut.unit :=
  ⟨Ivl.unit.has_hi, I.supported.unitK⟩

theorem sup (hx : Passive I x) (hy : Passive I y) : Passive I (x ⊔ y) :=
  ⟨hx.has.sup hy.has, hx.d.supK hy.d⟩

theorem inf (hx : Passive I x) (hy : Passive I y) : Passive I (x ⊓ y) :=
  ⟨hx.has.inf hy.has, hx.d.infK hy.d⟩

theorem mapped (hx : Passive I x) : I.Has (amp I x) := by
  have h := hx.has.cyl I
  rw [Ivl.unit_tensor] at h
  exact h

theorem map_sup (hx : Passive I x) (hy : Passive I y) :
    amp I (x ⊔ y) = amp I x ⊔ amp I y :=
  Ivl.cyl_sup' _ (Ivl.bare_unit.has hx.has) (Ivl.bare_unit.has hy.has) hx.d hy.d

theorem map_inf (hx : Passive I x) (hy : Passive I y) :
    amp I (x ⊓ y) = amp I x ⊓ amp I y :=
  Ivl.cyl_inf' hx.has hy.has Ivl.bare_unit I.supported.unitK.ivlI hx.d hy.d

theorem map_gap (hx : Passive I x) (hy : Passive I y) :
    (amp I x).gap (amp I y) = x.gap y * I.rk :=
  Ivl.gap_cyl' hx.has hy.has Ivl.bare_unit I.supported.unitK.ivlI hx.d hy.d

theorem trace (hx : Passive I x) (hy : I.Has y) (dy : Apart y x) :
    Traces I (amp I x) x.rk y := by
  have d := (hx.d.symm.prod dy.symm).symm
  have du := d.supported_left.unitK (S := S.toMobilePP)
  have h := Ivl.size_rect hy hx.has Ivl.bare_unit (du.ivlI.prod d).symm
  rw [Ivl.rect_eq hy hx.has Ivl.bare_unit du.ivlI.symm.fst, Ivl.cyl_unit hy,
    Ivl.tensor_unit, Ivl.size_ivl] at h
  exact h

/-- Distribution against a passive join. -/
theorem inter_sup (hx : Passive I x) (hy : Passive I y) (hz : I.Has z)
    (dx : Apart z x) (dy : Apart z y) :
    z ⊓ amp I (x ⊔ y) = (z ⊓ amp I x) ⊔ (z ⊓ amp I y) := by
  have sup := (hx.sup hy).trace hz (dx.supK dy)
  have inf := (hx.inf hy).trace hz (dx.infK dy)
  rw [hx.map_sup hy] at sup ⊢
  rw [hx.map_inf hy] at inf
  exact (hx.trace hz dx).left_inf_sup_distrib (hy.trace hz dy) sup inf
    (Cut.rk_sup_add_rk_inf ..)

theorem self_le (hx : Passive I x) (hy : Passive I y) (hz : I.Has z) (hw : Passive I w)
    (dx : Apart z x) (dy : Apart z y) :
    spill (amp I x) (amp I y) (amp I w) z z ≤ (x ⊓ y).gap w * I.rk := by
  have sup := (hx.sup hy).trace hz (dx.supK dy)
  have inf := (hx.inf hy).trace hz (dx.infK dy)
  rw [hx.map_sup hy] at sup
  rw [hx.map_inf hy] at inf
  rw [← (hx.inf hy).map_gap hw, hx.map_inf hy]
  exact spill_self_le <| (hx.trace hz dx).left_sup_inf_distrib (hy.trace hz dy) sup inf
    (Cut.rk_sup_add_rk_inf ..)

theorem map_spill {D L M : Cut S} (hd : Passive I D) (hl : Passive I L)
    (hm : Passive I M) (hx : Passive I x) (hy : Passive I y) :
    spill (amp I D) (amp I L) (amp I M) (amp I x) (amp I y) =
      spill D L M x y * I.rk := by
  rw [spill, ← hx.map_sup hl, ← hd.map_inf (hx.sup hl), ← hy.map_sup hm]
  exact (hd.inf (hx.sup hl)).map_gap (hy.sup hm)

end Passive

end OAI.NumberTheory.Langlands.BlochKato.HoriPure
