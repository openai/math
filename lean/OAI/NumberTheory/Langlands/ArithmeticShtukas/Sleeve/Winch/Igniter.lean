module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Winch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bow.Bob
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.SquareMiss
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Firing a winch

The precision and Quick reading can be at full dial; transport them to
the smaller workspace used by the sweep.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications.Sweep _root_.CategoryTheory UpperHalfPlane

variable {X Y : Davit} {t : ℚ} {d : ℕ}
variable {c : Cable d X.dial Y.dial} {a : Bow X.Act} {b : Bow X.dial.C.triCat}
variable {m : Meter} {η g δ : ℝ} {k : ℕ} {π : X.dial.C ⟶ X.dial.C}

public theorem Winch.fires (w : Winch X Y t)
    (along : a.Along b X.enter) (dress : X.dial.Shows X.dial π c.r)
    (square : ∀ v, IsoArrow (b.β.app v) (π.h.map (c.α.app v)))
    (clutch : m.Clutches X.dial X.dial c.U.obj c.a c.offset c.r)
    (small : m.Small I c.a c.offset δ) (le : δ ≤ η)
    (q : ∃ f, Detect.Signal.Quick (X.dial.price I) b η g k f ∧
      ∀ v, |X.fee v - f v| ≤ η * (X.dial.price I).mass v)
    (passive : (X.P I).Sends (X.P I) a.A 0)
    (pa : X.loom.Passes X.loom a.A)
    (pt : X.loom.Passes X.loom a.T) :
    w.Fires c a η g k := by
  have at_dial : m.Clutches X.dial X.dial b.T.obj c.a c.offset 1 :=
    clutch.dress dress fun v => by obtain ⟨_, j, _⟩ := square v; exact ⟨j.symm⟩
  have d (v : X.Act) : Drift (X.P I) (X.P I) 1 δ v (a.T.obj v) := by
    obtain ⟨_, j, _⟩ := along.base v
    exact Drift.pull (X.view I) (X.view I) ((at_dial _ _ small _).iso (Iso.refl _) j.symm)
  refine ⟨?_, ⟨(Drift.sends d).mono le, ?_⟩, passive, ?_, pa, pt, ?_⟩
  · obtain ⟨_, q, e⟩ := q
    refine ⟨_, along.quick (X.view I) q, fun v => ?_⟩
    rw [← (X.view I).mass]
    exact e _
  · intro v
    have h := (d v).mass
    rw [one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by gcongr) ((X.P I).mass_nonneg v))
  · intro v
    have h := (d v).charge
    rw [Complex.ofReal_one, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right le ((X.P I).mass_nonneg v))
  · intro p v
    exact (miss_display (X.view I) _ _).symm.trans
      (((along.base v).missed (X.dial.price I) p).trans
        (((square _).missed _ p).trans (miss_shows (dress I) _ _)))
