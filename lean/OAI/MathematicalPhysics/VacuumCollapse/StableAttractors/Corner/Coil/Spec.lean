module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Reader
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Stage -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.CornerPinion

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coil.Spec

-- internal

set_option autoImplicit false

public section
noncomputable section

/-!
# Backend facts for coil evaluation

Equation consequences of the specification: at low order the inner
eikonal defect vanishes for radius > 1; the restored wave
vanishes at every coefficient, either face. Used in `Transmit` ([V] K8).
-/

open ER Veil Focus Focus.Rows

variable {h : Hub} {K : Scale} {c : ℋ Coil}

theorem inner_eik_ph (hc : Spec h K c Set.univ Set.univ) (hh : h.Good)
    (i : Tone) (B : Branch) :
    PH K.g h .inner i.n (coef i (c.eik h .inner B)) := /-impl-/
  (hc.toScene .total).read (f := .inner) (i := i) hh trivial (.eik B)

/-- At primal orders zero and one the inner eikonal condition
holds for radii above one, not just in expansion. -/
theorem inner_eik_low (hc : Spec h K c Set.univ Set.univ) (hh : h.Good)
    (i : Tone) (hi : i.tick ≤ ⟨1, false⟩) (B : Branch) :
    Ev (∀ x ∈ h.cyl, 1 < rad x → coef i (c.eik h .inner B) x = 0) := /-impl-/ by
  -- Read the zero coefficient via the dual calculation at any
  -- positive tick (we use the primal fourth).
  evt [((hc.toScene .total).cast (f := .inner) (z := fourth.tick) trivial).sharp] with p
  intro x hx r
  by_cases k : i.k = 0
  · have n : i.n ≤ 1 := hi.1
    have z : i = 0 := Tone.ext'
      (show i.n = 0 by have := i.admits; omega)
      k (le_antisymm hi.2 bot_le)
    subst i
    exact (static_eik (B := B) (i := fourth) p hh (by decide)
      (show x ∈ Face.inner.far h from ⟨hx, r⟩)).trans (hh.far_eik B hx r.le)
  · exact p.ehush hh B i (hi.trans (by decide)) k x hx

/-- Restored wave equation (times p) on either face. -/
theorem restored (hc : Spec h K c Set.univ Set.univ) (hh : h.Good)
    (f : Face) (i : Tone) (l : IdS) :
    Ev (Vanishes (f.zone h) (c.read h f (.reinst l)) i) := /-impl-/ by
  have s := hc.toScene .total
  cases f with
  | inner => exact s.wave .inner i trivial (.inr trivial) l
  | outer =>
    have a : Ev (∀ j : Tone, j.tick ≤ i.tick →
        Vanishes h.punct (c.read h .outer (.wave l)) j) :=
      gather fun j _ => s.wave .outer j trivial (.inr trivial) l
    have := branchFinite
    have b : Ev (∀ j : Tone, j.tick ≤ i.tick → ∀ B,
        Vanishes h.punct (c.eik h .outer B) j) :=
      gather fun j _ => Ev.forall_finite.mpr (hc.outer j trivial).eik
    evt [a, b, (s.cast (z := i.tick) trivial).mist hh.room] with wave eik mist
    intro x hx
    let P := c.pen h .outer
    change coef i (P.p * P.wave l + (Raw.det P.g ^ 2) * (P.eik * P.ddot l) : Sheet) x = 0
    rw [coef_add, Pi.add_apply]
    refine (congrArg₂ (·+·) ?_ ?_).trans (add_zero 0)
    · exact coef_product_vanish fun _ _ m => .inr (wave _ m.le_right x hx)
    -- Even for the mixed phase, by amplitude localization.
    · exact coef_product_vanish fun _ _ m => .inr (mist.del hh le_rfl eik m.le_right l x hx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coil.Spec
