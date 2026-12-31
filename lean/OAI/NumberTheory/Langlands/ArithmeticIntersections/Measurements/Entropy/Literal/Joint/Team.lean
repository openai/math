module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Joint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Audience
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis

/-!
# A joint spectrum on a sector gives an audience.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


open scoped ENNReal

variable {p : Nat.Primes} {L X : Type} [Finite L] [Finite X]
variable {s : Raster V L} {A : Set (V.B.sample p)}
variable {holds : Book V.N → Set L → Prop} {S : Spectrum p holds}
variable {a : Apt V.N} {x : L → X}

namespace Joint

variable (h : Joint s A S)
include h

variable [SaveAPI] [Nonempty L]

/-- Joint profile lower-bounds each sight profile. -/
lemma profile_le_sight (hx : Bits holds (0,0) x) {i : Sight V p} (hi : i.Through A)
    {r : Reading p X} (hr : r.Valid) {q} (hq : q ≠ 0) :
    S.profile a 0 x r q ≤ (i.view.spectrum s).profile a 0 x r q := by
  refine le_of_forall_lt_imp_le_of_dense fun d hd => ?_
  have fin : d ≠ ∞ := (hd.trans_le le_top).ne
  have op := (S.profile_lsc a 0 x hr).isOpen_preimage d
  obtain ⟨c,qc,sub,nc⟩ := Cell.exists_mem_subset_noncentral hq (op.mem_nhds hd)
  have sat : S.Accepts a 0 x r (ink c d.toReal) := by
    refine ⟨hx,fun z _ => ?_⟩
    by_cases g : z ∈ c
    · rw [ink_on g, ENNReal.ofReal_toReal fin]
      exact le_of_lt (sub g)
    · rw [ink_off g, ENNReal.ofReal_zero]
      exact zero_le

  rw [h.accepts hx _ hr nc, buys_swatch_iff hr nc] at sat
  have g := (sat i hi).2 q hq
  rwa [ink_on qc, ENNReal.ofReal_toReal fin] at g

/-- Joint spectrum as an audience on its sector. -/
def audience (h : Joint s A S) : Atelier.Audience s where
  team := {w | ∃ i : Sight V p, i.Through A ∧ i.view = w}
  p := p
  holds := holds
  test := S
  criterion v x := by
    rw [h.bits_iff]
    constructor
    · rintro b _ ⟨i,hi,rfl⟩
      exact b i hi
    · intro b i hi
      exact b _ ⟨i,hi,rfl⟩
  copy_mod hx _ _ _ hu _ hr _ _ k := by
    refine (h.bits_iff ..).mpr fun i hi => ?_
    rw [View.sees_iff]
    apply i.view.window.copy_mod (((h.bits_iff ..).mp hx i hi).held) hu hr
    filter_upwards [Λ_ae_ne_zero] with q hq g
    exact (k q g).trans (h.profile_le_sight hx hi (Reading.valid_digit ..) hq)

end Joint

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
