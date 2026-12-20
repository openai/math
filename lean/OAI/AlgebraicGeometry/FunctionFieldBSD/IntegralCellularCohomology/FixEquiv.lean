module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.CellTrace
public import Mathlib.FieldTheory.Finite.GaloisField
import OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed.Points

/-!
# Fixed points for absolute points of G_m
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Elle La Sel

variable {p : ℕ} [Fact p.Prime]
variable {r : ℕ}

abbrev geo (p r : ℕ) [Fact p.Prime] : k p →+* k p :=
  ((φk p)^r).toRingHom

lemma pow_geo (r : ℕ) (a : k p) : (geo p r a)^(p^r) = a := by
  induction r with
  | zero => rw [geo, pow_zero, pow_zero, pow_one]; rfl
  | succ r ih =>
    rw [geo, pow_succ', pow_succ', pow_mul]
    change (ak p ((ak p).symm (geo p r a)))^(p^r) = _
    rw [RingEquiv.apply_symm_apply, ih]

variable {K : Type} [Field K] [Finite K] (i : K →+* k p) (card : Nat.card K = p^r)

include card

-- As in FFPoly.fixes_geo
lemma geo_i : (geo p r).comp i = i := by
  let := Fintype.ofFinite K
  refine RingHom.ext fun a => ?_
  have e := pow_geo r (i a)
  rw [← map_pow, ← map_pow, ← card, Nat.card_eq_fintype_card, FiniteField.pow_card] at e
  exact e

/-- Fixed points as rational points. As for OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed.fixed_iff. -/
def fixEquiv (i : K →+* k p) (card : Nat.card K = p^r) : (Sp (G p)).pt K ≃ Fix p r :=
  Equiv.ofBijective (fun x => ⟨x.map i, by rw [Scheme.pt.map_map, geo_i i card]⟩)
    ⟨by exact fun _ _ e => Scheme.pt.map_field_injective i (congrArg Subtype.val e), by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := (Scheme.pt.exists_map_field_iff i y).mpr (by
        rintro _ ⟨a, rfl⟩
        apply OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed.mem_range
        have eq := pow_geo r (y.eval a)
        rwa [← Scheme.pt.eval_map, hy, ← card] at eq)
      exact ⟨x, Subtype.ext hx⟩⟩

lemma fixEquiv_val (x) : (fixEquiv i card x).val = x.map i := rfl

def fixGF (p r : ℕ) [Fact p.Prime] : GaloisField p r →+* k p :=
  (IsAlgClosed.lift (R := ZMod p)).toRingHom

end OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell
