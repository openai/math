module

public import OAI.NumberTheory.RankCircuits.EC.Residue
public import OAI.NumberTheory.BSD.AG.Curve.Defs

/-!
## Model ring at a finite place

Unit ball valuation ring over a field of definition; agrees with
the comap of `OAI.NumberTheory.RankCircuits.EC.residueBall`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open RankCircuits RankCircuits.EC IsLocalRing

variable (F : Type) [Field F] [Algebra F ℂ] {p : Nat.Primes} (e : ℂ ≃+* Cp p)

/-- Valuation ring over a field in ℂ. -/
def valRing : ValuationSubring F :=
  (residueBall p).comap (e.toRingHom.comp (algebraMap F ℂ))

lemma mem_valRing (x : F) :
    x ∈ valRing F e ↔ ‖e (algebraMap F ℂ x)‖ ≤ 1 := .rfl

namespace valRing

def emb : valRing F e →+* ℂ :=
  (algebraMap F ℂ).comp (valRing F e).subtype

lemma emb_apply (x : valRing F e) : emb F e x = algebraMap F ℂ (x : F) := rfl

lemma emb_injective : Function.Injective (emb F e) :=
  (algebraMap F ℂ).injective.comp (valRing F e).subtype_injective

variable {F e}

lemma bound (x : valRing F e) : ‖e (emb F e x)‖ ≤ 1 := x.prop

lemma unit_iff (x : valRing F e) : IsUnit x ↔ ‖e (emb F e x)‖ = 1 := by
  constructor
  · rintro h
    obtain ⟨y,hy⟩ := h.exists_right_inv
    refine le_antisymm (bound x) ?_
    have hh : ‖e (emb F e x)‖ * ‖e (emb F e y)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← map_mul, hy, map_one, map_one, norm_one]
    exact hh.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) (bound y))
  · rw [emb_apply]
    intro h
    have hm : (x : F)⁻¹ ∈ valRing F e := by
      rw [mem_valRing, map_inv₀, map_inv₀, norm_inv, h, inv_one]
    have hn : (x : F) ≠ 0 := by
      intro hn
      simp [hn] at h
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,hm⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩

lemma residue_zero_iff (x : valRing F e) :
    residue _ x = 0 ↔ ‖e (emb F e x)‖ < 1 := by
  rw [← not_not (a := residue _ x = 0), ← ne_eq, residue_ne_zero_iff_isUnit, unit_iff]
  exact ⟨(bound x).lt_of_ne, ne_of_lt⟩

lemma unit_natCast (n : ℕ) :
    IsUnit (n : valRing F e) ↔ ¬ p.val ∣ n := by
  rw [unit_iff, map_natCast]
  exact World.v_nat_unit e n

lemma unit_intCast (n : ℤ) :
    IsUnit (n : valRing F e) ↔ ¬ (p.val : ℤ) ∣ n := by
  rw [unit_iff, map_intCast]
  exact World.v_int_unit e n

variable (F e)

instance : CharP (ResidueField (valRing F e)) p.val where
  cast_eq_zero_iff n := by
    rw [← map_natCast (residue _)]
    exact not_iff_not.mp ((residue_ne_zero_iff_isUnit _).trans (unit_natCast n))

instance [IsAlgClosed F] : IsAlgClosed (ResidueField (valRing F e)) :=
  residue_closed _

lemma smooth {E : Geo} (hp : E.Good p) :
    AG.Smooth E (valRing F e) := by
  constructor
  refine IsUnit.mul ?_ ?_
  · have hn : ¬ p.val ∣ 6 := by
      intro h
      rcases p.prop.dvd_mul.mp (show p.val ∣ 2 * 3 from h) with h|h <;>
        have := Nat.le_of_dvd (by decide) h <;> have := hp.1 <;> omega
    exact (unit_natCast 6).mpr hn
  · have hh := (unit_intCast (F := F) (e := e) _).mpr hp.2
    push_cast at hh
    exact hh

/-- Inclusion to the ambient valuation ring. -/
def incl : valRing F e →+* valRing ℂ e :=
  (emb F e).codRestrict _ (fun x => bound x)

lemma coe_incl (x : valRing F e) : (incl F e x : ℂ) = emb F e x := rfl

lemma emb_incl (x : valRing F e) : emb ℂ e (incl F e x) = emb F e x := rfl

instance : IsLocalHom (incl F e) where
  map_nonunit x := by
    rw [unit_iff, unit_iff, emb_incl]
    exact id

end valRing

end OAI.NumberTheory.BSD
