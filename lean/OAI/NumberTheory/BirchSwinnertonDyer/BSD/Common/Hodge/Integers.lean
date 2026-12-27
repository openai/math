module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Tilt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Valp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import Mathlib.FieldTheory.Perfect

/-!
# Integer rings of Cp and its tilt
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

abbrev CpInt (p : Nat.Primes) := LocalInt (Cp p)
abbrev TiltInt (p : Nat.Primes) := LocalInt (Tilt p)

/-- The common residue field over the algebraic closure of ℚ_p. -/
abbrev k0 (p : Nat.Primes) := LocalRes (PadicAlgCl p)

variable {p : Nat.Primes}

abbrev Cp.v : AddValuation (Cp p) (WithTop ℝ) := valp p
abbrev Tilt.v : AddValuation (Tilt p) (WithTop ℝ) := valp p

def TiltInt.sharp : TiltInt p →*₀ CpInt p where
  toFun x := ⟨Tilt.sharp x.val, (Tilt.norm_sharp _).trans_le x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

lemma TiltInt.coe_sharp (x : TiltInt p) :
    (TiltInt.sharp x).val = Tilt.sharp x.val := rfl

instance : CharP (TiltInt p) p where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff (Tilt p), Subtype.ext_iff]
    simp

instance : PerfectRing (TiltInt p) p where
  bijective_frobenius := by
    have hb := PerfectRing.bijective_frobenius (R := Tilt p) (p := p)
    constructor
    · intro x y h
      exact Subtype.ext (hb.injective (congrArg Subtype.val h))
    intro y
    obtain ⟨x,hx⟩ := hb.surjective y.val
    change x ^ (p : ℕ) = _ at hx
    have hx' : ‖x‖ ≤ 1 := by
      by_contra! h
      have := one_lt_pow₀ h p.2.ne_zero
      rw [← norm_pow, hx] at this
      exact this.not_ge y.property
    exact ⟨⟨x, hx'⟩, Subtype.ext hx⟩

abbrev restrictAction (G K : Type*) [Monoid G] [NormedField K] [IsUltrametricDist K]
    [MulSemiringAction G K] [IsIsometricSMul G K] : MulSemiringAction G (LocalInt K) where
  smul g x := ⟨g • x.val, by
    have hn := dist_smul g x.val 0
    rw [smul_zero, dist_zero_right, dist_zero_right] at hn
    exact hn.trans_le x.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_one _ := Subtype.ext (smul_one _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  smul_mul _ _ _ := Subtype.ext (smul_mul' _ _ _)

instance : MulSemiringAction (Gp p) (CpInt p) := restrictAction _ _
instance : MulSemiringAction (Gp p) (TiltInt p) := restrictAction _ _

lemma CpInt.coe_smul (g : Gp p) (x : CpInt p) : (g • x).val = g • x.val := rfl
lemma TiltInt.coe_smul (g : Gp p) (x : TiltInt p) : (g • x).val = g • x.val := rfl

lemma TiltInt.sharp_smul (g : Gp p) (x : TiltInt p) :
    TiltInt.sharp (g • x) = g • TiltInt.sharp x :=
  Subtype.ext (Tilt.sharp_smul g x.val)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
