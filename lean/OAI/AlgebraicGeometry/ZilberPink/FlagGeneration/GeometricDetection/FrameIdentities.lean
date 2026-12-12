module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FlatTransport

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Flatness and transversality of first jets
-/

open Matrix
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems FormalFlags

variable {R : Type} [CommRing R] {I n : Type} [DecidableEq n] [Fintype n]

abbrev Sq (n R : Type) := Matrix n n R

/-- First jets satisfying flatness and lowering. `dω j i` means
ith partial of jth matrix. -/
structure FlatFrame (e : n → ℤ) (g : Sq n R) (dg ω : I → Sq n R) (dω : I → I → Sq n R) :
    Prop where
  unit : IsUnit g
  flat (i j) : dω j i + ω i * ω j = dω i j + ω j * ω i
  lower (i r s) : e r < e s - 1 → (g⁻¹ * (ω i * g + dg i)) r s = 0

namespace FlatFrame

variable {e : n → ℤ} {g : Sq n R} {dg ω : I → Sq n R} {dω : I → I → Sq n R}

variable [Fintype I] [Algebra ℚ R]

lemma lowers (h : FlatFrame e g dg ω dω) (D : Derivation ℚ R R) (v : I → R)
    (dg_eq : g.map D = ∑ i, v i • dg i) :
    (framed g e).Griff (cov D (∑ i, v i • ω i)) := by
  refine (griff_framed D _ h.unit.unit _).mpr ?_
  intro r s hrs
  rw [mount, GeneralLinearGroup.coe_inv, h.unit.unit_spec,dg_eq,
    Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_mul_assoc, ← smul_add,mul_smul_comm,Matrix.smul_apply,h.lower i r s hrs,smul_zero]

omit [DecidableEq n] [Fintype n] in
private lemma conv (D : Derivation ℚ R R) (v : I → R) (A : I → Sq n R) :
    (∑ i, v i • A i).map D =
    (∑ i, D (v i) • A i) + (∑ i, v i • (A i).map D) := by
  ext
  simp [Matrix.sum_apply,D.leibniz,Finset.sum_add_distrib,mul_comm,add_comm]

private lemma dbl (D : Derivation ℚ R R) (v w : I → R)
    (eq : ∀ j, (ω j).map D = ∑ i, v i • dω j i) :
    (∑ j, w j • ω j).map D + (∑ i, v i • ω i)*(∑ j, w j • ω j) =
    (∑ j, D (w j) • ω j) + ∑ j, ∑ i, (v i * w j) • (dω j i + ω i * ω j) := by
  rw [conv,add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eq, Finset.smul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_add,mul_comm (v i),mul_smul,mul_smul,mul_smul_comm,smul_mul_assoc]

lemma mixed (h : FlatFrame e g dg ω dω) (D E : Derivation ℚ R R) (v w : I → R)
    (hv : ∀ j, (ω j).map D = ∑ i, v i • dω j i)
    (hw : ∀ j, (ω j).map E = ∑ i, w i • dω j i)
    (comm : ∀ i, D (w i) = E (v i)) :
    let a := ∑ i, v i • ω i
    let b := ∑ i, w i • ω i
    b.map D + a*b = a.map E + b*a := by
  dsimp only
  rw [dbl D v w hv,dbl E w v hw]
  simp_rw [comm]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (v i),h.flat]
