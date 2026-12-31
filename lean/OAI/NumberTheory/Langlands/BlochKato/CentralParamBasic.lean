module

public import OAI.NumberTheory.Langlands.BlochKato.CentralParam
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.Param.Unitary

/-!
# Properties of the central parameter
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.centralParam
open GlobalLanglandsGroup GaloisReciprocity

variable [PeriodRings] (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    [Weak K] [LiftAPI K]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)}

lemma dim (ι : QpBar p ≃+* ℂ) (h : X.Geometric) :
    (centralParam K e ι X).dim = X.dim := by
  simpa [centralParam] using (satake K e ι h).dim

lemma time (h : X.Geometric) (w : X.HasWeight ι (-1)) :
    (centralParam K e ι X).TimeTrivial := by
  have t := (Weak.lift K e ι h).timeTrivial w
  push_cast at t
  intro u g
  rw [centralParam,Param.char_dual,Param.char_dual]
  exact (t u⁻¹ g⁻¹).trans (t 1⁻¹ g⁻¹).symm

variable [SatakeAPI K]

lemma unitary (h : X.Geometric) (w : X.HasWeight ι (-1)) :
    (centralParam K e ι X).Unitary := by
  have t := ((satake K e ι h).hasWeight_iff _).mpr w
  unfold Param.HasWeight at t
  push_cast at t
  exact t.dual

lemma artin {Y : FRep (QpBar p) (AbsGal F)} (h : X.Geometric) (a : Y.OpenKer) (g) :
    (centralParam K e ι (X.tensor Y)).char g =
      (centralParam K e ι X).char g * ι (Y.char (ZF.gal K e g)⁻¹) := by
  have t := ((satake K e ι h).tensor (satake_artin K e ι a)).aut_eq
  rw [centralParam,centralParam,t,← Param.twist_mul, Param.char_dual,Param.char_dual,
    Param.char_mul,Pi.mul_apply,aut_artin K e ι a,map_inv]

end OAI.NumberTheory.Langlands.BlochKato.centralParam
