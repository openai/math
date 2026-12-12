module

public import OAI.AlgebraicGeometry.ZilberPink.Period.TransitionBound

/-!
# Tate level

When i is in the base number field, Tate systems have level four.
The character proof modifies/adapts `level` from
`OAI.NumberTheory.Transcendence.IteratedPeriods.PhaseMinimization.Band.ChimeProof` (including credits
to the Tate constructions for iterated periods).
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter _root_.AlgebraicGeometry EtSite

variable {H : Hall}

lemma chi_four (hi : Complex.I ∈ H.E) {x y : H.Pt} (g : H.Route x y) :
    PadicInt.toZModPow 2 (H.chi 2 g).val = 1 := by
  rw [Hall.chi]
  split
  swap
  · exact _root_.map_one _
  let b : H.E := ⟨_, hi⟩
  let i := algebraMap H.E H.A b
  have hz : Complex.I ^ (2^2 : ℕ) = 1 := by
    change Complex.I ^ (2 * 2) = 1
    simp
  have hi4 : i ^ (primePowerRoots 2 2).n = 1 :=
    (map_pow (algebraMap H.E H.A) b _).symm.trans <|
      (congrArg _ (Subtype.ext hz)).trans (_root_.map_one _)
  have hrv (z : H.Pt) : ((H.port z).rv i : ℂ) = Complex.I :=
    (DFunLike.congr_fun (OverPoint.rv_ofRing z.toRingHom) i).trans (z.commutes b)
  have hp : IsPrimitiveRoot Complex.I (2^2) :=
    IsPrimitiveRoot.iff_orderOf.mpr
      (orderOf_eq_prime_pow (n := 1) (by norm_num) hz)
  have : Fact (1 < 2 ^ 2) := ⟨by decide⟩
  let u (z : H.Pt) := H.rational.pt (H.seat z)
  let w : Curves.Paths.ComplexEtalePath (u x) (u y) := (spMap (algebraMap ℚ H.A)).sendPath g
  let t : (primePowerRoots 2 2).Roots (Arch.toGeomPt (u x)) :=
    ⟨Complex.I, hz.trans (_root_.map_one _).symm⟩
  apply ZMod.val_injective
  rw [ZMod.val_one]
  apply hp.pow_inj (ZMod.val_lt _) (by decide)
  rw [pow_one]
  refine (Theory.roots 2 2 w t).symm.trans ?_
  have move := (primePowerRoots 2 2).moves_ev (x' := H.port x) (y' := H.port y)
    (algebraMap ℚ H.A) g i (hi4.trans (_root_.map_one _).symm)
  rw [hrv, hrv] at move
  exact ((primePowerRoots 2 2).moves_tr w t).unique move

lemma LevelFour.powers {n : Type} [DecidableEq n] [Fintype n]
    (hi : Complex.I ∈ H.E) (k : ℤ) :
    LevelFour (ArithmeticSystem.powers 2 H n k) := by
  apply LevelFour.iff_red.mpr
  intro s t p
  refine ⟨GeneralLinearGroup.scalar n (H.chi 2 p ^ k), rfl, ?_⟩
  rw [map_zpow, map_zpow]
  suffices GeneralLinearGroup.map (PadicInt.toZModPow 2)
      (GeneralLinearGroup.scalar n (H.chi 2 p)) = 1 by rw [this, one_zpow]
  apply Units.ext
  ext i j
  change PadicInt.toZModPow 2 ((GeneralLinearGroup.scalar n (H.chi 2 p)).val i j) =
    (1 : Matrix n n _) i j
  rw [scalar_val]
  by_cases h : i = j <;> simp [one_apply, h, chi_four hi]

end OAI.AlgebraicGeometry.ZilberPink.Period
