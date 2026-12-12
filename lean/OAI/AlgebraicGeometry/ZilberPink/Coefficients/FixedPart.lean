module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.QuasiUnipotence
import OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.Detection.GlobalInvariants
import all OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.Detection.PeriodTranslation

/-!
# The fixed part and the invariant line of a transvection
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS Groups

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {V : Coeff H n}

local notation "up" => GeneralLinearGroup.map (algebraMap ℚ ℂ)

lemma q_action (g : V.Good) {x y : H.Mark} (e : H.loc x = H.loc y) (i : ℤ)
    (v : n → ℂ) :
    (g.anti y).1.flag.Q i ((up (V.shift x y e)).val *ᵥ v) =
      (up (V.shift x y e)).val *ᵥ ((g.anti x).1.flag.Q i v) := by
  have gb : V.B.Isom (up (V.shift x y e)).val := g.sound.isom x y e
  have f : V.flag y = push (up (V.shift x y e)).val (V.flag x) := by
    unfold Coeff.flag
    rw [g.P_eq x y e, Units.val_mul, push_mul]
  rw [← (g.anti y).1.gr_mulVec, ← (g.anti x).1.gr_mulVec, f, mulVec_mulVec, mulVec_mulVec,
    (g.anti x).1.gr_push gb]

lemma shadow_energy (g : V.Good)
    {x y : H.Mark} (e : H.loc x = H.loc y)
    (v : n → ℂ) :
    (g.anti y).1.flag.energy ((up (V.shift x y e)).val *ᵥ v) =
      (g.anti x).1.flag.energy v := by
  have gb : V.B.Isom (up (V.shift x y e)).val := g.sound.isom x y e
  have mass i :
      (g.anti y).1.flag.mass i ((up (V.shift x y e)).val *ᵥ v) =
        (g.anti x).1.flag.mass i v := by
    rw [Flag.mass, Flag.mass, q_action g]
    change _ * (star _ ⬝ᵥ V.B.Q *ᵥ _).re = _
    rw [gb.dot]
    rfl
  exact Finset.sum_congr rfl (fun i _ => congrArg (V.B.model.weight i * ·) (mass i))

open PeriodDetection.FourierArray

lemma constant [Resolution] (h : V.Good)
    {v : n → ℂ} (hv : v ≠ 0) (r : IsRationalPoint ℚ v)
    (l : ∀ x y e, (up (V.shift x y e)).val *ᵥ v ∈ ℂ ∙ v)
    (i : ℤ) (a b : H.Mark) :
    (h.anti a).1.flag.Q i v = (h.anti b).1.flag.Q i v := by
  let F := fun z => (h.anti z).1.flag
  refine fixed (F := F) (fun hp => h.horizontal hp) (fun x y e => ?_) i a b
  have sc x y e : ∃ c : ℤ, (up (V.shift x y e)).val *ᵥ v = (c : ℂ) • v :=
    shift_mul (X := h.aux.toHodgeSystem) hv r h.bettiIntegral e (l _ _ e)
  obtain ⟨c,hc⟩ := sc x y e
  obtain ⟨d,hd⟩ := sc y x e.symm
  have one : (c : ℂ) * d = 1 := smul_left_injective ℂ hv (by
    change _ • v = _ • v
    rw [one_smul, mul_smul, ← hd, ← mulVec_smul, ← hc,
      mulVec_mulVec, ← Units.val_mul, V.shift_symm x y e, map_inv,
      inv_mul_cancel, Units.val_one, one_mulVec])
  have cu : IsUnit c := isUnit_iff_exists_inv.mpr ⟨d, by exact_mod_cast one⟩
  change ((h.anti x).1.flag.energy v) = _
  rw [← shadow_energy h e, hc, ← Complex.ofReal_intCast,
    Complex.coe_smul, Flag.energy_smul]
  rcases Int.isUnit_iff.mp cu with rfl | rfl <;> simp [F]

/-- For an integral polarized system: the fixed vector of a Jordan pair of
some shift cannot span a rational line stabilized by all shifts. -/
public lemma jordan [Resolution] (h : V.Good)
    {v w : n → ℂ} (hv : v ≠ 0) (r : IsRationalPoint ℚ v)
    {a b : H.Mark} (e : H.loc a = H.loc b)
    (fix : (up (V.shift a b e)).val *ᵥ v = v)
    (move : (up (V.shift a b e)).val *ᵥ w = w + v) :
    ∃ x y t, (up (V.shift x y t)).val *ᵥ v ∉ ℂ ∙ v := by
  by_contra! l
  let F := (h.anti a).1.flag
  have iso : V.B.Isom (up (V.shift a b e)).val := h.sound.isom a b e
  have mass i : F.mass i v = 0 := by
    have qi : (up (V.shift a b e)).val *ᵥ (F.Q i v) = F.Q i v := by
      unfold F
      rw [← q_action h, fix]
      exact constant h hv r l i b a
    have k := iso.dot w (F.Q i v)
    rw [qi, move, star_add, add_dotProduct, add_eq_left] at k
    rw [Flag.mass]
    change _ * (star v ⬝ᵥ V.B.Q *ᵥ _).re = _
    rw [k, Complex.zero_re, mul_zero]
  exact (F.energy_pos hv).ne' (by simp [Flag.energy, mass])

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
