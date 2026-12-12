module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FormalTransport
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Transversality
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TransportLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.CoordsProof

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Coefficient derivations and transport along a flat arc
-/

open PowerSeries Matrix
open scoped LaurentSeries
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems FormalFlags

variable {K : Type} [Field K] [CharZero K] {n : Type} [DecidableEq n] [Fintype n]

namespace FormalTransport

variable (W : FormalTransport K n)

-- Compatible with a coefficient derivation on K, in the normalized frame.
lemma commute (D : Derivation ℚ K K) (B : Matrix n n K⟦X⟧)
    (eq : W.ω.map (baseA D) + B * W.ω = B.map dsA + W.ω * B) :
    castA (B.map constantCoeff) * W.P + W.P.map (baseA D) = W.P * B := by
  let A := castA (B.map constantCoeff)
  suffices A * W.P = W.P * B - W.P.map (baseA D) from eq_sub_iff_add_eq.mp this
  have ode : W.P.map dsA = W.P * W.ω := W.ode
  refine IVP.unique (B := W.ω) ?_ ?_ ?_
  · have fresh : A.map dsA = 0 := ext fun i j => dsA_C _
    change (A * W.P).map dsA = _
    rw [Panel.Roll.dprod,fresh,ode,zero_mul,zero_add,mul_assoc]
  · have c : (W.P.map (baseA D)).map dsA = (W.P.map dsA).map (baseA D) :=
      ext fun i j => dsA_baseA D _
    change Matrix.map _ dsA = _
    rw [Matrix.map_sub _ (_root_.map_sub (dsA (K := K))), Panel.Roll.dprod, c, ode, Panel.Roll.dprod,
      eq_sub_iff_add_eq.mpr eq, sub_mul, mul_assoc,mul_assoc]
    simp only [mul_add,mul_sub]
    abel
  · have z : (W.P.map (baseA D)).map constantCoeff = 0 := by
      have h : (W.P.map (baseA D)).map constantCoeff = (W.P.map constantCoeff).map D :=
        ext fun i j => constantCoeff_baseA D _
      rw [h,W.init]
      ext; simp [one_apply, apply_ite D]
    rw [Matrix.map_sub _ (_root_.map_sub constantCoeff),z,sub_zero,Matrix.map_mul,
      Matrix.map_mul,W.init,one_mul,mul_one]
    exact mapCenter_castA _

omit [DecidableEq n] in
lemma framed_mul {R : Type} [CommRing R] (A B : Matrix n n R) (e : n → ℤ) :
    framed (A*B) e = (framed B e).map A := by
  funext i
  rw [framed,ModuleFlag.map,framed,Matrix.mulVecLin_mul, Submodule.map_comp]

private lemma push (D : Derivation ℚ K⟦X⟧ K⟦X⟧)
    (A B : Matrix n n K⟦X⟧)
    (h : (framed W.G W.e).Griff (cov D B))
    (c : A * W.P + W.P.map D = W.P * B) :
    (framed W.M W.e).Griff (cov D A) := by
  rw [M,framed_mul]
  exact h.map (cov_mulVec c)

private lemma pass (r : W.Ready) (D : Derivation ℚ K⟦X⟧ K⟦X⟧)
    (A : Matrix n n K⟦X⟧)
    (h : (framed W.M W.e).Griff (cov D A))
    (E : Derivation ℚ K⸨X⸩ K⸨X⸩)
    (he : ∀ x : K⟦X⟧, E x = D x) :
    W.F.Griff (cov E (A.map (algebraMap _ _))) := by
  have l := griff_map_framed D A r.unit_M.unit (algebraMap K⟦X⟧ K⸨X⸩) E
    (by rw [LaurentSeries.coe_algebraMap]; exact he)
    (IsFractionRing.injective ..) W.e
  rw [r.unit_M.unit_spec] at l
  rw [F,l]; exact h

lemma arc (r : W.Ready) (h : (framed W.G W.e).Griff (cov dsA W.ω)) :
    W.F.Griff (cov dsLaurent 0) := by
  have hs := W.push dsA 0 W.ω h (by rw [zero_mul,zero_add]; exact W.ode)
  have l := W.pass r dsA 0 hs dsLaurent dsLaurent_coe'
  rw [Matrix.map_zero _ (_root_.map_zero _)] at l
  exact l

lemma base (r : W.Ready) (D : Derivation ℚ K K) (B : Matrix n n K⟦X⟧)
    (h : (framed W.G W.e).Griff (cov (baseA D) B))
    (eq : W.ω.map (baseA D) + B * W.ω = B.map dsA + W.ω * B) :
    W.F.Griff (cov (baseLaurent D) (castL (B.map constantCoeff))) := by
  rw [← mapCastA_L]
  exact W.pass r _ _ (W.push _ _ _ h (W.commute _ _ eq)) _ (baseLaurent_coe D)
