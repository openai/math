module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Similar
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Semi
public import OAI.NumberTheory.Langlands.BridgeDefs
public import OAI.NumberTheory.Langlands.WD.Map
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.Param.Sp
import OAI.NumberTheory.Langlands.ComplexOps
import OAI.NumberTheory.Langlands.WD.MapFss

/-! # From the matching local parameter to a Frobenius operator -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false
open FRep WeilDegree Semi

variable {k W : Type} [Field k] [CharZero k] {ι : k ≃+* ℂ}
  [Group W] [TopologicalSpace W] [WeilDegree W] [TotallyDisconnectedSpace W]
  {D : WD k W} {w : ℤ} {Q : FRep ℂ (W × SU2)} {hc : Q.IsContinuous}

private theorem iso {E : WD ℂ W} (hn : E.N = 0)
    (hs : Q.Semisimple) (h : (Q.toParam hc).wd = E.cl) :
    Q.Iso (E.r.comp (MonoidHom.fst ..)) := by
  let π := ContinuousMonoidHom.fst W SU2
  have hc' := E.openKer.isContinuous.comp _ π.continuous
  have hp : Q.toParam hc = (E.r.comp π.toMonoidHom).toParam hc' := by
    rw [← Param.toParam_wd (Q.toParam hc), h, WD.toParam_cl, E.toParam_of_N_eq_zero hn,
        Param.sp_zero]
    rfl
  have hf := (Q.toParam hc).Fss_wd
  rw [h, WD.Fss_cl] at hf
  exact (hs.toParam_inj (hf.semisimple.comp_of_surjective Prod.fst_surjective)).mp hp

omit [TotallyDisconnectedSpace W] in
private theorem cancel {φ : W} (hf : deg φ = 1)
    (y : D.r) (z : ℂ) (hz : z = qCpow W (-(1/2))) :
    z ^ w • (((D.map ι.toRingHom).twist ((w : ℂ) / 2)).r.ρ φ (across ι D.r y)) =
    across ι D.r (D.r.ρ φ y) := by
  change z ^ w • (unramChar W (qCpow W _) φ • (D.r.map _).ρ φ (across ι D.r y)) = _
  have he : z ^ w * unramChar W (qCpow W ((w : ℂ) / 2)) φ = 1 := by
    rw [unramChar_qCpow, hf, Int.cast_one, one_mul, ← coe_qCpow, hz, ← Units.val_zpow_eq_zpow_val,
      ← qCpow_mul_intCast, ← Units.val_mul, ← qCpow_add,
      show -(1/2) * (w : ℂ) + w / 2 = 0 by ring, qCpow_zero]
    rfl
  rw [smul_smul, he, one_smul]
  exact D.r.ρ_toMap ..

/-- Undoing the centering on the compact parameter gives an operator
similar to the actual WD arithmetic Frobenius (case N = 0). -/
theorem uncenter {φ : W} (hf : deg φ = 1) (hn : D.N = 0) (hs : Q.Semisimple)
    (h : (Q.toParam hc).wd = ((D.map ι.toRingHom).twist ((w : ℂ) / 2)).cl)
    {V : Type} [AddCommGroup V] [Module k V]
    (T : Module.End k V) (e : V ≃ₛₗ[ι.toRingHom] Q) {z : ℂ} (hz : z = qCpow W (-(1/2)))
    (hT : ∀ x, e (T x) = z ^ w • Q.ρ (φ,1) (e x)) :
    Aligned T (D.r.ρ φ) := by
  have hd := (Q.toParam hc).Fss_wd
  rw [h, WD.Fss_cl, WD.fss_twist_iff, WD.fss_map_iff] at hd
  refine ⟨?_, hd.ρ φ⟩
  have hn' : (D.map ι.toRingHom).N = 0 := by
    let := ι.toRingHom.toAlgebra
    change D.N.baseChange ℂ = 0
    rw [hn, LinearMap.baseChange_zero]
  obtain ⟨i⟩ := iso (by exact hn') hs h
  let a : V ≃ₗ[k] D.r := (e.trans i.toLinearEquiv).trans (across ι D.r).symm
  refine ⟨a, fun x => (across ι D.r).injective ?_⟩
  have ha (x) : across ι D.r (a x) = i (e x) := (across ι D.r).apply_symm_apply _
  rw [ha, hT, map_smul, i.comm, ← cancel (w := w) hf _ z hz, ha]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
