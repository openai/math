module

public import OAI.ArithmeticGeometry.Langlands.PlusSt.Poly
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.FrameAPI
import OAI.ArithmeticGeometry.Langlands.FF.GaloisLog

/-!
# Approximation on the unit circle

Transferring a de Rham splitting to jet coordinates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands RingTheory.Langlands

open FF Polynomial WeightMonodromy.Lift

variable [Theory] {p : ℕ} [Fact p.Prime]

theorem galois_frame (g : Gp p) :
    (galois p g).toRingHom = Frame.galois p g := by
  have pne : (Tilt.pFlat p).val ≠ 0 := by
    rw [← Tilt.scale_one]
    exact (Tilt.depth_scale p 1).ne_zero
  have hs : Frame.shift p g = shift p g := by
    change pLog (B.teich p .allPlus (g • (Tilt.pFlat p).val / (Tilt.pFlat p).val)) = _
    rw [Tilt.smul_pFlat, mul_div_cancel_right₀ _ pne]
    exact logTeich_epsPow _
  rw [Frame.galois, hs]
  rfl

theorem phi_frame : (phi p).toRingHom = Frame.phi p := rfl

namespace Jet

variable [PeriodRings] [PeriodRingModel] [Theta] [PeriodRealization]

variable (p) (w : ℕ)

private def modT :=
  Ideal.Quotient.mkₐ ℚ_[p] (Ideal.span {BdRPlus.t p ^ w})

omit [Theory] [PeriodRingModel] [Theta] [PeriodRealization] in
private theorem modT_zero (z) :
    modT p w z = 0 ↔ BdRPlus.t p ^ w ∣ z := by
  rw [modT, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private def circ := (modT p w).comp (BdRPlus.ofCircle p)
private def barLift := IsScalarTower.toAlgHom ℚ_[p] (QpBar p) (BdRPlus p)
private def constBar := (modT p w).comp (barLift p)

private theorem jet (f : Poly p) :
    circ p w (Frame.jet p w f) = modT p w (toDRPlus p f) := by
  have hx : circ p w (Frame.jet p w X) = modT p w (toDRPlus p X) := by
    have e : Frame.jet p w X = logTrunc (BSt.ratio p) w := eval₂_X ..
    rw [e, circ, AlgHom.comp_apply, toDRPlus, aevalTower_X, map_logTrunc ℚ_[p]]
    symm
    rw [← sub_eq_zero, ← map_sub, modT_zero]
    apply CompleteDVR.log_mod
    rw [BdRPlus.theta_ofCircle, BSt.ratio, map_smul, theta_teich, Tilt.sharp_pFlat,
      Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel₀]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction f using poly_induction with
  | C a =>
    have e : Frame.jet p w (C a) = Frame.circle a := eval₂_C ..
    rw [e, toDRPlus, aevalTower_C]
    rfl
  | add _ _ h k => rw [map_add, map_add, h, k, map_add, map_add]
  | mul_X _ h => rw [map_mul, map_mul, h, hx, map_mul, map_mul]

variable [TLaws]

private theorem desc {n : ℕ} (hn : n ≤ w) {x z}
    (h : circ p w x = modT p w z) (hz : BdRPlus.t p ^ n ∣ z) :
    t p (Cp p) .unit ^ n ∣ x := by
  rw [circ, AlgHom.comp_apply, ← sub_eq_zero, ← map_sub, modT_zero] at h
  apply ((BdRPlus.hull p).pow_dvd_ι ..).mp
  change BdRPlus.ofCircle p _ ^ n ∣ BdRPlus.ofCircle p x
  rw [BdRPlus.ofCircle_t]
  exact (dvd_sub_left hz).mp ((pow_dvd_pow _ hn).trans h)

private theorem opaqueZero {x} (h : circ p w x = 0) :
    t p (Cp p) .unit ^ w ∣ x :=
  desc p w le_rfl (h.trans (map_zero (modT p w)).symm) (dvd_zero _)

private theorem algebraic {x y} (h : circ p w x = constBar p w y) :
    Frame.Algebraic w x := by
  refine ⟨minpoly ℚ_[p] y, Algebra.IsSeparable.isSeparable .., opaqueZero p w ?_⟩
  rw [← aeval_algHom_apply, h, aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem section_const (y) : ∃ x, circ p w x = constBar p w y := by
  obtain ⟨x, hx⟩ := (BdRPlus.hull p).approx (barLift p y) w
  refine ⟨x, ?_⟩
  rw [circ, constBar, AlgHom.comp_apply, AlgHom.comp_apply, eq_comm,
    ← sub_eq_zero, ← map_sub, modT_zero, ← BdRPlus.ofCircle_t]
  exact hx

variable {ι : Type}

private theorem lift (M : Matrix ι ι (QpBar p)) :
    ∃ A : Matrix ι ι (Circle p), A.map (circ p w) = M.map (constBar p w) := by
  choose x hx using section_const p w
  exact ⟨M.map x, Matrix.ext fun _ _ => hx _⟩

variable {p w}

theorem split [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι (Poly p)} {M N : Matrix ι ι (QpBar p)}
    {h : ι → ℕ} (hb : ∀ i, h i ≤ w) (he : N * M = 1)
    (hr : ∀ i j, BdRPlus.t p ^ h i ∣
      (M.map (algebraMap _ (BdRPlus p)) * P.map (toDRPlus p)) i j)
    (hc : ∀ i j, BdRPlus.t p ^ (w - h j) ∣
      (Q.map (toDRPlus p) * N.map (algebraMap _ (BdRPlus p))) i j) :
    Nonempty (Frame.Split w P Q) := by
  obtain ⟨A, ha⟩ := lift p w M
  obtain ⟨D, hd⟩ := lift p w N
  have jet' (X : Matrix ι ι (Poly p)) :
      (X.map (Frame.jet p w)).map (circ p w) =
        (X.map (toDRPlus p)).map (modT p w) :=
    Matrix.ext fun _ _ => jet ..
  refine ⟨⟨A, D, h, hb, fun i j => algebraic p w (Matrix.ext_iff.mpr ha i j),
    fun i j => opaqueZero p w ?_,
    fun i j => desc p w (hb _) ?_ (hr i j),
    fun i j => desc p w (Nat.sub_le ..) ?_ (hc i j)⟩⟩
  · rw [← Matrix.map_apply (f := circ p w), Matrix.map_sub _ (map_sub _), Matrix.map_mul,
      ha, hd, ← Matrix.map_mul, he, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _), sub_self]
    rfl
  · rw [← Matrix.map_apply (f := circ p w), ← Matrix.map_apply (f := modT p w),
      Matrix.map_mul, ha, jet', Matrix.map_mul]
    rfl
  · rw [← Matrix.map_apply (f := circ p w), ← Matrix.map_apply (f := modT p w),
      Matrix.map_mul, hd, jet', Matrix.map_mul]
    rfl

end Jet
end OAI.ArithmeticGeometry.Langlands.PlusSt
