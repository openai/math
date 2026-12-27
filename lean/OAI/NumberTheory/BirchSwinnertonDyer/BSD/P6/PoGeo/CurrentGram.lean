module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Current.CurrentTrack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.BettiComm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Trail.TrailInduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Galois

/-!
# Family polarizations and invariance
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

section Trace

variable {R : Type} [CommRing R] (X : QP R) (P : X.Proj) {m : ℕ}

private theorem trace_motion {I : Type} [TopologicalSpace I] {σ : Param R I}
    (hm : X.Dim m) (h : X.Threaded σ)
    (A : Type) [CommRing A] {a b : I} (p : Arc a b) (x) :
    X.trace P _ A (h.motionQ A p x) = X.trace P _ A x := by
  rw [QP.trace_eq,QP.trace_eq]
  exact h.classic_motionQ hm p x

private theorem trace_gal (hm : X.Dim m)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : R →+* Ω) (σ τ : Ω →+* ℂ) (x) :
    cycl₂ (swapGal σ τ) ^ m * X.trace P _ ℚ_[2] (X.gal ℚ_[2] r σ τ x) =
      X.trace P _ ℚ_[2] x := by
  have e : cycl₂ (swapGal σ τ) = (cycl ℚ_[2] (swapGal σ τ)).val := rfl
  rw [X.trace_gal P hm, e, ←mul_assoc, ←mul_pow, Units.mul_inv, one_pow, one_mul]

theorem trace_tread (hm : X.Dim m) (h : X.Woven) (hr : WebBase R)
    (i : ℚ →+* R) {a b : R →+* ℂ} (p : Trail a b) :
    ∀ x, cycl₂ (p.absGal i) ^ m * X.trace P b _ (h.tread hr ℚ_[2] p x) =
      X.trace P a _ x := by
  induction a,b,p using Trail.induction hr.ardy with
  | hpath p =>
    intro x
    rw [Trail.absGal_path,map_one,one_pow,one_mul,h.tread_path]
    exact trace_motion X P hm h.universal ℚ_[2] (.mk p) x
  | hgal r σ τ =>
    intro x
    rw [Trail.absGal_gal,h.tread_gal]
    exact trace_gal X P hm r σ τ x
  | htrans p q ih jh =>
    intro x
    rw [Trail.absGal_trans, map_mul,mul_pow,h.tread_trans,mul_comm (_^m),mul_assoc,jh,ih]
  | hclosed a b =>
    rw [_root_.Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq
      (((continuous_cycl₂.comp (Trail.continuous_absGal _)).pow m).mul
        (h.continuous_tread hr 2 (X.trace P b _) x)) continuous_const

end Trace

open CategoryTheory

noncomputable section

namespace Current

variable {L : Latch} {n : ℕ} {t : Tip L.U} {X : QP L.R} {d : X ⟶ X}
  (J : Current n t d)

/-- Gram matrix for the signed trace cup pairing. -/
def B : Matrix J.ι J.ι ℚ :=
  J.pins.gram ((-1 : ℚ) ^ n • X.pd J.proj (L.probe t) ℚ)

theorem pair_pins (K : Type) [Field K] [CharZero K] (v w) :
    v ⬝ᵥ extendMat K J.B *ᵥ w =
      (-1)^n * X.pd J.proj _ K ((J.pins.basis K).eval v) ((J.pins.basis K).eval w) := by
  have e : extendMat K J.B =
      J.pins.gram ((-1 : K) ^ n • X.pd J.proj (L.probe t) K) :=
    J.pins.gram_coeff (algebraMap ℚ K) _ _ (by
      intro x y
      rw [LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply]
      simp only [smul_eq_mul,map_mul,map_pow,map_neg,map_one]
      exact congrArg _ (X.pd_coeff _ _ (algebraMap ℚ K) x y).symm)
  rw [e,J.pins.pair]; rfl

theorem pair (K : Type) [Field K] [CharZero K] {z : L.U}
    (p : Arc t.base z) (v w) :
    v ⬝ᵥ extendMat K J.B *ᵥ w =
      (-1)^n * X.pd J.proj _ K ((J.basis K p).eval v) ((J.basis K p).eval w) := by
  rw [pair_pins, eval_def, eval_def, X.pd_eq, X.pd_eq,
    ←J.threaded.motionQ_bCup, trace_motion X J.proj J.dim]

theorem invariant (p : Track (L.probe t)) (v w) :
    (extendMat ℚ_[2] (J.R p) *ᵥ v) ⬝ᵥ
      extendMat ℚ_[2] J.B *ᵥ extendMat ℚ_[2] (J.R p) *ᵥ w =
        v ⬝ᵥ extendMat ℚ_[2] J.B *ᵥ w := by
  rw [pair_pins,pair_pins,pins_R,pins_R,map_smul,map_smul,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_assoc (cycl₂ _ ^ n) (_^n),
    ←pow_add,←two_mul,X.pd_eq,X.pd_eq,← J.woven.tread_bCup,
    trace_tread X J.proj J.dim]

theorem pair_symm (K : Type) [Field K] [CharZero K] (v w) :
    v ⬝ᵥ extendMat K J.B *ᵥ w = w ⬝ᵥ extendMat K J.B *ᵥ v := by
  have e : Even (↑(2*n : ℕ) : ℤ) := by push_cast; exact even_two_mul _
  rw [J.pair K (.refl _), J.pair K (.refl _), X.pd_eq, X.pd_eq,
    bCup_comm (J.eval_deg ..) (J.eval_deg ..), tw_self, tw_even _ e]

theorem herm : (extendMat ℂ J.B).IsHermitian := by
  ext i j : 1
  simpa [extendMat] using J.pair_symm ℂ (Pi.single j 1) (Pi.single i 1)

end Current
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
