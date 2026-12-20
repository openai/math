module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.LogJet
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanOver
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.LiftPoint
/-!
# Logarithm for the universal extension
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer AGp

variable {p : ℕ} {K R : Type} [CommRing K] [CommRing R]
  {A : AGp (Sp K)} {U : A.UVE}

lemma arcLiftable (U : A.UVE) : ArcLiftable p U.E := by
  intro T P _ _ wc q sur ker s u e
  exact wc.smooth_lift_uve q sur (fun _ hx => Ideal.le_radical
    (Ideal.mem_span_singleton.mpr (ker _ hx))) U e

namespace Coord

open DualNumber

variable (b : Coord U)

lemma jet_snd (s : K →+* R) (v : Fin U.n → R) :
    b.eBasis.jet s (Sum.elim 0 v) = U.i _ (fun i => .inr (v i)) := by
  rw [TanBasis.jet_vec,coord_symm_snd,UVBase.over_tanI]

lemma tiny_snd (s : K →+* R) (v : Fin U.n → R) (a : R) (ha : a ^ 2 = 0) :
    b.eBasis.tiny s a ha (Sum.elim 0 v) = U.i _ (a • v) := by
  rw [TanBasis.tiny_eq,jet_snd,UVBase.mapPt_i]
  congr 1
  funext i
  simp [TanBasis.evalTiny_apply,mul_comm]

lemma hasLog_snd (p : ℕ) (s : K →+* R) (v : Fin U.n → R)
    (h : ∀ i, (p : R) ∣ v i) :
    b.eBasis.HasLog p (s := s) (U.i _ v) (Sum.elim 0 v) := by
  constructor
  · intro i; cases i with
    | inl => exact dvd_zero _
    | inr => exact h _
  intro n T _ u φ e hd
  rw [map_nsmul, UVBase.mapPt_i,
    show φ ∘ Sum.elim (0 : Fin U.n → R) v =
      Sum.elim (0 : Fin U.n → T) (φ ∘ v) by funext i; cases i <;> simp,
    tiny_snd, ← map_nsmul,Nat.cast_smul_eq_nsmul]
  rfl

end Coord

lemma faint_i_iff (p : ℕ) (s : K →+* R) (v : Fin U.n → R) :
    Faint (s := s) (p : R) (U.i _ v) ↔ ∀ i, (p : R) ∣ v i := by
  constructor
  · intro h i
    let I := Ideal.span {(p : R)}
    let π := Ideal.Quotient.mk I
    have := h π rfl (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _))
    rw [UVBase.mapPt_i] at this
    have : π ∘ v = 0 := U.inj _ (this.trans (map_zero _).symm)
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun this i))
  · intro h T _ u φ e he
    rw [UVBase.mapPt_i,
      show (fun i => φ (v i)) = 0 from funext fun i =>
        zero_dvd_iff.mp (he ▸ map_dvd φ (h i)),map_zero]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
