module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ComplexBounds
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FlagCharts

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Pricing flag gauges
-/
open LaurentPolynomial Matrix GrowthBounds
open Polynomial hiding C eval₂
variable {r : ThermalInput} {a q s t : GrowthTerm}
variable {R : Type} [CommRing R] [HeightBound R]

namespace LaurentComplex
open OAI.NumberTheory.Transcendence.MatrixApprox

lemma size_fee : ComplexEstimates R a fun r _ _ _ _ U u => WithinBound r U.size u := by
  start_ticket
  intro r n _ _ d U h
  have hin {A : Matrix n n (LP R)} (ha : WithinBound r A a) : WithinBound r (ink A) a :=
    sup_fee fun i _ => sup_fee fun j _ => width_fee (ha.entry i j)
  exact ((amp_fee (light_δ h)).add (hin (light_s h).val)).add (hin (light_s h).unitInv.val)

lemma limit_fee : ComplexEstimates R a fun r _ _ _ _ U u => WithinBound r U.limit u := by
  start_ticket
  intro r n _ _ d U h
  exact (amp_fee (light_grade h)).add .fixed

lemma shade_fee : BoundExists fun u =>
    ∀ {r} {n : Type} [Finite n] {x : n → R}, WithinBound r x t → ∀ e p, WithinBound r (shade e p x) u := by
  start_ticket
  intro r n _ x hx e p
  apply WithinBound.pi; intro i; rw [shade_apply]
  exact WithinBound.ite _ .fixed (hx.ap i)

variable [BoundedArithmetic R]

lemma slotsRaw_fee : ComplexEstimates R a fun r n _ _ d U u =>
    ∀ {M} {x : Src n d M → R}, WithinBound r M s → WithinBound r x t →
      ∀ p, WithinBound r (U.slotsRaw M p x) u := by
  start_ticket
  intro r n _ _ d U h M x hM hx p
  rw [slotsRaw_eq, right_eq, left_eq, face_eq, tail_symm_eq, face_symm_eq]
  have hc := light_card h
  have hm := (((WithinBound.num (n := 2)).mul hM).add (light_d h)).add (.num (n := 1))
  have l := pack_fee.pay (idx_fee.pay hc hM) hM (hM.intCast.neg.pair
    (show WithinBound r (x ∘ Sum.inl) t from fun i => hx.ap _))
  have rv := pack_fee.pay (idx_fee.pay hc hm) hm (((WithinBound.fixed (x := (-2:ℤ))).mul hM.intCast).pair
    (show WithinBound r (x ∘ Sum.inr) t from fun i => hx.ap _))
  have l' := D_fee.pay h (WithinBound.mulVec hc (light_s h).unitInv.val
    (shade_fee.pay l U.grade p))
  have rv' := WithinBound.mulVec hc (light_t h).unitInv.val (shade_fee.pay rv U.grade (p-1))
  apply WithinBound.mulVec hc (light_s h).val
  apply WithinBound.pi; intro i
  exact (rv'.ap i).add (l'.ap i)

lemma reading_fee : ComplexEstimates R a fun r n _ _ d U u =>
    ∀ {M} {x : Src n d M → R}, WithinBound r M s → WithinBound r x t →
      ∀ p, WithinBound r (U.reading M p x) u := by
  start_ticket
  intro r n _ _ d U h M x hM hx p
  rw [reading_eq, face_symm_eq]
  apply WithinBound.mulVec (light_card h) (light_s h).unitInv.val
  apply WithinBound.pi; intro i
  exact trim_fee.pay _ ((slotsRaw_fee.pay h hM hx p).ap i)

lemma board_fee : ComplexEstimates R a fun r _ _ _ _ U u =>
    ∀ {M}, WithinBound r M s → ∀ p, WithinBound r (U.board M p) u := by
  start_ticket
  intro r n _ _ d U h M hM p
  apply WithinBound.mat; intro i j
  rw [board_eq, cycleConstraints_eq, window_apply]
  exact ((slotsRaw_fee.pay h hM (single_fee.pay j) p).ap _).amCoeff _

omit [BoundedArithmetic R] in
lemma pick_fee : BoundExists fun u =>
    ∀ {r} {v w : Type} [Fintype v] [Fintype w] [DecidableEq v] (f : w → v),
      WithinBound r (basisMap R f) u := by
  start_ticket
  intro r v w _ _ _ f
  apply WithinBound.mat; intro i j
  rw [basisMap_apply]
  exact WithinBound.ite _ .fixed .fixed

lemma signal_fee : BoundExists fun u =>
    ∀ {r} {v w : Type} [Fintype v] [Fintype w] [DecidableEq v] [DecidableEq w]
      {A : Matrix w v R},
      WithinBound r (Fintype.card v) q → WithinBound r (Fintype.card w) s → WithinBound r A t →
      ∀ f j, WithinBound r (Kernel.signal A f j) u := by
  start_ticket
  intro r v w _ _ _ _ A hv hw h f j
  have hs := (pick_fee (R := R)).pay (r := r) f
  have hm := WithinBound.matMul hv h hs
  have he := WithinBound.matMul hw (WithinBound.matMul hw hs (WithinBound.adjugate hw hm)) h
  apply WithinBound.pi; intro i
  rw [Kernel.signal, Matrix.col_apply, Kernel.proj, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  exact ((WithinBound.det hw hm).mul (WithinBound.ite _ .fixed .fixed)).sub (he.entry i j)

lemma beam_fee : ComplexEstimates R a fun r _ _ _ _ U u =>
    ∀ {M}, WithinBound r M s → ∀ {p} (k : U.Key M p), WithinBound r (U.beam k) u := by
  start_ticket
  intro r n _ _ d U h M hM p k
  apply reading_fee.pay h hM
  have hc := light_card h
  have hx := idx_fee.pay hc hM
  unfold input
  apply signal_fee.pay
  · rw [Fintype.card_sum]
    exact hx.add (idx_fee.pay hc (((WithinBound.num.mul hM).add (light_d h)).add .fixed))
  · exact hx.smaller (Fintype.card_subtype_le _)
  · exact board_fee.pay h hM p

lemma chart_fee [Algebra ℚ R] [BoundedScalars R] : ComplexEstimates R a fun r _ _ _ _ U u =>
    ∀ {e} (k : U.Pick U.size e), OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.InScale U.limit e →
      WithinBound r (U.chart e k,e) u := by
  start_ticket
  intro r n _ _ d U h e k he
  apply WithinBound.pair
  · apply WithinBound.mat; intro i j
    exact (cl_fee.pay h (beam_fee.pay h (size_fee.pay h) (k j))).ap i
  · apply WithinBound.pi; intro i
    have he' := he i
    exact (limit_fee.pay h).smaller (show (e i).natAbs ≤ U.limit by omega)
