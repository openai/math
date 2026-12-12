module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.BlockCoordinates
import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.SplitBasis

/-!
# Integral projections and complements of bounded cost
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems Matrix
open GrowthBounds

local notation "qt" => algebraMap ℚ ℚ_[2]
local notation "qc" => algebraMap ℚ ℂ
theorem rightPaid (s t : GrowthTerm) :
    BoundExists fun u => ∀ (N J : Type) [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
      (r : ThermalInput) (M : Matrix N J ℚ) (L : Matrix J N ℚ),
      Fintype.card N = Fintype.card J →
      WithinBound r (Fintype.card N) s → WithinBound r M t → M * L = 1 →
      L * M = 1 ∧ WithinBound r L u := by
  start_ticket
  intro N J _ _ _ _ r M L dim hc hm h
  let e := Fintype.equivOfCardEq dim
  let A := M.submatrix id e
  let B := L.submatrix e id
  have ha : WithinBound r A t := .mat (fun i j => hm.entry i (e j))
  have m : A * B = 1 := by
    rw [show A * B = _ from (submatrix_mul _ _ _ _ _ e.bijective).symm,h]
    rfl
  constructor
  · have w := submatrix_mul L M e id e Function.bijective_id
    change _ = B * A at w
    rw [mul_eq_one_comm.mp m, ← submatrix_one _ e.injective] at w
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact congrFun (congrFun w i) j
  apply WithinBound.mat
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  change WithinBound _ (B i j) _
  rw [← inv_eq_right_inv m,Matrix.inv_def, Ring.inverse_eq_inv]
  exact (WithinBound.det hc ha).inv.mul ((WithinBound.adjugate hc ha).entry i j)
variable {N n : Type} [DecidableEq N] [Fintype N] [Fintype n]

local notation "iq" => algebraMap ℤ ℚ

private lemma small (k : Type) [Fintype k]
    (c : Matrix N n ℚ)
    (dim : Fintype.card N = Fintype.card n + Fintype.card k)
    (inj : ∀ v, c.map qc *ᵥ v = 0 → v = 0)
    (C : Matrix N n ℤ) (ec : C.map iq = c)
    (b : ℕ) (pos : 1 ≤ b) (hc : OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Box C b) :
    ∃ (r : Matrix N k ℤ) (q : Matrix k N ℤ) (l : Matrix n N ℚ),
      OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.Box r (Fintype.card N * b) ∧
      c * l + r.map iq * q.map iq = 1 := by
  obtain ⟨W,d,H,hf,-,w⟩ := hc.fullSpan le_rfl pos
  have size : W.s.card = Fintype.card n := by
    have m : (c.map qc) = C.map (Int.castRingHom ℂ) := by rw [← ec]; ext; simp
    rw [← W.finrank_over (R := ℂ),hf.over_eq_span
      (isUnit_iff_ne_zero.mpr (by exact_mod_cast hf.d_pos.ne')), ← m, ← range_mulVecLin,
      LinearMap.finrank_range_of_inj, Module.finrank_pi]
    exact (injective_iff_map_eq_zero _).mpr inj
  let e : k ≃ W.rest.s := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe]
    change _ = W.sᶜ.card
    rw [Finset.card_compl,size,dim,Nat.add_sub_cancel_left])
  refine ⟨W.rest.incl.submatrix id e,W.rest.coord.submatrix e id,
    (d : ℚ)⁻¹ • H.map iq, fun i j => w i (e j), ?_⟩
  rw [Matrix.mul_smul, ← ec, ← sky_mul,hf.lower, Matrix.map_smul iq d (map_nsmul iq d),
    ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by exact_mod_cast hf.d_pos.ne'),
    ← sky_mul, ← submatrix_mul _ _ _ _ _ e.bijective]
  change W.proj.map iq + W.rest.proj.map iq = _
  rw [← sky_add,W.proj_add_rest,sky_one]

theorem boundedComplement (s t : GrowthTerm) : BoundExists fun u =>
    ∀ (N n k : Type) [Fintype N] [DecidableEq N]
      [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
      (r : ThermalInput) (c : Matrix N n ℚ),
      Fintype.card N = Fintype.card n + Fintype.card k →
      (∀ v, c.map qc *ᵥ v = 0 → v = 0) →
      IntegralMatrix ℤ c → WithinBound r (Fintype.card N) s → WithinBound r c t →
      ∃ F : BlockCoordinates c k, IntegralMatrix ℤ F.q ∧ IntegralMatrix ℤ F.r ∧ WithinBound r F.unpack u ∧ WithinBound r F.pack u := by
  let t' := t.join (.const 1)
  let z := GrowthTerm.rise.chain (s.join t')
  let a := t'.join z
  refine ⟨a.join (rightPaid s a).bill, ?_⟩
  intro N n k _ _ _ _ _ _ r c dim inj w hN hc
  obtain ⟨C,rfl⟩ := w
  let b := max (t.eval r.m) 1
  have hb : WithinBound r b t' := WithinBound.max (le_refl _) .num
  obtain ⟨R,Q,L,box,h⟩ := small k _ dim inj C rfl b (le_max_right ..)
    (fun i j => le_trans (by simpa using (hc.entry i j).numerator.natAbs.le) (le_max_left _ _))
  have m : WithinBound r (fromCols (C.map iq) (R.map iq)) a := by
    apply WithinBound.mat
    rintro i (j|j)
    · exact (hc.entry i j).of_left.of_left
    · change WithinBound r (iq (R i j)) _
      have hx : WithinBound r (R i j).natAbs z := (hN.natMul hb).smaller (box i j)
      refine ⟨?_,?_⟩
      · change WithinBound r (iq (R i j)).num.natAbs _
        simpa using (hx.of_right (s := t'))
      · change WithinBound r (iq (R i j)).den _
        simpa using (((WithinBound.num (r := r) (n := 1)).of_right (s := t)).of_left (s := z))
  have mul : fromCols (C.map iq) (R.map iq) * fromRows L (Q.map iq) = 1 := by
    rw [fromCols_mul_fromRows,h]
  obtain ⟨left,pr⟩ := (rightPaid s a).pay _ _ _ _ _ (by rw [Fintype.card_sum,dim]) hN m mul
  exact ⟨⟨_,_,_,left,mul⟩,⟨Q,rfl⟩,⟨R,rfl⟩,m.of_left,pr.of_right⟩
