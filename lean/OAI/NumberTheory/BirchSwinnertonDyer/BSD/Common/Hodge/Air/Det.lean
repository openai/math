module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Air
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction

/-!
# Air determinant

If the smooth crystalline periods have full dimension and Galois
determinant is cyclotomic, the linear Weil action has determinant
p to the degree. The period volume normalized by t is smooth and
thus lies in the unramified field.
-/

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Air

open Module

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ_[p] V)
    (h : ∀ g, LinearMap.det (V.ρ g) = chiQp p g)

private def col (x : ι → Air p V) : Matrix ι ι (BDR p) :=
  Matrix.of fun i j => (x j).val (b.coord i)

private def vol (x : ι → Air p V) : BDR p :=
  BDR.t p * (col b x).det

include h in
private lemma vol_gal (x : ι → Air p V) (g : Gp p) :
    vol b (fun i => gal p V g (x i)) = g • vol b x := by
  let f := MulSemiringAction.toRingHom _ (BDR p) g
  have e : col b (fun i => gal p V g (x i)) =
      (algebraMap ℚ_[p] (BDR p)).mapMatrix (LinearMap.toMatrix b b (V.ρ g)) *
      f.mapMatrix (col b x) := by
    ext i j
    change Periods.gal (base p) V g (x j).val (b.coord i) = _
    rw [← Periods.sum_coord b (x j).val, map_sum, Periods.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Periods.gal_smul, Periods.gal_pure, Periods.smul_apply, Periods.pure_apply,
      smul_eq_mul, mul_comm]
    change _ = algebraMap _ _ (LinearMap.toMatrix b b (V.ρ g) i k) * _
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [vol, vol, e, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det,
    LinearMap.det_toMatrix, h, smul_mul', BDR.smul_t', Algebra.smul_def,
    ← mul_assoc, mul_comm (BDR.t p)]
  rfl

variable [Module.Finite ℚ_[p] V]

private lemma vol_phi (x : ι → Air p V) :
    vol b x ∈ BDR.cris p ∧
    BDR.phi (vol b x) = p * vol b (fun i => phi p V (x i)) := by
  let j := (BDR.cris p).val.toRingHom
  let f : (BDR.cris p) →+* BDR p :=
    { toFun := fun a => BDR.phi a
      map_one' := BDR.phi_one
      map_mul' := fun a b => BDR.phi_mul (BDR.cris_le_st p a.property)
        (BDR.cris_le_st p b.property)
      map_zero' := map_zero BDR.phi
      map_add' := fun _ _ => map_add BDR.phi _ _ }
  let X : Matrix ι ι (BDR.cris p) := Matrix.of fun i k => ⟨_,(x k).mem_cris (b.coord i)⟩
  unfold vol
  rw [show col b x = j.mapMatrix X from rfl,
      show col b (fun i => phi p V (x i)) = f.mapMatrix X from rfl,
      ← j.map_det, ← f.map_det]
  have h1 : j X.det ∈ BDR.cris p := X.det.property
  refine ⟨(BDR.cris p).mul_mem (BDR.t_mem_cris p) h1, ?_⟩
  rw [BDR.phi_mul (BDR.cris_le_st p (BDR.t_mem_cris p)) (BDR.cris_le_st p h1),
      BDR.phi_t, mul_assoc]
  rfl

include h

private lemma vol_unr (x : ι → Air p V) :
    ∃ a : Snow p, algebraMap _ (BDR p) a = vol b x := by
  obtain ⟨K,y,hy⟩ := exists_lift_family x
  have fix (g : GalAbs K) : K.iota g • vol b x = vol b x := by
    rw [← vol_gal b h]
    congr 1
    exact funext fun i => by rw [← hy i, ofCris_gal]
  obtain ⟨a,ha⟩ := Kind.fixed_frac (k := .cris) K (Kind.mem_frac (vol_phi b x).1) fix
  exact ⟨K.snow a,(K.snow_bdr _).trans ha⟩

-- Galois and φ equations on the volume coordinates.
private lemma vol_weil (x : ι → Air p V) (w : WeilP p) :
    vol b (fun i => weil p V w (x i)) = (p : BDR p)^w.deg * vol b x := by
  choose u hu using vol_unr b h
  let F := Snow.sigma p
  have hp : (p : Snow p) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have step (z) : F (u z) = p * u (fun i => phi p V (z i)) := by
    apply (algebraMap _ (BDR p)).injective
    rw [map_mul, map_natCast, hu, ← (vol_phi b z).2, ← hu]
    obtain ⟨K,a,ha⟩ := Snow.exists_snow (u z)
    unfold F
    rw [← ha, K.sigma_snow, K.snow_bdr, K.snow_bdr, BDR.phi_unr]
  have it (z) (n : ℤ) : (F ^ n) (u z) =
      (p : Snow p)^n * u (fun i => (phi p V ^ n) (z i)) := by
    induction n using int_induction with
    | h => rw [zpow_zero, zpow_zero, zpow_zero, one_mul]; rfl
    | hs n =>
      rw [add_comm, zpow_add, zpow_one, AlgEquiv.mul_apply]
      nth_rw 1 [← F.injective.eq_iff]
      rw [map_mul, map_zpow₀, map_natCast, step, ← mul_assoc, mul_comm _ (p : Snow p),
        zpow_add₀ hp, zpow_one, zpow_add, zpow_one]
      rfl
  simp_rw [weil_apply]
  rw [vol_gal b h, ← hu, Snow.bdr_smul, Snow.gal_weil, it, map_mul, map_zpow₀,
    map_natCast, hu]
  simp_rw [← LinearEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
  rfl

include b in
private lemma vol_det (c : Basis ι (Snow p) (Air p V)) (w : WeilP p) :
    LinearMap.det (weil p V w) = (p : Snow p)^w.deg := by
  have hn : vol b c ≠ 0 := by
    let u := Periods.pureBasis b
    let v i := (c i).val
    have he : col b c = u.toMatrix v :=
      Matrix.ext fun i j => (Periods.pureBasis_repr ..).symm
    rw [vol, he, ← Basis.det_apply]
    refine mul_ne_zero (BDR.t_ne_zero _) (u.is_basis_iff_det.mp ?_).ne_zero
    have hi := linearIndependent_val c.linearIndependent
    exact ⟨hi, Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hi).trans (finrank_eq_card_basis u).symm)⟩
  have he : col b (fun i => weil p V w (c i)) = col b c *
      (algebraMap (Snow p) (BDR p)).mapMatrix (LinearMap.toMatrix c c (weil p V w)) := by
    ext i j
    change (weil p V w (c j)).val (b.coord i) = _
    rw [← c.sum_repr (weil p V w (c j)), val_sum, Periods.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [val_smul, Periods.smul_apply, Algebra.smul_def, mul_comm, ← LinearMap.toMatrix_apply]
    rfl
  apply (algebraMap _ (BDR p)).injective
  apply mul_right_cancel₀ hn
  rw [map_zpow₀, map_natCast, ← vol_weil b h _ w, vol, vol,
    he, Matrix.det_mul, ← RingHom.map_det, LinearMap.det_toMatrix]
  ring

theorem det_weil (hd : finrank (Snow p) (Air p V) = finrank ℚ_[p] V) (w : WeilP p) :
    LinearMap.det (weil p V w) = (p : Snow p)^w.deg :=
  vol_det (finBasis ℚ_[p] V) h (finBasisOfFinrankEq _ _ hd) w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Air
