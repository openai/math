module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Unramified
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRegular

/-!
# Frobenius on periods

Semilinearity. The residue-degree-th power of Frobenius is linear; dimension
of its fixed points by elementary descent.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Module

/-! ## A dimension lemma -/

namespace Frobenius
variable {F L V : Type*} [Field F] [Field L] [Algebra F L] [AddCommGroup V]
    [Module F V] [Module L V] [IsScalarTower F L V]

lemma trace_zero (σ : Gal(L/F)) (f : End F V)
    (hf : ∀ a v, f (a • v) = σ a • f v) (hσ : σ ≠ 1) :
    LinearMap.trace F V f = 0 := by
  obtain ⟨a,ha⟩ : ∃ a, σ a ≠ a := by
    by_contra! h; exact hσ (AlgEquiv.ext h)
  let u : End F V := (σ a - a)⁻¹ • f
  let g : End F V := a • 1
  have e : f = u*g - g*u := by
    ext x
    change _ = (σ a - a)⁻¹ • f (a • x) - a • (σ a - a)⁻¹ • f x
    rw [hf, smul_comm a, ← smul_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr ha)]
  rw [e, map_sub, LinearMap.trace_mul_comm F u, sub_self]

variable (σ : Gal(L/F)) (f : End F V)
    (hf : ∀ a v, f (a • v) = σ a • f v)

omit [IsScalarTower F L V] in
include hf in
lemma pow_smul (n : ℕ) (a : L) (x : V) :
    (f ^ n) (a • x) = (σ ^ n) a • (f ^ n) x := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ', pow_succ', End.mul_apply, ih, hf]; rfl

include hf in
lemma finrank_fixed [CharZero F] [Module.Finite F V]
    (d : ℕ) (hd : 0 < d) (hd' : d = finrank F L)
    (hσ : ∀ n < d, n ≠ 0 → σ ^ n ≠ 1)
    (g : End L V) (hg : ∀ x, g x = (f ^ d) x) :
    finrank L (LinearMap.ker (g - 1)) = finrank F (LinearMap.ker (f - 1)) := by
  let M := LinearMap.ker (g - 1)
  let N := LinearMap.ker (f - 1)
  have hM (x) : x ∈ M ↔ (f ^ d) x = x := by
    change g x - x = 0 ↔ _
    rw [sub_eq_zero,hg]
  have hN (x) : x ∈ N ↔ f x = x := sub_eq_zero
  have pn (x : N) (n : ℕ) : (f ^ n) x = x := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n hn => rw [pow_succ', End.mul_apply, hn]; exact (hN _).mp x.2
  let i : N →ₗ[F] M := Submodule.inclusion (show N ≤ M.restrictScalars F from
    fun x hx => (hM x).mpr (pn ⟨x,hx⟩ d))
  let u (n : ℕ) : End F M :=
    (f ^ n).restrict (p := M.restrictScalars F) (q := M.restrictScalars F) (by
      intro x hx
      apply (hM _).mpr
      rw [← End.mul_apply, ← pow_add, add_comm, pow_add, End.mul_apply, (hM _).mp hx])
  let s := ∑ n ∈ Finset.range d, u n
  have hs (x : M) : (s x : V) = ∑ n ∈ Finset.range d, (f ^ n) x := by
    dsimp only [s]
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    rfl
  let r : M →ₗ[F] N :=
    (((M.restrictScalars F).subtype).comp s).codRestrict N (by
      intro x
      apply (hN _).mpr
      change f (s x) = (s x : V)
      rw [hs, map_sum]
      have e := Finset.sum_range_succ' (fun n => (f ^ n) (x : V)) d
      rw [Finset.sum_range_succ, (hM _).mp x.2, pow_zero, End.one_apply] at e
      simpa only [pow_succ', End.mul_apply] using (add_right_cancel e).symm)
  have ir : i.comp r = s := rfl
  have ri : r.comp i = d • (1 : End F N) := by
    ext x
    change (s (i x) : V) = d • (x : V)
    rw [hs]
    simp [show (i x : V) = x from rfl, pn]
  have : Module.Finite F M := inferInstanceAs (Module.Finite F (M.restrictScalars F))
  have tr := LinearMap.trace_comp_comm' r i
  rw [ri, map_nsmul, LinearMap.trace_one, nsmul_eq_mul, ir] at tr
  have tr0 : LinearMap.trace F M s = finrank F M := by
    have eu : u 0 = 1 := by
      ext x
      change (f ^ 0) (x : V) = x
      rw [pow_zero]; rfl
    dsimp only [s]
    rw [map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd), eu,
      LinearMap.trace_one]
    exact fun n hn h => trace_zero (σ ^ n) _ (fun a x =>
      Subtype.ext (pow_smul σ f hf n a x)) (hσ n (Finset.mem_range.mp hn) h)
  rw [tr0, ← finrank_mul_finrank F L, ← hd', Nat.cast_mul,
    mul_right_inj' (Nat.cast_ne_zero.mpr hd.ne'), Nat.cast_inj] at tr
  exact tr

end Frobenius

variable {p : Nat.Primes} (K : Base p)

lemma Base.card_residue :
    Nat.card (LocalRes K) = (p : ℕ) ^ localDeg ℚ_[p] K := by
  rw [card_localRes_eq_pow ℚ_[p], card_localRes_padic]

lemma BDR.phi_unr (x : K.unr) :
    phi (algebraMap _ (BDR p) x) = algebraMap _ _ (K.sigma x) := by
  obtain ⟨c,z,rfl⟩ := K.exists_integral_unr x
  rw [algebraMap.smul, map_smul,
    show K.sigma (c • (z : K.unr)) = c • K.sigma z from map_smul K.sigma.toLinearEquiv _ _,
    algebraMap.smul,
    ← K.bdr_unrLift, phi_ainf, K.phi_unrLift, K.bdr_unrLift, K.sigmaInt_val]

variable (V : CRep ℚ_[p] (GalAbs K))

lemma Periods.phi_smul (a : K.unr) (x : Periods p V) (hx : ∀ l, x l ∈ BDR.st p) :
    phi p V (a • x) = K.sigma a • phi p V x := by
  ext l
  have ha : algebraMap _ (BDR p) a ∈ BDR.st p := Kind.coeff_mem .st K _
  rw [phi_apply, smul_apply, smul_apply, phi_apply, Algebra.smul_def,
    BDR.phi_mul ha (hx l), BDR.phi_unr, Algebra.smul_def]

lemma ST.phi_smul (a : K.unr) (x : ST K V) :
    phi K V (a • x) = K.sigma a • phi K V x :=
  D.ext (Periods.phi_smul K V a x.val x.property.2)

lemma Cris.phi_smul (a : K.unr) (x : Cris K V) :
    phi K V (a • x) = K.sigma a • phi K V x :=
  D.ext (Periods.phi_smul K V a x.val (Cris_le_ST K V x.property).2)

lemma Base.sigma_pow_ne_one (n : ℕ) (hn : n < localDeg ℚ_[p] K) (h : n ≠ 0) :
    K.sigma ^ n ≠ 1 :=
  fun e => hn.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h)
    ((K.sigma_pow_eq_one_iff n).mp e))

attribute [local instance] D.padicFinite

namespace Cris

lemma pow_phi_smul (n : ℕ) (a : K.unr) (x : Cris K V) :
    (phi K V ^ n) (a • x) = (K.sigma ^ n) a • (phi K V ^ n) x :=
  Frobenius.pow_smul _ _ (phi_smul K V) n a x

@[expose] def phiLin : End K.unr (Cris K V) where
  __ := phi K V ^ localDeg ℚ_[p] K
  map_smul' a x := by
    change (phi K V ^ localDeg ℚ_[p] K) (a • x) = _
    rw [pow_phi_smul, K.sigma_pow]
    rfl

lemma phiLin_apply (x) : phiLin K V x = (phi K V ^ localDeg ℚ_[p] K) x := rfl

lemma finrank_ker_phiLin [Module.Finite ℚ_[p] V] :
    finrank K.unr (LinearMap.ker (phiLin K V - 1)) =
      finrank ℚ_[p] (LinearMap.ker (phi K V - 1)) :=
  Frobenius.finrank_fixed K.sigma _ (phi_smul K V) _ (localDeg_pos _ _)
    K.unr_degree.symm K.sigma_pow_ne_one _ (phiLin_apply K V)

end Cris

namespace ST

lemma pow_phi_smul (n : ℕ) (a : K.unr) (x : ST K V) :
    (phi K V ^ n) (a • x) = (K.sigma ^ n) a • (phi K V ^ n) x :=
  Frobenius.pow_smul _ _ (phi_smul K V) n a x

@[expose] def phiLin : End K.unr (ST K V) where
  __ := phi K V ^ localDeg ℚ_[p] K
  map_smul' a x := by
    change (phi K V ^ localDeg ℚ_[p] K) (a • x) = _
    rw [pow_phi_smul, K.sigma_pow]
    rfl

lemma phiLin_apply (x) : phiLin K V x = (phi K V ^ localDeg ℚ_[p] K) x := rfl

lemma finrank_ker_phiLin [Module.Finite ℚ_[p] V] :
    finrank K.unr (LinearMap.ker (phiLin K V - 1)) =
      finrank ℚ_[p] (LinearMap.ker (phi K V - 1)) :=
  Frobenius.finrank_fixed K.sigma _ (phi_smul K V) _ (localDeg_pos _ _)
    K.unr_degree.symm K.sigma_pow_ne_one _ (phiLin_apply K V)

end ST

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
