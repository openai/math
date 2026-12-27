module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Unramified

/-!
# The unramified constants for smooth crystalline periods

We write `Snow p` for the maximal unramified extension (not completed).
We also use an elementary Weil group `WeilP p`, pairs of automorphism
and degree, with arithmetic sign.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function Filter Topology

namespace BSD.Common.Hodge

variable (p : Nat.Primes)

/-- The maximal unramified extension of ℚp. -/
def Snow : Type := maxUnr p

/-- Weil elements at p, with arithmetic degree. -/
@[ext]
structure WeilP where
  gal : Gp p
  deg : ℤ
  degree : localDegreeMap ℚ_[p] gal = ZHat.gen ^ deg

namespace WeilP

variable {p}

instance : Group (WeilP p) where
  one := ⟨1, 0, by rw [map_one, zpow_zero]⟩
  mul x y := ⟨x.gal * y.gal, x.deg + y.deg, by rw [map_mul, x.degree, y.degree, zpow_add]⟩
  inv x := ⟨x.gal⁻¹, -x.deg, by rw [map_inv, x.degree, zpow_neg]⟩
  one_mul _ := WeilP.ext (one_mul _) (zero_add _)
  mul_one _ := WeilP.ext (mul_one _) (add_zero _)
  mul_assoc _ _ _ := WeilP.ext (mul_assoc ..) (add_assoc ..)
  inv_mul_cancel _ := WeilP.ext (inv_mul_cancel _) (neg_add_cancel _)

def proj : WeilP p →* Gp p := ⟨⟨gal, rfl⟩, fun _ _ => rfl⟩

def d : WeilP p →* Multiplicative ℤ := ⟨⟨fun x => .ofAdd x.deg, rfl⟩, fun _ _ => rfl⟩

@[simp] lemma gal_one : (1 : WeilP p).gal = 1 := rfl
@[simp] lemma deg_one : (1 : WeilP p).deg = 0 := rfl
@[simp] lemma gal_mul (x y : WeilP p) : (x*y).gal = x.gal * y.gal := rfl
@[simp] lemma deg_mul (x y : WeilP p) : (x*y).deg = x.deg + y.deg := rfl
@[simp] lemma gal_inv (x : WeilP p) : x⁻¹.gal = x.gal⁻¹ := rfl
@[simp] lemma deg_inv (x : WeilP p) : x⁻¹.deg = -x.deg := rfl

@[simp] lemma gal_zpow (x : WeilP p) (n : ℤ) : (x^n).gal = x.gal ^ n :=
  map_zpow proj x n

@[simp] lemma deg_zpow (x : WeilP p) (n : ℤ) : (x^n).deg = n*x.deg := by
  rw [← smul_eq_mul]
  exact congrArg Multiplicative.toAdd (map_zpow d x n)

@[simp] lemma gal_pow (x : WeilP p) (n : ℕ) : (x^n).gal = x.gal ^ n :=
  map_pow proj x n

@[simp] lemma deg_pow (x : WeilP p) (n : ℕ) : (x^n).deg = (n:ℤ)*x.deg :=
  zpow_natCast x n ▸ x.deg_zpow _

variable (p)

/-- An arithmetic Frobenius lift in the Weil group. -/
def frob : WeilP p :=
  ⟨localFrob ℚ_[p], 1, by rw [localDegreeMap_frob, zpow_one]⟩

@[simp] lemma gal_frob : (frob p).gal = localFrob ℚ_[p] := rfl
@[simp] lemma deg_frob : (frob p).deg = 1 := rfl

/-- Inertia in Weil. -/
def inertia : localInertia ℚ_[p] →* WeilP p where
  toFun g := ⟨g, 0, by rw [zpow_zero]; exact localDegreeMap_eq_one_iff.mpr g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma gal_inertia (g) : (inertia p g).gal = g := rfl
@[simp] lemma deg_inertia (g) : (inertia p g).deg = 0 := rfl

lemma dense_proj : DenseRange (proj (p := p)) := by
  apply (dense_localFrob_inertia ℚ_[p]).mono
  rintro _ ⟨⟨n, g⟩, rfl⟩
  exact ⟨frob p ^ n * inertia p g, congrArg (· * (g : Gp p)) (gal_pow _ _)⟩

variable {p}

/-- Conjugate by an arbitrary element of G. -/
def conjBy (g : Gp p) (x : WeilP p) : WeilP p :=
  ⟨g * x.gal * g⁻¹, x.deg, by
    rw [map_mul, map_mul, map_inv, mul_comm (localDegreeMap _ g), mul_inv_cancel_right, x.degree]⟩

end WeilP

namespace Snow

instance : Field (Snow p) := by unfold Snow; infer_instance
instance : Algebra ℚ_[p] (Snow p) :=
  show Algebra ℚ_[p] (maxUnr p) from inferInstance
instance : CharZero (Snow p) :=
  show CharZero (maxUnr p) from inferInstance
instance : Algebra (Snow p) (PadicAlgCl p) :=
  show Algebra (maxUnr p) (PadicAlgCl p) from inferInstance
instance : Algebra (Snow p) (BDR p) :=
  show Algebra (maxUnr p) (BDR p) from inferInstance
instance : IsScalarTower ℚ_[p] (Snow p) (PadicAlgCl p) :=
  show IsScalarTower ℚ_[p] (maxUnr p) (PadicAlgCl p) from inferInstance
instance : IsScalarTower ℚ_[p] (Snow p) (BDR p) :=
  show IsScalarTower ℚ_[p] (maxUnr p) (BDR p) from inferInstance
instance : IsScalarTower (Snow p) (PadicAlgCl p) (BDR p) :=
  show IsScalarTower (maxUnr p) (PadicAlgCl p) (BDR p) from inferInstance

section
variable {p}

def val (x : Snow p) : PadicAlgCl p := algebraMap _ _ x
lemma property (x : Snow p) : x.val ∈ maxUnr p := Subtype.prop x

lemma ext {x y : Snow p} (h : x.val = y.val) : x = y := Subtype.ext h
end

instance : IsGalois ℚ_[p] (Snow p) :=
  show IsGalois ℚ_[p] (maxUnr p) from by unfold maxUnr; infer_instance

def gal : Gp p →* Gal(Snow p/ℚ_[p]) := AlgEquiv.restrictNormalHom (Snow p)

lemma val_gal (g : Gp p) (x : Snow p) : (gal p g x).val = g x.val :=
  g.restrictNormal_commutes (Snow p) x

def sigma : Gal(Snow p/ℚ_[p]) := gal p (localFrob ℚ_[p])

lemma gal_inertia (g : Gp p) (hg : g ∈ localInertia ℚ_[p]) : gal p g = 1 :=
  AlgEquiv.ext fun x => Snow.ext ((val_gal ..).trans (x.property ⟨g,hg⟩))

lemma gal_weil (w : WeilP p) : gal p w.gal = sigma p ^ w.deg := by
  rw [sigma, ← map_zpow, ← div_eq_one, ← map_div]
  apply gal_inertia
  rw [← localDegreeMap_eq_one_iff, map_div, w.degree, map_zpow, localDegreeMap_frob, div_self']

lemma bdr_smul (g : Gp p) (x : Snow p) :
    g • algebraMap _ (BDR p) x = algebraMap _ _ (gal p g x) := by
  rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p), BDR.smul_algebraMap,
    IsScalarTower.algebraMap_apply (Snow p) (PadicAlgCl p) (BDR p)]
  exact congrArg _ (val_gal ..).symm

lemma bdr_mem (x : Snow p) : algebraMap _ (BDR p) x ∈ BDR.cris p := by
  rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p)]
  exact BDR.crisPlus_le_cris p (BDR.maxUnr_crisPlus x.property)

end Snow

variable {p}

namespace Base

variable (K : Base p)

/-- Unramified constants inside Snow. -/
def snow : K.unr →ₐ[ℚ_[p]] Snow p :=
  (IsScalarTower.toAlgHom ℚ_[p] K.unr (PadicAlgCl p)).codRestrict (maxUnr p).toSubalgebra fun a =>
    K.unr_le_maxUnr (K.unr.algebraMap_mem_range a)

lemma snow_val (x : K.unr) : (K.snow x).val = algebraMap _ _ x := rfl

lemma snow_bdr (x : K.unr) :
    algebraMap _ (BDR p) (K.snow x) = algebraMap _ _ x := rfl

lemma sigma_snow (x : K.unr) :
    Snow.sigma p (K.snow x) = K.snow (K.sigma x) := by
  apply Snow.ext
  rw [Snow.sigma, Snow.val_gal, snow_val, snow_val, K.algebraMap_sigma]

lemma snow_gal (x : K.unr) (g : GalAbs K) :
    Snow.gal p (K.iota g) (K.snow x) = K.snow x := by
  apply Snow.ext
  rw [Snow.val_gal, snow_val, IsScalarTower.algebraMap_apply _ K, K.iota_algebraMap]

lemma near_range : Set.range K.iota ∈ 𝓝 1 :=
  K.openEmbedding_iota.isOpen_range.mem_nhds ⟨1,map_one _⟩

end Base

namespace Snow

lemma exists_snow (x : Snow p) : ∃ (K : Base p) (a : K.unr), K.snow a = x := by
  obtain ⟨K,a,e⟩ := exists_unr x.property
  exact ⟨K,a,Snow.ext e⟩

lemma smooth (x : Snow p) : ∀ᶠ g in 𝓝 1, gal p g x = x := by
  obtain ⟨K,a,rfl⟩ := exists_snow x
  exact mem_of_superset K.near_range (by rintro _ ⟨g, rfl⟩; exact K.snow_gal a g)

lemma sigma_fixed {x : Snow p} (h : sigma p x = x) :
    ∃ a : ℚ_[p], algebraMap _ _ a = x := by
  have hg (g : Gp p) : gal p g x = x := by
    refine GalAbs.local_induction (P := fun g => gal p g x = x)
      g (fun τ hτ => ?_) h (fun τ υ ht hu => ?_) ?_
    · rw [gal_inertia p _ hτ]; rfl
    · rw [map_mul, AlgEquiv.mul_apply, hu, ht]
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro g hg
      have hc : Tendsto (fun h => g⁻¹*h) (𝓝 g) (𝓝 1) :=
        inv_mul_cancel g ▸ (continuous_const.mul continuous_id').tendsto g
      refine mem_of_superset (hc.eventually (smooth x)) fun h e hh => hg ?_
      change gal p h x = x at hh
      change gal p g x = x
      calc
        _ = gal p (g*(g⁻¹*h)) x := by rw [map_mul, AlgEquiv.mul_apply, e]
        _ = x := by rw [mul_inv_cancel_left, hh]
  have he : x.val ∈ (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥]
    intro g
    change g.val x.val = x.val
    rw [← val_gal, hg]
  obtain ⟨a, ha⟩ := he
  exact ⟨a, Snow.ext ha⟩

end Snow

lemma Base.exists_degree (p : Nat.Primes) (n : ℕ) (hn : 0 < n) :
    ∃ K : Base p, localDeg ℚ_[p] K = n :=
  ⟨Base.ofField (LocalFld.ur ℚ_[p] ⟨n,hn⟩), LocalFld.localDeg_ur ℚ_[p] ⟨n,hn⟩⟩

/-! ## Smooth Frobenius descent -/

namespace Snow

open Module

variable {M : Type*} [AddCommGroup M] [Module (Snow p) M] [Module ℚ_[p] M]
  (f : End ℚ_[p] M) (hf : ∀ (a : Snow p) x, f (a • x) = sigma p a • f x)
include hf

/-- Descent on the periodic vectors of a sigma-linear operator. -/
lemma mem_span_fixed (x : M) (n : ℕ) (hn : 0 < n) (hx : (f ^ n) x = x) :
    x ∈ Submodule.span (Snow p) {y | f y = y} := by
  obtain ⟨K,d⟩ := Base.exists_degree p n hn
  have hp (a : K.unr) (i : ℕ) :
      (f ^ i) (K.snow a • x) = K.snow ((K.sigma ^ i) a) • (f ^ i) x := by
    induction i with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', End.mul_apply, ih, hf, K.sigma_snow]; rfl
  have ha (a : K.unr) :
      f (∑ i : Fin n, (f ^ i.val) (K.snow a • x)) =
      ∑ i : Fin n, (f ^ i.val) (K.snow a • x) := by
    have last : (f ^ n) (K.snow a • x) = K.snow a • x := by
      rw [hp, hx, ← d, K.sigma_pow]; rfl
    have e := Finset.sum_range_succ' (fun i => (f ^ i) (K.snow a • x)) n
    rw [Finset.sum_range_succ, last, pow_zero, End.one_apply] at e
    rw [Fin.sum_univ_eq_sum_range (fun i => (f ^ i) (K.snow a • x)), map_sum]
    simpa only [pow_succ', End.mul_apply] using (add_right_cancel e).symm
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq
    (W := Submodule.span (Snow p) {y | f y = y}), Submodule.mem_dualCoannihilator]
  intro l hl
  let j (i : Fin n) := K.snow.comp (K.sigma ^ i.val).toAlgHom
  have hj : Injective j := by
    intro i k h
    apply Fin.ext
    have he : orderOf K.sigma = n := Nat.dvd_antisymm
      (d ▸ orderOf_dvd_of_pow_eq_one K.sigma_pow)
      (d ▸ (K.sigma_pow_eq_one_iff _).mp (pow_orderOf_eq_one _))
    refine pow_injOn_Iio_orderOf (x := K.sigma)
      (by rw [he]; exact i.isLt) (by rw [he]; exact k.isLt) ?_
    exact AlgEquiv.ext fun a => K.snow.injective (DFunLike.congr_fun h a)
  have hz : ∑ i : Fin n, l ((f ^ i.val) x) • (j i).toLinearMap = 0 := by
    ext a : 1
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    convert (Submodule.mem_dualAnnihilator l).mp hl _ (Submodule.subset_span (ha a)) using 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]; rfl
  have hz0 := Fintype.linearIndependent_iff.mp
    ((linearIndependent_algHom_toLinearMap ..).comp j hj) _ hz ⟨0,hn⟩
  simpa using hz0

variable [Module.Finite (Snow p) M] [IsScalarTower ℚ_[p] (Snow p) M]

/-- If `f` acts periodically then `M` descends to ℚp via `f`-fixed vectors. -/
lemma descent (h : ∀ x : M, ∃ n : ℕ, 0 < n ∧ (f^n) x = x) :
    ∃ (b : Basis (Fin (finrank (Snow p) M)) (Snow p) M)
      (c : Basis (Fin (finrank (Snow p) M)) ℚ_[p] (LinearMap.ker (f-1))),
      ∀ i, (c i).val = b i := by
  have hs : ⊤ ≤ Submodule.span (Snow p) {x | f x = x} := by
    intro x _
    obtain ⟨n,g,e⟩ := h x
    exact mem_span_fixed f hf x n g e
  let a := Basis.ofSpan hs
  let b := a.reindex (a.indexEquiv (finBasis (Snow p) M))
  have hb (i) : f (b i) = b i := by
    rw [show b i = _ from a.reindex_apply _ _]
    exact Basis.ofSpan_subset hs ⟨_,rfl⟩
  have e : Submodule.span ℚ_[p] (Set.range b) = LinearMap.ker (f-1) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact sub_eq_zero.mpr (hb i)
    intro x hx
    have hfx : f x = x := sub_eq_zero.mp hx
    have fix : ∀ i, sigma p (b.repr x i) = b.repr x i := by
      refine Fintype.linearIndependent_iffₛ.mp b.linearIndependent _ _ ?_
      simpa only [map_sum, hf, hb] using
        ((congrArg f (b.sum_repr x)).trans (hfx.trans (b.sum_repr x).symm))
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨r, hr⟩ := sigma_fixed (fix i)
    rw [← hr, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  refine ⟨b, (b.restrictScalars ℚ_[p]).map (LinearEquiv.ofEq _ _ e), fun i => ?_⟩
  rw [Basis.map_apply]
  exact b.restrictScalars_apply _ i

end Snow
end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
