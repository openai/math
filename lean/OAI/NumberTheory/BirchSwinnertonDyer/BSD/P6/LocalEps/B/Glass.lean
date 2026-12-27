module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Crystalline
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

namespace B
open Stock Filter
open scoped Topology

variable {I J : Band}

open Band

-- Core functions, allowing poles at t = 0.

def Mer (p : Nat.Primes) := Localization.Away (period p)
instance : CommRing (Mer p) :=
  inferInstanceAs (CommRing (Localization.Away (period p)))
instance : Algebra (Core p) (Mer p) :=
  inferInstanceAs (Algebra (Core p) (Localization.Away (period p)))
instance : Algebra ℚ_[p] (Mer p) :=
  inferInstanceAs (Algebra ℚ_[p] (Localization.Away (period p)))
instance : IsScalarTower ℚ_[p] (Core p) (Mer p) :=
  inferInstanceAs (IsScalarTower ℚ_[p] (Core p) (Localization.Away (period p)))
instance : IsLocalization.Away (period p) (Mer p) :=
  inferInstanceAs (IsLocalization.Away (period p) (Localization.Away (period p)))

def put (p : Nat.Primes) : Core p →ₐ[ℚ_[p]] Mer p := IsScalarTower.toAlgHom ..

lemma put_unit (p : Nat.Primes) : IsUnit (put p (period p)) :=
  IsLocalization.Away.algebraMap_isUnit ..

lemma put_rep (x : Mer p) :
    ∃ n : ℕ, ∃ y : Core p, put p (period p) ^ n * x = put p y := by
  obtain ⟨⟨y,z⟩,hy⟩ := IsLocalization.surj (Submonoid.powers (period p)) x
  rcases z with ⟨_,n,rfl⟩
  exact ⟨n,y,by rw [← map_pow,mul_comm]; exact hy⟩

variable {A : Type} [CommRing A] [Algebra ℚ_[p] A]
def allow (f : Core p →ₐ[ℚ_[p]] A) (hf : IsUnit (f (period p))) : Mer p →ₐ[ℚ_[p]] A :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (period p))
    (f := f) (by rintro ⟨_,n,rfl⟩; dsimp; rw [map_pow]; exact hf.pow _)

lemma allow_put (f : Core p →ₐ[ℚ_[p]] A) (hf) (x) : allow f hf (put p x) = f x := by
  unfold allow
  rw [IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq ..

lemma allow_inj (f : Core p →ₐ[ℚ_[p]] A) (hf) (h : Function.Injective f) :
    Function.Injective (allow f hf) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,y,hy⟩ := put_rep x
  have : y = 0 := h (by rw [← allow_put f hf y, ← hy, map_mul,hx,mul_zero,map_zero])
  exact ((put_unit p).pow n).mul_right_eq_zero.mp (by rw [hy,this,map_zero])

def see (p : Nat.Primes) : Mer p →ₐ[ℚ_[p]] BDR p :=
  allow (realize p) (by rw [realize_period]; exact (BDR.t_ne_zero p).isUnit)
def L (p : Nat.Primes) : Mer p →ₐ[ℚ_[p]] Tip p := allow (left p) (left_period_unit p)
def R (p : Nat.Primes) : Mer p →ₐ[ℚ_[p]] Tip p :=
  allow (turn p) (by
    rw [turn_period,map_mul]
    exact ((unit_p_core p).map (left p)).mul (left_period_unit p))

@[simp]
lemma see_put (x : Core p) : see p (put p x) = realize p x := allow_put ..
lemma see_inj (p : Nat.Primes) : Function.Injective (see p) := allow_inj _ _ (realize_inj p)

@[simp]
lemma L_put (x : Core p) : L p (put p x) = left p x := allow_put ..
lemma L_inj (p : Nat.Primes) : Function.Injective (L p) := allow_inj _ _ (left_inj p)

@[simp]
lemma R_put (x : Core p) : R p (put p x) = turn p x := allow_put ..
lemma R_inj (p : Nat.Primes) : Function.Injective (R p) := allow_inj _ _ (turn_inj p)

lemma see_range (x : Mer p) :
    see p x ∈ BDR.plus p ↔ ∃ y, put p y = x := by
  refine ⟨fun hx => ?_, by rintro ⟨y,rfl⟩; rw [see_put]; exact realize_plus _⟩
  obtain ⟨n,y,hy⟩ := put_rep x
  obtain ⟨z,hz⟩ := saturated hx n ⟨y,by rw [← see_put,← hy,map_mul,map_pow,see_put,
    realize_period]⟩
  exact ⟨z,see_inj p (by rwa [see_put])⟩

def pair (p : Nat.Primes) := (L p).prod (R p)

instance : NormedCommRing (Mer p) :=
  NormedCommRing.induced _ _ (pair p) (fun _ _ h => L_inj p (congrArg Prod.fst h))
instance : NormedAlgebra ℚ_[p] (Mer p) := NormedAlgebra.induced _ _ _ (pair p)

lemma isometry_pair (p : Nat.Primes) : Isometry (pair p) := fun _ _ => rfl
instance : IsUltrametricDist (Mer p) :=
  ⟨fun x y z => by
    change dist (pair p x) (pair p z) ≤ max (dist (pair p x) (pair p y)) (dist (pair p y) (pair p z))
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, max_max_max_comm]
    exact max_le_max (IsUltrametricDist.dist_triangle_max ..) (IsUltrametricDist.dist_triangle_max ..)⟩

lemma norm_mer (x : Mer p) : ‖x‖ = max ‖L p x‖ ‖R p x‖ := rfl

@[fun_prop] lemma continuous_L (p : Nat.Primes) : Continuous (L p) :=
  (isometry_pair p).continuous.fst
@[fun_prop] lemma continuous_R (p : Nat.Primes) : Continuous (R p) :=
  (isometry_pair p).continuous.snd

lemma norm_put (x : Core p) : ‖put p x‖ = ‖x‖ := by
  rw [norm_mer,L_put,R_put,turn,norm_phi,left]
  exact (norm_boundary x).symm

lemma isometry_put (p : Nat.Primes) : Isometry (put p) :=
  AddMonoidHomClass.isometry_of_norm _ norm_put

def merGal (g : Gp p) : Mer p →ₐ[ℚ_[p]] Mer p :=
  allow ((put p).comp (MulSemiringAction.toAlgHom ℚ_[p] _ g)) (by
    change IsUnit (put p (g • period p))
    have : g • period p = chiQp p g • period p := t_gal_impl g
    rw [this,map_smul]
    rw [Algebra.smul_def]
    exact ((Group.isUnit g |>.map (chiQp p)).map (algebraMap _ _)).mul (put_unit p))

lemma mer_ext {f g : Mer p →ₐ[ℚ_[p]] A}
    (h : ∀ x, f (put p x) = g (put p x)) : f = g :=
  IsLocalization.algHom_ext (Submonoid.powers (period p)) (AlgHom.ext h)

lemma merGal_put (g : Gp p) (x : Core p) :
    merGal g (put p x) = put p (g • x) :=
  allow_put _ _ _

lemma mer_natural {A : Type} [CommRing A] [Algebra ℚ_[p] A] [MulSemiringAction (Gp p) A]
    [SMulCommClass (Gp p) ℚ_[p] A] (f : Mer p →ₐ[ℚ_[p]] A) (g : Gp p)
    (h : ∀ x, f (put p (g • x)) = g • f (put p x)) (y) : f (merGal g y) = g • f y := by
  have : f.comp (merGal g) = (MulSemiringAction.toAlgHom ℚ_[p] A g).comp f :=
    mer_ext fun x => by rw [AlgHom.comp_apply,merGal_put,h]; rfl
  exact DFunLike.congr_fun this y

lemma see_gal (g : Gp p) (x : Mer p) :
    see p (merGal g x) = g • see p x :=
  mer_natural _ g (fun y => by rw [see_put,see_put]; exact realize_gal ..) x

lemma L_gal (g : Gp p) (x : Mer p) :
    L p (merGal g x) = g • L p x :=
  mer_natural _ g (fun y => by rw [L_put,L_put]; exact res_gal ..) x

lemma R_gal (g : Gp p) (x : Mer p) :
    R p (merGal g x) = g • R p x :=
  mer_natural _ g (fun y => by rw [R_put,R_put]; exact phi_gal ..) x

/-! ## Crystalline comparison -/

def wipe (n : ℕ) (x : Mer p) := put p (period p)^n * x
lemma wipe_see (n : ℕ) (x : Mer p) : see p (wipe n x) = BDR.t p ^ n * see p x := by
  simp [wipe,realize_period]
lemma wipe_fil (n : ℕ) (x : Mer p) :
    see p x ∈ BDR.fil p (-n) ↔ ∃ y, put p y = wipe n x := by
  rw [← see_range,wipe_see,BDR.mem_fil,zpow_neg,zpow_natCast,div_inv_eq_mul,mul_comm]

lemma wipe_edge (n : ℕ) (x y : Mer p) :
    R p (wipe n x) = (p.val:ℚ_[p])^n • L p (wipe n y) ↔ R p x = L p y := by
  simp only [wipe,map_mul,map_pow,L_put,R_put]
  conv => lhs; rhs; rw [Algebra.smul_def,map_pow,map_natCast,← mul_assoc,← mul_pow,
    ← map_natCast (left p),← map_mul, ← turn_period]
  rw [← R_put]
  exact (((put_unit p).map (R p)).pow n).mul_right_inj

lemma scale_cris (n : ℕ) (x : BDR p) :
    BDR.t p ^ n * x ∈ BDR.cris p ↔ x ∈ BDR.cris p := by
  refine ⟨fun h => ?_, (BDR.cris p).mul_mem ((BDR.cris p).pow_mem (BDR.t_mem_cris p) _)⟩
  have h' := (BDR.cris p).mul_mem ((BDR.cris p).pow_mem (BDR.t_inv_mem_cris p) n) h
  rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ (BDR.t_ne_zero p))] at h'

lemma scale_phi (n : ℕ) (x : BDR p) (hx : x ∈ BDR.cris p) :
    BDR.phi (BDR.t p ^ n * x) = (p.val:ℚ_[p])^n • (BDR.t p ^ n * BDR.phi x) := by
  have ht := BDR.cris_le_st p (BDR.t_mem_cris p)
  rw [BDR.phi_mul ((BDR.st p).pow_mem ht _) (BDR.cris_le_st p hx), BDR.phi_pow ht, BDR.phi_t,
    Algebra.smul_def,map_pow,map_natCast,mul_pow,mul_assoc]

lemma eventually_fil (x : BDR p) : ∀ᶠ n : ℕ in atTop, x ∈ BDR.fil p (-n) := by
  obtain ⟨i,h⟩ := BDR.exists_fil x
  exact (eventually_ge_atTop (-i).toNat).mono fun n hn => BDR.fil_anti p (by omega : -(n:ℤ) ≤ i) h

lemma see_finite {E : Type*} [AddCommGroup E] [Module ℚ_[p] E] [Module.Finite ℚ_[p] E]
    (f : E →ₗ[ℚ_[p]] Mer p) (A : E → E) (he : ∀ e, R p (f e) = L p (f (A e))) (e : E) :
    see p (f e) ∈ BDR.cris p ∧ BDR.phi (see p (f e)) = see p (f (A e)) := by
  let b := Module.finBasis ℚ_[p] E
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun i => eventually_fil (see p (f (b i)))).exists
  choose g hg using fun i => (wipe_fil n _).mp (hn i)
  let l : E →ₗ[ℚ_[p]] Core p := b.constr ℚ_[p] g
  have hl (i) : put p (l i) = wipe n (f i) := by
    have : (put p).toLinearMap.comp l =
        (put p (period p)^n • LinearMap.id).comp f :=
      b.ext fun j => by change put p (b.constr _ g (b j)) = wipe n (f (b j)); rw [b.constr_basis,hg]
    exact DFunLike.congr_fun this i
  have hlf (i) : realize p (l i) = BDR.t p ^ n * see p (f i) := by rw [← see_put,hl,wipe_see]
  let q := (p.val : ℚ_[p]) ^ n
  have hq : q ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.property.ne_zero)
  have hstep (i) : turn p (l i) = left p (l (q • A i)) := by
    rw [map_smul,map_smul,← R_put,← L_put,hl,hl]
    exact (wipe_edge ..).mpr (he _)
  obtain ⟨hc,y,hy,hfy⟩ := finite_crystalline (LinearMap.range l)
    (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨_,rfl⟩,(hstep i).symm⟩)
    (show l e ∈ _ from ⟨_,rfl⟩)
  rw [hlf,scale_cris] at hc
  rw [hlf,scale_phi _ _ hc, left_inj p (hy.symm.trans (hstep e)), map_smul,map_smul,hlf] at hfy
  exact ⟨hc,mul_left_cancel₀ (pow_ne_zero _ (BDR.t_ne_zero p)) (smul_right_injective _ hq hfy)⟩

private lemma scale_preimage (n : ℕ) (z : BDR p) (hz : z ∈ BDR.cris p) :
    ∃ u ∈ BDR.cris p, BDR.phi u = BDR.t p ^ n * BDR.phi z := by
  let q := (p.val : ℚ_[p]) ^ n
  have hq : q ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.property.ne_zero)
  refine ⟨_,(BDR.cris p).smul_mem ((scale_cris n _).mpr hz) q⁻¹,?_⟩
  rw [map_smul,scale_phi _ _ hz]
  exact inv_smul_smul₀ hq _

lemma see_preimage (z : BDR p) (hz : z ∈ BDR.cris p) :
    ∃ x, see p x = BDR.phi z := by
  obtain ⟨n,h⟩ := (eventually_fil (BDR.phi z)).exists
  obtain ⟨u,hu,hfu⟩ := scale_preimage n z hz
  rw [BDR.mem_fil,zpow_neg,zpow_natCast,div_inv_eq_mul,mul_comm,← hfu] at h
  obtain ⟨y,hy⟩ := from_phi u hu h
  obtain ⟨x,hx⟩ := (((put_unit p).pow n).dvd : put p (period p)^n ∣ put p y)
  refine ⟨x,mul_left_cancel₀ (pow_ne_zero n (BDR.t_ne_zero p)) ?_⟩
  rw [← hfu,← hy,← see_put,hx,map_mul,map_pow,see_put,realize_period]

lemma see_edge (z : BDR p) (hz : z ∈ BDR.cris p) (x y : Mer p)
    (hx : BDR.phi z = see p x) (hy : BDR.phi (see p x) = see p y) :
    R p x = L p y := by
  obtain ⟨n,hx',hy'⟩ := ((eventually_fil (see p x)).and (eventually_fil (see p y))).exists
  obtain ⟨u,hu⟩ := (wipe_fil _ _).mp hx'
  obtain ⟨v,hv⟩ := (wipe_fil _ _).mp hy'
  obtain ⟨w,hw,hfw⟩ := scale_preimage n z hz
  rw [← wipe_edge n,← hu,← hv,R_put,L_put,← map_smul]
  apply turn_from_phi w hw
  · rw [hfw,hx,← wipe_see,← hu,see_put]
  · have hc : see p x ∈ BDR.cris p := hx ▸ BDR.phi_mem_cris hz
    rw [← see_put,hu,wipe_see,scale_phi _ _ hc,hy,map_smul,← see_put,hv,wipe_see]

end B
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
