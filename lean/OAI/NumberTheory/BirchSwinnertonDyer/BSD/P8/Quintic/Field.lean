module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Angles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.MulChar.Dirichlet
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The quintic field and its periods

`H = ℚ(ξ+ξ⁻¹)`, with ξ the standard eleventh root of unity. We work
slightly more generally so the same arguments give the structure
after compositing with `k`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open IntermediateField Polynomial

def H : IntermediateField ℚ ℂ := ℚ⟮beta 0⟯
def Hk : IntermediateField k ℂ := k⟮beta 0⟯

def T {A : Type*} [CommRing A] (y : A) :=
  y^5+y^4-4*y^3-3*y^2+3*y+1

theorem T_inv {A : Type*} [Field A] (a : A) (h : a ≠ 0) :
    a^11 - 1 = T (a + a⁻¹) * a^5 * (a-1) := by
  unfold T
  field_simp
  ring

lemma T_beta : T (beta 0) = 0 := by
  rw [beta_zero]
  have h : ξ^11 = 1 := x_eleven _
  have hn : ξ ≠ 0 := by intro e; rw [e] at h; norm_num at h
  have hn1 : ξ-1 ≠ 0 := by
    rw [ξ,sub_ne_zero]
    exact fun e => one_ne_zero (x_inj (e.trans x.map_zero_eq_one.symm))
  have k := T_inv ξ hn
  rw [h, sub_self] at k
  simpa [hn,hn1] using k.symm

lemma beta_step (i : Five) : beta (i+1) = beta i^2 - 2 := by
  have e := beta_ind (mul_ne_zero (digit_ne i) (show (2 : Eleven) ≠ 0 by decide))
  rw [ind_mul _ _ (digit_ne i) (by decide), ind_digit, show ind 2 = 1 from rfl] at e
  rw [e,mul_two,neg_add,x.map_add_eq_mul,x.map_add_eq_mul,beta,add_sq]
  have a : x (digit i) * x (-digit i) = 1 := by
    rw [← x.map_add_eq_mul,add_neg_cancel, x.map_zero_eq_one]
  linear_combination -2*a

lemma beta_inj : Function.Injective beta := by
  intro i j e
  have a (i) : x (digit i) * x (-digit i) = 1 := by
    rw [← x.map_add_eq_mul,add_neg_cancel, x.map_zero_eq_one]
  unfold beta at e
  have z : (x (digit i) - x (digit j)) * (x (digit i) - x (-digit j)) = 0 := by
    linear_combination x (digit i) * e - a i + a j
  rw [mul_eq_zero,sub_eq_zero,sub_eq_zero] at z
  rcases z with h|h <;> simpa only [ind_neg,ind_digit] using congrArg ind (x_inj h)

lemma five_ind {P : Five → Prop} (z : P 0) (s : ∀ i, P i → P (i+1)) (i) : P i := by
  have a (n : ℕ) : P n := by
    induction n with
    | zero => simpa
    | succ n ih => rw [Nat.cast_add_one]; exact s _ ih
  simpa using a i.val

section
variable (R : Type*) [CommRing R] [Nontrivial R]

private lemma monic : (T (X : Polynomial R)).Monic := by
  rw [Monic,leadingCoeff,show (T (X : Polynomial R)).natDegree = 5 by unfold T; compute_degree!]
  unfold T
  compute_degree!

variable [Algebra R ℂ]

omit [Nontrivial R] in
private lemma eval : aeval (beta 0) (T (X : Polynomial R)) = 0 := by
  simpa [T,map_ofNat] using T_beta

lemma integral_beta (i) : IsIntegral R (beta i) := by
  refine five_ind (P := fun i => IsIntegral R (beta i)) ⟨_,monic R,eval R⟩ (fun i h => ?_) i
  rw [beta_step]
  exact (h.pow _).sub (by rw [show (2 : ℂ) = algebraMap R ℂ 2 from (map_ofNat _ _).symm]; exact isIntegral_algebraMap)

end

section
variable (K : Type*) [Field K] [Algebra K ℂ]

lemma degree_le : Module.finrank K K⟮beta 0⟯ ≤ 5 := by
  rw [adjoin.finrank (integral_beta K 0), Polynomial.natDegree_le_iff_degree_le]
  apply (minpoly.min _ _ (monic K) (eval K)).trans
  unfold T
  compute_degree!

local notation "L" => K⟮beta 0⟯

lemma beta_mem (i) : beta i ∈ L := by
  induction i using five_ind with
  | z => exact mem_adjoin_simple_self K (beta 0)
  | s i h =>
    rw [beta_step]
    exact (L).sub_mem (pow_mem h _) (ofNat_mem _ _)

def B (i : Five) : L := ⟨_,beta_mem K i⟩

lemma ext_on_B {F : Type*} [Field F] [Algebra K F] {a b : L →ₐ[K] F}
    (h : a (B K 0) = b (B K 0)) : a = b :=
  adjoin_algHom_ext K (by rintro _ rfl; exact h)

private lemma restrict_shift (f : ℂ →ₐ[K] ℂ) (h : ∀ i, f (beta i) = beta (i+1)) :
    ∃ τ : Gal(L/K), ∀ i, τ (B K i) = B K (i+1) := by
  have r : L ≤ (L).comap f := by
    rw [adjoin_simple_le_iff]
    change f (beta 0) ∈ L
    rw [h]
    exact beta_mem K _
  let u : L →ₐ[K] L :=
    (f.comp (L).val).codRestrict (L).toSubalgebra (fun a => r a.property)
  have := adjoin.finiteDimensional (integral_beta K 0)
  exact ⟨AlgEquiv.ofBijective u u.bijective,fun i => Subtype.ext (h i)⟩

structure Orbit where
  rot : Five ≃ Gal(L/K)
  push (j i : Five) : rot j (B K i) = B K (i+j)
  degree : Module.finrank K L = 5

lemma mkOrbit (f : ℂ →ₐ[K] ℂ) (h : ∀ i, f (beta i) = beta (i+1)) :
    Nonempty (Orbit K) := by
  obtain ⟨τ,a⟩ := restrict_shift K f h
  have ex (j : Five) : ∃ g : Gal(L/K), ∀ i, g (B K i) = B K (i+j) := by
    induction j using five_ind with
    | z => exact ⟨1, by simp⟩
    | s j h =>
      obtain ⟨g,h⟩ := h
      exact ⟨τ*g, fun i => by change τ (g _) = _; rw [h,a,add_assoc]⟩
  choose r hr using ex
  have inj : Function.Injective r := by
    intro i j e
    have ee : B K i = B K j := by simpa only [← e,hr,zero_add] using hr j 0
    exact beta_inj (congrArg (fun a : L => (a:ℂ)) ee)
  have := adjoin.finiteDimensional (integral_beta K 0)
  let := Fintype.ofFinite Gal(L/K)
  have lo := Fintype.card_le_of_injective _ inj
  have hi : Fintype.card Gal(L/K) ≤ Module.finrank K L := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (algEquivEquivAlgHom K L).toEquiv]
    exact card_algHom_le_finrank ..
  have := degree_le K
  have n : Fintype.card Five = 5 := ZMod.card _
  exact ⟨⟨Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by omega⟩),hr,by omega⟩⟩

variable {K}

lemma Orbit.galois (o : Orbit K) : IsGalois K L := by
  have := adjoin.finiteDimensional (integral_beta K 0)
  refine IsGalois.of_card_aut_eq_finrank _ _ ?_
  rw [o.degree, ← Nat.card_congr o.rot]
  exact Nat.card_eq_fintype_card.trans (ZMod.card _)

lemma Orbit.mul (o : Orbit K) (i j : Five) : o.rot i * o.rot j = o.rot (i+j) := by
  have a : (o.rot i * o.rot j).toAlgHom = (o.rot (i+j)).toAlgHom :=
    ext_on_B K (by
      change o.rot i (o.rot j _) = o.rot (i+j) _
      rw [o.push,o.push,o.push,zero_add,zero_add,add_comm j])
  have b := DFunLike.congr_fun a
  exact AlgEquiv.ext b

end

def orbit : Orbit ℚ :=
  Classical.choice (by
    obtain ⟨g,h⟩ := exists_shift
    exact mkOrbit ℚ g.toAlgHom h.beta_step)

def orbitK : Orbit k :=
  Classical.choice (by
    obtain ⟨g,h⟩ := exists_shift
    exact mkOrbit k { g.toAlgHom with commutes' := h.fixed } h.beta_step)

lemma finrank_H : Module.finrank ℚ H = 5 := orbit.degree
lemma finrank_Hk : Module.finrank k Hk = 5 := orbitK.degree

instance : FiniteDimensional ℚ H := adjoin.finiteDimensional (integral_beta ℚ 0)
instance : FiniteDimensional k Hk := adjoin.finiteDimensional (integral_beta k 0)

instance : IsGalois ℚ H := orbit.galois
instance : IsGalois k Hk := orbitK.galois

abbrev rot : Five ≃ Gal(H/ℚ) := orbit.rot

section
variable (K : Type*) [Field K] [Algebra K ℂ]

def A (i : Five) : K⟮beta 0⟯ :=
  (3:ℤ) • B K i + (4:ℤ) • B K (i+1) - (4:ℤ) • B K (i+3) - (3:ℤ) • B K (i+4)

lemma A_coe (i) : (A K i : ℂ) = alpha i := by
  change (K⟮beta 0⟯).val (A K i) = _
  rw [A,alpha,map_sub,map_sub,map_add]
  simp only [map_zsmul]
  simp only [zsmul_eq_mul,Int.cast_ofNat]
  rfl

variable {K}

lemma Orbit.rotate (o : Orbit K) (i : Five) :
    o.rot i (A K 0) = A K i := by
  simp only [A,map_sub,map_add,map_zsmul,o.push,zero_add]
  rw [add_comm i 1,add_comm i 3,add_comm i 4]

lemma Orbit.trace (o : Orbit K) (i : Five) :
    Algebra.trace K _ (A K i) = 0 := by
  have t (j) : Algebra.trace K _ (B K (i+j)) = Algebra.trace K _ (B K i) := by
    rw [← o.push, Algebra.trace_eq_of_algEquiv]
  simp only [A,map_sub,map_add,map_zsmul,t]
  simp only [zsmul_eq_mul]
  push_cast
  ring

end

def traceRoot : H := A ℚ 0

lemma alpha_coe (i : Five) : (rot i traceRoot : ℂ) = alpha i := by
  rw [traceRoot,rot]
  erw [orbit.rotate]
  exact A_coe ..

lemma traceRoot_trace : Algebra.trace ℚ H traceRoot = 0 :=
  orbit.trace 0

lemma alpha_integral (i : Five) : IsIntegral ℤ (alpha i) := by
  have b3 : IsIntegral ℤ (3:ℂ) := by simpa only [map_ofNat] using isIntegral_algebraMap (A := ℂ) (x := (3:ℤ))
  have b4 : IsIntegral ℤ (4:ℂ) := by simpa only [map_ofNat] using isIntegral_algebraMap (A := ℂ) (x := (4:ℤ))
  exact (((b3.mul (integral_beta _ _)).add (b4.mul (integral_beta _ _))).sub
    (b4.mul (integral_beta _ _))).sub (b3.mul (integral_beta _ _))

private def value (j : Five) : Hk :=
  ∑ r, (⟨_,z_mem (-j*r)⟩ : k) • (A k r : Hk)

private lemma coe_value (j : Five) : (value j : ℂ) = d j := by
  change Hk.val (value j) = _
  rw [value,d,fft,map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← A_coe k r]
  rfl

private lemma trace_value (j : Five) : Algebra.trace k Hk (value j) = 0 := by
  rw [value,map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  unfold Hk
  rw [map_smul,orbitK.trace,smul_zero]

abbrev zeroPart := LinearMap.ker (Algebra.trace k Hk)

/-- The four Fourier coefficients form a basis for trace zero. -/
lemma fourier_basis :
    ∃ b : Module.Basis {j : Five // j ≠ 0} k zeroPart,
      ∀ i, ((b i).val : ℂ) = d i := by
  let p : {j : Five // j ≠ 0} → zeroPart :=
    fun j => ⟨value j,trace_value j⟩
  have ind : LinearIndependent k p := by
    let f := Hk.val.toLinearMap.comp zeroPart.subtype
    refine LinearIndependent.of_comp f ?_
    have e : f ∘ p = fun (i : {j : Five // j ≠ 0}) => 1 * d i :=
      funext (fun i => (coe_value i).trans (one_mul _).symm)
    rw [e]; exact d_independent one_ne_zero
  have surj : Function.Surjective (Algebra.trace k Hk) := by
    intro t
    refine ⟨algebraMap k Hk (t/5),?_⟩
    rw [Algebra.trace_algebraMap,finrank_Hk,nsmul_eq_mul,Nat.cast_ofNat]
    field_simp
  have h := (Algebra.trace k Hk).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_Hk, finrank_top, Module.finrank_self] at h
  have card : Fintype.card {j : Five // j ≠ 0} = Module.finrank k zeroPart := by
    rw [show Fintype.card {j : Five // j ≠ 0} = 4 by decide]
    unfold zeroPart
    omega
  have : Nonempty {j : Five // j ≠ 0} := ⟨⟨1,by decide⟩⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank ind card, fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact coe_value i


/-- The Galois character on powers of Frobenius. -/
def omega : Gal(H/ℚ) →* ℂ where
  toFun σ := z (-rot.symm σ)
  map_one' := by
    have u : rot 0 * rot 0 = rot 0 := orbit.mul 0 0
    have e : rot 0 = 1 := mul_left_cancel (u.trans (mul_one _).symm)
    rw [← e, Equiv.symm_apply_apply, neg_zero,z.map_zero_eq_one]
  map_mul' σ τ := by
    obtain ⟨i,rfl⟩ := rot.surjective σ
    obtain ⟨j,rfl⟩ := rot.surjective τ
    have e : rot i * rot j = rot (i+j) := orbit.mul _ _
    rw [e, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      neg_add,z.map_add_eq_mul]

lemma omega_rot (i : Five) : omega (rot i) = z (-i) := congrArg (fun i => z (-i)) (rot.symm_apply_apply _)

lemma omega_inj : Function.Injective omega :=
  fun _ _ h => rot.symm.injective (neg_inj.mp (z_inj h))

lemma omega_pow (j i : Five) :
    (omega ^ j.val) (rot i) = z (-(j*i)) := by
  rw [MonoidHom.pow_apply,omega_rot,z_pow,ZMod.natCast_zmod_val,mul_neg]

lemma omega_nonreal {j : Five} (h : j ≠ 0) :
    ((omega ^ j.val) (rot 1)).im ≠ 0 := by
  rw [omega_pow,mul_one]
  intro e
  have eq := Complex.conj_eq_iff_im.mpr e
  rw [← z.map_neg_eq_conj, neg_neg] at eq
  exact h ((show ∀ j : Five, j = -j → j = 0 by decide) j (z_inj eq))

open Common
local notation "Ω" => AlgebraicClosure ℚ

local instance (priority := 2000) qAlg (K : Type) [Field K] :
    Algebra K (AlgebraicClosure K) := inferInstance

variable (ι : H →ₐ[ℚ] Ω)


private lemma extend :
    ∃ j : Ω →+* ℂ, ∀ b, j (ι b) = (b:ℂ) := by
  let := ι.toRingHom.toAlgebra
  let : IsScalarTower ℚ H Ω :=
    IsScalarTower.of_algebraMap_eq (fun q => (ι.commutes q).symm)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) H (A := Ω)
  let j : Ω →ₐ[H] ℂ := IsAlgClosed.lift
  exact ⟨j.toRingHom,j.commutes⟩

lemma quotient_eq (g : GalAbs ℚ) :
    GalAbs.quotient ι g = rot (ind (cycMod ℚ 11 g)) := by
  obtain ⟨j,hj⟩ := extend ι
  obtain ⟨t,ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω 11
  have hξ : ξ^11 = 1 := x_eleven _
  obtain ⟨m,_,he⟩ := (ht.map_of_injective j.injective).eq_pow_of_pow_eq_one hξ
  let r := t^m
  have e : j r = ξ := (map_pow ..).trans he
  have hr : r^11 = 1 := j.injective (by rw [map_pow,e,hξ,map_one])
  let b : H := B ℚ 0
  have bb : ι b = r + r⁻¹ := j.injective (by rw [hj,map_add,map_inv₀,e]; exact beta_zero)
  let a : Eleven := cycMod ℚ 11 g
  have ga : j (g r) = x a := by
    rw [cycMod_spec _ hr,map_pow,e,x_val]
  have u : ((rot (ind a) b : H) : ℂ) = beta (ind a) := by
    have e' : rot (ind a) b = B ℚ (0 + ind a) := orbit.push ..
    rw [e',zero_add]
    rfl
  have w : GalAbs.quotient ι g b = rot (ind a) b := by
    apply Subtype.ext
    rw [u,← hj,GalAbs.quotient_apply,bb,map_add,map_inv₀,map_add,map_inv₀,ga,
      beta_ind (cycMod ℚ 11 g).ne_zero,x.map_neg_eq_inv]
  have v : (GalAbs.quotient ι g).toAlgHom = (rot (ind a)).toAlgHom := ext_on_B ℚ w
  have p := DFunLike.congr_fun v
  exact AlgEquiv.ext p

lemma geo (j : Five) (g : GalAbs ℚ) :
    (omega ^ j.val) (GalAbs.quotient ι g) = (psi j).geo g := by
  let u := cycMod ℚ 11 g
  have inv : ind (u⁻¹).val = -ind u := by
    apply eq_neg_of_add_eq_zero_left
    rw [← ind_mul _ _ (u⁻¹).ne_zero u.ne_zero]
    rw [← Units.val_mul,inv_mul_cancel]
    rfl
  rw [quotient_eq, omega_pow, MulChar.geo_apply, psi_eq _ (u⁻¹).ne_zero, inv,mul_neg]


/-! ### Recovering H from a single ratio -/

open Function Module
open scoped ComplexConjugate
variable {g : Gal(ℂ/ℚ)} {r : Five}

private lemma orbit_d (s : Shift g r) (n : ℕ) (j) :
    (g^n) (d j) = z (n * (r^n*j)) * d (r^n*j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, s.turns, s.step, ← mul_assoc,
      ← z.map_add_eq_mul, pow_succ', Nat.cast_add_one]
    ring_nf

private lemma cycle (s : Shift g 2) {i j : Five} (hi : i ≠ 0) (hj : j ≠ 0) (h : i ≠ j) :
    minimalPeriod g (d i / d j) = 20 := by
  let p (n : ℕ) := minimalPeriod g (d i / d j) ∣ n
  have e n : p n ↔ (g^n) (d i) / (g^n) (d j) = d i / d j := by
    rw [← map_div₀,AlgEquiv.coe_pow]; exact isPeriodicPt_iff_minimalPeriod_dvd.symm
  have a : p 20 := by
    simp [e,orbit_d s, show (2:Five)^20=1 from rfl, show (20:Five)=0 from rfl]
  have b : ¬ p 10 := by
    rw [e,orbit_d s,orbit_d s, show (2:Five)^10 = -1 from rfl, Nat.cast_ofNat,
      show (10:Five)=0 from rfl,zero_mul,zero_mul,z.map_zero_eq_one,one_mul,one_mul,
      neg_one_mul,neg_one_mul, ← d_conj, ← d_conj, ← map_div₀,Complex.conj_eq_iff_im]
    exact ratios hi hj h
  have c : ¬ p 4 := by
    rw [e,orbit_d s,orbit_d s, show (2:Five)^4=1 from rfl, one_mul,one_mul,mul_div_mul_comm]
    intro he
    have zne (k) : z k ≠ 0 := fun hk => by simpa [hk] using z_five k
    have f := mul_right_cancel₀ (div_ne_zero (d_ne hi) (d_ne hj)) (he.trans (one_mul _).symm)
    exact h (mul_left_cancel₀ (by decide) (z_inj ((div_eq_one_iff_eq (zne _)).mp f)))
  have m := Nat.le_of_dvd (by decide) a
  exact (show ∀ n ≤ 20, n ∣ 20 → ¬n∣10 → ¬n∣4 → n=20 from by decide) _ m a b c

private lemma orbit_le (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (x : ℂ) (hx : x ∈ L) :
    minimalPeriod g x ≤ finrank ℚ L := by
  let f : Fin (minimalPeriod g x) → (L →ₐ[ℚ] ℂ) :=
    fun i => (g^i.val).toAlgHom.comp L.val
  have h : Injective f := fun i j e => Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt
    (by dsimp; rw [← AlgEquiv.coe_pow, ← AlgEquiv.coe_pow]; exact DFunLike.congr_fun e ⟨x,hx⟩))
  simpa using (Nat.card_le_card_of_injective _ h).trans (card_algHom_le_finrank ..)

private lemma ksize : finrank ℚ k = 4 := by
  have h : IsPrimitiveRoot ζ 5 := by
    rw [ζ_exp]
    exact Complex.isPrimitiveRoot_exp 5 (by decide)
  rw [k,adjoin.finrank ((h.isIntegral (by decide)).tower_top),← Polynomial.cyclotomic_eq_minpoly_rat h (by decide),
    Polynomial.natDegree_cyclotomic,Nat.totient_prime (by decide)]

private lemma size_le : finrank ℚ ↥(H ⊔ k) ≤ 20 := by
  exact (IntermediateField.finrank_sup_le H k).trans (by rw [finrank_H,ksize])

theorem recovery {C : Five → ℂ} {u : ℂ} (c : ∀ i, i ≠ 0 → C i = u * d i)
    {i j} (hi : i ≠ 0) (hj : j ≠ 0) (h : i ≠ j) (ne : C i ≠ 0) :
    ℚ⟮C i/C j⟯ = H ⊔ k := by
  rw [c i hi] at ne
  rw [c i hi,c j hj,mul_div_mul_left _ _ (left_ne_zero_of_mul ne)]
  have : FiniteDimensional ℚ k := finite_of_finrank_pos (by rw [ksize]; decide)
  have mem (i) : d i ∈ H ⊔ k := by
    rw [d,fft]
    apply sum_mem
    intro j _
    rw [← alpha_coe]
    exact mul_mem ((le_sup_right (a := H) (b := k)) (z_mem _))
      (le_sup_left (a := H) (b := k) (rot j traceRoot).property)
  have inc := adjoin_simple_le_iff.mpr (div_mem (mem i) (mem j))
  obtain ⟨g,s⟩ := exists_turn
  have := FiniteDimensional.of_injective (inclusion inc).toLinearMap (inclusion inc).injective
  exact eq_of_le_of_finrank_le inc (size_le.trans ((cycle s hi hj h).ge.trans
    (orbit_le _ _ (mem_adjoin_simple_self ℚ _))))

/-- The unique quintic field in the recovered field. -/
theorem unique_quintic (L : IntermediateField ℚ ℂ) :
    L ≤ H ⊔ k ∧ finrank ℚ L = 5 ↔ L = H := by
  refine ⟨?_, by rintro rfl; exact ⟨le_sup_left,finrank_H⟩⟩
  rintro ⟨h,n⟩
  have : FiniteDimensional ℚ k := finite_of_finrank_pos (by rw [ksize]; decide)
  have := FiniteDimensional.of_injective (inclusion h).toLinearMap (inclusion h).injective
  have s := (finrank_le_of_le_right (sup_le (show H ≤ H ⊔ k from le_sup_left) h)).trans size_le
  have d := finrank_dvd_of_le_right (inf_le_right (a := H) (b := L))
  rw [n, Nat.dvd_prime (by decide)] at d
  rcases d with d|d
  · have r := (@LinearDisjoint.of_inf_eq_bot _ _ _ _ _ H L orbit.galois _ _
      (finrank_eq_one_iff.mp d)).finrank_sup
    rw [r,n,finrank_H] at s
    contradiction
  · exact (eq_of_le_of_finrank_le inf_le_right (n.trans d.symm).le).symm.trans
      (eq_of_le_of_finrank_le inf_le_left (finrank_H.trans d.symm).le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
