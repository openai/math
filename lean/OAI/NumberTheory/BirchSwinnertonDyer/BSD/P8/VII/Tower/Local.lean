module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Tower.Quintic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue

/-!
# Inertia and Frobenius
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

namespace Tower

open BSDSpec.P8.VII NumberField

def perm (K : Type) [Field K] : GalAbs K →* Equiv.Perm (Branch (AlgebraicClosure K)) where
  toFun σ :=
    { toFun := Branch.map σ.toRingEquiv.toRingHom
      invFun := Branch.map σ.symm.toRingEquiv.toRingHom
      left_inv b := Branch.ext (σ.symm_apply_apply b.x)
      right_inv b := Branch.ext (σ.apply_symm_apply b.x) }
  map_one' := rfl
  map_mul' _ _ := rfl

def special : Nat.Primes := ⟨2297, prime_2297⟩

section
variable {K : Type} [Field K] [NumberField K] [Places K]

lemma below_iff (w : FPlace K) (p : Nat.Primes) :
    w.below ℚ = ratPlace p ↔ w.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) := by
  rw [w.below_rat]
  change w.p = p ↔ _
  rw [show w.p = p ↔ w.p.val = p.val from Subtype.ext_iff,
    ← Nat.prime_dvd_prime_iff_eq w.p.prop p.prop, ← w.natCast_mem,
    ← map_natCast (algebraMap ℤ (𝓞 K)), ← Ideal.mem_under, ← Ideal.span_singleton_le_iff_mem]
  have hmax : (Ideal.span {(p.val : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime _
  exact ⟨fun h => ⟨hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) h⟩, fun h => h.over.le⟩

lemma place_two (m : Model K) :
    ∃ w : FPlace K, w.below ℚ = ratPlace special ∧ w.ramificationIdx ℚ = 2 ∧
      w.inertiaDeg ℚ = 1 ∧
      ∀ u, u ≠ w → u.below ℚ = ratPlace special → u.ramificationIdx ℚ = 1 := by
  obtain ⟨⟨P,hP⟩,hr,hi,h⟩ := Special.ramified m
  have : P.LiesOver (Ideal.span {(special.val : ℤ)}) := hP.2
  have nz := Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(special.val : ℤ)})
    (by simp [special]) P
  obtain ⟨w, hw⟩ := FPlace.equivPrime.surjective ⟨P,hP.1,nz⟩
  obtain rfl : w.asIdeal = P := congrArg _ hw
  refine ⟨w, (below_iff ..).mpr this, w.ramificationIdx_int.symm.trans hr, ?_, fun u hne hu => ?_⟩
  · change w.asIdeal.inertiaDeg ℤ = 1 at hi
    rw [Ideal.inertiaDeg_tower (w.below ℚ).asIdeal] at hi
    exact (mul_eq_one.mp hi).2
  · rw [← u.ramificationIdx_int]
    exact h ⟨u.asIdeal, inferInstance, (below_iff u special).mp hu⟩
      (fun he => hne (FPlace.asIdeal_injective (congrArg Subtype.val he)))

end

open Classical in
lemma exists_swap_support : ∃ σ ∈ (ratPlace special).inertia, (perm ℚ σ).IsSwap ∧
    ∀ τ ∈ (ratPlace special).inertia, (perm ℚ τ).support ⊆ (perm ℚ σ).support := by
  classical
  obtain ⟨K,k,n,⟨m⟩⟩ := exists_model
  let := Places.canonical K
  obtain ⟨w,hw,hr,hi,hother⟩ := place_two m
  let v := ratPlace special
  obtain ⟨i,hiw⟩ := v.exists_over hw
  have hn : ¬ v.inertia ≤ i.fieldRange.fixingSubgroup := by
    rw [v.inertia_le_fixingSubgroup_iff, hiw, hr]
    decide
  obtain ⟨σ,hσ,hmove⟩ := SetLike.not_le_iff_exists.mp hn
  have fix {σ : GalAbs ℚ} (j : K →ₐ[ℚ] AlgebraicClosure ℚ) :
      σ ∈ j.fieldRange.fixingSubgroup ↔ perm ℚ σ (m.branch j) = m.branch j := by
    refine (j.fieldRange.mem_fixingSubgroup_iff σ).trans ?_
    change _ ↔ m.branch (σ.toAlgHom.comp j) = m.branch j
    erw [(m.branch_injective (AlgebraicClosure ℚ)).eq_iff]
    exact ⟨fun h => DFunLike.ext _ _ fun x => h _ ⟨x,rfl⟩,
      by rintro h _ ⟨x,rfl⟩; exact DFunLike.congr_fun h x⟩
  have ne : perm ℚ σ ≠ 1 := fun h => hmove ((fix i).mpr (by rw [h]; rfl))
  let G := {j : K →ₐ[ℚ] AlgebraicClosure ℚ // v.over j = w}
  let s := Finset.univ.image (fun j : G => m.branch j.val)
  have hg := v.card_fiber_over hw
  rw [w.relDegree_eq ℚ, hr, hi, mul_one] at hg
  have hs : s.card ≤ 2 := Finset.card_image_le.trans (by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact le_of_eq hg)
  have sub (τ) (hτ : τ ∈ v.inertia) : (perm ℚ τ).support ⊆ s := by
    intro b hb
    obtain ⟨j,rfl⟩ := (m.branch_bijective _).surjective b
    have hj : v.over j = w := by
      by_contra h
      have := (v.inertia_le_fixingSubgroup_iff j).mpr (hother _ h (v.below_over j))
      exact Equiv.Perm.mem_support.mp hb ((fix j).mp (this hτ))
    exact Finset.mem_image.mpr ⟨⟨j,hj⟩, Finset.mem_univ _, rfl⟩
  have le := Equiv.Perm.two_le_card_support_of_ne_one ne
  have eq := Finset.eq_of_subset_of_card_le (sub σ hσ) (hs.trans le)
  exact ⟨σ,hσ,Equiv.Perm.card_support_eq_two.mp
    (le_antisymm (by rwa [eq]) le),fun τ h => by rw [eq]; exact sub τ h⟩

open Classical in
lemma exists_swap : ∃ σ ∈ (ratPlace special).inertia, (perm ℚ σ).IsSwap := by
  obtain ⟨σ,h,e,-⟩ := exists_swap_support
  exact ⟨σ,h,e⟩

open Polynomial

lemma same_root {R k : Type} [CommRing R] [IsDomain R] [Field k] (r : R →+* k)
    (h : (2297 : k) ≠ 0) {x y : R} (hx : (quintic R).eval x = 0) (hy : (quintic R).eval y = 0)
    (he : r x = r y) : x = y := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hx
  rw [hq, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hy
  rcases hy with rfl|hy
  · rfl
  have zd : (derivative (quintic R)).eval x = q.eval x := by
    rw [hq, derivative_mul]
    simp
  have z : r (q.eval x) = 0 := by rw [← eval_map_apply, he, eval_map_apply, hy, map_zero]
  have := congrArg (fun p => r (p.eval x)) (quintic_bezout R)
  simp only [eval_add, eval_mul, hx, zd, eval_ofNat, map_add, map_mul, map_zero, map_ofNat, z,
    mul_zero, add_zero] at this
  exact (h this.symm).elim

section

open IsLocalRing
open scoped LocalNorm

abbrev Bar (p : ℕ) [Fact p.Prime] := AlgebraicClosure ℚ_[p]

variable {p : ℕ} [Fact p.Prime]

lemma integral (b : Branch (Bar p)) : ‖b.x‖ ≤ 1 := by
  have : IsIntegral (LocalInt (Bar p)) b.x := ⟨_,quintic_monic _,by
    rw [← aeval_def, ← eval_map_algebraMap, quintic_map, b.root]⟩
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  rw [← hz]
  exact z.property

def coord (b : Branch (Bar p)) : LocalInt (Bar p) := ⟨b.x, integral b⟩

lemma root_coord (b : Branch (Bar p)) : (quintic _).eval (coord b) = 0 := by
  apply FaithfulSMul.algebraMap_injective _ (Bar p)
  rw [← eval_map_apply, quintic_map, map_zero]
  exact b.root

def reduced (b : Branch (Bar p)) : LocalRes (Bar p) := residue _ (coord b)

local instance : CharP (LocalRes (Bar p)) p := charP_localRes _ _

local instance : Algebra (ZMod p) (LocalRes (Bar p)) :=
  (ZMod.castHom (dvd_refl p) (LocalRes (Bar p))).toAlgebra

lemma root_reduced (b : Branch (Bar p)) : aeval (reduced b) (quintic (ZMod p)) = 0 := by
  rw [← eval_map_algebraMap, quintic_map, reduced, ← quintic_map (residue (LocalInt (Bar p))),
    eval_map_apply, root_coord, map_zero]

lemma reduced_injective (hp : p ≠ 2297) : Function.Injective (reduced (p := p)) := by
  intro a b e
  have hn : (2297 : LocalRes (Bar p)) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff (LocalRes (Bar p)) p 2297).not.mpr
      ((Nat.prime_dvd_prime_iff_eq Fact.out prime_2297).not.mpr hp)
  exact Branch.ext (congrArg Subtype.val (same_root _ hn (root_coord a) (root_coord b) e))

lemma res_frob (x y : LocalInt (Bar p)) (h : localFrob ℚ_[p] x.val = y.val) :
    residue _ y = (residue _ x)^p := by
  rw [← map_pow, LocalInt.residue_eq]
  have := localFrob_spec ℚ_[p] x.val x.property
  rw [h, card_localRes_padic] at this
  exact this

def localPerm (p : ℕ) [Fact p.Prime] : Equiv.Perm (Branch (Bar p)) :=
  perm _ (localFrob ℚ_[p])

lemma reduced_iter (b : Branch (Bar p)) (n : ℕ) :
    reduced ((localPerm p ^ n) b) = reduced b ^ p^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ, pow_mul, ← ih]
    exact res_frob _ _ rfl

lemma order_local (hp : p ≠ 2297) :
    orderOf (localPerm p) = 5 ↔ Irreducible (quintic (ZMod p)) := by
  have key (b) (n : ℕ) : reduced b ^ p^n = reduced b ↔ (localPerm p ^ n) b = b := by
    rw [← reduced_iter, (reduced_injective hp).eq_iff]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [orderOf_eq_prime_iff]
  constructor
  · rintro ⟨h5,h1⟩
    obtain ⟨b,hb⟩ : ∃ b, localPerm p b ≠ b :=
      not_forall.mp (fun h => h1 (Equiv.ext h))
    apply irred_of_pow (root_reduced b)
    · rw [key, h5]; rfl
    · rw [Ne, key, pow_one]; exact hb
  intro h
  constructor
  · apply Equiv.ext
    intro b
    exact (key b 5).mp ((pow_iff h (root_reduced b) 5).mpr (dvd_refl _))
  obtain ⟨b⟩ : Nonempty (Branch (Bar p)) :=
    Fintype.card_pos_iff.mp (by rw [Branch.card]; decide)
  intro e
  have : 5 ∣ 1 := (pow_iff h (root_reduced b) 1).mp (by rw [key,e,pow_one]; rfl)
  contradiction

lemma square_alt {K : Type} [Field K] (σ : GalAbs K) {x : AlgebraicClosure K}
    {n : ℕ} (h : x^2 = n) : σ x = x ∨ σ x = -x :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, h, map_natCast])

lemma square_fix {K : Type} [Field K] (σ : GalAbs K) {x : AlgebraicClosure K}
    {n : ℕ} (h : x^2 = n) : (σ^2) x = x := by
  change σ (σ x) = x
  rcases square_alt σ h with h|h
  · rw [h,h]
  · rw [h,map_neg,h,neg_neg]

open scoped LocalNorm in
lemma square_bound {F : Type} [NontriviallyNormedField F] [LocalFld F]
    {x : AlgebraicClosure F} {n : ℕ} (h : x^2 = n) : ‖x‖ ≤ 1 := by
  have hn : ‖x‖ ^ 2 ≤ 1 := by
    rw [← norm_pow, h, ← map_natCast (algebraMap (LocalInt (AlgebraicClosure F)) (AlgebraicClosure F))]
    exact (n : LocalInt (AlgebraicClosure F)).property
  nlinarith

lemma square_discr (hp : p ≠ 2297) (hir : Irreducible (quintic (ZMod p))) :
    IsSquare (2297 : ZMod p) := by
  let σ := localFrob ℚ_[p]
  obtain ⟨z,hz,h⟩ := vandermonde (Bar p)
  have hh : z^2 = ((2297 : ℕ) : Bar p) := by simpa
  have hp5 : perm _ (σ^5) = 1 := by
    rw [map_pow]
    exact ((order_local hp).mpr hir) ▸ pow_orderOf_eq_one (localPerm p)
  have h5 : (σ^5) z = z := by
    refine h (σ^5).toRingEquiv.toRingHom ?_
    intro b
    exact congrArg Branch.x (DFunLike.congr_fun hp5 b)
  have hzfixed : σ z = z := by
    rw [show σ^5 = σ * σ^2 * σ^2 by group] at h5
    change σ ((σ^2) ((σ^2) z)) = z at h5
    rwa [square_fix σ hh, square_fix σ hh] at h5
  let x : LocalInt (Bar p) := ⟨z, square_bound hh⟩
  let i := algebraMap (ZMod p) (LocalRes (Bar p))
  have hx : x^2 = 2297 := by
    apply FaithfulSMul.algebraMap_injective _ (Bar p)
    rw [map_pow, map_ofNat]
    exact hz
  have : residue _ x ∈ i.fieldRange :=
    (bot_le : ⊥ ≤ i.fieldRange) ((Subfield.mem_bot_iff_pow_eq_self _ p).mpr (res_frob x x hzfixed).symm)
  obtain ⟨y,hy⟩ := this
  refine ⟨y,i.injective ?_⟩
  rw [map_ofNat, ← sq, map_pow, hy, ← map_pow, hx, map_ofNat]

end

lemma restrict_order {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K)
    (σ : GalAbs v.Completion) (n : ℕ) :
    perm _ (v.loc σ) ^ n = 1 ↔ perm _ σ ^ n = 1 := by
  let f := Branch.map v.prolong.toRingHom
  have hf : Function.Bijective f := Branch.map_bijective _
  rw [← map_pow, ← map_pow, ← map_pow]
  have he b : f (perm _ (v.loc (σ^n)) b) = perm _ (σ^n) (f b) :=
    Branch.ext ((Place.finite v).loc_apply (σ^n) b.x)
  constructor
  · intro h
    apply Equiv.ext
    intro c
    obtain ⟨b,rfl⟩ := hf.surjective c
    rw [← he,h]; rfl
  · intro h
    apply Equiv.ext
    intro b
    apply hf.injective
    rw [he,h]; rfl

lemma order_arith (p : Nat.Primes) (hp : p.val ≠ 2297) :
    orderOf (perm _ (ratPlace p).arithFrob) = 5 ↔ Irreducible (quintic (ZMod p.val)) := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  rw [FPlace.arithFrob, orderOf_eq_orderOf_iff.mpr (restrict_order (ratPlace p) (localFrob _))]
  exact order_local hp

end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
