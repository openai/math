module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Boundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilCores
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalPoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Circle torsors as norm equations
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo

open Common Common.GS _root_.CategoryTheory CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S]

section Sequence

namespace Plane

open QuadraticAlgebra

lemma push_scalar (f : R →+* S) :
    (push f).comp (algebraMap R (Plane R)) = (algebraMap S (Plane S)).comp f := by
  ext <;> simp [algebraMap_eq]

lemma push_omega (f : R →+* S) : push f omega = omega := by ext <;> simp

lemma hom_ext (a b : Plane R →+* S)
    (ha : a.comp (algebraMap R _) = b.comp (algebraMap R _))
    (hi : a omega = b omega) : a = b := by
  ext z
  have : z = algebraMap _ _ z.re + algebraMap _ _ z.im * omega := by
    ext <;> simp [algebraMap_eq]
  rw [this, map_add, map_add, map_mul, map_mul, hi,
    show a (algebraMap _ _ z.re) = _ from DFunLike.congr_fun ha z.re,
    show a (algebraMap _ _ z.im) = _ from DFunLike.congr_fun ha z.im]
  rfl

lemma pushout (f : R →+* S) :
    RingPushout (algebraMap R (Plane R)) f (push f) (algebraMap S (Plane S)) := by
  refine .mk (push_scalar f) ?_
  intro X _ a b h
  let j := a omega
  let d := (read j (im_sq _ omega_sq a)).toRingHom.comp (push b)
  have hb : d.comp (algebraMap S (Plane S)) = b := by
    ext s
    simp [d, read_apply, algebraMap_eq]
  have hj : d omega = a omega := by simp [d, push_omega, read_apply, j]
  refine ⟨d, ⟨hom_ext _ _ ?_ ?_, hb⟩, ?_⟩
  · rw [RingHom.comp_assoc, push_scalar, ← RingHom.comp_assoc, hb, h]
  · rw [RingHom.comp_apply, push_omega, hj]
  · rintro y ⟨hy,hb'⟩
    exact hom_ext _ _ (hb'.trans hb.symm) (by
      rw [hj, ← hy, RingHom.comp_apply, push_omega])

end Plane

local instance : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r h => by linarith [sq_nonneg r]⟩

abbrev L := Plane ℚ

abbrev Middle := (Gm L).res ℚ

def mkCoord (f : ℚ →+* R) : Middle.pt f ≃+ Additive (Plane R)ˣ :=
  AddEquiv.ofBijective _ ((Gm L).bijective_resPt (Plane.pushout f))

def w {f : ℚ →+* R} (x : Middle.pt f) : Plane R := (mkCoord f x).toMul.val

lemma w_inj {f : ℚ →+* R} : Function.Injective (w (f := f)) :=
  fun _ _ h => (mkCoord f).injective (Additive.toMul.injective (Units.ext h))

lemma w_map {f : ℚ →+* R} {g : ℚ →+* S} (i : R →+* S) (h : i.comp f = g)
    (x : Middle.pt f) : w (Middle.map i h x) = Plane.push i (w x) := by
  let X := Gm L
  have hi : (Plane.push i).comp (Plane.push f) = Plane.push g := by rw [← h]; rfl
  have e : X.resPt _ (Plane.push_scalar g) (Middle.map i h x) =
      X.map (Plane.push i) hi (X.resPt _ (Plane.push_scalar f) x) := by
    refine (X.resPt_map _ (Plane.push_scalar g) i h x).trans (Eq.trans ?_ (X.map_resPt
      (Plane.push i) hi _ (Plane.push_scalar f) x).symm)
    exact X.resPt_congr (Plane.push_scalar i).symm _
  exact congrArg (fun y : Additive (Plane S)ˣ => y.toMul.val) e

def injection (f : ℚ →+* R) : Loop R →+ Middle.pt f :=
  (mkCoord f).symm.toAddMonoidHom.comp (MonoidHom.toAdditive Unitary.toUnits)

lemma w_injection (f : ℚ →+* R) (x : Loop R) : w (injection f x) = z x :=
  congrArg (fun y : Additive (Plane R)ˣ => y.toMul.val) ((mkCoord f).apply_symm_apply _)

def includeC : C ℚ ⟶ Middle where
  app := injection
  naturality i h x := w_inj (by erw [w_injection, z_map, w_map, w_injection])

def normMorphism : Middle ⟶ Gm ℚ where
  app f := (MonoidHom.toAdditive (Units.map QuadraticAlgebra.norm)).comp
    (mkCoord f).toAddMonoidHom
  naturality i h x := Additive.toMul.injective (Units.ext (show (w _).norm = i (w x).norm by
    rw [w_map, Plane.push_norm]))

lemma norm_eq (f : ℚ →+* R) (x : Middle.pt f) (a : Additive Rˣ) :
    normMorphism.app f x = a ↔ (w x).norm = a.toMul.val :=
  (Units.val_injective.comp Additive.toMul.injective).eq_iff.symm

lemma exists_norm (f : ℚ →+* R) (a : Additive Rˣ) :
    (∃ x, normMorphism.app f x = a) ↔ ∃ z : Plane R, z.norm = a.toMul.val := by
  simp_rw [norm_eq]
  constructor
  · rintro ⟨x,h⟩; exact ⟨_,h⟩
  rintro ⟨z,h⟩
  have hu : IsUnit z := by
    have : IsUnit z.norm := h.symm ▸ Units.isUnit _
    exact isUnit_of_mul_isUnit_left (y := star z) (QuadraticAlgebra.algebraMap_norm_eq_mul_star z ▸
      this.map (algebraMap R (Plane R)))
  refine ⟨(mkCoord f).symm (Additive.ofMul hu.unit), ?_⟩
  rw [w, AddEquiv.apply_symm_apply]
  exact h

lemma norm_fpqc : FpqcEpi normMorphism := by
  intro R _ f y
  let a := (y : Additive Rˣ).toMul.val
  let S := QuadraticAlgebra R a 0
  refine ⟨S, inferInstance, algebraMap R S, RingHom.faithfullyFlat_algebraMap_iff.mpr ?_,
    (exists_norm _ _).mpr ⟨⟨QuadraticAlgebra.omega,0⟩, ?_⟩⟩
  · cases subsingleton_or_nontrivial R
    · exact ⟨fun {m} hm => (hm.ne_top (Subsingleton.elim _ _)).elim⟩
    infer_instance
  · rw [Plane.norm_formula]
    change QuadraticAlgebra.omega ^ 2 + (0 : S) ^ 2 = algebraMap R S a
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk, QuadraticAlgebra.algebraMap_eq, sq, zero_mul,
      add_zero]

lemma norm_ses : SmoothExact includeC normMorphism := by
  refine FpqcExact.smooth ⟨?_, ?_, norm_fpqc⟩
  · intro R _ f x y h
    exact z_inj ((w_injection f x).symm.trans ((congrArg w h).trans (w_injection f y)))
  intro R _ f x
  rw [norm_eq]
  constructor
  · intro h
    exact ⟨loop _ h, w_inj (w_injection _ _)⟩
  · rintro ⟨y,rfl⟩
    change (w (injection f y)).norm = 1
    rw [w_injection, norm_z]

-- Res of Gm has trivial H¹; cf. `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ShaImpl`.
lemma h90 : Subsingleton Middle.galPts.H1 := by
  let i := GalAbs.lift ℚ L
  have h := GalAbs.restrict_isOpenEmbedding i
  let X := (Gm L).galPts
  let Y := X.coind _ h
  have : DiscreteTopology Y := CRep.discrete_coind ..
  let f : Middle.galPts.ρ.Equiv Y.ρ := (Gm L).resGeometric i
  let e : Middle.galPts ≅ Y :=
    { hom := ⟨f.toLinearMap, fun σ => DFunLike.congr_fun (f.isIntertwining' σ),
        continuous_of_discreteTopology⟩
      inv := ⟨f.symm.toLinearMap, fun σ => DFunLike.congr_fun (f.symm.isIntertwining' σ),
        continuous_of_discreteTopology⟩
      hom_inv_id := CRep.hom_ext f.left_inv
      inv_hom_id := CRep.hom_ext f.right_inv }
  have : Subsingleton X.H1 := inferInstanceAs (Subsingleton (unitsRep L).H1)
  have : Subsingleton (X.H 1) := X.h1Equiv.injective.subsingleton
  have : Subsingleton (Y.H 1) :=
    (ConcreteCategory.bijective_of_isIso (CRep.shapiroH _ h X 1).hom).1.subsingleton
  have : Subsingleton Y.H1 := Y.h1Equiv.symm.injective.subsingleton
  exact (CRep.h1Congr e).injective.subsingleton

/-- Class of `x² + y² = a`. -/
public def torsor : Additive ℚˣ →+ (C ℚ).galPts.H1 := norm_ses.boundary

public lemma torsor_surjective : Function.Surjective torsor := by
  have := h90
  exact fun c => (norm_ses.exact_boundary_right c).mp (Subsingleton.elim _ _)

public lemma torsor_kernel (a : Additive ℚˣ) :
    torsor a = 0 ↔ ∃ z : Plane ℚ, z.norm = a.toMul.val :=
  (norm_ses.exact_boundary_left a).trans (exists_norm _ _)

public lemma torsor_sha (a : Additive ℚˣ) :
    torsor a ∈ (C ℚ).sha ↔ ∀ v : Place ℚ,
      ∃ z : Plane v.Completion, z.norm = algebraMap ℚ _ a.toMul.val :=
  (norm_ses.boundary_mem_sha a).trans (forall_congr' fun _ => exists_norm _ _)

end Sequence

section Hasse

variable (p : Nat.Primes)

public lemma reduction_unit (x : ℤ_[p]) : PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, ← PadicInt.isUnit_iff]
  exact not_not

public lemma norm_inert (hp : p.val % 4 = 3) (x y : ℚ_[p]) :
    ‖x ^ 2 + y ^ 2‖ = max ‖x‖ ‖y‖ ^ 2 := by
  wlog h : ‖y‖ ≤ ‖x‖ generalizing x y
  · rw [add_comm, max_comm]
    exact this _ _ (le_of_not_ge h)
  rw [max_eq_left h]
  by_cases hx : x = 0
  · subst x; simp at h; subst y; simp
  let t : ℤ_[p] := ⟨y / x, by simpa [div_le_one (norm_pos_iff.mpr hx)] using h⟩
  have ht : ‖1 + t ^ 2‖ = 1 := by
    rw [← reduction_unit p, map_add, map_one, map_pow]
    intro e
    exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨PadicInt.toZMod t, by rw [← sq]; linear_combination -e⟩ hp
  have e : x ^ 2 + y ^ 2 = x ^ 2 * ((1 + t ^ 2 : ℤ_[p]) : ℚ_[p]) := by
    push_cast
    change _ = _ * (1 + (y / x) ^ 2)
    field_simp
  rw [e, norm_mul, norm_pow, ← PadicInt.norm_def, ht, mul_one]

public lemma val_eq_iff {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    x.valuation = y.valuation ↔ ‖x‖ = ‖y‖ := by
  have h : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy,
    (zpow_right_strictMono₀ h).injective.eq_iff, neg_inj]

lemma val_even (hp : p.val % 4 = 3) (z : Plane ℚ_[p]) :
    Even z.norm.valuation := by
  obtain ⟨x,hx⟩ : ∃ x, ‖z.norm‖ = ‖x ^ 2‖ := by
    rw [Plane.norm_formula, norm_inert p hp]
    rcases le_total ‖z.re‖ ‖z.im‖ with h | h
    · exact ⟨z.im, by rw [max_eq_right h, norm_pow]⟩
    · exact ⟨z.re, by rw [max_eq_left h, norm_pow]⟩
  by_cases hz : z.norm = 0
  · simp [hz]
  have : x ^ 2 ≠ 0 := norm_ne_zero_iff.mp (hx ▸ norm_ne_zero_iff.mpr hz)
  rw [(val_eq_iff p hz this).mpr hx, Padic.valuation_pow]
  simp

public lemma exists_prime (hp : p.val % 4 ≠ 3) :
    ∃ w : Plane ℤ, w.norm = p.val := by
  by_cases h2 : p.val = 2
  · exact ⟨⟨1,1⟩, by rw [h2, Plane.norm_formula]; decide⟩
  obtain ⟨a,b,h⟩ := Nat.Prime.sq_add_sq hp
  refine ⟨⟨a,b⟩, ?_⟩
  rw [Plane.norm_formula]
  change (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = _
  exact_mod_cast h

lemma global_nat (n : ℕ) (hne : n ≠ 0)
    (h : ∀ p : Nat.Primes, ∃ z : Plane ℚ_[p], z.norm = n) :
    ∃ z : Plane ℚ, z.norm = n := by
  change (n : ℚ) ∈ MonoidHom.mrange (QuadraticAlgebra.norm (a := -1) (b := 0))
  rw [← Nat.prod_factorization_pow_eq_self hne, Finsupp.prod, Nat.cast_prod]
  refine Submonoid.prod_mem _ fun q hq => ?_
  have hpr := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hpr⟩
  let p : Nat.Primes := ⟨q,hpr⟩
  rw [Nat.cast_pow, Nat.factorization_def n hpr]
  by_cases hp : p.val % 4 = 3
  · obtain ⟨z,hz⟩ := h p
    have he := val_even p hp z
    rw [hz, Padic.valuation_natCast, Int.even_coe_nat] at he
    obtain ⟨k,hk⟩ := he
    exact ⟨algebraMap _ _ ((q : ℚ)^k), by rw [QuadraticAlgebra.norm_algebraMap, hk, pow_add, sq]⟩
  · apply Submonoid.pow_mem
    obtain ⟨w,hw⟩ := exists_prime p hp
    exact ⟨Plane.push (Int.castRingHom ℚ) w, by rw [Plane.push_norm, hw, map_natCast]⟩

lemma global_norm (a : ℚ) (ha : a ≠ 0) (h : ∀ v : Place ℚ,
      ∃ z : Plane v.Completion, z.norm = algebraMap ℚ _ a) :
    ∃ z : Plane ℚ, z.norm = a := by
  have hpos : 0 ≤ a := by
    obtain ⟨z,hz⟩ : ∃ z : Plane ℝ, z.norm = (a : ℝ) := h (.infinite ratInf)
    have : (0 : ℝ) ≤ (a : ℝ) := by rw [← hz, Plane.norm_formula]; positivity
    exact_mod_cast this
  let d : ℚ := a.den
  have hd : d ≠ 0 := by unfold d; exact_mod_cast a.den_ne_zero
  obtain ⟨n,hn⟩ : ∃ n : ℕ, (n : ℚ) = a * d ^ 2 := by
    refine ⟨a.num.toNat * a.den, ?_⟩
    have hnum : (a.num.toNat : ℚ) = (a.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hpos)
    rw [Nat.cast_mul, hnum, (div_eq_iff hd).mp a.num_div_den, mul_assoc, sq]
  have hne : n ≠ 0 := (Nat.cast_ne_zero (R := ℚ)).mp (hn.symm ▸ mul_ne_zero ha (pow_ne_zero _ hd))
  have loc (p : Nat.Primes) : ∃ z : Plane ℚ_[p], z.norm = n := by
    obtain ⟨z,hz⟩ : ∃ z : Plane ℚ_[p], z.norm = algebraMap ℚ ℚ_[p] a := h (.finite (ratPlace p))
    refine ⟨z * algebraMap _ _ (algebraMap ℚ ℚ_[p] d), ?_⟩
    rw [map_mul, hz, QuadraticAlgebra.norm_algebraMap, ← map_pow, ← map_mul, ← hn, map_natCast]
  obtain ⟨z,hz⟩ := global_nat n hne loc
  refine ⟨z * algebraMap _ _ d⁻¹, ?_⟩
  rw [map_mul, hz, hn, QuadraticAlgebra.norm_algebraMap]
  field_simp

public lemma subsingleton_sha : Subsingleton (C ℚ).Sha := by
  have hz (x : (C ℚ).Sha) : x = 0 := by
    rcases x with ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := torsor_surjective x
    exact Subtype.ext ((torsor_kernel a).mpr (global_norm _ a.toMul.ne_zero ((torsor_sha a).mp hx)))
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Hasse

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo
