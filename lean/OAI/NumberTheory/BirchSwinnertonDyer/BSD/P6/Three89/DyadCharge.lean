module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Characters
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Factors.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam

/-! ### Dyadic conductor exponents from the two quadratic extensions -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common LocalFld MeasureTheory Common.Herbrand
open scoped LocalNorm
open IntermediateField

private abbrev q : Nat.Primes := ⟨2,Nat.prime_two⟩
private abbrev w := ratPlace q
private abbrev ℓ : Nat.Primes := ⟨3,Nat.prime_three⟩

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} [NeZero n] (χ : DirichletCharacter ℤ n) {T : EC ℚ}

private lemma action (tw : E.GeometricTwist T χ)
    (g : GalAbs ℚ_[2]) (hg : g ∈ localInertia ℚ_[2]) (v : T.Vp ℓ) :
    T.ρV ℓ (w.loc g) v = (χ.geo (w.loc g) : ℚ_[ℓ]) • v := by
  obtain ⟨e,he⟩ := tw.module ℓ
  have z := (EC.Factors.full_iff E (by decide : ℓ ≠ q)).mp
    (degree_two_of_good _ q (goodE q (by decide)))
  have hm : E.ρV ℓ (w.loc g) = 1 := z ⟨g,hg,rfl⟩
  obtain ⟨u,rfl⟩ := e.surjective v
  rw [he,hm]; rfl

private lemma index_two {G : Type} [Group G] (H : Subgroup G) (τ : G)
    (hne : τ ≠ 1) (two : ∀ g, g = 1 ∨ g = τ) (hτ : τ ∈ H) :
    Nat.card H = 2 := by
  have h : H = ⊤ := by
    refine top_unique fun g _ => ?_
    rcases two g with rfl|rfl
    · exact Subgroup.one_mem _
    · exact hτ
  rw [h, Subgroup.card_top, Nat.card_eq_two_iff]
  exact ⟨1,τ,hne.symm, Set.eq_univ_of_forall two⟩

private lemma mass_of_quadratic
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [NormedAlgebra ℚ_[2] K]
    [FiniteDimensional ℚ_[2] K] [IsGalois ℚ_[2] K]
    (i : K →ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2])
    (tw : E.GeometricTwist T χ)
    (τ : Gal(K/ℚ_[2])) (hne : τ ≠ 1) (two : ∀ g, g = 1 ∨ g = τ)
    (ker : ∀ g, χ.geo (w.loc g) = 1 ↔ GalAbs.quotient i g = 1) :
    T.conductorExp ⟨2,Nat.prime_two⟩ = 4 * mass (localUpperOver ℚ_[2] K) τ := by
  classical
  rw [mass, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  rw [Law.subgroup_apply, T.codim_eq (by decide : ℓ ≠ q) hr]
  split_ifs with h
  · have card := index_two _ τ hne two h
    rw [← map_localUpper i] at h
    obtain ⟨g,hg,gt⟩ := h
    have cne : χ.geo (w.loc g) ≠ 1 := fun e => hne (gt.symm.trans ((ker g).mp e))
    have bot : inertiaSpace (T.ρV ℓ) (w.absUpper r) = ⊥ := by
      refine le_bot_iff.mp (fun v hv => ?_)
      have gU : w.loc g ∈ w.absUpper r := ⟨g,hg,rfl⟩
      have e := (mem_inertiaSpace ..).mp hv _ gU
      rw [action χ tw g (localUpper_le_inertia _ _ hg)] at e
      rw [Submodule.mem_bot]
      have t : ((χ.geo (w.loc g) : ℚ_[ℓ]) - 1) • v = 0 := by
        rw [sub_smul,e,one_smul,sub_self]
      exact (smul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr (by exact_mod_cast cne))
    rw [bot, finrank_bot, card]
    norm_num
  · have all : inertiaSpace (T.ρV ℓ) (w.absUpper r) = ⊤ := by
      refine top_unique fun v _ => (mem_inertiaSpace ..).mpr ?_
      rintro _ ⟨g,hg,rfl⟩
      have cg : GalAbs.quotient i g ∈ localUpperOver ℚ_[2] K r := by
        rw [← map_localUpper i]
        exact ⟨_,hg,rfl⟩
      have e := (ker g).mpr ((two _).resolve_right (fun eq => h (eq ▸ cg)))
      change T.ρV ℓ (w.loc g) v = _
      rw [action χ tw g (localUpper_le_inertia _ _ hg),e,Int.cast_one,one_smul]
    rw [all, finrank_top, T.finrank_Vp_eq_two]
    norm_num

open WithZero

private lemma charged
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [NormedAlgebra ℚ_[2] K]
    [FiniteDimensional ℚ_[2] K] [IsGalois ℚ_[2] K]
    (i : K →ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2])
    (tw : E.GeometricTwist T χ)
    (τ : Gal(K/ℚ_[2])) (hne : τ ≠ 1) (two : ∀ g, g = 1 ∨ g = τ)
    (ker : ∀ g, χ.geo (w.loc g) = 1 ↔ GalAbs.quotient i g = 1)
    (hτ : τ ∈ localLower ℚ_[2] K 0)
    (z : K) (hz : τ z = -z)
    (a : ℕ) (h : (a = 2 ∧ z^2 = -1) ∨ (a = 3 ∧ z^2 = -2)) :
    T.conductorExp q = 2 * a := by
  have c := index_two _ τ hne two hτ
  have v : LocalFld.val K 2 = exp (-2) := by
    rw [← map_ofNat (algebraMap ℚ_[2] K), LocalFld.val_algebraMap, ← card_localLower_zero, c,
      show LocalFld.val ℚ_[2] 2 = exp (-1) by exact_mod_cast val_padic_p 2,
      ← exp_nsmul]
    rfl
  rw [mass_of_quadratic χ i tw τ hne two ker]
  unfold localUpperOver
  rw [(isLower_localLower ..).mass_eq hne, c]
  suffices jump (localLower ℚ_[2] K) τ = a by rw [this,Nat.cast_ofNat]; ring
  suffices ∃ π : K, LocalFld.val K π = exp (-1) ∧
      LocalFld.val K (τ π - π) = exp (-(a:ℤ)) by
    obtain ⟨π,p,r⟩ := this
    rw [val_displacement _ _ _ hτ hne _ p, exp_inj, neg_inj] at r
    exact_mod_cast r
  rcases h with ⟨rfl,r⟩|⟨rfl,r⟩
  · have vz : LocalFld.val K z = 1 := by
      apply (sq_eq_sq₀ (by simp) (by simp)).mp
      rw [← map_pow, r, Valuation.map_neg, map_one, one_pow]
    refine ⟨1+z, ?_, ?_⟩
    · apply (sq_eq_sq₀ (by simp) (by simp)).mp
      rw [← map_pow, show (1+z)^2 = 2*z by linear_combination r,
        map_mul,vz,mul_one,v,← exp_nsmul]
      rfl
    · rw [map_add,map_one,hz,show 1 + -z - (1+z) = -(2*z) by ring,
        Valuation.map_neg,map_mul,vz,mul_one,v]
      rfl
  · have vz : LocalFld.val K z = exp (-1) := by
      apply (sq_eq_sq₀ (by simp) (by simp)).mp
      rw [← map_pow, r, Valuation.map_neg, v, ← exp_nsmul]
      rfl
    refine ⟨z,vz,?_⟩
    rw [hz, show -z-z=-(2*z) by ring, Valuation.map_neg,map_mul,vz,v,← exp_add]
    rfl

private lemma kick
    (tw : E.GeometricTwist T χ) (prim : χ.IsPrimitive) (dvd : 2 ∣ n)
    (y : AlgebraicClosure ℚ_[2])
    (eig : ∀ g : GalAbs ℚ_[2], g y = χ.geo (w.loc g) * y)
    (a : ℕ) (d : ℤ) (sq : y^2 = d) (h : a=2 ∧ d= -1 ∨ a=3 ∧ d= -2)
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [NormedAlgebra ℚ_[2] K]
    [FiniteDimensional ℚ_[2] K] [IsGalois ℚ_[2] K]
    (i : K →ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2])
    (z : K) (iz : i z = y)
    (ext : Function.Injective fun g : Gal(K/ℚ_[2]) => g z) :
    T.conductorExp q = 2 * a := by
  have ne : y ≠ 0 := by
    intro hyn
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [hyn] at sq
  have inj : Function.Injective i := i.injective
  have zs : z ^ 2 = d := inj (by rw [map_pow,map_intCast,iz,sq])
  have flip (g : Gal(K/ℚ_[2])) (hne : g ≠ 1) : g z = -z := by
    have eq : g z ^ 2 = z ^ 2 := by rw [← map_pow,zs,map_intCast]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).resolve_left (fun eq => hne (ext eq))
  have ker (g : GalAbs ℚ_[2]) : χ.geo (w.loc g) = 1 ↔ GalAbs.quotient i g = 1 := by
    rw [← ext.eq_iff]
    change _ ↔ _ = z
    rw [← inj.eq_iff, GalAbs.quotient_apply, iz, eig,
      mul_eq_right₀ ne, Int.cast_eq_one]
  obtain ⟨_,⟨g,hg,rfl⟩,cg⟩ := χ.exists_geo_inertia_ne_one w prim dvd
  let τ := GalAbs.quotient i g
  have tn : τ ≠ 1 := mt (ker g).mpr cg
  refine charged χ i tw τ tn (fun b => ?_) ker ?_ z (flip τ tn) a ?_
  · exact or_iff_not_imp_left.mpr fun nb => ext ((flip b nb).trans (flip τ tn).symm)
  · rw [← map_localInertia_quotient _ _ i]
    exact ⟨_,hg,rfl⟩
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [zs]

private lemma eigen_charge
    (tw : E.GeometricTwist T χ) (prim : χ.IsPrimitive) (dvd : 2 ∣ n)
    (y : AlgebraicClosure ℚ_[2])
    (eig : ∀ g : GalAbs ℚ_[2], g y = χ.geo (w.loc g) * y)
    (a : ℕ) (d : ℤ) (sq : y^2 = d) (h : a=2 ∧ d= -1 ∨ a=3 ∧ d= -2) :
    T.conductorExp q = 2 * a := by
  have : Normal ℚ_[2] ℚ_[2]⟮y⟯ := normal_iff_forall_map_le.mpr fun g => by
    rw [map_le_iff_le_comap, adjoin_simple_le_iff]
    change g y ∈ ℚ_[2]⟮y⟯
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (show g y ^ 2 = y ^ 2 by rw [← map_pow, sq, map_intCast]) with e|e <;> rw [e]
    · exact mem_adjoin_simple_self ℚ_[2] y
    · exact neg_mem (mem_adjoin_simple_self ℚ_[2] y)
  have : IsGalois ℚ_[2] ℚ_[2]⟮y⟯ := ⟨⟩
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) y)
  let z : ℚ_[2]⟮y⟯ := ⟨y,mem_adjoin_simple_self _ _⟩
  let i := ℚ_[2]⟮y⟯.val
  have iz : i z = y := rfl
  have ext : Function.Injective fun g : Gal(ℚ_[2]⟮y⟯/ℚ_[2]) => g z := by
    intro g h e
    suffices g.toAlgHom = h.toAlgHom from AlgEquiv.ext fun x => DFunLike.congr_fun this x
    apply adjoin_algHom_ext
    rintro _ rfl
    exact e
  exact kick χ tw prim dvd y eig a d sq h i z iz ext

private lemma charge
    (tw : E.GeometricTwist T χ) (prim : χ.IsPrimitive) (dvd : 2 ∣ n)
    (a : ℕ) (d : ℤ)
    (eig : ∃ y : AlgebraicClosure ℚ, y^2 = d ∧ ∀ g : GalAbs ℚ, g y = χ.geo g * y)
    (h : a=2 ∧ d= -1 ∨ a=3 ∧ d= -2) :
    T.conductorExp q = 2 * a := by
  obtain ⟨y,s,e⟩ := eig
  refine eigen_charge χ tw prim dvd (w.prolong y) (fun g => ?_) a d ?_ h
  · refine ((Place.finite w).loc_apply g y).symm.trans ?_
    rw [e,map_mul,map_intCast]
  · refine (map_pow w.prolong _ _).symm.trans ?_
    rw [s,map_intCast]

public theorem charge₀ : F0.conductorExp ⟨2,Nat.prime_two⟩ = 6 :=
  (charge _ geometricTwist₀ primitive₀ (by decide) 3 (-2)
    (by simpa using eigen₀) (.inr ⟨rfl,rfl⟩)).trans (by norm_num)

public theorem charge₁ : F1.conductorExp ⟨2,Nat.prime_two⟩ = 4 := by
  refine (charge _ geometricTwist₁ primitive₁ (by decide) 2 (-1)
    ?_ (.inl ⟨rfl,rfl⟩)).trans (by norm_num)
  obtain ⟨u,s,e⟩ := eigen₁
  refine ⟨u/2, ?_, fun g => ?_⟩
  · rw [div_pow,s]; norm_num
  · rw [map_div₀,e,map_ofNat]; ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
