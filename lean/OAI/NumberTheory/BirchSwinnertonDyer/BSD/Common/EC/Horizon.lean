module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Exception
public import OAI.NumberTheory.BirchSwinnertonDyer.MulChar.Dirichlet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Angle
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight

/-!
# Globalizing the sign; translating the weight

Prolong the possible-exception calculation to an isomorphism of whole branches.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P6 Patch Brand CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology _root_.Matrix

open PowerSeries Function Topology Filter

variable {E : EC ℚ} {p : Primes} {S : Finset Primes} {τ : Branch p}

private theorem passes {A B : Type} [Group A] [Group B]
    (f : A →* B) (hf : Surjective f) (χ : A →* ℤ)
    (h : ∀ a, f a = 1 → χ a = 1) :
    ∃ u : B →* ℤˣ, ∀ a, (u (f a)).val = χ a := by
  obtain ⟨u,hu⟩ := (f.liftOfSurjective hf).symm.surjective
    ⟨χ.toHomUnits, fun a ha => Units.ext (h a ha)⟩
  have : u.comp f = _ := congrArg Subtype.val hu
  exact ⟨u,fun a => congrArg Units.val (DFunLike.congr_fun this a)⟩

private theorem badge (b : ℤ_[p]ˣ →ₜ* ℤ) :
    ∃ (d : ℕ) (α : DirichletCharacter ℤ (p.val ^ d)), ∀ g,
      α.geo g = b (cyc ℚ p g) := by
  have : ∀ᶠ y in 𝓝 1, b y = 1 :=
    ((isOpen_discrete {1}).preimage b.continuous).mem_nhds (show b 1 = 1 from map_one _)
  rw [Units.isOpenEmbedding_val.isInducing.nhds_eq_comap] at this
  obtain ⟨d,_,hd⟩ := ((red_basis p _).comap _).eventually_iff.mp this
  obtain ⟨u,hu⟩ := passes _ (surj_ρ p d) b fun y h => hd (congrArg Units.val
    (show ρ p d y = ρ p d 1 from h.trans (map_one _).symm))
  refine ⟨d,MulChar.ofUnitHom (u.comp (invMonoidHom (α := _))),fun g => ?_⟩
  rw [MulChar.geo_apply,MulChar.ofUnitHom_coe]
  have : ρ p d (cyc ℚ p g) = cycMod ℚ _ g := Units.ext (cyc_toZModPow ..)
  rw [← this]
  change (u (_⁻¹⁻¹)).val = _
  rw [inv_inv]
  exact hu _

private theorem global {hs : E.Eligible p S} {q : Ideal (Λ p)} [q.IsPrime]
    (h : hs.Except τ q) (hp : (p.val:Λ p) ∉ q) :
    ∃ b : ℤ_[p]ˣ →ₜ* ℤ, ∀ x,
      algebraMap (Λ p) q.ResidueField (Brand.char τ x).val =
        algebraMap ℤ_[p] _ ((b x : ℤ_[p]) * x.val) := by
  obtain ⟨χ,hχ⟩ := h.only_wind hp
  let κ := cyc ℚ_[p] p
  have a (g) : algebraMap (Λ p) q.ResidueField (Brand.char τ (κ g)).val =
      algebraMap ℤ_[p] _ ((χ g : ℤ_[p]) * (κ g).val) := by
    rw [map_mul,map_intCast]
    conv_lhs => rw [show (κ g) = _ from (cyc_loc (ratPlace p) p g).symm]
    exact hχ g
  have s : Surjective κ := fun x => by
    obtain ⟨g,_,hg⟩ := cyc_surjective_localInertia p x
    exact ⟨g,hg⟩
  have ker (g) (hg : κ g = 1) : χ g = 1 := by
    apply Int.cast_injective (α := ℤ_[p])
    apply Eligible.pole_inj q hp
    simpa [hg] using (a g).symm
  obtain ⟨u,hu⟩ := passes _ s χ ker
  let b := (Units.coeHom _).comp u
  have eqn : b ∘ κ = ⇑χ := funext hu
  have c : Continuous b := by
    have w : Continuous κ := cyc_continuous ..
    rw [(w.isClosedMap.isQuotientMap w s).continuous_iff,eqn]
    exact χ.continuous
  refine ⟨⟨b,c⟩, fun x => ?_⟩
  obtain ⟨g,rfl⟩ := s x
  rw [a]
  exact congrArg (fun z : ℤ => algebraMap ℤ_[p] _ (z * (κ g).val)) (hu g).symm


open IsLocalRing in
private theorem pick {q : Ideal (Λ p)} [q.IsPrime] (y : Λ p)
    (h : algebraMap (Λ p) q.ResidueField X = algebraMap ℤ_[p] _ (weight p 1 y)) :
    ∃ f : Λ p →ₐ[ℤ_[p]] Λ p, f X = y := by
  have ny : y ∈ maximalIdeal (Λ p) := by
    let z := algebraMap ℤ_[p] (Λ p) (weight p 1 y)
    have xz : X - z ∈ q := Ideal.algebraMap_residueField_eq_zero.mp (by
      rw [map_sub,h,← IsScalarTower.algebraMap_apply,sub_self])
    have hm := le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›) xz
    have nx : (X : Λ p) ∈ maximalIdeal (Λ p) := fun u => by
      simpa using u.map constantCoeff
    have nz := (maximalIdeal (Λ p)).sub_mem nx hm
    rw [sub_sub_cancel] at nz
    exact fun u => nz ((u.map (weight p 1)).map _)

  have he : HasEval y :=
    (Tight.basis (Λ p)).tendsto_right_iff.mpr fun n _ =>
      (eventually_ge_atTop n).mono fun _ hm => Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow ny _)
  have := Tight.linear (Λ p)
  have := Tight.continuousSMul (R := ℤ_[p]) (S := Λ p)
  exact ⟨aeval he,by rw [coe_aeval,eval₂_X]⟩

private theorem vanishing {q : Ideal (Λ p)} [q.IsPrime] (hp : (p.val:Λ p) ∉ q)
    (w : Λ p →+* ℤ_[p]) (h : algebraMap (Λ p) q.ResidueField X = algebraMap ℤ_[p] _ (w X)) :
    ∀ x ∈ q, w x = 0 := by
  let i := algebraMap ℤ_[p] (Λ p)
  let j := Ideal.Quotient.mk q
  have cj : Continuous j := continuous_quot_mk
  have := Tight.t2_module (Λ p) ((Λ p) ⧸ q)
  have eqn : j = j.comp (i.comp w) :=
    lambda_ext cj (cj.comp (Tight.continuous _)) (by
      change j X = j (i (w X))
      rw [← sub_eq_zero,← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.algebraMap_residueField_eq_zero.mp (by
        rw [map_sub,h,← IsScalarTower.algebraMap_apply,sub_self])))
  intro x hx
  apply Eligible.pole_inj q hp
  rw [map_zero,IsScalarTower.algebraMap_apply _ (Λ p)]
  apply Ideal.algebraMap_residueField_eq_zero.mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (DFunLike.congr_fun eqn.symm x).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

private theorem pin (f g : ℤ_[p]ˣ →* Λ p) (cf : Continuous f) (cg : Continuous g)
    (ht : ∀ t, f (teich p t) = g (teich p t)) (hw : f (γ p) = g (γ p)) (x) :
    f x = g x := by
  have kernel (r : ℤ_[p]) : f (Brand.principal p (.ofAdd r)) = g (Brand.principal p (.ofAdd r)) := by
    induction r using PadicInt.denseRange_natCast.induction_on with
    | hp =>
      have h : Continuous (fun r => Brand.principal p (.ofAdd r)) := continuous_principal p
      exact isClosed_eq (cf.comp h) (cg.comp h)
    | ih n =>
      rw [show Brand.principal p (.ofAdd (n : ℤ_[p])) = γ p ^ n by simpa using principal_int p n]
      rw [map_pow,map_pow,hw]
  rw [← multiply p x,map_mul,map_mul,ht]
  exact congrArg _ (kernel ((index p x).toAdd))

public theorem Eligible.Except.slide {hs : E.Eligible p S} {q : Ideal (Λ p)} [q.IsPrime]
    (h : hs.Except τ q) (hp : (p.val:Λ p) ∉ q) :
    ∃ (d : ℕ) (α : DirichletCharacter ℤ (p.val ^ d)) (f : Λ p ≃ₐ[ℤ_[p]] Λ p), Continuous f ∧
      (∀ g, f (wind τ g) = α.geo g * wind (1 : Branch p) g) ∧
      (∀ x ∈ q, weight p 1 (f x) = 0) := by
  obtain ⟨b,hb⟩ := global h hp
  let y : Λ p := (b (γ p) : Λ p) * (1+X) - 1
  have hX : algebraMap (Λ p) q.ResidueField X = algebraMap ℤ_[p] _ (weight p 1 y) := by
    rw [show weight p 1 y = b (γ p) * (γ p).val - 1 by simp [y],map_sub,map_one,
      ← hb, char_γ,map_add,map_one]
    abel
  obtain ⟨f,hf⟩ := pick y hX
  have invol : Involutive f := by
    have : f.toRingHom.comp f.toRingHom = RingHom.id (Λ p) := by
      refine lambda_ext (Tight.continuous _) continuous_id ?_
      change f (f X) = X
      rw [hf]
      change f (_ - _) = _
      rw [map_sub,map_mul,map_intCast,map_add,map_one,hf]
      unfold y
      rcases Int.isUnit_iff.mp ((Group.isUnit (γ p)).map b) with e | e <;>
        rw [e] <;> push_cast <;> ring
    exact fun x => DFunLike.congr_fun this x
  obtain ⟨d,α,hα⟩ := badge b
  have cf : Continuous f := Tight.continuous f.toRingHom
  refine ⟨d,α,AlgEquiv.ofBijective f invol.bijective,cf,?_,
    vanishing hp ((weight p 1).comp f.toRingHom) (by rw [RingHom.comp_apply]; exact hf.symm ▸ hX)⟩
  let u (σ) := (Units.coeHom (Λ p)).comp (Brand.char σ)
  let v := (Int.castRingHom (Λ p)).toMonoidHom.comp b.toMonoidHom
  have cu (σ) : Continuous (u σ) := Units.continuous_val.comp (continuous_char σ)
  have cv : Continuous v :=
    (show Continuous (Int.cast : ℤ → Λ p) from continuous_of_discreteTopology).comp b.continuous
  intro g
  rw [hα]
  refine pin (f.toRingHom.toMonoidHom.comp (u τ)) (v * u 1)
    (cf.comp (cu τ)) (cv.mul (cu 1)) (fun t => ?_) ?_ (cyc ℚ p g)
  · have ht : (turn τ t).val = b (teich p t) * (teich p t).val := by
      apply pole_inj q hp
      rw [← hb,char_teich]
      exact IsScalarTower.algebraMap_apply _ (Λ p) _ _
    have tt : turn 1 t = teich p t := by simpa using turn_int 1 t
    change f (Brand.char τ _).val = ↑(b (teich p t)) * (Brand.char (1 : Branch p) _).val
    rw [char_teich,char_teich,tt,ht]
    refine (f.commutes _).trans ?_
    rw [map_mul,map_intCast]; rfl
  · change f (Brand.char τ _).val = ↑(b (γ p)) * (Brand.char (1 : Branch p) _).val
    rw [char_γ,char_γ,map_add,map_one,hf]
    simp [y]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
