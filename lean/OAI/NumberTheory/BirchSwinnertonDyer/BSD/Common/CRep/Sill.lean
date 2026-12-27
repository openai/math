module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.DiscSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cochains
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom

/-!
# The disc lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open Function
open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex
open ZWeight

variable {p : Nat.Primes}

local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "γ" => ZHat.gen

section

variable (M : CRep ℤ_[p] (Multiplicative ZHat))
  [Module.Finite ℤ_[p] M] [IsModuleTopology ℤ_[p] M]

/-- Evaluation on arithmetic Frobenius, also valid for finitely generated modules. -/
lemma bijective_eval_gen : Bijective (Z1.eval (M := M) γ) := by
  constructor
  · intro z z' h
    ext g
    apply FGP.ext p
    intro n
    have : (M.toModPow n).Z1 z = (M.toModPow n).Z1 z' :=
      (M.modPow n).injective_Z1_gen (congrArg (M.toModPow n) h)
    exact DFunLike.congr_fun this g
  · intro x
    choose z hz using fun n => (M.modPow n).bijective_Z1_gen.2 (M.toModPow n x)
    change ∀ n, z n γ = _ at hz
    have lift (g) : ∃ y, ∀ n, M.toModPow n y = z n g := by
      apply (FGP.towerLimit p M).exists_lift
      intro n
      let t := M.modPowDesc (Nat.le_succ n)
      have : t.Z1 (z _) = z n := by
        apply (M.modPow n).injective_Z1_gen
        change t (z _ γ) = z n γ
        rw [hz,hz]
        exact ModPow.desc_mk (h := Nat.le_succ n) ..
      exact DFunLike.congr_fun this g
    choose y hy using lift
    have cont : Continuous y := by
      refine (FGP.continuous_iff p M y).mpr fun n => ?_
      exact (z n).continuous.congr (fun g => (hy g n).symm)
    refine ⟨.mk y cont ?_, FGP.ext p fun n => (hy γ n).trans (hz n)⟩
    intro g h
    apply FGP.ext p
    intro n
    change (M.toModPow n).hom _ = (M.toModPow n).hom _
    rw [map_add,(M.toModPow n).comm,hy,hy,hy,(z n).mul]

lemma disc_coker :
    Nonempty ((M ⧸ (1 - M.ρ γ⁻¹).range) ≃ₗ[R] M.H1) := by
  let e : M.Z1 ≃ₗ[R] M := LinearEquiv.ofBijective
    ((M.ρ γ⁻¹).comp (Z1.eval γ))
    (((Module.End.isUnit_iff _).mp ((M.ρ.asGroupHom γ⁻¹).isUnit)).comp M.bijective_eval_gen)
  let f := H1.mk.comp e.symm.toLinearMap
  refine ⟨Exact.linearEquivOfSurjective (g := f) ?_
    (H1.mk_surjective.comp e.symm.surjective)⟩
  intro x
  change H1.mk (e.symm x) = 0 ↔ ∃ y, _ = x
  rw [H1.mk_eq_zero_iff]
  apply exists_congr
  intro y
  rw [← e.injective.eq_iff, e.apply_symm_apply]
  congr! 1
  change M.ρ γ⁻¹ (M.ρ γ y - y) = _
  rw [map_sub, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

variable [Module.IsTorsionFree ℤ_[p] M]

lemma subsingleton_H_disc (i : ℤ) (hi : 1 < i) : Subsingleton (M.H i) := by
  have fin (a j) := (M.modPow a).finite_H_zhat j
  have sub (a) := (M.modPow a).subsingleton_H_zhat i hi
  exact M.cochains_tower.subsingleton i

lemma fg_H_disc (i : ℤ) : Module.Finite R (M.H i) := by
  have fin (a j) := (M.modPow a).finite_H_zhat j
  exact M.cochains_tower.finite i

lemma disc_length {E : Type} [AddCommGroup E] [Module K E]
    {f : M →ₛₗ[algebraMap R K] E} (hf : InvertsP f)
    (u : Module.End K E) (hu : ∀ x, f (M.ρ γ⁻¹ x) = u (f x))
    (bi : Bijective (1 - u : Module.End K E)) :
    Finite M.H1 ∧ (alog p M.H1 : ℤ) = (LinearMap.det (1 - u : Module.End K E)).valuation := by
  have eq x : f ((1 - M.ρ γ⁻¹) x) = (1 - u : Module.End K E) (f x) := by
    rw [LinearMap.sub_apply,map_sub,hu]; rfl
  have hi := fredholm hf _ _ eq bi
  obtain ⟨e⟩ := M.disc_coker
  have := hi.coker
  refine ⟨Finite.of_surjective _ e.surjective, ?_⟩
  have : Subsingleton (1 - M.ρ γ⁻¹).ker := by
    apply subsingleton_of_forall_eq 0
    rintro ⟨x,hx⟩
    exact Subtype.ext (hf.injective (bi.injective (by
      change (1 - u : Module.End K E) (f x) = (1 - u : Module.End K E) (f 0)
      rw [← eq,LinearMap.mem_ker.mp hx,map_zero,map_zero])))
  rw [← hi.val]
  unfold alog
  rw [Nat.card_congr e.toEquiv,(show Nat.card (1 - M.ρ γ⁻¹).ker = 1 from Nat.card_unique),
    padicValNat_one_right,Nat.cast_zero,sub_zero]

end

section

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
    {M : CRep ℤ_[p] (GalAbs F)}

lemma UnramifiedLocal.invariants (h : M.UnramifiedLocal) :
    M.frobRes.invariants = M.invariants := by
  ext x
  constructor
  · intro k g
    rw [← h.frobRes_degree]
    exact k _
  · exact fun k _ => k _

variable [Module.IsTorsionFree ℤ_[p] M] [Finite M.H1]

lemma UnramifiedLocal.z_degree (h : M.UnramifiedLocal) (z : M.Z1) (g) :
    z (localFrobSection F (localDegreeMap F g)) = z g := by
  let t := (p : R) ^ alog p M.H1
  have ht : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  have : H1.mk (t • z) = 0 := by rw [map_smul]; exact FGP.pow_alog_smul p _
  obtain ⟨x,hx⟩ := (H1.mk_eq_zero_iff _).mp this
  have eq (σ) : M.ρ σ x - x = t • z σ := DFunLike.congr_fun hx σ
  apply smul_right_injective M ht
  beta_reduce
  rw [← eq,← eq, ← h.frobRes_degree g]
  rfl

lemma UnramifiedLocal.bijective_inflate (h : M.UnramifiedLocal) :
    Bijective (mapH1 _ (M.frobResIso h).hom) := by
  let r := M.restH1 (localFrobSection F)
  refine ⟨LeftInverse.injective (g := r) ?_, RightInverse.surjective (g := r) ?_⟩
  · intro a
    obtain ⟨z,rfl⟩ := H1.mk_surjective a
    dsimp only [r]
    rw [mapH1_mk,restH1_mk]
    congr 1
    ext g
    exact congrArg z (degree_frobSection _ _)
  · intro a
    obtain ⟨z,rfl⟩ := H1.mk_surjective a
    dsimp only [r]
    rw [restH1_mk,mapH1_mk]
    congr 1
    ext g
    exact h.z_degree _ _

end

lemma unramInflate_bijective
    {F : Type} [Field F] [NumberField F] [Places F] {S : Finset Nat.Primes}
    (M : CRep R (GalS F S)) [Module.IsTorsionFree R M] (r : Ref F) (v : FPlace F)
    (hv : v.p ∉ S) [Finite (M.loc r (.finite v)).H1] :
    Bijective (homologyMap (M.unramInflate r v hv) 1) := by
  let T := M.loc r (.finite v)
  refine (T.h1Equiv.bijective.of_comp_iff' _).mp ?_
  have he := (M.unramified_loc r v hv).bijective_inflate
  have hn : _ = _ := funext (h1Equiv_map _ (M.unramHom r v hv))
  exact Eq.mpr (congrArg Bijective hn) (he.comp (M.unram r v).h1Equiv.bijective)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
