module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEulerKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Present

/-!
The Kummer models for the low-degree calculation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler

open Function CategoryTheory CRep GAb

variable {p : ℕ}

section Build

variable {G H Q : Type} [Group G] [Group H] [Group Q]
    [TopologicalSpace G] [TopologicalSpace H]

private lemma mk_inj {Z : CRep ℤ H} (hz : ∀ a, Z.ρ a = 1) :
    Injective (H1.mk (M := Z)) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz' ↦ ?_
  obtain ⟨x,rfl⟩ := (H1.mk_eq_zero_iff z).mp hz'
  exact Z1.ext fun a ↦ by simp [hz]

private lemma build {q : G →* Q} {r : H →ₜ* G} (e : Extension q r)
    {Y : CRep ℤ G} {X : GAb Q} (ty : q.ker ≤ Y.ρ.ker)
    {Z : CRep ℤ H} (d : Y.res r ≅ Z)
    (ht : ∃ f : Y →+ X, Injective f ∧ Function.Exact f (X.mulMap p) ∧
      ∀ g y, f (Y.ρ g y) = X.act (q g) (f y))
    (κ : X →+ Z.H1) (hs : Surjective κ) (he : Function.Exact (X.mulMap p) κ)
    (hh : Finite Z.H1)
    (h : ∀ g a b, g * r a = r b * g → ∀ x z z',
      H1.mk (d.hom.Z1 z) = κ x → H1.mk (d.hom.Z1 z') = κ (X.act (q g) x) →
      z' b = Y.ρ g (z a)) :
    IsKummer p q r Y X := by
  let f := (LinearEquiv.ofBijective H1.mk
    ⟨mk_inj (Z := Y.res r) (e.triv ty),H1.mk_surjective⟩).trans (h1Congr d)
  let t := f.symm.toLinearMap.toAddMonoidHom.comp κ
  have ft (x) : f (t x) = κ x := f.apply_symm_apply _
  refine ⟨ht,⟨t,f.symm.surjective.comp hs,?_,?_⟩,Finite.of_injective _ f.injective⟩
  · intro x
    rw [← f.injective.eq_iff,map_zero,ft,he]
  · exact fun g a b ha x ↦ h g a b ha x _ _ (ft x) (ft _)

end Build

variable {K L : Type} [Field K] [Field L] [Algebra K L]

abbrev units (K L : Type) [Field K] [Field L] [Algebra K L] : GAb Gal(L/K) where
  V := Additive Lˣ
  act g := MonoidHom.toAdditive (Units.map g.toMonoidHom)
  one_act _ := rfl
  mul_act _ _ _ := rfl

variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) [NeZero p]


section Absolute

variable [FiniteDimensional K L] [IsGalois K L]

abbrev absQ : GalAbs K →* Gal(L/K) :=
  (GalAbs.quotient (GalAbs.embedding i)).toMonoidHom

variable [CharZero K] [CharZero L]

omit [CharZero K] in
lemma extension_abs : Extension (absQ i) (GalAbs.restrict i) where
  surj := GalAbs.quotient_surjective _
  openEmb := GalAbs.restrict_isOpenEmbedding i
  range := by
    ext σ
    rw [GalAbs.mem_range_restrict,MonoidHom.mem_ker]
    simp only [← GalAbs.quotient_apply]
    exact ⟨fun h ↦ DFunLike.ext _ _ (fun x ↦ (GalAbs.embedding i).injective (h x)),
      fun h x ↦ congrArg _ (DFunLike.congr_fun h x)⟩

variable (ty : (absQ i).ker ≤ (muRep K p).ρ.ker)
include ty

private lemma triv_mu (a : GalAbs L) : (muRep L p).ρ a = 1 := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨x,rfl⟩ := (Hom.bijective (muRep.along p i)).surjective x
  rw [← (muRep.along p i).comm]
  change muRep.along p i ((muRep K p).ρ (GalAbs.restrict i a) _) = _
  rw [(extension_abs i).triv ty]
  rfl

private lemma tors_abs :
    ∃ f : muRep K p →+ Additive Lˣ, Injective f ∧
      Function.Exact f ((units K L).mulMap p) ∧
      ∀ g y, f ((muRep K p).ρ g y) = (units K L).act (absQ i g) (f y) := by
  let j := GalAbs.embedding i
  let v (x : Additive Lˣ) := j x.toMul.val
  have hv : Injective v := fun x y h ↦ Additive.toMul.injective (Units.ext (j.injective h))
  have vz : v 0 = 1 := map_one j
  have ex (y : muRep K p) : ∃ x, v x = muRep.val y := by
    let z := muRep.along p i y
    obtain ⟨x,hx⟩ := (unitsRep.mem_range_includeBase (muRep.toUnits L p z)).mpr (fun a ↦ by
      rw [← (muRep.toUnits L p).comm,triv_mu i ty,Module.End.one_apply])
    refine ⟨x,(embedding_injective i) ?_⟩
    rw [show i (v x) = _ from GalAbs.embedding_commutes i x.toMul.val]
    exact congrArg unitsRep.val hx
  choose f hf using ex
  let F : muRep K p →+ Additive Lˣ := {
    toFun := f
    map_zero' := hv (by rw [hf,vz,muRep.val_zero])
    map_add' a b := hv (by
      rw [hf,muRep.val_add,← hf,← hf]
      exact (map_mul j _ _).symm)
  }
  refine ⟨F,fun _ _ e ↦ muRep.ext (by rw [← hf,← hf]; exact congrArg v e),?_,?_⟩
  · intro x
    change p • x = 0 ↔ _

    constructor
    · intro hx
      have hp : v x ^ p = 1 := by
        rw [show v x ^ p = v (p • x) from (map_pow j x.toMul.val p).symm,hx,vz]
      exact ⟨muRep.mk (v x) hp, hv (hf _)⟩
    · rintro ⟨y,rfl⟩
      rw [← map_nsmul,muRep.killedBy,map_zero]
  · intro g y
    refine hv ?_
    change v (f _) = _
    rw [hf,muRep.val_ρ, ← hf]
    exact (GalAbs.quotient_apply j g (f y).toMul.val).symm

private lemma cov_abs (g : GalAbs K) (a b : GalAbs L)
    (h : g * GalAbs.restrict i a = GalAbs.restrict i b * g)
    (x z z')
    (hz : H1.mk ((muRep.along p i).Z1 z) = muRep.kummer L p x)
    (hz' : H1.mk ((muRep.along p i).Z1 z') =
      muRep.kummer L p ((units K L).act (absQ i g) x)) :
    z' b = (muRep K p).ρ g (z a) := by
  let j := GalAbs.embedding i
  have eval (x : Additive Lˣ) (z)
      (hz : H1.mk ((muRep.along p i).Z1 z) = muRep.kummer L p x)
      (y : AlgebraicClosure K) (hy : y ^ p = j x.toMul.val) (a) :
      muRep.val (z a) = GalAbs.restrict i a y / y := by
    obtain ⟨c,hc,he⟩ := muRep.exists_kummer_mk (n := p) x (i y)
      (by rw [← map_pow,hy]; exact GalAbs.embedding_commutes ..)
    have hb := mk_inj (triv_mu i ty) (hz.trans hc)
    apply embedding_injective i
    rw [map_div₀,GalAbs.restrict_apply, ← he, ← hb]
    rfl
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (j x.toMul.val) (NeZero.pos p)
  have hy' : (g y)^p = j ((units K L).act (absQ i g) x).toMul.val := by
    rw [← map_pow,hy]
    exact (GalAbs.quotient_apply j g x.toMul.val).symm

  apply muRep.ext
  rw [muRep.val_ρ,eval _ _ hz y hy,eval _ _ hz' _ hy',map_div₀]
  exact congrArg (· / g y) (DFunLike.congr_fun h.symm y)

lemma abs_isKummer (h : Finite (muRep L p).H1) :
    IsKummer p (absQ i) (GalAbs.restrict i) (muRep K p) (units K L) :=
  build (extension_abs i) ty (muRep.restrictIso p i) (tors_abs i ty)
    (muRep.kummer L p) (muRep.kummer_surjective L p)
    (fun _ ↦ muRep.kummer_eq_zero_iff _) h (cov_abs i ty)

end Absolute

variable [NumberField K] [NumberField L] [Places K] [Places L]
  {S : Finset Nat.Primes}


omit [Places K] in
lemma acts_sUnits (g : Gal(L/K)) (x : sUnits L S) :
    (units K L).act g x.val ∈ sUnits L S := by
  rw [mem_sUnits]
  intro v hv
  have h := mem_sUnits.mp x.prop (g⁻¹ • v) (by rw [FPlace.p_smul]; exact hv)
  change (g⁻¹ • v).abs x.val.toMul.val = _ at h
  rw [FPlace.abs_smul] at h
  exact h

variable (K L S) in
abbrev sUnitsRep : GAb Gal(L/K) where
  V := sUnits L S
  act g := (((units K L).act g).comp (sUnits L S).subtype).codRestrict _ (acts_sUnits g)
  one_act _ := rfl
  mul_act _ _ _ := rfl

variable [IsGalois K L] (u : FieldUnram K L S)
include u

def ramQ : GalS K S →* Gal(L/K) :=
  QuotientGroup.lift (GalRam.subgroup K S) (absQ i) (by
    rw [← (extension_abs i).range]
    exact (GalRam.fieldUnram_iff_range i).mp u)

lemma ramQ_proj (g) : ramQ i u (GalRam.proj K S g) = absQ i g := rfl

lemma extension_ram : Extension (ramQ i u) (GalS.restrict S i) where
  surj x := by
    obtain ⟨g,rfl⟩ := (extension_abs i).surj x
    exact ⟨_,ramQ_proj i u g⟩
  openEmb := GalRam.restrict_isOpenEmbedding i u
  range := by
    ext σ
    obtain ⟨g,rfl⟩ := GalRam.proj_surjective K S σ
    rw [MonoidHom.mem_ker,ramQ_proj,← MonoidHom.mem_ker,← (extension_abs i).range,
      ← GalRam.comap_range_restrict i u]
    rfl

variable (hp : SupportedOn S p)

private lemma tors_ram (tya : (absQ i).ker ≤ (muRep K p).ρ.ker) :
    ∃ f : muS K p hp →+ sUnits L S, Injective f ∧
      Function.Exact f ((sUnitsRep K L S).mulMap p) ∧
      ∀ g y, f ((muS K p hp).ρ g y) = (sUnitsRep K L S).act (ramQ i u g) (f y) := by
  obtain ⟨f,hf,he,ht⟩ := tors_abs i tya
  let F : muS K p hp →+ sUnits L S :=
    f.codRestrict _ (fun x ↦ (mem_sUnits_nsmul p).mp (by
      rw [← map_nsmul,muRep.killedBy,map_zero]
      exact zero_mem _))
  refine ⟨F,fun _ _ h ↦ hf (congrArg Subtype.val h),fun x ↦ ⟨?_,?_⟩,?_⟩
  · intro h
    obtain ⟨y,hy⟩ := (he x).mp (congrArg Subtype.val h)
    exact ⟨y,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext ((he _).mpr ⟨y,rfl⟩)
  · intro g y
    obtain ⟨g,rfl⟩ := GalRam.proj_surjective K S g
    exact Subtype.ext (ht g y)

lemma ram_isKummer (h : PrincipalOut L S)
    (ty : (ramQ i u).ker ≤ (muS K p hp).ρ.ker) :
    IsKummer p (ramQ i u) (GalS.restrict S i) (muS K p hp) (sUnitsRep K L S) := by
  have tya : (absQ i).ker ≤ (muRep K p).ρ.ker := fun g hg ↦
    ty (show GalRam.proj K S g ∈ (ramQ i u).ker from hg)
  let d := muS.restrictIso i hp
  refine build (extension_ram i u) ty d (tors_ram i u hp tya)
    (muS.kummer L p hp) (muS.kummer_surjective L p hp h)
    (fun _ ↦ muS.kummer_eq_zero_iff ..) (muS.finite_H1 ..) ?_
  let Y := (muS K p hp).res (GalS.restrict S i)
  let Ya := (muRep K p).res (GalAbs.restrict i)
  let P := GalRam.proj L S
  let f (z : Y.Z1) : Ya.Z1 := Y.restZ1 P z
  have t (x : sUnits L S) (z) (hz : H1.mk (d.hom.Z1 z) = muS.kummer L p hp x) :
      H1.mk ((muRep.along p i).Z1 (f z)) = muRep.kummer L p x.val := by
    rw [← muS.inflate_kummer L p hp x, ← hz,muS.inflate,inflateH1_mk]
    exact congrArg H1.mk (Z1.ext fun _ ↦ rfl)

  intro g a b he x z z' hz hz'
  obtain ⟨g,rfl⟩ := GalRam.proj_surjective K S g
  obtain ⟨a,rfl⟩ := GalRam.proj_surjective L S a
  obtain ⟨b,hb,rfl⟩ := GalRam.restrict_lift i u
    (g * GalAbs.restrict i a * g⁻¹) b (by
      rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul]
      exact he)
  exact cov_abs i tya g a b ((mul_inv_eq_iff_eq_mul).mp hb.symm)
    x.val (f z) (f z') (t x z hz) (t ((sUnitsRep K L S).act (ramQ i u (GalRam.proj K S g)) x) z' hz')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler
