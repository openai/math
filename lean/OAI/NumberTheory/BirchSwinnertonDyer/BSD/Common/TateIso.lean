module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.VIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IsKummer

/-!
# Comparison in continuous representations

Packages the Tate-module comparison as an isomorphism of continuous
representations. Includes rational versions in the fixed coordinates
and comparison after changing base field along a prolongation. Also
includes Kummer predicates for marked motives.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix CategoryTheory

namespace BSD.Common

open P4
open scoped TensorProduct ModuleTop

namespace OneMotive

/-! ## Utility for extension of scalars -/

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]
variable {X Y : CRep ℤ_[p] G}
  [Module.Finite ℤ_[p] X] [IsModuleTopology ℤ_[p] X]
  [Module.Finite ℤ_[p] Y] [IsModuleTopology ℤ_[p] Y]

lemma baseChange_id (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 _) :
    f.baseChange ℚ_[p] ≫ g.baseChange ℚ_[p] = 𝟙 _ := by
  apply CRep.hom_injective
  rw [CRep.hom_comp, CRep.Hom.baseChange_hom, CRep.Hom.baseChange_hom,
      ← LinearMap.baseChange_comp, ← CRep.hom_comp, h, CRep.hom_id,
      LinearMap.baseChange_id, CRep.hom_id]

def ratIso (e : X ≅ Y) : X.baseChange ℚ_[p] ≅ Y.baseChange ℚ_[p] where
  hom := e.hom.baseChange _
  inv := e.inv.baseChange _
  hom_inv_id := baseChange_id _ _ e.hom_inv_id
  inv_hom_id := baseChange_id _ _ e.inv_hom_id

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : MatRep ℤ_[p] G ι) (B : MatRep ℤ_[p] G κ)

/-- Extend an integral comparison to rational coordinates. -/
def extendIso (e : A.toCRep ≅ X) : A.V ≅ X.baseChange ℚ_[p] :=
  A.VIso.symm ≪≫ ratIso e

variable (e : A.toCRep ≅ X) (e' : B.toCRep ≅ Y)

lemma ratIso_hom_tmul (d : X ≅ Y) (v : X) :
    (ratIso d).hom ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] v) =
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] d.hom v := rfl

private lemma inv_hom_apply {X Y : CRep ℚ_[p] G} (d : X ≅ Y) (v : X) :
    d.inv (d.hom v) = v :=
  LinearMap.congr_fun (congrArg CRep.Hom.hom d.hom_inv_id) v

lemma extendIso_hom (x : ι → ℤ_[p]) :
    (extendIso A e).hom (fun i => x i) =
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] e.hom x := by
  have h := A.VIso_hom_tmul 1 x
  rw [one_smul] at h
  change (ratIso e).hom (A.VIso.inv (algebraMap ℤ_[p] ℚ_[p] ∘ x)) = _
  rw [← h, inv_hom_apply, ratIso_hom_tmul]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma coe_mulVec (d : Matrix κ ι ℤ) (x : ι → ℤ_[p]) :
    d.castInt ℚ_[p] *ᵥ (fun i => x i) =
      fun i => ((d.castInt ℤ_[p] *ᵥ x) i : ℚ_[p]) := by
  funext i
  have t := (algebraMap ℤ_[p] ℚ_[p]).map_mulVec (d.castInt ℤ_[p]) x i
  rw [map_castInt] at t
  exact t.symm

omit [DecidableEq ι] in
private lemma ext_vec {K : Type} [AddCommMonoid K] [Module ℚ_[p] K]
    (f g : (ι → ℚ_[p]) →ₗ[ℚ_[p]] K)
    (h : ∀ x : ι → ℤ_[p], f (fun i => x i) = g (fun i => x i)) (x) :
    f x = g x := by
  exact LinearMap.congr_fun ((IsBaseChange.pi _ (fun _ : ι =>
    IsBaseChange.linearMap ℤ_[p] ℚ_[p])).algHom_ext f g h) x

/-- Extending a comparison square. -/
lemma extendIso_square (F : X →ₗ[ℤ_[p]] Y) (d : Matrix κ ι ℤ)
    (h : ∀ x, e'.hom (d.castInt ℤ_[p] *ᵥ x) = F (e.hom x)) (x : ι → ℚ_[p]) :
    (extendIso B e').hom (d.castInt ℚ_[p] *ᵥ x) =
      F.baseChange ℚ_[p] ((extendIso A e).hom x) := by
  refine ext_vec ((extendIso B e').hom.hom.comp (Matrix.toLin' (d.castInt ℚ_[p])))
      ((F.baseChange ℚ_[p]).comp (extendIso A e).hom.hom) ?_ x
  intro v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin'_apply,
      coe_mulVec d v, extendIso_hom, extendIso_hom, LinearMap.baseChange_tmul, h]

lemma extendIso_hom_square (F : X ⟶ Y) (d : Matrix κ ι ℤ)
    (hd : A.IsEquivariant B (d.castInt ℤ_[p]))
    (h : ∀ x, e'.hom (d.castInt ℤ_[p] *ᵥ x) = F (e.hom x)) :
    hd.Vhom ≫ (extendIso B e').hom = (extendIso A e).hom ≫ F.baseChange ℚ_[p] := by
  apply CRep.hom_ext
  intro x
  rw [CRep.hom_comp, CRep.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      MatRep.IsEquivariant.Vhom, MatRep.IsEquivariant.hom_apply,
      CRep.Hom.baseChange_hom, map_castInt]
  exact extendIso_square _ _ _ _ _ _ h x

omit [Module.Finite ℤ_[p] X] [IsModuleTopology ℤ_[p] X]
  [Module.Finite ℤ_[p] Y] [IsModuleTopology ℤ_[p] Y]

lemma equivariant_of_square (F : X ⟶ Y) (d : Matrix κ ι ℤ_[p])
    (h : ∀ x, e'.hom (d *ᵥ x) = F (e.hom x)) :
    A.IsEquivariant B d := by
  have hi : Function.Injective e'.hom.hom :=
    Function.LeftInverse.injective (g := e'.inv.hom)
      (fun x => LinearMap.congr_fun (congrArg CRep.Hom.hom e'.hom_inv_id) x)
  intro g
  apply ext_of_mulVec_single
  intro x
  apply hi
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← B.toCRep_ρ_apply,
      e'.hom.comm, h, h, ← A.toCRep_ρ_apply, e.hom.comm, F.comm]

end OneMotive

namespace GS

open OneMotive

variable (Y : GS ℚ) [Y.IsSemiAV] {Z : GS ℚ} [Z.IsSemiAV] (p : Nat.Primes)

/-- Comparison of continuous integral representations. -/
def tpCofIso : (Y.cof.matRep p).toCRep ≅ Y.TpRep p :=
  CRep.isoOfRepEquiv (.ofLinearEquiv (Y.tateCofEquiv p) (Y.tateCofEquiv_act p))

lemma tpCofIso_hom :
    (Y.tpCofIso p).hom.hom = (Y.tateCofEquiv p).toLinearMap := rfl

lemma tpCofIso_apply (x : Y.cofShape → ℤ_[p]) :
    (Y.tpCofIso p).hom x = Y.tateCofEquiv p x := rfl

/-- Comparison of continuous rational representations. -/
def vpCofIso : (Y.cof.matRep p).V ≅ Y.VpRep p :=
  extendIso _ (Y.tpCofIso p)

lemma vpCofIso_apply (x : Y.cofShape → ℤ_[p]) :
    (Y.vpCofIso p).hom (fun i => x i) =
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] Y.tateCofEquiv p x :=
  extendIso_hom _ (Y.tpCofIso p) x

namespace NatHom

variable {Y}

lemma tpCofIso_cof (u : Y ⟶ Z) :
    (u.cof.isEquivariant.matRep p).hom ≫ (Z.tpCofIso p).hom =
      (Y.tpCofIso p).hom ≫ u.onTpRep p :=
  CRep.hom_ext (u.tateCofEquiv_cof p)

lemma vpCofIso_cof (u : Y ⟶ Z) :
    (u.cof.isEquivariant.matRep p).Vhom ≫ (Z.vpCofIso p).hom =
      (Y.vpCofIso p).hom ≫ u.onVpRep p :=
  extendIso_hom_square _ _ (Y.tpCofIso p) (Z.tpCofIso p) (u.onTpRep p) _ _
    (u.tateCofEquiv_cof p)

lemma vpCofIso_cof_apply (u : Y ⟶ Z) (x : Y.cofShape → ℚ_[p]) :
    (Z.vpCofIso p).hom (u.cof.matrix.castInt ℚ_[p] *ᵥ x) =
      u.onVp p ((Y.vpCofIso p).hom x) :=
  extendIso_square _ _ (Y.tpCofIso p) (Z.tpCofIso p) (u.onTp p) _ (u.tateCofEquiv_cof p) x

end NatHom

/-! ## Change of field -/

variable {L : Type} [Field L] [CharZero L]
variable (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure L)

/-- Comparison after prolongation. -/
def tpCofIsoOver :
    ((Y.cof.matRep p).res (GalAbs.restrict i)).toCRep ≅
      (Y.bc (algebraMap ℚ L)).TpRep p :=
  (CRep.resFunctor (GalAbs.restrict i)).mapIso (Y.tpCofIso p) ≪≫ Y.resTpRep p i

lemma tpCofIsoOver_apply (x : Y.cofShape → ℤ_[p]) :
    (Y.tpCofIsoOver p i).hom x = Y.resTp p i (Y.tateCofEquiv p x) := rfl

def vpCofIsoOver :
    ((Y.cof.matRep p).res (GalAbs.restrict i)).V ≅
      (Y.bc (algebraMap ℚ L)).VpRep p :=
  extendIso _ (Y.tpCofIsoOver p i)

lemma vpCofIsoOver_coe (x : Y.cofShape → ℤ_[p]) :
    (Y.vpCofIsoOver p i).hom (fun j => x j) =
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (Y.tpCofIsoOver p i).hom x :=
  extendIso_hom _ (Y.tpCofIsoOver p i) x

lemma vpCofIsoOver_apply (x : Y.cofShape → ℚ_[p]) :
    (Y.vpCofIsoOver p i).hom x = Y.resVp p i ((Y.vpCofIso p).hom x) := by
  refine ext_vec (Y.vpCofIsoOver p i).hom.hom
    ((Y.resVp p i).toLinearEquiv.toLinearMap.comp (Y.vpCofIso p).hom.hom) ?_ x
  intro v
  change (Y.vpCofIsoOver p i).hom (fun j => v j) =
    Y.resVp p i ((Y.vpCofIso p).hom (fun j => v j))
  rw [vpCofIsoOver_coe, vpCofIso_apply, resVp_tmul, tpCofIsoOver_apply]

namespace NatHom

variable {Y} (u : Y.HomOver Z (AlgebraicClosure ℚ)) (u' : Y.HomOver Z L)
variable (h : u.mapOver i = u'.extendOver (AlgebraicClosure L))
include h

lemma tpCofIsoOver_geo (x : Y.cofShape → ℤ_[p]) :
    (Z.tpCofIsoOver p i).hom (u.geoMat.castInt ℤ_[p] *ᵥ x) =
      u'.onTp p ((Y.tpCofIsoOver p i).hom x) := by
  rw [tpCofIsoOver_apply, tpCofIsoOver_apply, tateCofEquiv_geoMat]
  refine Tate.ext fun k => ?_
  rw [resTp_apply, Tate.map_apply, ← u.mapOver_naturality]
  erw [h]
  rfl

lemma vpCofIsoOver_geo (x : Y.cofShape → ℚ_[p]) :
    (Z.vpCofIsoOver p i).hom (u.geoMat.castInt ℚ_[p] *ᵥ x) =
      u'.onVp p ((Y.vpCofIsoOver p i).hom x) :=
  extendIso_square _ _ (Y.tpCofIsoOver p i) (Z.tpCofIsoOver p i)
    (u'.onTp p) _ (u.tpCofIsoOver_geo p i u' h) x

lemma geoMat_equivariant :
    ((Y.cof.matRep p).res (GalAbs.restrict i)).IsEquivariant
      ((Z.cof.matRep p).res (GalAbs.restrict i)) (u.geoMat.castInt ℤ_[p]) :=
  equivariant_of_square _ _ (Y.tpCofIsoOver p i) (Z.tpCofIsoOver p i)
    (u'.onTpRep p) _ (u.tpCofIsoOver_geo p i u' h)

lemma tpCofIsoOver_sq :
    (u.geoMat_equivariant p i u' h).hom ≫ (Z.tpCofIsoOver p i).hom =
      (Y.tpCofIsoOver p i).hom ≫ u'.onTpRep p :=
  CRep.hom_ext (u.tpCofIsoOver_geo p i u' h)

lemma vpCofIsoOver_sq :
    (u.geoMat_equivariant p i u' h).Vhom ≫ (Z.vpCofIsoOver p i).hom =
      (Y.vpCofIsoOver p i).hom ≫ u'.onVpRep p :=
  extendIso_hom_square _ _ (Y.tpCofIsoOver p i) (Z.tpCofIsoOver p i)
    (u'.onTpRep p) _ _ (u.tpCofIsoOver_geo p i u' h)

end NatHom

/-- Comparison at a finite place, for the indicated coefficient prime. -/
def tpCofIsoAt (ℓ : Nat.Primes) :
    (Y.cof.atPrime p ℓ).toCRep ≅
      (Y.bc (algebraMap ℚ ℚ_[p])).TpRep ℓ :=
  Y.tpCofIsoOver ℓ (L := ℚ_[p]) (ratPlace p).prolong

def vpCofIsoAt (ℓ : Nat.Primes) :
    (Y.cof.atPrime p ℓ).V ≅
      (Y.bc (algebraMap ℚ ℚ_[p])).VpRep ℓ :=
  Y.vpCofIsoOver ℓ (L := ℚ_[p]) (ratPlace p).prolong

end GS

namespace OneMotive

/-! ## Kummer cocycles -/

variable {Y : GS ℚ} [Y.IsSemiAV] {a : Shape} (M : OneMotive Y a) (p : Nat.Primes)

lemma diff_isKummer_int (v : M.shape → ℤ) :
    Y.IsKummer p (M.points (M.proj v))
      (fun σ => Y.tateCofEquiv p (M.diff p (fun j => v j) σ)) :=
  ⟨fun k => M.endpoint ((p : ℕ)^k) v,
    by simp only [pow_zero, endpoint_one],
    fun k => M.step_endpoint p k v,
    fun σ k => M.diff_eval p v σ k⟩

lemma diff_isKummer (x : M.shape → ℤ_[p]) (w : a → ℤ)
    (hw : M.proj x = fun j => (w j : ℤ_[p])) :
    Y.IsKummer p (M.points w) (fun σ => Y.tateCofEquiv p (M.diff p x σ)) := by
  let v := M.lift w
  let y : M.shape → ℤ_[p] := fun j => v j
  have hy : M.proj y = fun j => (w j : ℤ_[p]) := rfl
  obtain ⟨t, ht⟩ := (M.exact_incl_proj (x - y)).mp (by rw [map_sub, hw, hy, sub_self])
  have h : x = M.incl t + y := (eq_sub_iff_add_eq.mp ht).symm
  have k₁ := GS.isKummer_coboundary (Y.tateCofEquiv p t)
  have k₂ : Y.IsKummer p (M.points w) (fun σ => Y.tateCofEquiv p (M.diff p y σ)) :=
    M.diff_isKummer_int p v
  have k := k₁.add k₂
  rw [zero_add] at k
  convert k using 1
  funext σ
  rw [h, diff_add, diff_incl, map_add, map_sub, GS.tateCofEquiv_act]
  rfl

lemma diff_single_isKummer (i : a) :
    Y.IsKummer p (M.point i)
      (fun σ => Y.tateCofEquiv p (M.diff p (Pi.single (M.right i) 1) σ)) := by
  let w : a → ℤ := Pi.single i 1
  have hw : M.points w = M.point i := by simp [w]
  rw [← hw]
  apply M.diff_isKummer
  funext j
  simp [w, Pi.single_apply]

end OneMotive

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
