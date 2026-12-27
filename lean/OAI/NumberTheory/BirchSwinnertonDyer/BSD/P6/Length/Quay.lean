module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Endgame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoQuotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kato.Via

/-!
# Realizing lattices by quotients

First we realize a finite Galois-stable subgroup as the kernel of a
quotient by going to the algebraic closure; to return home, use finite
descent, Weil restriction and image.

Same approach as P5 Ratio Rectangle for the real/complex case; we
adapt parts of that proof (including adding multiplication as a
factor before taking image). Also the finite descent step is based
on Common Geo Quotient `FpqcExact.spread`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common _root_.CategoryTheory CategoryTheory

section
variable {k Ω : Type} [Field k] [PerfectField k] [Field Ω]
    [Algebra k Ω] [IsAlgClosure k Ω]

private lemma quotientC [IsAlgClosed Ω] (G : GS Ω) [G.IsAV] (P : AddSubgroup (G.pts Ω))
    (hf : (P : Set (G.pts Ω)).Finite) :
    ∃ (Q : GS Ω) (p : G ⟶ Q), Q.FiniteType ∧ ∀ x, p.onPts Ω x = 0 ↔ x ∈ P := by
  obtain ⟨H,i,_,_,hi⟩ := G.exists_closure_ac P
  let f : G.pts Ω → _ := G.space.support
  have hc : IsClosed (f '' P) := by
    rw [Set.image_eq_iUnion]
    exact hf.isClosed_biUnion (fun x _ => by
      have h : f x ∈ closedPoints _ := by rw [← Sch.range_support]; exact ⟨x,rfl⟩
      exact h)
  rw [hc.closure_eq] at hi
  obtain ⟨Q,p,_,hp⟩ := GS.exists_quotient_ac i
  refine ⟨Q,p,hp.finiteType,fun x => (hp.exact (.id Ω) x).trans ?_⟩

  refine (Sch.range_app_field i.space x).trans ?_
  rw [hi]
  exact Sch.support_injective.mem_set_image

variable (G : GS k) [G.IsAV] (P : AddSubgroup (G.pts Ω))

omit [PerfectField k] in
set_option backward.isDefEq.respectTransparency false in
private lemma spread_kernel (hf : (P : Set (G.pts Ω)).Finite) :
    ∃ F : IntermediateField k Ω, FiniteDimensional k F ∧
      ∃ (Z : GS F) (q : G.bc (algebraMap k F) ⟶ Z),
      Z.FiniteType ∧ ∀ x, q.onPts Ω x = 0 ↔ x ∈ P := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  obtain ⟨Q,p,_,hp⟩ := quotientC (G.bc (algebraMap k Ω)) P hf
  obtain ⟨F,_,A,_,⟨e⟩⟩ := Q.descend_finite k
  obtain ⟨F',_,w,q,hq⟩ := GS.exists_hom_finite
    (X := G.bc (algebraMap k F)) (Y := A) (p ≫ e.inv)
  refine ⟨F',inferInstance,_,q,inferInstance,fun x => ?_⟩

  change (q.bc (algebraMap (↥F') Ω)).app (.id Ω) x = 0 ↔ _
  rw [hq]
  exact (GS.isoPt e.symm (.id Ω)).map_eq_zero_iff.trans (hp x)


variable (hf : (P : Set (G.pts Ω)).Finite)
    (stable : ∀ (σ : Ω ≃ₐ[k] Ω) x, x ∈ P → G.mapPts σ.toAlgHom x ∈ P)
include hf stable

set_option backward.isDefEq.respectTransparency false in
private lemma stable_kernel :
    ∃ (B : GS k) (u : G ⟶ B), B.FiniteType ∧
      ∀ x, u.onPts Ω x = 0 ↔ x ∈ P := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  obtain ⟨F,_,Z,q,_,hq⟩ := spread_kernel G P hf
  have := GS.hasRes_field k Z
  refine ⟨_,GS.resLift q, GS.res_field_finiteType k Z, fun x => ?_⟩
  change (GS.resLift q).app (algebraMap k Ω) x = 0 ↔ _
  constructor
  · intro h
    apply (hq x).mp
    have e := GS.resPt_resLift q (.id Ω) (i := algebraMap F Ω) (by exact rfl) x
    rw [h,map_zero] at e
    exact (congrArg (q.onPts Ω) (G.map_id x).symm).trans e.symm
  · intro h
    apply (Z.resPtPi (RingPushout.embeddings k F Ω)).injective
    rw [map_zero]
    funext i
    rw [GS.resPtPi_apply, Pi.zero_apply]
    let e := AlgEquiv.ofBijective (i.liftNormal Ω) (AlgHom.normal_bijective k Ω Ω _)
    let f := e.toAlgHom.toRingHom
    have ee : f.comp (algebraMap F Ω) = i.toRingHom :=
      RingHom.ext (i.liftNormal_commutes Ω)

    let g := e.symm.toAlgHom.toRingHom
    have gcomm : (algebraMap F Ω).comp (algebraMap k F) =
        g.comp (algebraMap k Ω) := e.symm.toAlgHom.comp_algebraMap.symm
    have eq : f.comp g = .id _ := RingHom.ext e.apply_symm_apply
    refine (Z.resPt_congr eq.symm _).trans ((Z.map_resPt f ee g gcomm _).symm.trans ?_)
    rw [GS.resPt_resLift]
    exact (congrArg _ ((hq _).mpr (stable e.symm x h))).trans (map_zero _)


/-- A finite Galois-stable subgroup killed by n admits a quotient
map with both composites multiplication by n. -/
private lemma stable_quotient (n : ℕ) (kill : ∀ x ∈ P, n • x = 0) :
    ∃ (A : GS k) (q : G ⟶ A) (i : A ⟶ G),
      A.IsAV ∧ q ≫ i = n • 𝟙 G ∧ i ≫ q = n • 𝟙 A ∧
        ∀ x, q.onPts Ω x = 0 ↔ x ∈ P := by
  obtain ⟨B,u,_,hu⟩ := stable_kernel G P hf stable
  obtain ⟨A,q,v,h⟩ := GS.exists_image (GS.prodLift u (n • 𝟙 _))
  have e : q ≫ v ≫ GS.prodSnd _ _ = n • 𝟙 _ := by
    rw [← Category.assoc,h.fac,GS.prodLift_snd]
  refine ⟨A,q,_,h.isAV,e,?_,fun x => ?_⟩
  · have : Epi q := GS.FpqcEpi.epi h.fpqcEpi
    rw [← cancel_epi q, ← Category.assoc,e,Preadditive.nsmul_comp,
      Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]
  · change q.app _ x = _ ↔ _
    rw [← ((GS.mono_iff_app v).mp h.mono _).eq_iff, map_zero, ← GS.comp_app, h.fac]
    change (u.onPts Ω x,n • x) = (0,0) ↔ _
    rw [Prod.mk.injEq, hu, and_iff_left_iff_imp]
    exact kill x

end

/-! ## The lattice -/

open _root_.Matrix Matrix
open Nat (Primes)

variable {p : Primes}

local notation "Z" => ℤ_[p]
variable {k : Type} [Field k] [CharZero k]
local notation "Ω" => AlgebraicClosure k

private lemma realize (G : GS k) [G.IsAV] (T : Submodule Z (G.Tp p))
    (n : ℕ) (lower : ∀ x, p.val ^ n • x ∈ T)
    (stable : ∀ g x, x ∈ T → G.ρT p g x ∈ T) :
    ∃ (A : GS k) (u : G ⟶ A),
      A.IsAV ∧ u.IsIsogeny ∧
      (∀ x ∈ T, ∃ y, u.onTp p x = p.val ^ n • y) ∧
      (∀ y, ∃ x ∈ T, u.onTp p x = p.val ^ n • y) := by
  let P : AddSubgroup (G.pts Ω) := T.toAddSubgroup.map (Tate.eval n)
  have kill (x) (hx : x ∈ P) : p.val ^ n • x = 0 := by
    obtain ⟨y,_,rfl⟩ := hx
    exact y.pow_smul n
  have hn : 0 < p.val ^ n := pow_pos p.prop.pos _
  have : NeZero ((p.val ^ n : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  have hf : (ntors (G.pts Ω) (p.val ^ n) : Set (G.pts Ω)).Finite :=
    Set.finite_coe_iff.mp (G.finite_ntors (algebraMap k Ω) _)
  have stableP : ∀ σ : Ω ≃ₐ[k] Ω, ∀ x ∈ P, G.mapPts σ.toAlgHom x ∈ P := by
    rintro σ _ ⟨x,hx,rfl⟩
    exact ⟨_,stable σ x hx,rfl⟩
  obtain ⟨A,u,v,_,e,e',hu⟩ :=
    stable_quotient G P (hf.subset kill) stableP _ kill

  refine ⟨A,u,inferInstance,⟨_,hn,v,e,e'⟩,fun x hx => ?_,fun y => ?_⟩
  · have h : u.onTp p x n = 0 := (hu _).mpr ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := (Tate.apply_eq_zero_iff _ _).mp h
    exact ⟨y,hy.symm⟩
  · let x := v.onTp p y
    have h : u.onTp p x = p.val ^ n • y := by
      rw [show x = v.onTp p y from rfl, ← LinearMap.comp_apply, ← GS.onTp_comp, e']
      rfl
    obtain ⟨w,hw,ew⟩ := (hu (x n)).mp (by rw [← GS.onTp_apply,h]; exact y.pow_smul n)
    obtain ⟨z,ez⟩ := (Tate.apply_eq_zero_iff (x-w) n).mp
      (sub_eq_zero.mpr ew.symm)
    exact ⟨x,by rw [← sub_add_cancel x w, ← ez]; exact T.add_mem (lower z) hw,h⟩

private lemma realize_lattice (E : EC ℚ) (L : Berth (E.cof.act p)) :
    ∃ (A : EC ℚ) (u : E.toGS ⟶ A.toGS) (k : Z),
      u.IsIsogeny ∧ k ≠ 0 ∧
      (∀ x, ∃ y, u.cof.matrix.castInt Z *ᵥ (L.mat *ᵥ x) = k • y) ∧
      (∀ y, ∃ x, u.cof.matrix.castInt Z *ᵥ (L.mat *ᵥ x) = k • y) := by
  let M := L.mat
  let n := M.det.valuation
  have hdvd : M.det ∣ ((p.val ^ n : ℕ) : Z) := by
    rw [Nat.cast_pow]
    nth_rw 1 [PadicInt.unitCoeff_spec L.det_ne]
    simp [n,M]

  let f := E.tateCofEquiv p
  let T := (f.toLinearMap.comp M.toLin').range
  have lower : ∀ x, p.val ^ n • x ∈ T := by
    obtain ⟨d,ed⟩ := hdvd
    rintro x
    obtain ⟨y,rfl⟩ := f.surjective x
    refine ⟨M.adjugate *ᵥ d • y, ?_⟩
    change f (M *ᵥ _) = _
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,← mul_smul, ← ed,
      Nat.cast_smul_eq_nsmul, map_nsmul]
  have stable : ∀ g x, x ∈ T → E.ρT p g x ∈ T := by
    rintro g _ ⟨x,rfl⟩
    refine ⟨L.action g *ᵥ x,?_⟩
    change E.tateCofEquiv p (L.mat *ᵥ _) = E.ρT p g (E.tateCofEquiv p (L.mat *ᵥ _))
    rw [← E.tateCofEquiv_act,mulVec_mulVec,mulVec_mulVec,L.comm]
  obtain ⟨B,u,_,hu,incl,onto⟩ := realize E.toGS T n lower stable

  let A : EC ℚ := ⟨⟨B,inferInstance⟩,hu.isogenous.dim_eq.symm.trans E.dim_eq_one⟩
  refine ⟨A,u,↑(p.val ^ n : ℕ),hu,Nat.cast_ne_zero.mpr (pow_ne_zero _ p.prop.ne_zero),
    fun x => ?_,fun y => ?_⟩
  · obtain ⟨w,h⟩ := incl _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := (A.tateCofEquiv p).surjective w
    refine ⟨y,(A.tateCofEquiv p).injective ?_⟩
    rw [Nat.cast_smul_eq_nsmul,map_nsmul]
    exact (u.tateCofEquiv_cof _ _).trans h
  · obtain ⟨_,⟨x,rfl⟩,h⟩ := onto (A.tateCofEquiv p y)
    refine ⟨x,(A.tateCofEquiv p).injective ?_⟩
    rw [Nat.cast_smul_eq_nsmul,map_nsmul]
    exact (u.tateCofEquiv_cof _ _).trans h

open Patch Brand
open scoped PowerSeries.WithPiTopology
variable {E : EC ℚ} {S : Finset Primes} {τ : Branch p}
    {y : E.cofShape → ℤ} {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}

/-- Produce an auxiliary certificate at any lattice, using the full screen result
on the corresponding isogenous curve. -/
theorem quay (h : E.Kato S τ y b z)
    (credit : ∀ (A : EC ℚ) {y' b' z'} (h' : A.Kato S τ y' b' z'), Backed h') :
    ∀ L, Ferry h L := by
  intro L
  obtain ⟨A,u,n,hu,hn,inc,out⟩ := realize_lattice E L
  obtain ⟨y',hy⟩ := A.exists_vane (sign_cases τ)
  obtain ⟨k,pair,h'⟩ := h.isogeny u hu hy
  refine ⟨A,u.cof.matrix.castInt Z,n,k,y',hn,fun g => ?_,inc,out,pair,?_⟩
  · exact (u.cof.act _ _).symm
  · have e : (u.cof.matrix.castInt Z).map PowerSeries.C =
        u.cof.matrix.castInt (Λ p) :=
      Matrix.ext fun i j => by simp
    rw [e]
    exact ⟨h',credit A h'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
