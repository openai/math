module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ASSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Vtil
import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.MixedTate.AV.FieldDescent

/-!
# Étale kernel points detected in UVE

Each p-torsion point lifts to a vector (multiply a UVE lift by p).
Independence mod p implies independence over the algebraic closure
since these vectors satisfy Artin-Schreier.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {K k : Type} [Field K] [Field k]

open Polynomial in
private lemma count {M V D : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup V] [Module K V]
    (e : D → M) (he : Function.Injective e)
    (σ : K →+* K) (hs : ∀ a, (σ a)^p = a)
    (i : M →ₗ[K] V) (hi : Function.Injective i)
    (F : M →ₛₗ[σ] V) (h : ∀ x, F (e x) = i (e x)) :
    Nat.card D ≤ p ^ Module.finrank K M := by
  classical
  obtain ⟨b,s,sp,ind⟩ := exists_linearIndependent K (Set.range e)
  have := ind.finite
  let _ := Fintype.ofFinite b
  have hb (y : b) : F y.val = i y.val := by
    obtain ⟨x,hx⟩ := s y.prop
    rw [← hx,h]
  choose c hc using fun (x : D) =>
    (Submodule.mem_span_range_iff_exists_fun K
      (v := fun y : b => y.val) (x := e x)).mp (by
        rw [Subtype.range_val,sp]
        exact Submodule.subset_span ⟨x,rfl⟩)
  have hfix x y : c x y ^ p = c x y := by
    have h0 : σ (c x y) - c x y = 0 :=
      Fintype.linearIndependent_iff.mp ind (fun y => σ (c x y) - c x y) (by
        apply hi
        simp only [sub_smul,Finset.sum_sub_distrib,hc,map_sub,map_sum,map_smul,← hb,
          ← F.map_smulₛₗ,map_zero]
        rw [← map_sum,hc,h,sub_self]) y
    rw [← sub_eq_zero.mp h0, hs, sub_eq_zero.mp h0]
  let P : K[X] := X ^ p - X
  have hp : p.Prime := Fact.out
  have deg : P.natDegree = p := by
    rw [show P = _ from rfl,natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa using hp.one_lt
  let r := P.roots.toFinset
  have hn : P ≠ 0 := ne_zero_of_natDegree_gt (deg.symm ▸ hp.pos)
  let u : D → b → r := fun x y => ⟨c x y, Multiset.mem_toFinset.mpr
    ((mem_roots hn).mpr (by simp [IsRoot,P,hfix]))⟩
  have inj : Function.Injective u := fun x y eq => he (by
    rw [← hc, ← hc, show c x = c y from congrArg (fun v i => (v i).val) eq])
  have := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fun] at this
  apply this.trans
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (Nat.pow_le_pow_left ((Multiset.toFinset_card_le _).trans
    (P.card_roots'.trans deg.le)) _).trans
    (Nat.pow_le_pow_right hp.pos ind.fintype_card_le_finrank)

private lemma ker_aux {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (f : (I → k) →ₗ[k] J → k) :
    Module.finrank k (LinearMap.ker f) =
      Fintype.card I - (LinearMap.toMatrix' f).rank := by
  have w : (LinearMap.toMatrix' f).rank = Module.finrank k (LinearMap.range f) :=
    congrArg (fun g => Module.finrank k (LinearMap.range g)) (Matrix.toLin'_toMatrix' f)
  rw [w]
  have := f.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at this
  omega

variable {A B : AGp (Sp k)} (U : A.UVE) (V : B.UVE)

private lemma ker_const (σ : k →+* K) (f : A.HomOver (.id k) B (.id k)) :
    Module.finrank k (LinearMap.ker (U.onVecOver V f (.id k))) =
      Module.finrank K (LinearMap.ker (U.onVecOver V f σ)) := by
  rw [ker_aux,ker_aux, ← Matrix.rank_map _ σ]
  congr 2
  ext i j
  simp only [Matrix.map_apply,LinearMap.toMatrix'_apply]
  have := congrFun (U.onVecOver_nat V f σ (RingHom.comp_id _) (Pi.single j 1)) i
  rw [show (fun b => σ ((Pi.single j 1 : Fin U.n → k) b)) = Pi.single j 1 by
    funext; simp [Pi.single_apply]] at this
  exact this.symm


public lemma vec_bound [CharP K p] [PerfectRing K p] [Crystal.AS]
    (s : k →+* K) (f : A.HomOver (.id k) B (.id k))
    (kill : ∀ x : (f.pt s).ker, p • x = 0) :
    Nat.card (f.pt s).ker ≤
      p ^ Module.finrank k (LinearMap.ker (U.onVecOver V f (.id k))) := by
  rw [ker_const U V s]
  let D := (f.pt s).ker
  let t := s.comp (.id k)
  let M := LinearMap.ker (U.onVecOver V f s)
  have z {I : Type} (v : I → K) : p • v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero,zero_smul]
  choose lift hl using fun x : D => U.surj (Sp.pt t) x.val
  have ex (x : D) : ∃ y : M, U.i (Sp.pt t) y.val = p • lift x := by
    obtain ⟨v,hv⟩ := (U.exact _ (p • lift x)).mp (by
      rw [map_nsmul,hl]; exact congrArg Subtype.val (kill x))
    refine ⟨⟨v,?_⟩,hv⟩
    obtain ⟨w,hw⟩ := (V.exact _ ((U.mapOver V f).pt s (lift x))).mp (by
      rw [U.p_mapOver,hl]; exact x.property)
    rw [LinearMap.mem_ker]
    apply V.inj (Sp.pt (s.comp (.id k)))
    rw [← U.mapOver_i,hv,map_nsmul,← hw, ← map_nsmul,z]
  choose e he using ex
  have h := CharP.cast_eq_zero K p
  have inj : Function.Injective e := by
    intro x y neq
    have q : p • lift x = p • lift y := by rw [← he, ← he, neq]
    rw [← U.vtil_fr p h rfl, ← U.vtil_fr p h rfl, hl,hl] at q
    have r := Crystal.AS.vtil_injective U p h _ q
    unfold mapPt at r
    exact Subtype.ext (A.map_field_injective _ _ r)
  let σ := (frobeniusEquiv K p).symm.toRingHom
  let S : (Fin U.n → K) →ₛₗ[σ] Fin U.n → K := {
    toFun := fun x i => σ (x i)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp
  }
  let L := U.onVecOver U (.fr A p h (s := t) rfl) (.id K)
  refine count e inj σ ((frobeniusEquiv K p).apply_symm_apply)
    M.subtype M.subtype_injective (S.comp (L.comp M.subtype)) ?_
  intro x
  have aux := U.pc_i p h (s := t) rfl (e x).val
  rw [he,map_nsmul,z] at aux
  change S (L (e x).val) = (e x).val
  rw [← sub_eq_zero.mp aux.symm]
  ext i
  change σ (fro p h _) = _
  rw [fro_apply]
  exact (frobeniusEquiv K p).symm_apply_apply _

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
