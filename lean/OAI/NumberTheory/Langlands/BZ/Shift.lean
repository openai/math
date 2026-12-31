module

import OAI.NumberTheory.Langlands.StdCharacterLocal

public import OAI.NumberTheory.Langlands.BZ.HopfTheory
public import OAI.RepresentationTheory.Langlands.Mirabolic.API
import OAI.NumberTheory.Langlands.BZ.LayerPay
import OAI.NumberTheory.Langlands.BZ.Cuts
import OAI.NumberTheory.Langlands.GLPairs
import OAI.NumberTheory.Langlands.TwistBasic
import OAI.NumberTheory.Langlands.SmRep.DualLength

/-!
# A pair of cuts shifted by |det| in any nongeneric irreducible
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open RepresentationTheory.Langlands

open MGL
open scoped TensorProduct

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {a b n : ℕ} [HopfTheory K]

set_option backward.isDefEq.respectTransparency.types false in
private lemma extract {π : SmRep (MGL a K × MGL b K)}
    (l : π.FiniteLength) {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : π →ₗ[ℂ] V) (hb : B ≠ 0) :
    ∃ (σ : SmRep (MGL a K)) (y : Irr K) (C : σ →ₗ[ℂ] V),
      σ.Irred ∧ y.rank = b ∧ (Irr.ofRep σ, y) ∈ pairs π ∧ C ≠ 0 ∧
      ∀ u, ∃ v, C u = B v ∧ ∀ g, C (σ.ρ g u) = B (π.ρ (g,1) v) := by
  obtain ⟨ν,D,i,s,ne,t⟩ := LayerPay.orbit_factor l B hb
  obtain ⟨e⟩ := (isIso_pairOf i).symm
  obtain ⟨x,w,nz⟩ : ∃ (x : (pairOf ν).1.rep) (w : (pairOf ν).2.rep), D (e (x ⊗ₜ w)) ≠ 0 := by
    by_contra! z
    have h : D.comp e.toLinearMap = 0 := by
      change (D.comp e.toLinearMap : (pairOf ν).1.rep.V ⊗[ℂ] (pairOf ν).2.rep.V →ₗ[ℂ] V)
        = 0
      ext x w
      exact z x w
    refine ne (LinearMap.ext fun v => ?_)
    obtain ⟨v,rfl⟩ := e.surjective v
    exact DFunLike.congr_fun h v
  refine ⟨(pairOf ν).1.rep,(pairOf ν).2,
    (TensorProduct.curry (D.comp e.toLinearMap)).flip w,
    (pairOf ν).1.irred,rfl,?_,(fun z => nz (DFunLike.congr_fun z x)),fun u => ?_⟩
  · erw [Irr.ofRep_rep]
    exact (pairOf_mem_pairs i l).mpr s
  obtain ⟨v,p⟩ := t (e (u ⊗ₜ w))
  refine ⟨v,?_,fun g => ?_⟩
  · specialize p 1
    rw [π.ρ_one,ν.ρ_one] at p
    exact p
  rw [← p, ← e.comm]
  erw [SmRep.outer_ρ_tmul _ _ (g,1) u w]
  erw [(pairOf ν).2.rep.ρ_one w]
  rfl

private lemma minus_one {σ τ : SmRep (MGL a K)}
    (i : σ.Irred) (j : τ.Irred)
    (B : σ →ₗ[ℂ] τ →ₗ[ℂ] ℂ) (hb : B ≠ 0)
    (t : ∀ g x y, B (σ.ρ g x) (τ.ρ g y) = Mirabolic.nu (-1) g * B x y) :
    (Irr.ofRep σ).nu 1 = (Irr.ofRep τ).dual := by
  let σ' := σ.detTwist (.normPow K 1)
  let f := SmRep.Hom.ofPairing σ' τ B (by
    intro g x y
    change B ((LocalChar.normPow K 1 (det g) : ℂ) • σ.ρ g x) _ = _
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,t]
    simp [Mirabolic.nu]
    rw [← mul_assoc]
    exact (congrArg (· * B x y) (LocalChar.normPow K 1 (det g)).mul_inv).trans (one_mul _))
  rw [Irr.nu,Irr.twist_ofRep i,Irr.dual_ofRep j]
  refine Irr.ofRep_congr ((i.detTwist _).isIso (j.dual (BasicTheory.admissible j))
    (f := f) ?_)
  intro z
  refine hb (LinearMap.ext fun x => ?_)
  change τ.eval (f x) = 0
  simp [z]

variable [Mirabolic.Theory]

lemma Irr.shift_pair_aux (x : Irr K) (hp : 0 < x.rank) (ng : ¬ x.Generic)
    {ψ : AddCharacter K} (hne : ψ ≠ 1) :
    ∃ u v w : Irr K, 0 < u.rank ∧ 0 < v.rank ∧ 0 < w.rank ∧
      (u,v) ∈ x.cuts ∧ (w,u.nu 1) ∈ x.cuts := by
  obtain ⟨e⟩ := x.rep_dual
  let P := e.toHom.pairing.flip
  have nz : P ≠ 0 := by
    have := x.dual.irred.nontrivial
    obtain ⟨y,hy⟩ := exists_ne (0:x.dual.rep)
    intro z
    refine hy (e.injective (x.rep.dual_ext fun v => ?_))
    change P v y = P v 0
    simp [z]
  have mir := Mirabolic.Theory.pairing hp x.rep x.dual.rep hne 0 P nz (by
    intro g _ v y
    rw [show Mirabolic.nu 0 g = 1 by simp [Mirabolic.nu], one_mul]
    exact e.toHom.pairing_invariant ..)
  obtain ⟨a,b,h,ha,hb,B,hn,t⟩ := mir.resolve_left (fun q => ng ⟨_,hne,q.1⟩)
  obtain ⟨σ,v,C,i,hv,c1,n1,t1⟩ :=
    extract (finiteLength_jacquet _ _ h x.irred.finiteLength) B hn
  obtain ⟨τ,w,D,j,hw,c2,n2,t2⟩ :=
    extract (finiteLength_jacquet _ _ h x.dual.irred.finiteLength) C.flip
      (fun z => n1 (congrArg LinearMap.flip z))
  have he : (ofRep σ).nu 1 = (ofRep τ).dual := by
    apply minus_one i j D.flip (fun z => n2 (congrArg LinearMap.flip z))
    intro g x y
    obtain ⟨_,h1,p⟩ := t1 x
    obtain ⟨_,h2,q⟩ := t2 y
    rw [LinearMap.flip_apply,LinearMap.flip_apply,q,h2,LinearMap.flip_apply,LinearMap.flip_apply,
      p,h1,t,zero_sub]
  have cut : (ofRep τ,w) ∈ x.dual.cuts :=
    mem_cutsRep.mpr ⟨⟨_,_,h⟩,c2⟩
  refine ⟨ofRep σ,v,w.dual,ha,hv.symm ▸ hb,show 0 < w.rank from hw.symm ▸ hb,
    mem_cutsRep.mpr ⟨⟨_,_,h⟩,c1⟩,?_⟩
  rw [he]
  have z : (w.dual,(ofRep τ).dual) ∈ x.dual.dual.cuts := by
    rw [HopfTheory.cuts_dual]
    exact Multiset.mem_map.mpr ⟨_,cut,rfl⟩
  rwa [Irr.dual_dual] at z

lemma Irr.shift_pair (x : Irr K) (hp : 0 < x.rank) (ng : ¬ x.Generic) :
    ∃ u v w : Irr K, 0 < u.rank ∧ 0 < v.rank ∧ 0 < w.rank ∧
      (u,v) ∈ x.cuts ∧ (w,u.nu 1) ∈ x.cuts :=
  x.shift_pair_aux hp ng (stdCharacter_ne_one K)

end OAI.NumberTheory.Langlands.BZ
