module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Geo.LawMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.ProjectionImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Equations

/-!
# Bihomogeneous laws
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter


namespace Seed
namespace Geo

open MvPolynomial

variable {X : Surface}


lemma bihom {P : Rect X} {d : ℕ} (h : P.IsHomogeneous d) :
    ∃ q : MvPolynomial X.I (MvPolynomial X.I X.K),
      q.IsHomogeneous d ∧ (∀ m, (q.coeff m).IsHomogeneous d) ∧
      ∀ v w, eval₂ (ev w) v q = ev (pair X v w) P := by
  classical
  induction h using IsWeightedHomogeneous.induction_on with
  | zero =>
    exact ⟨0,isHomogeneous_zero ..,fun _ => isHomogeneous_zero .., by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨q,h,c,e⟩ := h
    obtain ⟨q',h',c',e'⟩ := h'
    exact ⟨q+q',h.add h',fun m => (c m).add (c' m),
      fun _ _ => by rw [eval₂_add,map_add,e,e']⟩
  | monomial m r hm =>
    have he : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hm
    refine ⟨monomial (m.mapDomain Prod.fst) (monomial (m.mapDomain Prod.snd) r),
      isHomogeneous_monomial _ ((Finsupp.degree_mapDomain ..).trans he),fun k => ?_, ?_⟩
    · rw [coeff_monomial]
      split
      · exact isHomogeneous_monomial _ ((Finsupp.degree_mapDomain ..).trans he)
      · exact isHomogeneous_zero ..
    · intro v w
      rw [eval₂_monomial]
      change eval₂ (algebraMap X.K Qbar) w (monomial _ _) * _ =
        eval₂ _ _ (monomial _ _)
      rw [eval₂_monomial,eval₂_monomial,Finsupp.prod_mapDomain_index,Finsupp.prod_mapDomain_index]
      · simp only [pair,mul_pow,Finsupp.prod_mul]
        ring
      all_goals simp [pow_add]

lemma coeffs_finite {R ι : Type} [CommRing R] (p : MvPolynomial ι R) :
    (Set.range p.coeff).Finite := by
  refine ((p.support.finite_toSet.image p.coeff).insert 0).subset ?_
  rintro _ ⟨m,rfl⟩
  exact (em _).imp_right fun h => ⟨m,mem_support_iff.mpr h,rfl⟩

end Geo

open Geo MvPolynomial

lemma laws_impl (X : Surface) : Nonempty (Laws X) := by
  obtain ⟨d,n,P,hd,h,r⟩ := rows X
  choose Q hQ c e using fun j i => bihom (h j i)
  obtain ⟨a,ha,sm⟩ := clear_scale _ (Set.finite_iUnion fun j =>
    Set.finite_iUnion fun i => coeffs_finite (Q j i))
  let poly := fun j w i => (a : Qbar) • map (ev w) (Q j i)
  have law {x v y w} (hx : X.Coords x v) (hy : X.Coords y w) :
      Lines X (x+y) (fun j i => (poly j w i).eval v) := by
    simp only [poly,smul_eq_C_mul,map_mul,eval_C,eval_map,e]
    exact (r hx hy).smul ha
  refine ⟨⟨d,d,hd,hd,n,poly,?_,?_,?_,?_⟩⟩
  · intro j w i
    exact (homogeneousSubmodule _ _ d).smul_mem (a : Qbar) ((hQ j i).map _)
  · intro j i m
    exact ⟨_,scale_hom a (c j i m),scale_based _ _,
      sm _ (Set.mem_iUnion₂.mpr ⟨j,i,m,rfl⟩),
      fun _ => by rw [scale_eval]; unfold poly; rw [coeff_smul,coeff_map]; rfl⟩

  · exact fun hx hy j => (em _).imp_right ((law hx hy).ok j)
  · intro _ _ _ _ hx hy
    obtain ⟨j,hj⟩ := (law hx hy).ne
    exact ⟨j,(law hx hy).ok j hj⟩

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
