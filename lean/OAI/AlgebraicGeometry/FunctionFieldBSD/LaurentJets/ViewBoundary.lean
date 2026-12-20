module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.View

/-!
# Boundary on Laurent vectors

Represent a Laurent vector modulo vertical by a numerator.
Send this to its residue. Compatibility for different pole levels
and the local description of verticals make this well-defined.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}



open Scheme ModSh Jet Matrix Filter

variable [ExpansionLaw] {I : Type} [Fintype I] [DecidableEq I]
      {E : (P.D n).TB I} (he : E.Neutral)

include he

private lemma eventual_rep (z) :
    ∃ b, ∀ᶠ j in atTop, ∃ v, P.view E j v - z ∈ vertical ∧ P.residue he.vb j v = b := by
  obtain ⟨j,v,hv⟩ := P.exists_view he z
  refine ⟨P.residue he.vb j v, eventually_atTop.2 ⟨j, ?_⟩⟩
  rintro t h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' h
  exact ⟨_, by rw [view_raise]; exact hv, P.residue_raise he.vb j i v⟩

private def bd (z : I → Jet k (Mark d) n) : E.sheaf.H 1 := (eventual_rep P he z).choose

private lemma same {j} {v w} (hv : P.view E j v - P.view E j w ∈ vertical) :
    P.residue he.vb j v = P.residue he.vb j w := by
  rw [← sub_eq_zero, ← map_sub]
  obtain ⟨u,hu⟩ := P.divisible_of_vertical he (show P.view E j (v-w) ∈ vertical by rwa [map_sub])
  rw [← hu]
  exact (P.poleMap_thin he.vb j).res_rawMap u

private lemma reps (z) :
    ∀ᶠ j in atTop, ∃ v, P.view E j v - z ∈ vertical ∧ P.residue he.vb j v = bd P he z :=
  (eventual_rep P he z).choose_spec

private lemma bd_eq {z j v} (hv : P.view E j v - z ∈ vertical) :
    bd P he z = P.residue he.vb j v := by
  obtain ⟨t,⟨w,hw,e⟩,h⟩ := ((reps P he z).and (eventually_ge_atTop j)).exists
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [← e, ← P.residue_raise he.vb j i v]
  apply same P he
  rw [P.view_raise]
  simpa using vertical.sub_mem hw hv

private def bdLinear :
    letI := E.sheaf.scalar (P.baseD n).spSections
    (I → Jet k (Mark d) n) →ₗ[k] E.sheaf.H 1 :=
  letI := E.sheaf.scalar (P.baseD n).spSections
  { toFun := bd P he
    map_add' x y := by
      obtain ⟨j,⟨v,hv,e⟩,w,hw,e'⟩ := ((reps P he x).and (reps P he y)).exists
      rw [← e, ← e', ← map_add]
      apply bd_eq P he
      rw [map_add,add_sub_add_comm]
      exact vertical.add_mem hv hw
    map_smul' a x := by
      obtain ⟨j,v,hv,e⟩ := (reps P he x).exists
      rw [← e]
      refine Eq.trans (bd_eq P he ?_)
        ((P.poleMap_thin he.vb j).res_smul (P.baseD n).spSections a v)
      rw [P.view_scalar, ← smul_sub]
      exact vertical.smul_mem a hv
  }

omit he in
/-- Linear extension of the residue maps (used for neutral E). -/
@[no_expose] def viewBoundary (E : (P.D n).TB I) :
    letI := E.sheaf.scalar (P.baseD n).spSections
    (I → Jet k (Mark d) n) →ₗ[k] E.sheaf.H 1 := by
  classical
  letI := E.sheaf.scalar (P.baseD n).spSections
  exact if he : E.Neutral then bdLinear P he else 0

lemma viewBoundary_eq {z j v} (hv : P.view E j v - z ∈ vertical) :
    P.viewBoundary E z = P.residue he.vb j v := by
  rw [viewBoundary, dite_eq_left he]
  exact bd_eq P he hv

lemma viewBoundary_ker :
    letI := E.sheaf.scalar (P.baseD n).spSections
    LinearMap.ker (P.viewBoundary E) = P.mer E ⊔ vertical := by
  let := E.sheaf.scalar (P.baseD n).spSections
  apply Submodule.ext; intro z
  rw [LinearMap.mem_ker, Submodule.mem_sup]
  constructor
  · intro hz
    obtain ⟨j,v,hv⟩ := P.exists_view he z
    rw [viewBoundary_eq P he hv] at hz
    obtain ⟨t,ht,w,e⟩ := ((P.poleMap_thin he.vb j).res_zero v).mp hz
    have e : P.denom n j • w = v - t := e
    have h := P.view_vertical E j w
    rw [e,map_sub] at h
    exact ⟨_, P.mer_of_global he ht, z - P.view E j t,
      by simpa using vertical.sub_mem h hv, add_sub_cancel ..⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨j,t,ht,rfl⟩ := (P.eventually_global_of_mer he hx).exists
    rw [viewBoundary_eq P he (j := j) (v := t) (by simpa)]
    exact ((P.poleMap_thin he.vb j).res_zero _).mpr ⟨_,ht,0,by rw [map_zero,sub_self]⟩

lemma viewBoundary_hom {J : Type} [Fintype J] [DecidableEq J] {F : (P.D n).TB J}
    (hf : F.Neutral) {A} (g : E.Hom F A) (z) :
    g.sheaf.H 1 (P.viewBoundary E z) = P.viewBoundary F ((A.map (P.expn n)) *ᵥ z) := by
  obtain ⟨j,v,hv⟩ := P.exists_view he z
  rw [viewBoundary_eq P he hv, P.residue_hom he.vb hf.vb]
  symm
  apply viewBoundary_eq P hf
  rw [P.view_hom he hf g, ← mulVec_sub]
  exact mem_vertical.mpr fun i ↦
    Bound.sum fun r _ ↦ (mem_vertical.mp hv r).mul_left (P.vert_expn _)

lemma viewBoundary_tilt {q m : ℕ} [NeZero q] (T : P.Tilt q)
    (o : T.Over) (h : m ≤ q*n) (z) :
    (E.pullSheafMap (T.onD h)).H 1 (P.viewBoundary E z) =
      P.viewBoundary (E.pull (T.onD h)) (fun i ↦ inflate q h (z i)) := by
  obtain ⟨j,v,hv⟩ := P.exists_view he z
  rw [viewBoundary_eq P he hv, P.residue_tilt he.vb (he.pull _).vb T h]
  symm
  apply viewBoundary_eq P (he.pull _)
  rw [P.view_tilt he T o, mem_vertical]
  intro i
  rw [Pi.sub_apply,Function.comp_apply,← map_sub]
  exact (mem_vertical.mp hv i).inflate0 _ _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
