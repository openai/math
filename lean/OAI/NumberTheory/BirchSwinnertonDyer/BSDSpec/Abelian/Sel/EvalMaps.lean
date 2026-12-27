module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Evaluation isomorphisms: standalone-spec bridges
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel

open BSD BSD.Common CategoryTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (C : Completions K) (C' : Completions L)

private lemma unique_ev {A : Points K} {B : Points L} {D : AddSubgroup A.geom}
    {D' : AddSubgroup B.geom} {i : K →+* L} {f : A.bc i ⟶ B}
    (e : Sel A C D ≃+ Sel B C' D') (he : Maps i f e) :
    ∃! e : Sel A C D ≃+ Sel B C' D', Maps i f e :=
  ⟨e,he,fun _ h => DFunLike.coe_injective (Maps.unique h he)⟩

variable [Algebra K L]

section

variable (G : GS L) [G.FiniteType]

lemma eval_slice_gs (D : Slice) :
    ∃! e : (G.res K).SelSpec D C ≃+ G.SelSpec D C',
      Maps (algebraMap K L) (G.resEval K).spec e := by
  let := Places.canonical K
  let := Places.canonical L
  refine unique_ev C C' (((G.res K).specSel D C).trans
    ((G.selEval K D).trans (G.specSel D C').symm)) ?_
  exact ((G.res K).maps_slice_iff D _ _ _).mpr fun x =>
    (G.specSel D C').apply_symm_apply (G.selEval K D ((G.res K).specSel D C x))

lemma eval_sha_gs :
    ∃! e : Sel (G.res K).spec C ⊤ ≃+ Sel G.spec C' ⊤,
      Maps (algebraMap K L) (G.resEval K).spec e := by
  let := Places.canonical K
  let := Places.canonical L
  refine unique_ev C C' ((toSha (G.res K) C).trans
    ((G.resSha K).trans (toSha G C').symm)) ?_
  exact (maps_sha_iff _ _ _).mpr fun x =>
    ((toSha G C').apply_symm_apply _).trans (G.resSha_apply_bc ..)

end

variable (A : Points L) (h : A.IsAV) (he : A.HasEv K)

include h

lemma eval_slice (D : Slice) :
    ∃! e : Sel (A.res K) C (D.cut (A.res K).geom) ≃+ Sel A C' (D.cut A.geom),
      Maps (algebraMap K L) (A.resEv K he) e :=
  eval_slice_gs C C' h.av.toGS D

lemma eval_sha :
    ∃! e : Sel (A.res K) C ⊤ ≃+ Sel A C' ⊤,
      Maps (algebraMap K L) (A.resEv K he) e :=
  eval_sha_gs C C' h.av.toGS

lemma eval_ntors (n : ℕ) :
    ∃! e : Sel (A.res K) C ((A.res K).ntors n) ≃+ Sel A C' (A.ntors n),
      Maps (algebraMap K L) (A.resEv K he) e :=
  eval_slice C C' A h he (.lev n)

lemma eval_primary (p : Nat.Primes) :
    ∃! e : Sel (A.res K) C ((A.res K).primary p) ≃+ Sel A C' (A.primary p),
      Maps (algebraMap K L) (A.resEv K he) e :=
  eval_slice C C' A h he (.pri p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel
