module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Normal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AmpleBiext
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelJoin

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open CategoryTheory Common P2
open GS Var LineBundle

private lemma dup_iso {K : Type} [Field K] (A : AV K)
    (P : Biext A.toGS A.toGS) (m : ℕ) :
    let y := (2 : ℕ) • gen A.toGS
    let L := (P.diagonal (𝟙 _)) ^ m
    Nonempty ((L.pull y.mor).Iso (L ^ 4)) := by
  intro y L

  rw [← cl_eq, cl_pow]
  change (((P.diagonal (𝟙 _)).pull y.mor) ^ m).cl = (4 : ℕ) • ((P.diagonal (𝟙 _)) ^ m).cl
  rw [cl_pow, cl_pow]
  let x := gen A.toGS
  change m • pairCls ((2:ℕ) • x) ((2:ℕ) • x) P.line.cl =
    (4:ℕ) • m • pairCls x x P.line.cl
  rw [HPrimitive.nsmul_pull P.biPrimitive.left,
    ← pairCls_swap x ((2:ℕ) • x),
    HPrimitive.nsmul_pull P.biPrimitive.right, pairCls_swap,
    ← mul_smul, ← mul_smul, ← mul_smul]
  rw [show m * 2 * 2 = 4 * m by ring]

lemma surface_reduce_impl (P : ∀ (K : Level), AV K → Prop)
    (h : ∀ X : Surface, P X.K X.A) (K : Level) (A : AV K)
    (hp : 0 < A.dim) (hs : AbsSimple A) : P K A := by
  obtain ⟨Q,hQ⟩ := A.exists_biext_ample
  have : AlgebraicGeometry.IsIntegral A.scheme.left :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_isLocallyNoetherian A.scheme.hom
  obtain ⟨m,n,s,_,hn⟩ := hQ.exists_normal
  obtain ⟨i,_⟩ := Generated.field hn.separates.generated
    (show A.space.pts K from (0 : A.pts K))
  obtain ⟨e⟩ := dup_iso A Q m
  obtain ⟨p,hp₁,hp₂⟩ := hn.exists_tuple _ (d := 4) (by norm_num) e
  exact h ⟨K,A,hp,hs,Q,m,n,Fin.pos i,s,hn.separates.generated,hn.separates.closed,
    p,hp₁, fun {_} _ _ f {_} {_} hv => hp₂ f _ _ hv⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
