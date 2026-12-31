module

public import OAI.NumberTheory.Langlands.AG.BComplex.Cone
public import OAI.NumberTheory.Langlands.AG.BComplex.BaseChange
public import OAI.NumberTheory.Langlands.AG.BComplex.Resolve
public import Mathlib.RingTheory.LocalRing.Module

/-!
# Derived Nakayama in bounded perfect complexes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace BComplex
open IsLocalRing Function
open scoped TensorProduct

variable {R S : Type} [CommRing R] [CommRing S]
variable {P : BComplex R} {Q : BComplex S} {σ : R →+* S}


lemma IsZero.outgoing (h : P.IsZero) (f : Map σ P Q) : f ≈ₕ 0 :=
  (Rel.post h f).trans (rel_ext fun _ => map_zero f.m)

lemma Map.IsCart.target_zero {f : Map σ P Q} (hf : f.IsCart) (h : P.IsZero) :
    Q.IsZero :=
  hf.ext ((h.outgoing _).trans (h.outgoing _).symm)

lemma IsPerf.zero_of_acyclic (hp : P.IsPerf) (h : P.Acyclic) : P.IsZero :=
  null hp.projective h _

lemma IsPerf.zero_of_residue [IsLocalRing R] {Y : BComplex (ResidueField R)}
    {f : Map (residue R) P Y} (hp : P.IsPerf) (hf : f.IsCart) (hy : Y.IsZero) :
    P.IsZero := by
  obtain ⟨Z,i,hi⟩ := exists_bc P (algebraMap R (ResidueField R))
  obtain ⟨g,e⟩ := hf.liftR i
  have r : i ≈ₕ 0 := e.symm.trans ((hy.outgoing g).pre f)
  obtain ⟨s,-,hs⟩ := r
  have := hp.projective
  have := hp.finite
  have sur := TensorProduct.mk_surjective R P.M (ResidueField R) residue_surjective
  have m (x : P.M) : hi.fromTensor ((1 : ResidueField R) ⊗ₜ[R] x) = i.m x := by
    rw [hi.fromTensor_tmul,one_smul]
  have iz : Surjective i.m := by
    intro y
    obtain ⟨z,rfl⟩ := hi.fromTensor.surjective y
    obtain ⟨x,rfl⟩ := sur z
    exact ⟨x,(m x).symm⟩
  let : Module R Z.M := Module.compHom _ (residue R)
  let p : P.M →ₗ[R] Z.M := ⟨⟨i.m, map_add _⟩, fun _ _ => map_smulₛₗ i.m _ _⟩
  let q : P.M →ₗ[R] Z.M := ⟨⟨s, map_add _⟩, fun _ _ => map_smulₛₗ s _ _⟩
  obtain ⟨t,ht⟩ := Module.projective_lifting_property p q iz
  have w (x) : i.m (t x) = s x := LinearMap.congr_fun ht x
  let F := P.d.comp t + t.comp P.d
  have comm (x) : P.d (F x) = F (P.d x) := by simp [F]
  have surj : Surjective F := by
    rw [← LinearMap.range_eq_top, ← map_tensorProduct_mk_eq_top,eq_top_iff]
    rintro z -
    obtain ⟨x,rfl⟩ := sur z
    refine ⟨_,⟨x,rfl⟩,hi.fromTensor.injective ((m _).trans (Eq.trans ?_ (m _).symm))⟩
    change i.m (P.d (t x) + t (P.d x)) = _
    rw [map_add, ← i.d_m, w, w, ← hs]
    exact sub_zero _
  have inj := OrzechProperty.injective_of_surjective_endomorphism F surj
  apply hp.zero_of_acyclic
  apply acyclic_of_exact
  intro x
  constructor
  · obtain ⟨x,rfl⟩ := surj x
    intro hx
    have z : P.d x = 0 := inj (by rw [← comm,hx,map_zero])
    exact ⟨t x, by simp [F,z]⟩
  · rintro ⟨y,rfl⟩
    exact P.d_d y

end BComplex
end OAI.NumberTheory.Langlands.AG
