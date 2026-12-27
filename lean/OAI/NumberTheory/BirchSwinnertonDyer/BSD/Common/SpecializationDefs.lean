module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

/-!
# Inertia invariants and specialization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Function

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

namespace GS

variable (G : GS F)

/-- Algebraic points fixed by inertia. -/
def inertiaPts : AddSubgroup (G.pts (AlgebraicClosure F)) where
  carrier := {x | ∀ σ ∈ localInertia F, σ • x = x}
  zero_mem' := fun _ _ => smul_zero _
  add_mem' := fun hx hy σ hσ => by rw [smul_add, hx σ hσ, hy σ hσ]
  neg_mem' := fun hx σ hσ => by rw [smul_neg, hx σ hσ]

lemma mem_inertiaPts (x) : x ∈ G.inertiaPts ↔ ∀ σ ∈ localInertia F, σ • x = x := Iff.rfl

def toInertiaPts : G.pts F →+ G.inertiaPts :=
  (G.extend F (AlgebraicClosure F)).codRestrict _
    (fun x σ _ => G.smul_extend σ x)

variable {G} {H : GS F}

def NatHom.onInertiaPts (u : G ⟶ H) : G.inertiaPts →+ H.inertiaPts :=
  ((u.onPts _).comp G.inertiaPts.subtype).codRestrict _
    (fun x σ hσ => (u.onPts_smul σ x).symm.trans <| congrArg _ <| x.prop σ hσ)

lemma smul_mem_inertiaPts (τ : GalAbs F) {x} (hx : x ∈ G.inertiaPts) :
    τ • x ∈ G.inertiaPts := by
  intro σ hσ
  have hn : (localInertia F).Normal := inferInstance
  have h := hx _ (hn.conj_mem' σ hσ τ)
  rw [mul_smul, mul_smul] at h
  exact inv_smul_eq_iff.mp h

instance : DistribMulAction (GalAbs F) G.inertiaPts where
  smul σ x := ⟨σ • x.val, smul_mem_inertiaPts σ x.prop⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ x.val)
  smul_zero σ := Subtype.ext (smul_zero σ)
  smul_add σ x y := Subtype.ext (smul_add σ x.val y.val)

@[simp] lemma inertiaPts_smul_val (σ : GalAbs F) (x : G.inertiaPts) :
    (σ • x).val = σ • x.val := rfl

@[simp] lemma onInertiaPts_val (u : G ⟶ H) (x : G.inertiaPts) :
    (u.onInertiaPts x).val = u.onPts _ x.val := rfl

@[simp] lemma toInertiaPts_val (x : G.pts F) :
    (G.toInertiaPts x).val = G.extend _ _ x := rfl

end GS

/-- A system of specialization maps for abelian varieties over a local field.
The `lift` property says the commutative square given by `[n]` and specialization
is a pullback, for n prime to the residue characteristic. -/
structure Specialization (K : Type) [NontriviallyNormedField K] [LocalFld K] where
  map (A : AV K) : A.inertiaPts →+ A.special.pts (AlgebraicClosure (LocalRes K))
  naturality (A B : AV K) (u : A.toGS ⟶ B.toGS) (x : A.inertiaPts) :
    map B (u.onInertiaPts x) = (A.specialMap B u).onPts _ (map A x)
  compat (A : AV K) (x : A.toGS.pts K) : map A (A.toInertiaPts x) =
    A.special.extend _ _ (A.reducePts x)
  frob [Fintype (LocalRes K)] (A x) : map A (localFrob K • x) =
    FiniteField.frobeniusAlgEquivOfAlgebraic
      (LocalRes K) (AlgebraicClosure (LocalRes K)) • map A x
  surjective (A) : Surjective (map A)
  lift (A) (n : ℕ) (hn : (n : LocalRes K) ≠ 0) (x y) (h : map A x = n • y) :
    ∃! z, n • z = x ∧ map A z = y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
