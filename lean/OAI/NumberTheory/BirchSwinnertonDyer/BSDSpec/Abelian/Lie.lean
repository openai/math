module

public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim

/-!
# Lie bases

Converting specification Lie bases (via a universal property)
to usual bases of Lie algebras.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD.Common Module

namespace Lie

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

section
variable (G : GS R)

variable [Algebra R S]

lemma extend (a : S) (x : G.Lie) :
    G.spec.extend (algebraMap R S) a x.val = (a • G.lieExtend S x).val := by
  rw [GS.Lie.smul_val]
  change G.map _ _ x.val = G.map _ _ (G.map _ _ x.val)
  rw [G.map_map]
  rfl

lemma lincomb (b : Fin d → G.Lie) (v : Fin d → S) :
    G.spec.lincomb (fun i => (b i).val) (algebraMap R S) v =
      (∑ i, v i • G.lieExtend S (b i)).val := by
  unfold Points.lincomb
  simp_rw [extend G]
  exact (map_sum (GS.Lie.valHom (G.bc (algebraMap R S)))
    (fun i => v i • G.lieExtend S (b i)) _).symm

lemma lincomb_id (b : Fin d → G.Lie) (v : Fin d → R) :
    G.spec.lincomb (fun i => (b i).val) (.id R) v = (∑ i, v i • b i).val := by
  refine (lincomb G b v).trans ?_
  have t (x : G.Lie) : G.lieExtend R x = x := G.lieMap_id (f := .id R) x
  simp_rw [t]

def ofBasis (b : Basis (Fin d) R G.Lie) : G.spec.LieBasis d where
  b i := (b i).val
  tangent i := (b i).reduce_eq_zero
  coords x hx := by
    let y : G.Lie := ⟨x, hx⟩
    change ∃! _, _ = y.val
    simp_rw [lincomb_id, (GS.Lie.val_injective G).eq_iff, ← Basis.equivFun_symm_apply]
    exact (Function.bijective_iff_existsUnique _).mp b.equivFun.symm.bijective y

variable (b : G.spec.LieBasis d)

def vec (i : Fin d) : G.Lie := ⟨b.b i, b.tangent i⟩

lemma bijective : Function.Bijective (Fintype.linearCombination R (vec G b)) := by
  rw [Function.bijective_iff_existsUnique]
  intro y
  have h := b.coords y.val y.reduce_eq_zero
  change ∃! v, G.spec.lincomb (fun i => (vec G b i).val) (.id R) v = y.val at h
  simp_rw [lincomb_id, (GS.Lie.val_injective G).eq_iff] at h
  exact h

def basis : Basis (Fin d) R G.Lie :=
  (Pi.basisFun R (Fin d)).map (LinearEquiv.ofBijective _ (bijective G b))

lemma basis_apply (i) : basis G b i = vec G b i := by
  simp [basis]

lemma basis_ofBasis (w : Basis (Fin d) R G.Lie) :
    basis G (ofBasis G w) = w := by
  ext i
  rw [basis_apply]
  rfl

variable [G.IsSmooth]

/-- Chart after base change. -/
def chart : G.LieOver S ≃ₗ[S] (Fin d → S) :=
  ((G.isBaseChange_lieExtend S).basis (basis G b)).equivFun

lemma lincomb_eq (v : Fin d → S) :
    G.spec.lincomb b.b (algebraMap R S) v = ((chart G b).symm v).val := by
  unfold chart
  rw [Basis.equivFun_symm_apply]
  simp_rw [IsBaseChange.basis_apply, basis_apply]
  exact lincomb G (vec G b) v

lemma chart_lieExtend (x : G.Lie) (i : Fin d) :
    chart G b (G.lieExtend S x) i = algebraMap R S ((basis G b).repr x i) := by
  unfold chart
  rw [Basis.equivFun_apply]
  exact IsBaseChange.basis_repr_comp_apply _ _ _ _

end

end Lie

lemma lieBasis_iff {K : Type} [Field K] (A : AV K) (d : ℕ) :
    Nonempty (A.spec.LieBasis d) ↔ A.dim = d := by
  rw [← GS.finrank_lie]
  constructor
  · rintro ⟨b⟩
    rw [finrank_eq_card_basis (Lie.basis A.toGS b), Fintype.card_fin]
  · intro h
    exact ⟨Lie.ofBasis A.toGS (finBasisOfFinrankEq _ _ h)⟩
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
