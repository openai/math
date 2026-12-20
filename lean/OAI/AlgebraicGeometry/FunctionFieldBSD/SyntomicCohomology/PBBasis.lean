module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PB
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Fro
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
import OAI.RingTheory.Frobenius.Reindex

/-!
# p-bases and module bases

For a ring map, express finite free bases as bijectivity of
the expansion map. These are stable by base change; conversely
transport of a basis gives a pushout.
A p-basis yields such a basis for the Frobenius.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn

open CategoryTheory Function Module

universe u
variable {R S A B : Type u} {ι : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Fintype ι]

def RingBasis (r : R →+* A) (b : ι → A) : Prop :=
  Bijective (fun c : ι → R => ∑ i, r (c i) * b i)

namespace RingBasis

lemma iff_basis [Algebra R A] (b : ι → A) :
    RingBasis (algebraMap R A) b ↔ ∃ e : Basis ι R A, ⇑e = b := by
  classical
  simp only [RingBasis, ← Algebra.smul_def]
  constructor
  · intro h
    have hb : Bijective (Fintype.linearCombination R b) := by
      simpa only [← Fintype.linearCombination_apply] using h
    refine ⟨Basis.ofEquivFun (LinearEquiv.ofBijective _ hb).symm, ?_⟩
    rw [Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    ext i
    change Fintype.linearCombination R b _ = _
    simp
  · rintro ⟨e,rfl⟩
    simp only [← Basis.equivFun_symm_apply]
    exact e.equivFun.symm.bijective

lemma faithfullyFlat [Nonempty ι] {r : R →+* A} {b : ι → A} (h : RingBasis r b) :
    r.FaithfullyFlat := by
  let := r.toAlgebra
  obtain ⟨e,-⟩ := (iff_basis (R := R) b).mp h
  exact FaithfullyFlat.of_linearEquiv R _ e.repr

open CommRingCat OAI.NumberTheory.Transcendence

lemma pushout_iff {r : R →+* A} {s : S →+* B} {f : R →+* S} {g : A →+* B}
    (comm : s.comp f = g.comp r) {b : ι → A} (h : RingBasis r b) :
    IsPushout (ofHom f) (ofHom r) (ofHom s) (ofHom g) ↔ RingBasis s (g ∘ b) := by
  let := r.toAlgebra
  let := s.toAlgebra
  let := f.toAlgebra
  let := g.toAlgebra
  let := (s.comp f).toAlgebra
  have : IsScalarTower R S B := .of_algebraMap_eq' rfl
  have : IsScalarTower R A B := .of_algebraMap_eq' comm
  obtain ⟨e,rfl⟩ := (iff_basis (R := R) b).mp h
  refine isPushout_iff_isPushout.trans (Iff.trans ?_ (iff_basis (R := S) _).symm)
  constructor
  · rintro ⟨h⟩
    exact ⟨h.isBC.basis e, funext (h.isBC.basis_apply e)⟩
  · rintro ⟨c,hc⟩
    refine ⟨IsBC.isBaseChange ?_⟩
    let φ : A →ₛₗ[f] B :=
      { g with
        map_smul' := fun a x => by
          change g (r a * x) = s (f a) * g x
          rw [map_mul, ← RingHom.comp_apply s f, comm, RingHom.comp_apply]
      }
    exact IsBC.of_basis e c φ (fun i => (congrFun hc i).symm)

end RingBasis

namespace PB

open OAI.RingTheory.Frobenius OAI.NumberTheory.Transcendence

noncomputable def sum (p : ℕ) (t : R) (c : Fin p → R) : R := ∑ i, c i ^ p * t ^ i.val

variable {p : ℕ} {t : R}

lemma of_sum (u : IsUnit t) (char : (p : R) = 0) (bij : Bijective (sum p t)) :
    PB p t := by
  refine ⟨u, char, ?_⟩
  let e := (Equiv.funUnique Unit (Fin p)).arrowCongr (Equiv.refl R)
  have : pSum p (fun _ : Unit => t) = sum p t ∘ e := funext (pSum_of_unique _)
  rw [IsPBasis, this]
  exact bij.comp e.bijective

lemma sum_map (f : R →+* S) (c : Fin p → R) :
    f (sum p t c) = sum p (f t) (f ∘ c) := by simp [sum]

variable [Fact p.Prime] (h : PB p t)

lemma coeff_sum (c : Fin p → R) : h.coeff (sum p t c) = c := by
  rw [sum, ← h.coeff_symm, AddEquiv.apply_symm_apply]

lemma sum_coeff (x : R) : sum p t (h.coeff x) = x := h.expand x

include h in
lemma bijective : Bijective (sum p t) :=
  ⟨LeftInverse.injective (g := h.coeff) h.coeff_sum,
    RightInverse.surjective (g := h.coeff) h.sum_coeff⟩

lemma ringBasis : RingBasis (fro p h.char) (fun i : Fin p => t ^ i.val) := by
  simp only [RingBasis, fro_apply]
  exact h.bijective

lemma faithfullyFlat : (fro p h.char).FaithfullyFlat := h.ringBasis.faithfullyFlat

end PB
end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
