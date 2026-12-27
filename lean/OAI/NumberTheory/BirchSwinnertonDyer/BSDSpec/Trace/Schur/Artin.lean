module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Schur
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.MixedAt

/-!
Local API for Artin twists alone.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open Abelian

open BSD BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma localRoots_frob (v : FPlace K) (U : Rho (Galois K)) :
    LocalRoots (standard K) v (U.pull v.decomp.subtype) (frobPoly true U.ρ v).roots := by
  refine ⟨⟨v.arithFrob⁻¹, v.decomp.inv_mem v.arithFrob_mem_decomp⟩, _,
    frobOp true U.ρ v, rfl, ?_, fun _ => rfl, by rw [frobPoly_eq]⟩
  intro x
  exact (mem_inertiaSpace ..).trans ⟨fun h i hi => h i hi,
    fun h i hi => h ⟨i,v.inertia_le_decomp hi⟩ hi⟩

lemma frob_roots_subset (v : FPlace K) (U : Rho (Galois K)) :
    (frobPoly true U.ρ v).roots ⊆ U.roots v.arithFrob⁻¹ := by
  let N := Subgroup.normalizer (v.inertia : Set (Galois K))
  let T : Rho N := .of (inertiaRep U.ρ _)
  let f : T.ρ.IntertwiningMap (U.pull N.subtype).ρ :=
    ⟨(inertiaSpace U.ρ _).subtype, fun _ => rfl⟩
  rw [frobPoly_eq]
  exact roots_subset f Subtype.val_injective (v.frob true)

lemma artin_local (τ : Rho (Galois K)) (ht : τ.Artin) (v : FPlace K) :
    let Λ := (frobPoly true τ.ρ v).roots
    LocalRoots (standard K) v (τ.pull v.decomp.subtype) Λ ∧
    Weights v.q 0 Λ ∧
    Λ.card ≤ τ.dim ∧
    (v.inertia ≤ τ.ρ.ker → Λ = τ.roots v.arithFrob⁻¹) := by
  dsimp only
  refine ⟨localRoots_frob v τ, ?_, ?_, fun h => by rw [frobPoly_unramified _ _ _ h]; rfl⟩
  · intro z hz
    have := ht.finite_quotient
    have p := τ.pureAt (E:=⊤) (fun _ => trivial) v.q v.arithFrob⁻¹
    have h := frob_roots_subset v τ hz
    exact ⟨p.integral z h, 0, le_rfl, p.norm z h⟩
  · exact Polynomial.card_roots' _ |>.trans (frobPoly_natDegree_le ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
