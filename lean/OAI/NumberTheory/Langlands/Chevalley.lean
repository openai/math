module

public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
import OAI.NumberTheory.Langlands.Balance.Stability
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.Sample
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.SetTheory.Cardinal.Subfield

/-!
## Chevalley's theorem

The tensor product of two semisimple finite-dimensional representations is
semisimple (in characteristic zero).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Balance

open _root_.Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

open FRep
open scoped Kronecker

variable {G : Type*} [Group G] {m n k : Type}
  [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k]

private def kron : GLm m × GLm n →* GLm (m × n) :=
  MonoidHom.toHomUnits {
    toFun x := x.1.val ⊗ₖ x.2.val
    map_one' := one_kronecker_one
    map_mul' := fun x y => mul_kronecker_mul x.1.val y.1.val x.2.val y.2.val }

private theorem kron_star (x : GLm m × GLm n) :
    kron (star x) = star (kron x) :=
  Units.ext (conjTranspose_kronecker x.1.val x.2.val).symm

private theorem tensor {X Y : FRep ℂ G} (hx : X.Semisimple) (hy : Y.Semisimple) :
    (X.tensor Y).Semisimple := by
  let a := Module.finBasis ℂ X
  let b := Module.finBasis ℂ Y
  let f := (X.toMatrix a).toHomUnits
  let h := (Y.toMatrix b).toHomUnits
  have gf : Good f := good ((X.iso_ofMatrix a).semisimple.mp hx)
  have gh : Good h := good ((Y.iso_ofMatrix b).semisimple.mp hy)
  have T := (Good.map₂ kron kron_star gf gh).semisimple
  apply ((X.tensor Y).iso_ofMatrix (a.tensorProduct b)).semisimple.mpr
  have e : (X.tensor Y).toMatrix (a.tensorProduct b) =
      (Units.coeHom _).comp (kron.comp (f.prod h)) :=
    MonoidHom.ext (fun g => TensorProduct.toMatrix_map a b a b (X.ρ g) (Y.ρ g))
  rw [e]
  exact T

end OAI.NumberTheory.Langlands.Balance

end

namespace OAI.NumberTheory.Langlands.FRep

variable {G : Type*} [Group G] {k : Type} [Field k]

open Cardinal

private theorem embed [CharZero k] [Countable k] : Nonempty (k →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  obtain ⟨j⟩ : #s ≤ #t := by
    have uc : ℵ₀ < #ℂ := lt_of_lt_of_le (show ℵ₀ < #ℝ from aleph0_lt_mk)
      ⟨⟨Complex.ofReal, Complex.ofReal_injective⟩⟩
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
      ht mk_le_aleph0 uc]
    exact mk_le_aleph0.trans uc.le
  have hw := ht.1.comp j j.injective
  let A := Algebra.adjoin ℚ (Set.range (Subtype.val (p := (· ∈ s))))
  let e := hs.1.aevalEquiv.symm.trans hw.aevalEquiv
  let : Algebra A ℂ := (Subalgebra.val _ |>.comp e.toAlgHom).toRingHom.toAlgebra
  have : Module.IsTorsionFree A ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (Subtype.val_injective.comp e.injective)
  have : Algebra.IsAlgebraic A k := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : k →ₐ[A] ℂ).toRingHom⟩

variable {X Y : FRep k G}

private theorem small_field [CharZero k] [Countable k]
    (hx : X.Semisimple) (hy : Y.Semisimple) : (X.tensor Y).Semisimple := by
  obtain ⟨σ⟩ := embed (k := k)
  apply Semisimple.of_map (σ := σ)
  apply (map_tensor_iso ..).semisimple.mpr
  exact Balance.tensor (hx.map σ) (hy.map σ)

private theorem small_group [CharZero k] [Countable G]
    (hx : X.Semisimple) (hy : Y.Semisimple) : (X.tensor Y).Semisimple := by
  let entry (X : FRep k G) (p : G × Fin X.dim × Fin X.dim) : k :=
    X.toMatrix (Module.finBasis k X) p.1 p.2.1 p.2.2
  let s := Set.range (entry X) ∪ Set.range (entry Y)
  let L := Subfield.closure s
  have : Countable s :=
    ((Set.countable_range _).union (Set.countable_range _)).to_subtype
  have : Countable L := mk_le_aleph0_iff.mp <|
    (Subfield.cardinalMk_closure_le_max s).trans (max_le mk_le_aleph0 le_rfl)
  obtain ⟨U, e⟩ := X.exists_map_iso_of_toMatrix (Module.finBasis k X) L.subtype
    (fun g i j => ⟨⟨_, Subfield.subset_closure (Or.inl ⟨(g, i, j), rfl⟩)⟩, rfl⟩)
  obtain ⟨V, d⟩ := Y.exists_map_iso_of_toMatrix (Module.finBasis k Y) L.subtype
    (fun g i j => ⟨⟨_, Subfield.subset_closure (Or.inr ⟨(g, i, j), rfl⟩)⟩, rfl⟩)
  have hs := small_field (e.semisimple.mpr hx).of_map (d.semisimple.mpr hy).of_map
  apply (e.tensor d).semisimple.mp
  exact (map_tensor_iso ..).semisimple.mp (hs.map L.subtype)

private theorem reflect {H : Type*} [Group H] (f : H →* G) {l}
    (h : Sample k X.ρ l) (r : ∀ g ∈ l, g ∈ Set.range f) :
    (X.comp f).Semisimple ↔ X.Semisimple := by
  apply X.semisimple_comp_iff_of_sub
  intro S
  refine ⟨⟨S.toSubmodule, ?_⟩, rfl⟩
  let U : Submodule k X := S.toSubmodule
  intro g x hx
  refine h (fun a => a x ∈ U) ?_ U.zero_mem
    (fun _ _ hx hy => U.add_mem hx hy) (fun c _ hx => U.smul_mem c hx) g
  intro t ht
  obtain ⟨y, rfl⟩ := r t ht
  exact S.apply_mem_toSubmodule y hx

variable [CharZero k]

/-- Chevalley tensor theorem. -/
public theorem Semisimple.tensor (hx : X.Semisimple) (hy : Y.Semisimple) :
    (X.tensor Y).Semisimple := by
  obtain ⟨l, hl⟩ := exists_sample k X.ρ
  obtain ⟨r, hr⟩ := exists_sample k Y.ρ
  obtain ⟨t, ht⟩ := exists_sample k (X.tensor Y).ρ
  let L := l ++ r ++ t
  let f := FreeGroup.lift L.get
  have : Countable (FreeGroup (Fin L.length)) := FreeGroup.toWord_injective.countable
  have e : ∀ g ∈ L, g ∈ Set.range f := by
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    exact ⟨FreeGroup.of i, by simp [f]⟩
  apply (reflect f ht (fun g hg => e g (by simp [L, hg]))).mp
  rw [comp_tensor]
  exact small_group
    ((reflect f hl (fun g hg => e g (by simp [L, hg]))).mpr hx)
    ((reflect f hr (fun g hg => e g (by simp [L, hg]))).mpr hy)

public theorem Semisimple.tensorGenerated (h : X.Semisimple) (hv : X.TensorGenerated Y) :
    Y.Semisimple := by
  induction hv with
  | self => exact h
  | one => exact semisimple_one
  | prod _ _ h₁ h₂ => exact h₁.prod h₂
  | tensor _ _ h₁ h₂ => exact h₁.tensor h₂
  | dual _ ih => exact ih.dual
  | sub _ he ih => exact he.semisimple ih

end OAI.NumberTheory.Langlands.FRep
