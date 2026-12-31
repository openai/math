module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Motion
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.FiberMotion
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Coordinate.CoordinateBasic
import Mathlib.LinearAlgebra.Dimension.Free

/-! Package the determinant orbit. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

variable {n : ℕ} {E : Type} [NeZero n]
variable (d : Lists n E) {θ : Equiv.Perm E}
variable (O : Coordinate n E) {s : D n E ℂ} {roots : E → Fin n → ℂˣ}

section
variable (θ) (s)

/-- Transport orbit across linear equivalence. -/
private lemma presentation {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] motionOrbit d θ O s) :
    ∃ (F : V →ₗ[ℂ] Vec (initialWord d) (O.Fiber θ s))
      (m : (d.High → ℤ) → Module.End ℂ V) (z : V),
      Function.Injective F ∧ F z = creator d _ ∧
      (∀ k v, F (m k v) = motion d θ (O.point θ s) k * F v) ∧
      Submodule.span ℂ (Set.range fun k => m k z) = ⊤ := by
  let R := O.Fiber θ s
  let U := motionOrbit d θ O s
  let M := motion d θ (O.point θ s)
  have gen (k) : M k * creator d R ∈ U := Submodule.subset_span ⟨k, rfl⟩
  have cz : creator d R ∈ U := by simpa [M, motion_zero] using gen 0
  let T (k) : Vec (initialWord d) R →ₗ[ℂ] Vec (initialWord d) R := {
    toFun x := M k * x
    map_add' _ _ := Matrix.mul_add ..
    map_smul' _ _ := Matrix.mul_smul ..
  }
  have stable (k) : U ≤ U.comap (T k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    change M k * (M l * creator d R) ∈ U
    simpa only [M, motion_add, Matrix.mul_assoc] using gen (k + l)
  let F := U.subtype.comp e.toLinearMap
  let m (k) : Module.End ℂ V :=
    e.symm.toLinearMap ∘ₗ (T k).restrict (fun _ h => stable k h) ∘ₗ e.toLinearMap
  let z := e.symm ⟨_, cz⟩
  have lift (u : U) : F (e.symm u) = u.val :=
    congrArg Subtype.val (e.apply_symm_apply u)
  have hz : F z = creator d R := lift _
  have hm (k v) : F (m k v) = M k * F v := lift _
  have inj : Function.Injective F := U.subtype_injective.comp e.injective
  refine ⟨F, m, z, inj, hz, hm, ?_⟩
  let W := Submodule.span ℂ (Set.range fun k => m k z)
  have h : U ≤ W.map F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨m k z, Submodule.subset_span ⟨k, rfl⟩, by rw [hm, hz]⟩
  refine top_unique fun v _ => ?_
  obtain ⟨w, hw, hwv⟩ := h (e v).property
  rwa [← inj hwv]

end

private lemma getRow (hs : Diagonal θ s roots) :
    ∃ L : Vec (initialWord d) (O.Fiber θ s) →ₗ[ℂ] ℂ,
      ∀ k, L (motion d θ (O.point θ s) k * creator d (O.Fiber θ s)) = d.average roots k := by
  let R := O.Fiber θ s
  let C : Vec (initialWord d) R →ₗ[ℂ] R := {
    toFun v := ((creator d R)ᵀ * v) Idxs.empty Idxs.empty
    map_add' _ _ := by rw [Matrix.mul_add]; rfl
    map_smul' _ _ := by rw [Matrix.mul_smul]; rfl
  }
  refine ⟨(mass d : ℂ)⁻¹ • ((O.value θ s).toLinearMap.comp C), fun k => ?_⟩
  change (mass d : ℂ)⁻¹ * O.value θ s
    (((creator d R)ᵀ * (motion d θ (O.point θ s) k * creator d R)) _ _) = _
  rw [fiber_contract, AlgHom.commutes, Algebra.algebraMap_self_apply,
    diagonal_average d hs, inv_mul_cancel_left₀]
  exact_mod_cast (mass_pos d).ne'

private lemma makeOrbit (hs : Diagonal θ s roots)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (e : V ≃ₗ[ℂ] motionOrbit d θ O s) :
    ∃ (o : DetOrbit d roots) (F : o.V →ₗ[ℂ] Vec (initialWord d) (O.Fiber θ s)),
      F o.z = creator d _ ∧
      ∀ k v, F (o.move k v) = motion d θ (O.point θ s) k * F v := by
  obtain ⟨F, m, z, inj, hz, hm, hsp⟩ := presentation d θ O s e
  obtain ⟨L, hL⟩ := getRow d O hs
  have m0 : m 0 = 1 := by
    ext v
    apply inj
    rw [hm, motion_zero, Matrix.one_mul]
    rfl
  have ma (k l) : m (k + l) = m k * m l := by
    ext v
    apply inj
    rw [Module.End.mul_apply, hm, hm, hm, motion_add, Matrix.mul_assoc]
  have comm (k l) : m k (m l z) = m l (m k z) := by
    rw [← Module.End.mul_apply, ← ma, add_comm, ma, Module.End.mul_apply]
  refine ⟨{
    V := V
    z := z
    move := m
    row := L.comp F
    move_zero := m0
    move_add := ma
    span := hsp
    trace := ?_
    move_whole := ?_
    row_move := fun k => by rw [LinearMap.comp_apply, hm, hz, hL]
  }, F, hz, hm⟩
  · intro b a
    let u (i) : d.High → ℤ := Pi.single (d.pos (b, i)) a
    let r := ∑ j, (d.root roots b j : ℂ) ^ a
    have init : (∑ i, m (u i) z) = r • z := by
      apply inj
      simp only [map_sum, hm, hz, map_smul, u]
      rw [← Matrix.sum_mul, motion_trace, fiber_trace O hs, algebraMap_smul]
      rfl
    apply LinearMap.ext_on_range hsp
    intro k
    rw [LinearMap.sum_apply]
    change ∑ i, m (u i) (m k z) = r • m k z
    simp only [comm _ k]
    rw [← map_sum, init, map_smul]
  · intro k
    let u := fun i => k (d.highLetter i).factor
    have init : m u z = z := by
      apply inj
      rw [hm, hz, motion_whole]
    apply LinearMap.ext_on_range hsp
    intro l
    change m u (m l z) = m l z
    rw [comm, init]

/-- Orbit with its realization in tensors. -/
public lemma orbitModel (hs : Diagonal θ s roots) :
    ∃ (o : DetOrbit d roots) (F : o.V →ₗ[ℂ] Vec (initialWord d) (O.Fiber θ s)),
      F o.z = creator d _ ∧
      (∀ k v, F (o.move k v) = motion d θ (O.point θ s) k * F v) ∧
      ∀ v, (creator d (O.Fiber θ s))ᵀ * F v = ((mass d : ℂ) * o.row v) • 1 := by
  let := finite_motionOrbit d θ O s
  obtain ⟨o, F, hz, hm⟩ := makeOrbit d O hs (Module.finBasis ℂ _).equivFun.symm
  refine ⟨o, F, hz, hm, fun v => ?_⟩
  have hv : v ∈ Submodule.span ℂ (Set.range fun k => o.move k o.z) := by rw [o.span]; trivial
  induction hv using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h h' => simp [Matrix.mul_add, h, h', mul_add, add_smul]
  | smul c _ _ h =>
    rw [map_smul, Matrix.mul_smul, h, map_smul, smul_eq_mul, mul_left_comm, mul_smul c]
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [hm, hz, o.row_move]
    ext i j
    rw [fiber_contract, diagonal_average d hs, Matrix.smul_apply, Matrix.one_apply,
      ite_eq_left ((Idxs.eq_empty i).trans (Idxs.eq_empty j).symm), Algebra.smul_def, mul_one]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
