module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.WindGram
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import OAI.NumberTheory.Langlands.BlochKato.TP.Synthesis
public import OAI.NumberTheory.Langlands.BlochKato.TP.Bright
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.PreludePack

/-! # Marker synthesis for packed complex coefficients -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Matrix Module
open scoped InnerProductSpace

variable {D : Type} [Fintype D] [DecidableEq D]

theorem inner_matrix (M : Matrix D D ℂ) (x y : EuclideanSpace ℂ D) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᴴ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, mulVec,
    dotProduct, sum_inner, inner_sum, conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.inner]
  ring

namespace Pack

private abbrev Space (D S : Type) := PiLp 2 (fun _ : S => EuclideanSpace ℂ D)

variable {S : Type} [Fintype S]

private def action (U : S → Matrix D D ℂ) : Space D S →ₗ[ℝ] Space D S where
  toFun x := WithLp.toLp _ (fun s => (U s).toEuclideanLin (x s))
  map_add' := by intro _ _; ext; simp
  map_smul' := by intro _ _; ext; simp [LinearMap.map_smul_of_tower]

variable {I : Type} [Fintype I] (b : Basis I ℝ (S → ℂ))

private def flat : Space D S ≃ₗ[ℝ] (D × I → ℝ) :=
  WithLp.linearEquiv _ _ _ ≪≫ₗ
  LinearEquiv.piCongrRight (fun _ => WithLp.linearEquiv _ _ _) ≪≫ₗ vec b

omit [Fintype S] in
private theorem flat_action [DecidableEq I] (U : S → Matrix D D ℂ) :
    let j := Basis.ofEquivFun (flat (D := D) b)
    LinearMap.toMatrix j j (action U) = mat b U := by
  intro j
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨x,hx⟩ := j.equivFun.surjective (Pi.single i 1)
  rw [← hx]
  have h : mat b U *ᵥ j.equivFun x = j.equivFun (action U x) := by
    simp only [j, Basis.equivFun_ofEquivFun]
    exact mulVec b U (fun s => (x s).ofLp)
  exact (LinearMap.toMatrix_mulVec_repr j j _ x).trans h.symm

variable {K : Type} [Group K] [TopologicalSpace K] {U : S → K → Matrix D D ℂ}

private theorem unitary (h : ∀ s, Lit (U s)) :
    let ρ g := action (fun s => U s g)
    ρ 1 = LinearMap.id ∧ (∀ g x, ‖ρ g x‖ = ‖x‖) ∧
      ∀ g x y, ⟪ρ g x, y⟫_ℝ = ⟪x, ρ g⁻¹ y⟫_ℝ := by
  intro ρ
  have ha g x y : ⟪ρ g x, y⟫_ℝ = ⟪x, ρ g⁻¹ y⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.inner_apply x]
    refine Finset.sum_congr rfl fun s _ => ?_
    change ⟪(U s g).toEuclideanLin (x s), y s⟫_ℝ =
      ⟪x s, (U s g⁻¹).toEuclideanLin (y s)⟫_ℝ
    rw [inner_matrix, (h s).inv]
  refine ⟨LinearMap.ext (fun x => ?_), fun g x => ?_, ha⟩
  · ext s i
    change (U s 1 *ᵥ (x s).ofLp) i = (x s).ofLp i
    rw [(h s).one, one_mulVec]
  · have he : ρ g⁻¹ (ρ g x) = x := by
      ext s i
      change (U s g⁻¹ *ᵥ U s g *ᵥ (x s).ofLp) i = (x s).ofLp i
      rw [mulVec_mulVec, (h s).inv, (h s).unitary, one_mulVec]
    rw [← Real.sqrt_sq (norm_nonneg (ρ g x)), ← real_inner_self_eq_norm_sq,
      ha, he, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private abbrev SpaceMaps (m : S → ℕ) := (s : S) → (Fin (m s) → ℂ) × (Fin (m s) → ℂ)

variable {H : HilbRep (TimeGroup K)} {m : S → ℕ}

private theorem maps (h : ∀ s, Bright H (U s) (m s)) :
    ∃ F : SpaceMaps m →ₗ[ℝ] Space D S →ₗ[ℝ] H, Function.Injective F ∧
      ∀ a (z : TimeGroup K) x, F a (action (fun s => U s z.2) x) = H.ρ z (F a x) := by
  choose f fi fh using fun s => (h s).multiplicity
  let F : SpaceMaps m →ₗ[ℝ] Space D S →ₗ[ℝ] H :=
    { toFun := fun a =>
        { toFun := fun x => ∑ s, f s (a s) (x s)
          map_add' := by intros; simp [Finset.sum_add_distrib]
          map_smul' := by intros; simp [Finset.smul_sum] }
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.smul_sum] }
  refine ⟨F, (injective_iff_map_eq_zero _).mpr ?_, fun a z x => ?_⟩
  · intro a ha
    funext s
    apply fi
    rw [Pi.zero_apply, map_zero]
    refine LinearMap.ext fun v => ?_
    classical
    have t := LinearMap.congr_fun ha (WithLp.toLp _ (fun j => if j = s then v else 0))
    simpa [F, apply_ite] using t
  · change (∑ s, f s (a s) ((U s z.2).toEuclideanLin (x s))) = H.ρ z (∑ s, f s (a s) (x s))
    simp [fh]

theorem synthesis [DecidableEq I] (hu : H.Unitary) (h : ∀ s, Bright H (U s) (m s)) :
    let A g := mat b (fun s => U s g)
    ∃ (d : Type) (_ : Fintype d) (χ : Chime K d) (C : Choir K d (D × I)),
      χ.Born H A ∧ (0 < C.rank → χ.Spare) ∧ C.Sound χ A ∧ 4 * (∑ s, m s) ≤ C.rank := by
  obtain ⟨F,fi,fh⟩ := maps h
  obtain ⟨h1,hi,ha⟩ := unitary (fun s => (h s).toLit)
  have hr : finrank ℝ (SpaceMaps m) = 4 * (∑ s, m s) := by
    rw [finrank_pi_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [finrank_prod, finrank_pi_fintype]
    simp
    ring
  rw [← hr]
  simp_rw [← flat_action]
  exact Panel.synthesis _ h1 hi ha hu F fi fh

omit [TopologicalSpace K] in
private theorem exists_refraction {V J : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype J] [DecidableEq J]
    (v : Basis J ℝ V) (ρ : K → V →ₗ[ℝ] V)
    (ha : ∀ g x y, ⟪ρ g x, y⟫_ℝ = ⟪x, ρ g⁻¹ y⟫_ℝ) :
    Nonempty (Rotor.Refraction fun g => LinearMap.toMatrix v v (ρ g)) := by
  let e := (stdOrthonormalBasis ℝ V).reindex
    (Fintype.equivOfCardEq ((Fintype.card_fin _).trans (finrank_eq_card_basis v)))
  let E := LinearMap.toMatrixAlgEquiv v
  let F := LinearMap.toMatrixAlgEquiv e.toBasis
  refine ⟨E.symm.trans F, ?_, ?_, ?_⟩
  · intro A
    obtain ⟨t,rfl⟩ := E.surjective A
    rw [AlgEquiv.trans_apply, E.symm_apply_apply]
    exact (LinearMap.det_toMatrix e.toBasis t).trans (LinearMap.det_toMatrix v t).symm
  · intro A
    obtain ⟨t,rfl⟩ := E.surjective A
    rw [AlgEquiv.trans_apply, E.symm_apply_apply]
    exact (LinearMap.trace_eq_matrix_trace ℝ e.toBasis t).symm.trans
      (LinearMap.trace_eq_matrix_trace ℝ v t)
  · intro g
    change F (E.symm (E (ρ g⁻¹))) = (F (E.symm (E (ρ g))))ᵀ
    rw [E.symm_apply_apply, E.symm_apply_apply]
    change LinearMap.toMatrix _ _ _ = (LinearMap.toMatrix _ _ _)ᵀ
    ext i j
    simp only [transpose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rw [OrthonormalBasis.coe_toBasis, ← ha, real_inner_comm]

theorem refraction [DecidableEq I] (h : ∀ s, Lit (U s)) :
    Nonempty (Rotor.Refraction fun g => mat b (fun s => U s g)) := by
  simp_rw [← flat_action]
  exact exists_refraction _ _ (unitary h).2.2

end Pack
end OAI.NumberTheory.Langlands.BlochKato.TP
