module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System

/-!
Rational orbit basis with determinant-unit monodromy.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
open BSD.Common.TruncPath

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {U : Set ℂ} {a : U}

namespace System

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

open scoped nonZeroDivisors

omit [DecidableEq ι] [DecidableEq κ] in
private lemma denom (L : Matrix ι κ ℚ) :
    ∃ (d : ℚ) (_ : d ≠ 0) (Z : Matrix ι κ ℤ), Z.map (algebraMap ℤ ℚ) = d • L := by
  obtain ⟨b,h⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰
    (fun p : ι × κ => L p.1 p.2)
  have hb : (b:ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  refine ⟨(b:ℤ), by exact_mod_cast hb, of fun i j => (h (i,j)).choose, ?_⟩
  ext i j
  simpa using (h (i,j)).choose_spec

private lemma det_lower (L : Matrix ι κ ℚ) (J : Matrix κ ι ℚ) :
    ∃ c : ℚ, 0 < c ∧ ∀ A : Matrix ι ι ℤ,
      let B := J * extendMat ℚ A * L
      B.det ≠ 0 → c ≤ |B.det| := by
  obtain ⟨a,ha,L',eL⟩ := denom L
  obtain ⟨b,hb,J',eJ⟩ := denom J
  let d := (b*a)^(Fintype.card κ)
  have p : d ≠ 0 := pow_ne_zero _ (mul_ne_zero hb ha)
  refine ⟨1/|d|,by positivity,?_⟩
  intro A B n
  let Z := J' * A * L'
  have e : (Z.det : ℚ) = d * B.det := by
    have map : Z.map (algebraMap ℤ ℚ) = (b*a) • B := by
      rw [show Z = J' * A * L' from rfl, Matrix.map_mul,Matrix.map_mul,eJ,eL,
          Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      rfl
    calc
      _ = (Z.map (algebraMap ℤ ℚ)).det := (algebraMap ℤ ℚ).map_det Z
      _ = _ := by rw [map,det_smul]
  rw [div_le_iff₀' (abs_pos.mpr p),← abs_mul,← e]
  have ne : (Z.det:ℚ) ≠ 0 := e.symm ▸ mul_ne_zero p n
  have z : Z.det ≠ 0 := by exact_mod_cast ne
  exact_mod_cast show (1:ℤ) ≤ |Z.det| by have := abs_pos.mpr z; omega

variable (V : System ι a) (x : ι → ℚ)

private def repQ : Loop a →* Matrix ι ι ℚ :=
  (extendMat ℚ).toMonoidHom.comp V.M

private lemma det_loop (L : Matrix ι κ ℚ) (J : Matrix κ ι ℚ)
    (e : J * L = 1)
    (h : ∀ γ, V.repQ γ * L = L * (J * V.repQ γ * L))
    (γ : Loop a) : |(J * V.repQ γ * L).det| = 1 := by
  let d : Loop a →* ℚ :=
    { toFun := fun γ => (J * V.repQ γ * L).det
      map_one' := by simp [e]
      map_mul' := by
        intro i j
        rw [map_mul,Matrix.mul_assoc,Matrix.mul_assoc,h j,← det_mul]
        simp [Matrix.mul_assoc] }
  change |d γ| = 1
  obtain ⟨c,p,b⟩ := det_lower L J
  have low (γ : Loop a) : 1 ≤ |d γ| := by
    by_contra! lt
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one p lt
    rw [← abs_pow,← map_pow] at hn
    exact hn.not_ge (b (V.M _) (((Group.isUnit (γ^n)).map d).ne_zero))
  apply le_antisymm _ (low γ)
  calc
    _ ≤ |d γ| * |d (γ⁻¹)| := le_mul_of_one_le_right (abs_nonneg _) (low _)
    _ = 1 := by rw [← abs_mul,← map_mul,mul_inv_cancel,d.map_one,abs_one]

private lemma basis_loop
    (L : Matrix ι κ ℚ) (J : Matrix κ ι ℚ)
    (e : J * L = 1)
    (basis : range L.col ⊆ range fun γ => V.repQ γ *ᵥ x)
    (span : LinearMap.range L.mulVecLin =
      Submodule.span ℚ (range fun γ => V.repQ γ *ᵥ x)) (γ : Loop a) :
    V.repQ γ * L = L * (J * V.repQ γ * L) := by
  ext i k
  let y := L.col k
  have hy : V.repQ γ *ᵥ y ∈ LinearMap.range L.mulVecLin := by
    obtain ⟨δ,hδ⟩ : y ∈ range fun γ => V.repQ γ *ᵥ x := basis ⟨k,rfl⟩
    rw [span,← hδ,mulVec_mulVec,← map_mul]
    exact Submodule.subset_span ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := hy
  rw [← Matrix.mul_assoc]
  change (V.repQ γ *ᵥ y) i = ((L * (J * V.repQ γ)) *ᵥ y) i
  rw [← mulVec_mulVec,← mulVec_mulVec,← hv,mulVecLin_apply,
      mulVec_mulVec v, e,one_mulVec]

private lemma left_inv (L : Matrix ι κ ℚ) (li : LinearIndependent ℚ L.col) :
    ∃ J, J * L = (1 : Matrix κ κ ℚ) := by
  obtain ⟨j,e⟩ := LinearMap.exists_leftInverse_of_injective (toLin' L)
    (LinearMap.ker_eq_bot.mpr (mulVec_injective_iff.mpr li))
  exact ⟨toLin'.symm j, toLin'.injective (by rw [toLin'_mul,
    LinearEquiv.apply_symm_apply,e,toLin'_one])⟩

lemma span_if_surjective (hx : x ≠ 0)
    (step : ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ]
      (L : Matrix ι κ ℂ),
      Volume.Full L →
      (∀ k, ∃ γ, L.col k = V.MC γ *ᵥ (fun i => (x i : ℂ))) →
      (∀ γ, ∃ R : Matrix κ κ ℂ, V.MC γ * L = L * R ∧ ‖R.det‖ = 1) →
      ∃ A, L * A = (1 : Matrix ι ι ℂ)) :
    Submodule.span ℚ (range fun γ => extendMat ℚ (V.M γ) *ᵥ x) = ⊤ := by
  classical
  let S := range fun γ => V.repQ γ *ᵥ x
  obtain ⟨b,hb,hspan,li⟩ := exists_linearIndependent ℚ S
  have := li.finite
  let := Fintype.ofFinite b
  let L : Matrix ι b ℚ := of fun i k => k.val i
  obtain ⟨J,e⟩ := left_inv L li
  have basis : range L.col ⊆ S := by
    rintro _ ⟨k,rfl⟩; exact hb k.2
  have span : LinearMap.range L.mulVecLin = Submodule.span ℚ S := by
    rw [range_mulVecLin,← hspan]
    change Submodule.span ℚ (range (Subtype.val : b → _)) = _
    simp
  have : Nonempty b := by
    by_contra! empty
    have mem : x ∈ LinearMap.range L.mulVecLin := span.symm ▸
      Submodule.subset_span ⟨1,by simp⟩
    obtain ⟨v,hv⟩ := mem
    rw [Subsingleton.elim v 0,map_zero] at hv
    exact hx hv.symm
  let f := algebraMap ℚ ℂ
  have mc (γ) : V.MC γ = (V.repQ γ).map f := by
    change V.MC γ = (extendMat ℚ (V.M γ)).map f
    ext i j
    simp [f,MC,extendMat]
  have e' : J.map f * L.map f = 1 := by
    rw [← Matrix.map_mul,e,Matrix.map_one _ (map_zero f) (map_one f)]
  have move := V.basis_loop x L J e basis span
  obtain ⟨A,hA⟩ := step b (L.map f) ⟨_,e'⟩ (by
    intro k
    obtain ⟨γ,h⟩ := basis (show L.col k ∈ _ from ⟨_,rfl⟩)
    refine ⟨γ,?_⟩
    rw [mc]
    have fx : (fun i => (x i : ℂ)) = f ∘ x := by ext; simp [f]
    rw [fx]
    ext i
    dsimp only at h
    rw [← f.map_mulVec,h]
    rfl) (by
      intro γ
      let R := J * V.repQ γ * L
      refine ⟨R.map f, ?_, ?_⟩
      · rw [mc,← Matrix.map_mul,← Matrix.map_mul,move]
      · have d : (R.map f).det = f R.det := (f.map_det R).symm
        have r : |R.det| = 1 := V.det_loop L J e move γ
        rw [d]
        rcases (abs_eq (by norm_num : (0:ℚ) ≤ 1)).mp r with p|p <;> simp [p])
  have ea : J.map f = A := calc
    _ = J.map f * (L.map f * A) := by rw [hA,Matrix.mul_one]
    _ = A := by rw [← Matrix.mul_assoc,e',Matrix.one_mul]
  have lj : L * J = 1 := by
    suffices (L*J).map f = (1:Matrix ι ι ℚ).map f from Matrix.map_injective f.injective this
    rw [Matrix.map_mul,ea,hA,Matrix.map_one _ (map_zero f) (map_one f)]
  change Submodule.span ℚ S = ⊤
  rw [← span]
  exact top_unique fun y _ => ⟨J *ᵥ y, by rw [mulVecLin_apply,mulVec_mulVec,lj,one_mulVec]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System
