module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MW.Pairing


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common Module TensorProduct

variable {G ι : Type} [AddCommGroup G] [Fintype ι]

def Generates (p : ι → G) : Prop :=
  Function.Bijective (fun c : ι → ℤ => ∑ i, c i • p i)

namespace Generates
open Submodule

variable {p : ι → G}

lemma basis (h : Generates p) : ∃ b : Basis ι ℤ G, ∀ i, b i = p i := by
  classical
  let e := LinearEquiv.ofBijective (Fintype.linearCombination ℤ p) h
  refine ⟨(Pi.basisFun ℤ ι).map e, fun i => ?_⟩
  rw [Basis.map_apply,Pi.basisFun_apply]
  change (∑ j, (Pi.single i (1:ℤ) : ι → ℤ) j • p j) = _
  simp [Pi.single_apply]

lemma torsion_bot (h : Generates p) : torsion ℤ G = ⊥ := by
  obtain ⟨b,-⟩ := h.basis
  have := Free.of_basis b
  ext x
  rw [mem_torsion_iff, Submodule.mem_bot]
  simp
  exact ⟨fun ⟨_,h,e⟩ => e.resolve_left h, fun h => ⟨1,one_ne_zero,.inr h⟩⟩

lemma card (h : Generates p) : Nat.card (torsion ℤ G) = 1 := by
  rw [h.torsion_bot]; simp

lemma mw (h : Generates p) : IsMWBasis p := by
  obtain ⟨b,hb⟩ := h.basis
  let e := LinearEquiv.ofBijective (torsion ℤ G).mkQ
    ⟨by rw [←LinearMap.ker_eq_bot,Submodule.ker_mkQ,h.torsion_bot],
     Submodule.mkQ_surjective _⟩
  refine ⟨b.map e,fun i => ?_⟩
  rw [Basis.map_apply,hb]; rfl

lemma zero {p : Fin 0 → G} (h : Generates p) : Subsingleton G :=
  Function.Surjective.subsingleton h.2

lemma one {p : G} (h : Generates (fun _ : Fin 1 => p)) :
    Function.Bijective (fun n : ℤ => n • p) := by
  have h' := Function.Bijective.comp h (Equiv.funUnique _ _).symm.bijective
  simpa [Function.comp_def] using h'

lemma two {p q : G} (h : Generates ![p,q]) :
    Function.Bijective (fun n : ℤ × ℤ => n.1 • p + n.2 • q) := by
  have h' := Function.Bijective.comp h (finTwoArrowEquiv _).symm.bijective
  simpa only [Function.comp_def, Fin.sum_univ_two] using! h'

end Generates

variable [DecidableEq ι] [Module.Finite ℤ G]

/-- A lower bound plus rounding certifies saturation. -/
theorem saturation (h : G →ₗ[ℤ] G →ₗ[ℤ] ℝ) (p : ι → G)
    (rk : finrank ℤ G = Fintype.card ι)
    (det : (Matrix.of fun i j => h (p i) (p j)).det ≠ 0)
    (lb : ∀ x ≠ 0, (∑ i, ∑ j, |h (p i) (p j)|)/4 < h x x) :
    Generates p := by
  let gram := Matrix.of fun i j => h (p i) (p j)
  let t := TensorProduct.mk ℤ ℝ G 1
  let b := MW.extend ℝ h
  let f := Fintype.linearCombination ℝ (fun i => t (p i))
  have bt (x y) : b (t x) (t y) = h x y := by
    simp [b,t,MW.extend_tmul_tmul]
  have inj : Function.Injective f := by
    have mat : IsUnit gram := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
    have entry (x) (i) : gram.mulVec x i = b (t (p i)) (f x) := by
      simp [gram, Matrix.mulVec, dotProduct, f, Fintype.linearCombination_apply, bt, mul_comm]
    intro x y e
    apply Matrix.mulVec_injective_of_isUnit mat
    ext i
    rw [entry,entry,e]
  have sur : Function.Surjective f := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp inj
    rw [finrank_baseChange_int, rk]
    simp
  have tx (n : ι → ℤ) :
      t (∑ i, n i • p i) = f (fun i => n i) := by
    simp [f,Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  constructor
  · intro m n e
    have he := congrArg t e
    dsimp at he
    rw [tx,tx] at he
    exact funext fun i => Int.cast_injective (congrFun (inj he) i)
  intro x
  obtain ⟨r,hr⟩ := sur (t x)
  let n i := round (r i)
  refine ⟨n, Eq.symm (sub_eq_zero.mp ?_)⟩
  let y := x - ∑ i, n i • p i
  let s := r - fun i => (n i : ℝ)
  have ty : t y = ∑ i, s i • t (p i) := by
    unfold y
    rw [map_sub, tx, ←hr, ←map_sub]
    rfl
  change y = 0
  by_contra hy
  apply (lb y hy).not_ge
  rw [←bt, ty, LinearMap.map_sum₂, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [map_smul b,LinearMap.smul_apply,map_smul,bt,smul_eq_mul,smul_eq_mul]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  calc
    _ ≤ 1/2 * (1/2 * |h (p i) (p j)|) := by
      gcongr <;> exact abs_sub_round _
    _ = _ := by ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
