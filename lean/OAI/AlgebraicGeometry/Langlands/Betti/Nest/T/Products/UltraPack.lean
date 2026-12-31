module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T.Product
public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Ultra

/-! # Passage from finite coefficients by products -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest.T

open EtaleTheory Ultra

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {i j k : ℕ}

namespace Products

variable {ℓ : ℕ} [Fact ℓ.Prime]

abbrev Res (ℓ n) := Ab.of (R ℓ n)
abbrev Ints (ℓ : ℕ) [Fact ℓ.Prime] := Ab.of (Z ℓ)

def assemble (h : Products X) :
    (∀ n, (T X (Res ℓ n)).H i) →+ (T X (Ints ℓ)).H i :=
  ((coeff X ultralimit.toAddMonoidHom).H i).comp h.pack

variable (h : Products X)

lemma assemble_pull (k : Products Y) {f : Y → X} (cf : Continuous f) (x) :
    k.assemble (fun n => (pull (Res ℓ n) cf).H i (x n)) =
    (pull (Ints ℓ) cf).H i (h.assemble x) := by
  rw [assemble,assemble, AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,h.pack_pull,pull_coeff_H]

def resMul (ℓ n) : Res ℓ n →+ Res ℓ n →+ Res ℓ n :=
  bi (· * ·) add_mul mul_add

def intsMul (ℓ : ℕ) [Fact ℓ.Prime] : Ints ℓ →+ Ints ℓ →+ Ints ℓ :=
  bi (· * ·) add_mul mul_add

lemma assemble_pair (e : i+j=k) (x y) :
    h.assemble (fun n => (pair X (resMul ℓ n)).H e (x n) (y n)) =
    (pair X (intsMul ℓ)).H e (h.assemble x) (h.assemble y) := by
  let q : pi (Res ℓ) →+ pi (Res ℓ) →+ pi (Res ℓ) := bi (· * ·) add_mul mul_add
  let a : pi (Res ℓ) →+ Ints ℓ := ultralimit.toAddMonoidHom
  simp only [assemble,AddMonoidHom.comp_apply]
  rw [h.pack_pair (fun n => resMul ℓ n) q (fun _ _ _ => rfl)]
  exact (coeff_pair X q (intsMul ℓ) a a a (map_mul ultralimit)).H ..

lemma assemble_unit (x : Ints ℓ) :
    h.assemble (fun n => unit X (Res ℓ n) (modPow n x)) = unit X (Ints ℓ) x := by
  rw [assemble,AddMonoidHom.comp_apply,h.pack_unit,coeff_unit]
  exact congrArg (unit X (Ints ℓ)) (retraction x)

lemma assemble_mod (x : ∀ n, (T X (Res ℓ n)).H i)
    (e : ∀ n, (coeff X (reduce n).toAddMonoidHom).H i (x n) = x 0) :
    (coeff X (modPow 0).toAddMonoidHom).H i (h.assemble x) = x 0 := by
  let B : ℕ → Ab := fun _ => Res ℓ 0
  let a : pi (Res ℓ) →+ pi B := reduceAll.toAddMonoidHom
  let b : pi B →+ Res ℓ 0 := lim0.toAddMonoidHom
  let c : Res ℓ 0 →+ pi B := ⟨⟨fun x _ => x,rfl⟩,fun _ _ => rfl⟩
  have e₁ : (modPow 0).toAddMonoidHom.comp ultralimit.toAddMonoidHom = b.comp a :=
    AddMonoidHom.ext mod_ultralimit
  have e₂ : b.comp c = AddMonoidHom.id _ := AddMonoidHom.ext lim0_const
  have e₃ : (coeff X a).H i (h.pack x) = (coeff X c).H i (x 0) := by
    rw [← h.pack_coeff (fun n => (reduce n).toAddMonoidHom) a (fun _ _ => rfl)]
    refine h.ext fun n => ?_
    have e₄ : (proj B n).comp c = AddMonoidHom.id _ := rfl
    rw [proj_pack,e,coeff_coeff,e₄,coeff_id,Cx.Hom.id_H]; rfl
  rw [assemble, AddMonoidHom.comp_apply,coeff_coeff,e₁,← coeff_coeff,e₃,
    coeff_coeff,e₂,coeff_id,Cx.Hom.id_H]
  rfl

end Products
end OAI.AlgebraicGeometry.Langlands.Betti.Nest.T
