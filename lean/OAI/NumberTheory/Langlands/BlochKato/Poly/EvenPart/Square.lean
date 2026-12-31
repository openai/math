module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Polar
public import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Detect symmetric invariant forms on a simple using the tensor-square character
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open TensorProduct Function

namespace EvenPart

variable {k G : Type} [Field k] [Group G] (X : FRep k G)

def swap : (X.tensor X).Hom (X.tensor X) :=
  FRep.Hom.mk' _ _ (TensorProduct.comm k X X).toLinearMap fun g x => by
    change X ⊗[k] X at x
    induction x with
    | add _ _ h j => simp only [map_add,h,j]
    | tmul => rfl

lemma swap_swap (x) : swap X (swap X x) = x :=
  comm_comm ..

def project : (X.tensor X).Hom (X.tensor X) :=
  (2:k)⁻¹ • (.id .. + swap X)

lemma project_apply (x) : project X x = (2:k)⁻¹ • (x + swap X x) := rfl

abbrev evenPart := (X.tensor X).sub (project X).range

def inc : (evenPart X).Hom (X.tensor X) := (X.tensor X).subtype _

def quote : (X.tensor X).Hom (evenPart X) := (project X).rangeRestrict

lemma inc_quote (x) : inc X (quote X x) = project X x := rfl

lemma quote_swap (x) : quote X (swap X x) = quote X x :=
  Subtype.ext (show project X (swap X x) = _ by rw [project_apply,swap_swap,add_comm]; rfl)

lemma quote_surj : Surjective (quote X) := (project X).rangeRestrict_surjective

lemma embeds : (evenPart X).Embeds (X.tensor X) := ⟨inc X,Subtype.val_injective⟩

variable [CharZero k]

lemma quote_inc (x) : quote X (inc X x) = x := by
  obtain ⟨y,rfl⟩ := quote_surj X x
  rw [inc_quote,project_apply,map_smul,map_add,quote_swap,← two_smul k,smul_smul,
    inv_mul_cancel₀ (by norm_num),one_smul]

omit [CharZero k] in
private lemma flip_trace (g) :
    LinearMap.trace k _ ((swap X).toLinearMap ∘ₗ (X.tensor X).ρ g) = X.char (g^2) := by
  change LinearMap.trace k _ ((TensorProduct.comm k X X).toLinearMap ∘ₗ
    TensorProduct.map (X.ρ g) (X.ρ g)) = _
  let b := Module.finBasis k X
  rw [FRep.char, pow_two,map_mul,
    LinearMap.trace_eq_matrix_trace _ (b.tensorProduct b),
    LinearMap.trace_eq_matrix_trace _ b, LinearMap.toMatrix_mul]
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Matrix.mul_apply,
    LinearMap.toMatrix_apply,LinearMap.comp_apply]
  simp [mul_comm]

lemma char (g) :
    (evenPart X).char g = (2:k)⁻¹ * (X.char g ^ 2 + X.char (g ^ 2)) := by
  let T := (X.tensor X).ρ g
  let r := (quote X).toLinearMap ∘ₗ T
  have eq : (evenPart X).ρ g = r ∘ₗ (inc X).toLinearMap :=
    LinearMap.ext fun x => (by
      change _ = quote X ((X.tensor X).ρ g (inc X x))
      rw [(quote X).comm,quote_inc])
  have eq' : (inc X).toLinearMap ∘ₗ r =
      (2:k)⁻¹ • (T + (swap X).toLinearMap ∘ₗ T) := LinearMap.ext fun _ => rfl
  rw [FRep.char,eq,LinearMap.trace_comp_comm',eq',map_smul,map_add,flip_trace]
  change _ * ((X.tensor X).char g + _) = _
  rw [FRep.char_tensor,Pi.mul_apply,← sq]

lemma polarization_iff (h : X.Simple) (χ : G →* k) :
    Polarizable X χ 1 ↔ ∃ f : (evenPart X).Hom (FRep.line χ), Surjective f := by
  constructor
  · rintro ⟨p,nd⟩
    let t : (X.tensor X).Hom (FRep.line χ) :=
      FRep.Hom.mk' _ _ (TensorProduct.lift p.b) fun g z => by
        change X ⊗[k] X at z
        induction z with
        | add _ _ i j => simp only [map_add,i,j]
        | tmul x y => exact p.move g x y
    refine ⟨t.comp (inc X),fun a => ?_⟩
    have := h.nontrivial
    obtain ⟨x,hx⟩ := exists_ne (0:X)
    obtain ⟨y,ky⟩ : ∃ y, p.b x y ≠ 0 := by
      by_contra! z
      exact hx (p.nd_iff.mp nd x z)
    have b : t (inc X (quote X (x ⊗ₜ y))) = p.b x y := by
      rw [inc_quote,project_apply,map_smul,map_add]
      change _ * (p.b x y + p.b y x) = _
      rw [p.swap y x,one_mul,← two_mul,inv_mul_cancel_left₀ (by norm_num)]
    change k at a
    refine ⟨(a / p.b x y) • quote X (x ⊗ₜ y),?_⟩
    rw [map_smul]
    change _ * (t (inc X (quote X (x ⊗ₜ y))) : k) = _
    rw [b, div_mul_cancel₀ _ ky]
  · rintro ⟨f,hf⟩
    let t : (X.tensor X).Hom (FRep.line χ) := f.comp (quote X)
    let p : Polar X χ 1 :=
      ⟨TensorProduct.curry t.toLinearMap, fun x y => by
        rw [one_mul]
        exact congrArg f (quote_swap X (y ⊗ₜ x)),
       fun g x y => t.comm g (x ⊗ₜ y)⟩
    refine ⟨p,show Injective p.hom from h.injective ?_⟩
    intro he
    have v : Surjective t := hf.comp (quote_surj X)
    obtain ⟨z,hz⟩ := v (1:k)
    have : t z = 0 := by
      clear hz
      change X ⊗[k] X at z
      induction z with
      | add _ _ i j => rw [map_add,i,j,add_zero]
      | tmul x y =>
        have hx : p.b x = 0 := by
          change p.hom x = _
          rw [he]
          rfl
        exact LinearMap.congr_fun hx y
    exact one_ne_zero (α := k) (hz.symm.trans this)

end EvenPart
end OAI.NumberTheory.Langlands.BlochKato.Poly
