module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Chain
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.Matrix


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set Filter
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise Topology

section
variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {x v : X} {S : Set X}
variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

namespace CDR

section

variable {F G : Type} {F₀ G₀ : ℕ → Type} [Model F F₀] [Model G G₀]
variable [NormedAddCommGroup F] [NormedSpace 𝓡 F] [NormedAddCommGroup G] [NormedSpace 𝓡 G]

private lemma one {f : X → E} {g : X → F} (hf : CDR f S x)
    (h : ∀ {U}, RegularOn f U → RegularOn g U) : CDR g S x := by
  obtain ⟨U, oU, hx, hr⟩ := hf.reg
  exact ⟨hf.unique, hf.mem, U, oU, hx, h hr⟩

private lemma two {f : X → E} {g : X → F} {k : X → G}
    (hf : CDR f S x) (hg : CDR g S x) (h : ∀ {U}, RegularOn f U → RegularOn g U → RegularOn k U) :
    CDR k S x :=
  (hf.prod hg).one fun r => h r.fst r.snd

private lemma ap {f : X → m → E} (h : CDR f S x) (i : m) : CDR (fun t => f t i) S x :=
  h.one fun r => r.apply _

end

section
variable {A : X → Matrix m n E}

lemma rowApply (h : CDR A S x) (i : m) : CDR (fun t => A t i) S x :=
  h.one fun r => r.rowApply i

lemma cds_rowApply (h : CDR A S x) (i : m) (vs : List X) :
    cds S vs (fun t => A t i) x = cds S vs A x i :=
  (show CDR (fun t i => A t i) S x from h).cds_apply i vs

lemma dirDerivWithin_rowApply (h : CDR A S x) (i : m) (v : X) :
    dirDerivWithin S v (fun t => A t i) x = dirDerivWithin S v A x i :=
  h.cds_rowApply i [v]

lemma row (h : CDR A S x) (i : m) : CDR (fun t => (A t).row i) S x :=
  h.one fun r => r.row i

lemma dirDerivWithin_row (h : CDR A S x) (i : m) (v : X) :
    dirDerivWithin S v (fun t => (A t).row i) x = (dirDerivWithin S v A x).row i :=
  h.dirDerivWithin_rowApply i v

lemma entry (h : CDR A S x) (i : m) (j : n) : CDR (fun t => A t i j) S x :=
  h.one fun r => r.entry i j

lemma dirDerivWithin_entry (h : CDR A S x) (i : m) (j : n) (v : X) :
    dirDerivWithin S v (fun t => A t i j) x = dirDerivWithin S v A x i j := by
  rw [← h.dirDerivWithin_rowApply]
  exact (h.rowApply i).dirDerivWithin_apply j v

lemma col (h : CDR A S x) (j : n) : CDR (fun t => (A t).col j) S x :=
  h.one fun r => r.col j

lemma dirDerivWithin_col (h : CDR A S x) (j : n) (v : X) :
    dirDerivWithin S v (fun t => (A t).col j) x = (dirDerivWithin S v A x).col j := by
  funext i
  rw [← (h.col j).dirDerivWithin_apply]
  exact h.dirDerivWithin_entry i j v

lemma transpose (h : CDR A S x) : CDR (fun t => (A t)ᵀ) S x :=
  h.one fun r => r.transpose

lemma dirDerivWithin_transpose (h : CDR A S x) (v : X) :
    dirDerivWithin S v (fun t => (A t)ᵀ) x = (dirDerivWithin S v A x)ᵀ := by
  ext i j
  rw [← h.transpose.dirDerivWithin_entry]
  exact h.dirDerivWithin_entry j i v

end

variable {𝕜 : Type} [RCLike 𝕜]

section
variable {A : X → Matrix m m (Col 𝕜)}

lemma trace (h : CDR A S x) : CDR (fun t => (A t).trace) S x :=
  h.one fun r => r.trace

lemma dirDerivWithin_trace (h : CDR A S x) (v : X) :
    dirDerivWithin S v (fun t => (A t).trace) x = (dirDerivWithin S v A x).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [dirDerivWithin_sum (fun i _ => h.entry i i)]
  exact Finset.sum_congr rfl fun i _ => h.dirDerivWithin_entry i i v

end

private lemma mul_field {f g : X → Col 𝕜} (h : CDR f S x) (k : CDR g S x) :
    CDR (fun t => f t * g t) S x :=
  h.two k fun r s => r.mul s

lemma dirDerivWithin_dotProduct {f g : X → m → Col 𝕜}
    (h : CDR f S x) (k : CDR g S x) (v : X) :
    dirDerivWithin S v (fun t => f t ⬝ᵥ g t) x =
      dirDerivWithin S v f x ⬝ᵥ g x + f x ⬝ᵥ dirDerivWithin S v g x := by
  unfold dotProduct
  rw [dirDerivWithin_sum (fun i _ => (h.ap i).mul_field (k.ap i)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h.ap i).dirDerivWithin_mul (k.ap i), h.dirDerivWithin_apply, k.dirDerivWithin_apply]

section
variable {A : X → Matrix l m (Col 𝕜)} {B : X → Matrix m n (Col 𝕜)}

lemma matMul (h : CDR A S x) (k : CDR B S x) : CDR (fun t => A t * B t) S x :=
  h.two k fun r s => r.matMul s

lemma dirDerivWithin_matMul (h : CDR A S x) (k : CDR B S x) (v : X) :
    dirDerivWithin S v (fun t => A t * B t) x =
      dirDerivWithin S v A x * B x + A x * dirDerivWithin S v B x := by
  ext i j
  rw [← (h.matMul k).dirDerivWithin_entry, Matrix.add_apply]
  simpa only [h.dirDerivWithin_rowApply,
    k.dirDerivWithin_col] using! (h.rowApply i).dirDerivWithin_dotProduct (k.col j) v

end

section
variable {A : X → Matrix m n (Col 𝕜)} {p : X → m → Col 𝕜} {q : X → n → Col 𝕜}

lemma mulVec (h : CDR A S x) (k : CDR q S x) : CDR (fun t => A t *ᵥ q t) S x :=
  h.two k fun r s => r.mulVec s

lemma dirDerivWithin_mulVec (h : CDR A S x) (k : CDR q S x) (v : X) :
    dirDerivWithin S v (fun t => A t *ᵥ q t) x =
      dirDerivWithin S v A x *ᵥ q x + A x *ᵥ dirDerivWithin S v q x := by
  funext i
  rw [← (h.mulVec k).dirDerivWithin_apply, Pi.add_apply]
  simpa only [h.dirDerivWithin_rowApply] using! (h.rowApply i).dirDerivWithin_dotProduct k v

lemma vecMul (h : CDR p S x) (k : CDR A S x) : CDR (fun t => p t ᵥ* A t) S x :=
  h.two k fun r s => r.vecMul s

lemma dirDerivWithin_vecMul (h : CDR p S x) (k : CDR A S x) (v : X) :
    dirDerivWithin S v (fun t => p t ᵥ* A t) x =
      dirDerivWithin S v p x ᵥ* A x + p x ᵥ* dirDerivWithin S v A x := by
  funext j
  rw [← (h.vecMul k).dirDerivWithin_apply, Pi.add_apply]
  simpa only [k.dirDerivWithin_col] using! h.dirDerivWithin_dotProduct (k.col j) v

lemma vecMulVec (h : CDR p S x) (k : CDR q S x) :
    CDR (fun t => Matrix.vecMulVec (p t) (q t)) S x :=
  h.two k fun r s => r.vecMulVec s

lemma dirDerivWithin_vecMulVec (h : CDR p S x) (k : CDR q S x) (v : X) :
    dirDerivWithin S v (fun t => Matrix.vecMulVec (p t) (q t)) x =
      Matrix.vecMulVec (dirDerivWithin S v p x)
        (q x) + Matrix.vecMulVec (p x) (dirDerivWithin S v q x) := by
  ext i j
  rw [← (h.vecMulVec k).dirDerivWithin_entry, Matrix.add_apply]
  simpa only [h.dirDerivWithin_apply,
    k.dirDerivWithin_apply] using! (h.ap i).dirDerivWithin_mul (k.ap j) v

end

variable [DecidableEq m] {A : X → Matrix m m (Col 𝕜)}

private lemma ev_ne (h : CDR A S x) (hn : (A x).det ≠ 0) :
    ∀ᶠ y in 𝓝[S] x, (A y).det ≠ 0 :=
  (h.one (fun r => r.det)).diff.continuousWithinAt.eventually (isOpen_ne.mem_nhds hn)

lemma matInv (h : CDR A S x) (hn : (A x).det ≠ 0) : CDR (fun t => (A t)⁻¹) S x := by
  obtain ⟨U, oU, hx, hr⟩ := h.reg
  obtain ⟨V, oV, hy, sub⟩ := mem_nhdsWithin.mp (h.ev_ne hn)
  refine ⟨h.unique, h.mem, U ∩ V, oU.inter oV, ⟨hx, hy⟩, ?_⟩
  exact (hr.mono fun _ hz => ⟨hz.1, hz.2.1⟩).matInv (fun _ hz => sub ⟨hz.2.2, hz.1⟩)

lemma dirDerivWithin_matInv (h : CDR A S x) (hn : (A x).det ≠ 0) (v : X) :
    dirDerivWithin S v (fun t => (A t)⁻¹) x = -((A x)⁻¹ * dirDerivWithin S v A x * (A x)⁻¹) := by
  have he : (fun t => A t * (A t)⁻¹) =ᶠ[𝓝[S] x] fun _ => 1 :=
    (h.ev_ne hn).mono fun y hy => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy)
  have hd := cds_congr_nhdsWithin he h.mem [v]
  rw [cds_singleton, cds_singleton, dirDerivWithin_const, h.dirDerivWithin_matMul (h.matInv hn)] at hd
  have hm := congrArg ((A x)⁻¹ * ·) hd
  rw [mul_add, mul_zero, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn),
    ← mul_assoc] at hm
  exact eq_neg_of_add_eq_zero_right hm

end CDR

namespace HasRegularDerivAlongAt

@[jet_rule]
lemma matrix_of {f : X → m → n → E} {df : m → n → E} (h : HasRegularDerivAlongAt x v f df) :
    HasRegularDerivAlongAt x v (fun t => Matrix.of (f t)) (Matrix.of df) := h

section
variable {A : X → Matrix m n E} {dA : Matrix m n E}

@[jet_rule low]
lemma rowApply (h : HasRegularDerivAlongAt x v A dA) (i : m) :
    HasRegularDerivAlongAt x v (fun t => A t i) (dA i) :=
  ⟨h.reg.rowApply i, by rw [h.reg.cdr.dirDerivWithin_rowApply, h.eqn]⟩

@[jet_rule]
lemma row (h : HasRegularDerivAlongAt x v A dA) (i : m) :
    HasRegularDerivAlongAt x v (fun t => (A t).row i) (dA.row i) :=
  ⟨h.reg.row i, by rw [h.reg.cdr.dirDerivWithin_row, h.eqn]⟩

@[jet_rule low]
lemma entry (h : HasRegularDerivAlongAt x v A dA) (i : m) (j : n) :
    HasRegularDerivAlongAt x v (fun t => A t i j) (dA i j) :=
  ⟨h.reg.entry i j, by rw [h.reg.cdr.dirDerivWithin_entry, h.eqn]⟩

@[jet_rule]
lemma col (h : HasRegularDerivAlongAt x v A dA) (j : n) :
    HasRegularDerivAlongAt x v (fun t => (A t).col j) (dA.col j) :=
  ⟨h.reg.col j, by rw [h.reg.cdr.dirDerivWithin_col, h.eqn]⟩

@[jet_rule]
lemma transpose (h : HasRegularDerivAlongAt x v A dA) :
    HasRegularDerivAlongAt x v (fun t => (A t)ᵀ) (dAᵀ) :=
  ⟨h.reg.transpose, by rw [h.reg.cdr.dirDerivWithin_transpose, h.eqn]⟩

end

variable {𝕜 : Type} [RCLike 𝕜]

section
variable {A : X → Matrix m m (Col 𝕜)} {dA : Matrix m m (Col 𝕜)}

@[jet_rule]
lemma trace (h : HasRegularDerivAlongAt x v A dA) :
    HasRegularDerivAlongAt x v (fun t => (A t).trace) (dA.trace) :=
  ⟨h.reg.trace, by rw [h.reg.cdr.dirDerivWithin_trace, h.eqn]⟩

@[jet_rule]
lemma matInv [DecidableEq m] (h : HasRegularDerivAlongAt x v A dA) (hn : (A x).det ≠ 0) :
    HasRegularDerivAlongAt x v (fun t => (A t)⁻¹) (-((A x)⁻¹ * dA * (A x)⁻¹)) :=
  ⟨h.reg.matInv hn, by rw [h.reg.cdr.dirDerivWithin_matInv hn, h.eqn]⟩

end

@[jet_rule]
lemma matMul {A : X → Matrix l m (Col 𝕜)} {B : X → Matrix m n (Col 𝕜)}
    {dA : Matrix l m (Col 𝕜)} {dB : Matrix m n (Col 𝕜)}
    (h : HasRegularDerivAlongAt x v A dA) (k : HasRegularDerivAlongAt x v B dB) :
    HasRegularDerivAlongAt x v (fun t => A t * B t) (dA * B x + A x * dB) :=
  ⟨h.reg.matMul k.reg, by rw [h.reg.cdr.dirDerivWithin_matMul k.reg.cdr, h.eqn, k.eqn]⟩

variable {A : X → Matrix m n (Col 𝕜)} {p : X → m → Col 𝕜} {q : X → n → Col 𝕜}
variable {dA : Matrix m n (Col 𝕜)} {dp : m → Col 𝕜} {dq : n → Col 𝕜}

@[jet_rule]
lemma mulVec (h : HasRegularDerivAlongAt x v A dA) (k : HasRegularDerivAlongAt x v q dq) :
    HasRegularDerivAlongAt x v (fun t => A t *ᵥ q t) (dA *ᵥ q x + A x *ᵥ dq) :=
  ⟨h.reg.mulVec k.reg, by rw [h.reg.cdr.dirDerivWithin_mulVec k.reg.cdr, h.eqn, k.eqn]⟩

@[jet_rule]
lemma vecMul (h : HasRegularDerivAlongAt x v p dp) (k : HasRegularDerivAlongAt x v A dA) :
    HasRegularDerivAlongAt x v (fun t => p t ᵥ* A t) (dp ᵥ* A x + p x ᵥ* dA) :=
  ⟨h.reg.vecMul k.reg, by rw [h.reg.cdr.dirDerivWithin_vecMul k.reg.cdr, h.eqn, k.eqn]⟩

@[jet_rule]
lemma vecMulVec (h : HasRegularDerivAlongAt x v p dp) (k : HasRegularDerivAlongAt x v q dq) :
    HasRegularDerivAlongAt x v (fun t => Matrix.vecMulVec (p t) (q t))
      (Matrix.vecMulVec dp (q x) + Matrix.vecMulVec (p x) dq) :=
  ⟨h.reg.vecMulVec k.reg, by rw [h.reg.cdr.dirDerivWithin_vecMulVec k.reg.cdr, h.eqn, k.eqn]⟩

end HasRegularDerivAlongAt

theorem RegularAt.dirDerivWithin_dotProduct {ι : Type} [Fintype ι] {𝕜 : Type} [RCLike 𝕜]
    {f g : X → ι → Col 𝕜} {x} (hf : RegularAt f x) (hg : RegularAt g x) (v : X) :
    AsymptoticField.dirDerivWithin univ v (fun y => f y ⬝ᵥ g y) x =
      (AsymptoticField.dirDerivWithin univ v f x ⬝ᵥ g x) +
        (f x ⬝ᵥ AsymptoticField.dirDerivWithin univ v g x) :=
  hf.cdr.dirDerivWithin_dotProduct hg.cdr v

theorem HasRegularDerivAlongAt.isSymm {M : X → Matrix n n E} {D} (h : HasRegularDerivAlongAt x v M D)
    (he : ∀ᶠ s in 𝓝 x, (M s).IsSymm) : D.IsSymm := by
  rw [Matrix.IsSymm, ← h.transpose.eqn]
  exact (dirDerivWithin_congr_near he v).trans h.eqn

variable {𝕜 : Type} [RCLike 𝕜]

theorem RegularAt.dirDerivWithin_mulVec_const {f : X → Matrix m n (Col 𝕜)}
    (h : RegularAt f x) (w : n → Col 𝕜) (v : X) :
    AsymptoticField.dirDerivWithin univ v (fun y => f y *ᵥ w) x =
      AsymptoticField.dirDerivWithin univ v f x *ᵥ w := by
  rw [h.cdr.dirDerivWithin_mulVec (RegularAt.const w).cdr,
    dirDerivWithin_const, Matrix.mulVec_zero, add_zero]

theorem RegularAt.dirDerivWithin_const_mulVec {f : X → n → Col 𝕜}
    (h : RegularAt f x) (A : Matrix m n (Col 𝕜)) (v : X) :
    AsymptoticField.dirDerivWithin univ v (fun y => A *ᵥ f y) x =
      A *ᵥ AsymptoticField.dirDerivWithin univ v f x := by
  rw [(RegularAt.const A).cdr.dirDerivWithin_mulVec h.cdr,
    dirDerivWithin_const, Matrix.zero_mulVec, zero_add]

theorem jacobianWithin_mulVec_id {d e : ℕ} (A : Matrix (Fin e) (Fin d) 𝓡) (x : AsymptoticVector d) :
    jacobianWithin univ (fun z => A *ᵥ z) x = A := by
  refine Matrix.mulVec_injective <| funext fun v => ?_
  rw [jacobianWithin_mulVec, RegularAt.id.dirDerivWithin_const_mulVec, dirDerivWithin_id_univ]

theorem RegularAt.dirDerivWithin_of_jacobianWithin {d e : ℕ}
    {f : AsymptoticVector d → AsymptoticVector e} {x : AsymptoticVector d}
    (h : RegularAt f x) (v w : AsymptoticVector d) :
    AsymptoticField.dirDerivWithin univ v (AsymptoticField.jacobianWithin univ f) x *ᵥ w =
      AsymptoticField.dirDerivWithin univ v (AsymptoticField.dirDerivWithin univ w f) x := by
  simpa only [jacobianWithin_mulVec] using (h.cjac.dirDerivWithin_mulVec_const w v).symm

theorem hasDerivWithinAt_cmulVec
    {d e : ℕ} {A : 𝓡 → AsymptoticMatrix d e} {y : 𝓡 → AsymptoticVector e}
    {I : Set 𝓡} {t : 𝓡} {A' : AsymptoticMatrix d e} {y' : AsymptoticVector e}
    (hA : HasDerivWithinAt A A' I t) (hy : HasDerivWithinAt y y' I t) :
    HasDerivWithinAt (fun s => A s *ᵥ y s)
      (A' *ᵥ y t + A t *ᵥ y') I t :=
  ((HasRegularDerivAlongAt.id (x := (A t, y t))
    (v := (A', y'))).fst.mulVec HasRegularDerivAlongAt.id.snd).along
    (γ := fun s => (A s, y s)) (hA.prodMk hy)

end

/-! ## Jacobians -/

section

variable [Scale] {d e : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {x : AsymptoticVector d} (f : AsymptoticVector d → Fin e → E)

theorem jacobianWithin_const_univ (a : Fin e → E) :
    jacobianWithin univ (fun _ => a) x = 0 := by
  ext
  simp [jacobianWithin_apply, dirDerivWithin_const]

theorem jacobianWithin_add_const (a : Fin e → E) :
    jacobianWithin univ (fun y => f y + a) x = jacobianWithin univ f x := by
  ext
  simp only [jacobianWithin_apply, dirDerivWithin_add_const]

theorem jacobianWithin_const_add (a : Fin e → E) :
    jacobianWithin univ (fun y => a + f y) x = jacobianWithin univ f x := by
  ext
  simp only [jacobianWithin_apply, dirDerivWithin_const_add]

theorem jacobianWithin_sub_const (a : Fin e → E) :
    jacobianWithin univ (fun y => f y - a) x = jacobianWithin univ f x := by
  ext
  simp only [jacobianWithin_apply, dirDerivWithin_sub_const]

theorem jacobianWithin_comp_add_right (a : AsymptoticVector d) :
    jacobianWithin univ (fun y => f (y + a)) x = jacobianWithin univ f (x + a) := by
  ext
  simp only [jacobianWithin_apply, dirDerivWithin_comp_add_right]

theorem jacobianWithin_comp_add_left (a : AsymptoticVector d) :
    jacobianWithin univ (fun y => f (a + y)) x = jacobianWithin univ f (a + x) := by
  ext
  simp only [jacobianWithin_apply, dirDerivWithin_comp_add_left]

theorem jacobianWithin_smul_left (a : 𝓡) :
    jacobianWithin univ (fun y => a • f y) x = a • jacobianWithin univ f x := by
  ext
  simp only [Matrix.smul_apply, Pi.smul_apply, jacobianWithin_apply, dirDerivWithin_smul_post]

theorem dirDerivWithin_smul_pre {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (f : X → E) (a : 𝓡) (x v : X) :
    dirDerivWithin univ v (fun y => f (a • y)) x = a • dirDerivWithin univ v f (a • x) := by
  simpa only [zero_add] using dirDerivWithin_on_affine f 0 a x v

theorem jacobianWithin_on_affine (p : AsymptoticVector d) (a : 𝓡) :
    jacobianWithin univ (fun y => f (p + a • y)) x = a • jacobianWithin univ f (p + a • x) := by
  ext
  simp only [Matrix.smul_apply, Pi.smul_apply, jacobianWithin_apply, dirDerivWithin_on_affine]

theorem jacobianWithin_comp_smul (a : 𝓡) :
    jacobianWithin univ (fun y => f (a • y)) x = a • jacobianWithin univ f (a • x) := by
  ext
  simp only [Matrix.smul_apply, Pi.smul_apply, jacobianWithin_apply, dirDerivWithin_smul_pre]

theorem det_jacobianWithin_smul_left (f : AsymptoticVector d → AsymptoticVector d)
    (r : 𝓡) (x : AsymptoticVector d) :
    (jacobianWithin univ (fun u => r • f u) x).det = r ^ d * (jacobianWithin univ f x).det := by
  rw [jacobianWithin_smul_left, Matrix.det_smul, Fintype.card_fin]

theorem det_jacobianWithin_scale (r : 𝓡) (x : AsymptoticVector d) :
    (jacobianWithin univ (fun u => r • u) x).det = r ^ d :=
  (det_jacobianWithin_smul_left id r x).trans (by rw [jacobianWithin_id, Matrix.det_one, mul_one])

theorem jacobianWithin_shift_scale (y : AsymptoticVector d) (r : 𝓡) (x : AsymptoticVector d) :
    jacobianWithin univ (fun u => y + r • u) x = r • 1 := by
  rw [jacobianWithin_const_add, ← jacobianWithin_id x]
  exact jacobianWithin_smul_left id r

theorem det_jacobianWithin_shift_scale (y : AsymptoticVector d) (r : 𝓡) (x : AsymptoticVector d) :
    (jacobianWithin univ (fun u => y + r • u) x).det = r ^ d := by
  rw [jacobianWithin_const_add, det_jacobianWithin_scale]

end

section Secant

variable [Scale] {C : ℝ} {m n : ℕ} [NeZero n]

lemma relative_matrix {A : Matrix (Fin m) (Fin n) 𝓡} {B : Matrix (Fin n) (Fin n) 𝓡}
    (hb : IsUnit B.det) (h : ∀ v, ‖A *ᵥ v‖ ≤ C * ‖B *ᵥ v‖) :
    ‖A * B⁻¹‖ ≤ C := by
  refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun j => ?_
  rw [← Matrix.mulVec_mulVec]
  apply (h _).trans
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hb, Matrix.one_mulVec,
    norm_asymptoticUnitVec, mul_one]

/-- Relative derivative bound from secants. -/
lemma secant_jacobian {x : AsymptoticVector n} {f g : AsymptoticVector n → AsymptoticVector n}
    (hf : DifferentiableAt 𝓡 f x) (hg : DifferentiableAt 𝓡 g x)
    (hd : IsUnit (jacobianWithin univ g x).det)
    (h : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ C * ‖g y - g x‖) :
    ‖jacobianWithin univ f x * (jacobianWithin univ g x)⁻¹‖ ≤ C :=
  relative_matrix hd fun v => by
    simpa only [jacobianWithin_mulVec] using dirDerivWithin_compare_ray_mul hf hg
      ((tendsto_line x v).eventually h)

end Secant

section Slice

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {d e : ℕ} {f : X × AsymptoticVector d → AsymptoticVector e}
  {S : Set (X × AsymptoticVector d)}

theorem RegularOn.jacobianWithin_slice (hf : RegularOn f S) (hs : IsOpen S) :
    RegularOn (fun p => AsymptoticField.jacobianWithin univ (fun y => f (p.1, y)) p.2) S :=
  .of_entry fun i j => (hf.sliceCds_right_open hs [asymptoticUnitVec j]).apply i

theorem RegularAt.jacobianWithin_slice {p : X × AsymptoticVector d} (hf : RegularAt f p) :
    RegularAt (fun z => AsymptoticField.jacobianWithin univ (fun y => f (z.1, y)) z.2) p :=
  hf.localize fun _ hs r => r.jacobianWithin_slice hs

end Slice

section FixedCoord

variable [Scale] {d : ℕ} {f : AsymptoticVector d → AsymptoticVector d}
  {x : AsymptoticVector d} {i : Fin d}
variable (h : RegularAt f x) (fix : ∀ᶠ y in nhds x, f y i = y i)
include h fix

theorem RegularAt.cds_fixed (vs : List (AsymptoticVector d)) :
    AsymptoticField.cds univ vs f x i = AsymptoticField.cds univ vs (fun y => y) x i :=
  (h.cdr.cds_apply _ _).symm.trans
    ((cds_congr_nhds fix _).trans (RegularAt.id.cdr.cds_apply _ _))

theorem RegularAt.dirDerivWithin_fixed (v : AsymptoticVector d) :
    AsymptoticField.dirDerivWithin univ v f x i = v i := by
  have g := h.cds_fixed fix [v]
  rw [cds_singleton, cds_singleton, dirDerivWithin_id uniqueDiffWithinAt_univ] at g
  exact g

theorem RegularAt.jacobianWithin_fixed (v : AsymptoticVector d) :
    (AsymptoticField.jacobianWithin univ f x *ᵥ v) i = v i := by
  rw [jacobianWithin_mulVec]
  exact h.dirDerivWithin_fixed fix v

theorem RegularAt.inverse_fixed (hne : (AsymptoticField.jacobianWithin univ f x).det ≠ 0)
    (v : AsymptoticVector d) :
    ((AsymptoticField.jacobianWithin univ f x)⁻¹ *ᵥ v) i = v i := by
  rw [← h.jacobianWithin_fixed fix ((AsymptoticField.jacobianWithin univ f x)⁻¹ *ᵥ v),
    mulVec_inv _ hne.isUnit]

end FixedCoord

/-!
## Varying parameters of differential operators

The parameter derivative of a spatial derivative is the spatial
derivative of the parameter derivative. Here in `HasRegularDerivAlongAt` form for
directional derivative, divergence, curl and Jacobian.
-/

section
variable [Scale]
variable {P Y E : Type} {P₀ Y₀ E₀ : ℕ → Type}
variable [Model P P₀] [Model Y Y₀] [Model E E₀]
variable [NormedAddCommGroup P] [NormedSpace 𝓡 P] [ModelVectorSpace P P₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable {p : P} {d e : ℕ}

theorem RegularAt.cdat_dirDerivWithin {x : Y} {f : P × Y → E}
    (h : RegularAt f (p, x)) (v : P) (w : Y) :
    HasRegularDerivAlongAt p v (fun q => AsymptoticField.dirDerivWithin univ w (fun y => f (q, y)) x)
      (AsymptoticField.dirDerivWithin univ w
        (fun y => AsymptoticField.dirDerivWithin univ v (fun q => f (q, y)) p) x) where
  reg := (h.reg_cds_right [w]).comp (f := fun q => (q, x)) (.prod .id (.const x))
  eqn := h.dirDerivWithin_swap v w

theorem RegularAt.cdat_cdiv {x : AsymptoticVector d}
    {f : P × AsymptoticVector d → Fin d → E} (h : RegularAt f (p, x)) (v : P) :
    HasRegularDerivAlongAt p v (fun q => AsymptoticField.cdiv univ (fun y => f (q, y)) x)
      (AsymptoticField.cdiv univ
        (fun y => AsymptoticField.dirDerivWithin univ v (fun q => f (q, y)) p) x) :=
  HasRegularDerivAlongAt.sum Finset.univ fun
    i => (h.cdat_dirDerivWithin v (asymptoticUnitVec i)).apply i

theorem RegularAt.cdat_ccurl {x : AsymptoticVector 3}
    {f : P × AsymptoticVector 3 → Fin 3 → E} (h : RegularAt f (p, x)) (v : P) :
    HasRegularDerivAlongAt p v (fun q => AsymptoticField.ccurl univ (fun y => f (q, y)) x)
      (AsymptoticField.ccurl univ
        (fun y => AsymptoticField.dirDerivWithin univ v (fun q => f (q, y)) p) x) :=
  let a i j := ((h.cdat_dirDerivWithin v (asymptoticUnitVec i)).apply j).sub
    ((h.cdat_dirDerivWithin v (asymptoticUnitVec j)).apply i)
  (a 1 2).vecCons ((a 2 0).vecCons ((a 0 1).vecCons .vecEmpty))

theorem RegularAt.cdat_jacobianWithin {x : AsymptoticVector d}
    {f : P × AsymptoticVector d → Fin e → E} (h : RegularAt f (p, x)) (v : P) :
    HasRegularDerivAlongAt p v (fun q => AsymptoticField.jacobianWithin univ (fun y => f (q, y)) x)
      (AsymptoticField.jacobianWithin univ
        (fun y => AsymptoticField.dirDerivWithin univ v (fun q => f (q, y)) p) x) :=
  HasRegularDerivAlongAt.pi fun i => HasRegularDerivAlongAt.pi fun
    j => (h.cdat_dirDerivWithin v (asymptoticUnitVec j)).apply i

end

/-! ## Jacobi's formula -/

open Matrix

section

variable {n : Type} [Fintype n] [DecidableEq n]

variable [Scale]
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {F : X → Matrix n n 𝓡} {s : Set X} {x : X}

theorem dirDerivWithin_detWithin (hs : UniqueDiffWithinAt 𝓡 s x) (hf : DifferentiableWithinAt 𝓡 F s x)
    (v : X) :
    dirDerivWithin s v (fun z => (F z).det) x = ((F x).adjugate * dirDerivWithin s v F x).trace := by
  let D : ContinuousMultilinearMap 𝓡 (fun _ : n => n → 𝓡) 𝓡 :=
    ⟨detRowAlternating.toMultilinearMap,
     (show Continuous (det : Matrix n n 𝓡 → 𝓡) from continuous_id.matrix_det)⟩
  let G := fderivWithin 𝓡 F s x v
  have hD : HasFDerivAt det (D.linearDeriv (F x) : Matrix n n 𝓡 →L[𝓡] 𝓡) (F x) :=
    D.hasFDerivAt (F x)
  change fderivWithin 𝓡 (det ∘ F) _ _ _ = _
  rw [(hD.comp_hasFDerivWithinAt x hf.hasFDerivWithinAt).fderivWithin hs, trace_mul_comm]
  change D.linearDeriv (F x) G = _
  erw [D.linearDeriv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((F x).updateRow i (G i)).det = (G * (F x).adjugate) i i
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  exact dotProduct_comm _ _

theorem dirDerivWithin_det (hf : DifferentiableAt 𝓡 F x) (v : X) :
    dirDerivWithin univ v (fun z => (F z).det) x =
      ((F x).adjugate * dirDerivWithin univ v F x).trace :=
  dirDerivWithin_detWithin uniqueDiffWithinAt_univ hf.differentiableWithinAt v

end

section
variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
variable (A B : Matrix n n R)

lemma trace_adj_mul_left :
    (A.adjugate * (A * B)).trace = A.det * B.trace := by
  rw [← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]

lemma trace_adj_mul_right :
    (A.adjugate * (B * A)).trace = A.det * B.trace := by
  rw [trace_mul_comm, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul,
    mul_one, trace_smul, smul_eq_mul]
end

variable {n : Type} [Fintype n] [DecidableEq n]
variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {F : X → Matrix n n 𝓡} {A : Matrix n n 𝓡} {x v : X}

theorem HasRegularDerivAlongAt.det_advect
    (h : HasRegularDerivAlongAt x v F (A * F x)) (ht : A.trace = 0) :
    HasRegularDerivAlongAt x v (fun y => (F y).det) 0 :=
  ⟨h.reg.det, by rw [dirDerivWithin_det h.reg.diff, h.eqn, trace_adj_mul_right, ht, mul_zero]⟩

theorem HasRegularDerivAlongAt.adjugate_advect (h : HasRegularDerivAlongAt x v F (A * F x))
    (ht : A.trace = 0) (hn : (F x).det ≠ 0) :
    HasRegularDerivAlongAt x v (fun y => (F y).adjugate) (-((F x).adjugate * A)) := by
  have e := ((h.det_advect ht).smul (HasRegularDerivAlongAt.const (1 : Matrix n n 𝓡))).eqn
  simp_rw [← adjugate_mul] at e
  rw [h.reg.adjugate.cdr.dirDerivWithin_matMul h.reg.cdr, h.eqn, zero_smul, smul_zero, add_zero,
    ← Matrix.mul_assoc, ← Matrix.add_mul] at e
  have u := (isUnit_iff_isUnit_det _).mpr hn.isUnit
  exact ⟨h.reg.adjugate, eq_neg_of_add_eq_zero_left (u.mul_left_eq_zero.mp e)⟩

end AsymptoticField

end

end OAI.Analysis
