module

public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.Analysis.AsymptoticField.Point

/-!
# Vanishing order calculus

`FlatAt n f x` means `f` is regular and all derivatives of order
strictly below `n` vanish. We use "flat" in this finite-order sense.

The derivative of order n is then principal: it tensors with regular
coefficients at no cost in derivatives of the coefficients. E.g., given
multiplication on the left by a regular scalar function, `left_smul`
says order n is preserved; `top_left_smul` computes the n-th derivative
of the product. Similarly multiplication on the right, and similarly
for dot product and matrix-vector product.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

public section
namespace AsymptoticField
open Set Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Regular, derivatives of order less than `n` vanishing. -/
structure FlatAt (n : ℕ) (f : X → E) (x : X) : Prop where
  reg : RegularAt f x
  van : ∀ ds : List X, ds.length < n → cds univ ds f x = 0

namespace FlatAt

variable {n m : ℕ} {x : X}

section
variable {f g : X → E}

lemma zero (hf : RegularAt f x) : FlatAt 0 f x := ⟨hf, fun _ h => by omega⟩

lemma one (hf : RegularAt f x) (h : f x = 0) : FlatAt 1 f x := by
  refine ⟨hf, fun ds hds => ?_⟩
  cases ds with
  | nil => exact h
  | cons => simp at hds

lemma val (hf : FlatAt n f x) (hn : 0 < n) : f x = 0 := hf.van [] hn

lemma mono (hf : FlatAt n f x) (h : m ≤ n) : FlatAt m f x :=
  ⟨hf.reg, fun ds hds => hf.van ds (hds.trans_le h)⟩

lemma lower (hf : FlatAt n f x) (d : X) : FlatAt (n - 1) (dirDerivWithin univ d f) x :=
  ⟨hf.reg.cd _, fun ds hds => by
    rw [← cds_singleton, ← cds_append]
    exact hf.van _ (by rw [List.length_append, List.length_singleton]; omega)⟩

lemma congr (hf : FlatAt n f x) (h : f =ᶠ[𝓝 x] g) : FlatAt n g x :=
  ⟨hf.reg.congr h.symm, fun ds hds => by rw [← cds_congr_nhds h, hf.van ds hds]⟩

variable [ModelVectorSpace E E₀]

lemma add (hf : FlatAt n f x) (hg : FlatAt n g x) :
    FlatAt n (fun y => f y + g y) x :=
  ⟨hf.reg.add hg.reg, fun ds hds => by
    rw [hf.reg.cdr.cds_add hg.reg.cdr, hf.van ds hds, hg.van ds hds, add_zero]⟩

lemma sub (hf : FlatAt n f x) (hg : FlatAt n g x) :
    FlatAt n (fun y => f y - g y) x :=
  ⟨hf.reg.sub hg.reg, fun ds hds => by
    rw [hf.reg.cdr.cds_sub hg.reg.cdr, hf.van ds hds, hg.van ds hds, sub_self]⟩

lemma neg (hf : FlatAt n f x) :
    FlatAt n (fun y => -f y) x :=
  ⟨hf.reg.neg, fun ds hds => by rw [hf.reg.cdr.cds_neg, hf.van ds hds, neg_zero]⟩

lemma sum {ι : Type} {s : Finset ι} {z : ι → X → E}
    (h : ∀ i ∈ s, FlatAt n (z i) x) :
    FlatAt n (fun y => ∑ i ∈ s, z i y) x :=
  ⟨RegularAt.sum fun i hi => (h i hi).reg, fun ds hds =>
    (cds_sum (fun i hi => (h i hi).reg.cdr) ds).trans
      (Finset.sum_eq_zero fun i hi => (h i hi).van ds hds)⟩

end

section
variable {f : X → 𝓡} {g : X → E} [ModelVectorSpace E E₀]

lemma _root_.OAI.Analysis.AsymptoticField.RegularAt.cds_smul_append
    (hf : RegularAt f x) (hg : RegularAt g x) (ds : List X) (d) :
    cds univ (ds ++ [d]) (fun y => f y • g y) x =
      cds univ ds (fun y => dirDerivWithin univ d f y • g y) x +
      cds univ ds (fun y => f y • dirDerivWithin univ d g y) x := by
  have h : dirDerivWithin univ d (fun y => f y • g y) =ᶠ[𝓝 x]
      fun y => dirDerivWithin univ d f y • g y + f y • dirDerivWithin univ d g y := by
    filter_upwards [hf.eventually, hg.eventually] with y hf hg
    exact hf.cdr.dirDerivWithin_smul hg.cdr d
  rw [cds_append, cds_singleton, cds_congr_nhds h,
    ((hf.cd d).smul hg).cdr.cds_add (hf.smul (hg.cd d)).cdr]

lemma smul (hf : FlatAt n f x) (hg : FlatAt m g x) :
    FlatAt (n + m) (fun y => f y • g y) x := by
  refine ⟨hf.reg.smul hg.reg, fun ds hds => ?_⟩
  induction ds using List.reverseRecOn generalizing n m f g with
  | nil =>
    rcases show 0 < n ∨ 0 < m by simp only [List.length_nil] at hds; omega with h | h
    · rw [cds_nil, hf.val h, zero_smul]
    · rw [cds_nil, hg.val h, smul_zero]
  | append_singleton ds d ih =>
    rw [List.length_append, List.length_singleton] at hds
    rw [hf.reg.cds_smul_append hg.reg,
      ih (hf.lower d) hg (by omega), ih hf (hg.lower d) (by omega), add_zero]

lemma left_smul (hg : FlatAt n g x) (hf : RegularAt f x) :
    FlatAt n (fun y => f y • g y) x := by
  simpa using (zero hf).smul hg

lemma right_smul (hf : FlatAt n f x) (hg : RegularAt g x) :
    FlatAt n (fun y => f y • g y) x :=
  hf.smul (zero hg)

lemma top_left_smul (hg : FlatAt n g x) (hf : RegularAt f x)
    {ds : List X} (hd : ds.length ≤ n) :
    cds univ ds (fun y => f y • g y) x = f x • cds univ ds g x := by
  induction ds using List.reverseRecOn generalizing n g with
  | nil => rfl
  | append_singleton ds d ih =>
    rw [List.length_append, List.length_singleton] at hd
    rw [hf.cds_smul_append hg.reg,
      (hg.left_smul (hf.cd d)).van ds (by omega),
      ih (hg.lower d) (by omega), zero_add, cds_append, cds_singleton]

lemma top_right_smul (hf : FlatAt n f x) (hg : RegularAt g x)
    {ds : List X} (hd : ds.length ≤ n) :
    cds univ ds (fun y => f y • g y) x = cds univ ds f x • g x := by
  induction ds using List.reverseRecOn generalizing n f with
  | nil => rfl
  | append_singleton ds d ih =>
    rw [List.length_append, List.length_singleton] at hd
    rw [hf.reg.cds_smul_append hg,
      (hf.right_smul (hg.cd d)).van ds (by omega),
      ih (hf.lower d) (by omega), add_zero, cds_append, cds_singleton]

end

section
variable {f g : X → 𝓡}

lemma mul (hf : FlatAt n f x) (hg : FlatAt m g x) :
    FlatAt (n + m) (fun y => f y * g y) x :=
  hf.smul hg

lemma left_mul (hf : FlatAt n f x) (hg : RegularAt g x) :
    FlatAt n (fun y => g y * f y) x :=
  hf.left_smul hg

lemma pow_one (hf : FlatAt 1 f x) (j : ℕ) :
    FlatAt j (fun y => f y ^ j) x := by
  induction j with
  | zero => simpa only [pow_zero] using zero (x := x) (.const (1 : 𝓡))
  | succ j h => simpa only [pow_succ] using h.mul hf

end

section
variable {ι : Type} [Fintype ι] {f : X → ι → E}

lemma apply (hf : FlatAt n f x) (i : ι) :
    FlatAt n (fun y => f y i) x :=
  ⟨hf.reg.apply i, fun ds hd => by rw [hf.reg.cdr.cds_apply, hf.van ds hd]; rfl⟩

lemma pi (h : ∀ i, FlatAt n (fun y => f y i) x) : FlatAt n f x := by
  have r : RegularAt f x := .pi fun i => (h i).reg
  exact ⟨r, fun ds hd => funext fun i => (r.cdr.cds_apply i ds).symm.trans ((h i).van ds hd)⟩

variable {κ : Type} [Fintype κ] {A : X → Matrix ι κ E}

lemma rows (h : FlatAt n A x) : FlatAt n (fun y i => A y i) x :=
  h

lemma of_rows (h : FlatAt n (fun y i => A y i) x) : FlatAt n A x :=
  h

end

section
variable {d : ℕ} {x : AsymptoticVector d} [ModelVectorSpace E E₀]

lemma clap {f : AsymptoticVector d → E} (h : FlatAt n f x) :
    FlatAt (n - 2) (clap univ f) x :=
  sum fun _ _ => (h.lower _).lower _

lemma cdiv {f : AsymptoticVector d → Fin d → E} (h : FlatAt n f x) :
    FlatAt (n - 1) (cdiv univ f) x :=
  sum fun _ _ => (h.lower _).apply _

end

section
variable {ι : Type} [Fintype ι] {u v : X → ι → 𝓡}

lemma left_dot (hv : FlatAt n v x) (hu : RegularAt u x) :
    FlatAt n (fun y => u y ⬝ᵥ v y) x :=
  sum fun _ _ => (hv.apply _).left_mul (hu.apply _)

lemma right_dot (hu : FlatAt n u x) (hv : RegularAt v x) :
    FlatAt n (fun y => u y ⬝ᵥ v y) x :=
  sum fun _ _ => (hu.apply _).right_smul (hv.apply _)

lemma top_left_dot (hv : FlatAt n v x) (hu : RegularAt u x)
    {ds : List X} (hd : ds.length ≤ n) :
    cds univ ds (fun y => u y ⬝ᵥ v y) x = u x ⬝ᵥ cds univ ds v x := by
  unfold dotProduct
  rw [cds_sum (fun i _ => ((hu.apply i).mul (hv.reg.apply i)).cdr)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hv.reg.cdr.cds_apply]
  exact (hv.apply i).top_left_smul (hu.apply i) hd

lemma top_right_dot (hu : FlatAt n u x) (hv : RegularAt v x)
    {ds : List X} (hd : ds.length ≤ n) :
    cds univ ds (fun y => u y ⬝ᵥ v y) x = cds univ ds u x ⬝ᵥ v x := by
  rw [show (fun y => u y ⬝ᵥ v y) = fun y => v y ⬝ᵥ u y from funext fun _ => dotProduct_comm ..,
    hu.top_left_dot hv hd, dotProduct_comm]

variable {κ : Type} [Fintype κ] {A : X → Matrix κ ι 𝓡}

lemma left_mulVec (hv : FlatAt n v x) (hA : RegularAt A x) :
    FlatAt n (fun y => A y *ᵥ v y) x :=
  pi fun i => hv.left_dot (hA.rowApply i)

lemma right_mulVec (hA : FlatAt n A x) (hv : RegularAt v x) :
    FlatAt n (fun y => A y *ᵥ v y) x :=
  pi fun i => (hA.rows.apply i).right_dot hv

lemma top_left_mulVec (hv : FlatAt n v x) (hA : RegularAt A x)
    {ds : List X} (hd : ds.length ≤ n) :
    cds univ ds (fun y => A y *ᵥ v y) x = A x *ᵥ cds univ ds v x :=
  funext fun i => ((hv.left_mulVec hA).reg.cdr.cds_apply i ds).symm.trans
    (hv.top_left_dot (hA.rowApply i) hd)

lemma top_right_mulVec (hA : FlatAt n A x) (hv : RegularAt v x)
    {ds : List X} (hd : ds.length ≤ n) :
    cds univ ds (fun y => A y *ᵥ v y) x = cds univ ds A x *ᵥ v x := by
  funext i
  rw [← (hA.right_mulVec hv).reg.cdr.cds_apply, Matrix.mulVec,
    ← hA.reg.cdr.cds_rowApply]
  exact (hA.rows.apply i).top_right_dot hv hd

end

end FlatAt
end AsymptoticField

end

end OAI.Analysis
