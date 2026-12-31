module

public import OAI.NumberTheory.Langlands.Bose.Relocate
public import OAI.NumberTheory.Langlands.Bose.Measure
public import OAI.NumberTheory.Langlands.Bose.Label
import OAI.NumberTheory.Langlands.Tensor.Sheet.Product
import OAI.NumberTheory.Langlands.Tensor.BlendOps
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-! # Local rules for labels -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

namespace Stage

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] {L ι : Type} [Finite ι]
  (σ : Stage Space K) (s : Back Space K A)
  (φ : (L → K) →ₐ[K] A) (z : Space) (f : L → ι)

theorem from_label {α : Type} [Countable α] (F : SFormat Space α) (hF : F.fmt = .single z)
    (w : α → L → K)
    (hw : ∀ j l l', f l = f l' → w j l = w j l')
    (hc : ∀ j l, σ.τ.charge (w j l) + F.score j ≤ 0) :
    Under σ.p s (.mk F (fun j => φ (w j))) ((label z f).map φ) := by
  classical
  let := Fintype.ofFinite ι
  let M (j : α) (i : ι) := if h : ∃ l, f l = i then w j h.choose else 0
  have eq (j l) : M j (f l) = w j l := by
    unfold M
    have h : ∃ k, f k = f l := ⟨l, rfl⟩
    rw [dite_eq_left h]
    exact hw _ _ _ h.choose_spec
  rw [label, Sheet.map_mk]
  refine σ.local_under s z rfl hF M (fun _ => Finset.univ) ?_ ?_
  · intro j
    simp_rw [← map_smul φ]
    rw [← map_sum]
    congr 1
    ext l
    simp [eq]
  · intro j i _
    unfold M
    split
    · simpa using hc j _
    · simp

theorem label_del : Under σ.p s 1 ((label z f).map φ) := by
  rw [Sheet.one_def, Sheet.singleton, ← map_one φ]
  exact σ.from_label s φ z f _ (single_triv _) (fun _ => 1) (by simp) (by simp)

theorem label_under {J : Type} [Finite J] (g : L → J)
    (hg : ∀ l l', f l = f l' → g l = g l') :
    Under σ.p s ((label z g).map φ) ((label z f).map φ) := by
  rw [label, Sheet.map_mk]
  refine σ.from_label s φ z f _ rfl _ ?_ ?_
  · intro j l l' e
    have := hg _ _ e
    split_ifs <;> simp_all
  · intro j l; split <;> simp

theorem label_self : Free σ.p s ((label z f).map φ) ((label z f).map φ) := by
  rw [Free, ← Sheet.map_mul_hom]
  conv_lhs => rw [label, Sheet.mk_mul, Sheet.map_mk]
  refine σ.from_label s φ z f _ (single_pair _) _ ?_ ?_
  · intro j l l' e
    simp only [Pi.mul_apply];split_ifs <;> simp_all
  · intro j l; simp; split_ifs <;> simp

theorem label_hull (x : Sheet Space A) :
    Convex ℝ {z | Free σ.p s x ((label z f).map φ)} := by
  intro u hu v hv a b ha hb hab
  apply Free.blend (σ := σ) hu hv ha hb hab
  simp only [label, Sheet.map_mk]
  conv_rhs => rw [show (fun _ : ι => (0:ℝ)) = fun _ => a*0+b*0 by simp]
  exact Sheet.Blend.single ..

theorem label_tap (y : L → K)
    (hy : ∀ l l', f l = f l' → y l = y l')
    (d : ℝ) (hc : ∀ l, σ.τ.charge (y l) ≤ ↑(-d / σ.b)) :
    Taps σ s ((label z f).map φ) (φ y) (z, d) := by
  apply (σ.label_self s φ z f).of_under
  simp only [tap, ← map_pow φ]
  refine σ.from_label s φ z f _ rfl _ (fun n l l' e => ?_) (fun n l => ?_)
  · simp [hy _ _ e]
  · simp only [Pi.pow_apply, SFormat.single_score]
    refine (add_le_add (Taps.charge_pow (hc l) n) le_rfl).trans ?_
    rw [← WithBot.coe_add, neg_div]; simp

variable {I : Type} {J : I → Type} [∀ i, Finite (J i)]

theorem label_pi [Fintype I] (g : ∀ i, L → J i) :
    ∏ i, (label z (g i)).map φ = (label z (fun l i => g i l)).map φ := by
  classical
  simp only [label, Sheet.map_mk, Sheet.prod_mk, ← map_prod φ]
  congr 1
  · ext <;> simp [funext_iff, imp_forall_iff]
  · funext j; congr 1; ext; simp [Finset.prod_ite_zero, funext_iff]

theorem label_compute [Finite I] (g : ∀ i, L → J i)
    {x : Sheet Space A}
    (h : ∀ i, Free σ.p s x ((label z (g i)).map φ))
    (hf : ∀ l l', (∀ i, g i l = g i l') → f l = f l') :
    Free σ.p s x ((label z f).map φ) := by
  let := Fintype.ofFinite I
  apply (Free.finset_prod (fun i (_ : i ∈ Finset.univ) => h i)).of_under
  rw [label_pi]
  exact σ.label_under s φ z _ f (fun l l' e => hf _ _ (congrFun e))

end Stage
end OAI.NumberTheory.Langlands.Bose
