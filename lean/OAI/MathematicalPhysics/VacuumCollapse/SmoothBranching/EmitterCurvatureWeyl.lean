module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.EmitterHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Weyl formulation of emitter winding

In Einstein regions the pair of quadratic Weyl invariants differs
from the Riemann pair by a constant translation. Thus our winding
conclusion, which allows arbitrary constant offsets, includes
the Weyl formulation of the Signed Curvature Theorem (Ap). This
includes the anti-de Sitter case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

attribute [local instance] SmoothBranching.makeCurvatureAPI

namespace Curvature
open scoped TensorRing.Gen

/-!
For the pointwise calculation both invariants are quadratic forms,
with weight `f` on the first index pair. The weight is either two inverse
metrics or proportional to epsilon. Put
`unit g` = Riemann of sectional curvature 1.
Then raising its second pair gives a delta expression. Thus pairing any
curvature R with it gives, in the first case, twice the scalar trace of R;
in the second case, 0 by Bianchi.
-/

private def unit (g : Mat 4 4) : T4 4 :=
  fun i j k l => g i k * g j l - g i l * g j k

private def form (g : Mat 4 4) (f r s : T4 4) : ℝ :=
  contract (fun i j k l => ∑ a, ∑ b, f i j a b * r a b k l) (raise g (swapped s))

private def gg (g : Mat 4 4) : T4 4 :=
  fun i j a b => g⁻¹ i a * g⁻¹ j b

variable {g : Mat 4 4} {f r s : T4 4}

private lemma form_swap (hg : g.IsSymm) (hf : swapped f = f) :
    form g f r s = form g f s r := by
  have e (i j a b) : f a b i j = f i j a b := by
    change swapped f i j a b = _; rw [hf]
  unfold form contract raise swapped
  tensor_ring! [hg.inv.apply, e]

private lemma form_add (t : T4 4) (c : ℝ) :
    form g f r (s + c • t) = form g f r s + c * form g f r t := by
  simp only [form, contract, raise, swapped, Pi.add_apply, Pi.smul_apply]
  tensor_ring

private lemma form_unit (hg : g.IsSymm) (hd : g.det ≠ 0)
    (hr : ∀ i j k l, r i j k l = -r i j l k) :
    form g f r (unit g) = 2 * contract f r := by
  unfold form contract raise swapped unit
  tensor_ring! [hg.apply, hg.inv.apply, inv_mul_delta hd, hr]

private lemma diff (hg : g.IsSymm) (hd : g.det ≠ 0) (hf : swapped f = f)
    (hr : ∀ i j k l, r i j k l = -r i j l k)
    (hs : ∀ i j k l, s i j k l = -s i j l k)
    {c : ℝ} (he : r = s + c • unit g) :
    form g f r r = form g f s s + 2 * c * (contract f r + contract f s) := by
  have h (t : T4 4) : form g f t r = form g f t s + c * form g f t (unit g) := by
    rw [he, form_add]
  rw [h r, form_swap hg hf (s := s), h s, form_unit hg hd hr, form_unit hg hd hs]
  ring

private lemma epsilon_even (i j k l a b c d : Fin 4)
    (u v w t : Fin 4) (h₁ : u ≠ v) (h₂ : w ≠ t)
    (e : ![a, b, c, d] = ![i, j, k, l] ∘ (Equiv.swap u v * Equiv.swap w t)) :
    epsilon a b c d = epsilon i j k l := by
  rw [epsilon, e, ← Function.comp_id id, ← Matrix.submatrix_submatrix,
    Matrix.det_permute, map_mul, Equiv.Perm.sign_swap h₁, Equiv.Perm.sign_swap h₂,
    neg_mul_neg, mul_one, Units.val_one, Int.cast_one, one_mul]
  rfl

private lemma eps_symm : swapped epsilon = epsilon := by
  funext i j k l
  refine epsilon_even i j k l k l i j 0 2 1 3 (by decide) (by decide) ?_
  funext a
  fin_cases a <;> rfl

private lemma eps_zero (hr : ∀ i j k l, r i j k l + r i k l j + r i l j k = 0) :
    contract epsilon r = 0 := by
  have cyc (i j a b : Fin 4) : epsilon j b a i = epsilon i j a b := by
    refine epsilon_even _ _ _ _ _ _ _ _ 0 1 1 3 (by decide) (by decide) ?_
    funext k
    fin_cases k <;> rfl
  calc
    contract epsilon r =
        (∑ i, ∑ j, ∑ a, ∑ b, epsilon i j a b * (r a b i j + r a i j b + r a j b i)) / 3 := by
      unfold contract
      tensor_ring [cyc]
    _ = 0 := by simp [hr]

private lemma p_form : p g r = (-(Real.sqrt |g.det|)⁻¹ / 2) * form g epsilon r r := by
  unfold p form contract dual
  tensor_ring

variable {G : V 4 → Mat 4 4} {x : V 4} {Λ : ℝ}

open Coord in
theorem invariants (hm : IsMetricAt 2 G x) (he : ricci G x = Λ • G x) :
    K G x = k (G x) (weyl G x) + 8 * Λ ^ 2 / 3 ∧ P G x = p (G x) (weyl G x) := by
  have split : riemann G x = weyl G x + (Λ / 3) • unit (G x) := by
    rw [weyl, (hm.schouten_eq_iff Λ).mpr he, kulkarni_smul]
    funext i j k l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, kulkarni, unit]
    tensor_ring
  constructor
  · have hg : swapped (gg (G x)) = gg (G x) := by
      funext i j k l
      unfold swapped gg
      rw [hm.isSymm.inv.apply i k, hm.isSymm.inv.apply j l]
    have tr (j l : Fin 4) : (∑ k, ∑ i, (G x)⁻¹ k i * riemann G x i j k l) = Λ * G x j l := by
      rw [← ricci_eq hm.det_ne, he]
      rfl
    have h := diff hm.isSymm hm.det_ne hg hm.riemann_skew_right hm.weyl_skew_right split
    refine h.trans (congrArg (form _ _ _ _ + ·) ?_)
    unfold contract gg
    tensor_ring! [tr, hm.trace_weyl, hm.isSymm.apply, hm.isSymm.inv.apply,
      inv_mul_delta hm.det_ne]
  · rw [P, p_form, p_form, diff hm.isSymm hm.det_ne eps_symm
      hm.riemann_skew_right hm.weyl_skew_right split,
      eps_zero hm.bianchi, eps_zero hm.weyl_bianchi, add_zero, mul_zero, add_zero]

end Curvature

namespace Lor

open Set Coord Curvature Emitter

variable {M : Mfd 4}

/-- Weyl counterpart of `Lor.curvaturePair`, evaluated as there
in a chart that specifies orientation. -/
def weylPair (g : Lor M) (e : OpenPartialHomeomorph M (V 4)) (x : M) : ℂ :=
  let h := (g.inChart e).mat
  let w := weyl h (e x)
  ⟨k (h (e x)) w, p (h (e x)) w⟩

variable {g : Lor M} {a : ℝ} {Λ : ℝ} {U : Set M}

theorem weylPair_eq {e : OpenPartialHomeomorph M (V 4)} {x : M}
    (hg : M.IsMetricAt 2 g.mat x) (he : M.ricci g.mat x = Λ • g.mat x)
    (hc : IsChart M 3 e) (hx : x ∈ e.source) :
    g.weylPair e x = g.curvaturePair e x - ((8 * Λ ^ 2 / 3 : ℝ) : ℂ) := by
  have E : ricci (M.inChart g.mat e) (e x) = Λ • M.inChart g.mat e (e x) := by
    rw [hg.ricci_inChart (hc.of_le (by decide)) hx (hc.symm_cdAt (e.map_source hx))]
    simp only [Mfd.inChart, Mfd.pullback, e.left_inv hx, he, smul_pull]
  obtain ⟨hk, hp⟩ := invariants (hg.inChart hc hx) E
  apply Complex.ext
  · simpa only [weylPair, curvaturePair, Complex.sub_re, Complex.ofReal_re] using!
      (eq_sub_of_add_eq hk.symm)
  · simpa only [weylPair, curvaturePair, Complex.sub_im, Complex.ofReal_im, sub_zero] using!
      hp.symm

private theorem congr_spins {f g : ℝ → ℂ} (hf : Spins f a)
    (he : EqOn g f (Ioo a 0)) : Spins g a := by
  intro b hb B hB
  obtain ⟨u, v, hu, hbu, hlt, hv, hm, hs⟩ := hf b hb B hB
  have sub := Icc_subset_Ioo hu hv
  refine ⟨u, v, hu, hbu, hlt, hv, ?_, ?_⟩
  · intro t ht
    rw [he (sub ht)]
    exact hm t ht
  · intro z hz
    obtain ⟨t, ht, e⟩ := hs z hz
    exact ⟨t, ht, by rw [he (sub ht), e]⟩

theorem IsEmitter.spins_weyl {massive : Bool} {γ : ℝ → Tangent M}
    (h : g.IsEmitter U true massive a γ)
    (hg : g.Regular 2 U) (he : ∀ x ∈ U, M.ricci g.mat x = Λ • g.mat x) :
    ∃ e, IsChart M 3 e ∧ MapsTo (fun t => (γ t).base) (Ioo a 0) e.source ∧
      Spins (fun t => g.weylPair e (γ t).base) a := by
  obtain ⟨e, hc, hm, hs⟩ := h.winds rfl
  refine ⟨e, hc, hm, congr_spins (hs ((8 * Λ ^ 2 / 3 : ℝ) : ℂ)) ?_⟩
  intro t ht
  have hx := h.mem t ht
  exact weylPair_eq (hg.isMetricAt hx) (he _ hx) hc (hm ht)

end Lor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
