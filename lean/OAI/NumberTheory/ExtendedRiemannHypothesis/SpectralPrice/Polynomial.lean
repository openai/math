module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels
import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomial degeneration for TensorRate prices

Given a polynomial curve of tensors, if the tensors away from 0 come from
one tensor by local maps, the tensor at 0 also cannot cost more. This is
the special case of Zariski degeneration needed for `t:margdeg`. Interpolate
the nth tensor power from a polynomial number of nodes. The ordinary sum
inequality charges for the number of nodes logarithmically, hence costing
only o(n).
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter

variable {K S X : Type} [Field K]

/-- Tensor power interpolation identity. -/
private theorem interpolate {I : Type} [Fintype I] [DecidableEq I]
    (v : I → K) (hv : Function.Injective v)
    (f : X → Polynomial K)
    (D : ℕ) (hd : ∀ x, (f x).natDegree ≤ D)
    (n : ℕ) (hn : n * D < Fintype.card I) :
    tpow (fun x => (f x).eval 0) n =
      ∑ i : I, fun y => tpow (fun x => (f x).eval (v i)) n y *
        (Lagrange.basis Finset.univ v i).eval 0 := by
  funext y
  let p := ∏ j, f (y j)
  have hpd : p.natDegree ≤ n * D := by
    calc
      _ ≤ ∑ j, (f (y j)).natDegree := Polynomial.natDegree_prod_le ..
      _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun _ _ => hd _)
      _ = _ := by simp
  have hp : p.degree < (Finset.univ : Finset I).card := by
    apply Polynomial.degree_le_natDegree.trans_lt
    rw [Finset.card_univ]
    exact_mod_cast hpd.trans_lt hn
  have e := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hv.injOn hp)
  simpa only [p, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, tpow_apply, Finset.sum_apply] using e

/-- Polynomial degeneration cannot increase price. -/
public theorem polynomial_curve [Finite X]
    (p : Price K S) (u : Obj K S) (M : Layout S X) (f : X → Polynomial K)
    (hf : {t | u.Res (Raw.of M (fun x => (f x).eval t)).obj}.Infinite)
    (hz : (Raw.of M (fun x => (f x).eval 0)).obj ≠ 0) :
    u ≠ 0 ∧ p (Raw.of M (fun x => (f x).eval 0)).obj ≤ p u := by
  classical
  let := Fintype.ofFinite X
  let O := M.finite_supp.toFinset
  let g := (Subtype.val : O → S)
  let w := p.width g
  have hw : 0 ≤ w := p.width_nonneg _
  let r (t : K) := Raw.of M (fun x => (f x).eval t)
  suffices h : ∀ ε > (0 : ℝ), u ≠ 0 ∧ p (r 0).obj ≤ p u + w * ε by
    refine ⟨(h 1 one_pos).1, le_of_forall_pos_le_add fun ε he => ?_⟩
    refine ((h (ε / (w + 1)) (by positivity)).2.trans ?_)
    gcongr
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  intro ε he
  let D := Finset.univ.sup (fun x => (f x).natDegree)
  obtain ⟨n, hn, hbits⟩ :=
    ((eventually_gt_atTop D).and (eventually_bits_types (Fin 2) he)).exists
  have hn' : 0 < n := Nat.zero_le D |>.trans_lt hn
  let I := Fin 2 → Fin (n + 1)
  obtain ⟨v, hv, hres⟩ : ∃ v : I → K, Function.Injective v ∧ ∀ i, u.Res (r (v i)).obj := by
    obtain ⟨a, ha⟩ := Countable.exists_injective_nat I
    let e := Set.Infinite.natEmbedding _ hf
    exact ⟨Subtype.val ∘ e ∘ a, Subtype.val_injective.comp (e.injective.comp ha),
      fun i => (e (a i)).property⟩
  let m (i : I) := (Lagrange.basis Finset.univ v i).eval 0
  let t (i : I) (y : Fin n → X) := tpow (fun x => (f x).eval (v i)) n y * m i
  have e : (Raw.of (M.pow n) (∑ i, t i)).obj = (r 0).obj ^ n := by
    have hsize : n * D < Fintype.card I := by
      simp only [I, Fintype.card_fun, Fintype.card_fin]
      nlinarith
    rw [show ∑ i, t i = _ from (interpolate v hv f D
      (fun x => Finset.le_sup (f := fun x => (f x).natDegree) (Finset.mem_univ x)) n hsize).symm]
    exact (r 0).power_obj n
  have hs : (M.pow n).supp ⊆ Set.range g :=
    (M.supp_pow n).trans (by simp [g, O])
  obtain ⟨i, hi, hp⟩ := p.sum_hit _ t g hs (e.symm ▸ pow_ne_zero _ hz)
  have hri : (u ^ n).Res (Raw.of (M.pow n) (t i)).obj := by
    apply ((hres i).pow n).trans
    rw [← Raw.power_obj]
    exact Obj.res_obj.mpr (Layout.res_mul _ ((M.pow n).pure_const (m i)))
  refine ⟨fun h => hri.ne hi (by rw [h, zero_pow hn'.ne']), ?_⟩
  rw [e, p.pow] at hp
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
  rw [mul_add, ← p.pow u, mul_comm _ (w * ε), mul_assoc]
  exact hp.trans (add_le_add (p.res hri) (mul_le_mul_of_nonneg_left hbits hw))

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice
