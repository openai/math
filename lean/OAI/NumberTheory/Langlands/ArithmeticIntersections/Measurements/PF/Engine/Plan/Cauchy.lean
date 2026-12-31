module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Nodes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Cauchy

/-!
# Archimedean bill at a node
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan

open Meters Mask Filter
open MvPolynomial

variable {I J W L : Type} {K : GField}

private lemma exp_powers {ι : Type} [Fintype ι] (d : ι → ℝ) (e : ι → ℕ) :
    Real.exp (∑ i, d i * e i) = ∏ i, Real.exp (d i) ^ e i := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, Real.exp_nat_mul]

variable [Fintype I] [Fintype J]

section General

variable [Fintype W]

private lemma cauchy (t : Tape I L ℂ) (l : L) (P : Price I J W L) (Y : I → ℝ)
    (h : ∀ x : Wire I J → ℂ, (∀ w, ‖x w‖ = Real.exp (-P.row w)) →
      (∀ w, ‖eval x (t.power l w)‖ ≤ Real.exp (P.pow w)) ∧
      (∀ s : Request I J W, ‖eval x (t.signal l s)‖ ≤ Real.exp (P.ask s + Sum.elim Y 0 s))) (z) :
    ‖t.coeff l z‖ ≤ Real.exp (P.charge z + ∑ i, Y i * z.ask (.inl i)) := by
  apply le_of_mul_le_mul_right _
    (Real.exp_pos (∑ w, -P.row w * z.row w))
  have hsum : (∑ s : Request I J W, Sum.elim Y 0 s * z.ask s) =
      ∑ i, Y i * z.ask (.inl i) := by simp [Request,Fintype.sum_sum_type]
  conv_lhs =>
    rw [exp_powers]
  rw [← Real.exp_add, show P.charge z + _ + _ =
      (∑ s, (P.ask s + Sum.elim Y 0 s) * z.ask s) + ∑ w, P.pow w * z.pow w by
    simp only [Price.charge, add_mul, Finset.sum_add_distrib, hsum, neg_mul, Finset.sum_neg_distrib]
    ring]
  refine Cauchy.coeff_le (t.poly l z) (fun w => Real.exp (-P.row w))
    (fun _ => (Real.exp_pos _).le) _ ?_ (Finsupp.equivFunOnFinite.symm z.row)
  intro x hx
  rw [Real.exp_add, exp_powers, exp_powers]
  simp only [Tape.poly, map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow]
  gcongr
  · exact (h _ hx).2 _
  · exact (h _ hx).1 _

end General

namespace Valid

variable {p : Plan I J W L K} (hp : p.Valid) {σ : K →+* ℂ} {x : Wire I J → ℂ}

include hp in
private lemma diskV (l)
    (hcut : ∀ i s, ‖x (i,s,none)‖ = Real.exp (p.o.D i σ - p.C))
    (hstrip : ∀ i s j, ‖x (i,s,some j)‖ = Real.exp (p.o.D i σ - p.T i s j))
    (i) :
    ‖eval x ((p.tape.map σ).V J l i) - σ (p.y i l)‖ ≤ p.o.radius σ i := by
  have he : eval x ((p.tape.map σ).V J l i) - σ (p.y i l) =
      x (i,true,none) + x (i,false,none) - ∑ s, ∑ j, x (i,s,some j) := by
    simp only [Tape.V, Tape.Z, map_sub, map_sum, map_add, eval_X, eval_C,
      Tape.map_y, tape]
    abel
  rw [he]
  calc
    _ ≤ (‖x (i,true,none)‖ + ‖x (i,false,none)‖) + ∑ s, ∑ j, ‖x (i,s,some j)‖ :=
      (norm_sub_le ..).trans (add_le_add (norm_add_le ..)
        ((norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ => norm_sum_le ..)))
    _ = Real.exp (p.o.D i σ) * (2 * Real.exp (-p.C) + ∑ s, ∑ j, Real.exp (-p.T i s j)) := by
      simp only [hcut,hstrip, sub_eq_add_neg, Real.exp_add, ← Finset.mul_sum]
      ring
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hp.disk i) (Real.exp_pos _).le


include hp
variable (σ)

lemma coeff_bound [Fintype W] (l) (z : Powers I J W) (B k n) :
    ‖σ (p.tape.coeff l z)‖ ≤ Real.exp ((p.price B k n (.arch σ)).charge z +
      ∑ i, (p.o.n i * p.o.Y i σ l) * z.ask (.inl i)) := by
  rw [Tape.map_coeff]
  apply cauchy _ _ _ (fun i => p.o.n i * p.o.Y i σ l)
  intro x hx
  have hcut (i s) : ‖x (i,s,none)‖ = Real.exp (p.o.D i σ - p.C) := by
    rw [hx]
    congr 1
    simp only [price, Config.price, config, stage, scale, Plan.offset, tilt, Config.span]
    ring
  have hstrip (i s j) : ‖x (i,s,some j)‖ = Real.exp (p.o.D i σ - p.T i s j) := by
    rw [hx]
    congr 1
    simp only [price, Config.price, config, stage, scale, Plan.offset, tilt, Config.span]
    ring
  constructor
  · rintro ⟨i,s,_|j⟩
    · rw [Tape.power, map_add, eval_X, eval_C, Tape.map_y]
      refine (norm_add_le ..).trans ?_
      rw [hcut]
      refine (add_le_add (Real.exp_le_exp.mpr (sub_le_self _ hp.C_nonneg)) le_rfl).trans ?_
      simpa [price, Config.price, config, stage, scale, Plan.offset, tilt, Config.span, tape]
        using hp.power σ i l
    · rw [Tape.power, eval_X, hstrip]
      simp [price, Config.price, config, stage, scale, Plan.offset, tilt, Config.span]
  · rintro (i|⟨i,s,j,o⟩)
    · rw [Tape.signal, Tape.eval_special]
      refine (hp.quoteOK.disk.bound σ l _ (hp.diskV l hcut hstrip) i).trans ?_
      simp [price, Config.price, config, stage, scale, Plan.offset, tilt, mul_add]

    · rw [Tape.signal, eval_X, hstrip]
      rcases o with _|(_|_) <;>
        simp [price, Config.price, config, stage, scale, Plan.offset, tilt]

variable [Fintype W] [Finite L] {s : OC.Scale}

lemma arch (f : Oscillator.Frame s) (B k n) (d : Layout I J W) :
    ∀ᶠ z in s.U, ∀ l u b a, ‖σ (d.matrix f (step k) p.tape l u z b a)‖ ≤
      Real.exp ((p.bill f B k n d σ).total u z b a * f.k z) := by
  filter_upwards [d.total_eventually (L := L) f (step k),
    f.cast_len (step k)] with z hz hlen
  intro l u b a
  unfold Layout.matrix
  split
  case isFalse =>
    rw [map_zero, norm_zero]; exact (Real.exp_pos _).le
  rename_i h
  let P := p.price B k n (.arch σ)
  let Z := d.powers f (step k) u.2.2 z b a
  have hk : 0 < (f.k z : ℝ) := by exact_mod_cast f.k_pos z
  refine (hp.coeff_bound σ l Z B k n).trans (Real.exp_le_exp.mpr ?_)
  change P.charge Z + _ ≤ d.total f (step k) P _ _ _ _ * _
  rw [hz, add_assoc, add_mul, div_mul_cancel₀ _ hk.ne', h.1]
  refine add_le_add le_rfl ?_
  let v i := (u.2.2 (.inl i)).val
  change (∑ i, _) ≤ ((∑ i, p.o.A i * p.o.b i σ l) +
    ∑ i, - -p.curve σ i (p.rate k i * v i)) * (f.k z : ℝ)
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_

  have eq : p.o.n i * p.o.Y i σ l * Z.ask (.inl i) =
      (p.rate k i * v i * p.o.Y i σ l) * f.k z := by
    change _ * ((f.len (step k) z * v i : ℕ) : ℝ) = _
    rw [Nat.cast_mul, hlen]
    unfold rate
    ring
  rw [neg_neg, eq]
  refine mul_le_mul_of_nonneg_right ?_ hk.le
  rw [← sub_le_iff_le_add']
  exact Psi.le_env _ (fun l => p.o.A i * p.o.b i σ l) _ l

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan
