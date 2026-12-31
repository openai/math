module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Plot
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMixed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Bigraded Taylor coefficients

Arithmetic of ticks (bidegrees whose second coordinate is 0 or 1).
At such ticks, Taylor coefficients at the origin enjoy the expected
product, differentiation, rescaling rules. The key lemma is diagonal
substitution `plotCoeff_diag`: by induction, peeling off one derivative
(`plotCoeff_step`), counting splittings of the bidegree. From that we
deduce Leibniz, and it will figure in smooth substitution as well.

We use only `CAt` hypotheses (often all orders, `CAt ⊤`); e.g., to commute
a parameter derivative with coefficient extraction it also suffices to
have joint smoothness at one point, without smoothness on an open set.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Focus
open Filter Topology

open scoped Accelerate FastAdditive

local notation "P" => (ℝ × ℝ)

/-! ### Tick arithmetic -/

namespace Tick
abbrev Dir := Unit ⊕ Unit

def unit : Dir → Tick
  | .inl _ => ⟨1, false⟩
  | .inr _ => ⟨0, true⟩

def count (x : Tick) : Dir → ℕ
  | .inl _ => x.n
  | .inr _ => x.δ.toNat

/-- Complement in a tick. -/
def less (x y : Tick) : Tick :=
  ⟨x.n - y.n, x.δ && !y.δ⟩

variable {w x y z t : Tick} {d : Dir}

theorem unit_ne (d : Dir) : unit d ≠ 0 := by
  rcases d with (_ | _) <;> simp only [unit] <;> decide

theorem mix_less (h : x ≤ z) : Mix x (less z x) z := by
  constructor
  · exact Nat.add_sub_of_le h.1
  · have := h.2
    simp only [less]
    revert this
    cases x.δ <;> cases z.δ <;> decide

theorem Mix.unique_right (h : Mix x y z) (g : Mix x w z) : y = w :=
  ext' (Nat.add_left_cancel (h.n.trans g.n.symm)) (Nat.add_left_cancel (h.d.trans g.d.symm))

theorem Mix.less_eq (h : Mix x y z) : less z x = y :=
  (mix_less h.le_left).unique_right h

theorem Mix.weaken (h : Mix x y z) (hw : w ≤ y) : Mix x w (joint x w) :=
  mix_joint ((Nat.add_le_add_left (le_toNat.mp hw).2 _).trans
    (h.d.trans_le z.δ.toNat_le))

theorem Mix.weaken_le (h : Mix x y z) (hw : w ≤ y) : joint x w ≤ z := by
  rw [le_toNat, ← (h.weaken hw).n, ← (h.weaken hw).d, ← h.n, ← h.d]
  exact ⟨Nat.add_le_add_left hw.1 _, Nat.add_le_add_left (le_toNat.mp hw).2 _⟩

theorem Mix.assoc (h : Mix w z t) (g : Mix x y z) : Mix (joint w x) y t := by
  have m := h.weaken g.le_left
  exact ⟨by rw [← m.n, add_assoc, g.n, h.n], by rw [← m.d, add_assoc, g.d, h.d]⟩

theorem unmix (h : Mix w z t) (g : Mix x y t) (hw : w ≤ x) : Mix (less x w) y z := by
  have m := mix_less hw
  exact ⟨Nat.add_left_cancel (by rw [← add_assoc, m.n, g.n, h.n]),
         Nat.add_left_cancel (by rw [← add_assoc, m.d, g.d, h.d])⟩

theorem count_pos_iff : 0 < x.count d ↔ unit d ≤ x := by
  rcases d with (_ | _) <;> simp [count, le_toNat, unit] <;> rfl

theorem exists_step (hx : x ≠ 0) : ∃ d y, Mix (unit d) y x := by
  obtain ⟨d, hd⟩ : ∃ d, 0 < x.count d := by
    by_contra! h
    exact hx (ext' (Nat.eq_zero_of_le_zero (h (.inl ()))) (Nat.eq_zero_of_le_zero (h (.inr ()))))
  exact ⟨d, _, mix_less (count_pos_iff.mp hd)⟩

theorem Mix.count (h : Mix x y z) (d : Dir) :
    x.count d + y.count d = z.count d := by
  cases d
  · exact h.n
  · exact h.d

theorem Mix.count_ne (h : Mix (unit d) y z) : (z.count d : ℝ) ≠ 0 := by
  exact_mod_cast (count_pos_iff.mpr h.le_left).ne'

variable {E : Type*} [AddCommGroup E]

theorem splits_swap (F : Tick → Tick → E) (z : Tick) :
    (∑ p ∈ z.splits, F p.1 p.2) = ∑ p ∈ z.splits, F p.2 p.1 :=
  Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap)
    (fun _ h => mem_splits.mpr (mem_splits.mp h).swap)
    (fun _ h => mem_splits.mpr (mem_splits.mp h).swap)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

-- begin internal

private theorem weight_left [Module ℝ E] (h : Mix (unit d) z t) (F : Tick → Tick → E) :
    (∑ p ∈ t.splits, (p.1.count d : ℝ) • F p.1 p.2)
    = ∑ p ∈ z.splits,
        ((joint (unit d) p.1).count d : ℝ) • F (joint (unit d) p.1) p.2 := by
  let s := t.splits.filter (fun p => unit d ≤ p.1)
  rw [← Finset.sum_subset (s₁ := s) (Finset.filter_subset ..)]
  · symm
    refine Finset.sum_bij' (fun p _ => (joint (unit d) p.1, p.2))
      (fun p _ => (less p.1 (unit d), p.2)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      have g := mem_splits.mp hp
      exact Finset.mem_filter.mpr ⟨mem_splits.mpr (h.assoc g), (h.weaken g.le_left).le_left⟩
    · intro p hp
      obtain ⟨hp', hw⟩ := Finset.mem_filter.mp hp
      exact mem_splits.mpr (unmix h (mem_splits.mp hp') hw)
    · exact fun _ hp => Prod.ext (h.weaken (mem_splits.mp hp).le_left).less_eq rfl
    · exact fun _ hp => Prod.ext (mix_less (Finset.mem_filter.mp hp).2).joint_eq rfl
  · intro p hp hn
    have hc : p.1.count d = 0 :=
      Nat.eq_zero_of_not_pos (fun h => hn (Finset.mem_filter.mpr ⟨hp, count_pos_iff.mp h⟩))
    rw [hc, Nat.cast_zero, zero_smul]

private theorem weight_right [Module ℝ E] (h : Mix (unit d) z t) (F : Tick → Tick → E) :
    (∑ p ∈ t.splits, (p.2.count d : ℝ) • F p.1 p.2)
    = ∑ p ∈ z.splits,
        ((joint (unit d) p.2).count d : ℝ) • F p.1 (joint (unit d) p.2) := by
  rw [splits_swap (fun x y => (y.count d : ℝ) • F x y),
    weight_left h (fun x y => F y x)]
  exact splits_swap (fun x y =>
    ((joint (unit d) x).count d : ℝ) • F y (joint (unit d) x)) _

-- end internal

end Tick

/-! ### Linear operations -/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

@[simp] theorem Tick.length_word (t : Tick) : t.word.length = t.degree := by
  simp [word, degree]

@[simp] theorem plotCoeff_origin (f : P → E) : plotCoeff 0 f = f 0 := by
  simp [plotCoeff, Tick.word]

section
variable (t : Tick) {f g : P → E}

theorem plotCoeff_congr (h : f =ᶠ[𝓝 0] g) : plotCoeff t f = plotCoeff t g := by
  rw [plotCoeff, plotCoeff, pds_congr _ h]

@[simp] theorem plotCoeff_zero : plotCoeff t (fun _ => (0 : E)) = 0 := by simp [plotCoeff]

theorem plotCoeff_const (c : E) :
    plotCoeff t (fun _ => c) = if t = 0 then c else 0 := by
  split
  · next h => subst t; rw [plotCoeff_origin]
  · next h =>
    have hd : 0 < t.degree :=
      Tick.strictMono_degree ((Tick.zero_le _).lt_of_ne (Ne.symm h))
    rw [plotCoeff, pds_const_of_ne_nil _ (fun he => by
      rw [← Tick.length_word, he] at hd; exact Nat.lt_irrefl _ hd), smul_zero]

theorem plotCoeff_add (hf : CAt ⊤ f 0) (hg : CAt ⊤ g 0) :
    plotCoeff t (fun e => f e + g e) = plotCoeff t f + plotCoeff t g := by
  unfold plotCoeff
  rw [pds_add _ (hf.lower le_top) (hg.lower le_top), smul_add]

theorem plotCoeff_neg (f : P → E) :
    plotCoeff t (fun e => -f e) = -plotCoeff t f := by
  unfold plotCoeff
  rw [pds_neg, smul_neg]

theorem plotCoeff_sub (hf : CAt ⊤ f 0) (hg : CAt ⊤ g 0) :
    plotCoeff t (fun e => f e - g e) = plotCoeff t f - plotCoeff t g := by
  unfold plotCoeff
  rw [pds_sub _ (hf.lower le_top) (hg.lower le_top), smul_sub]

theorem plotCoeff_sum {κ : Type} {s : Finset κ} {f : κ → P → E}
    (hf : ∀ i ∈ s, CAt ⊤ (f i) 0) :
    plotCoeff t (fun e => ∑ i ∈ s, f i e) = ∑ i ∈ s, plotCoeff t (f i) := by
  unfold plotCoeff
  rw [pds_sum _ (fun i hi => (hf i hi).lower le_top), Finset.smul_sum]

theorem plotCoeff_clm (L : E →L[ℝ] F) (hf : CAt ⊤ f 0) :
    plotCoeff t (fun e => L (f e)) = L (plotCoeff t f) := by
  unfold plotCoeff
  rw [pds_clm _ _ (hf.lower le_top), map_smul]

theorem plotCoeff_const_smul (r : ℝ) (hf : CAt ⊤ f 0) :
    plotCoeff t (fun e => r • f e) = r • plotCoeff t f :=
  plotCoeff_clm t (r • ContinuousLinearMap.id ℝ E) hf

theorem plotCoeff_prodMk {g : P → F} (hf : CAt ⊤ f 0) (hg : CAt ⊤ g 0) :
    plotCoeff t (fun e => (f e, g e)) = (plotCoeff t f, plotCoeff t g) := by
  unfold plotCoeff
  rw [pds_prod _ (hf.lower le_top) (hg.lower le_top)]; rfl

theorem plotCoeff_apply {κ : Type} [Fintype κ] {f : P → κ → E}
    (hf : CAt ⊤ f 0) (i : κ) :
    plotCoeff t f i = plotCoeff t (fun e => f e i) :=
  (plotCoeff_clm t (ContinuousLinearMap.proj i) hf).symm

end

/-! ### Step in a parameter -/

namespace Tick
variable {d : Dir} {x y : Tick}

private theorem word_step (h : Mix (unit d) x y) :
    y.word.Perm (x.word ++ [d]) := by
  rcases d with (_ | _)
  · simpa [word, ← h.n, ← h.d, unit, add_comm 1, List.replicate_succ] using
      List.perm_append_comm (l₁ := [Sum.inl ()]) (l₂ := x.word)
  · rw [word, word, ← h.n, ← h.d]
    simp [unit, add_comm 1, List.replicate_add, List.append_assoc]

private theorem fact_step (h : Mix (unit d) x y) :
    y.n.factorial = y.count d * x.n.factorial := by
  cases d
  · simp [count, ← h.n, unit, add_comm 1, Nat.factorial_succ]
  · have he : y.δ.toNat = 1 := y.δ.toNat_le.antisymm (count_pos_iff.mpr h.le_left)
    simp [count, ← h.n, he, unit]

end Tick

theorem plotCoeff_step_fin {d : Tick.Dir} {x y : Tick} {f : P → E}
    (h : Tick.Mix (Tick.unit d) x y) (hf : CAt y.degree f 0) :
    plotCoeff x (pd d f) = (y.count d : ℝ) • plotCoeff y f := by
  rw [plotCoeff, plotCoeff, pds_perm (Tick.word_step h) (by simpa using hf),
    pds_append, Tick.fact_step h, smul_smul, Nat.cast_mul, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ h.count_ne, one_mul]
  rfl

theorem plotCoeff_step {d : Tick.Dir} {x y : Tick} {f : P → E}
    (h : Tick.Mix (Tick.unit d) x y) (hf : CAt ⊤ f 0) :
    plotCoeff x (pd d f) = (y.count d : ℝ) • plotCoeff y f :=
  plotCoeff_step_fin h (hf.lower le_top)

/-! ### Auxiliary parameters -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.plotCoeff {x : E} {f : E → P → F}
    (hf : CAt ⊤ (Function.uncurry f) (x, 0)) (t : Tick) :
    CAt ⊤ (fun y => plotCoeff t (f y)) x := /-impl-/
  contDiffAt_const.smul (hf.pds_joint _ le_top).left

section
variable {ι : Type} [Axes E ι] {x : E}

/-- Commute parameter PD with coefficient extraction. This holds as a germ
in the parameter. -/
theorem plotCoeff_pd_germ (t : Tick) (i : ι) {g : E → P → F}
    (hg : CAt ⊤ (Function.uncurry g) (x, 0)) :
    (fun y => plotCoeff t (fun e => pd i (fun z => g z e) y)) =ᶠ[𝓝 x]
      pd i (fun y => plotCoeff t (g y)) := /-impl-/ by
  filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually
    (hg.lower (l := (t.degree+1 : ℕ)) le_top).ev_nat] with y hy
  let L := (t.n.factorial : ℝ)⁻¹ • ContinuousLinearMap.id ℝ F
  have hr : CAt 1 (fun z => pds t.word (g z) 0) y :=
    hy.sliceR (m := 1) t.word (by simp [add_comm])
  refine (congrArg L (pds_mixed hy [i] t.word (by simp [add_comm]))).trans ?_
  exact (pd_clm i L hr.diff1).symm

theorem plotCoeff_pd (t : Tick) (i : ι) {g : E → P → F}
    (hg : CAt ⊤ (Function.uncurry g) (x, 0)) :
    plotCoeff t (fun e => pd i (fun y => g y e) x) =
      pd i (fun y => plotCoeff t (g y)) x :=
  (plotCoeff_pd_germ t i hg).self_of_nhds

theorem plot_pd_cAt (i : ι) {g : E → P → F}
    (hg : CAt ⊤ (Function.uncurry g) (x, 0)) :
    CAt ⊤ (fun e => pd i (fun y => g y e) x) 0 := /-impl-/
  (hg.pd_fst i le_top).right

end

/-! ### Diagonal

`split`: a coefficient after diagonal substitution is a sum of
two-slot coefficients (`pair`), over all splittings.

Inductively differentiate in a direction counted in the coefficient.
On the two-slot side the counts split as well, into contributions
from differentiating on the `left` or the `right`. For instance,
count-weighting splittings on the left corresponds to taking a
derivative off that slot — a bijection where that count is positive
(`weight_left`).
-/

-- begin internal

section
open Tick
variable {f : P × P → E} {x y t : Tick} {d : Dir}

private def pair (f : P × P → E) (x y : Tick) : E :=
  plotCoeff x (fun e => plotCoeff y (fun z => f (e, z)))

private def dl (d : Dir) (f : P × P → E) (z : P × P) := pd d (fun p => f (p, z.2)) z.1
private def dr (d : Dir) (f : P × P → E) (z : P × P) := pd d (fun p => f (z.1, p)) z.2

private theorem left (h : CAt ⊤ f (0, 0)) (hm : Mix (unit d) x t) :
    pair (dl d f) x y = (t.count d : ℝ) • pair f t y := by
  have hc := CAt.plotCoeff (f := fun e z => f (e, z)) h y
  unfold pair
  rw [← plotCoeff_step hm hc]
  exact plotCoeff_congr x (plotCoeff_pd_germ (g := fun e z => f (e, z)) y d h)

private theorem right (h : CAt ⊤ f (0, 0)) (hm : Mix (unit d) y t) :
    pair (dr d f) x y = (t.count d : ℝ) • pair f x t := by
  have hc := CAt.plotCoeff (f := fun e z => f (e, z)) h t
  unfold pair
  rw [← plotCoeff_const_smul _ _ hc]
  refine plotCoeff_congr x ?_
  filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const).eventually
    (h.lower (l := t.degree) le_top).ev_nat] with e he
  exact plotCoeff_step_fin hm he.right

private theorem diag_reg (h : CAt ⊤ f (0, 0)) :
    CAt ⊤ (fun e => f (e, e)) 0 :=
  h.chain (f := fun e => (e, e)) (contDiffAt_id.prodMk contDiffAt_id)

private theorem diag_pd (h : CAt ⊤ f (0, 0)) (d : Dir) :
    pd d (fun e => f (e, e)) =ᶠ[𝓝 0]
      fun e => dl d f (e, e) + dr d f (e, e) := by
  filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_id).eventually
    ((h.lower (show (1 : ℕ∞) ≤ _ from le_top)).ev (by simp))] with e he
  simp only [id_eq] at he
  have a : DifferentiableAt ℝ (fun e => e) e := differentiableAt_id
  have step := pd_chain₂ (fun s t => f (s, t)) he.diff1 a a d
  rw [pd_id] at step
  exact step

private theorem split (t : Tick) (h : CAt ⊤ f (0, 0)) :
    plotCoeff t (fun e => f (e, e)) = ∑ p ∈ t.splits, pair f p.1 p.2 := by
  induction t using WellFoundedLT.induction generalizing f with
  | ind t ih =>
    by_cases ht : t = 0
    · subst t
      rw [Finset.sum_eq_single_of_mem (0, 0) (by simp)]
      · simp [pair]
      · intro p hp hn
        have g := mem_splits.mp hp
        exact (hn (Prod.ext (le_zero.mp g.le_left) (le_zero.mp g.le_right))).elim
    obtain ⟨d, z, hm⟩ := exists_step ht
    have hz := hm.lt_right (unit_ne d)
    have hl : CAt ⊤ (dl d f) (0, 0) := h.pd_fst d le_top
    have hr : CAt ⊤ (dr d f) (0, 0) := h.pd_snd d le_top
    apply smul_right_injective E hm.count_ne
    dsimp only
    rw [← plotCoeff_step hm (diag_reg h), plotCoeff_congr _ (diag_pd h d),
      plotCoeff_add _ (diag_reg hl) (diag_reg hr), ih _ hz hl, ih _ hz hr]
    symm
    calc
      _ = (∑ p ∈ t.splits, (p.1.count d : ℝ) • pair f p.1 p.2) +
          (∑ p ∈ t.splits, (p.2.count d : ℝ) • pair f p.1 p.2) := by
            rw [Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [← (mem_splits.mp hp).count d, Nat.cast_add, add_smul]
      _ = _ := by
        rw [weight_left hm, weight_right hm]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun _ hp => (left h (hm.weaken (mem_splits.mp hp).le_left)).symm)
          (Finset.sum_congr rfl fun _ hp => (right h (hm.weaken (mem_splits.mp hp).le_right)).symm)

end

-- end internal

/-- Coefficient upon restriction to diagonal. -/
theorem plotCoeff_diag (z : Tick) {f : P → P → E}
    (hf : CAt ⊤ (Function.uncurry f) (0, 0)) :
    plotCoeff z (fun e => f e e) =
      ∑ p ∈ z.splits, plotCoeff p.1 (fun e => plotCoeff p.2 (f e)) := /-impl-/
  split z hf

/-- Bilinear Leibniz rule, in coefficient (divided-power) normalization. -/
theorem plotCoeff_bilinear (z : Tick) (B : E →L[ℝ] F →L[ℝ] G)
    {f : P → E} {g : P → F} (hf : CAt ⊤ f 0) (hg : CAt ⊤ g 0) :
    plotCoeff z (fun e => B (f e) (g e)) =
      ∑ p ∈ z.splits, B (plotCoeff p.1 f) (plotCoeff p.2 g) := by
  have H : CAt ⊤ (Function.uncurry fun x y => B (f x) (g y)) (0, 0) :=
    ((hf.chain (f := Prod.fst) contDiffAt_fst).clm B).clm_apply
      (hg.chain (f := Prod.snd) contDiffAt_snd)
  rw [plotCoeff_diag z H]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [plotCoeff_clm _ _ hg]
  exact plotCoeff_clm _ (B.flip _) hf

theorem plotCoeff_mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    (z : Tick) {f g : P → R} (hf : CAt ⊤ f 0) (hg : CAt ⊤ g 0) :
    plotCoeff z (fun e => f e * g e) =
      ∑ p ∈ z.splits, plotCoeff p.1 f * plotCoeff p.2 g :=
  plotCoeff_bilinear z (ContinuousLinearMap.mul ℝ R) hf hg

theorem plotCoeff_smul (z : Tick) {f : P → ℝ} {g : P → E}
    (hf : CAt ⊤ f 0) (hg : CAt ⊤ g 0) :
    plotCoeff z (fun e => f e • g e) =
      ∑ p ∈ z.splits, plotCoeff p.1 f • plotCoeff p.2 g :=
  plotCoeff_bilinear z (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

/-! ### Monomials -/

@[fun_prop] theorem Tick.mono_c (t : Tick) {k : WithTop ℕ∞} :
    ContDiff ℝ k t.mono := by
  unfold mono
  fun_prop

@[simp] theorem Tick.mono_origin (t : Tick) : t.mono 0 = if t = 0 then 1 else 0 := by
  rcases t with ⟨_ | _, _ | _⟩
  all_goals change _ = if _ = Tick.mk 0 false then _ else _
  all_goals simp [mono]

private theorem mono_unit (d : Tick.Dir) : (Tick.unit d).mono =
    match d with
    | .inl _ => Prod.fst
    | .inr _ => Prod.snd := by
  cases d <;> ext e <;> simp [Tick.mono, Tick.unit]

theorem Tick.Mix.mono_fun {x y z : Tick} (h : Mix x y z) :
    z.mono = fun e => x.mono e * y.mono e := by
  funext e
  unfold Tick.mono
  rw [← h.n, ← h.d, pow_add, pow_add, mul_mul_mul_comm]

theorem plotCoeff_mono (z t : Tick) :
    plotCoeff z t.mono = if z = t then 1 else 0 := /-impl-/ by
  have scalar (n : ℕ) (f : ℝ → ℝ) : pds (List.replicate n ()) f = iteratedDeriv n f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, pds_cons, ih, iteratedDeriv_succ]; rfl
  let v := List.replicate z.n ()
  let w := List.replicate z.δ.toNat ()
  rw [plotCoeff, show z.word = v.map Sum.inl ++ w.map Sum.inr by simp [Tick.word, v, w],
    pds_append, show (0 : P) = (0, 0) from rfl,
    ← pds_left v (CAt.pds t.mono_c.contDiffAt _ le_top), scalar]
  have h (x : ℝ) :
      pds (w.map Sum.inr) t.mono (x, 0) =
      x ^ t.n * iteratedDeriv z.δ.toNat (fun y : ℝ => y ^ t.δ.toNat) 0 := by
    rw [← pds_right _ t.mono_c.contDiffAt, scalar]
    exact iteratedDeriv_const_mul_field (x ^ t.n) (fun y : ℝ => y ^ t.δ.toNat)
  simp only [h, iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero, smul_eq_mul]
  simp only [show t.δ.toNat.factorial = 1 by cases t.δ <;> rfl,
    ← show z.n = t.n ∧ z.δ.toNat = t.δ.toNat ↔ z = t from
      ⟨fun h => Tick.ext' h.1 h.2, by rintro rfl; exact ⟨rfl, rfl⟩⟩, ite_and]
  split
  · next hn =>
    rw [← mul_assoc, hn, inv_mul_cancel₀ (by positivity), one_mul]
    split <;> simp
  · simp

theorem plotCoeff_mono_smul (z t : Tick) {f : P → E} (hf : CAt ⊤ f 0) :
    plotCoeff z (fun e => t.mono e • f e) =
      if t ≤ z then plotCoeff (z.less t) f else 0 := by
  rw [plotCoeff_smul _ t.mono_c.contDiffAt hf]
  split
  · next h =>
    rw [Finset.sum_eq_single_of_mem (t, z.less t) (Tick.mem_splits.mpr (Tick.mix_less h))]
    · simp [plotCoeff_mono]
    · rintro ⟨x, y⟩ hp hn
      have hne : x ≠ t := by
        rintro rfl; exact hn (Prod.ext rfl (Tick.mem_splits.mp hp).less_eq.symm)
      simp [plotCoeff_mono, hne]
  · next h =>
    refine Finset.sum_eq_zero fun p hp => ?_
    have hne : p.1 ≠ t := fun he => h (he.symm.trans_le (Tick.mem_splits.mp hp).le_left)
    simp [plotCoeff_mono, hne]

theorem plotCoeff_mono_const (z t : Tick) (a : E) :
    plotCoeff z (fun e => t.mono e • a) = if z = t then a else 0 := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight a
  change plotCoeff z (fun e => L (t.mono e)) = _
  rw [plotCoeff_clm _ _ t.mono_c.contDiffAt, plotCoeff_mono]
  split
  · exact one_smul ℝ a
  · exact map_zero _

/-- Diagonal rescaling of arguments. -/
theorem plotCoeff_scale (z : Tick) (r : P) {f : P → E} (hf : CAt ⊤ f 0) :
    plotCoeff z (fun e => f (r.1 * e.1, r.2 * e.2)) = z.mono r • plotCoeff z f := by
  let L : P →L[ℝ] P :=
    (r.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (r.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  change plotCoeff z (fun e => f (L e)) = _
  have c (g : P → E) (hg : CAt ⊤ g 0) : CAt ⊤ (fun e => g (L e)) 0 :=
    CAt.chain (by rw [map_zero]; exact hg) L.contDiff.contDiffAt
  induction z using WellFoundedLT.induction generalizing f with
  | ind z ih =>
    by_cases hz : z = 0
    · subst z; simp [Tick.mono]
    obtain ⟨d, x, hm⟩ := Tick.exists_step hz
    have haxis : L (axis P d) = (Tick.unit d).mono r • axis P d := by
      rw [mono_unit]
      cases d
      · change (r.1 * 1, r.2 * 0) = (r.1 * 1, r.1 * 0); simp
      · change (r.1 * 0, r.2 * 1) = (r.2 * 0, r.2 * 1); simp
    have e : pd d (fun p => f (L p)) =ᶠ[𝓝 0] fun p => (Tick.unit d).mono r • pd d f (L p) := by
      have hL : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
      filter_upwards [hL.eventually ((hf.lower (show (1 : ℕ∞) ≤ _ from le_top)).ev (by simp))] with p hp
      rw [pd_chain d hp.diff1 L.differentiableAt, pd_of d L.hasFDerivAt, haxis, map_smul]
      rfl
    have hd : CAt ⊤ (pd d f) 0 := hf.pd d le_top
    apply smul_right_injective E hm.count_ne
    dsimp only
    rw [← plotCoeff_step hm (c f hf), plotCoeff_congr _ e,
      plotCoeff_const_smul _ _ (c _ hd), ih x (hm.lt_right (Tick.unit_ne d)) hd,
      plotCoeff_step hm hf, smul_smul ((Tick.unit d).mono r), hm.mono_fun, smul_comm]

theorem plotCoeff_flip (z : Tick) {f : P → E} (hf : CAt ⊤ f 0) :
    plotCoeff z (fun e => f (-e.1, e.2)) = ((-1 : ℝ)^z.n) • plotCoeff z f := by
  simpa [Tick.mono] using plotCoeff_scale z (-1, 1) hf

end Focus

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
