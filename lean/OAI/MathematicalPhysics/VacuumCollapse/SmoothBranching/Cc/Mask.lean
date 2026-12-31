module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Mask calculus for Cc4

We compute frozen symbols using actual smooth families with real
exponentials. The family has a finite number of masks. We only keep
squarefree mixed coefficients at mask origin, denoted `mx`.

This file develops the calculus used to pass between pointwise
differential identities (to which we can apply e.g. the Bianchi
identity) and algebraic statements about resonant kernels. In
particular we give a chain rule for `mx` in terms of ordered
partitions (matching `mix`).

## Reading guide

Fix a finite set of labels `α`. A mask is a real variable for
each label. Mixed coefficient `mx` preserves sums and satisfies
the usual Leibniz rule; frequently we use a version where
many coefficients vanish (e.g. `mx_bilinear_one`). Next we
deduce the chain rule `mx_chain` by these steps:

* With multilinear outer function on the diagonal, induct
  by peeling off the last slot and using Leibniz. This step
  sets up ordered partitions.
* For composition with general outer function we can replace
  it by a finite Taylor polynomial, and apply the preceding
  result on each diagonal term. For this substitution step we
  change to coordinates so as to use existing multivariate
  Taylor theory.

Next we apply this calculus to mixed residuals of a quasilinear
wave operator `W`, hiding the concrete Einstein equation behind
simple structural hypotheses `Shape`.

* Exponential families `Mode` provide test fields realizing
  arbitrary mixed coefficients with exponential-law frequencies
  at all orders.
* Parabolic scaling on jet slots identifies the relevant
  Taylor coefficients (`Shape.tick_eq`).
* `mx_resid` applies the chain rule with these coefficients;
  `src_cc` identifies the nonlinear part with Fourier mixing.
* At ordinary null roots, solving the mixed system
  below the resonant order amounts to computing the kernel
  (`exists_solves` and `Solves.output_eq`).
* At quadratic order in general there is a direct formula
  (`output_two_real`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open scoped FastInstances ContDiff Topology
open Filter Finset

variable {α E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {S : Finset α}

abbrev Masks (α : Type) := α → ℝ

abbrev Reg [Fintype α] (f : Masks α → E) := ContDiffAt ℝ ∞ f 0

theorem Reg.finite [Fintype α] {f : Masks α → E} (hf : Reg f) :
    ContDiffAt ℝ n f 0 :=
  hf.of_le (by exact_mod_cast le_top (α := ℕ∞))

section
variable [DecidableEq α] {f f' : Masks α → E} {g : Masks α → F}

/-- Squarefree mixed coefficient at mask origin. -/
def mx (f : Masks α → E) (S : Finset α) : E := Taylor.coeff f S.val

theorem mx_congr (h : f =ᶠ[𝓝 0] f') :
    mx f S = mx f' S := congrFun (Taylor.coeff_congr h) _

theorem mx_empty : mx f ∅ = f 0 := Taylor.coeff_empty

theorem mx_singleton (a : α) :
    mx f {a} = fderiv ℝ f 0 (Pi.single a 1) := by
  simp [mx, Taylor.coeff]
  rfl

variable [Fintype α]

theorem mx_singleton_comp (a : α) (hf : Reg f)
    {g : E → F} (hg : ContDiffAt ℝ ∞ g (f 0)) :
    mx (fun t => g (f t)) {a} = fderiv ℝ g (f 0) (mx f {a}) := by
  rw [mx_singleton, mx_singleton, fderiv_fun_comp _ (hg.differentiableAt (by simp))
    (hf.differentiableAt (by simp))]
  rfl

theorem mx_const (v : E) (h : S.Nonempty) :
    mx (fun _ => v) S = 0 := by
  rw [mx, Taylor.coeff_const, ite_eq_right]
  simpa using h.ne_empty

theorem mx_clm (L : E →L[ℝ] F) (hf : Reg f) :
    mx (fun t => L (f t)) S = L (mx f S) := Taylor.coeff_clm L hf.finite

theorem mx_add (hf : Reg f) (hf' : Reg f') :
    mx (fun t => f t + f' t) S = mx f S + mx f' S := Taylor.coeff_add hf.finite hf'.finite

theorem mx_sub (hf : Reg f) (hf' : Reg f') :
    mx (fun t => f t - f' t) S = mx f S - mx f' S := Taylor.coeff_sub hf.finite hf'.finite

theorem mx_csmul (c : ℝ) :
    mx (fun t => c • f t) S = c • mx f S := Taylor.coeff_const_smul _

theorem mx_pair (hf : Reg f) (hg : Reg g) :
    mx (fun t => (f t, g t)) S = (mx f S, mx g S) :=
  Prod.ext (mx_clm (ContinuousLinearMap.fst ℝ E F) (hf.prodMk hg)).symm
    (mx_clm (ContinuousLinearMap.snd ℝ E F) (hf.prodMk hg)).symm

theorem mx_sum {I : Type} {s : Finset I} {u : I → Masks α → E}
    (hu : ∀ i ∈ s, Reg (u i)) :
    mx (fun t => ∑ i ∈ s, u i t) S = ∑ i ∈ s, mx (u i) S :=
  Taylor.coeff_sum fun i hi => (hu i hi).finite

theorem mx_apply {I : Type} [Fintype I] {u : Masks α → I → E} (hu : Reg u) (i : I) :
    mx (fun t => u t i) S = mx u S i :=
  Taylor.coeff_apply hu.finite i

/-! ## Leibniz -/

theorem mx_bilinear (B : E →L[ℝ] F →L[ℝ] G) (hf : Reg f) (hg : Reg g) :
    mx (fun t => B (f t) (g t)) S =
      ∑ A ∈ S.powerset, B (mx f (S \ A)) (mx g A) := by
  have hp : S.powerset.val.map Finset.val = S.val.powerset := by
    simp [Finset.powerset, Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
  rw [mx, Taylor.coeff_bilinear B hf.finite hg.finite,
    Multiset.antidiagonal_eq_map_powerset, ← hp, Multiset.map_map, Multiset.map_map]
  rfl

theorem mx_clm_apply {u : Masks α → E →L[ℝ] F} (hu : Reg u) (hf : Reg f) :
    mx (fun t => u t (f t)) S =
      ∑ A ∈ S.powerset, mx u (S \ A) (mx f A) :=
  mx_bilinear (ContinuousLinearMap.id ℝ _) hu hf

/-- Leading-term rule with lower coefficients vanished. -/
theorem mx_bilinear_top (B : E →L[ℝ] F →L[ℝ] G) (hf : Reg f) (hg : Reg g)
    (h : ∀ A, A ⊂ S → mx g A = 0) :
    mx (fun t => B (f t) (g t)) S = B (f 0) (mx g S) := by
  rw [mx_bilinear B hf hg, sum_eq_single_of_mem S (mem_powerset.mpr Subset.rfl),
    Finset.sdiff_self, mx_empty]
  intro A hA hne
  rw [h A (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hA, hne⟩), map_zero]

theorem mx_clm_top {u : Masks α → E →L[ℝ] F} (hu : Reg u) (hf : Reg f)
    (h : ∀ A, A ⊂ S → mx f A = 0) :
    mx (fun t => u t (f t)) S = u 0 (mx f S) :=
  mx_bilinear_top (ContinuousLinearMap.id ℝ _) hu hf h

/-- If only singleton terms can contribute on the right. -/
theorem mx_bilinear_one (B : E →L[ℝ] F →L[ℝ] G) (hf : Reg f) (hg : Reg g)
    (h : ∀ A, A ⊆ S → A.card + 1 < S.card → mx f A = 0) (hg0 : g 0 = 0) :
    mx (fun t => B (f t) (g t)) S =
      ∑ a ∈ S, B (mx f (S \ {a})) (mx g {a}) := by
  let i : α ↪ Finset α := ⟨_, Finset.singleton_injective⟩
  have hi : S.map i ⊆ S.powerset := by
    intro _ h
    obtain ⟨a, ha, rfl⟩ := mem_map.mp h
    exact mem_powerset.mpr (singleton_subset_iff.mpr ha)
  rw [mx_bilinear B hf hg, ← sum_subset hi, sum_map]
  · rfl
  intro A hA hni
  replace hA := mem_powerset.mp hA
  rcases lt_trichotomy A.card 1 with hc | hc | hc
  · rw [card_eq_zero.mp (Nat.lt_one_iff.mp hc), mx_empty (f := g), hg0, map_zero]
  · obtain ⟨a, rfl⟩ := card_eq_one.mp hc
    exact False.elim (hni (mem_map_of_mem i (singleton_subset_iff.mp hA)))
  · rw [h _ sdiff_subset, map_zero]
    · rfl
    have := card_sdiff_add_card_eq_card hA
    omega

end

/-! ## Ordered chain rule -/

section
variable [DecidableEq α]

theorem val_sdiff_add {A : Finset α} (hA : A ⊆ S) :
    (S \ A).val + A.val = S.val := tsub_add_cancel_of_le (val_le_iff.mpr hA)

theorem IsPart.snoc {A : Finset α} {p : Fin n → Finset α}
    (h : IsPart (S \ A) p) (hA : A ⊆ S) (hne : A.Nonempty) :
    IsPart S (Fin.snoc p A) := by
  constructor
  · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, h.total]
    exact val_sdiff_add hA
  · intro l
    induction l using Fin.lastCases with
    | last => rwa [Fin.snoc_last]
    | cast i => rw [Fin.snoc_castSucc]; exact h.nonempty i

theorem IsPart.init {p : Fin (n+1) → Finset α} (h : IsPart S p) :
    IsPart (S \ p (Fin.last n)) (Fin.init p) := by
  refine ⟨?_, fun _ => h.nonempty _⟩
  have he := h.total
  rw [Fin.sum_univ_castSucc] at he
  exact add_right_cancel (he.trans (val_sdiff_add (h.subset _)).symm)

variable [Fintype α]

theorem sum_parts_succ {M : Type} [AddCommMonoid M]
    (u : (Fin (n+1) → Finset α) → M) :
    ∑ p ∈ parts S (n+1), u p =
      ∑ A ∈ S.powerset.filter (·.Nonempty), ∑ q ∈ parts (S \ A) n, u (Fin.snoc q A) := by
  rw [sum_sigma']
  symm
  refine sum_bij' (fun x _ => Fin.snoc x.2 x.1) (fun p _ => ⟨p (Fin.last n), Fin.init p⟩)
    ?_ ?_ ?_ (fun p _ => Fin.snoc_init_self _) (fun _ _ => rfl)
  · rintro ⟨A, q⟩ h
    obtain ⟨ha, hq⟩ := mem_sigma.mp h
    obtain ⟨ha, hne⟩ := mem_filter.mp ha
    exact mem_parts.mpr ((mem_parts.mp hq).snoc (mem_powerset.mp ha) hne)
  · intro p hp
    replace hp := mem_parts.mp hp
    exact mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_powerset.mpr (hp.subset _), hp.nonempty _⟩, mem_parts.mpr hp.init⟩
  · rintro ⟨A, q⟩ h
    simp

variable {u : Masks α → E}

omit [DecidableEq α] in
theorem reg_diag (L : E [×n]→L[ℝ] F) (hu : Reg u) :
    Reg (fun t => L (fun _ => u t)) :=
  L.contDiff.comp_contDiffAt _ (contDiffAt_pi.mpr fun _ => hu)

omit [DecidableEq α] in
theorem mem_parts_zero {p : Fin 0 → Finset α} :
    p ∈ parts S 0 ↔ S = ∅ := by
  rw [mem_parts]
  constructor
  · intro hp
    apply Finset.val_injective
    rw [← hp.total]
    simp
  · rintro rfl
    exact ⟨by simp, fun l => Fin.elim0 l⟩

theorem mx_diag (L : E [×n]→L[ℝ] F) (hu : Reg u) (h0 : u 0 = 0) :
    mx (fun t => L (fun _ => u t)) S =
      ∑ p ∈ parts S n, L (fun l => mx u (p l)) := by
  induction n generalizing S F with
  | zero =>
    let p₀ : Fin 0 → Finset α := Fin.elim0
    by_cases h : S = ∅
    · subst S
      rw [mx_empty, sum_eq_single_of_mem p₀ (mem_parts_zero.mpr rfl)]
      · exact congrArg L (Subsingleton.elim _ _)
      · exact fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
    · rw [sum_eq_zero]
      · exact (mx_congr (Eventually.of_forall fun _ => congrArg L
          (Subsingleton.elim _ 0))).trans (mx_const _ (nonempty_iff_ne_empty.mpr h))
      · exact fun _ hp => (h (mem_parts_zero.mp hp)).elim
  | succ n ih =>
    have e : (fun t => L (fun _ => u t)) = fun t => L.curryRight (fun _ => u t) (u t) := by
      funext t
      rw [ContinuousMultilinearMap.curryRight_apply]
      exact congrArg L (Fin.snoc_init_self (fun _ => u t)).symm
    rw [e, mx_clm_apply (reg_diag _ hu) hu, sum_parts_succ, sum_filter]
    refine sum_congr rfl fun A _ => ?_
    by_cases h : A.Nonempty
    · rw [ite_eq_left h, ih, _root_.sum_apply]
      refine sum_congr rfl fun q _ => ?_
      rw [ContinuousMultilinearMap.curryRight_apply]
      apply congrArg L
      funext l
      induction l using Fin.lastCases <;> simp
    · rw [ite_eq_right h, not_nonempty_iff_eq_empty.mp h, mx_empty, h0, map_zero]

theorem iterated_affine (L : E →L[ℝ] F) {f : F → G} {z : F} (hf : ContDiffAt ℝ ∞ f z)
    (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun x => f (z + L x)) 0 v =
      iteratedFDeriv ℝ n f z (fun i => L (v i)) := by
  have ht : ContDiffAt ℝ ∞ (fun x => f (z + x)) (L 0) :=
    (show ContDiffAt ℝ ∞ f (z + L 0) from by simpa).comp _
      (contDiffAt_const.add contDiffAt_id)
  obtain ⟨s, hs, h⟩ := ht.contDiffOn (m := n) (by exact_mod_cast le_top (α := ℕ∞)) (by simp)
  obtain ⟨t, hts, ho, hz⟩ := mem_nhds_iff.mp hs
  have ho' := ho.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (h.mono hts) ho.uniqueDiffOn
    ho'.uniqueDiffOn hz (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ ho' (show 0 ∈ L ⁻¹' t from hz),
    iteratedFDerivWithin_of_isOpen _ ho hz, iteratedFDeriv_comp_add_left,
    map_zero, add_zero] at he
  change iteratedFDeriv ℝ n ((fun x => f (z + x)) ∘ L) 0 v = _
  rw [he]
  rfl

variable [FiniteDimensional ℝ E]

private theorem cut_outer {f : E → F} {z : E} (hf : ContDiffAt ℝ ∞ f z)
    (hu : Reg u) (h0 : u 0 = 0) :
    Taylor.cut n (fun t => f (z + u t)) =
      Taylor.cut n (fun t => ∑ j ∈ range (n+1), (j.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ j f z (fun _ => u t)) := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    .ofFinrankEq (by simp)
  let v := fun y => f (z + e.symm y)
  have hv : Reg v :=
    ContDiffAt.comp 0 (f := fun y => z + e.symm y)
      (by simpa) (contDiffAt_const.add e.symm.contDiff.contDiffAt)
  have hw : Reg (fun t => e (u t)) := e.contDiff.comp_contDiffAt _ hu
  have he := Taylor.cut_comp_outer (n := n) hv.finite hw.finite (by simp [h0])
  change Taylor.cut n (fun t => f (z + e.symm (e (u t)))) =
    Taylor.cut n (fun t => Taylor.cut n v (e (u t))) at he
  simp only [ContinuousLinearEquiv.symm_apply_apply] at he
  rw [he]
  refine congrArg _ (funext fun t => ?_)
  rw [Taylor.cut_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := iterated_affine e.symm.toContinuousLinearMap hf
    (fun _ : Fin j => e (u t))
  change iteratedFDeriv ℝ j v 0 _ =
    iteratedFDeriv ℝ j f z (fun _ => e.symm (e (u t))) at h
  rw [Taylor.piece_diagonal hv.finite, h, e.symm_apply_apply]

theorem mx_chain_shift {f : E → F} {z : E} (hf : ContDiffAt ℝ ∞ f z)
    (hu : Reg u) (h0 : u 0 = 0) (hS : S.Nonempty) :
    mx (fun t => f (z + u t)) S =
      fderiv ℝ f z (mx u S) +
        ∑ n ∈ Icc 2 S.card, ∑ p ∈ parts S n, (n.factorial : ℝ)⁻¹ •
          iteratedFDeriv ℝ n f z (fun l => mx u (p l)) := by
  let D := fun n t => (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f z (fun _ => u t)
  have hD (n) : Reg (D n) := contDiffAt_const.smul (reg_diag _ hu)
  have he : mx (fun t => f (z + u t)) S = mx (fun t => ∑ n ∈ range (S.card+1), D n t) S :=
    Taylor.cut_eq_iff.mp (cut_outer hf hu h0) _ le_rfl
  rw [he, mx_sum (fun n _ => hD n), ← sum_range_add_sum_Ico _
    (Nat.add_le_add_right hS.card_pos 1), Ico_add_one_right_eq_Icc]
  congr 1
  · have e0 : D 0 = fun _ => f z := by funext; simp [D]
    have e1 : D 1 = fun t => fderiv ℝ f z (u t) := by funext; simp [D, iteratedFDeriv_one_apply]
    rw [sum_range_succ, sum_range_one, e0, e1, mx_const _ hS, zero_add, mx_clm _ hu]
  · refine sum_congr rfl fun n _ => ?_
    unfold D
    rw [mx_csmul, mx_diag _ hu h0, Finset.smul_sum]

/-- Ordered chain rule, separating off the linear term. -/
theorem mx_chain {f : E → F} (hf : ContDiffAt ℝ ∞ f (u 0))
    (hu : Reg u) (hS : S.Nonempty) :
    mx (fun t => f (u t)) S =
      fderiv ℝ f (u 0) (mx u S) +
        ∑ n ∈ Icc 2 S.card, ∑ p ∈ parts S n, (n.factorial : ℝ)⁻¹ •
          iteratedFDeriv ℝ n f (u 0) (fun l => mx u (p l)) := by
  have e := mx_chain_shift hf (u := fun t => u t - u 0) (hu.sub contDiffAt_const) (sub_self _) hS
  have em (A : Finset α) (ha : A.Nonempty) : mx (fun t => u t - u 0) A = mx u A := by
    rw [mx_sub hu contDiffAt_const, mx_const _ ha, sub_zero]
  simp only [add_sub_cancel, em S hS] at e
  rw [e]
  congr 1
  refine sum_congr rfl fun n _ => sum_congr rfl fun p hp => ?_
  simp only [em _ ((mem_parts.mp hp).nonempty _)]

end

/-! ## Exponential families

A spacetime family is made from a mask function by substituting
`t_a exp(k_a · x)` in place of its masks. Its mixed coefficients
at spacetime origin enjoy a simple calculus for spacetime partials,
which insert (subset-sum) frequencies.

We work directly with the family; mixed coefficients will be
written `mx (fun t => u t 0) S`. The property that `u` comes
from such a substitution is just `Mode`.
-/

open WJ

section
variable [Fintype α]

def orbit (k : α → V 4) (t : Masks α) (x : V 4) (a : α) : ℝ :=
  Real.exp (k a ⬝ᵥ x) * t a

structure Mode (k : α → V 4) (u : Masks α → V 4 → E) : Prop where
  reg : Reg (fun t => u t 0)
  eq (t x) : u t x = u (orbit k t x) 0

namespace Mode
open SmoothBranching.Extensions
variable {k : α → V 4} {u : Masks α → V 4 → E}

omit [Fintype α] in
theorem orbit_zero (k : α → V 4) (t : Masks α) : orbit k t 0 = t := by
  funext; simp [orbit]

theorem shift (h : Mode k u) (t : Masks α) (x y : V 4) :
    u (orbit k t x) y = u t (y+x) := by
  rw [h.eq _ y, h.eq _ (y+x)]
  have : orbit k (orbit k t x) y = orbit k t (y+x) := by
    funext a
    simp only [orbit, dotProduct_add, Real.exp_add, mul_assoc]
  rw [this]

private theorem orbit_cd (t : Masks α) : ContDiff ℝ ∞ (orbit k t) :=
  contDiff_pi.mpr fun a =>
    ((dotProductBilin ℝ ℝ (k a)).toContinuousLinearMap.contDiff.exp).mul contDiff_const

theorem smooth (h : Mode k u) (n : ℕ) :
    ∀ᶠ t in 𝓝 0, ContDiffAt ℝ n (u t) 0 := by
  filter_upwards [(h.reg.finite (n := n)).eventually (by simp)] with t ht
  rw [show u t = (fun t => u t 0) ∘ orbit k t from funext (h.eq t)]
  exact ContDiffAt.comp _ (by rwa [orbit_zero])
    ((orbit_cd t).contDiffAt.of_le (by exact_mod_cast le_top (α := ℕ∞)))

private theorem pd_orbit (i : Fin 4) (t : Masks α) :
    pd i (orbit k t) 0 = fun a => k a i * t a := by
  have ho := orbit_cd (k := k) t
  refine (pd_pi ((contDiff_pi.mp ho · |>.differentiable (by simp) 0))).trans ?_
  funext a
  let L := (dotProductBilin ℝ ℝ (k a)).toContinuousLinearMap
  change pd i (fun x => Real.exp (L x) * t a) 0 = _
  rw [pd, (L.hasFDerivAt.exp.mul_const (t a)).fderiv]
  simp [L, dotProduct_single, mul_comm]

/-- Spacetime differentiation acts as a weighted Euler field
on masks. -/
theorem pd_eventually [DecidableEq α] (h : Mode k u) (i : Fin 4) :
    (fun t => pd i (u t) 0) =ᶠ[𝓝 0]
      fun t => ∑ a, k a i • (t a • pd a (fun t => u t 0) t) := by
  filter_upwards [(h.reg.finite (n := 1)).eventually (by simp)] with t ht
  rw [show u t = (fun t => u t 0) ∘ orbit k t from funext (h.eq t),
    pd_comp _ ((orbit_cd t).differentiable (by simp) 0)]
  · rw [pd_orbit, orbit_zero, fderiv_apply_eq_sum_pd]
    simp only [mul_smul]
  · rw [orbit_zero]
    exact ht.differentiableAt (by simp)

private theorem pd_term_reg [DecidableEq α] (h : Mode k u) (i : Fin 4) (a : α) :
    Reg (fun t => k a i • (t a • pd a (fun t => u t 0) t)) :=
  contDiffAt_const.smul ((contDiff_apply ℝ ℝ a).contDiffAt.smul (h.reg.pd a (by simp)))

theorem deriv (h : Mode k u) (i : Fin 4) : Mode k (fun t => pd i (u t)) where
  reg := by
    classical
    exact (ContDiffAt.sum fun a _ => h.pd_term_reg i a).congr_of_eventuallyEq
      (h.pd_eventually i)
  eq t x := by
    rw [show u (orbit k t x) = fun y => u t (y+x) from funext (h.shift t x)]
    simp only [pd, fderiv_comp_add_right, zero_add]

theorem mx_pd [DecidableEq α] (h : Mode k u) (i : Fin 4) :
    mx (fun t => pd i (u t) 0) S = freq k S i • mx (fun t => u t 0) S := by
  have e (a : α) : mx (fun t => t a • pd a (fun t => u t 0) t) S =
      (if a ∈ S then (1 : ℝ) else 0) • mx (fun t => u t 0) S := by
    rw [mx, Taylor.coeff_x_pd (h.reg.of_le (by exact_mod_cast le_top (α := ℕ∞)))]
    rw [Multiset.count_eq_of_nodup S.nodup]
    simp [mx]
  rw [mx_congr (h.pd_eventually i), mx_sum (fun a _ => h.pd_term_reg i a)]
  simp_rw [mx_csmul, e, ite_smul, one_smul, zero_smul, smul_ite, smul_zero]
  simp [freq, Finset.sum_apply, Finset.sum_smul]

theorem map (h : Mode k u) {f : E → F} (hf : ContDiffAt ℝ ∞ f (u 0 0)) :
    Mode k (fun t x => f (u t x)) :=
  ⟨ContDiffAt.comp 0 (f := fun t => u t 0) hf h.reg, fun t x => congrArg _ (h.eq t x)⟩

theorem pair (h : Mode k u) {v : Masks α → V 4 → F} (h' : Mode k v) :
    Mode k (fun t x => (u t x, v t x)) :=
  ⟨h.reg.prodMk h'.reg, fun t x => Prod.ext (h.eq t x) (h'.eq t x)⟩

theorem pi {I : Type} [Fintype I] {v : Masks α → V 4 → I → E}
    (h : ∀ i, Mode k (fun t x => v t x i)) : Mode k v :=
  ⟨contDiffAt_pi.mpr fun i => (h i).reg, fun t x => funext fun i => (h i).eq t x⟩

theorem one (h : Mode k u) : Mode k (fun t => j1 (u t)) :=
  pair h (pi (h.deriv))

theorem two (h : Mode k u) : Mode k (fun t => j2 (u t)) :=
  pair h.one (pi fun _ => pi fun _ => (h.deriv _).deriv _)

/-- Note also that mask value at zero gives a constant
spacetime function. -/
theorem zero (h : Mode k u) (x : V 4) : u 0 x = u 0 0 := by
  rw [h.eq _ x, show orbit k 0 x = 0 by funext; simp [orbit]]

end Mode

/-- Jets of real exponential modes. -/
def expJet1 (ζ : V 4) (v : E) : Jet1 E := (v, fun i => ζ i • v)

def expJet (ζ : V 4) (v : E) : Jet2 E :=
  (expJet1 ζ v, fun i j => ζ i • (ζ j • v))

variable [DecidableEq α] {k : α → V 4} {u : Masks α → V 4 → E}

theorem Mode.mx_j1 (h : Mode k u) :
    mx (fun t => j1 (u t) 0) S = expJet1 (freq k S) (mx (fun t => u t 0) S) := by
  have hg : Reg (fun t => grad (u t) 0) := h.one.reg.snd
  rw [show (fun t => j1 (u t) 0) = (fun t => (u t 0, grad (u t) 0)) from rfl,
    mx_pair h.reg hg, expJet1]
  refine Prod.ext rfl (funext fun i => ?_)
  exact (mx_apply hg i).symm.trans (h.mx_pd i)

theorem Mode.mx_j2 (h : Mode k u) :
    mx (fun t => j2 (u t) 0) S = expJet (freq k S) (mx (fun t => u t 0) S) := by
  have hg : Reg (fun t => hess (u t) 0) := h.two.reg.snd
  have hg' (i) : Reg (fun t => hess (u t) 0 i) := contDiffAt_pi.mp hg i
  simp only [j2, mx_pair h.one.reg hg, h.mx_j1, expJet]
  congr 1
  funext i j
  rw [← mx_apply hg, ← mx_apply (hg' i)]
  simp only [hess, (h.deriv j).mx_pd, h.mx_pd]

theorem exists_mode (k : α → V 4) (w : Finset α → E) :
    ∃ u, Mode k u ∧ ∀ S, mx (fun t => u t 0) S = w S := by
  let f := Taylor.poly (univ.image Finset.val) (fun s => w s.toFinset)
  refine ⟨fun t x => f (orbit k t x), ⟨?_, ?_⟩, ?_⟩
  · simp only [Mode.orbit_zero]
    exact Taylor.isPolyOn_poly.contDiffAt
  · intro t x
    rw [Mode.orbit_zero]
  · intro S
    simp only [Mode.orbit_zero, f, mx, Taylor.coeff_poly,
      ite_eq_left (mem_image_of_mem Finset.val (mem_univ S))]
    simp

end

/-! ## Homogeneity of the principal symbol

For the reduced equation the first-derivative dependence is
at most quadratic; the principal part and this quadratic are
independent of the parameters. Setting parameters to zero
leaves precisely this two-derivative homogeneous equation.
`Shape` isolates this form locally.

We deduce the jet-degree restrictions on `taylor` by scaling
jets parabolically by their number of derivatives (that is, by
`r, r^2` on first and second derivatives) and comparing second
differences for `r=0,1,2`.
-/

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable {I P : Type} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "Y" => (I → ℝ)
local notation "DY" => (Fin 4 → (I → ℝ))
local notation "Z" => (P × Jet2 (I → ℝ))

abbrev Quadratic (I : Type) [Fintype I] :=
  (Fin 4 → I → ℝ) →L[ℝ] (Fin 4 → I → ℝ) →L[ℝ] I → ℝ

structure Shape (W : Form P I) (u : Y) : Prop where
  smooth (p : P) : W.smoothAt (p, u)
  near : ∀ᶠ x in 𝓝 u, ∃ Q : Quadratic I,
    (∀ d, W.rhs (0, x, d) = Q d d) ∧
    ∀ p, W.a (p, x) = W.a (0, x) ∧
      ∃ L : DY →L[ℝ] Y, ∀ d,
        W.rhs (p, x, d) = W.rhs (p, x, 0) + L d + Q d d

/-- Parameter zero, constant field. -/
def flat (u : Y) : Z := (0, (u, 0), 0)

/-- The table for the homogeneous equation. -/
def topTable (W : Form P I) (u : Y) : Table (JetIx I) I ℝ :=
  taylor W (flat u)

namespace Shape

def dil (r : ℝ) : Jet2 Y →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => (0, (v.1.1, r • v.1.2), r^2 • v.2)
    map_add' := by intros; simp [smul_add]
    map_smul' := by
      intro s v
      simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk, smul_zero]
      rw [smul_comm r, smul_comm (r^2)] }

theorem dil_one (v : Jet2 Y) : dil 1 v = ((0 : P), v) := by
  change (_, (_, (1:ℝ) • _), (1:ℝ)^2 • _) = _
  simp

theorem dil_jetBasis (r : ℝ) (i : JetIx I) :
    dil r (jetBasis ℝ i) = r^(order i.1) • ((0 : P), jetBasis ℝ i) := by
  classical
  have hc (v : Jet2 Y) (j : JetIx I) :
      coords (dil (P := P) r v).2 j = r^(order j.1) * coords v j := by
    rcases j with ⟨k, j⟩
    cases k <;> simp only [order, pow_zero, one_mul, pow_one] <;> rfl
  rw [Prod.smul_mk, smul_zero]
  refine Prod.ext rfl ((coordsEquiv ℝ).injective ?_)
  change coords (dil (P := P) r _).2 = coords (_ • _)
  funext j
  rw [hc, coords_smul, Pi.smul_apply, smul_eq_mul, coords_jetBasis]
  by_cases h : j = i <;> simp [h]

theorem second_diff {W : Form P I} {z : Z} (h : Shape W z.2.1.1) :
    (fun v => W.resid (z + dil 2 v) - W.resid (z + dil 1 v) -
      W.resid (z + dil 1 v) + W.resid (z + dil 0 v)) =ᶠ[𝓝 0]
    (fun v => W.resid (flat z.2.1.1 + dil 1 v) + W.resid (flat z.2.1.1 + dil 1 v)) := by
  obtain ⟨p, ⟨u, d⟩, g⟩ := z
  have ht : Tendsto (fun v : Jet2 Y => u + v.1.1) (𝓝 0) (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).add (continuous_fst.fst.tendsto (0 : Jet2 Y))
  filter_upwards [ht.eventually h.near] with v hv
  obtain ⟨Q, hQ, hall⟩ := hv
  obtain ⟨ha, L, hL⟩ := hall p
  have ed (r : ℝ) : dil r v = ((0 : P), (v.1.1, r • v.1.2), r^2 • v.2) := rfl
  simp only [Form.resid, flat, ed, Prod.mk_add_mk, zero_add, add_zero, ha, hQ]
  rw [hL, hL (d + (1:ℝ) • v.1.2), hL (d + (0:ℝ) • v.1.2)]
  simp only [← boxJetL_apply, pow_two, mul_smul, two_smul, one_smul, zero_smul,
    add_zero, map_add, add_apply]
  abel

private theorem iterated_diff {a b c d : E → F}
    (ha : ContDiffAt ℝ n a 0) (hb : ContDiffAt ℝ n b 0)
    (hc : ContDiffAt ℝ n c 0) (hd : ContDiffAt ℝ n d 0)
    (h : a - b - b + c =ᶠ[𝓝 0] d + d) (v : Fin n → E) :
    let D := fun f => iteratedFDeriv ℝ n f 0 v
    D a - D b - D b + D c = D d + D d := by
  have he := (h.iteratedFDeriv ℝ n).eq_of_nhds
  rw [iteratedFDeriv_add_apply (f := a - b - b) ((ha.sub hb).sub hb) hc,
    iteratedFDeriv_sub_apply (f := a - b) (ha.sub hb) hb, iteratedFDeriv_sub_apply ha hb,
    iteratedFDeriv_add_apply hd hd] at he
  exact DFunLike.congr_fun he v

private theorem iterated_resid {W : Form P I} {z : Z}
    (h : Shape W z.2.1.1) (v : Fin n → Jet2 Y) :
    let D := fun w r => iteratedFDeriv ℝ n W.resid w (fun i => dil r (v i))
    D z 2 - D z 1 - D z 1 + D z 0 = D (flat z.2.1.1) 1 + D (flat z.2.1.1) 1 := by
  have hz : ContDiffAt ℝ ∞ W.resid z := (h.smooth _).resid
  have hf : ContDiffAt ℝ ∞ W.resid (flat z.2.1.1) := by
    apply Form.smoothAt.resid
    exact h.smooth _
  have hs (w : Z) (hw : ContDiffAt ℝ ∞ W.resid w) (r : ℝ) :
      ContDiffAt ℝ n (fun x => W.resid (w + dil r x)) 0 :=
    (ContDiffAt.comp 0 (f := fun x => w + dil r x)
      (show ContDiffAt ℝ ∞ W.resid _ from by simpa)
      (contDiffAt_const.add (dil (I := I) (P := P) r).contDiff.contDiffAt)).of_le
      (by exact_mod_cast le_top (α := ℕ∞))
  have he := iterated_diff (hs _ hz 2) (hs _ hz 1) (hs _ hz 0)
    (hs _ hf 1) (second_diff h) v
  dsimp only at he
  simp only [iterated_affine _ hz, iterated_affine _ hf] at he
  exact he

/-- Interpolation on a Taylor coefficient of degree `d`. -/
private theorem taylor_diff {W : Form P I} {z : Z} (h : Shape W z.2.1.1)
    (i : Fin n → JetIx I) (j : I) :
    (2 ^ jetDegree i - 2 + 0 ^ jetDegree i) * taylor W z n i j =
      2 * topTable W z.2.1.1 n i j := by
  have he := iterated_resid (z := z) h (fun l => jetBasis ℝ (i l))
  dsimp only at he
  simp_rw [dil_jetBasis, ContinuousMultilinearMap.map_smul_univ, Finset.prod_pow_eq_pow_sum] at he
  have he' := congrFun he j
  simp only [topTable, taylor, jetDegree, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    smul_eq_mul, one_pow, one_mul] at he' ⊢
  linear_combination -(n.factorial : ℝ)⁻¹ * he'

private theorem scalar_pos {d : ℕ} (hd : 2 < d) : (2 : ℝ) < 2 ^ d - 2 + 0 ^ d := by
  have : (2 : ℝ)^2 < 2^d := pow_lt_pow_right₀ (by norm_num) hd
  rw [zero_pow (by omega)]
  linarith only [this]

private theorem scalar_ne {d : ℕ} (hd : d ≠ 2) : (2 : ℝ) ^ d - 2 + 0 ^ d ≠ 2 := by
  rcases lt_or_gt_of_ne hd with h | h
  · interval_cases d <;> norm_num
  · exact (scalar_pos h).ne'

theorem vanish {W : Form P I} {u : Y} (h : Shape W u)
    {i : Fin n → JetIx I} (hi : jetDegree i ≠ 2) :
    topTable W u n i = 0 := by
  funext j
  exact (mul_eq_mul_right_iff.mp (taylor_diff (z := flat u) h i j)).resolve_left (scalar_ne hi)

theorem taylor_two {W : Form P I} {z : Z} (h : Shape W z.2.1.1)
    {i : Fin n → JetIx I} (hi : jetDegree i = 2) :
    taylor W z n i = topTable W z.2.1.1 n i := by
  funext j
  have he := taylor_diff h i j
  rw [hi, show (2 : ℝ)^2 - 2 + 0^2 = 2 by norm_num] at he
  exact mul_left_cancel₀ (by norm_num) he

theorem taylor_high {W : Form P I} {z : Z} (h : Shape W z.2.1.1)
    {i : Fin n → JetIx I} (hi : 2 < jetDegree i) :
    taylor W z n i = 0 := by
  funext j
  have he := taylor_diff h i j
  rw [h.vanish hi.ne', Pi.zero_apply, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (lt_trans (by norm_num) (scalar_pos hi)).ne'

theorem tick_eq {W : Form P I} {z : Z} (h : Shape W z.2.1.1) :
    tick (taylor W z) = tick (topTable W z.2.1.1) := by
  funext n i j
  unfold tick
  by_cases hi : jetDegree i = 2
  · rw [ite_eq_left hi, ite_eq_left hi, h.taylor_two hi]
  · simp [hi]

theorem flat_resid {W : Form P I} {u : Y} (h : Shape W u) :
    W.resid (flat u) = 0 := by
  obtain ⟨_, hq, _⟩ := h.near.self_of_nhds
  simp [Form.resid, flat, hq, ← boxJetL_apply]

/-- Interpolation at degree one (first derivative) and base jet:
the second difference on the LHS tests only Hessian directions and
the RHS is twice the arbitrary directional derivative. -/
theorem flat_linear {W : Form P I} {u : Y} (h : Shape W u) (v : Jet2 Y) :
    fderiv ℝ W.resid (flat u) (0, v) = - boxJet (W.a (0, u)) v.2 := by
  have he := iterated_resid (z := flat u) h (fun _ : Fin 1 => v)
  dsimp only at he
  simp_rw [iteratedFDeriv_one_apply] at he
  let w : Z := (0, 0, v.2)
  have ed : dil 2 v - dil 1 v - dil 1 v + dil 0 v = w + w := by
    have e (r : ℝ) : dil r v = ((0 : P), (v.1.1, r • v.1.2), r^2 • v.2) := rfl
    simp only [w, e, Prod.mk_sub_mk, Prod.mk_add_mk, pow_two, mul_smul, two_smul, one_smul,
      zero_smul, sub_self, add_zero]
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) ?_) <;> dsimp <;> abel
  rw [← map_sub, ← map_sub, ← map_add, ed, map_add, dil_one] at he
  have hw : fderiv ℝ W.resid (flat u) w = - boxJet (W.a (0, u)) v.2 := by
    simpa [w, flat, Prod.mk_zero_zero, ← boxJetL_apply] using
      Form.smoothAt.fderiv_resid (z := flat u) (h.smooth _) 0 (0, v.2)
  rw [hw] at he
  apply smul_right_injective Y (show (2 : ℝ) ≠ 0 by norm_num)
  simp only [two_smul]
  exact he.symm

end Shape

/-! ## Identification of mixed residuals -/

section
variable [Fintype α]

/-- Complexification of a real column. -/
def cc {J : Type} (x : J → ℝ) (j : J) : ℂ := x j

theorem cc_smul {J : Type} (c : ℝ) (x : J → ℝ) :
    cc (c • x) = c • cc x := by
  funext j
  simp [cc, Complex.real_smul]

theorem fourier_cc (ζ : V 4) (x : Y) (i : JetIx I) :
    fourier ζ (cc x) i =
      Complex.I ^ order i.1 * Complex.ofReal (coords (expJet ζ x) i) := by
  rcases i with ⟨i, j⟩
  cases i <;> simp [fourier, cc, fourierFactor, order, coords, expJet, expJet1, jetProj,
    Complex.I_sq, mul_assoc]

/-- For real columns, Fourier mixing for a pure two-derivative
table is minus real exponential mixing with the same table. -/
def rsrc (T : Table (JetIx I) I ℝ) (k : α → V 4) (x : Finset α → Y)
    (S : Finset α) : Y :=
  -mix T (fun A => coords (expJet (freq k A) (x A))) S 1

theorem src_cc {W : Form P I} {u : Y} (h : Shape W u)
    (k : α → V 4) (x : Finset α → Y) :
    src (topTable W u) k (fun A => cc (x A)) S 1 = cc (rsrc (topTable W u) k x S) := by
  funext j
  simp only [src, rsrc, mix, Pi.one_apply, one_mul, fourier_cc, prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, cc, Pi.neg_apply, Complex.ofReal_neg,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
  by_cases hi : jetDegree i = 2
  · rw [tick, ite_eq_left hi, show (∑ l, order (i l).1) = 2 from hi, Complex.I_sq]
    simp
  · simp [tick, hi, h.vanish hi]

theorem box_expJet (a : Mat 4 4) (ζ : V 4) (x : E) :
    boxJet a (expJet ζ x).2 = bil a ζ ζ • x := by
  simp only [boxJet, expJet, bil, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_smul, ← mul_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1; ring

/-- Characteristic denominator, for the ordinary (no write pole)
recursion. -/
def charDen (a : Mat 4 4) (k : α → V 4) (S : Finset α) : ℝ :=
  bil a (freq k S) (freq k S)

variable [DecidableEq α] {k : α → V 4} {u : Masks α → V 4 → E}

omit [DecidableEq α] in
theorem Mode.base_j2 (h : Mode k u) : j2 (u 0) 0 = ((u 0 0, 0), 0) := by
  classical
  have he := h.mx_j2 (S := ∅)
  rw [mx_empty, mx_empty, freq, sum_empty] at he
  simp only [he, expJet, expJet1, Pi.zero_apply, zero_smul]
  rfl

variable [FiniteDimensional ℝ P]

theorem mx_resid {W : Form P I} {u : Masks α → V 4 → Y} {b : Y}
    (h : Shape W b) (hu : Mode k u) (hu0 : u 0 0 = b) (hS : S.Nonempty) :
    mx (fun t => W.resid (0, j2 (u t) 0)) S =
      -(charDen (W.a (0, b)) k S • mx (fun t => u t 0) S) +
        rsrc (topTable W b) k (mx (fun t => u t 0)) S := by
  let v := fun t => ((0 : P), j2 (u t) 0)
  have hv : Reg v := contDiffAt_const.prodMk hu.two.reg
  have e0 : v 0 = flat b := by simp [v, hu.base_j2, hu0, flat]
  have hcd : ContDiffAt ℝ ∞ W.resid (v 0) := by
    rw [e0]
    apply Form.smoothAt.resid
    exact h.smooth _
  have m (A) : mx v A = (0, expJet (freq k A) (mx (fun t => u t 0) A)) := by
    unfold v
    rw [mx_pair contDiffAt_const hu.two.reg, hu.mx_j2, mx, Taylor.coeff_zero]
  rw [mx_chain hcd hv hS, m, e0, h.flat_linear, box_expJet, rsrc, topTable, mix_taylor]
  simp only [m, charDen, Pi.one_apply, one_smul, neg_smul, sum_neg_distrib, neg_neg]

end

/-! ## Simple resonances -/

/-- All leaves and sums of size `m` null, all intermediate sums
nonnull. Typical use: `m` is the number of labels (single output),
or one less (crossing). -/
structure Resonance (a : Mat 4 4) (k : α → V 4) (m : ℕ) : Prop where
  two : 2 ≤ m
  one (i) : charDen a k {i} = 0
  off (S : Finset α) : 2 ≤ S.card → S.card < m → charDen a k S ≠ 0
  root (S : Finset α) : S.card = m → charDen a k S = 0

section
variable [Fintype α]

/-- Ordinary output at slot set `S`. At `univ` this is definitionally
`kernel ... false`. -/
def output (T : Table (JetIx I) I ℝ) (k : α → V 4) (den : Finset α → ℝ) (S : Finset α)
    (h : α → I → ℂ) : I → ℂ :=
  src T k (amp T k den h) S 1

theorem output_slotLinear (T : Table (JetIx I) I ℝ) (k : α → V 4)
    (den : Finset α → ℝ) : SlotLinear ℂ S (output T k den S) :=
  fun m x y z h => Blend.Rel.src _ _ _ fun _ ha _ =>
    amp_slotLinear _ _ _ ha m x y z h

theorem rsrc_congr {T : Table (JetIx I) I ℝ} {k : α → V 4} {x y : Finset α → Y}
    (h : ∀ A, A.Nonempty → A ⊂ S → x A = y A) :
    rsrc T k x S = rsrc T k y S :=
  congrArg Neg.neg (mix_congr_input fun _ ha hs => by rw [h _ ha hs])

theorem rsrc_singleton (T : Table (JetIx I) I ℝ) (k : α → V 4)
    (x : Finset α → Y) (i : α) :
    rsrc T k x {i} = 0 := by
  funext j
  rw [rsrc, Pi.neg_apply, mix, card_singleton, Icc_eq_empty_of_lt (by decide), sum_empty, neg_zero]
  rfl

variable [DecidableEq α]

/-- Squarefree solution below order `m`. -/
structure Solves (W : Form P I) (b : Y) (k : α → V 4) (m : ℕ) (h : α → Y)
    (u : Masks α → V 4 → Y) : Prop where
  mode : Mode k u
  base : u 0 0 = b
  leaf (i) : mx (fun t => u t 0) {i} = h i
  zero (S : Finset α) : S.card < m → mx (fun t => W.resid (0, j2 (u t) 0)) S = 0

variable [FiniteDimensional ℝ P] {W : Form P I} {b : I → ℝ} {k : α → V 4}
  {m : ℕ} {h : α → I → ℝ} {u : Masks α → V 4 → I → ℝ}

theorem exists_solves (hw : Shape W b) (hr : Resonance (W.a (0, b)) k m)
    (h : α → Y) :
    ∃ u, Solves W b k m h u := by
  let den := charDen (W.a (0, b)) k
  let T := topTable W b
  let op := fun x S => (den S)⁻¹ • rsrc T k x S
  obtain ⟨u, hu, hm⟩ := exists_mode k (fun S => if S.Nonempty then slotRoll h op S else b)
  have hu0 : u 0 0 = b := by simpa [mx_empty] using hm ∅
  refine ⟨u, hu, hu0, ?_, ?_⟩
  · intro i
    rw [hm, ite_eq_left (singleton_nonempty _), slotRoll_singleton]
  · intro A hlt
    rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [mx_empty, hu.base_j2, hu0]
      exact hw.flat_resid
    rw [mx_resid hw hu hu0 hA]
    rcases Nat.eq_or_lt_of_le hA.card_pos with hc | hc
    · obtain ⟨i, rfl⟩ := card_eq_one.mp hc.symm
      rw [hr.one, rsrc_singleton]
      simp
    · rw [hm A, ite_eq_left hA, slotRoll_step _ _ hc]
      · change -(den A • (den A)⁻¹ • rsrc T k (slotRoll h op) A) + _ = 0
        rw [smul_inv_smul₀ (show den A ≠ 0 from hr.off A hc hlt), neg_add_eq_zero]
        exact rsrc_congr fun B hB _ => by rw [hm, ite_eq_left hB]
      · unfold op; exact fun _ _ hxy => congrArg _ (rsrc_congr hxy)

/-- Identification at a resonant root. There is no condition
on the family coefficient itself at that order. -/
theorem Solves.output_eq (hu : Solves W b k m h u) (hw : Shape W b)
    (hr : Resonance (W.a (0, b)) k m) (hS : S.card = m) :
    output (topTable W b) k (charDen (W.a (0, b)) k) S (fun i => cc (h i)) =
      cc (mx (fun t => W.resid (0, j2 (u t) 0)) S) := by
  let den := charDen (W.a (0, b)) k
  let T := topTable W b
  let x := mx (fun t => u t 0)
  let A := amp T k den (fun i => cc (h i))
  have hs : S.Nonempty := card_pos.mp (by have := hr.two; omega)
  rw [mx_resid hw hu.mode hu.base hs, hr.root _ hS, zero_smul, neg_zero, zero_add,
    ← src_cc hw]
  apply src_congr_input
  intro B hB hp
  change A B = cc (x B)
  induction B, hB using slotInduction with
  | leaf i =>
    unfold A x
    rw [amp_singleton, hu.leaf]
  | step B hb ih =>
    have lt : B.card < m := hS ▸ card_lt_card hp
    have en : den B • x B = rsrc T k x B := by
      have hz := hu.zero B lt
      rw [mx_resid hw hu.mode hu.base (card_pos.mp (by omega)), neg_add_eq_zero] at hz
      exact hz
    have es : src T k A B 1 = cc (den B • x B) := by
      rw [en]
      exact Eq.trans (src_congr_input _ _ (v := fun C => cc (x C)) fun C hc hcb =>
        ih C hc hcb (hcb.trans hp)) (src_cc hw k x)
    have step : A B = (den B)⁻¹ • src T k A B 1 := amp_step _ _ _ _ hb
    rw [step, es, cc_smul, inv_smul_smul₀ (show den B ≠ 0 from hr.off B hb lt)]

end

/-! ## Quadratic term

We also need a direct formula at degree two, off resonance as
well. Both terms of the residual at parameter zero end in a
differentiated-field factor. If the family has zero field mask
coefficient at a pair, only the cross terms contribute.
-/

section
variable [Fintype α] [DecidableEq α] {a b : α}

theorem mx_bilinear_two (B : E →L[ℝ] F →L[ℝ] G) {f : Masks α → E} {g : Masks α → F}
    (hf : Reg f) (hg : Reg g) (hab : a ≠ b) (hg0 : g 0 = 0) (h : mx g {a,b} = 0) :
    mx (fun t => B (f t) (g t)) {a,b} =
      B (mx f {a}) (mx g {b}) + B (mx f {b}) (mx g {a}) := by
  have hp : ({a,b} : Finset α).powerset = {{a,b}, {b}, {a}, ∅} := by
    rw [powerset_insert, ← insert_empty_eq, powerset_insert]
    simp only [powerset_empty, image_singleton, singleton_union, image_insert, insert_empty_eq]
    ext; simp [or_comm, or_left_comm, or_assoc]
  rw [mx_bilinear B hf hg, hp]
  have ed : ({a,b} : Finset α) \ {a} = {b} := by rw [pair_comm]; simp [hab.symm]
  simp [hab, hab.symm, h, mx_empty, hg0, ed]

theorem mx_clm_two {f : Masks α → E →L[ℝ] F} {g : Masks α → E}
    (hf : Reg f) (hg : Reg g) (hab : a ≠ b) (hg0 : g 0 = 0) (h : mx g {a,b} = 0) :
    mx (fun t => f t (g t)) {a,b} =
      mx f {a} (mx g {b}) + mx f {b} (mx g {a}) :=
  mx_bilinear_two (ContinuousLinearMap.id ℝ _) hf hg hab hg0 h

theorem mx_clm_singleton {f : Masks α → E →L[ℝ] F} {g : Masks α → E}
    (hf : Reg f) (hg : Reg g) (hg0 : g 0 = 0) :
    mx (fun t => f t (g t)) {a} = f 0 (mx g {a}) := by
  apply mx_clm_top hf hg
  intro A hA
  have := card_lt_card hA
  simp at this
  rw [this, mx_empty, hg0]

theorem mx_fst {f : Masks α → E × F} (hf : Reg f) :
    mx (fun t => (f t).1) S = (mx f S).1 := mx_clm (ContinuousLinearMap.fst ℝ E F) hf

theorem mx_snd {f : Masks α → E × F} (hf : Reg f) :
    mx (fun t => (f t).2) S = (mx f S).2 := mx_clm (ContinuousLinearMap.snd ℝ E F) hf

theorem expJet_zero (ζ : V 4) : expJet ζ (0 : E) = 0 := by
  simp only [expJet, expJet1, smul_zero]
  rfl

/-- Polarized quadratic interaction, in residual normalization.
`A` is the field-dependent principal matrix. -/
def interaction (A : Y → Mat 4 4) (v : Y) (Q : Quadratic I)
    (ζ ξ : V 4) (x y : Y) : Y :=
  let d := (expJet1 ζ x).2
  let e := (expJet1 ξ y).2
  Q d e + Q e d -
    (bil (fderiv ℝ A v x) ξ ξ • y + bil (fderiv ℝ A v y) ζ ζ • x)

variable {k : α → V 4} {W : Form P I} {v : I → ℝ} {Q : (I → ℝ) → Quadratic I}

structure QuadShape (W : Form P I) (v : Y) (Q : Y → Quadratic I) : Prop extends Shape W v where
  smoothQ : ContDiffAt ℝ ∞ Q v
  pure : ∀ᶠ x in 𝓝 v, ∀ d, W.rhs (0, x, d) = Q x d d

theorem mx_interaction {u : Masks α → V 4 → Y} (hw : QuadShape W v Q)
    (hu : Mode k u) (hv : u 0 0 = v) (hab : a ≠ b)
    (h : mx (fun t => u t 0) {a,b} = 0) :
    mx (fun t => W.resid (0, j2 (u t) 0)) {a,b} =
      interaction (fun x => W.a (0,x)) v (Q v) (k a) (k b)
        (mx (fun t => u t 0) {a}) (mx (fun t => u t 0) {b}) := by
  subst v
  let F := fun t => j2 (u t) 0
  let A := fun x => W.a (0, x)
  let d := fun t => (F t).1.2
  have hF : Reg F := hu.two.reg
  have hd : Reg d := hF.fst.snd
  have hA : ContDiffAt ℝ ∞ A (u 0 0) :=
    (hw.smooth 0).1.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hp : Reg (fun t => A (u t 0)) := hA.comp (f := fun t => u t 0) _ hu.reg
  have hq : Reg (fun t => Q (u t 0)) := hw.smoothQ.comp (f := fun t => u t 0) _ hu.reg
  have e0 : F 0 = _ := hu.base_j2
  have d0 : d 0 = 0 := by simp [d, e0]
  have ej : mx F {a,b} = 0 := by
    unfold F
    rw [hu.mx_j2, h, expJet_zero]
  have e : (fun t => W.resid (0, F t)) =ᶠ[𝓝 0]
      fun t => Q (u t 0) (d t) (d t) - boxJetL Y (A (u t 0)) (F t).2 := by
    filter_upwards [hu.reg.continuousAt.eventually hw.pure] with t ht
    rw [Form.resid, neg_sub]
    exact congrArg (· - _) (ht (d t))
  have hbox : Reg (fun t => boxJetL Y (A (u t 0))) := (boxJetL Y).contDiff.comp_contDiffAt _ hp
  rw [mx_congr e,
    mx_sub ((hq.clm_apply hd).clm_apply hd) (hbox.clm_apply hF.snd),
    mx_clm_two (hq.clm_apply hd) hd hab d0 (by unfold d; rw [mx_snd hF.fst, mx_fst hF, ej]; rfl),
    mx_bilinear_two _ hp hF.snd hab (by rw [e0]) (by rw [mx_snd hF, ej]; rfl)]
  simp only [mx_clm_singleton hq hd d0, mx_singleton_comp _ hu.reg hA]
  unfold d
  simp only [mx_snd hF.fst, mx_fst hF, mx_snd hF]
  simp only [F, hu.mx_j2, freq, sum_singleton, boxJetL_apply, box_expJet]
  rfl

theorem output_two_real [FiniteDimensional ℝ P] (hw : QuadShape W v Q)
    (k : α → V 4) (den : Finset α → ℝ) (h : α → Y) (hab : a ≠ b) :
    output (topTable W v) k den {a,b} (fun i => cc (h i)) =
      cc (interaction (fun x => W.a (0,x)) v (Q v) (k a) (k b) (h a) (h b)) := by
  obtain ⟨u, hu, mxu⟩ := exists_mode k
    (fun S => if S.card = 0 then v else if S.card = 1 then ∑ i ∈ S, h i else 0)
  have hv : u 0 0 = v := by simpa [mx_empty] using mxu ∅
  have hone (i) : mx (fun t => u t 0) {i} = h i := by simp [mxu]
  have hzero : mx (fun t => u t 0) {a,b} = 0 := by simp [mxu, hab]
  rw [← hone, ← hone, ← mx_interaction hw hu hv hab hzero,
    mx_resid hw.toShape hu hv (insert_nonempty ..), hzero, smul_zero, neg_zero, zero_add,
    ← src_cc hw.toShape]
  apply src_congr_input
  intro A hA hsub
  have : A.card = 1 := by
    have := hA.card_pos
    have := card_lt_card hsub
    have := card_pair hab
    omega
  obtain ⟨i, rfl⟩ := card_eq_one.mp this
  rw [amp_singleton, hone]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc
