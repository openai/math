module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Symbol
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Maximum principle and Liouville theorem

First basic identities for the Hessian trace and the second derivative test.

Functions may be merely differentiable at finitely many hyperplanes.
For the Liouville theorem we reflect and use an elementary maximum
principle on an infinite slab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Matrix Topology FastInstances FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

/-! ## Hessian trace -/

@[expose] public section
open SmoothBranching.Extensions

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def trLap (g : Mat n n) (u : V n → E) (x : V n) : E :=
  ∑ i, ∑ j, g i j • hess u x i j

variable (g : Mat n n) {u v : V n → E} {x : V n}

theorem spd_iff : SPD g ↔ g.PosDef := by
  simp only [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm,
    star_trivial]
  exact ⟨fun h => ⟨h.symm, h.pos⟩, fun h => ⟨h.1, fun _ hx => h.2 hx⟩⟩

theorem spd_one (n : ℕ) : SPD (1 : Mat n n) :=
  (spd_iff _).mpr Matrix.PosDef.one

open scoped MatrixOrder in
theorem factor_of_posSemidef {g : Mat n n} (h : g.PosSemidef) :
    ∃ M : Mat n n, g = M * Mᵀ := by
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp h.nonneg
  exact ⟨M, by simpa [Matrix.star_eq_conjTranspose] using hM⟩

theorem SPD.factor {g : Mat n n} (h : SPD g) :
    ∃ M : Mat n n, IsUnit M ∧ g = M * Mᵀ := by
  have h' := (spd_iff _).mp h
  obtain ⟨M, rfl⟩ := factor_of_posSemidef h'.posSemidef
  refine ⟨M, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_), rfl⟩
  have hp := h'.det_pos
  rw [Matrix.det_mul] at hp
  exact left_ne_zero_of_mul hp.ne'

/-! ## Linearity -/

theorem trLap_congr (h : u =ᶠ[𝓝 x] v) : trLap g u x = trLap g v x :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (_ • ·) (h.pds_eq (l := [i,j]))

theorem trLap_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    trLap g (u + v) x = trLap g u x + trLap g v x := by
  have h (i j) : hess (u + v) x i j = hess u x i j + hess v x i j :=
    pds_add (l := [i,j]) hu hv
  simp only [trLap, h, smul_add, Finset.sum_add_distrib]

theorem trLap_smul (a : ℝ) (u : V n → E) (x) :
    trLap g (a • u) x = a • trLap g u x := by
  have h (i j) : hess (a • u) x i j = a • hess u x i j :=
    pds_const_smul (l := [i,j]) _
  simp only [trLap, h, smul_comm _ a, Finset.smul_sum]

theorem trLap_neg (u : V n → E) (x) : trLap g (-u) x = -trLap g u x := by
  simpa using trLap_smul g (-1) u x

theorem trLap_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    trLap g (u - v) x = trLap g u x - trLap g v x := by
  rw [sub_eq_add_neg, trLap_add g hu (v := -v) hv.neg, trLap_neg, sub_eq_add_neg]

theorem trLap_map (L : E →L[ℝ] F) (hu : ContDiffAt ℝ 2 u x) :
    trLap g (L ∘ u) x = L (trLap g u x) := by
  have h (i j) : hess (L ∘ u) x i j = L (hess u x i j) :=
    pds_clm_comp (l := [i,j]) L hu
  simp only [trLap, h, map_sum, map_smul]

theorem trLap_one (u : V n → E) (x) :
    trLap 1 u x = ∑ i, hess u x i i := by
  simp [trLap, Matrix.one_apply]

theorem trLap_const (a : E) (x) :
    trLap g (fun _ => a) x = 0 := by
  have h (i j) : hess (fun _ => a) x i j = 0 :=
    pds_const (l := [i,j]) (by simp) a
  simp only [trLap, h, smul_zero, Finset.sum_const_zero]

theorem trLap_clm (L : V n →L[ℝ] E) (x) : trLap g L x = 0 := by
  have h (i j) : hess L x i j = 0 := by
    rw [hess, show pd j L = fun _ => L (Pi.single j 1) from funext fun _ => pd_clm L,
      pd_const]
  simp only [trLap, h, smul_zero, Finset.sum_const_zero]

theorem trLap_sum {ι : Type*} (s : Finset ι) {u : ι → V n → E}
    (hd : ∀ i ∈ s, ContDiffAt ℝ 2 (u i) x) :
    trLap g (∑ i ∈ s, u i) x = ∑ i ∈ s, trLap g (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact trLap_const _ 0 _
  | insert i s hi ih =>
    have hds : ∀ j ∈ s, ContDiffAt ℝ 2 (u j) x :=
      fun j hj => hd j (Finset.mem_insert_of_mem hj)
    have hcd : ContDiffAt ℝ 2 (∑ i ∈ s, u i) x := by
      rw [show (∑ i ∈ s, u i) = fun y => ∑ i ∈ s, u i y from funext fun _ => Finset.sum_apply ..]
      exact ContDiffAt.sum hds
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      trLap_add g (hd i (Finset.mem_insert_self ..)) hcd, ih hds]

/-- Square of a linear form. -/
theorem trLap_sq (l : V n →L[ℝ] ℝ) (x) :
    trLap g (fun z => l z ^ 2) x =
      2 * ((fun i => l (Pi.single i 1)) ⬝ᵥ (g *ᵥ (fun i => l (Pi.single i 1)))) := by
  let a (i) := l (Pi.single i 1)
  have h₁ (j) : pd j (fun z => l z ^ 2) = fun z => (2 * a j) * l z := by
    funext z
    simp only [sq]
    rw [pd_fun_mul l.differentiableAt l.differentiableAt, pd_clm]
    unfold a
    ring
  have h₂ (i j) : hess (fun z => l z ^ 2) x i j = (2 * a j) * a i := by
    rw [hess, h₁, pd_const_mul, pd_clm]
  simp only [trLap, h₂, a, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem trLap_sq_pos {g : Mat n n} (hg : SPD g) {l : V n →L[ℝ] ℝ} (hl : l ≠ 0) (x) :
    0 < trLap g (fun z => l z ^ 2) x := by
  rw [trLap_sq]
  refine mul_pos (by norm_num) (hg.pos _ fun h => hl ?_)
  apply ContinuousLinearMap.ext
  intro v
  have h' (i) : l (Pi.single i 1) = 0 := congrFun h i
  rw [clm_apply_eq_sum]
  simp only [h', smul_zero, Finset.sum_const_zero, zero_apply]

/-! ## Second derivatives along lines -/

def dir₂ (u : V n → E) (x w : V n) : E :=
  deriv (deriv (fun t : ℝ => u (x + t • w))) 0

theorem hess_eq (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    hess u x i j = fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single j 1) := by
  refine (pds_eq_iteratedFDeriv (l := [i,j]) hu).trans ?_
  exact iteratedFDeriv_two_apply u x _

private theorem line (x w : V n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • w) w t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add x

private theorem tendsto_line (x w : V n) :
    Tendsto (fun s : ℝ => x + s • w) (𝓝 0) (𝓝 x) := by
  simpa only [ContinuousAt, zero_smul, add_zero] using (line x w 0).continuousAt

theorem dir₂_eq (hu : ContDiffAt ℝ 2 u x) (w : V n) :
    dir₂ u x w = fderiv ℝ (fderiv ℝ u) x w w := by
  have hd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) (x + (0:ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact ((hu.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h := (hd.comp_hasDerivAt
    (f := fun t : ℝ => x + t • w) 0 (line x w 0)).clm_apply (hasDerivAt_const _ w)
  rw [map_zero, add_zero] at h
  unfold dir₂
  refine (h.congr_of_eventuallyEq ?_).deriv
  filter_upwards [(tendsto_line x w).eventually (hu.eventually (by simp))] with t ht
  exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => x + t • w) t (line x w t)).deriv

theorem dir₂_single (hu : ContDiffAt ℝ 2 u x) (i) :
    dir₂ u x (Pi.single i 1) = hess u x i i :=
  (dir₂_eq hu _).trans (hess_eq hu i i).symm

theorem dir₂_sum (hu : ContDiffAt ℝ 2 u x) (w : V n) :
    dir₂ u x w = ∑ i, ∑ j, (w i * w j) • hess u x i j := by
  rw [dir₂_eq hu, clm_apply_eq_sum (fderiv ℝ (fderiv ℝ u) x),
    sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, clm_apply_eq_sum, Finset.smul_sum]
  simp only [mul_smul, hess_eq hu]

theorem trLap_factor {m : ℕ} (M : Mat n m) (hu : ContDiffAt ℝ 2 u x) :
    trLap (M * Mᵀ) u x = ∑ k, dir₂ u x (fun i => M i k) := by
  simp only [trLap, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul, dir₂_sum hu]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- After a change of variables with linear part M the sum of pure
second derivatives is the trace against the Gram matrix. -/
theorem trLap_of_affine {m : ℕ} {z : V m} {Φ : V m → V n} (M : Mat n m)
    (hΦ : ContDiffAt ℝ 2 Φ z)
    (he : ∀ (t : ℝ) k, Φ (z + t • Pi.single k 1) = Φ z + t • (fun i => M i k))
    (hu : ContDiffAt ℝ 2 u (Φ z)) :
    trLap 1 (u ∘ Φ) z = trLap (M * Mᵀ) u (Φ z) := by
  rw [trLap_one, trLap_factor M hu]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← dir₂_single (hu.comp _ hΦ)]
  simp only [dir₂, Function.comp_apply, he]

theorem trLap_mulVec {m : ℕ} {z : V m} (M : Mat n m)
    (hu : ContDiffAt ℝ 2 u (M *ᵥ z)) :
    trLap 1 (fun y => u (M *ᵥ y)) z = trLap (M * Mᵀ) u (M *ᵥ z) := by
  refine trLap_of_affine (Φ := fun y => M *ᵥ y) M ?_ ?_ hu
  · exact M.mulVecLin.toContinuousLinearMap.contDiff.contDiffAt
  · intros
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one]
    rfl

/-! ## The second derivative test -/

private theorem second_test {f : ℝ → ℝ} {t : ℝ} (hc : ContinuousAt f t)
    (hm : IsLocalMax f t) : deriv (deriv f) t ≤ 0 := by
  by_contra! h
  have hm' := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 t] (fun _ => f t) :=
    (hm.and hm').mono fun _ hx => le_antisymm hx.1 hx.2
  simp [he.deriv.deriv_eq] at h

variable {g} {f : V n → ℝ}

theorem dir₂_nonpos (hf : ContinuousAt f x) (hm : IsLocalMax f x)
    (w : V n) : dir₂ f x w ≤ 0 := by
  have hc : ContinuousAt f (x + (0:ℝ) • w) := by simpa using hf
  have hm' : IsLocalMax f (x + (0:ℝ) • w) := by simpa using hm
  exact second_test (hc.comp (f := fun t : ℝ => x + t • w) (line x w 0).continuousAt)
    (hm'.comp_continuous (g := fun t : ℝ => x + t • w) (line x w 0).continuousAt)

theorem trLap_nonpos_of_posSemidef (hg : g.PosSemidef)
    (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) : trLap g f x ≤ 0 := by
  obtain ⟨M, rfl⟩ := factor_of_posSemidef hg
  rw [trLap_factor M hf]
  exact Finset.sum_nonpos fun _ _ => dir₂_nonpos hf.continuousAt hm _

theorem trLap_nonpos (hg : SPD g) (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) :
    trLap g f x ≤ 0 :=
  trLap_nonpos_of_posSemidef ((spd_iff _).mp hg).posSemidef hf hm

end

/-! ## Maximum principle -/

variable {n : ℕ}

@[expose] public section

/-- Covered by finitely many affine hyperplanes. -/
inductive Planar : Set (V n) → Prop where
  | empty : Planar ∅
  | step {s t} (hs : Planar s) (l : V n →L[ℝ] ℝ) (hl : l ≠ 0)
      (a : ℝ) (h : t ⊆ s ∪ {x | l x = a}) : Planar t

namespace Planar

variable {s t : Set (V n)}

theorem plane {l : V n →L[ℝ] ℝ} (hl : l ≠ 0) (a : ℝ) :
    Planar {x | l x = a} :=
  step empty l hl a subset_union_right

theorem union (hs : Planar s) (ht : Planar t) : Planar (s ∪ t) := by
  induction ht with
  | empty => rwa [union_empty]
  | step _ l hl a h ih =>
    exact step ih l hl a (by rw [union_assoc]; exact union_subset_union Subset.rfl h)

theorem finite {l : V n →L[ℝ] ℝ} (hl : l ≠ 0)
    {s : Set ℝ} (hs : s.Finite) : Planar (l ⁻¹' s) := by
  induction s, hs using Finite.induction_on with
  | empty => exact empty
  | @insert a s _ _ ih =>
    exact step ih l hl a fun _ hx => Or.symm hx

theorem preimage (hs : Planar s) {L : V n →L[ℝ] V n} (hL : Function.Surjective L)
    {b : V n} {Φ : V n → V n} (hΦ : ∀ x, Φ x = L x + b) :
    Planar (Φ ⁻¹' s) := by
  induction hs with
  | empty => exact empty
  | step _ l hl a h ih =>
    refine step ih (l.comp L) ?_ (a - l b) ?_
    · intro e
      apply hl
      ext y
      obtain ⟨x, rfl⟩ := hL y
      exact DFunLike.congr_fun e x
    · intro x hx
      rcases h hx with e | e
      · exact Or.inl e
      · right
        change l (L x) = a - l b
        rw [eq_sub_iff_add_eq, ← map_add, ← hΦ]
        exact e

end Planar
end

/-! ## A convex perturbation with creases -/

def Supports (p : V n → ℝ) (x : V n) (l : V n →L[ℝ] ℝ) : Prop :=
  ∀ y, l y - l x ≤ p y - p x

theorem Supports.add {p q : V n → ℝ} {x} {l m}
    (hp : Supports p x l) (hq : Supports q x m) :
    Supports (p + q) x (l + m) := by
  intro y
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm (p y),
    add_apply, add_apply, add_sub_add_comm (l y)]
  exact add_le_add (hp y) (hq y)

theorem crease {s : Set (V n)} (hs : Planar s) :
    ∃ p : V n → ℝ, Continuous p ∧ (∀ x, ∃ l, Supports p x l) ∧
      ∀ x ∈ s, ∃ l m, Supports p x l ∧ Supports p x m ∧ l ≠ m := by
  induction hs with
  | empty =>
    exact ⟨fun _ => 0, continuous_const, fun _ => ⟨0, fun _ => le_rfl⟩, fun _ hx => hx.elim⟩
  | step _ l hl a h ih =>
    obtain ⟨p, hc, he, htwo⟩ := ih
    let q (x) := |l x - a|
    have hr {x} (hx : a ≤ l x) : Supports q x l := by
      intro y
      dsimp [q]
      rw [abs_of_nonneg (sub_nonneg.mpr hx)]
      linarith [le_abs_self (l y - a)]
    have hk {x} (hx : l x ≤ a) : Supports q x (-l) := by
      intro y
      change -l y - -l x ≤ |l y - a| - |l x - a|
      rw [abs_of_nonpos (sub_nonpos.mpr hx)]
      linarith [neg_le_abs (l y - a)]
    have hq (x) : ∃ k, Supports q x k :=
      (le_total a (l x)).elim (fun hx => ⟨_, hr hx⟩) (fun hx => ⟨_, hk hx⟩)
    refine ⟨p + q, hc.add (l.continuous.sub continuous_const).abs, ?_, ?_⟩
    · intro x
      obtain ⟨_, hm⟩ := he x
      obtain ⟨_, hs⟩ := hq x
      exact ⟨_, hm.add hs⟩
    · intro x hx
      rcases h hx with hx' | hx'
      · obtain ⟨_, _, h₁, h₂, hne⟩ := htwo x hx'
        obtain ⟨_, hs⟩ := hq x
        exact ⟨_, _, h₁.add hs, h₂.add hs, fun e => hne (add_right_cancel e)⟩
      · change l x = a at hx'
        obtain ⟨_, hm⟩ := he x
        refine ⟨_, _, hm.add (hr hx'.ge), hm.add (hk hx'.le), fun e => hl ?_⟩
        ext z
        exact neg_eq_self.mp (DFunLike.congr_fun (add_left_cancel e).symm z :
          -l z = l z)

theorem support_local_max {u p : V n → ℝ} {x : V n} {ε : ℝ}
    (hε : 0 < ε) (hm : IsLocalMax (u + ε • p) x)
    {l} (hl : Supports p x l) : IsLocalMax (u + ε • (l : V n → ℝ)) x := by
  filter_upwards [hm] with y hy
  change u y + ε * p y ≤ u x + ε * p x at hy
  change u y + ε * l y ≤ u x + ε * l x
  linarith [mul_le_mul_of_nonneg_left (hl y) hε.le]

theorem support_unique {u p : V n → ℝ} {x : V n} {ε : ℝ}
    (hε : 0 < ε) (hd : DifferentiableAt ℝ u x) (hm : IsLocalMax (u + ε • p) x)
    {l k} (hl : Supports p x l) (hk : Supports p x k) : l = k := by
  have h (m) (hs : Supports p x m) : fderiv ℝ u x + ε • m = 0 :=
    (hd.hasFDerivAt.add (m.hasFDerivAt.const_smul ε)).fderiv.symm.trans
      (support_local_max hε hm hs).fderiv_eq_zero
  exact smul_right_injective _ hε.ne' (add_left_cancel ((h l hl).trans (h k hk).symm))

private theorem eps_limit {a b c : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε * c) : a ≤ b := by
  have ht : Tendsto (fun ε : ℝ => b + ε * c) (𝓝[>] 0) (𝓝 b) := by
    simpa only [id, zero_mul, add_zero] using
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul_const c).const_add b
  exact ge_of_tendsto ht (Eventually.mono self_mem_nhdsWithin h)

variable {bad : Set (V n)} {C : ℝ} {z : V n} {u : V n → ℝ}

@[expose] public section

/-- Maximum principle on a compact set. For flexibility one can take
any preferred "boundary": at each point, either supply the desired
estimate, or give an interior differential condition. -/
theorem maximum_compact (hn : 0 < n)
    {s : Set (V n)} (hs : IsCompact s) (hbad : Planar bad)
    (hc : ContinuousOn u s)
    (h : ∀ x ∈ s, u x ≤ C ∨
      (s ∈ 𝓝 x ∧ DifferentiableAt ℝ u x ∧
      (x ∉ bad → ContDiffAt ℝ 2 u x ∧ ∃ g, SPD g ∧ 0 ≤ trLap g u x)))
    (hz : z ∈ s) :
    u z ≤ C := by
  let l : V n →L[ℝ] ℝ := .proj ⟨0, hn⟩
  have hl : l ≠ 0 := fun e => one_ne_zero (α := ℝ) (DFunLike.congr_fun e (fun _ => 1))
  let q (x) := l x ^ 2
  have hq : ContDiff ℝ 2 q := l.contDiff.pow 2
  obtain ⟨p, hp, hsupp, htwo⟩ := crease hbad
  obtain ⟨B, hB⟩ := hs.bddAbove_image (hq.continuous.add hp).continuousOn
  apply eps_limit (c := B - (q z + p z))
  intro ε hε
  obtain ⟨x, hx, hm⟩ := hs.exists_isMaxOn ⟨_, hz⟩
    (f := (u + ε • q) + ε • p)
    ((hc.add (hq.continuous.continuousOn.const_smul ε)).add
      (hp.continuousOn.const_smul ε))
  rcases h x hx with hx' | ⟨hnh, hd, hgood⟩
  · have hmz : (u z + ε * q z) + ε * p z ≤ (u x + ε * q x) + ε * p x := hm hz
    linarith [mul_le_mul_of_nonneg_left (show q x + p x ≤ B from hB ⟨x, hx, rfl⟩) hε.le]
  have hm' := hm.isLocalMax hnh
  have hnb : x ∉ bad := by
    intro hb
    obtain ⟨_, _, h₁, h₂, hne⟩ := htwo x hb
    exact hne (support_unique hε (u := u + ε • q)
      (hd.add (((hq.differentiable (by simp)) x).const_smul ε)) hm' h₁ h₂)
  obtain ⟨hu, g, hg, hpos⟩ := hgood hnb
  obtain ⟨L, hs⟩ := hsupp x
  have hqε : ContDiffAt ℝ 2 (ε • q) x := hq.contDiffAt.const_smul ε
  have hL : ContDiffAt ℝ 2 (ε • (L : V n → ℝ)) x := L.contDiff.contDiffAt.const_smul ε
  have hu' : ContDiffAt ℝ 2 (u + ε • q) x := hu.add hqε
  have hnp := trLap_nonpos (f := (u + ε • q) + ε • (L : V n → ℝ)) hg
    (hu'.add hL) (support_local_max hε hm' hs)
  rw [trLap_add _ hu' hL, trLap_add _ hu hqε, trLap_smul, trLap_smul, trLap_clm,
    smul_zero, add_zero, smul_eq_mul] at hnp
  exact False.elim (not_lt_of_ge hnp
    (add_pos_of_nonneg_of_pos hpos (mul_pos hε (trLap_sq_pos hg hl x))))

theorem maximum_principle (hn : 0 < n)
    {s : Set (V n)} (hs : IsCompact (closure s)) (hc : ContinuousOn u (closure s))
    (hlap : ∀ x ∈ interior s, ContDiffAt ℝ 2 u x ∧ ∃ g, SPD g ∧ 0 ≤ trLap g u x)
    (h : ∀ x ∈ frontier s, u x ≤ C)
    (hz : z ∈ closure s) :
    u z ≤ C :=
  maximum_compact hn hs .empty hc (fun x hx => by
    by_cases hi : x ∈ interior s
    · exact Or.inr ⟨mem_of_superset (mem_interior_iff_mem_nhds.mp hi) subset_closure,
        (hlap x hi).1.differentiableAt (by simp), fun _ => hlap x hi⟩
    · exact Or.inl (h x ⟨hx, hi⟩)) hz

end

/-! ## A slab barrier -/

private def eucl (n : ℕ) : V n → ℝ :=
  ∑ i : Fin n, fun x => x i ^ 2

private theorem eucl_cd : ContDiff ℝ 2 (eucl n) := by
  have h : eucl n = fun x => ∑ i, x i ^ 2 :=
    funext fun _ => Finset.sum_apply ..
  rw [h]
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

private theorem eucl_ge (x : V n) : ‖x‖ ^ 2 ≤ eucl n x := by
  rw [eucl, Finset.sum_apply]
  rw [← Real.sq_sqrt (show 0 ≤ ∑ i, x i ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg
    (Real.sqrt_nonneg _)).mpr fun i => Real.le_sqrt_of_sq_le ?_) _
  rw [Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem eucl_tr (g : Mat n n) (x : V n) :
    trLap g (eucl n) x = trLap g (eucl n) 0 := by
  have h (y) (i : Fin n) : ContDiffAt ℝ 2 (fun z : V n => z i ^ 2) y :=
    ((contDiff_apply ℝ ℝ i).pow 2).contDiffAt
  rw [eucl, trLap_sum _ _ (fun i _ => h x i), trLap_sum _ _ (fun i _ => h 0 i)]
  exact Finset.sum_congr rfl fun i _ =>
    (trLap_sq g (.proj i) x).trans (trLap_sq g (.proj i) 0).symm

variable {l : V n →L[ℝ] ℝ} {g : Mat n n} {M a b : ℝ}

private theorem barrier (hl : l ≠ 0) (hg : SPD g) (a b : ℝ) :
    ∃ w : V n → ℝ, ContDiff ℝ 2 w ∧ (∀ x, trLap g w x = 0) ∧
      ∀ x, l x ∈ Icc a b → ‖x‖ ^ 2 ≤ w x := by
  let q (x) := l x ^ 2
  let k := trLap g (eucl n) 0 / trLap g q 0
  obtain ⟨d, hd⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image
    (f := fun t => k * t ^ 2) (by fun_prop)
  have hq : ContDiff ℝ 2 (k • q) := (l.contDiff.pow 2).const_smul k
  have hw : ContDiff ℝ 2 (eucl n - k • q) := eucl_cd.sub hq
  refine ⟨(eucl n - k • q) + (fun _ => d), hw.add contDiff_const, fun x => ?_, fun x hx => ?_⟩
  · have he : trLap g q x = trLap g q 0 := (trLap_sq g l x).trans (trLap_sq g l 0).symm
    rw [trLap_add _ hw.contDiffAt contDiffAt_const, trLap_const,
      trLap_sub _ eucl_cd.contDiffAt hq.contDiffAt, eucl_tr g x,
      trLap_smul, he, smul_eq_mul, show k * trLap g q 0 = _ from
        div_mul_cancel₀ _ (trLap_sq_pos hg hl 0).ne', sub_self, add_zero]
  · have h : k * q x ≤ d := hd ⟨_, hx, rfl⟩
    change _ ≤ eucl n x - k * q x + d
    linarith [eucl_ge x]

open Metric

@[expose] public section

/-- Maximum principle on an infinite slab. -/
theorem maximum_slab (hl : l ≠ 0) (hg : SPD g) (hbad : Planar bad)
    (hc : ContinuousOn u (l ⁻¹' Icc a b))
    (hb : ∀ x, l x ∈ Icc a b → u x ≤ M)
    (hbd : ∀ x, l x = a ∨ l x = b → u x ≤ C)
    (hd : ∀ x, l x ∈ Ioo a b → DifferentiableAt ℝ u x)
    (h : ∀ x, l x ∈ Ioo a b → x ∉ bad → ContDiffAt ℝ 2 u x ∧ 0 ≤ trLap g u x)
    (hz : l z ∈ Icc a b) :
    u z ≤ C := by
  have hn : 0 < n := by
    cases n with
    | succ _ => exact Nat.zero_lt_succ _
    | zero =>
      apply False.elim
      apply hl
      ext x
      rw [Subsingleton.elim x 0, map_zero, map_zero]
  obtain ⟨w, hw, ht, hge⟩ := barrier hl hg a b
  apply eps_limit (c := w z)
  intro ε hε
  rw [← sub_le_iff_le_add]
  let R := max ‖z‖ (Real.sqrt ((M-C)/ε))
  let s := l ⁻¹' Icc a b ∩ closedBall 0 R
  have hs : IsCompact s :=
    (isCompact_closedBall ..).inter_left (isClosed_Icc.preimage l.continuous)
  have hz' : z ∈ s := ⟨hz, mem_closedBall_zero_iff.mpr (le_max_left ..)⟩
  have hd' : ContDiff ℝ 2 (ε • w) := hw.const_smul ε
  refine maximum_compact hn hs hbad (u := u - ε • w)
    ((hc.mono inter_subset_left).sub hd'.continuous.continuousOn) ?_ hz'
  intro x hx
  have hwx : ‖x‖ ^ 2 ≤ w x := hge x hx.1
  rcases lt_or_ge ‖x‖ R with hi | hR
  · by_cases hplane : l x = a ∨ l x = b
    · exact Or.inl ((sub_le_self (u x)
        (mul_nonneg hε.le ((sq_nonneg _).trans hwx))).trans (hbd x hplane))
    have hx' : l x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1.1 (fun e => hplane (.inl e.symm)),
      lt_of_le_of_ne hx.1.2 (fun e => hplane (.inr e))⟩
    right
    refine ⟨inter_mem (l.continuous.continuousAt (Icc_mem_nhds hx'.1 hx'.2))
        (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hi)),
      (hd x hx').sub (hd'.differentiable (by simp) x), fun hnb => ?_⟩
    obtain ⟨hu, htr⟩ := h x hx' hnb
    refine ⟨hu.sub hd'.contDiffAt, g, hg, ?_⟩
    rwa [trLap_sub _ hu hd'.contDiffAt, trLap_smul, ht, smul_zero, sub_zero]
  · left
    have hle : (M-C)/ε ≤ ‖x‖ ^ 2 :=
      (Real.sqrt_le_iff.mp ((le_max_right ..).trans hR)).2
    change u x - ε * w x ≤ C
    have he := (div_le_iff₀ hε).mp (hle.trans hwx)
    linarith [hb x hx.1]

theorem maximum_half (hl : l ≠ 0) (hg : SPD g) (hbad : Planar bad)
    (hc : ContinuousOn u (l ⁻¹' Ici a))
    (hb : ∀ x, a ≤ l x → u x ≤ M)
    (hbd : ∀ x, l x = a → u x ≤ C)
    (hd : ∀ x, a < l x → DifferentiableAt ℝ u x)
    (h : ∀ x, a < l x → x ∉ bad → ContDiffAt ℝ 2 u x ∧ 0 ≤ trLap g u x)
    (hz : a ≤ l z) :
    u z ≤ C := by
  apply eps_limit (c := l z - a)
  intro ε hε
  let b := max (l z) (a + (M-C)/ε)
  have hzb : l z ∈ Icc a b := ⟨hz, le_max_left ..⟩
  let p := (l : V n → ℝ) - (fun _ => a)
  have hlc : ContDiff ℝ 2 (l : V n → ℝ) := l.contDiff
  have hp : ContDiff ℝ 2 p := hlc.sub contDiff_const
  have he : ContDiff ℝ 2 (ε • p) := hp.const_smul ε
  rw [← sub_le_iff_le_add]
  refine maximum_slab hl hg hbad (u := u - ε • p) (M := M)
    ((hc.mono (fun _ hx => hx.1)).sub he.continuous.continuousOn) ?_ ?_ ?_ ?_ hzb
  · intro x hx
    exact (sub_le_self _ (mul_nonneg hε.le (sub_nonneg.mpr hx.1))).trans (hb x hx.1)
  · intro x hx
    change u x - ε * (l x - a) ≤ C
    rcases hx with hx|hx
    · rw [hx, sub_self, mul_zero, sub_zero]
      exact hbd x hx
    · have hle : (M-C)/ε ≤ l x - a := by
        rw [hx, le_sub_iff_add_le']
        exact le_max_right ..
      have hax : a ≤ l x := hx ▸ hz.trans hzb.2
      linarith [(div_le_iff₀ hε).mp hle, hb x hax]
  · exact fun x hx => (hd x hx.1).sub (he.differentiable (by simp) x)
  · intro x hx hnb
    obtain ⟨hu, htr⟩ := h x hx.1 hnb
    refine ⟨hu.sub he.contDiffAt, ?_⟩
    rwa [trLap_sub _ hu he.contDiffAt, trLap_smul,
      trLap_sub _ hlc.contDiffAt contDiffAt_const,
      trLap_clm, trLap_const, sub_zero, smul_zero, sub_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : V n → E}

/-- Half-space bound in norm for harmonic functions. -/
theorem maximum_half_harmonic (hl : l ≠ 0) (hg : SPD g) (hbad : Planar bad)
    (hc : ContinuousOn v (l ⁻¹' Ici a))
    (hb : ∀ x, a ≤ l x → ‖v x‖ ≤ M)
    (hbd : ∀ x, l x = a → ‖v x‖ ≤ C)
    (hd : ∀ x, a < l x → DifferentiableAt ℝ v x)
    (h : ∀ x, a < l x → x ∉ bad → ContDiffAt ℝ 2 v x ∧ trLap g v x = 0)
    (hz : a ≤ l z) :
    ‖v z‖ ≤ C := by
  obtain ⟨L, hL, he⟩ := exists_dual_vector'' ℝ (v z)
  have hnv (x) : (L ∘ v) x ≤ ‖v x‖ :=
    (le_abs_self _).trans ((L.le_opNorm (v x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL))
  rw [← show L (v z) = ‖v z‖ from he]
  refine maximum_half hl hg hbad (u := L ∘ v) (L.continuous.comp_continuousOn hc)
    (fun x hx => (hnv x).trans (hb x hx)) (fun x hx => (hnv x).trans (hbd x hx))
    (fun x hx => L.differentiableAt.comp x (hd x hx)) ?_ hz
  intro x hx hnb
  obtain ⟨hv, ht⟩ := h x hx hnb
  refine ⟨L.contDiff.contDiffAt.comp x hv, ?_⟩
  rw [trLap_map _ L hv, ht, map_zero]

end

/-! ## Liouville -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : V n → E}

theorem flip_eq (hbad : Planar bad) (hb : ∀ x, ‖v x‖ ≤ M)
    (hd : Differentiable ℝ v)
    (h : ∀ x, x ∉ bad → ContDiffAt ℝ 2 v x ∧ trLap 1 v x = 0)
    (i : Fin n) (x y : V n) (he : ∀ j, j ≠ i → x j = y j) (hle : y i ≤ x i) :
    v x = v y := by
  let a := (x i + y i)/2
  let l : V n →L[ℝ] ℝ := .proj i
  have hl : l ≠ 0 := fun e => one_ne_zero (α := ℝ) (DFunLike.congr_fun e (fun _ => 1))
  let d : V n := fun j => if j = i then -1 else 1
  let R := Matrix.diagonal d
  have hR : R * Rᵀ = 1 := by
    unfold R
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    have hd' (j) : d j * d j = 1 := by unfold d; split <;> norm_num
    simp only [hd', Matrix.diagonal_one]
  let b : V n := Pi.single i (2*a)
  let Φ (z) := R *ᵥ z + b
  have hΦ : ContDiff ℝ 2 Φ :=
    R.mulVecLin.toContinuousLinearMap.contDiff.add contDiff_const
  have hp (z j) : Φ z j = if j = i then 2*a - z i else z j := by
    simp only [Φ, R, Pi.add_apply, Matrix.mulVec_diagonal, b, d]
    split
    · subst j; rw [Pi.single_eq_same]; ring
    · rename_i hj; rw [Pi.single_eq_of_ne hj, add_zero, one_mul]
  have hy : Φ x = y := by
    ext j
    rw [hp]
    split
    · subst j; unfold a; ring
    · exact he j ‹_›
  have hbad' : Planar (Φ ⁻¹' bad) :=
    hbad.preimage (L := R.mulVecLin.toContinuousLinearMap)
      (Matrix.mulVec_surjective_iff_isUnit.mpr (IsUnit.of_mul_eq_one _ hR))
      (b := b) fun _ => rfl
  have hd' : Differentiable ℝ (v - v ∘ Φ) :=
    hd.sub (hd.comp (hΦ.differentiable (by simp)))
  rw [← hy, ← sub_eq_zero, ← norm_le_zero_iff]
  refine maximum_half_harmonic hl (spd_one n) (hbad.union hbad')
    (v := v - v ∘ Φ) (M := M+M) (a := a)
    hd'.continuous.continuousOn (fun z _ =>
      (norm_sub_le ..).trans (add_le_add (hb z) (hb (Φ z)))) ?_
    (fun z _ => hd' z) ?_ (show a ≤ x i by unfold a; linarith)
  · intro z hz
    have he' : Φ z = z := by
      ext j
      rw [hp]
      split
      · subst j; rw [show z i = a from hz]; ring
      · rfl
    rw [Pi.sub_apply, Function.comp_apply, he', sub_self, norm_zero]
  · intro z _ hz
    obtain ⟨h₁, ht₁⟩ := h z (fun hn => hz (.inl hn))
    obtain ⟨h₂, ht₂⟩ := h (Φ z) (fun hn => hz (.inr hn))
    have hd₂ : ContDiffAt ℝ 2 (v ∘ Φ) z := h₂.comp _ hΦ.contDiffAt
    refine ⟨h₁.sub hd₂, ?_⟩
    rw [trLap_sub _ h₁ hd₂, ht₁,
      trLap_of_affine R (Φ := Φ) hΦ.contDiffAt _ h₂, hR, ht₂, sub_self]
    intros
    unfold Φ
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one,
      add_right_comm]
    rfl

theorem liouville_one (hbad : Planar bad) (hb : ∀ x, ‖v x‖ ≤ M)
    (hd : Differentiable ℝ v)
    (h : ∀ x, x ∉ bad → ContDiffAt ℝ 2 v x ∧ trLap 1 v x = 0)
    (x y : V n) : v x = v y := by
  suffices ∀ s : Finset (Fin n), ∀ z, (∀ i ∉ s, x i = z i) → v x = v z from
    this Finset.univ y (fun i hi => (hi (Finset.mem_univ i)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ e => congrArg _ (funext fun i => e i (by simp))
  | insert i s _ ih =>
    intro z hz
    let w := Function.update z i (x i)
    have hw : ∀ j, j ≠ i → w j = z j := fun _ hj => Function.update_of_ne hj _ _
    refine (ih w (fun j hj => ?_)).trans ?_
    · by_cases hji : j = i
      · subst j; exact (Function.update_self i (x i) z).symm
      rw [hw j hji]
      exact hz j (by simp [hji, hj])
    · rcases le_total (z i) (w i) with hi|hi
      · exact flip_eq hbad hb hd h i w z hw hi
      · exact (flip_eq hbad hb hd h i z w (fun j hj => (hw j hj).symm) hi).symm

/-- Bounded harmonic functions are constant; differentiability
suffices instead of harmonicity on finitely many hyperplanes. -/
public theorem liouville_off (hg : SPD g) (hbad : Planar bad) (hb : ∀ x, ‖v x‖ ≤ M)
    (hd : Differentiable ℝ v)
    (h : ∀ x, x ∉ bad → ContDiffAt ℝ 2 v x ∧ trLap g v x = 0)
    (x y : V n) : v x = v y := by
  obtain ⟨R, hu, rfl⟩ := hg.factor
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr hu
  have hR : ContDiff ℝ 2 (fun z => R *ᵥ z) :=
    R.mulVecLin.toContinuousLinearMap.contDiff
  have hp : Planar (R.mulVec ⁻¹' bad) :=
    hbad.preimage (L := R.mulVecLin.toContinuousLinearMap) hs (fun z => (add_zero _).symm)
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  refine liouville_one hp (v := fun z => v (R *ᵥ z)) (fun _ => hb _)
    (hd.comp (hR.differentiable (by simp))) ?_ x y
  intro z hz
  obtain ⟨hv, ht⟩ := h (R *ᵥ z) hz
  exact ⟨hv.comp z hR.contDiffAt, (trLap_mulVec R hv).trans ht⟩

public theorem liouville (hg : SPD g) (hb : ∀ x, ‖v x‖ ≤ M)
    (hd : ContDiff ℝ 2 v) (h : ∀ x, trLap g v x = 0)
    (x y : V n) : v x = v y :=
  liouville_off hg .empty hb (hd.differentiable (by simp)) (fun z _ => ⟨hd.contDiffAt, h z⟩) x y

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg
