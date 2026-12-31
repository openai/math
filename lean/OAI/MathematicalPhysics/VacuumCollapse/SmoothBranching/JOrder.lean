module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Vanishing order at a point for smooth functions

`JOrder k f x`: `f` is smooth at `x`, and its jet of every order strictly
less than `k` vanishes there. One convenient predicate for calculations
with jets: precomposition by smooth maps preserves order, orders add
under product, and smooth nonlinear maps preserve orders of differences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

structure JOrder (k : ℕ) (f : E → F) (x : E) : Prop where
  cd : ContDiffAt ℝ ∞ f x
  jet : ∀ {i : ℕ}, i < k → iteratedFDeriv ℝ i f x = 0

namespace JOrder

private theorem leInf (j : ℕ) : (j : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top)

variable {k l : ℕ} {x : E} {f f' : E → F}

theorem of_le (h : JOrder k f x) (hle : l ≤ k) : JOrder l f x :=
  ⟨h.cd, fun hi => h.jet (hi.trans_le hle)⟩

theorem cd_nat (h : JOrder k f x) (n : ℕ) : ContDiffAt ℝ n f x :=
  h.cd.of_le (leInf _)

theorem of_cd (h : ContDiffAt ℝ ∞ f x) : JOrder 0 f x :=
  ⟨h, fun hi => (Nat.not_lt_zero _ hi).elim⟩

theorem jnorm_eq (h : JOrder k f x) (hl : l < k) : jnorm l f x = 0 := by
  refine le_antisymm (jnorm_le_iff.mpr fun i hi => ?_) (jnorm_nonneg ..)
  exact norm_le_zero_iff.mpr (h.jet (lt_of_le_of_lt hi hl))

theorem of_jnorm_le (hc : ContDiffAt ℝ ∞ f x) (h : ∀ l < k, jnorm l f x ≤ 0) :
    JOrder k f x :=
  ⟨hc, fun hl => norm_le_zero_iff.mp (jnorm_le_iff.mp (h _ hl) _ le_rfl)⟩

theorem of_jnorm (hc : ContDiffAt ℝ ∞ f x) (h : jnorm k f x = 0) :
    JOrder (k + 1) f x :=
  of_jnorm_le hc fun _ hl => (jnorm_mono (Nat.le_of_lt_succ hl)).trans h.le

theorem val (h : JOrder k f x) (hk : 0 < k) : f x = 0 := by
  rw [← norm_eq_zero, ← jnorm_zero]
  exact h.jnorm_eq hk

theorem of_val (hc : ContDiffAt ℝ ∞ f x) (h : f x = 0) : JOrder 1 f x :=
  of_jnorm hc (by rw [jnorm_zero, h, norm_zero])

theorem congr (h : JOrder k f x) (he : f' =ᶠ[𝓝 x] f) : JOrder k f' x :=
  of_jnorm_le (h.cd.congr_of_eventuallyEq he)
    fun _ hl => ((jnorm_congr he).trans (h.jnorm_eq hl)).le

theorem zero : JOrder k (0 : E → F) x :=
  of_jnorm_le contDiffAt_const fun _ _ => jnorm_zero_fun.le

theorem add (h : JOrder k f x) (h' : JOrder k f' x) :
    JOrder k (f + f') x := by
  refine ⟨h.cd.add h'.cd, fun hi => ?_⟩
  rw [iteratedFDeriv_add_apply (h.cd_nat _) (h'.cd_nat _), h.jet hi, h'.jet hi, add_zero]

theorem neg (h : JOrder k f x) : JOrder k (-f) x := by
  refine of_jnorm_le h.cd.neg fun i hi => ?_
  rw [jnorm_neg, h.jnorm_eq hi]

theorem sub (h : JOrder k f x) (h' : JOrder k f' x) :
    JOrder k (f - f') x :=
  sub_eq_add_neg f f' ▸ h.add h'.neg

theorem prodMk {g : E → G} (h : JOrder k f x) (hg : JOrder k g x) :
    JOrder k (fun y => (f y, g y)) x := by
  refine of_jnorm_le (h.cd.prodMk hg.cd) fun i hi => ?_
  rw [jnorm_prodMk (h.cd_nat _) (hg.cd_nat _)]
  exact max_le (h.jnorm_eq hi).le (hg.jnorm_eq hi).le

protected theorem fderiv (h : JOrder (k + 1) f x) : JOrder k (fderiv ℝ f) x :=
  of_jnorm_le (h.cd.fderiv_right (by simp)) fun _ hi =>
    jnorm_fderiv_le.trans (h.jnorm_eq (Nat.succ_lt_succ hi)).le

theorem of_fderiv (hc : ContDiffAt ℝ ∞ f x) (hv : f x = 0)
    (h : JOrder k (_root_.fderiv ℝ f) x) : JOrder (k + 1) f x := by
  refine ⟨hc, ?_⟩
  rintro (_ | i) hi
  · rwa [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero]
  · rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, norm_eq_zero]
    exact h.jet (Nat.lt_of_succ_lt_succ hi)

theorem of_frequently (hc : ContDiffAt ℝ ∞ f x) (h : ∃ᶠ y in 𝓝 x, JOrder k f y) :
    JOrder k f x :=
  ⟨hc, fun {i} hi => tendsto_nhds_unique_of_frequently_eq
    (hc.continuousAt_iteratedFDeriv (leInf i)) tendsto_const_nhds
    (h.mono fun _ hy => hy.jet hi)⟩

theorem comp {g : F → G} (hg : JOrder k g (f x)) (hf : ContDiffAt ℝ ∞ f x) :
    JOrder k (g ∘ f) x := by
  refine of_jnorm_le (hg.cd.comp x hf) fun i hi => ?_
  have h := jnorm_comp (hg.cd_nat i) (hf.of_le (leInf i))
  simpa only [hg.jnorm_eq hi, mul_zero, zero_mul] using h

theorem clm (h : JOrder k f x) (L : F →L[ℝ] G) : JOrder k (fun y => L (f y)) x := by
  refine of_jnorm_le (h.cd.continuousLinearMap_comp L) fun i hi => ?_
  simpa only [h.jnorm_eq hi, mul_zero] using jnorm_clm_comp L (h.cd_nat i)

protected theorem pd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → F} {y : ι → ℝ} (h : JOrder (k + 1) g y) (i : ι) :
    JOrder k (pd i g) y :=
  h.fderiv.clm (ContinuousLinearMap.apply ℝ F (Pi.single i 1))

theorem bilinear {g : E → G} (h : JOrder k f x) (hg : JOrder l g x)
    (B : F →L[ℝ] G →L[ℝ] H) : JOrder (k + l) (fun y => B (f y) (g y)) x := by
  refine ⟨(h.cd.continuousLinearMap_comp B).clm_apply hg.cd, ?_⟩
  intro n hn
  refine norm_le_zero_iff.mp
    ((norm_iteratedFDeriv_bilinear_le B (h.cd_nat n) (hg.cd_nat n)).trans ?_)
  apply le_of_eq
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i hi
  replace hi := Finset.mem_range.mp hi
  rcases lt_or_ge i k with hik | hik
  · rw [h.jet hik, norm_zero, mul_zero, zero_mul]
  · rw [hg.jet (by omega : n - i < l), norm_zero, mul_zero]

theorem clm_apply {g : E → F →L[ℝ] G} (hg : JOrder k g x) (h : JOrder l f x) :
    JOrder (k + l) (fun y => g y (f y)) x :=
  hg.bilinear h (ContinuousLinearMap.id ℝ (F →L[ℝ] G))

theorem smul {a : E → ℝ} (ha : JOrder k a x) (h : JOrder l f x) :
    JOrder (k + l) (fun y => a y • f y) x :=
  ha.bilinear h (ContinuousLinearMap.lsmul ℝ ℝ)

theorem mul {a b : E → ℝ} (ha : JOrder k a x) (hb : JOrder l b x) :
    JOrder (k + l) (fun y => a y * b y) x :=
  ha.smul hb

theorem pow {a : E → ℝ} (ha : JOrder k a x) (n : ℕ) :
    JOrder (n * k) (fun y => a y ^ n) x := by
  induction n with
  | zero =>
    rw [zero_mul]
    exact of_cd (ha.cd.pow 0)
  | succ n ih =>
    simp only [pow_succ, Nat.succ_mul]
    exact ih.mul ha

theorem pi {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {p : E → ∀ i, W i} (h : ∀ i, JOrder k (fun y => p y i) x) :
    JOrder k p x := by
  have hc : ContDiffAt ℝ ∞ p x := contDiffAt_pi.mpr fun i => (h i).cd
  exact of_jnorm_le hc fun j hj =>
    (jnorm_pi_le_iff (hc.of_le (leInf j)) le_rfl).mpr fun i => ((h i).jnorm_eq hj).le

/-! ### Smooth nonlinear operations -/

section Chord

universe u

variable {A B : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {g : A → B} {a b c : E → A}

private theorem chord_smooth {p q : A} (hg : ContDiffAt ℝ ∞ g q) (he : p = q) :
    ContDiffAt ℝ ∞ (chord g) (p, q) := by
  rw [he]
  apply contDiffAt_chord _ (by simp)
  simp only [segment_same, Set.mem_singleton_iff, forall_eq]
  exact hg.of_le (by simp)

variable [CompleteSpace B]

private theorem chord_eq (hg : ContDiffAt ℝ ∞ g (b x)) (he : a x = b x)
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ∀ᶠ y in 𝓝 x, chord g (a y, b y) (a y - b y) = g (a y) - g (b y) := by
  refine (ha.prodMk hb).continuousAt.eventually
    (eventually_chord_apply_sub (x := a x) (y := b x) ?_)
  rw [he, segment_same]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact hg.of_le (by decide)

theorem map_sub (h : JOrder k (a - b) x) (hb : ContDiffAt ℝ ∞ b x)
    (hg : ContDiffAt ℝ ∞ g (b x)) (he : a x = b x) :
    JOrder k (fun y => g (a y) - g (b y)) x := by
  have ha : ContDiffAt ℝ ∞ a x := by
    simpa only [Pi.sub_apply, sub_add_cancel] using h.cd.add hb
  have hL := of_cd ((chord_smooth hg he).comp x (ha.prodMk hb))
  have hv := hL.clm_apply h
  rw [zero_add] at hv
  exact hv.congr ((chord_eq hg he ha hb).mono fun _ h => h.symm)

theorem map_sub_pos (h : JOrder k (a - b) x) (hk : 0 < k)
    (hb : ContDiffAt ℝ ∞ b x) (hg : ContDiffAt ℝ ∞ g (b x)) :
    JOrder k (fun y => g (a y) - g (b y)) x :=
  h.map_sub hb hg (sub_eq_zero.mp (h.val hk))

/-- Improved order for a nonlinear remainder. Here a,b have contact of order k, and
both have contact of positive order l with a background c, where we linearize. -/
theorem remainder (h : JOrder k (a - b) x)
    (ha : JOrder l (a - c) x) (hb : JOrder l (b - c) x) (hl : 0 < l)
    (hc : ContDiffAt ℝ ∞ c x) (hg : ContDiffAt ℝ ∞ g (c x)) :
    JOrder (l + k) (fun y => g (a y) - g (b y) -
      _root_.fderiv ℝ g (c y) (a y - b y)) x := by
  have ea : a x = c x := sub_eq_zero.mp (ha.val hl)
  have eb : b x = c x := sub_eq_zero.mp (hb.val hl)
  have da : ContDiffAt ℝ ∞ a x := by
    simpa only [Pi.sub_apply, sub_add_cancel] using ha.cd.add hc
  have db : ContDiffAt ℝ ∞ b x := by
    simpa only [Pi.sub_apply, sub_add_cancel] using hb.cd.add hc
  have hd : JOrder l (fun y => chord g (a y, b y) - chord g (c y, c y)) x :=
    map_sub_pos (a := fun y => (a y, b y)) (ha.prodMk hb) hl (hc.prodMk hc)
      (chord_smooth hg rfl)
  refine (hd.clm_apply h).congr ?_
  have hg' : ContDiffAt ℝ ∞ g (b x) := eb.symm ▸ hg
  filter_upwards [chord_eq hg' (ea.trans eb.symm) da db] with y hy
  rw [Pi.sub_apply, sub_apply, chord_diag, hy]

end Chord

end JOrder

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
