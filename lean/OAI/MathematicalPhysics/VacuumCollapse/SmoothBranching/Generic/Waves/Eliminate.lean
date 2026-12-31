module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scale
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Replica selection and probe-cube estimates

Related to Hj3.3. We will need to eliminate certain finite
obstructions in building the PBH probe waves. Here we give the
finite-dimensional tools.

* `select`: cancel real layout constraints on the row weights, and
  then more constraints via the column weights with row frozen,
  with a common private replica left intact.
* `Almost.linear`: although the selection is purely linear algebra,
  only approximate additivity and a size bound are needed.
  Errors can be tiny since we only compare modulo such errors.
* `Calm`: the row and mixed difference operators fit into this
  framework (`almost_row`, `almost_mix`) when we have polynomial
  estimates through order three.
* `boost`: in such a situation, even if we can't estimate the
  **differences** directly in arbitrarily high norms, there's a
  route to upgrading to high norms (working locally).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Eliminate

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped RealArith Ultra.Grow

section
open Finset Ultra

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

def Small (x : Hy E) := Ev (‖x‖ ≤ 1)

omit [NormedSpace ℝ E] in
theorem Small.modest {x : Hy E} (hx : Small x) : Modest x :=
  .of_bound .rfl hx

theorem Small.smul {x : Hy E} {a : Hy ℝ} (ha : Small a) (hx : Small x) : Small (a • x) :=
  (Ev.and ha hx).mono (fun h => (norm_smul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) h.1).trans h.2))

theorem nearly_max {α : Type*} [Nonempty α] {A : Hy (Set α)} (hne : Ev A.Nonempty)
    {f : Hy (α → ℝ)} {C : Hy ℝ}
    (hb : ∀ x : Hy α, Ev (x ∈ A) → Ev (f x ≤ C)) :
    ∃ y : Hy α, Ev (y ∈ A) ∧ ∀ x : Hy α, Ev (x ∈ A) → Ev (f x ≤ f y + step) := by
  have : Ev (∀ x ∈ A, f x ≤ C) := ev_forall.mpr fun x => ev_imp.mpr (hb x)
  have hey : Ev (∃ y ∈ A, ∀ x ∈ A, f x ≤ f y + step) := by
    filter_upwards [hne, this] with i hne hb
    have hbad : BddAbove (f '' A) := ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hb x hx⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := exists_lt_of_lt_csSup (hne.image f) (sub_lt_self _ step_pos)
    exact ⟨y, hy, fun x hx =>
      (le_csSup hbad ⟨x,hx,rfl⟩).trans (sub_lt_iff_lt_add.mp hy').le⟩
  obtain ⟨y, hy⟩ := ev_exists.mp hey
  exact ⟨y, hy.left, fun _ => ev_imp.mp (hy.right.all _)⟩

structure Almost (f : Hy (F → E)) : Prop where
  modest (x : Hy F) (hx : Small x) : Modest (f x)
  add (x y : Hy F) (hx : Small x) (hy : Small y) : Close (f (x+y)) (f x + f y)

omit [NormedSpace ℝ E] in
theorem Small.zero : Small (E := E) 0 := .of_forall (by simp)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Almost.zero {f : Hy (F → E)} (hf : Almost f) : Close (f 0) 0 := by
  simpa using (hf.add 0 0 .zero .zero).symm.sub (Close.refl (f 0))

private theorem Almost.line {g : Hy (ℝ → E)} (hg : Almost g) (h1 : Close (g 1) 0)
    (a : Hy ℝ) (ha : Small a) : Close (g a) 0 := by
  obtain ⟨b,hb,max⟩ := nearly_max (f := fun t => ‖g t‖)
    (A := {t : ℝ | ‖t‖ ≤ 1}) (.of_forall ⟨0,by simp⟩)
    (C := step⁻¹) (fun t ht => by
      have := hg.modest t ht
      unfold Modest at this
      ugrow [this, step_tiny, (show Ev (0 < step) from .of_forall step_pos)])
  change Small b at hb
  let c : Hy ℝ := if 0 ≤ b then 1 else -1
  let d : Hy ℝ := b+b-c
  have hc : Small c := .of_forall (by intro; dsimp [c]; split <;> simp)
  have hd : Small d := Ev.mono hb fun h => by
    rw [Real.norm_eq_abs, abs_le] at h ⊢
    dsimp [d,c]; split <;> rename_i h' <;> constructor <;> rarith [h.1,h.2,h']
  have hc' : Close (g c) 0 := by
    have hneg := (hg.add (-1) 1 (.of_forall (by simp)) (.of_forall (by simp))).symm
    rw [neg_add_cancel] at hneg
    have hm : Close (g (-1)) 0 := by simpa using (hneg.trans hg.zero).sub h1
    by_cases h : Ev (0 ≤ b)
    · exact (Close.of_ev (h.mono fun hi => congrArg g (ite_eq_left hi))).trans h1
    · exact (Close.of_ev ((ev_not.mpr h).mono fun hi => congrArg g (ite_eq_right hi))).trans hm
  have twin := (hg.add d c hd hc).trans ((Close.refl _).add hc')
  simp only [d,sub_add_cancel,add_zero] at twin
  have hb' := (hg.add b b hb hb).symm.trans twin
  change ‖(g b + g b) - g d‖ ≺[poly] 1 at hb'
  have h : Ev (‖g a‖ ≤ ‖(g b + g b) - g d‖ + (step + step)) := by
    filter_upwards [max a ha, max d hd] with i ha hd
    have dbl : ‖g b + g b‖ = 2 * ‖g b‖ := by
      simpa [two_smul] using norm_smul (2 : ℝ) (g b)
    rarith [ha, hd, dbl, norm_le_norm_sub_add (g b + g b) (g d)]
  rw [close_zero]
  ugrow [h, hb', step_tiny]

theorem Almost.smul {f : Hy (F → E)} (hf : Almost f)
    (a : Hy ℝ) (x : Hy F) (ha : Small a) (hx : Small x) :
    Close (f (a • x)) (a • f x) := by
  let g : Hy (ℝ → E) := fun t => f (t • x) - t • f x
  have hg : Almost g := by
    constructor
    · exact fun t ht => (hf.modest _ (ht.smul hx)).sub (ht.modest.smul (hf.modest x hx))
    · intro s t hs ht
      simp only [g,add_smul,sub_add_sub_comm]
      exact (hf.add _ _ (hs.smul hx) (ht.smul hx)).sub .rfl
  exact close_zero.mp (hg.line (.of_ev (.of_forall (by simp [g]))) a ha)

def LinearEnough (f : Hy (F → E)) :=
  ∃ L : Hy (F →ₗ[ℝ] E), ∀ x : Hy F, Small x → Close (f x) (L x)

variable {ι : Type*} [Fintype ι]

theorem Small.apply {x : Hy (ι → ℝ)} (hx : Small x) (i : ι) : Small (x i) :=
  Ev.mono hx fun h => (norm_le_pi_norm x i).trans h

theorem Almost.linear {f : Hy ((ι → ℝ) → E)} (hf : Almost f) : LinearEnough f := by
  classical
  let e : ι → ι → ℝ := fun i => Pi.single i 1
  let L : Hy ((ι → ℝ) →ₗ[ℝ] E) := {
    toFun := fun x => ∑ i, x i • f (e i)
    map_add' := by simp [add_smul,sum_add_distrib]
    map_smul' := by simp [mul_smul,smul_sum]
  }
  refine ⟨L, fun x hx => ?_⟩
  have coord (s : Finset ι) [UIdx] (j : ι) :
      (∑ i ∈ s, x i • e i) j = if j ∈ s then x j else 0 := by
    simp [e, Pi.single_apply]
  have ce (s : Finset ι) :
      Close (f (∑ i ∈ s, x i • e i)) (∑ i ∈ s, x i • f (e i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hf.zero
    | @insert i s hi ih =>
      have he : Small (E := ι → ℝ) (fun [UIdx] => e i) :=
        .of_forall (by simp [e, Pi.norm_single])
      simp only [sum_insert hi]
      refine (hf.add _ _ ((hx.apply i).smul he) ?_).trans ((hf.smul _ _ (hx.apply i) he).add ih)
      refine Ev.mono hx fun h => (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      dsimp only
      rw [coord]
      split
      · exact (norm_le_pi_norm x j).trans h
      · simp
  have total [UIdx] : ∑ i, x i • e i = x := funext fun j => by simp [coord]
  have h := ce univ
  simp only [total] at h
  exact h

variable [Module.Finite ℝ E] [Module.Finite ℝ F]
open Module

private theorem one_kernel (L : (ι → ℝ) →ₗ[ℝ] E) (s : Fin (finrank ℝ E + 1) ↪ ι) :
    ∃ x : ι → ℝ, ∃ k, ‖x‖ ≤ 1 ∧ L x = 0 ∧ x (s k) = 1 ∧ (∀ i ∉ Set.range s, x i = 0) := by
  let e : (Fin (finrank ℝ E + 1) → ℝ) →ₗ[ℝ] (ι → ℝ) := {
    toFun := fun w => Function.extend s w 0
    map_add' := by intros; ext; simp [Function.extend]; split <;> simp
    map_smul' := by intros; ext; simp [Function.extend]
  }
  have h : (L.comp e).ker ≠ ⊥ := by
    intro h
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [finrank_pi, Fintype.card_fin] at this
    exact Nat.not_succ_le_self _ this
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  change L (e w) = 0 at hw
  obtain ⟨k, -, hk⟩ := exists_max_image univ (fun i => ‖w i‖) univ_nonempty
  have hk' : w k ≠ 0 := fun he => hn (funext fun i => by
    have := hk i (mem_univ _)
    simpa [he] using this)
  have off i (hi : i ∉ Set.range s) : e w i = 0 := Function.extend_apply' _ _ i hi
  have on j : e w (s j) = w j := s.injective.extend_apply ..
  refine ⟨(w k)⁻¹ • e w, k, (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_),
    by rw [map_smul,hw,smul_zero], by rw [Pi.smul_apply,on,smul_eq_mul,inv_mul_cancel₀ hk'],
    fun i hi => by rw [Pi.smul_apply,off i hi,smul_zero]⟩
  rw [Pi.smul_apply,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hk'),mul_one]
  by_cases h : i ∈ Set.range s
  · obtain ⟨j, rfl⟩ := h; rw [on]; exact hk _ (mem_univ _)
  · rw [off i h,norm_zero]; exact norm_nonneg _

private theorem many_kernel (L : (ι → ℝ) →ₗ[ℝ] E)
    {n : ℕ} (h : (finrank ℝ E + 1) * n ≤ Fintype.card ι) :
    ∃ (x : ι → ℝ) (v : Fin n ↪ ι), ‖x‖ ≤ 1 ∧ L x = 0 ∧ ∀ j, x (v j) = 1 := by
  classical
  obtain ⟨s⟩ : Nonempty (Fin (finrank ℝ E + 1) × Fin n ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  let block (j : Fin n) : Fin (finrank ℝ E + 1) ↪ ι :=
    ⟨fun i => s (i,j), fun _ _ h => congrArg Prod.fst (s.injective h)⟩
  choose x k hx hz he off using fun j => one_kernel L (block j)
  have pt i j : (∑ t, x t) (s (i,j)) = x j (s (i,j)) := by
    rw [Finset.sum_apply,sum_eq_single j]
    · exact fun t _ ht => off t _ (by
        rintro ⟨u, hu⟩; exact ht (congrArg Prod.snd (s.injective hu)))
    · simp
  let v : Fin n ↪ ι := ⟨fun j => s (k j,j), fun _ _ h => congrArg Prod.snd (s.injective h)⟩
  refine ⟨_, v, (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun p => ?_),
    ?_, fun j => (pt _ j).trans (he j)⟩
  · by_cases hp : p ∈ Set.range s
    · obtain ⟨⟨i,j⟩,rfl⟩ := hp
      rw [pt]
      exact (norm_le_pi_norm _ _).trans (hx j)
    · rw [Finset.sum_apply, sum_eq_zero]
      · simp
      · exact fun j _ => off j _ (by rintro ⟨i,hi⟩; exact hp ⟨(i,j),hi⟩)
  · simp [map_sum, hz]

/-- Select bounded real weights to cancel the row errors, then the column
and mixed errors (bundled as `g x`) with the rows already frozen. A common
successful replica remains with both its weights exactly one. -/
theorem select {f : Hy ((ι → ℝ) → E)} {g : Hy ((ι → ℝ) → (ι → ℝ) → F)}
    (h : (finrank ℝ E + 1) * (finrank ℝ F + 1) ≤ Fintype.card ι)
    (hf : LinearEnough f)
    (hg : ∀ x : Hy (ι → ℝ), Small x → LinearEnough (g x)) :
    ∃ (x y : Hy (ι → ℝ)) (i : ι),
      Small x ∧ Small y ∧ Close (f x) 0 ∧ Close (g x y) 0 ∧ Ev (x i = 1 ∧ y i = 1) := by
  obtain ⟨L, hL⟩ := hf
  choose x v hx hz he using (fun [UIdx] => many_kernel L h)
  have hx' : Small x := .of_forall hx
  obtain ⟨G,hG⟩ := hg x hx'
  choose y k hy h0 h1 _ using (fun [UIdx] => one_kernel G v)
  have hy' : Small y := .of_forall hy
  obtain ⟨i, hi⟩ : ∃ i, Ev (v k = i) := by
    by_contra! h
    have : Ev (∀ i, v k ≠ i) := Filter.eventually_all.mpr fun i => ev_not.mpr (h i)
    obtain ⟨_, hi⟩ := this.exists_point
    exact hi _ rfl
  exact ⟨x,y,i,hx',hy', (hL x hx').trans (.of_ev (.of_forall hz)),
    (hG y hy').trans (.of_ev (.of_forall h0)), hi.mono fun h => h ▸ ⟨he _, h1⟩⟩

section Acceleration

/-- Recover a uniform polynomial bound at our probe step from a
polynomial bound losing two powers of step, given a gain on doubling.
We maximize a tilted seminorm to avoid actual dyadic sums. -/
theorem accelerate (q : Hy (ℝ → ℝ)) (hn : Ev (0 ≤ q step))
    (hb : ∀ t : Hy ℝ, Ev (0 < t) → t ≺[poly] 1 → q t ≲[poly] t⁻¹ ^ 2)
    (hd : ∀ t : Hy ℝ, Ev (0 < t) → t ≺[poly] 1 →
      q t - q (2*t) ≲[poly] t ^ (0.5 : ℝ)) : q step ≲[poly] 1 := by
  by_contra hbig
  change 1 ≺[poly] q step at hbig
  let g : Hy (ℝ → ℝ) := fun t => q t + t ^ (0.25 : ℝ)
  let R : Hy ℝ := q step ^ (-0.25 : ℝ)
  have hs : Ev (0 < step) := .of_forall step_pos
  have hs' : Ev (step ≤ R) := by
    unfold R
    ugrow [hs, hb step hs step_tiny, hbig, hn]
  have hR : R ≺[poly] 1 := by unfold R; ugrow [hbig, hn]
  have bound (t : Hy ℝ) (ht : Ev (t ∈ Set.Icc step R)) : g t ≲[poly] t⁻¹ ^ 2 := by
    have ht0 : Ev (0 < t) := (hs.and ht).mono (fun h => h.1.trans_le h.2.1)
    have ht1 : t ≺[poly] 1 := by ugrow [ht0, ht.right, hR]
    unfold g
    ugrow [ht0, ht1, hb t ht0 ht1]
  obtain ⟨t,ht,max⟩ := nearly_max (f := g) (C := step⁻¹ ^ 3)
    (hs'.mono Set.nonempty_Icc.mpr) (fun t ht => by ugrow [bound t ht, hs, step_tiny, ht.left])
  have high : q step ≲[poly] t⁻¹ ^ 2 := by
    have m : Ev (q step ≤ g t + step) := by
      filter_upwards [hs,max step (hs'.mono Set.left_mem_Icc.mpr)] with i hs hm
      exact (le_add_of_nonneg_right (Real.rpow_nonneg hs.le _)).trans hm
    ugrow [m, hn, bound t ht, step_tiny, hR, hs, ht.left, ht.right]
  have ht0 : Ev (0 < t) := (hs.and ht).mono (fun h => h.1.trans_le h.2.1)
  have ht1 : t ≺[poly] 1 := by ugrow [ht0, ht.right, hR]
  have ht2 : Ev (2*t ≤ R) := by unfold R; ugrow [ht0, ht1, high, hn, hbig]
  have hst : Ev (step ≤ 2*t) := (ht.left.and ht0).mono fun h => by rarith [h.1,h.2]
  have dead : Ev ((2 ^ (0.25 : ℝ) - 1) * t ^ (0.25 : ℝ) ≤ (q t - q (2*t)) + step) := by
    filter_upwards [ht0,max (2*t) (hst.and ht2)] with i ht hm
    dsimp [g] at hm
    rw [Real.mul_rpow (by norm_num) ht.le] at hm
    rarith [hm]
  have c : (0 : ℝ) < 2 ^ (0.25 : ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
  apply ht1
  ugrow [c, dead, hd t ht0 ht1, ht0, ht1, hs, ht.left]

end Acceleration

end

open Ultra

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

def jump (t : ℝ) (u v w : P) [CIdx] : P :=
  (if 0 ∈ bits then t • u else 0) +
  (if 1 ∈ bits then t • v else 0) +
  (if 2 ∈ bits then t • w else 0)

section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  (t : ℝ) (f : P → E) (u v w : P)

def d1 : E := t⁻¹ • (f (t • u) - f 0)
def d2 : E := (t⁻¹ ^ 2) • ((f (t • u + t • v) - f (t • u)) - (f (t • v) - f 0))
def d3 : E := t⁻¹ • (d2 t f u (v+w) - (d2 t f u v + d2 t f u w))

lemma swap : d2 t f u v = d2 t f v u := by
  rw [d2,d2,add_comm (t • u)]
  congr 1; abel

lemma d1_add :
    d1 t f (u+v) - (d1 t f u + d1 t f v) = t • d2 t f u v := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [d1]
  rw [d2, sq,mul_smul,smul_inv_smul₀ ht]
  rw [d1,d1,d1,smul_add,← smul_add t⁻¹,← smul_sub]
  congr 1; abel

lemma d2_add :
    d2 t f u (v+w) - (d2 t f u v + d2 t f u w) = t • d3 t f u v w := by
  obtain rfl | ht := eq_or_ne t 0
  · simp [d2]
  rw [d3,smul_inv_smul₀ ht]

variable (b : Box) (hb : b.len = fun _ => t)
include hb

lemma coeff_row :
    b.coeff {0} (f (jump t u v w)) = d1 t f u := by
  simp [Box.coeff, Box.step,hb, cdif_singleton,vertex,jump,d1]

lemma coeff_col :
    b.coeff {1} (f (jump t u v w)) = d1 t f v := by
  simp [Box.coeff, Box.step,hb, cdif_singleton,vertex,jump,d1]

lemma coeff_mix :
    b.coeff {0,1} (f (jump t u v w)) = d2 t f u v := by
  simp [Box.coeff, Box.step,hb, cdif_insert, cdif_singleton,cshift, vertex,jump,d2,sq]

lemma coeff_three :
    b.coeff {0,1,2} (f (jump t u v w)) = d3 t f u v w := by
  simp [Box.coeff, Box.step,hb, cdif_insert, cdif_singleton,cshift, vertex,jump,d3,d2,sq]
  rw [← smul_add (t⁻¹ * t⁻¹), ← smul_sub (t⁻¹ * t⁻¹), ← mul_smul, ← inv_pow,
    pow_succ', sq, add_assoc (t • u)]
  congr 1; abel

omit hb

lemma d1_double :
    d1 (2*t) f u - d1 t f u = t • ((1/2 : ℝ) • d2 t f u u) := by
  have dbl : d1 (2*t) f u = (1/2 : ℝ) • d1 t f (u+u) := by
    rw [d1,d1,two_mul,add_smul,smul_add,← mul_smul, ← two_mul, mul_inv,one_div]
  rw [dbl,smul_comm t,← d1_add t f u u,smul_sub,← two_smul ℝ (d1 t f u),← mul_smul]
  norm_num

lemma d2_double :
    d2 (2*t) f u v - d2 t f u v =
      t • ((1/4 : ℝ) • ((2:ℝ) • d3 t f u v v + d3 t f (v+v) u u)) := by
  have dbl : d2 (2*t) f u v = (1/4 : ℝ) • d2 t f (u+u) (v+v) := by
    rw [d2,d2,two_mul,add_smul,add_smul,smul_add,smul_add,← mul_smul, ← two_mul,mul_inv,mul_pow]
    norm_num
  rw [dbl,smul_comm t,smul_add t,smul_comm t, ← d2_add t f u v v, ← d2_add t f (v+v) u u,
    swap t f (v+v) u,swap t f (v+v) (u+u)]
  module

end Algebra

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mixed differences up to order three are moderate. -/
structure Calm (Ok : Hy P → Prop) (t : Hy ℝ) (f : Hy (P → E)) : Prop where
  row {u : Hy P} : Ok u → Modest (d1 t f u)
  mix {u v : Hy P} : Ok u → Ok v → Modest (d2 t f u v)
  three {u v w : Hy P} : Ok u → Ok v → Ok w → Modest (d3 t f u v w)

namespace Calm
variable {Ok : Hy P → Prop} {t : Hy ℝ} {f : Hy (P → E)} {u v : Hy P}

theorem of_box {b : Hy Box} (hb : Ev (b.len = fun _ => t))
    (H : ∀ u v w : Hy P, Ok u → Ok v → Ok w →
      ∀ s ⊆ ({0,1,2} : Finset ℕ), Modest (b.coeff s (f (jump t u v w)))) :
    Calm Ok t f := by
  constructor
  · intros u hu
    exact (Close.of_ev (hb.mono fun h => (coeff_row _ _ _ _ _ _ h).symm)).modest
      (H _ _ _ hu hu hu _ (by decide))
  · intros u v hu hv
    exact (Close.of_ev (hb.mono fun h => (coeff_mix _ _ _ _ _ _ h).symm)).modest
      (H _ _ _ hu hv hu _ (by decide))
  · intros u v w hu hv hw
    exact (Close.of_ev (hb.mono fun h => (coeff_three _ _ _ _ _ _ h).symm)).modest
      (H _ _ _ hu hv hw _ (by decide))

private theorem of_smul {x y : Hy E} (hm : Modest y) (he : Ev (x = t • y)) :
    ‖x‖ ≲[poly] t := by
  have : Ev (‖x‖ = ‖t‖ * ‖y‖) := he.mono fun h => by rw [h, norm_smul]
  unfold Modest at hm
  ugrow [this, hm]

theorem row_dbl (h : Calm Ok t f) (hu : Ok u) :
    ‖d1 (2*t) f u - d1 t f u‖ ≲[poly] t :=
  of_smul (.smul (.const _) (h.mix hu hu)) (.of_forall (d1_double _ _ _))

theorem mix_dbl (h : Calm Ok t f) (hu : Ok u) (hv : Ok v) (hv2 : Ok (v+v)) :
    ‖d2 (2*t) f u v - d2 t f u v‖ ≲[poly] t :=
  of_smul (.smul (.const _) (.add (.smul (.const _) (h.three hu hv hv)) (h.three hv2 hu hu)))
    (.of_forall (d2_double _ _ _ _))

variable {F : Type*} [SeminormedAddCommGroup F] {g : Hy (F → P)}
    (h : Calm Ok step f) (hg : ∀ x : Hy F, Small x → Ok (g x))
    (ha : ∀ [UIdx], ∀ x y, g (x+y) = g x + g y)
include h hg ha

theorem almost_row : Almost (fun x => d1 step f (g x)) := by
  refine ⟨fun x hx => h.row (hg x hx), fun x y hx hy => ?_⟩
  simp only [ha, Close, d1_add]
  exact close_zero.mp (h.mix (hg x hx) (hg y hy)).step_smul

theorem almost_mix (hu : Ok u) : Almost (fun x => d2 step f u (g x)) := by
  refine ⟨fun x hx => h.mix hu (hg x hx), fun x y hx hy => ?_⟩
  simp only [ha, Close, d2_add]
  exact close_zero.mp (h.three hu (hg x hx) (hg y hy)).step_smul

end Calm

/-! ## Higher derivative bounds without-loss via doubling

The chart already controls many derivatives since it's a cube in a
finite-regularity norm. To estimate positive coefficients beyond
those orders we don't assume any parameter-derivative control on
the solution operator in higher spatial norms: only at each individual
input. Two evaluations of a coefficient (step and double step)
agree up to an error of size step at low spatial order, and whatever
derivative order we test on that error, we can bound it crudely losing
at most a fixed number of powers of step. Thus by interpolation we
even have a square-root gain in any derivative. It follows that our
target coefficient was bounded to begin with, by `accelerate`.
-/

section Gain

open scoped FastInstances FastInstances.Normed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : Hy X}

lemma boost_base (f : Hy (ℝ → X → Y))
    (hb : ∀ t : Hy ℝ, Ev (0 < t) → t ≺[poly] 1 →
      ∀ y : Hy X, Close y x →
      AllJetAt poly (t⁻¹ ^ 2) (f t) y)
    (hd : ∀ t : Hy ℝ, Ev (0 < t) → t ≺[poly] 1 →
      ∀ y : Hy X, Close y x → ‖f (2*t) y - f t y‖ ≲[poly] t) :
    AllJetAt poly 1 (f step) x := by
  intro k
  refine ⟨(hb step (.of_forall step_pos) step_tiny x .rfl k).cd,
    accelerate (fun t => jnorm k (f t) x) (.of_forall (jnorm_nonneg ..))
      (fun t hp ht => (hb t hp ht x .rfl k).bound) ?_⟩
  intro t hp ht
  have h1 := hb t hp ht
  have h2 := hb (2*t) (hp.mono fun h => by positivity) (by ugrow [ht])
  have h3 : AllJetAt poly (t ^ (0.5 : ℝ)) (f (2*t) - f t) x :=
    (AllJetAt.interp (B := t⁻¹ ^ 2) (θ := 1/6)
      (f := f (2*t) - f t) (hd t hp ht)
      (fun y hy => ((h2 y hy).mono (by ugrow [hp])).sub (h1 y hy))
      (by norm_num) (by norm_num)).mono (by ugrow [hp])
  have hle : Ev (|jnorm k (f t) x - jnorm k (f (2*t)) x| ≤
      jnorm k (f (2*t) - f t) x) := by
    filter_upwards [(h1 x .rfl k).cd, (h2 x .rfl k).cd] with i hh hg
    have hz : ContDiffAt ℝ k (f (2*t) - f t) x := hg.sub hh
    have ha := jnorm_add hz hh
    rw [sub_add_cancel] at ha
    have hb' := jnorm_sub hg hz
    rw [sub_sub_cancel] at hb'
    rw [abs_le]
    constructor <;> rarith [ha, hb']
  ugrow [hle, (h3 k).bound]

lemma boost (Ok : Hy P → Prop) (f : Hy (P → X → Y))
    (hadd : ∀ u v : Hy P, Ok u → Ok v → Ok (u+v))
    (hb : ∀ t : Hy ℝ, t ≺[poly] 1 →
      ∀ u : Hy P, Ok u → ∀ y : Hy X, Close y x →
        AllJetAt poly 1 (f (t • u)) y)
    (hc : ∀ t : Hy ℝ, Ev (0 < t) → t ≺[poly] 1 →
      ∀ y : Hy X, Close y x → Calm Ok t (fun u => f u y))
    {u v : Hy P} (hu : Ok u) (hv : Ok v) :
    AllJetAt poly 1 (d1 step f u) x ∧
    AllJetAt poly 1 (d2 step f u v) x := by
  have hz (y : Hy X) (hy : Close y x) : AllJetAt poly 1 (f 0) y := by
    simpa using hb 0 (by ugrow []) u hu y hy
  constructor
  · refine boost_base (fun t => d1 t f u) ?_
      (fun t hp ht y hy => (hc t hp ht y hy).row_dbl hu)
    intro t hp ht y hy
    exact (((hb t ht u hu y hy).sub (hz y hy)).const_smul (.refl t⁻¹)).mono
      (by ugrow [hp, ht])
  · refine boost_base (fun t => d2 t f u v) ?_
      (fun t hp ht y hy => (hc t hp ht y hy).mix_dbl hu hv (hadd v v hv hv))
    intro t hp ht y hy
    have h1 := hb t ht _ (hadd u v hu hv) y hy
    simp only [smul_add] at h1
    have ha := (h1.sub (hb t ht u hu y hy)).sub ((hb t ht v hv y hy).sub (hz y hy))
    exact (ha.const_smul (.refl (t⁻¹ ^ 2))).mono (by ugrow [])

end Gain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Eliminate
