module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.BridgeDefs

import Mathlib.Analysis.Calculus.Deriv.MeanValue -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import Mathlib.Analysis.Calculus.MeanValue -- internal
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFineAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Short

-- internal

/-!
# An infinitesimal test for the Tiles ray hypotheses

`rays_of_heart`: it suffices to price paths on the future sheet and check
infinitesimal tests on forms and potentials. On each ray
step, we use a deterministic differential inequality on three blocks,
preserving the specified diagonal growth rate, and paying forward also
a price for downward coupling.

`monotone` gives a convenience criterion along paths.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles

set_option autoImplicit false

open scoped Dominance

open Fourth.Ultra
open scoped Real Matrix Matrix.Norms.Elementwise

-- begin internal

section Proof
open scoped Price

open scoped Accelerate FastAdditive
attribute [local instance 2000] matSpace

/-! ## Deterministic integration on a step -/

lemma by_diff {a b C : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (h : ∀ t ∈ Set.Icc a b, ∃ d, HasDerivAt f d t ∧ d ≤ C) :
    f b - f a ≤ C * (b - a) := by
  have d : DifferentiableOn ℝ f (Set.Icc a b) :=
    fun t ht => (h t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  refine (convex_Icc ..).image_sub_le_mul_sub_of_deriv_le d.continuousOn
    (d.mono interior_subset) ?_ a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  intro t ht
  obtain ⟨_, hd, le⟩ := h t (interior_subset ht)
  exact hd.deriv.trans_le le

namespace Drift

/-- The higher sum at a time. -/
def higher (q : Block → ℝ → ℝ) (b : Block) (t : ℝ) :=
  ∑ c, if b < c then q c t else 0

lemma higher_nonneg {q : Block → ℝ → ℝ} {t : ℝ} (b : Block) (h : ∀ c, 0 ≤ q c t) :
    0 ≤ higher q b t :=
  Finset.sum_nonneg fun c _ => ite_nonneg (h c) le_rfl

lemma higher_le {q : Block → ℝ → ℝ} {t : ℝ} {b c : Block} (h : ∀ c, 0 ≤ q c t) (hc : b < c) :
    q c t ≤ higher q b t ∧ higher q c t ≤ higher q b t := by
  constructor
  · have h1 (j) : 0 ≤ if b < j then q j t else 0 := ite_nonneg (h j) le_rfl
    simpa only [higher, ite_eq_left hc] using Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ c)
  · refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : c < j
    · rw [ite_eq_left hj, ite_eq_left (hc.trans hj)]
    · rw [ite_eq_right hj]; exact ite_nonneg (h j) le_rfl

/-- Pointwise bounds along a step. -/
def Point (p q : Block → ℝ → ℝ) (B ε t : ℝ) :=
  ∀ b, 0 ≤ q b t ∧ ∃ dp dq, HasDerivAt (p b) dp t ∧ HasDerivAt (q b) dq t ∧
    dp ≤ B ∧ dq ≤ 2 * dp * q b t + B * higher q b t + ε

variable {p q : Block → ℝ → ℝ} {B ε t s u : ℝ}

/-- Crude derivative bound on the higher sum alone. -/
lemma higher_diff (h : Point p q B ε t) (hb : 0 ≤ B) (hε : 0 ≤ ε) (b : Block) :
    ∃ d, HasDerivAt (higher q b) d t ∧ d ≤ 9 * B * higher q b t + 3 * ε := by
  let m := higher q b t
  have hn := fun c => (h c).1
  have hm : 0 ≤ m := higher_nonneg b hn
  have claim (c) : ∃ d, HasDerivAt (fun r => if b < c then q c r else 0) d t ∧
      d ≤ 2 * B * m + B * m + ε := by
    by_cases hc : b < c
    · simp only [ite_eq_left hc]
      obtain ⟨hc₀, _, d, -, hd, dp, dq⟩ := h c
      refine ⟨d, hd, dq.trans (add_le_add_left (add_le_add ?_ ?_) _)⟩
      · exact mul_le_mul (mul_le_mul_of_nonneg_left dp (by norm_num))
          (higher_le hn hc).1 hc₀ (by positivity)
      · exact mul_le_mul_of_nonneg_left (higher_le hn hc).2 hb
    · simp only [ite_eq_right hc]
      exact ⟨0, hasDerivAt_const .., by positivity⟩
  choose d hd dle using claim
  refine ⟨_, HasDerivAt.fun_sum (fun c _ => hd c), (Finset.sum_le_sum (fun c _ => dle c)).trans ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Block, Fintype.card_fin, nsmul_eq_mul]
  dsimp [m]
  exact le_of_eq (by ring)

lemma combine {e c m r dm dr dp : ℝ}
    (hm : 0 ≤ m) (hb : 0 ≤ B) (hε : 0 ≤ ε)
    (he : e ∈ Set.Icc 0 2) (hc : c ∈ Set.Icc 0 1)
    (dm' : dm ≤ 9 * B * m + 3 * ε) (dr' : dr ≤ 2 * dp * r + B * m + ε) :
    e * (2 * -dp) * r + e * dr +
      (-(11 * B * (1 : ℝ)) * m + c * dm) ≤ 5 * ε := by
  have h₁ := mul_le_mul_of_nonneg_left dr' he.1
  have h₂ := mul_le_mul_of_nonneg_right he.2 (show 0 ≤ B * m + ε by positivity)
  have h₃ := mul_le_mul_of_nonneg_left dm' hc.1
  have h₄ := mul_le_mul_of_nonneg_right hc.2 (show 0 ≤ 9 * B * m + 3 * ε by positivity)
  linear_combination h₁ + h₂ + h₃ + h₄

/-- Integrate the triangular system on one short step.
Charge the higher blocks with linearly decreasing coefficients. -/
lemma integrate (hu : s ≤ u) (hb : 1 ≤ B) (hε : 0 ≤ ε) (len : 11 * B * (u - s) ≤ 1)
    (h : ∀ t ∈ Set.Icc s u, Point p q B ε t) (b : Block) :
    p b u - p b s ≤ 1 ∧
    q b u ≤ Real.exp (2 * (p b u - p b s)) * q b s + higher q b s + ε := by
  have b₀ := zero_le_one.trans hb
  have hl : B * (u - s) ≤ 1/11 := by linarith only [len]
  have pbd (t) (ht : t ∈ Set.Icc s u) : p b u - p b t ≤ 1/11 := by
    refine le_trans (by_diff ht.2 (p b) (C := B) ?_) ?_
    · intro x hx
      obtain ⟨-, dp, _, hd, -, dd, -⟩ := h x ⟨ht.1.trans hx.1, hx.2⟩ b
      exact ⟨dp, hd, dd⟩
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 u) b₀).trans hl
  -- The weighted quantity W has derivative ≤ 5ε, see combine.
  refine ⟨(pbd s ⟨le_rfl, hu⟩).trans (by norm_num), ?_⟩
  let e t := Real.exp (2 * (p b u - p b t))
  let c t := 1 - 11 * B * (t - s)
  have hc (t) (ht : t ∈ Set.Icc s u) : c t ∈ Set.Icc 0 1 := by
    refine ⟨sub_nonneg.mpr (le_trans ?_ len),
      sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr ht.1))⟩
    exact mul_le_mul_of_nonneg_left (sub_le_sub ht.2 le_rfl) (by positivity)
  let W t := e t * q b t + c t * higher q b t
  have hm t ht := higher_nonneg b (fun j => (h t ht j).1)
  have w : W u - W s ≤ 5 * ε * (u - s) := by
    refine by_diff hu W (fun t ht => ?_)
    obtain ⟨dm, hdm, dm'⟩ := higher_diff (h t ht) b₀ hε b
    obtain ⟨-, dp, dq, hdp, hdq, -, dq'⟩ := h t ht b
    have he := ((hdp.const_sub (p b u)).const_mul 2).exp
    have hd := (((hasDerivAt_id' t).sub_const s).const_mul (11*B)).const_sub 1
    refine ⟨_, (he.mul hdq).add (hd.mul hdm),
      combine (hm t ht) b₀ hε ?_ (hc t ht) dm' dq'⟩
    exact ⟨(Real.exp_pos _).le, exp_bound (by linarith only [pbd t ht])⟩
  have wu : q b u ≤ W u := by
    simp only [W, e, sub_self, mul_zero, Real.exp_zero, one_mul, le_add_iff_nonneg_right]
    exact mul_nonneg (hc u ⟨hu, le_rfl⟩).1 (hm u ⟨hu, le_rfl⟩)
  have hl' : 5 * (u - s) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hu), hl]
  have w' : W u - W s ≤ ε := by
    linarith only [mul_le_mul_of_nonneg_right hl' hε, w]
  have wt := wu.trans (sub_le_iff_le_add'.mp w')
  simpa only [W, e, c, sub_self, mul_zero, sub_zero, one_mul] using wt

end Drift

/-! ### Application to the frame

`Flight.tri`: pointwise hypotheses (`Heart.Point`) at legal phase points
yield the triangular bound on short steps, including for the opposite
sheet by flip symmetry.
-/

section Step
open VacuumCollapse.Extensions StableAttractors.Extensions

variable {ι : Type} [Fintype ι]

lemma diff_sq {A : ℝ → Matrix ι ι ℝ} {t : ℝ} {A' : Matrix ι ι ℝ}
    {u : ℝ → ι → ℝ} {v : ι → ℝ} (h : HasDerivAt A A' t) (g : HasDerivAt u v t)
    (hs : (A t).transpose = A t) :
    HasDerivAt (fun r => u r ⬝ᵥ A r *ᵥ u r)
      (u t ⬝ᵥ A' *ᵥ u t + 2 * (u t ⬝ᵥ A t *ᵥ v)) t := by
  refine (g.dotProd (h.mulVec g)).congr_deriv ?_
  rw [dotProduct_add, Matrix.dotProduct_mulVec, ← hs,
    Matrix.vecMul_transpose, hs, dotProduct_comm]
  ring

/-- Normalize to future covectors. -/
def turn (e : Bool) (z : Phase) : Phase := (z.1, if e then z.2 else -z.2)

lemma freq_turn (e : Bool) (z : Phase) : Ray.freq (turn e z) = Ray.freq z := by
  cases e <;> simp [turn, Ray.freq]

lemma lf_turn (e : Bool) (z : Phase) : lf (turn e z) = lf z := by
  simp only [lf, freq_turn]

lemma gap_turn (e : Bool) (z w : Phase) : gap (turn e z) (turn e w) = gap z w := by
  simp only [gap, lf_turn, Ray.dir, freq_turn]
  cases e
  · simp [Ray.dil, turn, Prod.dist_eq]
  · rfl

variable {k : ℝ} {s : Setup ι} {t t' : ℝ} {z : Phase} {e : Bool}

lemma GoodAt.turn (h : GoodAt k s t z) : GoodAt k s t (turn e z) :=
  ⟨(freq_turn e z).symm ▸ h.1, h.2⟩

def Heart.frame (F : Heart ι) : Frame ι where
  form e b t z := F.form b (t, turn e z)
  pot e b t z := F.pot b (t, turn e z)

lemma Calm.flip (tr : Calm s) (e t z r) (hz : 0 < Ray.freq z) :
    flow s true t r (turn e z) = turn e (flow s e t r z) := by
  cases e
  exacts [(tr.track hz false t r).toRayPath.traj_flip, rfl]

lemma Flight.turn (f : Flight k s e t t' z) (tr : Calm s) :
    Flight k s true t t' (turn e z) := by
  refine ⟨f.len, f.start.turn, fun r hr => ?_⟩
  rw [tr.flip e t z r f.start.1]
  exact (f.through r hr).turn

def future (e : Bool) (x : Scan.Node) : Scan.Node :=
  (x.t, turn e x.z)

lemma Hop.turn (tr : Calm s) {x y} (h : Hop k s e x y) :
    Hop k s true (future e x) (future e y) := by
  refine ⟨h.flight.turn tr, h.finish.turn, ?_⟩
  dsimp only [future]
  rw [tr.flip e _ _ _ h.flight.start.1, gap_turn]
  exact h.near

lemma Calm.future (tr : Calm s) {x y} (h : Reach k s e x y) :
    Reach k s true (future e x) (future e y) := by
  induction h with
  | refl => exact .refl
  | tail _ hh ih => exact ih.tail (hh.turn tr)

variable [DecidableEq ι]

lemma Calm.flip_T (tr : Calm s) (e t z r) (hz : 0 < Ray.freq z) :
    transfer s true t r (turn e z) = transfer s e t r z := by
  cases e
  exacts [(tr.track hz false t r).transport_flip, rfl]

/-- The needed bounds on the flows, used in `Flight.tri`. -/
structure Tracks (k : ℝ) (s : Setup ι) : Prop where
  calm : Calm s
  large : 1 < k
  log : 1 ≤ Real.log k
  short : 11 * k ^ (0.2 : ℝ) * (2/k) ≤ 1
  tiny_T (t z r) (hz : 0 < Ray.freq z) (len : r - t ∈ Set.Icc 0 (2/k)) (u) :
    let v := transfer s true t r z *ᵥ u
    k ^ (-2000 : ℝ) * (v ⬝ᵥ v) ≤ k ^ (-1000 : ℝ) * (u ⬝ᵥ u)

structure Heart.Point (F : Heart ι) (k : ℝ) (s : Setup ι) (x : Scan.Node) (b : Block) :
    Prop where
  size : ‖F.form b x‖ ≤ k
  symm : (F.form b x).transpose = F.form b x
  pos (u) : 0 ≤ F.q b x u
  d_form : DifferentiableAt ℝ (F.form b) x
  d_pot : DifferentiableAt ℝ (F.pot b) x
  le : along s x (F.pot b) ≤ k ^ (0.2 : ℝ)
  drift (u) : Drift k s F b x u

variable {F : Heart ι}

def amp (s : Setup ι) (t : ℝ) (z : Phase) (u : ι → ℝ) (r : ℝ) :=
  transfer s true t r z *ᵥ u

lemma Flight.point (tr : Tracks k s) (f : Flight k s true t t' z)
    (h : ∀ x, Legal k s x → ∀ b, F.Point k s x b)
    (u : ι → ℝ) (r : ℝ) (hr : r ∈ Set.Icc t t') :
    let x := curve s t z
    let v := amp s t z u
    Drift.Point (fun b a => F.pot b (x a)) (fun b a => F.q b (x a) (v a))
      (k ^ (0.2 : ℝ)) (k ^ (-1000 : ℝ) * (u ⬝ᵥ u)) r := by
  intro x v b
  have hz := f.start.1
  have h₀ := h (x r) (f.through r hr) b
  have dx := tr.calm.diff t z r hz
  let V := Wave.bmat (eqn s) true r (x r).z
  have dv : HasDerivAt v (V *ᵥ v r) r := by
    refine ((tr.calm.track hz true t r).transport_deriv.mulVec_const u).congr_deriv ?_
    rw [← Matrix.mulVec_mulVec]
    rfl
  have dQ := h₀.d_form.hasFDerivAt.comp_hasDerivAt r dx
  have dp := h₀.d_pot.hasFDerivAt.comp_hasDerivAt r dx
  refine ⟨h₀.pos _, _, _, dp, diff_sq dQ dv h₀.symm, h₀.le,
    le_trans (h₀.drift (v r)) (add_le_add_right ?_ _)⟩
  exact tr.tiny_T t z r hz
    ⟨sub_nonneg.mpr hr.1, (sub_le_sub hr.2 le_rfl).trans f.len.2⟩ u

lemma Flight.tri (tr : Tracks k s) (f : Flight k s e t t' z)
    (h : ∀ x, Legal k s x → ∀ b, F.Point k s x b) (b : Block) :
    Tri k s F.frame e b t t' z := by
  unfold Tri
  dsimp only
  have claim : ∀ {P : Prop} {Q : (ι → ℝ) → Prop}, (∀ x, P ∧ Q x) → P ∧ ∀ x, Q x :=
    fun g => ⟨(g 0).1, fun x => (g x).2⟩
  apply claim
  intro u
  have g := f.turn tr.calm
  have hk := tr.large.le
  have ε : 0 ≤ k ^ (-1000 : ℝ) * (u ⬝ᵥ u) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
  have len : 11 * k ^ (0.2 : ℝ) * (t' - t) ≤ 1 :=
    (mul_le_mul_of_nonneg_left f.len.2 (by positivity)).trans tr.short
  have bound := Drift.integrate (f.le tr.large) (Real.one_le_rpow hk (by norm_num))
    ε len (g.point tr h u) b
  have hz := f.start.1
  have init : transfer s true t t (Tiles.turn e z) = 1 := Wave.transport_self ..
  simp only [curve, amp, Drift.higher, flow_self, init, Matrix.one_mulVec,
    tr.calm.flip e t z t' hz, tr.calm.flip_T e t z t' hz] at bound
  refine ⟨bound.1.trans tr.log,
    bound.2.trans (add_le_add_left (add_le_add_right ?_ _) _)⟩
  exact le_mul_of_one_le_left
    (Finset.sum_nonneg fun c _ => ite_nonneg ((h (t, Tiles.turn e z) g.start c).pos u) le_rfl)
    (Real.one_le_rpow hk (by norm_num))

end Step

/-! ## Controlling jumps

Apply mean value to the path along the log-phase segment (projected into node space).
-/

section Relative

open Scan.LogPhase
open Scan (LogPhase)

lemma push_bound {d : ℝ} {q v : LogPhase}
    (hl : 1/2 ≤ len q.2.1) (hh : len q.2.1 ≤ 2) (hv : ‖v‖ ≤ d) :
    ‖rel (project q) (v.1 0, push q v)‖ ≤ 6 * d := by
  obtain ⟨a, b⟩ := max_le_iff.mp hv
  obtain ⟨b, c⟩ := max_le_iff.mp b
  have u := norm_add_le v.2.1 (v.2.2 • q.2.1)
  rw [norm_smul] at u
  have a' : ‖v.1‖ ≤ 6 * d := by price only [a]
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ((norm_le_pi_norm v.1 0).trans a')
    (max_le ((X.norm_tail_le v.1).trans a') ?_)
  change ‖(project q).freq⁻¹ • Real.exp q.2.2 • _‖ ≤ _
  rw [smul_smul, freq_project, mul_inv, mul_right_comm, inv_mul_cancel₀ (Real.exp_ne_zero _),
    one_mul, norm_smul]
  have e : |(len q.2.1)⁻¹| ≤ 2 := by price only [hl]
  price! only [b, c, u, e, (norm_le_len _).trans hh]

variable {x y : Scan.Node}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Soft (x : Scan.Node) (C : ℝ) (F : Scan.Node → E) :=
  DifferentiableAt ℝ F x ∧
  ∀ v d, 0 < d → ‖rel x v‖ ≤ d → ‖fderiv ℝ F x v‖ ≤ C * d

lemma soft {C : ℝ} {F : Scan.Node → E} (hx : x.ok)
    (h : DifferentiableAt ℝ F x)
    (h' : ∀ v, ‖v‖ ≤ 1 → ‖fderiv ℝ F x (rz x.freq v)‖ ≤ C) :
    Soft x C F := by
  refine ⟨h, fun v d hd le => ?_⟩
  have hv := h' (d⁻¹ • rel x v) (by
    rw [norm_smul]
    price only [hd, le])
  have e : rz x.freq (d⁻¹ • rel x v) = d⁻¹ • v := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change x.freq • d⁻¹ • x.freq⁻¹ • v.p = d⁻¹ • v.p
    rw [smul_comm x.freq, smul_inv_smul₀ (ne_of_gt hx)]
  rw [e, map_smul, norm_smul] at hv
  price only [hd, hv]

lemma soft_diff {C d : ℝ} {F : Scan.Node → E} (g : x.gap y ≤ d)
    (hx : x.ok) (hy : y.ok) (pos : 0 < d) (small : d ≤ 0.01)
    (h : ∀ z : Scan.Node, z.ok → dist z.pt x.pt ≤ d → Soft z C F) :
    ‖F x - F y‖ ≤ C * (6 * d) := by
  let v := y.log - x.log
  have hv : ‖v‖ ≤ d := by
    rw [Scan.Node.gap, dist_comm, dist_eq_norm] at g
    exact g
  let q (t : ℝ) := x.log + t • v
  let z t := project (q t)
  let w t := (v.1 0, push (q t) v)
  have dz t : HasDerivAt z (w t) t := by
    have dq : HasDerivAt q v t :=
      (((hasDerivAt_id' t).smul_const v).const_add x.log).congr_deriv (one_smul ..)
    exact (hasDerivAt_pi.mp dq.fst 0).prodMk (deriv_project dq)
  have key t (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      Soft (z t) C F ∧ ‖rel (z t) (w t)‖ ≤ 6 * d := by
    have dist' : dist (q t) x.log ≤ d := by
      rw [dist_eq_norm, show q t - x.log = t • v from add_sub_cancel_left .., norm_smul]
      price only [ht, hv]
    refine ⟨h _ (near_project hx dist' small).1 ?_, ?_⟩
    · rw [pt_project]; exact (max_le_iff.mp dist').1
    · have hl := len_near hx dist'
      exact push_bound (by price only [small, hl]) (by price only [small, hl]) hv
  have dp t ht := (key t ht).1.1.hasFDerivAt.comp_hasDerivAt t (dz t)
  have m : ‖(F ∘ z) 1 - (F ∘ z) 0‖ ≤ C * (6 * d) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (dp t ht).hasDerivWithinAt) ?_
    intro t ht
    have hk := key t (Set.Ico_subset_Icc_self ht)
    exact hk.1.2 _ _ (by positivity) hk.2
  rw [norm_sub_rev]
  simpa [z, q, v, project_log hx, project_log hy] using m

end Relative

variable {ι : Type} [Fintype ι] {k : Scale} {s : ℋ (Setup ι)}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ℋ (Scan.Node → E)}

lemma Lips.on (h : Lips k s P) :
    Ev (∀ x : Scan.Node, x.ok → Buffer k.val s x.pt → Soft x (k.val ^ (0.12 : ℝ)) P) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro x hx hb
  obtain ⟨d, H⟩ := h x hx hb
  have h' : Ev (∀ v, ‖v‖ ≤ 1 → ‖fderiv ℝ P x (rz x.freq v)‖ ≤ k.val ^ (0.12 : ℝ)) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun v hv => H v hv 0.12 (by norm_num)
  evt [hx, d, h']
  exact soft hx d h'

lemma Lips.here (h : Lips k s P) {x : ℋ Scan.Node} (hx : Ev (Legal k.val s x)) :
    Ev (Soft x (k.val ^ (0.12 : ℝ)) P) := by
  evt [hx, h.on] with hx hh
  exact hh x hx.1 ⟨x, hx, (dist_self _).trans_le (Real.rpow_nonneg k.pos.le _)⟩

lemma Lips.jump (h : Lips k s P) (a b : ℝ) (ha : a < -2) (hb : a + 0.12 < b) :
    Ev (∀ t z w, GoodAt k.val s t z → GoodAt k.val s t w →
      gap z w ≤ k.val ^ a → ‖P (t, z) - P (t, w)‖ ≤ k.val ^ b) := by
  have sm : Ev (k.val ^ a ≤ 0.01) := by
    dominance only [ha, show (0 : ℝ) < 0.01 by norm_num]
  have bd : Ev (k.val ^ (0.12 : ℝ) * (6 * k.val ^ a) ≤ k.val ^ b) := by dominance only [hb]
  evt [h.on, sm, bd] with h sm bd
  intro t z w hz hw g
  rw [← atGap z w t] at g
  refine (soft_diff g hz.1 hw.1 (Real.rpow_pos_of_pos k.pos _) sm ?_).trans bd
  intro x hx d
  exact h _ hx ⟨(t, z), hz, d.trans (Real.rpow_le_rpow_of_exponent_le k.one_lt.le ha.le)⟩

end

/-! ## Assembling -/

section Mono

variable {k : ℝ} {s : Setup ι}

lemma reach_bound (e : Bool) (P : Scan.Node → ℝ) (C : ℝ)
    (step : ∀ a b : Scan.Node, Hop k s e a b → P b - P a ≤ C * (b.t - a.t))
    {x y : Scan.Node} (h : Reach k s e x y) :
    P y - P x ≤ C * (y.t - x.t) := by
  induction h with
  | refl => simp
  | tail _ hh ih => linear_combination ih + step _ _ hh

/-- Along hops, monotone prices increase at worst at the jump budget rate. -/
lemma mono_reach (tr : Calm s) (hk : 1 < k) (P : Scan.Node → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hd : ∀ x, Legal k s x → DifferentiableAt ℝ P x ∧ along s x P ≤ 0)
    (jump : ∀ t z w, GoodAt k s t z → GoodAt k s t w →
      gap z w ≤ k ^ (-20 : ℝ) → |P (t, z) - P (t, w)| ≤ R * (1 / k))
    {x y : Scan.Node} (h : Reach k s true x y) :
    P y - P x ≤ R * (y.t - x.t) := by
  refine reach_bound true P R ?_ h
  rintro ⟨t, z⟩ ⟨u, w⟩ ⟨f, hw, near⟩
  have hz := f.start.1
  have le := f.le hk
  have w₀ := by_diff le (P ∘ curve s t z) (C := 0) (fun r hr => by
    obtain ⟨dP, dP'⟩ := hd (curve s t z r) (f.through r hr)
    exact ⟨_, dP.hasFDerivAt.comp_hasDerivAt r (tr.diff t z r hz), dP'⟩)
  simp only [Function.comp_apply, curve, flow_self, zero_mul] at w₀
  have w₁ := (abs_le.mp (jump u _ _ (f.through u ⟨le, le_rfl⟩) hw near)).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f.len.1 hR)
  linear_combination w₀ + w₁

end Mono

lemma speed_bound (hs : Mild k light s) (x : ℋ Scan.Node) (hx : Ev x.ok) :
    k.Bd 0.01 (rel x (speed s x)) := by
  have w := wind_sym (mild hs) true x hx
  change k.Bd 0.01 ((1 : ℝ), (wind s true x).1,
    (Ray.freq x.2)⁻¹ • (wind s true x).2)
  exact .of_dom (.prodMk (by dominance only)
    (.prodMk (by dominance! only [w.1.val]) (by dominance! only [w.2.val])))

variable [DecidableEq ι] {F : ℋ (Heart ι)}

lemma tracks (hs : Mild k light s) : Ev (Tracks k.val s) := by
  have short : Ev (11 * k.val ^ (0.2 : ℝ) * (2/k.val) ≤ 1) := by dominance only
  evt [stride (mild hs), short, k.large (Real.exp 1), mv_cost k ι] with p d g mv
  exact {
    calm := p.calm
    large := k.one_lt
    log := (Real.le_log_iff_exp_le k.pos).mpr g
    short := d
    tiny_T := by
      intro a z b hz hab u
      have P := (p.step true a b z hz (by price only [k.pos, hab])).2.2
      dsimp only
      let M := transfer s true a b z
      change _ * (M *ᵥ u ⬝ᵥ (M *ᵥ u)) ≤ _
      change ‖M‖ ≤ k.val ^ (0.01 : ℝ) at P
      rw [← len_sq_dot, ← len_sq_dot]
      price +logs only [P, k.one_lt, mv M u, len_nonneg (M *ᵥ u), len_nonneg u]
  }

lemma HeartOk.point (h : HeartOk k s F) (hs : Mild k light s) :
    Ev (∀ x, Legal k.val s x → ∀ b, F.Point k.val s x b) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => Ev.forall_finite.mpr fun b => ?_
  have v' := speed_bound hs x (hx.mono fun hx => hx.1) 0.02 (by norm_num)
  have pos : Ev (∀ u, 0 ≤ F.q b x u) :=
    Ev.forall_iff.mpr (fun u => h.pos x u b hx)
  have drift : Ev (∀ u, Drift k.val s F b x u) :=
    Ev.forall_iff.mpr (fun u => h.drift x u b hx)
  evt [h.size x b hx, (h.form b).here hx, (h.pot b).here hx, v', pos, drift]
    with sz q p v' pos drift
  have le := p.2 (Tiles.speed s x) _ (Real.rpow_pos_of_pos k.pos _) v'
  refine ⟨sz.1, sz.2, pos, q.1, p.1, (le_abs_self _).trans (le.trans ?_), drift⟩
  rw [← Real.rpow_add k.pos]
  exact Real.rpow_le_rpow_of_exponent_le k.one_lt.le (by norm_num)

lemma HeartOk.good (h : HeartOk k s F) (hs : Mild k light s) :
    Ev (F.frame.Good k.val s) := by
  have cov : Ev (∀ x, Legal k.val s x → ∀ u,
      u ⬝ᵥ u ≤ k.val * ∑ b, F.q b x u) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun x hx u => h.cover x u hx
  have close := Ev.forall_finite.mpr
    (fun b => (h.form b).jump (-1200) (-1000) (by norm_num) (by norm_num))
  have jump := Ev.forall_finite.mpr
    (fun b => (h.pot b).jump (-20) (-10) (by norm_num) (by norm_num))
  evt [h.point hs, tracks hs, cov, close, jump] with pt tr cov close jump
  constructor
  · intro e t z hz b
    have p := pt (t, turn e z) hz.turn b
    exact ⟨p.size, p.symm, p.pos⟩
  · exact fun e t z hz => cov (t, turn e z) hz.turn
  · intro e t z v hz hv g b
    exact close b t _ _ hz.turn hv.turn ((gap_turn e z v).trans_le g)
  · intro e t z v hz hv g b
    exact jump b t _ _ hz.turn hv.turn ((gap_turn e z v).trans_le g)
  exact fun _ b _ _ _ f => f.tri tr pt b

omit [DecidableEq ι] in
lemma reach_cases {e : Bool} {r : ℝ} {S : Setup ι} {x y} (hr : 1 < r) (h : Reach r S e x y) :
    x = y ∨ Legal r S x ∧ Legal r S y ∧ x.1 ≤ y.1 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hh ih =>
    have le := hh.flight.le hr
    rcases ih with rfl | ⟨a, -, d⟩
    · exact Or.inr ⟨hh.flight.start, hh.finish, le⟩
    exact Or.inr ⟨a, hh.finish, d.trans le⟩

lemma below_log {a b : ℝ} {x : ℋ ℝ} (h : k.Bd a (Real.exp x)) (hab : a < b) :
    Ev (x ≤ b * Real.log k.val) := by
  evt [below h hab] with h'
  rw [Real.rpow_def_of_pos k.pos, Real.exp_le_exp] at h'
  exact h'.trans (mul_comm _ _).le

end Proof

-- end internal

public section

variable {ι : Type} [Fintype ι] {k : Scale} {s : ℋ (Setup ι)}

/-- To price a `Leads` path one may find (e.g. frequency-corrected)
decreasing quantities via infinitesimal tests as well. -/
theorem monotone {x y : ℋ Scan.Node} {P : ℋ (Scan.Node → ℝ)}
    (hs : Mild k light s) (h : Leads k s x y) (hp : Lips k s P)
    (d : ∀ z : ℋ Scan.Node, Ev (Legal k.val s z) → Ev (along s z P ≤ 0)) :
    Ev (P y ≤ P x + 1) := /-impl-/ by
  obtain ⟨W, len⟩ := h.dur
  have dj := hp.jump (-20) (-10) (by norm_num) (by norm_num)
  have dh : Ev (∀ z, Legal k.val s z → DifferentiableAt ℝ P z ∧ along s z P ≤ 0) := by
    simp only [Ev.forall_iff, Ev.imp_iff, Ev.and_iff]
    intro z hz
    exact ⟨(hp.here hz).mono (fun h => h.1), d z hz⟩
  have small : Ev (k.val ^ (-9 : ℝ) * (W * Real.log k.val) ≤ 1) := by
    dominance only [k.log_mag]
  evt [(backdrop (mild hs)).reg, len, dj, dh, small, h.reach] with ht len dj dh small reach
  have r₀ := Real.rpow_nonneg k.pos.le (-9 : ℝ)
  refine sub_le_iff_le_add'.mp ((mono_reach ht k.one_lt P _ r₀ dh ?_ reach).trans
    ((mul_le_mul_of_nonneg_left len r₀).trans small))
  intro t z w hz hw g
  refine (dj t z w hz hw g).trans ?_
  rw [show (-10 : ℝ) = -9 - 1 by norm_num, Real.rpow_sub k.pos, Real.rpow_one]
  exact le_of_eq (div_eq_mul_one_div ..)

/-- It suffices to give infinitesimal bounds on the future sheet,
and price potentials and frequencies along future paths. -/
theorem rays_of_heart [DecidableEq ι] {F : ℋ (Heart ι)} {l : Lane} {sharp : Bool}
    (hs : Mild k light s) (hf : HeartOk k s F)
    (price : ∀ x y : ℋ Scan.Node, Leads k s x y →
      (∀ b : Block, k.Bd 0.9
        (Real.exp (F.pot b y - F.pot b x - l.diagonal * (y.t - x.t)))) ∧
      k.Bd (l.toll + 0.9) (Real.exp (y.lf - x.lf - l.freq * (y.t - x.t))) ∧
      (sharp = true → k.Bd 0 (Real.exp (y.lf - x.lf)))) :
    Rays k s l sharp := /-impl-/ by
  refine ⟨F.frame, hf.good hs, fun W _ ε hε => ?_⟩
  unfold Rules
  refine Ev.forall_finite.mpr fun e => ?_
  refine Ev.forall_iff.mpr fun a => Ev.forall_iff.mpr fun b =>
    Ev.imp_iff.mpr fun h => Ev.imp_iff.mpr fun hd => ?_
  rcases Ev.or_iff.mp (h.mono fun h => reach_cases k.one_lt h) with he | hn
  · evt [he]
    rw [he]
    simp only [sub_self, mul_zero, zero_add]
    have l₀ := Real.log_nonneg k.one_lt.le
    exact ⟨fun _ => l₀, mul_nonneg (add_nonneg l.nonneg zero_le_one) l₀,
      fun _ => mul_nonneg hε.le l₀⟩
  have c : Leads k s (future e a) (future e b) := by
    refine ⟨hn.mono fun h => GoodAt.turn h.1, hn.mono fun h => GoodAt.turn h.2.1,
      ?_, hn.mono fun h => h.2.2, W, hd⟩
    evt [tracks hs, h] with tr h
    exact tr.calm.future h
  obtain ⟨p, q, v⟩ := price _ _ c
  refine Ev.and (Ev.forall_finite.mpr (fun j => ?_)) (Ev.and ?_ (Ev.imp_iff.mpr (fun h => ?_)))
  · evt [below_log (p j) (show _ < 1 by norm_num)] with hp
    rw [one_mul] at hp
    exact sub_le_iff_le_add'.mp hp
  · have lt : l.toll + 0.9 < l.toll + 1 := by linarith only
    evt [below_log q lt] with hq
    rw [← lf_turn e a.2, ← lf_turn e b.2]
    exact sub_le_iff_le_add'.mp hq
  · evt [below_log (v (Ev.const_iff.mp h)) hε] with hv
    rw [← lf_turn e a.2, ← lf_turn e b.2]
    exact hv

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles
