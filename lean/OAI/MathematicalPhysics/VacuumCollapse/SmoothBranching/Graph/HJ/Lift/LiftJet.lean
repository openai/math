module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Lift.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Faa
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Sharp jet recurrence for the mixed graph transform

This is the bunching estimate used to get ancient-graph regularity. In addition
to global finite-order estimates we run it to arbitrary order near the source.
There higher derivatives of a block need not stay bounded as we move back
through the seams; we ensure polynomial dependence so that subexponential
losses are harmless.

Here is the calculation, writing `X` for foot, `u` for old graph, `w = u ∘ X`
for old fibre value, `g` for mixed path, `A` for backwards base map. Thus
`g = (parameter, w)` (or affine across a seam) and `X = A ∘ g`. A readout
is `y = f ∘ g`, in particular we want `f` the forward fibre map. At order
`n ≥ 2`, writing subscript for derivative norm and suppressing terms
controlled by lower jets and all jets of A,f, we have
(see `readout`, `step`):

* `Xₙ ≤ e * wₙ`, `yₙ ≤ b * wₙ`, with `e,b` the fibre derivative norms
  of `A,f`.
* `wₙ ≤ K * Xₙ + uₙ * (X₁) ^ n`, with K the first-derivative bound on u.
* Hence as `K*e ≤ 1 / 2` we obtain `yₙ ≤ 2*b*(X₁) ^ n * uₙ`.

At each lower order we use simply the coarse polynomial bound that results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Lift

set_option autoImplicit false

open Filter Function Set Metric
open scoped Topology ContDiff

noncomputable section

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Auxiliary exponent budgeting the lower-order terms from Faà di Bruno. -/
def cost (n : ℕ) := n + 1 + Fintype.card (OrderedFinpartition n)

/-- A coarse universal degree for our polynomial bounds. -/
public def degree : ℕ → ℕ
  | 0 => 1
  | n + 1 => degree n * cost (n + 1) + 5

lemma degree_pos (n : ℕ) : 0 < degree n := by
  cases n <;> simp [degree]

lemma degree_le_succ (n : ℕ) : degree n ≤ degree (n + 1) := by
  rw [degree]
  exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ (by unfold cost; omega))

def jet (n : ℕ) (f : X → Y) (x : X) := ‖iteratedFDeriv ℝ n f x‖

def Bound (n : ℕ) (f : X → Y) (x : X) (c : ℝ) :=
  ∀ i, 0 < i → i ≤ n → jet i f x ≤ c

variable {n : ℕ}

section
variable {f : X → Y} {x : X} {b c : ℝ}

lemma jet_one : jet 1 f x = ‖fderiv ℝ f x‖ := norm_iteratedFDeriv_one _

lemma Bound.first (h : Bound n f x b) (hn : 0 < n) : ‖fderiv ℝ f x‖ ≤ b :=
  le_of_eq_of_le jet_one.symm (h 1 (by decide) hn)

lemma Bound.mono (h : Bound n f x b) {k : ℕ} (hk : k ≤ n) (hc : b ≤ c) :
    Bound k f x c :=
  fun _ hi hi' => (h _ hi (hi'.trans hk)).trans hc

lemma higher_affine (L : X →L[ℝ] Y) (v : Y) (hn : 2 ≤ n) :
    iteratedFDeriv ℝ n (fun x => L x + v) x = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have he : fderiv ℝ (fun x => L x + v) = fun _ => L :=
      funext fun _ => (L.hasFDerivAt.add_const v).fderiv
    rw [iteratedFDeriv_succ_eq_comp_right, he,
      iteratedFDeriv_const_of_ne (by omega)]
    ext; rfl

lemma bound_id (hc : 1 ≤ c) : Bound n id x c := by
  intro i hi _
  apply le_trans _ hc
  by_cases h : i = 1
  · rw [h, jet_one, fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  · have hz : iteratedFDeriv ℝ i id x = 0 := by
      simpa using! higher_affine (n := i) (x := x) (.id ℝ X) 0 (by omega)
    simp [jet, hz]

end

lemma triangular {Q : Type} [NormedAddCommGroup Q]
    {x y z : Q} {a b d : ℝ}
    (h : ‖x - y - z‖ ≤ a)
    (hy : ‖y‖ ≤ b + d) :
    ‖x‖ ≤ ‖z‖ + d + (a + b) := by
  linarith [norm_le_norm_sub_add x y, norm_le_norm_sub_add (x - y) z]

lemma cost_le {B : ℝ} (hB : 2 ≤ B) :
    Fintype.card (OrderedFinpartition n) * B ^ (n + 1) + B ^ (n + 1) ≤ B ^ cost n := by
  rw [cost, pow_add _ (n + 1), ← add_one_mul, mul_comm]
  have hs : 0 ≤ B := zero_le_two.trans hB
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs _)
  refine le_trans ?_ (pow_le_pow_left₀ zero_le_two hB _)
  exact_mod_cast Nat.lt_two_pow_self

/-- Budget `B` for all lower jets. An extra `D` at top order on the
outside contributes with the exact derivative factor. -/
lemma jet_comp (hn : 2 ≤ n) {f : S → Z} {g : E → S} {p : E} {B D : ℝ}
    (hf : ContDiffAt ℝ n f (g p)) (hg : ContDiffAt ℝ n g p)
    (hB : 2 ≤ B)
    (bf : Bound (n - 1) f (g p) B) (bg : Bound (n - 1) g p B)
    (tf : jet n f (g p) ≤ B + D) :
    jet n (f ∘ g) p ≤
      ‖(fderiv ℝ f (g p)).compContinuousMultilinearMap (iteratedFDeriv ℝ n g p)‖ +
      D * ‖fderiv ℝ g p‖ ^ n + B ^ cost n := by
  refine le_trans ?_ (add_le_add le_rfl (cost_le hB))
  refine triangular (Faa.norm_iteratedFDeriv_comp_sub_le hn hf hg
    (one_le_two.trans hB) (fun i hi h => bf i hi (by omega))
    (fun i hi h => bg i hi (by omega))) ?_
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply (mul_le_mul_of_nonneg_right tf (pow_nonneg (norm_nonneg _) n)).trans
  rw [add_mul, pow_succ']
  exact add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (bg.first (by omega)) n) (zero_le_two.trans hB)) le_rfl

lemma growth {M : ℝ} (hm : 2 ≤ M) :
    M * 2 * (M + 1) + 1 ≤ M ^ 5 ∧ M * (1 + 2 * M * M) ≤ M ^ 5 := by
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hm
  constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

lemma absorb {M K e b x w y R P : ℝ}
    (hm : 2 ≤ M) (hk₀ : 0 ≤ K) (hk : K ≤ M)
    (hb₀ : 0 ≤ b) (hb : b ≤ M)
    (he : K * e ≤ 1 / 2) (hw : 0 ≤ w) (hp : 0 ≤ P)
    (hX : x ≤ e * w + P)
    (hW : w ≤ K * x + R + P)
    (hY : y ≤ b * w + P) :
    y ≤ 2 * b * R + P * M ^ 5 := by
  have h : w ≤ 2 * (R + (K + 1) * P) := by
    linarith only [hW, mul_le_mul_of_nonneg_left hX hk₀, mul_le_mul_of_nonneg_right he hw]
  have hcoef : b * 2 * (K + 1) + 1 ≤ M ^ 5 := by
    apply le_trans _ (growth hm).1
    have : 0 ≤ M := zero_le_two.trans hm
    gcongr
  linarith only [hY, mul_le_mul_of_nonneg_left h hb₀, mul_le_mul_of_nonneg_right hcoef hp]

namespace Frame

variable {A : S → X} {u : X → Y} {L : E →L[ℝ] S} {J : Y →L[ℝ] S}
  {g : E → S} {p : E} {K : ℝ}
variable {f : S → Z} {M B D : ℝ}

lemma higher (h : Frame A u L J g p K n) (hn : 2 ≤ n) :
    iteratedFDeriv ℝ n g p = J.compContinuousMultilinearMap
      (iteratedFDeriv ℝ n (u ∘ (A ∘ g)) p) := by
  obtain ⟨c, hc⟩ := h.eqn
  have hw := h.cu.comp p (h.ca.comp p h.cg)
  have hl : ContDiffAt ℝ n (fun v => L v + c) p :=
    L.contDiff.contDiffAt.add contDiffAt_const
  refine (hc.iteratedFDeriv ℝ n).eq_of_nhds.trans ?_
  refine (iteratedFDeriv_add_apply hl (J.contDiff.contDiffAt.comp _ hw)).trans ?_
  rw [higher_affine L c hn, zero_add, J.iteratedFDeriv_comp_left hw le_rfl]

lemma readout (h : Frame A u L J g p K n) (hn : 2 ≤ n)
    (hB : 2 ≤ B)
    (hf : ContDiffAt ℝ n f (g p)) (bf : Bound n f (g p) B)
    (bg : Bound (n - 1) g p B) :
    jet n (f ∘ g) p ≤ ‖fderiv ℝ f (g p) ∘L J‖ * jet n (u ∘ (A ∘ g)) p + B ^ cost n := by
  apply (jet_comp (D := 0) hn hf h.cg hB (bf.mono (by omega) le_rfl) bg
    ((bf _ (by omega) le_rfl).trans (by simp))).trans
  rw [zero_mul, add_zero, h.higher hn]
  exact add_le_add ((fderiv ℝ f (g p) ∘L J).norm_compContinuousMultilinearMap_le _) le_rfl

lemma step (hn : 2 ≤ n)
    (h : Frame A u L J g p K n)
    (hm : 2 ≤ M) (hk : K ≤ M) (ba : Bound n A (g p) M)
    (hd : 0 ≤ D) (bu : Bound (n - 1) u (A (g p)) M)
    (tu : Bound n u (A (g p)) (M + D))
    (hf : ContDiffAt ℝ n f (g p)) (bf : Bound n f (g p) M)
    (hb : M ≤ B)
    (bg : Bound (n - 1) g p B)
    (bx : Bound (n - 1) (A ∘ g) p B) :
    jet n (f ∘ g) p ≤ 2 * ‖fderiv ℝ f (g p) ∘L J‖ *
      (D * (2 * ‖fderiv ℝ A (g p) ∘L L‖) ^ n) + B ^ cost n * M ^ 5 := by
  have hn' : (n : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB := hm.trans hb
  have : 0 ≤ B := zero_le_two.trans hB
  refine absorb hm h.k₀ hk (norm_nonneg _) ((comp_le _ h.j).trans (bf.first (by omega)))
    h.small (norm_nonneg _) (pow_nonneg this _)
    (h.readout hn hB h.ca (ba.mono le_rfl hb) bg) ?_
    (h.readout hn hB hf (bf.mono le_rfl hb) bg)
  apply (jet_comp (p := p) hn h.cu (h.ca.comp p h.cg) hB (bu.mono le_rfl hb) bx
    ((tu _ (by omega) le_rfl).trans (add_le_add hb le_rfl))).trans
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (h.first_A hn') n) hd)) le_rfl
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le ..).trans
    (mul_le_mul_of_nonneg_right h.du (norm_nonneg _))

lemma step_one (h : Frame A u L J g p K n) (hn : 0 < n)
    (hm : 2 ≤ M) (hk : K ≤ M) (ba : Bound n A (g p) M)
    (hf : ContDiffAt ℝ n f (g p)) (bf : Bound n f (g p) M) :
    jet 1 (f ∘ g) p ≤ M ^ 5 := by
  have hn' : (n : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have := h.k₀
  have : 0 ≤ M := this.trans hk
  rw [jet_one]
  apply (h.first_rough hn' (hf.differentiableAt hn')).trans
  apply le_trans _ (growth hm).2
  have h₁ := bf.first hn
  have h₂ := ba.first hn
  gcongr

/-- Jet estimate for an arbitrary readout of the implicit solution.
This generality lets the induction call itself on both the path `g`
(identity readout) and the foot (`A` readout). -/
lemma estimate
    (h : Frame A u L J g p K n)
    (hm : 2 ≤ M) (hk : K ≤ M) (ba : Bound n A (g p) M)
    (hd : 0 ≤ D) (bu : Bound (n - 1) u (A (g p)) M)
    (tu : Bound n u (A (g p)) (M + D)) :
    ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : S → Z},
    ContDiffAt ℝ n f (g p) → Bound n f (g p) M →
    Bound n (f ∘ g) p (2 * ‖fderiv ℝ f (g p) ∘L J‖ *
      (D * (2 * ‖fderiv ℝ A (g p) ∘L L‖) ^ n) + M ^ degree n) := by
  induction n generalizing D with
  | zero =>
    intro _ _ _ _ _ _ i hi hi'
    omega
  | succ n ih =>
    have h1 : 1 ≤ M := one_le_two.trans hm
    have hl {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : S → Z}
        (hf : ContDiffAt ℝ (n + 1 : ℕ) f (g p)) (bf : Bound (n + 1) f (g p) M) :
        Bound n (f ∘ g) p (M ^ degree n) := by
      have hn := Nat.le_succ n
      have hn' : (n : ℕ∞ω) ≤ (n.succ : ℕ) := by exact_mod_cast hn
      simpa only [zero_mul, mul_zero, zero_add] using ih (h.down hn') (ba.mono hn le_rfl)
        le_rfl (bu.mono (by omega) le_rfl) (bu.mono le_rfl (by simp))
        (hf.of_le hn') (bf.mono hn le_rfl)
    intro Z _ _ f hf bf i hi hi'
    rcases hi'.lt_or_eq with hi' | rfl
    · exact (hl hf bf i hi (by omega)).trans
        ((pow_le_pow_right₀ h1 (degree_le_succ _)).trans (le_add_of_nonneg_left (by positivity)))
    by_cases he : n = 0
    · subst n
      refine (h.step_one hi hm hk ba hf bf).trans
        ((pow_le_pow_right₀ h1 ?_).trans (le_add_of_nonneg_left (by positivity)))
      rw [degree]
      exact Nat.le_add_left ..
    rw [degree, pow_add _ _ 5, pow_mul]
    have bg := hl (f := id) contDiffAt_id (bound_id h1)
    rw [id_comp] at bg
    exact step (by omega) h hm hk ba hd bu tu hf bf
      (le_self_pow₀ h1 (degree_pos n).ne')
      bg (hl h.ca ba)

lemma of_jnorm {x : X} (h : jnorm n u x ≤ M) : Bound n u x M :=
  fun _ _ hi => (iteratedFDeriv_le_jnorm hi).trans h

lemma budget {a b k c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hc : 0 ≤ c) :
    let m := 2 + k + a + b + c
    2 ≤ m ∧ k ≤ m ∧ a ≤ m ∧ b ≤ m ∧ c ≤ m := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma total (h : Frame A u L J g p K n)
    (hf : ContDiffAt ℝ n f (g p))
    {x : X} (hx : x = A (g p))
    {c : ℝ} (hd : 0 ≤ D)
    (hc : jnorm (n - 1) u x ≤ c) (ht : jnorm n u x ≤ c + D) :
    jnorm n (f ∘ g) p ≤
      2 * ‖fderiv ℝ f (g p) ∘L J‖ * (D * (2 * ‖fderiv ℝ A (g p) ∘L L‖) ^ n) +
      (2 + K + jnorm n A (g p) + jnorm n f (g p) + c) ^ degree n := by
  subst x
  obtain ⟨hm, hk, ha, hf', hc'⟩ := budget (jnorm_nonneg n A (g p))
    (jnorm_nonneg n f (g p)) h.k₀ ((jnorm_nonneg ..).trans hc)
  rw [jnorm_le_iff]
  intro i hi
  rcases (Nat.zero_le i).lt_or_eq with hi' | rfl
  · exact h.estimate hm hk (of_jnorm ha) hd (of_jnorm (hc.trans hc'))
      (of_jnorm (ht.trans (add_le_add hc' le_rfl))) hf (of_jnorm hf') i hi' hi
  · rw [norm_iteratedFDeriv_zero]
    apply le_add_of_nonneg_of_le (by positivity)
    exact ((norm_le_jnorm n f (g p)).trans hf').trans
      (le_self_pow₀ (one_le_two.trans hm) (degree_pos n).ne')

end Frame

namespace Good

variable {A : ℝ × X × Y → X} {B : ℝ × X × Y → Y} {u : X → Y}
  {K T t : ℝ} {x : X} [CompleteSpace X] [CompleteSpace Y]

/-- Joint spacetime jet bound. -/
public lemma jnorm_slab
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10)
    (hA : ContDiffAt ℝ n A (path A u (t, x)))
    (hB : ContDiffAt ℝ n B (path A u (t, x)))
    (hu : ContDiffAt ℝ n u (foot A u (t, x))) :
    jnorm n (lift A B u) (t, x) ≤
      (2 + K + jnorm n A (path A u (t, x)) + jnorm n B (path A u (t, x)) +
        jnorm n u (foot A u (t, x))) ^ degree n := by
  have h := (r.frame_slab ht hx hA hu).total hB (r.foot_eq ht hx) (D := 0)
    le_rfl (jnorm_mono (Nat.sub_le ..)) (by rw [add_zero])
  rw [zero_mul, mul_zero, zero_add] at h
  exact h

lemma bunch_arith {a b d : ℝ} (hd : 0 ≤ d) (h : b * a ≤ 1 / 4) :
    2 * b * (d * a) ≤ d / 2 := by
  linarith [mul_le_mul_of_nonneg_right h hd]

/-- On a bunched seam the coefficient of the highest (spatial)
jet of the old graph drops to `1/2`. No such contraction at order
zero is claimed (`n - 1` is truncated). -/
public lemma jnorm_seam
    (r : Good A B u K T) (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10)
    (hA : ContDiffAt ℝ n A (path A u (t, x)))
    (hB : ContDiffAt ℝ n B (path A u (t, x)))
    (hu : ContDiffAt ℝ n u (foot A u (t, x)))
    (hb : ‖dy B (path A u (t, x))‖ * (2 * ‖dx A (path A u (t, x))‖) ^ n ≤ 1 / 4) :
    jnorm n (fun x' => lift A B u (t, x')) x ≤ jnorm n u (foot A u (t, x)) / 2 +
      (2 + K + jnorm n A (path A u (t, x)) + jnorm n B (path A u (t, x)) +
        jnorm (n - 1) u (foot A u (t, x))) ^ degree n := by
  have hd := jnorm_nonneg n u (foot A u (t, x))
  exact ((r.frame_seam ht hx hA hu).total hB (r.foot_eq ht hx) hd le_rfl
    (le_add_of_nonneg_left (jnorm_nonneg ..))).trans (add_le_add (bunch_arith hd hb) le_rfl)

end Good

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Lift
