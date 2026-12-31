module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.EvalAux.HorizontalAndMixedSpectralBounds
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Vertical
public import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.VortexLayer.Spec

open Filter
open scoped Topology FastVector ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] public section

/-! ## Evaluation criterion -/

/-- Periodicity and joint jet bounds, rate `K`, at states of size `<K⁻¹`. -/
structure EvalData (σ K d : ℝ) (f : R3 → E → F) (A : ℝ) : Prop where
  per (y : E) : ‖y‖ < K⁻¹ → HPer 16 (fun x => f x y)
  jet (j : ℕ) (x : R3) (y : E) : ‖y‖ < K⁻¹ → JetBoundAt j σ K⁻¹
    (fun h : R3 × E => f (x + vertScale d h.1) (y + h.2)) 0 A

structure EvalSep (C : ℕ) (w : Weight) (K : ℝ) : Prop where
  two : 2 ≤ K
  cap : w.cap ≤ K
  allows : Allows w (K ^ C)

/-- Substitution into horizontal + vertical + two paired-difference gauge.
The loss, the smallness required and the bandwidth allowed are polynomial
or reciprocal-polynomial in a control parameter `K`. See
`EvalAux.criterion`. -/
structure EvalCriterion (σ : ℝ) (q C : ℕ) : Prop where
  pp {w K} (h : EvalSep C w K) {d : ℝ} (hd : 0 < d)
      {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : R3 → E → F} {A : ℝ} (hf : EvalData σ K d f A)
      {r s : ℝ} {y : Bool × Bool × R3 → E}
      (hy : (((Vert w d q).pair r).pair s).Bounds y (K ^ C)⁻¹) :
      (((Vert w d q).pair r).pair s).Bounds (fun x => f x.2.2 (y x)) (K ^ C * A)

namespace EvalCriterion

variable {σ : ℝ} {q C : ℕ} (hc : EvalCriterion σ q C)
variable {w : Weight} {K d A : ℝ} (h : EvalSep C w K) (hd : 0 < d)
include hc h hd

theorem base [CompleteSpace F] {f : R3 → E → F} (hf : EvalData σ K d f A)
    {y : R3 → E} (hy : (Vert w d q).Bounds y (K ^ C)⁻¹) :
    (Vert w d q).Bounds (fun x => f x (y x)) (K ^ C * A) :=
  ((hc.pp h hd hf ((hy.pair 0).pair 0)).face false).face false

theorem vert [CompleteSpace E] {f : R3 → E} (hp : HPer 16 f)
    (hf : ∀ j x, JetBoundAt j σ K⁻¹ (fun h => f (x + vertScale d h)) 0 A) :
    (Vert w d q).Bounds f (K ^ C * A) := by
  have : 0 < K := lt_of_lt_of_le (by norm_num) h.two
  let L := ContinuousLinearMap.fst ℝ R3 ℝ
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x =>
    (norm_fst_le x).trans_eq (one_mul _).symm
  have ht : EvalData σ K d (fun x (_ : ℝ) => f x) A :=
    ⟨fun _ _ => hp, fun j x _ _ =>
      (hf j x).precomp (z := 0) L (mul_le_of_le_one_left (inv_pos.mpr this).le hL)⟩
  exact hc.base h hd ht ((Gauge.zero _).mono (by positivity))

end EvalCriterion
end

namespace EvalAux

/-! ## Calibration

Suppose exponent c works in the mixed lemma for order zero (so for
the evaluation at state zero). This fixes its required jet order and loss `base`.
Budget also:
* depth ⌈K⌉ for taking down the weight cap in the horizontal argument;
* l further derivatives through lift l (end with q vertical and two
  paired);
* price D per derivative (worst over that range), step M per lift.

We can thus fix a total budget S polynomial in K; we take S⁻¹
as the admissible state size.
-/

def depth (K : ℝ) (l : ℕ) := order 0 K + ⌈K⌉₊ + l
def base (c : ℕ) (K : ℝ) := (K * K) ^ c
def price (σ : ℝ) (q : ℕ) (K : ℝ) := (depth K (q + 2) : ℝ) ^ max 1 σ * K
def step (σ : ℝ) (q c : ℕ) (K : ℝ) :=
  16 * 2 ^ (q + 2) * price σ q K * base c K

theorem poly_step (σ : ℝ) (q c : ℕ) : Poly (step σ q c) := by
  have h : Poly (fun K => ↑(depth K (q + 2))) := by
    simp only [depth, Nat.cast_add]
    exact ((poly_order _).add Poly.ceil).add (Poly.const (by positivity))
  have hb : Poly (base c) := (Poly.id.mul Poly.id).pow _
  exact ((Poly.const (by positivity)).mul ((h.rpow (by positivity)).mul Poly.id)).mul hb

structure Config where
  σ : ℝ
  q : ℕ
  w : Weight
  K : ℝ
  two : 2 ≤ K
  cap : w.cap ≤ K
  d : ℝ
  hd : 0 < d
  c : ℕ
  mixed : MixedCriterion σ 0 c
  allows : Allows w (K ^ c * K)
  S : ℝ
  total : step σ q c K ^ (q + 2 + 1) ≤ S

namespace Config

variable (p : Config)

def D := price p.σ p.q p.K
def M := step p.σ p.q p.c p.K

theorem one_K : 1 ≤ p.K := one_le_two.trans p.two
theorem K_pos : 0 < p.K := one_pos.trans_le p.one_K
theorem one_base : 1 ≤ base p.c p.K :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le p.one_K p.one_K)

theorem K_D : p.K ≤ p.D :=
  le_mul_of_one_le_left p.K_pos.le (Real.one_le_rpow
    (Nat.one_le_cast.mpr (by unfold depth; omega)) (by positivity))

theorem facts :
    2 ≤ p.K ∧ p.K ≤ p.D ∧ 1 ≤ base p.c p.K ∧
    1 ≤ (2 : ℝ) ^ (p.q + 2) ∧ p.M = 16 * 2 ^ (p.q + 2) * p.D * base p.c p.K :=
  ⟨p.two, p.K_D, p.one_base, one_le_pow₀ one_le_two, rfl⟩

theorem one_M : 1 ≤ p.M := by pay [p.facts]

theorem M_S : p.M ≤ p.S :=
  le_trans (le_self_pow₀ p.one_M (by omega)) p.total

theorem small : p.S⁻¹ < p.K⁻¹ := by pay [p.facts, p.M_S]

theorem S_pos : 0 < p.S := one_pos.trans_le (p.one_M.trans p.M_S)
omit [NormedSpace ℝ E] in
theorem zero_small : ‖(0 : E)‖ < p.K⁻¹ := by rw [norm_zero]; exact inv_pos.mpr p.K_pos

/-! ## Ready functions

Position input is in normalized coordinates scaling vertical lengths in
units d; here we just use joint isotropic jets.
-/

structure Ready (n : ℕ) (f : R3 × E → F) (A : ℝ) : Prop where
  per (y : E) : ‖y‖ < p.K⁻¹ → HPer 16 (fun x => f (x, y))
  jet (x : R3 × E) : ‖x.2‖ < p.K⁻¹ → JetBoundAt n p.σ p.K⁻¹ f x A

variable {p} {n l : ℕ} {f : R3 × E → F} {A B : ℝ}

theorem Ready.lower (hf : p.Ready n f A) {m : ℕ} (h : m ≤ n) : p.Ready m f A :=
  ⟨hf.per, fun x hx => (hf.jet x hx).order h⟩

theorem Ready.nonneg (hf : p.Ready n f A) : 0 ≤ A := (hf.jet (0, 0) p.zero_small).nonneg

private theorem deriv_per (hf : p.Ready (n + 1) f A)
    (y : E) (hy : ‖y‖ < p.K⁻¹) : HPer 16 (fun x => fderiv ℝ f (x, y)) := by
  intro z i x
  let u : R2 := (16 : ℝ) • unitVec i
  let a : R3 × E := (put u 0, 0)
  have shift (x z y) : (put (x + u) z, y) = (put x z, y) + a := by
    simp only [a, Prod.mk_add_mk, ← put_add, add_zero]
  dsimp only
  rw [shift, ← fderiv_comp_add_right]
  apply EventuallyEq.fderiv_eq
  have hs : ∀ᶠ v : R3 × E in 𝓝 (put x z, y), ‖v.2‖ < p.K⁻¹ :=
    continuous_snd.norm.continuousAt (gt_mem_nhds hy)
  filter_upwards [hs] with ⟨w, y'⟩ hy'
  change f ((w, y') + a) = f (w, y')
  rw [← put_hor w, ← shift]
  exact hf.per y' hy' _ i _

theorem Ready.deriv (hf : p.Ready (n + 1) f A) (hn : n + 1 ≤ depth p.K (p.q + 2)) :
    p.Ready n (fderiv ℝ f) (p.D * A) := by
  refine ⟨deriv_per hf, fun x hx => ((hf.jet x hx).fderiv (inv_pos.mpr p.K_pos)).weaken ?_⟩
  rw [div_inv_eq_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) p.K_pos.le) hf.nonneg
  exact_mod_cast hn

theorem Ready.trace [CompleteSpace F] (hf : p.Ready (order 0 p.K) f A) (z : ℝ) :
    (Hor p.w).Bounds (fun x => f (put x z, 0)) (base p.c p.K * A) := by
  refine p.mixed.hor p.two p.one_K p.cap p.allows (hf.per 0 p.zero_small z) (fun x _ => ?_)
  let L : R2 →L[ℝ] R3 × E :=
    (putCLM.comp (ContinuousLinearMap.inl ℝ R2 ℝ)).prod 0
  let a : R3 × E := (put 0 z, 0)
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun v => ?_
    change ‖(put v 0, (0 : E))‖ ≤ _
    simp [Prod.norm_def]
  have e (x : R2) : a + L x = (put x z, 0) := by
    change (put 0 z, 0) + (put x 0, (0 : E)) = _
    simp only [Prod.mk_add_mk, ← put_add, zero_add, add_zero]
  simp only [← e]
  exact (hf.jet (a + L x) (by rw [e]; exact p.zero_small)).pull L
    (mul_le_of_le_one_left (inv_pos.mpr p.K_pos).le hL)

/-! ## Difference increment

An input fits if the state component is small in the gauge and the
position component (normalized) allows a fixed vertical shift.

Given an evaluation bound in a gauge (for ready functions at budget n,
arbitrary value space), we can also bound differences — charging the
scaled input difference in that gauge. Evaluate the derivative along
line segments.
-/

variable {I : Type}

/-- Input for substitution. `pos` reads the space coordinate (independent
of paired flags). -/
structure Fit (p : Config) (g : Gauge I) (pos : I → R3) (u : I → R3 × E) : Prop where
  shift : ∃ a : ℝ, ∀ x, (u x).1 = vertScale p.d⁻¹ (pos x) + a • ez
  state : g.Bounds (fun x => (u x).2) p.S⁻¹

variable {g : Gauge I} {pos : I → R3} {u v : I → R3 × E}

theorem Fit.small (hu : p.Fit g pos u) (x : I) : ‖(u x).2‖ < p.K⁻¹ :=
  (hu.state.norm_le x).trans_lt p.small

theorem Fit.mix (hu : p.Fit g pos u) (hv : p.Fit g pos v) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    p.Fit g pos (fun x => (1 - t) • u x + t • v x) where
  state := hu.state.mix hv.state ht
  shift := by
    obtain ⟨a, ha⟩ := hu.shift
    obtain ⟨b, hb⟩ := hv.shift
    refine ⟨(1 - t) * a + t * b, fun x => ?_⟩
    simp only [Prod.fst_add, Prod.smul_fst, ha, hb]
    rw [smul_add, smul_add t, add_add_add_comm, ← add_smul, sub_add_cancel, one_smul,
      smul_smul, smul_smul, ← add_smul]

theorem same_pos_diff {r : ℝ} (h : ∀ x, (u x).1 = (v x).1)
    (hb : g.Bounds (fun x => r • ((v x).2 - (u x).2)) B) :
    g.Bounds (fun x => r • (v x - u x)) B := by
  have h0 := g.zero (E := R3)
  rw [← zero_add B]
  exact (h0.prod hb).congr fun x => Prod.ext (by simp [h]) rfl

/-- Evaluation estimate at derivative budget n and price P. -/
structure Estimate (p : Config) (g : Gauge I) (pos : I → R3) (n : ℕ) (P : ℝ) : Prop where
  eval {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : R3 × E → F} {A : ℝ} (hf : p.Ready n f A)
      {u : I → R3 × E} (hu : p.Fit g pos u) :
      g.Bounds (fun x => f (u x)) (P * A)

theorem Estimate.diff [CompleteSpace F] {P r : ℝ} (h : p.Estimate g pos n P)
    (hn : n + 1 ≤ depth p.K (p.q + 2)) (hf : p.Ready (n + 1) f A)
    (hu : p.Fit g pos u) (hv : p.Fit g pos v)
    (hb : g.Bounds (fun x => r • (v x - u x)) B) :
    g.Bounds (fun x => r • (f (v x) - f (u x))) (g.loss * (P * (p.D * A)) * B) := by
  let y (t : ℝ) x := (1 - t) • u x + t • v x
  have hy (x t) : HasDerivAt (fun t => y t x) (v x - u x) t := by
    simp only [y, ← AffineMap.lineMap_apply_module]
    exact AffineMap.hasDerivAt_lineMap
  have hs (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x) :=
    (hf.jet (y t x) ((hu.mix hv ht).small x)).smooth
  have hne : ((n + 1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  refine (g.ftc (g := fun t x => r • f (y t x))
    (g' := fun t x => fderiv ℝ f (y t x) (r • (v x - u x))) ?_ ?_).congr ?_
  · intro t ht x
    rw [map_smul]
    exact (((hs t ht x).differentiableAt hne).hasFDerivAt.comp_hasDerivAt t
      (hy x t)).const_smul r
  · intro t ht
    exact (h.eval (hf.deriv hn) (hu.mix hv ht)).clm_apply hb
  · intro x; simp [y, smul_sub]

/-- The evaluation estimate through stage l. -/
structure Stage (p : Config) (g : Gauge I) (pos : I → R3) (l : ℕ) : Prop where
  loss : g.loss ≤ 2 ^ (l + 1)
  est : p.Estimate g pos (depth p.K l) (p.M ^ (l + 1))

/-! ## Horizontal induction

For the first gauge (l=0), vertical slices uniformly, we start at
an exponentially poor estimate (bounded fields pay with loss exp(cap))
and use one more derivative to improve by a factor 4 until we reach
polynomial cost M.
-/

def iter (p : Config) (j : ℕ) := p.M * 4 ^ ⌈p.K⌉₊ / 4 ^ j

theorem iter_exp (p : Config) : Real.exp p.w.cap ≤ p.iter 0 := by
  rw [iter, pow_zero, div_one]
  exact ((Real.exp_le_exp.mpr p.cap).trans (exp_le_four _)).trans
    (le_mul_of_one_le_left (by positivity) p.one_M)

theorem iter_step (p : Config) (ha : 0 ≤ A) {j : ℕ} (hj : j + 1 ≤ ⌈p.K⌉₊) :
    base p.c p.K * A + 2 * (p.iter j * (p.D * A)) * p.S⁻¹ ≤ p.iter (j + 1) * A := by
  have h : (4 : ℝ) ^ j * 4 ≤ 4 ^ ⌈p.K⌉₊ := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hj
  rw [iter, iter, pow_succ]
  pay [ha, p.facts, p.M_S, h, show 0 < (4 : ℝ) ^ j by positivity]

theorem horiz_aux (p : Config) {j : ℕ} (hj : j ≤ ⌈p.K⌉₊) :
    p.Estimate (Vert p.w p.d 0) id (order 0 p.K + j) (p.iter j) := by
  induction j with
  | zero =>
    constructor
    intro E F _ _ _ _ _ f A hf u hu
    refine vert_zero.mpr fun z => (Atom.tiny (fun x => ?_)).bounds
    unfold slice
    apply (hf.jet _ (hu.small _)).norm_le.trans
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right p.iter_exp hf.nonneg
  | succ j ih =>
    specialize ih (by omega)
    constructor
    intro E F _ _ _ _ _ f A hf u hu
    let u₀ x := ((u x).1, (0 : E))
    have hu₀ : p.Fit (Vert p.w p.d 0) id u₀ :=
      ⟨hu.shift, (Gauge.zero _).mono (inv_nonneg.mpr p.S_pos.le)⟩
    have hb := ih.diff (r := 1) (by unfold depth; omega) hf hu₀ hu
      (same_pos_diff (fun _ => rfl) (hu.state.congr fun x => by simp [u₀]))
    rw [vert_loss, pow_one] at hb
    have h₀ : (Vert p.w p.d 0).Bounds (fun x => f (u₀ x)) (base p.c p.K * A) := by
      obtain ⟨a, ha⟩ := hu.shift
      refine vert_zero.mpr fun z =>
        ((hf.lower (Nat.le_add_right ..)).trace (p.d⁻¹ * z + a)).congr fun x => ?_
      simp only [slice, u₀, ha, id_eq, vertScale_put, ← put_add_right]
    refine ((h₀.add hb).congr (fun x => ?_)).mono (p.iter_step hf.nonneg hj)
    rw [one_smul, add_sub_cancel]

theorem horiz (p : Config) : p.Stage (Vert p.w p.d 0) id 0 := by
  refine ⟨vert_loss.le, ?_⟩
  have e : p.M ^ (0 + 1) = p.iter ⌈p.K⌉₊ := by
    rw [pow_one, iter, mul_div_cancel_right₀ _ (by positivity)]
  rw [e]
  exact p.horiz_aux le_rfl

/-! ## Lifting -/

section Lift
variable [CompleteSpace F]

theorem Stage.next_eval (h : p.Stage g pos l)
    (hf : p.Ready (depth p.K (l + 1)) f A) (hu : p.Fit g pos u) :
    g.Bounds (fun x => f (u x)) (p.M ^ (l + 1 + 1) * A) :=
  (h.est.eval (hf.lower (Nat.le_succ _)) hu).mono
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.one_M (Nat.le_succ _)) hf.nonneg)

theorem Stage.diff_unit (h : p.Stage g pos l) (hl : l < p.q + 2)
    (hf : p.Ready (depth p.K (l + 1)) f A)
    (hu : p.Fit g pos u) (hv : p.Fit g pos v) {r : ℝ}
    (hb : g.Bounds (fun x => r • (v x - u x)) 2) :
    g.Bounds (fun x => r • (f (v x) - f (u x))) (p.M ^ (l + 1 + 1) * A) := by
  refine (h.est.diff (by unfold depth; omega) hf hu hv hb).mono ?_
  have hg : g.loss ≤ 2 ^ (p.q + 2) :=
    h.loss.trans (pow_le_pow_right₀ one_le_two (by omega))
  rw [pow_succ p.M (l + 1)]
  pay [hg, hf.nonneg, p.facts, one_le_pow₀ (n := l + 1) p.one_M]

end Lift

theorem small_one (p : Config) : p.S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (p.one_M.trans p.M_S)

theorem Stage.pair (h : p.Stage g pos l) (hl : l < p.q + 2) (r : ℝ) :
    p.Stage (g.pair r) (fun x => pos x.2) (l + 1) := by
  refine ⟨?_, ⟨?_⟩⟩
  · rw [Gauge.pair_loss, pow_succ']
    exact mul_le_mul_of_nonneg_left h.loss (by positivity)
  intro E F _ _ _ _ _ f A hf u hu
  obtain ⟨a, ha⟩ := hu.shift
  have hu' (b : Bool) : p.Fit g pos (fun x => u (b, x)) :=
    ⟨⟨a, fun x => ha (b, x)⟩, hu.state.face b⟩
  exact Gauge.pair_iff.mpr ⟨fun b => h.next_eval hf (hu' b),
    h.diff_unit hl hf (hu' false) (hu' true)
      (same_pos_diff (fun x => by rw [ha, ha])
        (hu.state.delta.mono (p.small_one.trans one_le_two)))⟩

theorem vertical (p : Config) (l : ℕ) (hl : l ≤ p.q) :
    p.Stage (Vert p.w p.d l) id l := by
  induction l with
  | zero => exact p.horiz
  | succ l ih =>
    specialize ih (by omega)
    refine ⟨vert_loss.le, ⟨?_⟩⟩
    intro E F _ _ _ _ _ f A hf u hu
    have hu' : p.Fit (Vert p.w p.d l) id u :=
      ⟨hu.shift, hu.state.vert_le (Nat.le_succ _)⟩
    refine vert_succ.mpr ⟨ih.next_eval hf hu', fun h => ?_⟩
    obtain ⟨a, ha⟩ := hu.shift
    let v x := u (x + h • ez)
    have hv₁ (x) : (v x).1 = vertScale p.d⁻¹ x + (h * p.d⁻¹ + a) • ez := by
      rw [ha (x + h • ez), id_eq, map_add, map_smul, vertScale_ez, smul_smul, add_assoc, add_smul]
    have hv : p.Fit (Vert p.w p.d l) id v :=
      ⟨⟨_, hv₁⟩, hu'.state.vert_shift _⟩
    refine ih.diff_unit (r := p.d / h) (by omega) hf hu' hv ?_
    by_cases h0 : h = 0
    · subst h
      simp only [div_zero, zero_smul]
      exact (Gauge.zero _).mono (by positivity)
    have hz := (Vert p.w p.d l).const ez
    rw [norm_ez] at hz
    refine ((hz.prod (hu.state.vert_diff h)).mono ?_).congr ?_
    · exact (add_le_add le_rfl p.small_one).trans_eq (by norm_num)
    intro x
    refine Prod.ext ?_ rfl
    simp only [Prod.smul_fst, Prod.fst_sub, hv₁, ha, id_eq, add_smul, ← add_assoc]
    rw [add_sub_add_right_eq_sub, add_sub_cancel_left, smul_smul, ← mul_assoc,
      div_mul_cancel₀ _ h0, mul_inv_cancel₀ p.hd.ne', one_smul]

/-! ## Conclusion in physical coordinates -/

variable {φ : R3 → E → F}

def normed (p : Config) (φ : R3 → E → F) : R3 × E → F :=
  fun x => φ (vertScale p.d x.1) x.2

theorem ready (hφ : EvalData p.σ p.K p.d φ A) (n : ℕ) :
    p.Ready n (p.normed φ) A where
  per y hy z i x := by
    simp only [normed, vertScale_put]
    exact hφ.per y hy _ i x
  jet x hx := by
    let f (u : R3 × E) := φ (vertScale p.d x.1 + vertScale p.d u.1) (x.2 + u.2)
    have hf : JetBoundAt n p.σ p.K⁻¹ f (-x + x) A := by
      rw [neg_add_cancel]; exact hφ.jet n _ _ hx
    have e : (fun u => f (-x + u)) = p.normed φ := by
      funext u
      simp [f, normed]
    rw [← e]
    exact hf.shift

theorem pp [CompleteSpace F] (hφ : EvalData p.σ p.K p.d φ A)
    {r s : ℝ} {y : Bool × Bool × R3 → E}
    (hy : (((Vert p.w p.d p.q).pair r).pair s).Bounds y p.S⁻¹) :
    (((Vert p.w p.d p.q).pair r).pair s).Bounds (fun x => φ x.2.2 (y x)) (p.S * A) := by
  let u (x : Bool × Bool × R3) := (vertScale p.d⁻¹ x.2.2, y x)
  have h := ((p.vertical p.q le_rfl).pair (by omega) r).pair (by omega) s
  have hf := ready hφ (depth p.K (p.q + 2))
  have b := h.est.eval hf (u := u) ⟨⟨0, fun _ => by simp [u]⟩, hy⟩
  refine (b.congr (fun x => ?_)).mono (mul_le_mul_of_nonneg_right p.total hf.nonneg)
  simp only [u, normed, vertScale_cancel_inv p.hd.ne']

end Config

/-- The evaluation criterion is available for any fixed vertical order. -/
public theorem criterion (σ : ℝ) (q : ℕ) : ∃ C ≥ 2, EvalCriterion σ q C := by
  obtain ⟨c, hc⟩ := mixed σ 0
  obtain ⟨C, hC, hb⟩ := ((poly_step σ q c).pow (q + 2 + 1)).bound (c + 2)
  let p {w K d} (h : EvalSep C w K) (hd : 0 < d) : Config :=
    ⟨σ, q, w, K, h.two, h.cap, d, hd, c, hc,
      h.allows.mono (by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (one_le_two.trans h.two) (by omega)),
      K ^ C, hb K h.two⟩
  refine ⟨C, by omega, ⟨?_⟩⟩
  intro w K h d hd E F _ _ _ _ _ f A hf r s y hy
  exact (p h hd).pp hf hy

end EvalAux
end VorticityPreparation.VortexLayer.Spec

end

end OAI.MathematicalPhysics.NavierStokes
