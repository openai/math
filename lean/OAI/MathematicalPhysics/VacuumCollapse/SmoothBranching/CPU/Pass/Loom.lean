module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP.Fresnel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Lp.lpSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average

/-!
# Threading matrices: Wick algebra

Jet estimates for growing products of (fixed-size) matrices and entrywise
jet estimates for inverses of growing matrices. In both cases we manufacture
a contraction by dilating the independent variable.

This file works mainly with jets at the origin. This is useful for stationary
phase (Ci3), especially when joint derivatives in parameters and in the
integration variables are wanted.

* `jet_inverse`, `jet_inverse_at`: derivatives of inverses of a growing
  matrix (only entrywise estimates needed).
* `Threaded.of_anchor`: consecutive products cost-free through derivatives,
  by comparison with baseline safe products at the center only.
* `ArrayJet.by_restriction`: joint jet bounds, testing with fixed spaces.
* `wick_jet`, `wick_diff`: derivative and comparison estimates for Wick terms.
* `Safe.logFre_jet`, `Safe.logFre_diff`: logarithmic Fresnel multiplier,
  with derivative and comparison estimates under entrywise assumptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Filter Ultra
open scoped Topology FastInstances FastInstances.Normed

section Jets

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {b : Budget} {k : Hy ℕ} {X Y : Hy ℝ}
variable {ι : Hy Type} [∀ [UIdx], Nonempty ι]

/-- Hyperfinite sum in a jet estimate. -/
lemma mend_sum {s : Family (Finset ι)} (hs : ↑s.card ≲[b] 1)
    {f : Family (ι → E → F)} {x : Hy E}
    (hf : ∀ i : Family ι, Ev (i ∈ s) → JetAt b k X (f i) x) :
    JetAt b k X (fun z => ∑ i ∈ s, f i z) x := by
  by_cases h : Ev s.Nonempty
  · have cd : Ev (∀ i ∈ s, ContDiffAt ℝ k (f i) x) :=
      ev_forall'.mpr fun i => ev_imp.mpr fun hi => (hf i hi).cd
    obtain ⟨i, hi⟩ := ev_exists'.mp
      (h.mono fun hs => s.exists_max_image (fun i => jnorm k (f i) x) hs)
    refine JetAt.of_bound (hs.mul_left (hf i hi.left).bound) ?_
    filter_upwards [cd, hi] with _ cd hi
    refine ⟨ContDiffAt.sum cd, ?_⟩
    simp only [← Finset.sum_apply]
    exact (jnorm_sum cd).trans ((Finset.sum_le_sum hi.2).trans (by simp))
  · refine JetAt.zero.congr ?_
    filter_upwards [ev_not.mpr h] with _ h
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem shrink_norm {a : ℝ} (ha : a ∈ Set.Ioc 0 1) {n : ℕ} {f : E → F}
    (hf : ContDiffAt ℝ n f 0) :
    jnorm n (fun x => f (a • x)) 0 ≤ ‖f 0‖ + jnorm n f 0 * a := by
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ a :=
    L.opNorm_le_bound ha.1.le fun x => by
      simp only [L, smul_apply, norm_smul, Real.norm_of_nonneg ha.1.le,
        ContinuousLinearMap.id_apply, le_refl]
  change jnorm n (fun x => f (L x)) 0 ≤ _
  apply jnorm_le_iff.mpr
  rintro (_|i) hi
  · simp; exact mul_nonneg (jnorm_nonneg ..) ha.1.le
  · rw [iteratedFDeriv_comp_clm L (by rw [map_zero]; exact hf.of_le (Nat.cast_le.mpr hi)), map_zero]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul (iteratedFDeriv_le_jnorm hi) ?_ (pow_nonneg (norm_nonneg _) _)
      (jnorm_nonneg ..)).trans (le_add_of_nonneg_left (norm_nonneg _))
    exact (pow_le_of_le_one (norm_nonneg _) (hL.trans ha.2) (by omega)).trans hL

private theorem unshrink_norm {a : ℝ} (ha : a ∈ Set.Ioc 0 1) {n : ℕ} {f : E → F}
    (hf : ContDiffAt ℝ n (fun x => f (a • x)) 0) :
    jnorm n f 0 ≤ a⁻¹ ^ n * jnorm n (fun x => f (a • x)) 0 := by
  let L : E →L[ℝ] E := a⁻¹ • ContinuousLinearMap.id ℝ E
  have ia := inv_nonneg.mpr ha.1.le
  have hL : ‖L‖ ≤ a⁻¹ :=
    L.opNorm_le_bound ia fun x => by
      simp only [L, smul_apply, norm_smul, Real.norm_of_nonneg ia, ContinuousLinearMap.id_apply,
        le_refl]
  have h := jnorm_comp_clm (y := 0) L ((map_zero L).symm ▸ hf)
  rw [map_zero, show (fun y => f (a • L y)) = f from
    funext fun y => congrArg _ (smul_inv_smul₀ ha.1.ne' y)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (le_max_of_le_left zero_le_one)
      (max_le ((one_le_inv₀ ha.1).mpr ha.2) hL) _) (jnorm_nonneg ..))

private theorem shrink {f : Hy (E → F)} (h : JetAt b k 1 f 0) (hx : ‖f 0‖ ≲[b] X)
    {a : Hy ℝ} (ha : Ev (a ∈ Set.Ioc (0:ℝ) 1)) :
    JetAt b k (|X| + a) (fun x => f (a • x)) 0 := by
  refine JetAt.of_bound (B := (‖f 0‖ + jnorm k f 0 * a)) ?_ ?_
  · have hp : Ev (0 < a) := ha.mono fun e => e.1
    ugrow [hx, hp, h.bound]
  · filter_upwards [ha, h.cd] with _ ha hf
    exact ⟨(show ContDiffAt ℝ k f (a • (0:E)) by rwa [smul_zero]).comp 0
      (contDiffAt_const.smul contDiffAt_id), shrink_norm ha hf⟩

private theorem undo (hk : b.PowClosed k) {f : Hy (E → F)} (hc : Ev (ContDiffAt ℝ k f 0))
    (h : ∀ a : Hy ℝ, a ≺[b] 1 → Ev (a ∈ Set.Ioc (0:ℝ) 1) →
      JetAt b k 1 (fun x => f (a • x)) 0) :
    JetAt b k 1 f 0 := by
  refine ⟨hc, ?_⟩
  by_contra fail
  let N : Hy ℝ := max 1 (jnorm k f 0)
  have n : Ev (1 ≤ N) := .of_forall (le_max_left ..)
  have j : jnorm k f 0 ≲[b] N :=
    .of_le (.of_forall (jnorm_nonneg ..)) (.of_forall (le_max_right ..))
  have hn : 1 ≺[b] N := fun e => fail (j.trans e)
  let r : Hy ℝ := N ^ (((k + 1 : ℕ) : ℝ)⁻¹)
  have r1 : Ev (1 ≤ r) := n.mono fun e => Real.one_le_rpow e (by positivity)
  have p : Ev (r ^ k * r = N) :=
    n.mono fun e => by
      rw [← pow_succ]
      exact Real.rpow_inv_natCast_pow (zero_le_one.trans e) (Nat.succ_ne_zero k)
  have hr : 1 ≺[b] r := by
    intro e
    ugrow [hn, hk e, e, p]
  have ir : Ev (r⁻¹ ∈ Set.Ioc (0:ℝ) 1) :=
    r1.mono fun e => ⟨inv_pos.mpr (one_pos.trans_le e), inv_le_one_of_one_le₀ e⟩
  have s := h r⁻¹ (by ugrow [hr]) ir
  have j' : jnorm k f 0 ≲[b] r ^ k := by
    refine .trans ?_ (.mul_right .rfl s.bound)
    refine .of_le (.of_forall (jnorm_nonneg ..)) ?_
    filter_upwards [s.cd, ir] with _ hc ha
    simpa only [inv_inv] using unshrink_norm ha hc
  have n' : N ≲[b] r ^ k := .max
    (.of_le (.of_forall zero_le_one) (r1.mono fun e => one_le_pow₀ e)) j'
  exact hr (by ugrow [n', p, hn])

/-- Bootstrap over a hyperfinite index set. Dissipation need only apply
to jets in the shrunk independent variable. -/
private theorem boot (hk : b.PowClosed k)
    {s : Family (Finset ι)} {f : Family (ι → E → F)}
    (hc : ∀ i : Family ι, Ev (i ∈ s) → Ev (ContDiffAt ℝ k (f i) 0))
    (gain : ∀ a : Hy ℝ, a ≺[b] 1 → Ev (a ∈ Set.Ioc (0:ℝ) 1) →
      ∀ M : Hy ℝ, 1 ≺[b] M →
      (∀ i : Family ι, Ev (i ∈ s) → JetAt b k M (fun x => f i (a • x)) 0) →
      ∀ i : Family ι, Ev (i ∈ s) → jnorm k (fun x => f i (a • x)) 0 ≺[b] M) :
    ∀ i : Family ι, Ev (i ∈ s) → JetAt b k 1 (f i) 0 := by
  intro i hi
  refine undo hk (hc i hi) ?_
  intro a ha ha'
  let N : Family (ι → ℝ) := fun j => jnorm k (fun x => f j (a • x)) 0
  obtain ⟨j, hj⟩ := ev_exists'.mp (hi.mono fun h => s.exists_max_image N ⟨i, h⟩)
  have bound (t : Family ι) (ht : Ev (t ∈ s)) :
      JetAt b k (N j) (fun x => f t (a • x)) 0 := by
    apply JetAt.of_bound .rfl
    filter_upwards [hc t ht, hj, ht] with _ h hj ht
    exact ⟨(show ContDiffAt ℝ k (f t) (a • (0:E)) by rwa [smul_zero]).comp 0
      (contDiffAt_const.smul contDiffAt_id), hj.2 _ ht⟩
  refine (bound i hi).mono ?_
  by_contra e
  exact gain a ha ha' (N j) e bound j hj.left .rfl

end Jets

/-! ## Matrix inverse -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem small_rest {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {k : Hy ℕ} {X M : Hy ℝ} {c : Hy F} {f g : Hy (E → F)}
    (hc : ‖c‖ ≲[b] 1) (hM : 1 ≺[b] M)
    (hg : JetAt b k X g 0) (hX : X ≺[b] M)
    (e : Ev (f =ᶠ[𝓝 0] (fun x => c + g x))) :
    jnorm k f 0 ≺[b] M := by
  have hg' : JetAt b k (1 + |X|) g 0 := hg.mono (by ugrow [])
  have hc' : JetAt b k (1 + |X|) (fun _ : E => c) 0 :=
    (JetAt.const hc).mono (by ugrow [])
  ugrow [((hc'.add hg').congr e).bound, hM, hX]

variable {b : Budget} {k : Hy ℕ}

section Matrix
variable {K : Type} [NormedField K] [NormedAlgebra ℝ K]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem cd_det {A : E → Matrix ι ι K} {n : ℕ}
    (ha : ∀ i j, ContDiffAt ℝ n (fun x => A x i j) 0) :
    ContDiffAt ℝ n (fun x => (A x).det) 0 := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  suffices ∀ s : Finset ι, ContDiffAt ℝ n (fun x => ∏ i ∈ s, A x (σ i) i) 0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using contDiffAt_const
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    exact (ha _ _).mul ih

private theorem cd_inv {A : E → Matrix ι ι K} {n : ℕ}
    (ha : ∀ i j, ContDiffAt ℝ n (fun x => A x i j) 0)
    (hd : (A 0).det ≠ 0) (i j : ι) :
    ContDiffAt ℝ n (fun x => (A x)⁻¹ i j) 0 := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((cd_det ha).inv hd).mul (cd_det fun k l => ?_)
  rcases eq_or_ne k j with rfl|hne
  · simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hne]; exact ha k l

open Matrix in
private theorem inv_split {A : E → Matrix ι ι K} {n : ℕ}
    (ha : ∀ i j, ContDiffAt ℝ n (fun x => A x i j) 0)
    (hd : (A 0).det ≠ 0) (a : ℝ) (i j : ι) :
    (fun x => (A (a • x))⁻¹ i j) =ᶠ[𝓝 0]
    (fun x => (A 0)⁻¹ i j +
      ∑ p, (A 0)⁻¹ i p * ∑ q, (A 0 p q - A (a • x) p q) * (A (a • x))⁻¹ q j) := by
  have he := (cd_det ha).continuousAt.eventually_ne hd
  have ha0 : Tendsto (fun x : E => a • x) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun x : E => a • x) := continuous_const.smul continuous_id
    simpa only [smul_zero] using h.tendsto 0
  filter_upwards [ha0.eventually he] with x hx
  let B := A 0
  let C := A (a • x)
  change C⁻¹ i j = (B⁻¹ + B⁻¹ * ((B - C) * C⁻¹)) i j
  rw [sub_mul, mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hx), mul_sub, ← mul_assoc,
    nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hd), mul_one, one_mul, add_sub_cancel]

end

variable {ι : Hy Type} [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι] [∀ [UIdx], DecidableEq ι]

/-- Entrywise implicit function estimate for inverses of growing matrices. -/
theorem jet_inverse (hk : b.PowClosed k) (hi : ↑(Fintype.card ι) ≲[b] 1)
    {A : Family (E → Matrix ι ι K)}
    (ha : ∀ i j : Family ι, JetAt b k 1 (fun x => A x i j) 0)
    (hd : Ev ((A 0).det ≠ 0))
    (hu : ∀ i j : Family ι, ‖(A 0)⁻¹ i j‖ ≲[b] 1)
    (i j : Family ι) : JetAt b k 1 (fun x => (A x)⁻¹ i j) 0 := by
  have cd : Ev (∀ p q, ContDiffAt ℝ k (fun x => A x p q) 0) :=
    ev_forall'.mpr fun p => ev_forall'.mpr fun q => (ha p q).cd
  refine boot hk (s := Finset.univ)
    (f := (fun (t : ι × ι) x => (A x)⁻¹ t.1 t.2))
    (fun t _ => ?_) ?_ (i, j) (.of_forall (Finset.mem_univ _))
  · filter_upwards [cd, hd] with _ h hd using cd_inv h hd t.1 t.2
  intro a ha₀ ha₁ M hM bound t _
  have diff (p q : Family ι) : JetAt b k a (fun x => A 0 p q - A (a • x) p q) 0 := by
    have h := (JetAt.const (ha p q).val).sub (ha p q)
    refine (shrink (X := 0) h ?_ ha₁).mono (by ugrow [])
    simp only [sub_self, norm_zero]
    exact .rfl
  have jp (p : Family ι) : JetAt b k (a * M)
      (fun x => ∑ q, (A 0 p q - A (a • x) p q) * (A (a • x))⁻¹ q t.2) 0 :=
    mend_sum hi fun q _ =>
      (diff p q).mul (bound (q, t.2) (.of_forall (Finset.mem_univ _))) hk
  have j : JetAt b k (1 * (a * M))
      (fun x => ∑ p, (A 0)⁻¹ t.1 p * ∑ q, (A 0 p q - A (a • x) p q) * (A (a • x))⁻¹ q t.2) 0 :=
    mend_sum hi fun p _ => (JetAt.const (hu t.1 p)).mul (jp p) hk
  refine small_rest (hu t.1 t.2) hM j (by ugrow [ha₀, hM]) ?_
  filter_upwards [cd, hd] with _ h hd using inv_split h hd a t.1 t.2

end Matrix

/-! ## Transfer products -/

section
variable {R : Type*} [Monoid R]

/-- Multiply factors `[l, r)` (earliest factor on right). -/
def strand (l : ℕ) : ℕ → (ℕ → R) → R
  | 0, _ => 1
  | r+1, f => if l ≤ r then f r * strand l r f else 1

variable {l m r : ℕ} (f : ℕ → R)

lemma strand_self (l : ℕ) : strand l l f = 1 := by
  cases l with
  | zero => rfl
  | succ _ => rw [strand, ite_eq_right (by omega)]

lemma strand_succ (h : l ≤ r) : strand l (r+1) f = f r * strand l r f := by
  rw [strand, ite_eq_left h]

lemma strand_split (hl : l ≤ m) (hr : m ≤ r) :
    strand l r f = strand m r f * strand l m f := by
  induction r, hr using Nat.le_induction with
  | base => rw [strand_self, one_mul]
  | succ r h ih => rw [strand_succ f (hl.trans h), ih, strand_succ f h, mul_assoc]

lemma strand_cons (h : l < r) :
    strand l r f = strand (l+1) r f * f l := by
  rw [strand_split f (Nat.le_succ l) h, strand_succ f le_rfl, strand_self, mul_one]

lemma strand_congr {f g : ℕ → R} (h : ∀ i, l ≤ i → i < r → f i = g i) :
    strand l r f = strand l r g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [strand, strand]
    split
    case isTrue hr =>
      rw [h r hr (by omega), ih (fun i a b => h i a (by omega))]
    rfl

end

section
variable {R : Type*} [Ring R]

/-- Linearize the transfer product at `b`, inserting `d`. -/
def thread (l r : ℕ) (b d : ℕ → R) : R :=
  strand l r b + ∑ i ∈ Finset.Ico l r,
    strand (i+1) r b * d i * strand l i b

variable {l r : ℕ} (f b d : ℕ → R)

lemma strand_sub (h : l ≤ r) :
    strand l r f - strand l r b =
      ∑ i ∈ Finset.Ico l r, strand (i+1) r b * (f i - b i) * strand l i f := by
  let g (i : ℕ) := strand i r b * strand l i f
  calc
    _ = g r - g l := by simp [g, strand_self]
    _ = ∑ i ∈ Finset.Ico l r, (g (i+1) - g i) := by
      rw [Finset.sum_Ico_eq_sub _ h, Finset.sum_range_sub g,
        Finset.sum_range_sub g, sub_sub_sub_cancel_right]
    _ = _ := Finset.sum_congr rfl fun i hi => by
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
      unfold g
      rw [strand_succ f h₁, strand_cons b h₂, mul_sub, sub_mul, ← mul_assoc]

lemma strand_add_sum (h : l ≤ r) :
    strand l r f = strand l r b +
      ∑ i ∈ Finset.Ico l r, strand (i+1) r b * (f i - b i) * strand l i f :=
  sub_eq_iff_eq_add'.mp (strand_sub f b h)

lemma strand_sub_thread (h : l ≤ r) :
    strand l r f - thread l r b d =
      ∑ i ∈ Finset.Ico l r, strand (i+1) r b *
        ((f i - b i - d i) * strand l i f + d i * (strand l i f - strand l i b)) := by
  unfold thread
  rw [← sub_sub, strand_sub f b h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, mul_assoc, ← mul_sub, mul_sub (d i), sub_mul (f i - b i),
    ← add_sub_assoc, sub_add_cancel]

end

/-! ## Jet estimates -/

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

variable {X Y : Hy ℝ}

private def times : Proc →L[ℝ] Proc →L[ℝ] Proc :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ Proc))

/-- Matrix multiplication, with either order of multiplication for
the bounds allowed via `mono`. -/
lemma mend_mul (hk : b.PowClosed k) {f g : Hy (E → Proc)} {x : Hy E}
    (hf : JetAt b k X f x) (hg : JetAt b k Y g x) :
    JetAt b k (X * Y) (fun z => f z * g z) x := by
  exact JetAt.bilinear times hf hg hk

private theorem cd_strand {f : E → ℕ → Proc} {n l r : ℕ} (h : l ≤ r)
    (hf : ∀ i, l ≤ i → i < r → ContDiffAt ℝ n (fun x => f x i) 0) :
    ContDiffAt ℝ n (fun x => strand l r (f x)) 0 := by
  induction r, h using Nat.le_induction with
  | base => simp only [strand_self]; exact contDiffAt_const
  | succ r h ih =>
    simp only [strand_succ _ h]
    exact (times.contDiff.comp_contDiffAt 0 (hf r h (by omega))).clm_apply
      (ih (fun i a b => hf i a (by omega)))

/-- All consecutive transfer products are unit-cost, through jet order `k`. -/
def Threaded (b : Budget) (k n : Hy ℕ) (f : Hy (E → ℕ → Proc)) : Prop :=
  ∀ l r : Hy ℕ, Ev (l ≤ r ∧ r ≤ n) →
    JetAt b k 1 (fun x => strand l r (f x)) 0

namespace Threaded

variable {n l r : Hy ℕ} {f g d : Hy (E → ℕ → Proc)}

lemma whole (hf : Threaded b k n f) :
    JetAt b k 1 (fun x => strand 0 n (f x)) 0 :=
  hf _ _ (.of_forall ⟨Nat.zero_le _, le_rfl⟩)

private theorem ico_sum (hn : ↑n ≲[b] 1) (h : Ev (l ≤ r ∧ r ≤ n)) {u : Hy (ℕ → E → Proc)}
    (hu : ∀ i : Hy ℕ, Ev (i < n) → Ev (l ≤ i ∧ i ≤ n) → Ev (i+1 ≤ r ∧ r ≤ n) →
      JetAt b k X (u i) 0) :
    JetAt b k X (fun x => ∑ i ∈ Finset.Ico l r, u i x) 0 := by
  apply mend_sum
  · refine .trans (.of_le (.of_forall (Nat.cast_nonneg _)) ?_) hn
    filter_upwards [h] with _ h
    rw [Nat.card_Ico]
    exact_mod_cast (Nat.sub_le r l).trans h.2
  · intro i hi
    have hc := hi.mono Finset.mem_Ico.mp
    apply hu <;> filter_upwards [hc, h] with _ _ _ <;> omega

private theorem diff_aux (hk : b.PowClosed k) (hn : ↑n ≲[b] 1)
    (hf : ∀ s t : Hy ℕ, Ev (s ≤ t ∧ t ≤ n) →
      JetAt b k Y (fun x => strand s t (f x)) 0)
    (hg : Threaded b k n g)
    (hd : ∀ i : Hy ℕ, Ev (i < n) → JetAt b k X (fun x => f x i - g x i) 0)
    (h : Ev (l ≤ r ∧ r ≤ n)) :
    JetAt b k (1 * X * Y) (fun x => strand l r (f x) - strand l r (g x)) 0 := by
  have w : JetAt b k (1 * X * Y)
      (fun x => ∑ i ∈ Finset.Ico l r,
        strand (i+1) r (g x) * (f x i - g x i) * strand l i (f x)) 0 :=
    ico_sum hn h fun i hi hl hr =>
      mend_mul hk (mend_mul hk (hg _ _ hr) (hd i hi)) (hf _ _ hl)
  exact w.congr (h.mono fun h => .of_forall fun _ => strand_sub _ _ h.1)

lemma diff (hk : b.PowClosed k) (hn : ↑n ≲[b] 1)
    (hf : Threaded b k n f) (hg : Threaded b k n g)
    (hd : ∀ i : Hy ℕ, Ev (i < n) → JetAt b k X (fun x => f x i - g x i) 0)
    (h : Ev (l ≤ r ∧ r ≤ n)) :
    JetAt b k X (fun x => strand l r (f x) - strand l r (g x)) 0 :=
  (diff_aux hk hn hf hg hd h).mono (by ugrow [])

/-- Construct `Threaded` by comparison with safe reference values.
Only the *values* of products of the reference are needed. -/
lemma of_anchor (hk : b.PowClosed k) (hn : ↑n ≲[b] 1) (w : Hy (ℕ → Proc))
    (hw : ∀ s t : Hy ℕ, Ev (s ≤ t ∧ t ≤ n) → ‖strand s t w‖ ≲[b] 1)
    (hf : ∀ i : Hy ℕ, Ev (i < n) → JetAt b k 1 (fun x => f x i) 0)
    (hX : X ≺[b] 1)
    (hd : ∀ i : Hy ℕ, Ev (i < n) → ‖f 0 i - w i‖ ≲[b] X) :
    Threaded b k n f := by
  intro l r hlr
  let I : Hy (Finset (ℕ × ℕ)) :=
    ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter fun p => p.1 ≤ p.2
  have imem (p : Hy (ℕ × ℕ)) :
      Ev (p ∈ I) ↔ Ev (p.1 ≤ p.2 ∧ p.2 ≤ n) := by
    simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor <;> exact fun h => h.mono fun h => by omega
  refine boot hk (s := I) (f := (fun p x => strand p.1 p.2 (f x)))
    ?_ ?_ (l, r) ((imem _).mpr hlr)
  · have hc : Ev (∀ i < n, ContDiffAt ℝ k (fun x => f x i) 0) :=
      ev_forall.mpr fun i => ev_imp.mpr fun hi => (hf i hi).cd
    intro p hp
    filter_upwards [hc, (imem p).mp hp] with _ hc hp using
      cd_strand hp.1 (fun i _ hi => hc i (hi.trans_le hp.2))
  intro a ha ha' M hM bound p hp
  have dw : Threaded b k n (fun _ : E => w) :=
    fun s t e => JetAt.const (hw s t e)
  have dif (i : Hy ℕ) (hi : Ev (i < n)) :
      JetAt b k (|X| + a) (fun x => f (a • x) i - w i) 0 := by
    have g := hw i (i+1) (hi.mono fun h => ⟨Nat.le_succ i, h⟩)
    have g' : ‖w i‖ ≲[b] 1 := by simpa only [strand_succ _ le_rfl, strand_self, mul_one] using g
    exact shrink ((hf i hi).sub (JetAt.const g')) (hd i hi) ha'
  have ep := (imem p).mp hp
  have e := diff_aux (f := fun x => f (a • x)) hk hn
    (fun s t h => bound (s,t) ((imem _).mpr h)) dw dif ep
  refine small_rest (hw _ _ ep) hM e (by ugrow [ha, hM, hX]) ?_
  exact .of_forall (.of_forall fun _ => (add_sub_cancel _ _).symm)

lemma thread_minus (hk : b.PowClosed k) (hn : ↑n ≲[b] 1)
    (hg : Threaded b k n g)
    (hd : ∀ i : Hy ℕ, Ev (i < n) → JetAt b k X (fun x => d x i) 0) :
    JetAt b k X (fun x => thread 0 n (g x) (d x) - strand 0 n (g x)) 0 := by
  simp only [thread, add_sub_cancel_left]
  refine ico_sum hn (.of_forall ⟨Nat.zero_le _, le_rfl⟩) fun i hi hl hr => ?_
  exact (mend_mul hk (mend_mul hk (hg _ _ hr) (hd i hi)) (hg _ _ hl)).mono (by ugrow [])

lemma threaded (hk : b.PowClosed k) (hn : ↑n ≲[b] 1)
    (hg : Threaded b k n g)
    (hd : ∀ i : Hy ℕ, Ev (i < n) → JetAt b k 1 (fun x => d x i) 0) :
    JetAt b k 1 (fun x => thread 0 n (g x) (d x)) 0 := by
  have h := (hg.thread_minus hk hn hd).add hg.whole
  simpa only [sub_add_cancel] using h

/-- Accuracy of the linear expression. -/
lemma accuracy (hk : b.PowClosed k) (hn : ↑n ≲[b] 1)
    (hf : Threaded b k n f) (hg : Threaded b k n g)
    (h : ∀ i : Hy ℕ, Ev (i < n) → JetAt b k Y (fun x => f x i - g x i - d x i) 0)
    (hd : ∀ i : Hy ℕ, Ev (i < n) → JetAt b k X (fun x => d x i) 0)
    (hs : X * X ≲[b] Y) (hy : Y ≲[b] X) :
    JetAt b k Y (fun x => strand 0 n (f x) - thread 0 n (g x) (d x)) 0 := by
  have diffSlot (i : Hy ℕ) (hi : Ev (i < n)) :
      JetAt b k X (fun x => f x i - g x i) 0 := by
    simpa only [sub_add_cancel] using ((h i hi).mono hy).add (hd i hi)
  simp only [strand_sub_thread _ _ _ (Nat.zero_le _)]
  refine ico_sum hn (.of_forall ⟨Nat.zero_le _, le_rfl⟩) fun i hi hl hr => ?_
  have t := (mend_mul hk (h i hi) (hf _ _ hl)).mono (.mul_right .rfl .rfl)
  have u := (mend_mul hk (hd i hi) (diff hk hn hf hg diffSlot hl)).mono hs
  exact (mend_mul hk (hg _ _ hr) (t.add u)).mono (.mul_left .rfl .rfl)

end Threaded

/-! ## Joint derivatives in arrays -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma slice_pd {u : E × (ι → ℝ) → F} {p : E × (ι → ℝ)}
    (hu : DifferentiableAt ℝ u p) (i : ι) :
    pd i (fun y => u (p.1, y)) p.2 = fderiv ℝ u p (0, Pi.single i 1) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have he := HasFDerivAt.comp p.2
    (show HasFDerivAt u (fderiv ℝ u p) (p.1, p.2) from hu.hasFDerivAt) h
  exact congrArg (fun d : (ι → ℝ) →L[ℝ] F => d (Pi.single i 1)) he.fderiv

private lemma slice_pds {u : E × (ι → ℝ) → F} (l : List ι) (n : ℕ)
    (hu : ContDiffAt ℝ (n + l.length : ℕ) u 0) :
    ContDiffAt ℝ n (fun p : E × _ => pds l (fun y => u (p.1, y)) p.2) 0 ∧
      jnorm n (fun p : E × _ => pds l (fun y => u (p.1, y)) p.2) 0 ≤
        jnorm (n + l.length) u 0 := by
  induction l generalizing n with
  | nil => exact ⟨hu, le_rfl⟩
  | cons i l ih =>
    have e : n + (i::l).length = n + 1 + l.length := by simp; omega
    rw [e] at hu ⊢
    obtain ⟨hc, hd⟩ := ih _ hu
    let v (p : E × (ι → ℝ)) := pds l (fun y => u (p.1, y)) p.2
    have hv : ContDiffAt ℝ n (fderiv ℝ v) 0 := hc.fderiv_right (by simp)
    have w : (fun p : E × _ => pds (i::l) (fun y => u (p.1, y)) p.2) =ᶠ[𝓝 0]
        (fun p => fderiv ℝ v p (0, Pi.single i 1)) := by
      filter_upwards [hc.eventually (by simp)] with p h using slice_pd (u := v)
        (h.differentiableAt (by simp)) i
    refine ⟨(hv.clm_apply contDiffAt_const).congr_of_eventuallyEq w, ?_⟩
    rw [jnorm_congr w]
    refine (jnorm_clm_apply_const hv _).trans ?_
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      Pi.norm_single, norm_one, one_mul]
    exact jnorm_fderiv_le.trans hd

end

private lemma cd_restrict {u : E → F} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : G →L[ℝ] E) (hL : ‖L‖ ≤ 1) {n : ℕ} (hu : ContDiffAt ℝ n u 0) :
    ContDiffAt ℝ n (fun x => u (L x)) 0 ∧
      jnorm n (fun x => u (L x)) 0 ≤ jnorm n u 0 := by
  have h : ContDiffAt ℝ n u (L 0) := by rwa [map_zero]
  refine ⟨h.comp 0 L.contDiff.contDiffAt, (jnorm_comp_clm L h).trans ?_⟩
  rw [map_zero, max_eq_left hL, one_pow, one_mul]

/-- Like `JetAt` at zero but with moving domain. -/
structure ArrayJet {V : Hy Type}
    [∀ [UIdx], NormedAddCommGroup V] [∀ [UIdx], NormedSpace ℝ V]
    (b : Budget) (k : Hy ℕ) (X : Hy ℝ) (f : Family (V → F)) : Prop where
  cd : Ev (ContDiffAt ℝ k f 0)
  bound : jnorm k f 0 ≲[b] X

namespace ArrayJet

private lemma envelope {ι : Type} (W : ι → Type) [∀ i, NormedAddCommGroup (W i)]
    [∀ i, NormedSpace ℝ (W i)] :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
      (L : ∀ i, G →L[ℝ] W i) (R : ∀ i, W i →L[ℝ] G),
      ∀ i, ‖L i‖ ≤ 1 ∧ ‖R i‖ ≤ 1 ∧ ∀ x, L i (R i x) = x := by
  classical
  refine ⟨_, _, _, lp.evalCLM ℝ W ⊤, lp.singleContinuousLinearMap ℝ W ⊤, fun i => ⟨?_, ?_, ?_⟩⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact lp.norm_apply_le_norm (by simp) x i
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact (lp.norm_single (by simp) i x).le
  · exact lp.single_apply_self ⊤ i

variable {V : Hy Type} [∀ [UIdx], NormedAddCommGroup V] [∀ [UIdx], NormedSpace ℝ V]

/-- Test on fixed spaces only. Thus one can work with ordinary `JetAt`
even for a growing number of variables. -/
lemma by_restriction {f : Family (V → F)}
    (h : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
      (L : Family (G →L[ℝ] V)), Ev (‖L‖ ≤ 1) →
      JetAt b k X (fun x => f (L x)) 0) : ArrayJet b k X f := by
  obtain ⟨G, _, _, L, R, hl⟩ := envelope (@V)
  let L' : Family (G →L[ℝ] V) := fun [i : UIdx] => L i
  have j := h G L' (.of_forall (hl _).1)
  have eh : Ev (ContDiffAt ℝ k f 0 ∧ jnorm k f 0 ≤ jnorm k (fun x => f (L' x)) 0) := by
    filter_upwards [j.cd] with i hc
    have t := cd_restrict (R i) (hl i).2.1 hc
    rw [show (fun x => f (L' (R i x))) = f from
      funext fun x => congrArg f ((hl i).2.2 x)] at t
    exact t
  exact ⟨eh.left, (.trans (.of_le (.of_forall (jnorm_nonneg ..)) eh.right) j.bound)⟩

private lemma restrict_zero {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {m : ℕ} {u : A × B → F}
    (h : ContDiffAt ℝ m u 0) :
    ContDiffAt ℝ m (fun x => u (x,0)) 0 ∧
      jnorm m (fun x => u (x,0)) 0 ≤ jnorm m u 0 :=
  cd_restrict (ContinuousLinearMap.inl ℝ A B) (ContinuousLinearMap.norm_inl_le_one ..) h

private lemma cut {ι : Type} [Fintype ι] [DecidableEq ι] (f : E × (ι → ℝ) → F)
    {k : ℕ} (hc : ContDiffAt ℝ k f 0) (m : ℕ) (l : List ι) (hm : m+l.length ≤ k) :
    ContDiffAt ℝ m (fun x => pds l (fun y => f (x,y)) 0) 0 ∧
      jnorm m (fun x => pds l (fun y => f (x,y)) 0) 0 ≤ jnorm k f 0 := by
  have ⟨cd, j⟩ := slice_pds l m (hc.of_le (Nat.cast_le.mpr hm))
  have ⟨cd', j'⟩ := restrict_zero cd
  exact ⟨cd', j'.trans (j.trans (jnorm_mono hm))⟩

variable {ι : Hy Type} [∀ [UIdx], Fintype ι] [∀ [UIdx], DecidableEq ι]

lemma partials {f : Family (E × (ι → ℝ) → F)} (h : ArrayJet b k X f)
    (l : Family (List ι)) {m : Hy ℕ} (hm : Ev (m + l.length ≤ k)) :
    JetAt b m X (fun x => pds l (fun y => f (x,y)) 0) 0 := by
  apply JetAt.of_bound h.bound
  filter_upwards [h.cd, hm] with _ hc hm using cut f hc m l hm

end ArrayJet

/-! ## Shorter scalar products

Here we can afford a simple norm estimate with losses exponential in
the number of factors. This is for contraction of derivatives with
copies of the inverse Hessian.
-/

section
variable {K : Type} [NormedField K] [NormedAlgebra ℝ K]

private theorem int_mend_prod {ι : Type} (s : Finset ι) (n : ℕ)
    (f : ι → E → K) (x : E) (A : ℝ) (ha : 0 ≤ A)
    (hc : ∀ i, ContDiffAt ℝ n (f i) x)
    (hf : ∀ i, jnorm n (f i) x ≤ A) :
    ContDiffAt ℝ n (fun z => ∏ i ∈ s, f i z) x ∧
      jnorm n (fun z => ∏ i ∈ s, f i z) x ≤ (2 ^ n * A) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [jnorm_const] using (contDiffAt_const (c := (1:K)))
  | @insert i s h ih =>
    simp only [Finset.card_insert_of_notMem h, Finset.prod_insert h, pow_succ']
    refine ⟨(hc i).mul ih.1, (jnorm_mul (hc i) ih.1).trans ?_⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf i) (by positivity)) ih.2
      (jnorm_nonneg ..) (by positivity)

omit [NormedAlgebra ℝ K] in
private theorem int_mend_diff {ι : Type} (s : Finset ι)
    (f g : ι → K) (A B : ℝ) (ha : 1 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ i, ‖f i‖ ≤ A) (hg : ∀ i, ‖g i‖ ≤ A) (hd : ∀ i, ‖f i - g i‖ ≤ B) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (2*A) ^ s.card * B := by
  classical
  have a : 0 ≤ A := zero_le_one.trans ha
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert i s h ih =>
    rw [Finset.card_insert_of_notMem h, Finset.prod_insert h, Finset.prod_insert h,
      pow_succ']
    have hg' : ‖∏ j ∈ s, g j‖ ≤ A * (2*A) ^ s.card := by
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) ha)
      rw [norm_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
        (hg j).trans (by linarith only [a])
    rw [← sub_add_sub_cancel _ (f i * ∏ j ∈ s, g j), ← mul_sub, ← sub_mul]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) a)
      (mul_le_mul (hd i) hg' (norm_nonneg _) hb)).trans_eq (by ring)

variable {ι : Hy Type} [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι] {n : Hy ℕ}

lemma mend_prod (hk : b.PowClosed k) (hn : b.PowClosed n)
    {f : Family (ι → E → K)} {x : Hy E} (hf : ∀ i : Family ι, JetAt b k 1 (f i) x)
    (w : Family (Fin n → ι)) : JetAt b k 1 (fun z => ∏ i, f (w i) z) x := by
  have hc : Ev (∀ i, ContDiffAt ℝ k (f i) x) := ev_forall'.mpr fun i => (hf i).cd
  obtain ⟨i, hi⟩ := ev_exists'.mp (.of_forall (Finite.exists_max (fun i => jnorm k (f i) x)))
  have u : 2 ^ k * jnorm k (f i) x ≲[b] 1 := .mul_left hk.two_pow (hf i).bound
  refine JetAt.of_bound (hn u) ?_
  filter_upwards [hc, hi] with _ hc hi
  simpa using int_mend_prod Finset.univ k (f ∘ w) x _ (jnorm_nonneg ..)
    (fun _ => hc _) (fun _ => hi _)

omit [NormedAlgebra ℝ K] in
lemma mend_prod_diff (hn : b.PowClosed n) {f g : Family (ι → K)}
    (hf : ∀ i : Family ι, ‖f i‖ ≲[b] 1) (hg : ∀ i : Family ι, ‖g i‖ ≲[b] 1)
    (hd : ∀ i : Family ι, ‖f i - g i‖ ≲[b] X) (w : Family (Fin n → ι)) :
    ‖(∏ i, f (w i)) - ∏ i, g (w i)‖ ≲[b] X := by
  obtain ⟨i, hi⟩ := ev_exists'.mp (.of_forall (Finite.exists_max
    (fun i => max ‖f i‖ ‖g i‖)))
  obtain ⟨j, hj⟩ := ev_exists'.mp (.of_forall (Finite.exists_max (fun j => ‖f j - g j‖)))
  let A : Hy ℝ := max 1 (max ‖f i‖ ‖g i‖)
  have ha : A ≲[b] 1 := .max .rfl (.max (hf i) (hg i))
  refine .trans ?_ (.mul_left (hn (.mul_left (.const 2) ha)) (hd j))
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [hi, hj] with _ hi hj
  simpa using int_mend_diff Finset.univ (f ∘ w) (g ∘ w) A ‖f j - g j‖
    (le_max_left ..) (norm_nonneg _)
    (fun u => le_max_of_le_right (le_trans (le_max_left ..) (hi (w u))))
    (fun u => le_max_of_le_right (le_trans (le_max_right ..) (hi (w u))))
    (fun u => hj (w u))

end

/-! ## Wick contractions -/

open SP

lemma mend_csmul [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] (hk : b.PowClosed k)
    {f : Hy (E → ℂ)} {g : Hy (E → F)} {x : Hy E}
    (hf : JetAt b k X f x) (hg : JetAt b k Y g x) :
    JetAt b k (X * Y) (fun z => f z • g z) x :=
  JetAt.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) hf hg hk

private def wc (K : ℝ) (j : ℕ) : ℂ :=
  (Complex.I / (2*K)) ^ j / j.factorial

private theorem wc_bound (K : ℝ) (j : ℕ) : ‖wc K j‖ ≤ |K⁻¹ ^ j| := by
  rw [wc, norm_div, norm_pow, norm_div, norm_mul, Complex.norm_I, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, one_div, mul_inv, abs_pow, abs_inv]
  refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)).trans ?_
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (by positivity) (by norm_num)) _

private theorem wc_formula {ι : Type} (M : Matrix ι ι ℝ) (K : ℝ) (j : ℕ)
    (w : Fin j → ι × ι) :
    coeff M K w = wc K j * (↑(∏ i, M (w i).1 (w i).2) : ℂ) := by
  simp [coeff, wc, Finset.prod_mul_distrib, div_pow, div_mul_eq_mul_div]

section
variable {ι : Hy Type} [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι]
variable {j : Hy ℕ}

private theorem coeff_jet (hk : b.PowClosed k) (hj : b.PowClosed j)
    {M : Family (E → Matrix ι ι ℝ)} {x : Hy E}
    (hM : ∀ p q : Family ι, JetAt b k 1 (fun y => M y p q) x)
    (K : Hy ℝ) (w : Family (Fin j → ι × ι)) :
    JetAt b k (K⁻¹ ^ j) (fun y => coeff (M y) K w) x := by
  simp only [wc_formula]
  have a : ‖wc K j‖ ≲[b] K⁻¹ ^ j := .of_abs_le (.of_forall (by
    intro; rw [abs_norm]; exact wc_bound K j))
  have p := mend_prod (f := fun t y => M y t.1 t.2) hk hj (fun _ => hM _ _) w
  exact ((JetAt.const a).mul (p.map Complex.ofRealCLM) hk).mono (by ugrow [])

omit [∀ [UIdx], Nonempty ι] in
private theorem word_count (hj : b.PowClosed j) (hi : ↑(Fintype.card ι) ≲[b] 1) :
    ↑(Fintype.card (Fin j → ι × ι)) ≲[b] 1 := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Nat.cast_pow, Nat.cast_mul]
  exact hj (.mul_left hi hi)

variable [∀ [UIdx], DecidableEq ι]

/-- Wick term estimate in external variables given a joint jet bound. -/
theorem wick_jet [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (hk : b.PowClosed k) (hj : b.PowClosed j) (hi : ↑(Fintype.card ι) ≲[b] 1)
    {M : Family (E → Matrix ι ι ℝ)} (hM : ∀ p q : Family ι, JetAt b k 1 (fun y => M y p q) 0)
    {a : Family (E × (ι → ℝ) → F)} {n : Hy ℕ} (hn : Ev (k + 2*j ≤ n))
    (ha : ArrayJet b n X a) (K : Hy ℝ) :
    JetAt b k (K⁻¹ ^ j * X) (fun y => wick (M y) K j (fun z => a (y,z))) 0 := by
  unfold wick
  refine mend_sum (word_count hj hi) fun w _ =>
    mend_csmul hk (coeff_jet hk hj hM K w) (ha.partials (slots w) ?_)
  simpa only [length_slots] using hn

omit [∀ [UIdx], Nonempty ι] in
theorem ArrayJet.pds_val {a : Family ((ι → ℝ) → F)} (ha : ArrayJet b k X a)
    {l : Family (List ι)} (hl : Ev (l.length ≤ k)) : ‖pds l a 0‖ ≲[b] X := by
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) ha.bound
  filter_upwards [ha.cd, hl] with _ hc hl using norm_pds_le_jnorm hc hl

omit [∀ [UIdx], Nonempty ι] in
private theorem array_add_val {f g : Family ((ι → ℝ) → F)}
    (hf : ArrayJet b k X (fun y => f y - g y))
    (hg : ArrayJet b k 1 g) {l : Family (List ι)} (hl : Ev (l.length ≤ k)) :
    ‖pds l f 0 - pds l g 0‖ ≲[b] X := by
  refine .trans (.of_ev_eq ?_) (hf.pds_val hl)
  filter_upwards [hf.cd, hg.cd, hl] with _ hc hc' h
  have e := pds_fun_add (hc.of_le (Nat.cast_le.mpr h)) (hc'.of_le (Nat.cast_le.mpr h))
  simp only [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]

variable {M N : Family (Matrix ι ι ℝ)}

omit [∀ [UIdx], DecidableEq ι] in
private theorem coeff_val (hj : b.PowClosed j)
    (hM : ∀ p q : Family ι, ‖M p q‖ ≲[b] 1)
    (K : Hy ℝ) (w : Family (Fin j → ι × ι)) :
    ‖coeff M K w‖ ≲[b] K⁻¹ ^ j :=
  (coeff_jet (M := fun _ : ℝ => M) (x := 0) hj hj
    (fun _ _ => JetAt.const (hM _ _)) K w).val

omit [∀ [UIdx], DecidableEq ι] in
private theorem coeff_diff (hj : b.PowClosed j)
    (hM : ∀ p q : Family ι, ‖M p q‖ ≲[b] 1) (hN : ∀ p q : Family ι, ‖N p q‖ ≲[b] 1)
    (hd : ∀ p q : Family ι, ‖M p q - N p q‖ ≲[b] X)
    (K : Hy ℝ) (w : Family (Fin j → ι × ι)) :
    ‖coeff M K w - coeff N K w‖ ≲[b] K⁻¹ ^ j * X := by
  simp only [wc_formula, ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real]
  refine .mul (.of_abs_le (.of_forall (by intro; rw [abs_norm]; exact wc_bound K j))) ?_
  exact mend_prod_diff (f := fun (t : ι × ι) => M t.1 t.2) (g := fun (t : ι × ι) => N t.1 t.2) hj
    (fun _ => hM _ _) (fun _ => hN _ _) (fun _ => hd _ _) w

variable [NormedSpace ℂ F]

theorem wick_val (hj : b.PowClosed j) (hi : ↑(Fintype.card ι) ≲[b] 1)
    (hM : ∀ p q : Family ι, ‖M p q‖ ≲[b] 1)
    {f : Family ((ι → ℝ) → F)} (hf : ArrayJet b k X f)
    (hk : Ev (2*j ≤ k)) (K : Hy ℝ) :
    ‖wick M K j f‖ ≲[b] K⁻¹ ^ j * X := by
  unfold wick
  refine .norm_sum' fun w _ => (word_count hj hi).mul_left ?_
  simp only [norm_smul]
  exact .mul (coeff_val hj hM K w) (hf.pds_val (by simpa only [length_slots] using hk))

theorem wick_diff (hj : b.PowClosed j) (hi : ↑(Fintype.card ι) ≲[b] 1)
    (hM : ∀ p q : Family ι, ‖M p q‖ ≲[b] 1) (hN : ∀ p q : Family ι, ‖N p q‖ ≲[b] 1)
    (hd : ∀ p q : Family ι, ‖M p q - N p q‖ ≲[b] X)
    {f g : Family ((ι → ℝ) → F)}
    (hf : ArrayJet b k X (fun y => f y - g y))
    (hg : ArrayJet b k 1 g)
    (hk : Ev (2*j ≤ k)) (K : Hy ℝ) :
    ‖wick M K j f - wick N K j g‖ ≲[b] K⁻¹ ^ j * X := by
  simp only [wick, ← Finset.sum_sub_distrib]
  refine .norm_sum' fun w _ => (word_count hj hi).mul_left ?_
  have hl : Ev ((slots w).length ≤ k) := by simpa only [length_slots] using hk
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.add
    (.mul (coeff_val hj hM K w) (array_add_val hf hg hl))
    (.mul_right (coeff_diff hj hM hN hd K w) (hg.pds_val hl)))
  apply Ev.of_forall
  intro
  rw [← norm_smul, ← norm_smul]
  simpa only [smul_sub, sub_smul] using
    norm_sub_le_norm_sub_add_norm_sub _ (coeff M K w • pds (slots w) g 0) _

end

section
open SmoothBranching.Extensions
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [NormedSpace ℂ F]
variable (M : Matrix ι ι ℝ) (K : ℝ) (j : ℕ)

lemma wick_congr {f g : (ι → ℝ) → F} (h : f =ᶠ[𝓝 0] g) :
    wick M K j f = wick M K j g := by
  unfold wick
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h.pds_eq]

lemma wick_combine [IsScalarTower ℝ ℂ F] {α : Type} (s : Finset α)
    (f : α → (ι → ℝ) → F) (h : ∀ i ∈ s, ContDiffAt ℝ (2*j : ℕ) (f i) 0) (c : α → ℝ) :
    wick M K j (fun y => ∑ i ∈ s, c i • f i y) =
      ∑ i ∈ s, c i • wick M K j (f i) := by
  simp only [wick, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [pds_fun_sum, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pds_fun_const_smul, smul_comm]
  · intro i hi
    rw [length_slots]
    exact contDiffAt_const.smul (h i hi)

end

/-! ## Estimates on log Fresnel -/

section
variable {ι : Hy Type} [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι]

/-- Entrywise cost. -/
def Entries {ι : Hy Type} {K : Type} [Norm K]
    (b : Budget) (X : Hy ℝ) (A : Family (Matrix ι ι K)) : Prop :=
  ∀ p q : Family ι, ‖A p q‖ ≲[b] X

namespace Entries
variable {K : Type} [NormedField K] {A B : Family (Matrix ι ι K)}

omit [∀ [UIdx], Nonempty ι] in
lemma of_norm (h : ‖A‖ ≲[b] X) : Entries b X A := by
  intro p q
  exact .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall A.norm_entry_le_entrywise_sup_norm)) h

lemma norm (h : Entries b X A) : ‖A‖ ≲[b] X := by
  obtain ⟨z, hz⟩ := ev_exists'.mp (.of_forall
    (Finite.exists_max (fun z : ι × ι => ‖A z.1 z.2‖)))
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (hz.mono fun g =>
    (Matrix.norm_le_iff (norm_nonneg _)).mpr fun p q => g (p,q))) (h z.1 z.2)

omit [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι] in
lemma mono (h : Entries b X A) (g : X ≲[b] Y) : Entries b Y A :=
  fun p q => (h p q).trans g

omit [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι] in
lemma congr (h : Entries b X A) (e : Ev (B = A)) : Entries b X B :=
  fun p q => (.trans (.of_ev_eq (e.mono fun e => congrArg (fun M => ‖M p q‖) e)) (h p q))

omit [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι] in
lemma neg (h : Entries b X A) : Entries b X (-A) := by
  intro p q
  simpa only [Matrix.neg_apply, norm_neg] using h p q

omit [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι] in
lemma add (ha : Entries b X A) (hb : Entries b X B) : Entries b X (A + B) :=
  fun p q => (.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le (A p q) (B p q)))) ((ha p q).add (hb p q)))

lemma mul (hi : ↑(Fintype.card ι) ≲[b] 1)
    (ha : Entries b X A) (hb : Entries b Y B) : Entries b (X*Y) (A * B) := by
  intro p q
  simp only [Matrix.mul_apply]
  refine .norm_sum' fun i _ => hi.mul_left ?_
  simp only [norm_mul]
  exact (ha p i).mul (hb i q)

lemma trace (hi : ↑(Fintype.card ι) ≲[b] 1) (ha : Entries b X A) : ‖A.trace‖ ≲[b] X :=
  .norm_sum' fun i _ => hi.mul_left (ha i i)

lemma inv_diff [∀ [UIdx], DecidableEq ι] (hi : ↑(Fintype.card ι) ≲[b] 1)
    (hd : Ev (A.det ≠ 0)) (hd' : Ev (B.det ≠ 0))
    (ha : Entries b 1 A⁻¹) (hb : Entries b 1 B⁻¹)
    (hs : Entries b X (A - B)) : Entries b X (A⁻¹ - B⁻¹) := by
  refine (((ha.mul hi hs.neg).mul hi hb).mono (by ugrow [])).congr ?_
  filter_upwards [hd, hd'] with _ h h'
  rw [neg_sub]
  exact Matrix.inv_sub_inv (iff_of_true
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h')))

end Entries

variable [∀ [UIdx], DecidableEq ι]

lemma jet_inverse_at {K : Type} [NormedField K] [NormedAlgebra ℝ K]
    (hk : b.PowClosed k) (hi : ↑(Fintype.card ι) ≲[b] 1)
    {A : Family (E → Matrix ι ι K)} {x : Hy E}
    (ha : ∀ i j : Family ι, JetAt b k 1 (fun z => A z i j) x)
    (hd : Ev ((A x).det ≠ 0))
    (hu : Entries b 1 (A x)⁻¹)
    (i j : Family ι) : JetAt b k 1 (fun z => (A z)⁻¹ i j) x := by
  have a (p q : Family ι) : JetAt b k 1 (fun z => A (x+z) p q) 0 := by
    apply JetAt.comp_add_left (f := fun z => A z p q) x
    simpa only [add_zero] using ha p q
  have g := jet_inverse (A := fun z => A (x+z)) hk hi a
    (by simpa only [add_zero] using hd) (fun _ _ => by simpa only [add_zero] using hu _ _) i j
  have h : JetAt b k 1 (fun z => (A (x + (-x + z)))⁻¹ i j) x := by
    apply JetAt.comp_add_left (f := fun z => (A (x+z))⁻¹ i j) (-x)
    simpa only [neg_add_cancel] using g
  simpa using h

structure Safe (b : Budget) (H : Family (Matrix ι ι ℝ)) : Prop where
  card : ↑(Fintype.card ι) ≲[b] 1
  good : Ev (Good H)
  val : Entries b 1 H
  inv : Entries b 1 H⁻¹

namespace Safe

variable {H H' : Family (Matrix ι ι ℝ)} (g : Safe b H) {t : Hy ℝ}

include g in
omit [∀ [UIdx], Nonempty ι] in
lemma res_det (ht : Ev (t ≤ 1)) : Ev ((res H t).det ≠ 0) := by
  filter_upwards [ht, g.good] with _ h d using d.det_res_ne h

include g in
lemma res_inv (ht : Ev (t ≤ 1)) : Entries b 1 (res H t)⁻¹ := by
  apply Entries.of_norm
  refine .trans (.of_le (.of_forall (norm_nonneg _))
    ((g.good.and ht).mono fun h => h.1.norm_res_inv h.2)) ?_
  ugrow [g.card, g.inv.norm]

omit [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι] in
private lemma eye (i j : Family ι) : ‖(1 : Matrix ι ι ℂ) i j‖ ≲[b] 1 :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (by intro; rw [Matrix.one_apply]; split <;> simp))

omit [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι] in
lemma res_jet (hk : b.PowClosed k)
    {A : Family (E → Matrix ι ι ℝ)} {t : Hy (E → ℝ)} {x : Hy E}
    (ha : ∀ i j : Family ι, JetAt b k 1 (fun z => A z i j) x)
    (ht : JetAt b k 1 t x)
    (i j : Family ι) : JetAt b k 1 (fun z => res (A z) (t z) i j) x := by
  simp only [res, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have t' : JetAt b k 1 (fun z => (t z : ℂ)) x := ht.map Complex.ofRealCLM
  apply JetAt.add
  · exact (((JetAt.const (.const _)).sub t').mul (JetAt.const (eye i j)) hk).mono (by ugrow [])
  · have a' : JetAt b k 1 (fun z => (A z i j : ℂ)) x := (ha i j).map Complex.ofRealCLM
    exact (((JetAt.const (.const _)).mul t' hk).mul a' hk).mono (by ugrow [])

lemma slope_jet (hk : b.PowClosed k)
    {A : Family (E → Matrix ι ι ℝ)} {t : Hy (E → ℝ)} {x : Hy E}
    (g : Safe b (A x))
    (ha : ∀ i j : Family ι, JetAt b k 1 (fun z => A z i j) x)
    (ht : JetAt b k 1 t x) (le : Ev (t x ≤ 1)) :
    JetAt b k 1 (fun z => slope (A z) (t z)) x := by
  have b₁ := jet_inverse_at (A := fun z => res (A z) (t z)) hk g.card
    (res_jet hk ha ht) (g.res_det le) (g.res_inv le)
  have b₂ := res_jet hk ha (t := fun _ => 1) (JetAt.const (.const _))
  simp only [SP.slope, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
  refine mend_sum g.card fun i _ => mend_sum g.card fun j _ => ?_
  exact ((b₁ i j).mul ((b₂ j i).sub (JetAt.const (eye j i))) hk).mono (by ugrow [])

open MeasureTheory

lemma logFre_jet (hk : b.PowClosed k)
    {A : Family (E → Matrix ι ι ℝ)} (g : Safe b (A 0))
    (ha : ∀ i j : Family ι, JetAt b k 1 (fun z => A z i j) 0) :
    JetAt b k 1 (fun z => logFre (A z)) 0 := by
  have aux (t : Hy ℝ) (ht : Ev (t ∈ Set.Icc (0:ℝ) 1)) :
      JetAt b k 1 (fun z : E × ℝ => slope (A z.1) z.2) (0,t) := by
    have fst : JetAt b k 1 (fun z : E × ℝ => z.1) (0,t) :=
      JetAt.of_clm (L := ContinuousLinearMap.fst ℝ E ℝ) (.const _) (.const ‖(0:E)‖)
    have t' : ‖t‖ ≲[b] 1 :=
      .of_le (.of_forall (norm_nonneg _)) (ht.mono fun h => by
        simpa only [Real.norm_of_nonneg h.1] using h.2)
    apply slope_jet (A := fun z : E × ℝ => A z.1) hk g _ _ (ht.mono (·.2))
    · intro i j
      exact fst.comp_left (g := fun z => A z i j) (ha i j) hk
    · exact JetAt.of_clm (L := ContinuousLinearMap.snd ℝ E ℝ) (.const _) t'
  have v := JetAt.setIntegral_compact
    (f := fun z t => SP.slope (A z) t) (K := Set.Icc 0 1) (μ := volume)
    (.of_forall (fun [_] => isCompact_Icc)) aux
  simp only [logFre, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, div_eq_mul_inv]
  exact (v.neg.mul (JetAt.const (.const _)) hk).mono (.const _)

omit [∀ [UIdx], Nonempty ι] [∀ [UIdx], Fintype ι] in
private lemma res_diff (hd : Entries b X (H - H')) (ht : Ev (t ∈ Set.Icc (0:ℝ) 1)) :
    Entries b X (res H t - res H' t) := by
  intro i j
  simp only [res, add_sub_add_left_eq_sub, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real]
  refine .mul_left (.mul_left (.const _) ?_) (hd i j)
  exact .of_le (.of_forall (norm_nonneg _)) (ht.mono fun h => by
    simpa only [Real.norm_of_nonneg h.1] using h.2)

include g

omit [∀ [UIdx], Nonempty ι] in
private lemma body : Entries b 1 (res H 1 - 1) := by
  simp only [sub_eq_add_neg]
  refine Entries.add (fun i j => ?_) (Entries.neg (eye))
  exact (res_jet (E := ℝ) (x := 0) (A := fun _ => H) (k := 0) (.const 0)
    (fun p q => JetAt.const (g.val p q)) (t := fun _ => 1) (JetAt.const (.const _)) i j).val

lemma slope_diff (g' : Safe b H') (hd : Entries b X (H - H'))
    (ht : Ev (t ∈ Set.Icc (0:ℝ) 1)) :
    ‖SP.slope H t - SP.slope H' t‖ ≲[b] X := by
  have t' : Ev (t ≤ 1) := ht.mono (·.2)
  have hd' := Entries.inv_diff g.card (g.res_det t') (g'.res_det t')
    (g.res_inv t') (g'.res_inv t') (res_diff hd ht)
  have u := (hd'.mul g.card g.body).mono (.mul_right .rfl .rfl)
  have v := ((g'.res_inv t').mul g.card (res_diff hd (t := 1)
    (.of_forall ⟨zero_le_one, le_rfl⟩))).mono (.mul_left .rfl .rfl)
  simp only [SP.slope, ← Matrix.trace_sub]
  refine Entries.trace g.card ((u.add v).congr (.of_forall ?_))
  intro
  rw [sub_mul,
    show res H 1 - res H' 1 = (res H 1 - 1) - (res H' 1 - 1)
      from (sub_sub_sub_cancel_right ..).symm, mul_sub _ (res H 1 - 1), sub_add_sub_cancel]

lemma logFre_diff (g' : Safe b H') (hd : Entries b X (H - H')) :
    ‖logFre H - logFre H'‖ ≲[b] X := by
  have f : ‖∫ t in 0..(1:ℝ), SP.slope H t - SP.slope H' t‖ ≲[b] X := by
    refine .norm_intervalIntegral fun t ht => .mul_left (.const _) (g.slope_diff g' hd ?_)
    refine ht.mono fun h => ?_
    rw [Set.uIoc_of_le zero_le_one] at h
    exact ⟨h.1.le, h.2⟩
  refine .trans (.of_ev_eq ?_) (f.mul_right (.const ‖(2:ℂ)⁻¹‖))
  filter_upwards [g.good, g'.good] with _ h h'
  rw [intervalIntegral.integral_sub h.slope_int h'.slope_int, logFre, logFre,
    ← sub_div, ← neg_sub', div_eq_mul_inv, norm_mul, norm_neg]
  rfl

end Safe
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
