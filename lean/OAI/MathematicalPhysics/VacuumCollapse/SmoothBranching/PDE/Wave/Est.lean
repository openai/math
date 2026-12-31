module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Continue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Stress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local energy inequality from active-region first derivative control

Main result: `Setup.certificate`. Suppose we have a sufficiently regular
solution of a quasilinear wave equation, periodic in space. Consider a
possibly closed subslab. On this slab assume compactness of the state
(solution and its first derivatives) on a buffer of the nonlinear region;
off that region assume the equation is affine in the field. We produce a
periodic spacetime current satisfying a local energy inequality and
controlling pointwise the spatial derivatives of the state. Constants are
uniform even if we're approaching the open endpoint of the lifespan.

We do this in stages:

* A Gagliardo–Nirenberg inequality **with divergence error**: a pointwise
  frequency bounding all derivatives (up to some order) of a bounded
  field, with cost pointwise controlled by the energy plus the divergence
  of a spatial current.
* Spatial jets with derivative loss at a point; wave commutation.
* Construction of a periodic current with local energy inequality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Est

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set Gate
open scoped _root_.ContDiff Topology

open scoped FastInstances FastInstances.Normed

@[expose] public section

abbrev Word := List (Fin 3)

def words (k : ℕ) : Finset Word :=
  (Finset.range (k + 1)).biUnion fun n =>
    Finset.univ.image (List.ofFn (α := Fin 3) (n := n))

lemma mem_words {k : ℕ} {w : Word} : w ∈ words k ↔ w.length ≤ k := by
  simp only [words, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hn, _, rfl⟩
    rwa [List.length_ofFn]
  · exact fun h => ⟨_, h, w.get, List.ofFn_get _⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def D (w : Word) (u : V 4 → E) : V 4 → E := pds (w.map Fin.succ) u

lemma D_nil (u : V 4 → E) : D [] u = u := rfl
lemma D_cons (i : Fin 3) (w : Word) (u : V 4 → E) :
    D (i :: w) u = pd i.succ (D w u) := rfl
lemma D_append (v w : Word) (u : V 4 → E) :
    D (v ++ w) u = D v (D w u) := by rw [D, List.map_append, pds_append]; rfl

variable {u : V 4 → E} {x : V 4}

lemma cd_D {m n : ℕ∞ω} (hu : ContDiffAt ℝ n u x) (w : Word) (hle : m + w.length ≤ n) :
    ContDiffAt ℝ m (D w u) x := hu.pds _ (by rwa [List.length_map])

lemma D_pd (w : Word) (hu : ContDiffAt ℝ (w.length + 1) u x) (i : Fin 4) :
    D w (pd i u) x = pd i (D w u) x :=
  pds_pd_comm (by rwa [List.length_map]) i

lemma D_slice (w : Word) {t : ℝ} {z : V 3}
    (hu : ContDiffAt ℝ w.length u (tx t z)) :
    pds w (slice u t) z = D w u (tx t z) := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih =>
    rw [List.length_cons, Nat.cast_add_one] at hu
    have hc : Continuous (tx (n := 3) t) := continuous_const.tx continuous_id
    have he : pds w (slice u t) =ᶠ[𝓝 z] fun y => D w u (tx t y) :=
      (hc.continuousAt.eventually ((hu.of_le le_self_add).eventually (by simp))).mono
        fun _ h => ih h
    rw [pds_cons, he.pd_eq]
    exact pd_tx_right ((cd_D hu w (add_comm 1 _).le).differentiableAt one_ne_zero) i

end

lemma div_scale (a : ℝ) {F : V 4 → V 4} {x : V 4} (h : DifferentiableAt ℝ F x) :
    currentDiv (fun y => a • F y) x = a * currentDiv F x := by
  rw [currentDiv_smul (differentiableAt_const a) h]
  simp

lemma div_const (c x : V 4) : currentDiv (fun _ => c) x = 0 := by simp [currentDiv]

structure Flux (J : Set ℝ) (F : V 4 → V 4) : Prop where
  per : PerOn J F
  cd : ∀ x ∈ slab J, ContDiffAt ℝ 1 F x
  time (x) : F x 0 = 0

end

section GNProof

variable {J : Set ℝ} {F G : V 4 → V 4}

lemma Flux.zero : Flux J (fun _ => 0) := ⟨.const _, fun _ _ => contDiffAt_const, fun _ => rfl⟩

lemma Flux.add (h : Flux J F) (g : Flux J G) : Flux J (fun x => F x + G x) :=
  ⟨h.per.add g.per, fun _ hx => (h.cd _ hx).add (g.cd _ hx),
    fun x => by rw [Pi.add_apply, h.time, g.time, add_zero]⟩

lemma Flux.scale (a : ℝ) (h : Flux J F) : Flux J (fun x => a • F x) :=
  ⟨h.per.comp (a • ·), fun _ hx => contDiffAt_const.fun_smul (h.cd _ hx),
    fun x => by rw [Pi.smul_apply, h.time, smul_zero]⟩

lemma Flux.da (h : Flux J F) {x : V 4} (hx : x ∈ slab J) : DifferentiableAt ℝ F x :=
  (h.cd x hx).differentiableAt one_ne_zero

/-! ## Gagliardo–Nirenberg

We keep track of errors up to spatial divergences, so the whole
estimate is pointwise. First some bookkeeping for negligible quantities.

For a scalar field and its derivatives of orders 1 through k, we take as
total cost T a top derivative energy bound H plus all the GN quantities
B_j = |y| ^ (2k/j) for derivatives y of order j. In descending order these
quantities are shown negligible, meaning ≤ εT + C(ε)H + div F. Indeed for
y = ∂x of intermediate order j:

  B_j = ∂(x ψ(y)) - x ψ'(y) ∂y,    ψ(y) = y |y| ^ (2k/j - 2).

By homogeneity, the error term is bounded by a positive interpolation of T
and B_{j+1}, hence negligible. Since T itself must then be negligible,
we have T ≤ CH + div F. The result is generalized to vector fields;
T ^ (1/(2k)) is then the "frequency" in our jet estimates.
-/

namespace GN

structure Scene where
  J : Set ℝ
  H : V 4 → ℝ
  T : V 4 → ℝ
  pos : ∀ x ∈ slab J, 0 < T x

variable {s : Scene} {f g : V 4 → ℝ}

/-- Small relative to T, up to H and divergences. -/
def Small (s : Scene) (f : V 4 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F C, Flux s.J F ∧
    ∀ x ∈ slab s.J, f x ≤ ε * s.T x + C * s.H x + currentDiv F x

lemma Small.of_le (h : Small s f) (hle : ∀ x ∈ slab s.J, g x ≤ f x) : Small s g := by
  intro ε hε
  obtain ⟨F, C, hF, b⟩ := h ε hε
  exact ⟨F, C, hF, fun x hx => (hle x hx).trans (b x hx)⟩

lemma Small.base (C : ℝ) (h : ∀ x ∈ slab s.J, f x ≤ C * s.H x) : Small s f := by
  intro ε hε
  refine ⟨_, C, .zero, fun x hx => ?_⟩
  rw [div_const, add_zero]
  exact (h x hx).trans (le_add_of_nonneg_left (mul_pos hε (s.pos x hx)).le)

lemma Small.div (h : Flux s.J F) : Small s (currentDiv F) := by
  intro ε hε
  refine ⟨F, 0, h, fun x hx => ?_⟩
  rw [zero_mul, add_zero]
  exact le_add_of_nonneg_left (mul_pos hε (s.pos x hx)).le

lemma Small.add (hf : Small s f) (hg : Small s g) : Small s (fun x => f x + g x) := by
  intro ε hε
  obtain ⟨F, C, hF, b⟩ := hf _ (half_pos hε)
  obtain ⟨G, C', hG, b'⟩ := hg _ (half_pos hε)
  refine ⟨_, C + C', hF.add hG, fun x hx => ?_⟩
  rw [currentDiv_add (hF.da hx) (hG.da hx)]
  exact (add_le_add (b x hx) (b' x hx)).trans_eq (by ring)

lemma Small.sum {ι : Type} (a : Finset ι) {f : ι → V 4 → ℝ} (hf : ∀ i ∈ a, Small s (f i)) :
    Small s (fun x => ∑ i ∈ a, f i x) := by
  classical
  induction a using Finset.induction_on with
  | empty => exact .base 0 (by simp)
  | insert i a hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (hf i (by simp)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma Small.scale {a : ℝ} (ha : 0 < a) (hf : Small s f) : Small s (fun x => a * f x) := by
  intro ε hε
  obtain ⟨F, C, hF, b⟩ := hf _ (div_pos hε ha)
  refine ⟨_, a * C, hF.scale a, fun x hx => ?_⟩
  rw [div_scale a (hF.da hx)]
  refine (mul_le_mul_of_nonneg_left (b x hx) ha.le).trans_eq ?_
  rw [mul_add, mul_add, ← mul_assoc, mul_div_cancel₀ _ ha.ne', mul_assoc]

lemma Small.absorb (h : Small s s.T) :
    ∃ F C, Flux s.J F ∧ ∀ x ∈ slab s.J, s.T x ≤ C * s.H x + currentDiv F x := by
  obtain ⟨F, C, hF, b⟩ := h (1 / 2) (by norm_num)
  refine ⟨_, 2 * C, hF.scale 2, fun x hx => ?_⟩
  rw [div_scale _ (hF.da hx)]
  linarith only [b x hx]

open Real

lemma split {b t ε q : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hbt : b ≤ t)
    (hε : 0 < ε) (hq : 0 < q) :
    t ^ (1-q) * b ^ q ≤ ε * t + (ε ^ q⁻¹)⁻¹ * b := by
  have hd : 0 < ε ^ q⁻¹ := by positivity
  have ht' : 0 ≤ t ^ (1-q) := by positivity
  have h : t ^ (1-q) * t ^ q = t := by rw [← rpow_add ht, sub_add_cancel, rpow_one]
  rcases le_total b (ε ^ q⁻¹ * t) with hl | hl
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hb hl hq.le) ht').trans_eq ?_
    rw [mul_rpow hd.le ht.le, rpow_inv_rpow hε.le hq.ne', mul_left_comm, h]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hb hbt hq.le) ht').trans ?_
    rw [h]
    exact (le_inv_mul_iff₀ hd).mpr hl

lemma Small.mix {q : ℝ} (hq : 0 < q) (hf : Small s f)
    (h : ∀ x ∈ slab s.J, f x ∈ Icc 0 (s.T x)) :
    Small s (fun x => s.T x ^ (1-q) * f x ^ q) := by
  intro ε hε
  have ha : 0 < ((ε/2) ^ q⁻¹)⁻¹ := by positivity
  obtain ⟨F, C, hF, b⟩ := hf.scale ha _ (half_pos hε)
  refine ⟨F, C, hF, fun x hx => ?_⟩
  obtain ⟨hn, hl⟩ := h x hx
  refine (split (s.pos x hx) hn hl (half_pos hε) hq).trans ?_
  exact (add_le_add le_rfl (b x hx)).trans_eq (by ring)

/-! A signed power for the integration by parts. -/

def ψ (p y : ℝ) := y * |y| ^ p

lemma ψ_pos {p y : ℝ} (hy : 0 < y) :
    HasDerivAt (ψ p) ((p+1) * |y| ^ p) y := by
  have h := Real.hasDerivAt_rpow_const (p := p+1) (.inl hy.ne')
  rw [add_sub_cancel_right] at h
  rw [abs_of_pos hy]
  refine h.congr_of_eventuallyEq ?_
  exact (eventually_gt_nhds hy).mono fun x hx => by
    change _ = x ^ (p+1)
    rw [ψ, abs_of_pos hx, rpow_add hx, rpow_one, mul_comm]

lemma power_cont {p : ℝ} (hp : 0 < p) : Continuous (fun y : ℝ => |y| ^ p) :=
  continuous_id.abs.rpow_const fun _ => .inr hp.le

lemma ψ_deriv {p : ℝ} (hp : 0 < p) (y : ℝ) :
    HasDerivAt (ψ p) ((p+1) * |y| ^ p) y := by
  rcases lt_trichotomy 0 y with hy | rfl | hy
  · exact ψ_pos hy
  · have h : (p+1) * |(0:ℝ)| ^ p = |(0:ℝ)| ^ p := by simp [hp.ne']
    rw [h, hasDerivAt_iff_tendsto_slope]
    refine ((power_cont hp).continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    simp [slope_def_field, ψ, mul_div_cancel_left₀ _ hy]
  · have h := ((ψ_pos (p := p) (neg_pos.mpr hy)).comp y (hasDerivAt_id' y).neg).neg
    rw [abs_neg, mul_neg_one, neg_neg] at h
    refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    change ψ p t = -ψ p (-t)
    simp [ψ]

lemma ψ_cd {p : ℝ} (hp : 0 < p) : ContDiff ℝ 1 (ψ p) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun y => (ψ_deriv hp y).differentiableAt, ?_⟩
  rw [funext fun y => (ψ_deriv hp y).deriv]
  exact continuous_const.mul (power_cont hp)

lemma Small.pd (i : Fin 3) (hf : PerOn s.J f)
    (hc : ∀ x ∈ slab s.J, ContDiffAt ℝ 1 f x) : Small s (pd i.succ f) := by
  let e : V 4 := Pi.single i.succ 1
  have he : e 0 = 0 := Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero i)) _
  have h : Flux s.J (fun x => f x • e) :=
    ⟨hf.comp (· • e), fun x hx => (hc x hx).fun_smul contDiffAt_const,
     fun x => by rw [Pi.smul_apply, he, smul_zero]⟩
  refine (Small.div (s:=s) h).of_le fun x hx => ?_
  rw [currentDiv_smul ((hc x hx).differentiableAt one_ne_zero) (differentiableAt_const e),
    div_const, mul_zero, add_zero]
  exact le_rfl

lemma step_identity {p : ℝ} (hp : 0 < p) (i : Fin 4) (x : V 4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (eq : pd i f x = g x) :
    pd i (fun t => f t * ψ p (g t)) x =
      |g x| ^ (2+p) + f x * (pd i g x * ((p+1) * |g x| ^ p)) := by
  have h := (ψ_deriv hp (g x)).hasFDerivAt
  have d : DifferentiableAt ℝ (fun y => ψ p (g y)) x := h.differentiableAt.comp x hg
  rw [pd_fun_mul hf d, pd_fun_comp h.differentiableAt hg,
    h.fderiv, eq]
  congr 1
  rw [ψ, rpow_add_of_nonneg (abs_nonneg _) (by norm_num) hp.le, rpow_two, sq_abs, sq, mul_assoc]

/-- Exponent describing the frequency growth of a derivative relative to total cost. -/
def q (k j : ℕ) : ℝ := j / (2*k)

lemma q_pos {k j : ℕ} (hk : 0 < k) (hj : 0 < j) : 0 < q k j := by
  unfold q
  positivity

lemma q_top {k : ℕ} (hk : 0 < k) : (q k k)⁻¹ = 2 := by
  unfold q
  field_simp

lemma exponent_step {k j : ℕ} (hj : j+1 < k) :
    ∃ p : ℝ, 0 < p ∧ 2 + p = (q k (j+1))⁻¹ ∧
      q k j + q k (j+1) * p = 1 - q k (j+1+1) := by
  have hk : 0 < k := Nat.zero_lt_of_lt hj
  have hn : 0 < q k (j+1) := q_pos hk (Nat.succ_pos _)
  refine ⟨_, sub_pos.mpr ?_, add_sub_cancel _ _, ?_⟩
  · rw [q, inv_div, lt_div_iff₀ (by positivity)]
    gcongr
  · rw [mul_sub, mul_inv_cancel₀ hn.ne']
    simp only [q, Nat.cast_add_one]
    ring

lemma error_bound {p C t a b c X Y Z : ℝ} (hp : 0 < p) (ht : 0 < t) (hC : 0 < C)
    (he : a + b * p = 1 - c)
    (hx : |X| ≤ C * t ^ a) (hy : |Y| ≤ t ^ b) :
    -(X * (Z * ((p+1) * |Y| ^ p))) ≤ ((p+1)*C) * (t ^ (1-c) * |Z|) := by
  have h : 0 < p+1 := by positivity
  calc
    _ ≤ |X * (Z * ((p+1) * |Y| ^ p))| := neg_le_abs _
    _ = (p+1) * (|X| * |Y| ^ p) * |Z| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos h,
          abs_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
        ring
    _ ≤ (p+1) * ((C * t ^ a) * (t ^ b) ^ p) * |Z| := by gcongr
    _ = _ := by rw [← he, rpow_add ht, rpow_mul ht.le]; ring

/-! Descent in derivative order for a scalar field. -/

def cost (k : ℕ) (u : Word → V 4 → ℝ) (w : Word) (x : V 4) :=
  |u w x| ^ (q k w.length)⁻¹

structure Field (J : Set ℝ) (H : V 4 → ℝ) (k : ℕ) (C : ℝ)
    (u : Word → V 4 → ℝ) : Prop where
  order : 0 < k
  one_le : 1 ≤ C
  per (w : Word) (hw : w.length < k) : PerOn J (u w)
  cd (w : Word) (hw : w.length < k) : ∀ x ∈ slab J, ContDiffAt ℝ 1 (u w) x
  step (i) (w : Word) (hw : w.length < k) :
    ∀ x ∈ slab J, pd i.succ (u w) x = u (i :: w) x
  base : ∀ x ∈ slab J, |u [] x| ≤ C
  top (w : Word) (hw : w.length = k) : ∀ x ∈ slab J, (u w x)^2 ≤ C * H x

structure Study (s : Scene) (k : ℕ) (C : ℝ) (u : Word → V 4 → ℝ) : Prop
    extends Field s.J s.H k C u where
  high (w : Word) (hw : w.length ≤ k) : ∀ x ∈ slab s.J, cost k u w x ≤ s.T x

variable {k : ℕ} {C : ℝ} {u : Word → V 4 → ℝ}

lemma cost_nonneg (w : Word) (x : V 4) : 0 ≤ cost k u w x :=
  rpow_nonneg (abs_nonneg _) _

namespace Study
variable (h : Study s k C u)
include h

lemma pos : 0 < C := zero_lt_one.trans_le h.one_le

lemma cost_pow {w : Word} (hw : 0 < w.length) (x : V 4) :
    cost k u w x ^ q k w.length = |u w x| :=
  rpow_inv_rpow (abs_nonneg _) (q_pos h.order hw).ne'

lemma bound {w : Word} (hw : 0 < w.length) (hl : w.length ≤ k)
    {x : V 4} (hx : x ∈ slab s.J) :
    |u w x| ≤ s.T x ^ q k w.length := by
  rw [← h.cost_pow hw]
  exact rpow_le_rpow (cost_nonneg ..) (h.high w hl x hx) (q_pos h.order hw).le

lemma all_bound (w : Word) (hl : w.length ≤ k) {x : V 4} (hx : x ∈ slab s.J) :
    |u w x| ≤ C * s.T x ^ q k w.length := by
  rcases w with _ | ⟨i, w⟩
  · simpa [q] using h.base x hx
  exact (h.bound (w := i::w) (Nat.succ_pos _) hl hx).trans <|
    le_mul_of_one_le_left (rpow_nonneg (s.pos x hx).le _) h.one_le

lemma descend (i : Fin 3) (w : Word) (hl : w.length + 1 < k)
    (ih : Small s (cost k u (i::i::w))) :
    Small s (cost k u (i::w)) := by
  obtain ⟨p, hp, hep, he⟩ := exponent_step hl
  have hw : w.length < k := lt_trans (Nat.lt_succ_self _) hl
  let v : Word := i::w
  have hd : Small s (pd i.succ (fun x => u w x * ψ p (u v x))) := by
    exact .pd i ((h.per w hw).mul ((h.per v hl).comp (ψ p))) fun x hx =>
      (h.cd w hw x hx).mul ((ψ_cd hp).comp_contDiffAt x (h.cd v hl x hx))
  have hz : 0 < (i::v).length := Nat.succ_pos _
  have mix := ih.mix (q_pos h.order hz)
    (fun x hx => ⟨cost_nonneg .., h.high (i::v) hl x hx⟩)
  refine (hd.add (mix.scale (mul_pos (add_pos hp zero_lt_one) h.pos))).of_le fun x hx => ?_
  rw [step_identity hp _ _ ((h.cd w hw x hx).differentiableAt one_ne_zero)
      ((h.cd v hl x hx).differentiableAt one_ne_zero) (h.step i w hw x hx),
    hep, h.step i v hl x hx, h.cost_pow hz, add_assoc]
  refine le_add_of_nonneg_right (neg_le_iff_add_nonneg'.mp ?_)
  exact error_bound hp (s.pos x hx) h.pos he (h.all_bound w hw.le hx)
    (h.bound (w := v) (Nat.succ_pos _) hl.le hx)

lemma small (hs : ∀ x ∈ slab s.J, 1 ≤ s.H x) (w : Word) (hl : w.length ≤ k) :
    Small s (cost k u w) := by
  generalize he : w.length = m at hl
  induction hl using Nat.decreasingInduction generalizing w with
  | self =>
    refine .base C fun x hx => ?_
    rw [cost, he, q_top h.order, rpow_two, sq_abs]
    exact h.top w he x hx
  | of_succ m hm ih =>
    subst m
    cases w with
    | nil =>
      refine .base 1 fun x hx => ?_
      simpa [cost, q] using hs x hx
    | cons i w =>
      exact h.descend i w hm (ih (i::i::w) rfl)

end Study

lemma scalar {ι : Type} [Fintype ι] {H : V 4 → ℝ}
    {u : ι → Word → V 4 → ℝ}
    (hk : 0 < k) (hH : ∀ x ∈ slab J, 1 ≤ H x)
    (hu : ∀ i, Field J H k C (u i)) :
    ∃ (F : V 4 → V 4) (R : ℝ) (P : V 4 → ℝ), Flux J F ∧ ∀ x ∈ slab J, 1 ≤ P x ∧
      H x ≤ P x ^ (2*k) ∧ P x ^ (2*k) ≤ R * H x + currentDiv F x ∧
      ∀ w : Word, w.length ≤ k → ∀ i, |u i w x| ≤ C * P x ^ w.length := by
  let S (i : ι) (x : V 4) := ∑ w ∈ words k, cost k (u i) w x
  have sn (i x) : 0 ≤ S i x := Finset.sum_nonneg fun _ _ => cost_nonneg ..
  let T (x : V 4) := H x + ∑ i, S i x
  have ht (x) : H x ≤ T x :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sn _ _)
  have ht' x hx := (hH x hx).trans (ht x)
  let s : Scene := ⟨J, H, T, fun x hx => zero_lt_one.trans_le (ht' x hx)⟩
  have st (i : ι) : Study s k C (u i) := by
    refine ⟨hu i, fun w hw x hx => ?_⟩
    have h : cost k (u i) w x ≤ S i x :=
      Finset.single_le_sum (f := fun w => cost k (u i) w x)
        (fun _ _ => cost_nonneg ..) (mem_words.mpr hw)
    exact h.trans <| le_add_of_nonneg_of_le (zero_le_one.trans (hH x hx)) <|
      Finset.single_le_sum (f := fun j => S j x) (fun _ _ => sn _ _) (Finset.mem_univ i)
  have h : Small s T :=
    Small.add (f := H) (.base 1 fun x _ => (one_mul _).ge)
      (.sum _ fun i _ => .sum _ fun w hw => (st i).small hH w (mem_words.mp hw))
  obtain ⟨F, R, hF, b⟩ := h.absorb
  refine ⟨F, R, fun x => T x ^ (2 * (k:ℝ))⁻¹, hF, fun x hx => ?_⟩
  have hn : 0 ≤ T x := (s.pos x hx).le
  rw [← rpow_mul_natCast hn, Nat.cast_mul, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity), rpow_one]
  refine ⟨one_le_rpow (ht' x hx) (by positivity), ht x, b x hx, fun w hw i => ?_⟩
  rw [← rpow_mul_natCast hn, inv_mul_eq_div]
  exact (st i).all_bound w hw hx

end GN

/-- A frequency for all derivatives up to `k` of a bounded field; the cost
`P^(2*k)` is controlled by `H` up to divergence of a periodic spatial flux.
Only a top-order energy density has to be paid in the hypothesis. -/
theorem frequency {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k)
    {u : V 4 → E} (hu : ∀ x ∈ slab J, ContDiffAt ℝ k u x)
    (hp : ∀ w, PerOn J (D w u))
    {H : V 4 → ℝ} (hH : ∀ x ∈ slab J, 1 ≤ H x)
    {A B : ℝ} (hb : ∀ x ∈ slab J, ‖u x‖ ≤ A)
    (ht : ∀ w : Word, w.length = k → ∀ x ∈ slab J, ‖D w u x‖ ^ 2 ≤ B * H x) :
    ∃ (F : V 4 → V 4) (R C : ℝ) (P : V 4 → ℝ), Flux J F ∧ ∀ x ∈ slab J, 1 ≤ P x ∧
      H x ≤ P x ^ (2*k) ∧ P x ^ (2*k) ≤ R * H x + currentDiv F x ∧
      ∀ w : Word, w.length ≤ k → ‖D w u x‖ ≤ C * P x ^ w.length := by
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := .ofFinrankEq (by simp [n])
  let L := e.toContinuousLinearMap
  let l (i) : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp L
  let C := max (max 1 (‖L‖ * A)) (‖L‖^2 * B)
  have hc : 1 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have cd (w : Word) (hw : w.length < k) {x : V 4} (hx : x ∈ slab J) :
      ContDiffAt ℝ 1 (D w u) x :=
    cd_D (hu x hx) _ (by rw [add_comm, ← Nat.cast_add_one]; exact_mod_cast hw)
  have h (i : Fin n) : GN.Field J H k C (fun w x => l i (D w u x)) := by
    have hl (v) : |l i v| ≤ ‖L‖ * ‖v‖ := (norm_le_pi_norm (L v) i).trans (L.le_opNorm _)
    refine ⟨hk, hc, fun w _ => (hp w).comp _, fun w hw x hx =>
      (l i).contDiff.comp_contDiffAt x (cd w hw hx), fun _ w hw x hx =>
      pd_clm_comp _ ((cd w hw hx).differentiableAt one_ne_zero), fun x hx => ?_, fun w hw x hx => ?_⟩
    · rw [D_nil]
      exact (hl _).trans ((mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)).trans
        ((le_max_right ..).trans (le_max_left ..)))
    · refine (sq_le_sq.mpr ((hl _).trans (le_abs_self _))).trans ?_
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left (ht w hw x hx) (sq_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans (hH x hx))
  obtain ⟨F, R, P, hF, hf⟩ := GN.scalar hk hH h
  let L' := e.symm.toContinuousLinearMap
  refine ⟨F, R, ‖L'‖ * C, P, hF, fun x hx => ?_⟩
  obtain ⟨hp', lo, hi, b⟩ := hf x hx
  refine ⟨hp', lo, hi, fun w hw => ?_⟩
  rw [mul_assoc]
  have hh : 0 ≤ C * P x ^ w.length :=
    mul_nonneg (zero_le_one.trans hc) (pow_nonneg (zero_le_one.trans hp') _)
  rw [← e.symm_apply_apply (D w u x)]
  exact (L'.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hh).mpr (b w hw)) (norm_nonneg _))

end GNProof

/-! ## Spatial jets -/

open Ultra

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section

structure Frame where
  x : Hy (V 4)
  S : Hy ℝ
  one_le : Ev (1 ≤ S)

lemma Frame.pos (a : Frame) : Ev (0 < a.S) := a.one_le.mono fun h => zero_lt_one.trans_le h

/-- Control of a spatial jet at a point, losing a frequency factor per derivative. -/
structure SJ (a : Frame) (k : ℕ) (A : Hy ℝ) (f : Hy (V 4 → E)) : Prop where
  cd : Ev (ContDiffAt ℝ k f a.x)
  bound (w : Word) (hw : w.length ≤ k) : ‖D w f a.x‖ ≲ A * a.S ^ w.length

end

namespace SJ

def move (x : V 4) (s : ℝ) (z : V 3) := x + s • tx 0 z

lemma move_zero (x : V 4) (s : ℝ) : move x s 0 = x := by simp [move, tx_zero_zero]

lemma move_cd (x : V 4) (s : ℝ) (z : V 3) {n : ℕ∞ω} :
    ContDiffAt ℝ n (move x s) z :=
  contDiffAt_const.add (contDiffAt_const.fun_smul (contDiffAt_const.tx contDiffAt_id))

lemma step_move {x : V 4} {s : ℝ} {z : V 3} {f : V 4 → E}
    (hf : DifferentiableAt ℝ f (move x s z)) (i : Fin 3) :
    pd i (fun y => f (move x s y)) z = s • pd i.succ f (move x s z) := by
  have h : pd i (move x s) z = s • (Pi.single i.succ 1 : V 4) := by
    unfold move
    rw [pd_const_add, pd_fun_const_smul, pd_tx_right']
  rw [pd_fun_comp hf ((move_cd x s z).differentiableAt one_ne_zero), h, map_smul]
  rfl

lemma pds_move (x : V 4) (s : ℝ) {z : V 3} {f : V 4 → E}
    (w : Word) (hf : ContDiffAt ℝ w.length f (move x s z)) :
    pds w (fun y => f (move x s y)) z = s ^ w.length • D w f (move x s z) := by
  induction w generalizing z with
  | nil => simp [D_nil]
  | cons i w ih =>
    rw [List.length_cons, Nat.cast_add_one] at hf
    have he : pds w (fun y => f (move x s y)) =ᶠ[𝓝 z]
        fun y => s ^ w.length • D w f (move x s y) :=
      ((move_cd (n:=1) x s z).continuousAt.eventually
        ((hf.of_le le_self_add).eventually (by simp))).mono fun _ h => ih h
    rw [pds_cons, he.pd_eq, pd_fun_const_smul,
      step_move ((cd_D hf w (add_comm 1 _).le).differentiableAt one_ne_zero),
      smul_smul, List.length_cons, pow_succ, D_cons]

def sample (a : Frame) (f : Hy (V 4 → E)) : Hy (V 3 → E) :=
  fun z => f (move a.x a.S⁻¹ z)

variable {a : Frame} {k j : ℕ} {A B : Hy ℝ} {f g : Hy (V 4 → E)}

lemma scaled (w : Word) (hc : Ev (ContDiffAt ℝ w.length f a.x)) :
    ‖D w f a.x‖ ≲ A * a.S ^ w.length ↔
      ‖pds w (sample a f) 0‖ ≲[Budget.base] A := by
  rw [Budget.bound_base]
  have he : Ev (‖pds w (sample a f) 0‖ = ‖D w f a.x‖ * (a.S ^ w.length)⁻¹) := by
    filter_upwards [hc, a.pos] with i hi hp
    unfold sample
    rw [pds_move _ _ w (by rwa [move_zero]), move_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos (pow_pos (inv_pos.mpr hp) _), inv_pow, mul_comm]
  constructor
  · intro h
    refine (Bound.of_ev_eq he).trans ((h.mul .rfl).trans (.of_ev_eq ?_))
    exact a.pos.mono fun hp => mul_inv_cancel_right₀ (pow_pos hp _).ne' _
  · intro h
    refine Bound.trans (.of_ev_eq ?_) (h.mul .rfl)
    filter_upwards [he, a.pos] with i hi hp
    rw [hi, inv_mul_cancel_right₀ (pow_pos hp _).ne']

lemma of_jet (hc : Ev (ContDiffAt ℝ k f a.x))
    (h : JetAt Budget.base k A (sample a f) 0) : SJ a k A f := by
  refine ⟨hc, fun w hw => (scaled w (hc.mono fun h => h.of_le (by exact_mod_cast hw))).mpr ?_⟩
  have hw' : Ev (0 + w.length ≤ k) := .of_forall (by simp [hw])
  exact (JetAt.pds (k:=0) w (h.of_le hw')).val

lemma jet (h : SJ a k A f) : JetAt Budget.base k A (sample a f) 0 := by
  refine .of_pds ?_ (fun w hw => ?_) (.const _)
  · filter_upwards [h.cd] with i hi
    exact (show ContDiffAt ℝ k f (move a.x a.S⁻¹ 0) by rwa [move_zero]).comp _ (move_cd ..)
  · obtain ⟨v, hv, he⟩ : ∃ v ∈ words k, Ev (w = v) :=
      (Ultrafilter.eventually_exists_mem_iff (f := ultra) (words k).finite_toSet).mp
        (hw.mono fun hi => ⟨w, mem_words.mpr hi, rfl⟩)
    have hl := mem_words.mp hv
    refine Budget.Bound.trans (.of_ev_eq ?_)
      ((scaled v (h.cd.mono fun h => h.of_le (by exact_mod_cast hl))).mp (h.bound v hl))
    filter_upwards [he] with i hi
    rw [hi]

lemma val (h : SJ a k A f) : ‖f a.x‖ ≲ A := by
  simpa only [D_nil, List.length_nil, pow_zero, mul_one] using h.bound [] (by simp)

lemma mono (h : SJ a k A f) (hle : A ≲ B) : SJ a k B f :=
  ⟨h.cd, fun w hw => (h.bound w hw).trans (hle.mul .rfl)⟩

lemma of_le (h : SJ a k A f) (hle : j ≤ k) : SJ a j A f :=
  ⟨h.cd.mono (fun h => h.of_le (by exact_mod_cast hle)), fun w hw => h.bound w (hw.trans hle)⟩

lemma congr (h : SJ a k A f) (he : Ev (g =ᶠ[𝓝 a.x] f)) : SJ a k A g := by
  constructor
  · filter_upwards [h.cd, he] with i hi hei using hi.congr_of_eventuallyEq hei
  · exact fun w hw => Bound.trans (.of_ev_eq (he.mono fun hi => congrArg norm hi.pds_eq))
      (h.bound w hw)

lemma diff (h : SJ a k A f) (w : Word) (hle : j + w.length ≤ k) :
    SJ a j (A * a.S ^ w.length) (D w f) where
  cd := h.cd.mono fun hi => cd_D hi w (by exact_mod_cast hle)
  bound v hv := by
    have hh := h.bound (v ++ w) (by simpa using (Nat.add_le_add_right hv _).trans hle)
    simp only [D_append, List.length_append, pow_add] at hh
    exact hh.trans (.of_ev_eq (.of_forall (by intro; rw [mul_comm (a.S ^ v.length), mul_assoc])))

lemma space (h : SJ a k A f) (i : Fin 3) (hle : j + 1 ≤ k) :
    SJ a j (A * a.S) (pd i.succ f) := by
  simpa only [D_cons, D_nil, List.length_cons, List.length_nil, zero_add, pow_one] using h.diff [i] hle

lemma zero : SJ a k A (fun _ => (0:E)) := of_jet (.of_forall contDiffAt_const) JetAt.zero

lemma add (h : SJ a k A f) (g' : SJ a k A g) : SJ a k A (fun x => f x + g x) :=
  of_jet ((h.cd.and g'.cd).mono fun hi => hi.1.add hi.2) (h.jet.add g'.jet)

lemma sub (h : SJ a k A f) (g' : SJ a k A g) : SJ a k A (fun x => f x - g x) :=
  of_jet ((h.cd.and g'.cd).mono fun hi => hi.1.sub hi.2) (h.jet.sub g'.jet)

lemma prodMk {g : Hy (V 4 → F)} (h : SJ a k A f) (g' : SJ a k A g) :
    SJ a k A (fun x => (f x, g x)) :=
  of_jet ((h.cd.and g'.cd).mono fun hi => hi.1.prodMk hi.2) (h.jet.prodMk g'.jet)

lemma map (h : SJ a k A f) (L : E →L[ℝ] F) : SJ a k A (fun x => L (f x)) :=
  of_jet (h.cd.mono fun hi => L.contDiff.comp_contDiffAt _ hi) (h.jet.map L)

lemma fst {f : Hy (V 4 → E × F)} (h : SJ a k A f) : SJ a k A (fun x => (f x).1) :=
  h.map (.fst ..)

lemma snd {f : Hy (V 4 → E × F)} (h : SJ a k A f) : SJ a k A (fun x => (f x).2) :=
  h.map (.snd ..)

lemma eval {ι : Type} [Fintype ι] {f : Hy (V 4 → ι → E)} (h : SJ a k A f) (i : ι) :
    SJ a k A (fun x => f x i) :=
  h.map (.proj i)

lemma smul {g : Hy (V 4 → ℝ)} (hg : SJ a k 1 g) (h : SJ a k A f) :
    SJ a k A (fun x => g x • f x) :=
  of_jet ((hg.cd.and h.cd).mono fun hi => hi.1.fun_smul hi.2)
    ((hg.jet.smul h.jet (.const _)).mono (.of_ev_eq (.of_forall (one_mul _))))

lemma scale (h : SJ a k A f) {b : Hy ℝ} (hle : b*A ≲ B) :
    SJ a k B (fun x => b • f x) :=
  of_jet (h.cd.mono fun hi => contDiffAt_const.fun_smul hi)
    ((h.jet.const_smul .rfl).mono (Budget.of_bound _ hle))

lemma post (h : SJ a k 1 f) {z : E} (hz : Near (𝓝 z) (f a.x))
    {g : E → F} (hg : ContDiffAt ℝ k g z) : SJ a k 1 (fun x => g (f x)) := by
  have j := JetAt.of_near (b:=Budget.base) hg hz
  refine of_jet ((h.cd.and j.cd).mono fun hi => hi.2.comp _ hi.1)
    (h.jet.comp_left (j.congr_point ?_) (.const _))
  exact .of_forall (by intro; unfold sample; rw [move_zero])

lemma sum {ι : Type} {f : Hy (ι → V 4 → E)} {s : Finset ι}
    (h : ∀ i ∈ s, SJ a k A (f i)) :
    SJ a k A (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end SJ

omit [NormedSpace ℝ E] in
lemma near_bound {x : Hy E} {z : E} (h : Near (𝓝 z) x) : ‖x‖ ≲ 1 :=
  bound_one_iff.mpr ⟨‖z‖+1, (h.norm.ev_lt (.const _) (lt_add_one _)).mono fun hi =>
    (abs_of_nonneg (norm_nonneg _)).le.trans hi.le⟩

lemma exists_near_of_bound [FiniteDimensional ℝ E] {x : Hy E} (h : ‖x‖ ≲ 1) :
    ∃ z : E, Near (𝓝 z) x := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le (hC.mono fun hi => (le_abs_self _).trans hi)

omit [NormedSpace ℝ E] in
lemma near_reduce {f : V 4 → E} {x : Hy (V 4)} {z : V 4} {I : Set ℝ}
    (hp : PerOn I f) (hc : ContinuousAt f z) (hz : Near (𝓝 z) (reduce4 x))
    (hx : Ev (x ∈ slab I)) : Near (𝓝 (f z)) (f x) :=
  (hz.map_nhds hc).congr (hx.mono hp.reduce4)

lemma SJ.periodic {a : Frame} {k : ℕ} {f : V 4 → E} {I : Set ℝ} {z : V 4}
    (hI : IsOpen I) (hp : PerOn I f)
    (hc : ∀ x ∈ slab I, ContDiffAt ℝ k f x) (hz : Near (𝓝 z) (reduce4 a.x)) (hzI : z ∈ slab I)
    (hx : Ev (a.x ∈ slab I)) : SJ a k 1 f := by
  refine ⟨hx.mono fun hi => hc _ hi, fun w hw => ?_⟩
  have h : ContDiffAt ℝ 0 (D w f) z :=
    cd_D (hc _ hzI) w (by simpa using hw)
  have per : PerOn I (D w f) := hp.pds hI _
  refine (near_bound (near_reduce per h.continuousAt hz hx)).trans (.of_le
    (.of_forall zero_le_one) ?_)
  filter_upwards [a.one_le] with i hi
  rw [one_mul]
  exact one_le_pow₀ hi

/-! ## Commuting the equation with spatial derivatives

Suppose we have spatial k-jet estimates on the wave coefficients (including
one derivative), on the source, and on the gradient of u. We show we can pass
to the differentiated wave, paying the same frequency loss. This uses
noncharacteristicity to estimate the tt Hessian slot.

Iterating, we bound the source of the wave differentiated k times, as
needed in the energy estimate.
-/

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

section

def L (g : V 4 → Mat 4 4) (u : V 4 → E) (x : V 4) := wavePrincipal (g x) u x

structure Control (a : Frame) (k : ℕ) (B : Hy ℝ)
    (g : V 4 → Mat 4 4) (u : V 4 → E) : Prop where
  coeff : SJ a k 1 g
  first (i : Fin 4) : SJ a k 1 (pd i g)
  time : ∃ z : ℝ, z ≠ 0 ∧ Near (𝓝 z) (g a.x 0 0)
  cd : Ev (ContDiffAt ℝ (k+2) u a.x)
  gradient (i : Fin 4) : SJ a k B (pd i u)
  source : SJ a k B (L g u)

end

namespace Control

variable {a : Frame} {k m : ℕ} {B : Hy ℝ} {g : V 4 → Mat 4 4} {u : V 4 → E}

lemma commute (r : Fin 4) {x : V 4} (hg : DifferentiableAt ℝ g x)
    (hu : ContDiffAt ℝ 3 u x) :
    L g (pd r u) x = pd r (L g u) x - L (pd r g) u x := by
  have d (i j) : DifferentiableAt ℝ (pd i (pd j u)) x :=
    ((hu.pd j (m:=2) le_rfl).pd i (m:=1) le_rfl).differentiableAt one_ne_zero
  have h (i j) : DifferentiableAt ℝ (fun y => g y i j • pd i (pd j u) y) x :=
    (hg.matrix_elem i j).smul (d i j)
  symm
  rw [sub_eq_iff_eq_add']
  unfold L wavePrincipal
  rw [pd_fun_sum (fun i _ => .fun_sum fun j _ => h i j), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_fun_sum (fun j _ => h i j), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : pd i (pd j (pd r u)) x = pd r (pd i (pd j u)) x :=
    pds_pd_comm (l := [i, j]) hu r
  rw [pd_fun_smul (hg.matrix_elem i j) (d i j), pd_matrix_elem hg, e]

def rem (g : V 4 → Mat 4 4) (u : V 4 → E) (x : V 4) :=
  (∑ j : Fin 3, g x 0 j.succ • pd 0 (pd j.succ u) x) +
    ∑ i : Fin 3, ∑ j, g x i.succ j • pd i.succ (pd j u) x

lemma tt (x : V 4) (hx : g x 0 0 ≠ 0) :
    pd 0 (pd 0 u) x = (g x 0 0)⁻¹ • (L g u x - rem g u x) := by
  have h : L g u x = g x 0 0 • pd 0 (pd 0 u) x + rem g u x := by
    rw [L, wavePrincipal, Fin.sum_univ_succ, Fin.sum_univ_succ, add_assoc]
    rfl
  rw [h, add_sub_cancel_right, inv_smul_smul₀ hx]

variable (h : Control a k B g u)
include h

lemma swap (i j : Fin 4) : Ev (pd i (pd j u) =ᶠ[𝓝 a.x] pd j (pd i u)) :=
  h.cd.mono fun hc =>
    ((hc.of_le le_add_self).eventually (by simp)).mono fun _ hu => pd_comm hu i j

lemma rem_bound (hle : m + 1 ≤ k) : SJ a m (B*a.S) (rem g u) := by
  have c (i j) : SJ a m 1 (fun x => g x i j) :=
    (h.coeff.of_le (Nat.le_of_succ_le hle)).map (entryL i j)
  exact .add
    (.sum fun j _ => (c _ _).smul (((h.gradient _).space j hle).congr (h.swap _ _)))
    (.sum fun i _ => .sum fun j _ => (c _ _).smul ((h.gradient j).space i hle))
lemma tt_bound (hle : m + 1 ≤ k) : SJ a m (B*a.S) (pd 0 (pd 0 u)) := by
  have hm := Nat.le_of_succ_le hle
  have c : SJ a m 1 (fun x => g x 0 0) := (h.coeff.of_le hm).map (entryL 0 0)
  obtain ⟨z, hz, zn⟩ := h.time
  have ic : SJ a m 1 (fun x => (g x 0 0)⁻¹) := c.post zn (contDiffAt_id.inv hz)
  have b : B ≲ B*a.S := by
    simpa only [mul_one] using (Bound.refl B).mul (.of_le (.of_forall zero_le_one) a.one_le)
  refine (ic.smul (((h.source.of_le hm).mono b).sub (h.rem_bound hle))).congr ?_
  filter_upwards [zn.ev_ne (.const _) hz, c.cd] with i hi ci
  exact (ci.continuousAt.eventually_ne hi).mono fun x hx => tt x hx

lemma second (hle : m + 1 ≤ k) (i j : Fin 4) : SJ a m (B*a.S) (pd i (pd j u)) := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact h.tt_bound hle
    | succ j => exact ((h.gradient _).space j hle).congr (h.swap _ _)
  | succ i => exact (h.gradient _).space i hle

lemma step (hle : m + 1 ≤ k) (r : Fin 3) :
    Control a m (B*a.S) g (pd r.succ u) := by
  have hm := Nat.le_of_succ_le hle
  have hk : 1 ≤ k := (Nat.succ_pos _).trans_le hle
  have hd : (m : ℕ∞ω) + 2 + 1 ≤ k + 2 := by
    rw [add_right_comm]
    exact add_le_add (by exact_mod_cast hle) le_rfl
  refine ⟨h.coeff.of_le hm, fun i => (h.first i).of_le hm, h.time,
    h.cd.mono (fun hi => hi.pd _ hd), fun j => h.second hle j _, ?_⟩
  have c (i j) : SJ a m 1 (fun x => pd r.succ g x i j) :=
    ((h.first r.succ).of_le hm).map (entryL i j)
  have low : SJ a m (B*a.S) (L (pd r.succ g) u) :=
    .sum (s := Finset.univ) fun i _ => .sum (s := Finset.univ) fun j _ =>
      (c i j).smul (h.second hle i j)
  refine ((h.source.space r hle).sub low).congr ?_
  filter_upwards [(h.coeff.of_le hk).cd, h.cd] with i ci hi
  rw [Nat.cast_one] at ci
  have hu : ContDiffAt ℝ 3 u a.x :=
    hi.of_le (show 1+2 ≤ (k:ℕ∞ω) + 2 from add_le_add (by exact_mod_cast hk) le_rfl)
  filter_upwards [ci.eventually (by simp), hu.eventually (by simp)] with x cx hx
  exact commute _ (cx.differentiableAt one_ne_zero) hx

lemma iter (w : Word) (hw : w.length ≤ k) :
    Control a (k - w.length) (B * a.S ^ w.length) g (D w u) := by
  induction w with
  | nil => simpa [D_nil] using h
  | cons i w ih =>
    rw [List.length_cons] at hw ⊢
    simpa only [pow_succ, ← mul_assoc, D_cons] using
      (ih (by omega)).step (m := k - (w.length + 1)) (by omega) i

theorem bound (w : Word) (hw : w.length ≤ k) :
    ‖L g (D w u) a.x‖ ≲ B * a.S ^ k := by
  refine (h.iter w hw).source.val.trans ((Bound.refl B).mul ?_)
  exact .of_le (a.pos.mono fun hp => pow_nonneg hp.le _)
    (a.one_le.mono fun hp => pow_le_pow_right₀ hp hw)

end Control

/-! ## From frequency cost to a local energy inequality -/

lemma uniform_le {α : Type} {s : Set α} {f g : α → ℝ}
    (hg : ∀ x ∈ s, 0 ≤ g x)
    (h : ∀ x : Hy α, Ev (x ∈ s) → f x ≲ g x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s, f x ≤ C * g x := by
  by_contra! bad
  choose x hx he using fun c : ℝ => bad (max 1 c) (lt_max_of_lt_left zero_lt_one)
  obtain ⟨c, hc⟩ := exists_near (atTop : Filter ℝ)
  obtain ⟨C, -, hC⟩ := h (x c) (.of_forall (hx _))
  have : Ev False := by
    filter_upwards [near_atTop.mp hc C, hC] with i hi hCi
    have hn := hg _ (hx c)
    rw [abs_of_nonneg hn] at hCi
    exact (he c).not_ge <| (le_abs_self _).trans <| hCi.trans <|
      mul_le_mul_of_nonneg_right (hi.trans (le_max_right ..)) hn
  exact this.exists.choose_spec

@[expose] public section

def state (u : V 4 → E) (x : V 4) : Jet1 E := (u x, grad u x)

abbrev Idx (k : ℕ) := {w // w ∈ words k}

def density (k : ℕ) (u : V 4 → E) (x : V 4) :=
  1 + ∑ w : Idx k, ‖D w (state u) x‖ ^ 2

variable {J : Set ℝ} {k : ℕ} {u : V 4 → E}

lemma density_one (x : V 4) : 1 ≤ density k u x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma density_ge (x : V 4) (w : Word) (hw : w.length ≤ k) :
    ‖D w (state u) x‖ ^ 2 ≤ density k u x := by
  unfold density
  refine le_add_of_nonneg_of_le zero_le_one ?_
  let v : Idx k := ⟨w, mem_words.mpr hw⟩
  change ‖D v (state u) x‖ ^ 2 ≤ _
  exact Finset.single_le_sum (f := fun w : Idx k => ‖D w (state u) x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ v)

lemma state_cd {x : V 4} {m n : ℕ∞ω} (hu : ContDiffAt ℝ n u x) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (state u) x :=
  (hu.of_le (LE.le.trans le_self_add hm)).prodMk (hu.grad hm)

lemma state_per (h : PerOn J u) (hJ : IsOpen J) : PerOn J (state u) :=
  h.prodMk (.pi fun i => h.pd hJ i)

lemma D_state {x : V 4} (w : Word) (hu : ContDiffAt ℝ (w.length + 1) u x) :
    D w (state u) x = state (D w u) x := by
  have hg := hu.grad le_rfl
  unfold D state
  rw [pds_prodMk (hu.of_le (by simp)) (by simpa using hg)]
  congr 1
  funext i
  rw [← pds_apply (by simpa using hg)]
  exact D_pd w hu i

end

/-- Bounds fed to the local energy estimate. -/
structure Local (J : Set ℝ) (k : ℕ) (g : V 4 → Mat 4 4) (u : V 4 → E)
    (P : V 4 → ℝ) : Prop where
  cd_g : ∀ x ∈ slab J, ContDiffAt ℝ 1 g x
  per_g : PerOn J g
  good : ∀ x ∈ slab J, GoodWave (g x)
  cd_u : ∀ x ∈ slab J, ContDiffAt ℝ (k+2) u x
  per_u : ∀ w, PerOn J (state (D w u))
  one_le : ∀ x ∈ slab J, 1 ≤ P x
  density_le : ∀ x ∈ slab J, density k u x ≤ P x ^ (2*k)
  cost : ∃ F C, Flux J F ∧
    ∀ x ∈ slab J, P x ^ (2*k) ≤ C * density k u x + currentDiv F x
  bounds : ∀ x : Hy (V 4), Ev (x ∈ slab J) →
    (∃ g₀, GoodWave g₀ ∧ Near (𝓝 g₀) (g x)) ∧
    (∀ i, ‖pd i g x‖ ≲ 1) ∧
    (∀ w : Word, w.length ≤ k → ‖L g (D w u) x‖ ≲ P x ^ k)

@[expose] public section

/-- Local energy inequality; see `Local.certificate`. -/
def Certificate (J : Set ℝ) (k : ℕ) (u : V 4 → E) : Prop :=
  ∃ (Z : V 4 → V 4) (A B : ℝ), 0 < A ∧ PerOn J Z ∧ ∀ x ∈ slab J, ContDiffAt ℝ 1 Z x ∧
    density k u x ≤ A * Z x 0 ∧ currentDiv Z x ≤ B * Z x 0

end

namespace Local

section Stress

variable {g : Hy (Mat 4 4)} {g₀ : Mat 4 4} {A : Hy ℝ}

lemma normalize_bound [FiniteDimensional ℝ E] {v : Hy E}
    (hv : ‖v‖ ≲ A) (hp : Ev (0 < A)) :
    ∃ z : E, Near (𝓝 z) (A⁻¹ • v) := by
  apply exists_near_of_bound
  calc
    ‖A⁻¹ • v‖ ≲ A⁻¹ * ‖v‖ := .of_ev_eq (hp.mono fun hi => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hi)])
    _ ≲ A⁻¹ * A := .mul .rfl hv
    _ ≲ 1 := .of_ev_eq (hp.mono fun hi => inv_mul_cancel₀ hi.ne')

lemma bulk_bound [FiniteDimensional ℝ E] {d : Hy (Fin 4 → Mat 4 4)}
    {s : Hy (Jet1 E)} {r : Hy E}
    (hp : Ev (0 < A)) (B : Fiber E)
    (hg : Near (𝓝 g₀) g) (hd : ∀ i, ‖d i‖ ≲ 1) (hs : ‖s‖ ≲ A) (hr : ‖r‖ ≲ A) :
    rawbulk g d B 0 s r ≲ A ^ 2 := by
  choose d₀ hd₀ using fun i => exists_near_of_bound (hd i)
  obtain ⟨s₀, hs₀⟩ := normalize_bound hs hp
  obtain ⟨r₀, hr₀⟩ := normalize_bound hr hp
  have hd' : Near (𝓝 d₀) d := near_pi.mpr hd₀
  have hc : Continuous (fun x : (Mat 4 4 × (Fin 4 → Mat 4 4)) × (Jet1 E × E) =>
      rawbulk x.1.1 x.1.2 B 0 x.2.1 x.2.2) :=
    continuous_rawbulk continuous_fst.fst continuous_fst.snd continuous_const
      continuous_const continuous_snd.fst continuous_snd.snd
  have h := ((hg.prodMk hd').prodMk (hs₀.prodMk hr₀)).map_nhds hc.continuousAt
  have h₁ : rawbulk g d B 0 (A⁻¹ • s) (A⁻¹ • r) ≲ 1 :=
    (abs_same _).2.trans (near_bound h)
  have h₂ := (Bound.refl (A ^ 2)).mul h₁
  simp only [mul_one, rawbulk_smul, inv_pow] at h₂
  exact Bound.trans (.of_ev_eq (hp.mono fun hi => (mul_inv_cancel_left₀ (pow_pos hi 2).ne' _).symm)) h₂

lemma positive_bound [StressAPI] [FiniteDimensional ℝ E]
    (hg : GoodWave g₀) (h : Near (𝓝 g₀) g)
    {B : Fiber E} (hB : PosFiber B) (s : Hy (Jet1 E)) :
    ‖s‖^2 ≲ stress g B s 0 := by
  by_cases hz : Ev (s = 0)
  · exact Bound.trans (.of_ev_eq (hz.mono fun hi => by simp [hi])) Bound.zero
  have hp : Ev (0 < ‖s‖) := (ev_not.mpr hz).mono fun hi => norm_pos_iff.mpr hi
  obtain ⟨s₀, hs⟩ := normalize_bound Bound.rfl hp
  have hn : ‖s₀‖ = 1 := by
    refine hs.norm.eq_of_const (hp.mono fun hi => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hi), inv_mul_cancel₀ hi.ne']
  have hp₀ : 0 < stress g₀ B s₀ 0 :=
    StressAPI.positive hg hB (norm_pos_iff.mp (by rw [hn]; exact zero_lt_one))
  have hc : Continuous (fun x : Mat 4 4 × Jet1 E => stress x.1 B x.2) :=
    continuous_stress continuous_fst continuous_const continuous_snd
  have hn' := ((h.prodMk hs).map_nhds hc.continuousAt).apply 0
  obtain ⟨ε, hε, hl⟩ := exists_between hp₀
  have he : Ev (ε < stress g B (‖s‖⁻¹ • s) 0) := (Near.const _).ev_lt hn' hl
  refine .of_at ε⁻¹ ?_
  filter_upwards [hp, he] with i hi hei
  rw [stress_smul, Pi.smul_apply, smul_eq_mul, inv_pow, lt_inv_mul_iff₀ (pow_pos hi _)] at hei
  rw [le_inv_mul_iff₀ hε, abs_of_nonneg (sq_nonneg _), mul_comm]
  exact hei.le.trans (le_abs_self _)

lemma stress_nonneg [StressAPI] [FiniteDimensional ℝ E] (hg : GoodWave g₀)
    {B : Fiber E} (hB : PosFiber B) (s : Jet1 E) : 0 ≤ stress g₀ B s 0 := by
  by_cases hz : s = 0
  · have h : stress g₀ B 0 = 0 := by simpa using stress_smul g₀ B 0 0
    simp [hz, h]
  exact (StressAPI.positive hg hB hz).le

end Stress

def term (g : V 4 → Mat 4 4) (u : V 4 → E) (B : Fiber E) (w : Word) (x : V 4) :=
  stress (g x) B (state (D w u) x)

def current (k : ℕ) (g : V 4 → Mat 4 4) (u : V 4 → E) (B : Fiber E) (x : V 4) :=
  (1 : V 4) + ∑ w : Idx k, term g u B w x

variable {J : Set ℝ} {k : ℕ} {g : V 4 → Mat 4 4} {u : V 4 → E} {P : V 4 → ℝ} {B : Fiber E}
variable (h : Local J k g u P)
include h

lemma d_two (w : Idx k) {x : V 4} (hx : x ∈ slab J) : ContDiffAt ℝ 2 (D w u) x :=
  cd_D (h.cd_u x hx) _ (by
    rw [add_comm]
    exact add_le_add (Nat.cast_le.mpr (mem_words.mp w.2)) le_rfl)

lemma jet_eq (w : Idx k) {x : V 4} (hx : x ∈ slab J) :
    D w (state u) x = state (D w u) x :=
  D_state w ((h.cd_u x hx).of_le (add_le_add (Nat.cast_le.mpr (mem_words.mp w.2)) (by decide)))

lemma term_cd (B : Fiber E) (w : Idx k) {x : V 4} (hx : x ∈ slab J) :
    ContDiffAt ℝ 1 (term g u B w) x :=
  contDiffAt_stress (h.cd_g x hx) contDiffAt_const (state_cd (h.d_two w hx) le_rfl)

lemma current_cd (B : Fiber E) {x : V 4} (hx : x ∈ slab J) :
    ContDiffAt ℝ 1 (current k g u B) x :=
  contDiffAt_const.add (.sum fun w _ => h.term_cd B w hx)

lemma current_per (B : Fiber E) : PerOn J (current k g u B) :=
  .add (.const _) (.sum fun _ _ => h.per_g.comp₂ (h.per_u _) (fun m s => stress m B s))

lemma divergence_eq (B : Fiber E) {x : V 4} (hx : x ∈ slab J) :
    currentDiv (current k g u B) x =
      ∑ w : Idx k, currentDiv (term g u B w) x := by
  have ht (w : Idx k) := (h.term_cd B w hx).differentiableAt one_ne_zero
  unfold current
  rw [currentDiv_add (differentiableAt_const _) (.fun_sum fun w _ => ht w),
    div_const, zero_add, currentDiv_sum ht]

variable [FiniteDimensional ℝ E] [StressAPI] (hB : PosFiber B)
include hB

lemma nonneg {x : V 4} (hx : x ∈ slab J) (w : Word) : 0 ≤ term g u B w x 0 :=
  stress_nonneg (h.good _ hx) hB _

lemma floor {x : V 4} (hx : x ∈ slab J) : 1 ≤ current k g u B x 0 := by
  rw [current, Pi.add_apply, Finset.sum_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => h.nonneg hB hx _)

lemma density_bound {x : Hy (V 4)} (hx : Ev (x ∈ slab J)) :
    density k u x ≲ current k g u B x 0 := by
  obtain ⟨g₀, hg, hn⟩ := (h.bounds x hx).1
  unfold density
  refine .add (.of_le (.of_forall zero_le_one) (hx.mono (h.floor hB))) (.sum fun w _ => ?_)
  calc
    _ ≲ ‖state (D w u) x‖ ^ 2 := .of_ev_eq (hx.mono fun hi => by rw [h.jet_eq w hi])
    _ ≲ term g u B w x 0 := positive_bound hg hn hB _
    _ ≲ current k g u B x 0 := .of_le (hx.mono fun hi => h.nonneg hB hi _) (hx.mono fun hi => by
          rw [current, Pi.add_apply, Finset.sum_apply]
          exact le_add_of_nonneg_of_le zero_le_one
            (Finset.single_le_sum (f := fun w : Idx k => term g u B w x 0)
              (fun _ _ => h.nonneg hB hi _) (Finset.mem_univ w)))

lemma divergence_bound {x : Hy (V 4)} (hx : Ev (x ∈ slab J)) :
    currentDiv (current k g u B) x ≲ P x ^ (2*k) := by
  obtain ⟨⟨g₀, -, hn⟩, hd, hL⟩ := h.bounds x hx
  have hp : Ev (0 < P x ^ k) :=
    hx.mono fun hi => pow_pos (zero_lt_one.trans_le (h.one_le _ hi)) _
  simp only [two_mul, pow_add, ← sq]
  refine Bound.trans (.of_ev_eq (hx.mono (h.divergence_eq B))) (.sum fun w _ => ?_)
  have hw := mem_words.mp w.2
  have hs : ‖state (D w u) x‖ ≲ P x ^ k := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hx, hp] with i hi hp
    rw [← h.jet_eq w hi]
    refine le_of_sq_le_sq ((density_ge _ _ hw).trans ((h.density_le _ hi).trans ?_)) hp.le
    rw [two_mul, pow_add, sq]
  refine Bound.trans (.of_ev_eq ?_)
    (bulk_bound (d := grad g x) hp B hn hd hs (hL w hw))
  filter_upwards [hx] with i hi
  have e := StressAPI.divergence (h.cd_g _ hi) (B := fun _ => B) contDiffAt_const
    (h.d_two w hi) (h.good _ hi) hB
  rw [grad_const] at e
  exact e

omit hB in
theorem certificate : Certificate J k u := by
  obtain ⟨B, hB⟩ := StressAPI.exists_posFiber E
  obtain ⟨A, hA, lower⟩ := uniform_le
    (fun _ hx => zero_le_one.trans (h.floor hB hx)) (fun _ hx => h.density_bound hB hx)
  obtain ⟨R, hR, upper⟩ := uniform_le
    (fun x hx => pow_nonneg (zero_le_one.trans (h.one_le x hx)) _)
    (fun _ hx => h.divergence_bound hB hx)
  obtain ⟨F, C, hF, cost⟩ := h.cost
  let Z (x) := current k g u B x + (-R) • F x
  refine ⟨Z, A, R * |C| * A, hA, (h.current_per B).add (hF.scale _).per, fun x hx => ?_⟩
  have t : Z x 0 = current k g u B x 0 := by
    unfold Z
    rw [Pi.add_apply, Pi.smul_apply, hF.time, smul_zero, add_zero]
  rw [t]
  have cd := h.current_cd B hx
  have m := hF.scale (-R)
  refine ⟨cd.add (m.cd x hx), lower x hx, ?_⟩
  unfold Z
  rw [currentDiv_add (cd.differentiableAt one_ne_zero) (m.da hx), div_scale _ (hF.da hx)]
  calc
    _ ≤ R * (C * density k u x + currentDiv F x) + (-R) * currentDiv F x :=
      add_le_add ((upper x hx).trans (mul_le_mul_of_nonneg_left (cost x hx) hR.le)) le_rfl
    _ = R * (C * density k u x) := by ring
    _ ≤ R * (|C| * (A * current k g u B x 0)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self _) (lower x hx)
        (zero_le_one.trans (density_one _)) (abs_nonneg _)) hR.le
    _ = _ := by ring

end Local

/-! ## Applying the local energy inequality

We apply GN to the cutoff times the first jet. Where the cutoff stays away
from zero this controls derivatives of the first jet at the point with cost
one frequency factor per derivative. Thus smooth nonlinearities are
estimated simply by composing bounded jets on the frequency scale. Where the
cutoff tends to zero we use the affine hypothesis instead: jets in ordinary
coordinates, loss at worst the k-th power of the frequency for the first jet
(no loss per derivative), no loss for coefficients.
-/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

public structure Setup (W : Wave P E) (k : ℕ) (I J Q : Set ℝ)
    (p : V 4 → P) (r u : V 4 → E) (c : V 4 → ℝ)
    (K : Set ((P × E) × (Fin 4 → E))) : Prop where
  order : 0 < k
  ambient : IsOpen I
  interval : IsOpen J
  sub : J ⊆ I
  range : IsCompact Q
  range_sub : Q ⊆ I
  per_p : PerOn I p
  per_r : PerOn I r
  per_c : PerOn I c
  per_u : PerOn J u
  cd_p : ∀ x ∈ slab I, ContDiffAt ℝ (k+1) p x
  cd_r : ∀ x ∈ slab I, ContDiffAt ℝ k r x
  cd_c : ∀ x ∈ slab I, ContDiffAt ℝ k c x
  cd_u : ∀ x ∈ slab J, ContDiffAt ℝ (k+2) u x
  dom : ∀ x ∈ slab J, (p x, u x) ∈ W.dom
  eqn : EqOn (W.resid p u) r (slab J)
  compact : IsCompact K
  maps : MapsTo Prod.fst K W.dom
  inactive : ∀ x ∈ slab I, c x ≠ 1 → W.Inactive (p x)
  active : ∀ x ∈ slab (J ∩ Q), c x ≠ 0 → ((p x, u x), grad u x) ∈ K

namespace Setup
open Ultra.Extensions

def cut (c : V 4 → ℝ) (u : V 4 → E) (x : V 4) := c x • state u x

def inv (W : Wave P E) (z : P × E) := (W.g z)⁻¹

def coeff (W : Wave P E) (p : V 4 → P) (u : V 4 → E) (x : V 4) :=
  inv W (p x, u x)

def rhs (W : Wave P E) (z : P × Jet1 E) := W.F ((z.1, z.2.1), z.2.2)

variable {W : Wave P E} {k : ℕ} {I J Q : Set ℝ} {p : V 4 → P} {r u : V 4 → E}
  {c : V 4 → ℝ} {K : Set ((P × E) × (Fin 4 → E))}

lemma inv_cd {z : P × E} (hz : z ∈ W.dom) : ContDiffAt ℝ ∞ (inv W) z :=
  (W.smooth_g.contDiffAt (W.open_dom.mem_nhds hz)).matrix_inv (W.sliced _ hz).det_ne

lemma inv_good {z : P × E} (hz : z ∈ W.dom) : GoodWave (inv W z) :=
  ⟨(W.sliced _ hz).inv, (W.sliced _ hz).inv_neg⟩

lemma rhs_cd {p : P} {z : Jet1 E} (hz : (p, z.1) ∈ W.dom) :
    ContDiffAt ℝ ∞ (rhs W) (p, z) :=
  (W.smooth_F.contDiffAt ((W.open_dom.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)).comp _
    ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)

lemma rhs_scale {p : P} (hp : W.Inactive p) {b : ℝ} (hb : b ≠ 0) (s : Jet1 E) :
    rhs W (p, s) = rhs W (p, 0) + b • (rhs W (p, b⁻¹ • s) - rhs W (p, 0)) := by
  obtain ⟨A, h⟩ := hp.affine
  have e (v : Jet1 E) : rhs W (p, v) = rhs W (p, 0) + A v := h _ _
  rw [e s, e (b⁻¹ • s), add_sub_cancel_left, map_smul, smul_inv_smul₀ hb]

/-- A frequency from GN. -/
structure Rate (k : ℕ) (T : Set ℝ) (u : V 4 → E) (c N : V 4 → ℝ) : Prop where
  one : ∀ x ∈ slab T, 1 ≤ N x
  lower : ∀ x ∈ slab T, density k u x ≤ N x ^ (2*k)
  upper : ∃ F C, Flux T F ∧ ∀ x ∈ slab T,
    N x ^ (2*k) ≤ C * density k u x + currentDiv F x
  bound : ∃ C : ℝ, ∀ x ∈ slab T, ∀ w : Word, w.length ≤ k →
    ‖D w (cut c u) x‖ ≤ C * N x ^ w.length

variable (h : Setup W k I J Q p r u c K)
include h

lemma state_k {x : V 4} (hx : x ∈ slab J) : ContDiffAt ℝ k (state u) x :=
  state_cd (h.cd_u _ hx) (add_le_add le_rfl (by decide))

lemma cut_k {x : V 4} (hx : x ∈ slab J) : ContDiffAt ℝ k (cut c u) x :=
  (h.cd_c _ (h.sub hx)).fun_smul (h.state_k hx)

lemma cut_base : ∃ A, ∀ x ∈ slab (J ∩ Q), ‖cut c u x‖ ≤ A := by
  have hc : IsCompact (c '' slab Q) :=
    (h.per_c.mono h.range_sub).isCompact_image h.range
      (fun _ hx => (h.cd_c _ (h.range_sub hx)).continuousAt.continuousWithinAt)
  let f (z : ℝ × ((P × E) × (Fin 4 → E))) := z.1 • (z.2.1.2, z.2.2)
  have hf : Continuous f := continuous_fst.smul
    (continuous_snd.fst.snd.prodMk continuous_snd.snd)
  obtain ⟨A, hA⟩ := ((hc.prod h.compact).image hf.norm).bddAbove
  refine ⟨max 0 A, fun x hx => ?_⟩
  by_cases hz : c x = 0
  · simp [cut, hz]
  · exact le_max_of_le_right <| hA (mem_image_of_mem _
      (mk_mem_prod (mem_image_of_mem c (show x ∈ slab Q from hx.2)) (h.active x hx hz)))

lemma spot {x : Hy (V 4)} (hx : Ev (x ∈ slab (J ∩ Q))) :
    ∃ z ∈ slab I, Near (𝓝 z) (reduce4 x) := by
  have hr : Ev (reduce4 x ∈ slabReps Q) := hx.mono fun hi => reduce4_mem_slabReps hi.2
  obtain ⟨z, hz, hn⟩ := (isCompact_slabReps h.range).exists_near hr
  exact ⟨z, h.range_sub hz.1, hn⟩

def unit (x : Hy (V 4)) : Frame := ⟨x, 1, .of_forall le_rfl⟩

lemma crude {x : Hy (V 4)} (hx : Ev (x ∈ slab J)) :
    SJ (unit x) k (Real.sqrt (density k u x)) (state u) := by
  refine ⟨hx.mono (fun hi => h.state_k hi), fun w hw =>
    .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)⟩
  intro
  simpa [unit] using Real.le_sqrt_of_sq_le (density_ge (u:=u) x w hw)

lemma cut_top :
    ∃ B, ∀ w : Word, w.length = k → ∀ x ∈ slab (J ∩ Q),
      ‖D w (cut c u) x‖^2 ≤ B * density k u x := by
  have hd (x) : 0 ≤ density k u x := zero_le_one.trans (density_one _)
  have b (x : Hy (V 4)) (hx : Ev (x ∈ slab (J ∩ Q))) :
      (∑ w ∈ words k, ‖D w (cut c u) x‖^2) ≲ density k u x := by
    obtain ⟨z, hz, hn⟩ := h.spot hx
    have hc : SJ (unit x) k 1 c :=
      .periodic h.ambient h.per_c h.cd_c hn hz (hx.mono fun hi => h.sub hi.1)
    have j := hc.smul (h.crude (hx.mono fun hi => hi.1))
    refine .sum fun w hw => ((j.bound w (mem_words.mp hw)).pow 2).trans
      (.of_ev_eq (.of_forall ?_))
    intro
    simpa [unit] using Real.sq_sqrt (hd x)
  obtain ⟨B, -, hB⟩ := uniform_le (s := slab (J ∩ Q))
    (f := fun x => ∑ w ∈ words k, ‖D w (cut c u) x‖^2) (fun x _ => hd x) b
  exact ⟨B, fun w hw x hx => le_trans (Finset.single_le_sum
    (f := fun w => ‖D w (cut c u) x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_words.mpr hw.le))
    (hB x hx)⟩

lemma rate [FiniteDimensional ℝ E] : ∃ N, Rate k (J ∩ Q) u c N := by
  obtain ⟨A, hA⟩ := h.cut_base
  obtain ⟨B, hB⟩ := h.cut_top
  have hp : PerOn J (cut c u) :=
    (h.per_c.mono h.sub).smul (state_per h.per_u h.interval)
  obtain ⟨F, R, C, N, hF, b⟩ := frequency h.order (J := J ∩ Q)
    (fun _ hx => h.cut_k hx.1)
    (fun _ => (hp.pds h.interval _).mono inter_subset_left)
    (fun x _ => density_one x) hA hB
  exact ⟨N, fun x hx => (b x hx).1, fun x hx => (b x hx).2.1,
    ⟨F, R, hF, fun x hx => (b x hx).2.2.1⟩,
    C, fun x hx => (b x hx).2.2.2⟩

omit h in
lemma sj_apply {a : Frame} {f : Hy (V 4 → E →L[ℝ] F)} {g : Hy (V 4 → E)}
    (hf : SJ a k 1 f) (hg : SJ a k 1 g) :
    SJ a k 1 (fun x => f x (g x)) :=
  .of_jet ((hf.cd.and hg.cd).mono fun hi => hi.1.clm_apply hi.2)
    ((hf.jet.clm_apply hg.jet (.const _)).mono (.of_ev_eq (.of_forall (one_mul _))))

omit h in
lemma low (k : ℕ) : (k:ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤)

def Point (k : ℕ) (g : V 4 → Mat 4 4) (u : V 4 → E) (N : V 4 → ℝ) (x : Hy (V 4)) :=
  (∃ g₀, GoodWave g₀ ∧ Near (𝓝 g₀) (g x)) ∧
  (∀ i, ‖pd i g x‖ ≲ 1) ∧
  (∀ w : Word, w.length ≤ k → ‖L g (D w u) x‖ ≲ N x ^ k)

variable {a : Frame} {z : V 4}
  (hx : Ev (a.x ∈ slab (J ∩ Q))) (hz : z ∈ slab I) (hn : Near (𝓝 z) (reduce4 a.x))
include hx hz hn

lemma param : SJ a k 1 p :=
  .periodic h.ambient h.per_p (fun _ hi => (h.cd_p _ hi).of_le le_self_add)
    hn hz (hx.mono fun hi => h.sub hi.1)

lemma param_near : Near (𝓝 (p z)) (p a.x) :=
  near_reduce h.per_p (h.cd_p _ hz).continuousAt hn (hx.mono fun hi => h.sub hi.1)

lemma rhs_jet {s : Hy (V 4 → Jet1 E)} (hs : SJ a k 1 s)
    {s₀ : Jet1 E} (hsn : Near (𝓝 s₀) (s a.x)) (hd : (p z, s₀.1) ∈ W.dom) :
    SJ a k 1 (fun x => rhs W (p x, s x)) :=
  ((h.param hx hz hn).prodMk hs).post ((h.param_near hx hz hn).prodMk hsn)
    ((rhs_cd hd).of_le (low _))

lemma coeff_first {v : V 4 → E} (hv : SJ a k 1 v)
    (i : Fin 4) (hvi : SJ a k 1 (pd i v))
    {v₀ : E} (hvn : Near (𝓝 v₀) (v a.x)) (hd : (p z, v₀) ∈ W.dom) :
    SJ a k 1 (pd i (coeff W p v)) := by
  have dpi : SJ a k 1 (pd i p) :=
    .periodic h.ambient (h.per_p.pd h.ambient i) (fun _ hi => (h.cd_p _ hi).pd i le_rfl)
      hn hz (hx.mono fun hi => h.sub hi.1)
  have jp := h.param hx hz hn
  have n := (h.param_near hx hz hn).prodMk hvn
  have fd := (jp.prodMk hv).post n ((inv_cd hd).fderiv_right (by simp))
  refine (sj_apply fd (dpi.prodMk hvi)).congr ?_
  filter_upwards [n.open W.open_dom hd, jp.cd, hv.cd] with j hj cp cv
  have e := (cp.continuousAt.prodMk_nhds cv.continuousAt).eventually (W.open_dom.eventually_mem hj)
  filter_upwards [e, cp.eventually (by simp), cv.eventually (by simp)] with y hy py vy
  have hk : (k:ℕ∞ω) ≠ 0 := by exact_mod_cast h.order.ne'
  have dp := py.differentiableAt hk
  have dv := vy.differentiableAt hk
  unfold coeff
  rw [← pd_prodMk dp dv]
  exact pd_fun_comp ((inv_cd hy).differentiableAt (by decide)) (dp.prodMk dv)

variable {N : V 4 → ℝ}

/-- Apply wave commutation at a point with scale and amplitude selected. For
estimating coefficients we allow evaluation on a surrogate `v`. -/
lemma finish {B : Hy ℝ} (hB : 1 ≲ B) (hl : B * a.S ^ k ≲ N a.x ^ k)
    (hs : SJ a k B (state u))
    (hf : SJ a k B (fun x => rhs W (p x, state u x)))
    (v : V 4 → E) (hv : SJ a k 1 v) (hvd : ∀ i, SJ a k 1 (pd i v))
    {v₀ : E} (hvn : Near (𝓝 v₀) (v a.x)) (hd : (p z, v₀) ∈ W.dom)
    (he : Ev (coeff W p u =ᶠ[𝓝 a.x] coeff W p v)) :
    Point k (coeff W p u) u N a.x := by
  have first (i) : SJ a k 1 (pd i (coeff W p u)) :=
    (h.coeff_first hx hz hn hv i (hvd i) hvn hd).congr (he.mono fun hi => hi.pd _)
  have n := (h.param_near hx hz hn).prodMk hvn
  have gn : Near (𝓝 (inv W (p z, v₀))) (coeff W p u a.x) :=
    (n.map_nhds (inv_cd hd).continuousAt).congr (he.mono fun hi => hi.eq_of_nhds.symm)
  have gj : SJ a k 1 (coeff W p u) :=
    (((h.param hx hz hn).prodMk hv).post n ((inv_cd hd).of_le (low _))).congr he
  have good := inv_good hd
  have jr : SJ a k 1 r :=
    .periodic h.ambient h.per_r h.cd_r hn hz (hx.mono fun hi => h.sub hi.1)
  have co : Control a k B (coeff W p u) u := by
    refine ⟨gj, first, ⟨_, good.2.ne, gn.map_nhds (entryL 0 0).continuous.continuousAt⟩,
      hx.mono (fun hi => h.cd_u _ hi.1), fun i => hs.snd.eval i,
      ((jr.mono hB).add hf).congr (hx.mono fun hi => ?_)⟩
    exact ((isOpen_slab h.interval).eventually_mem hi.1).mono fun _ hy =>
      sub_eq_iff_eq_add.mp (h.eqn hy)
  exact ⟨⟨_, good, gn⟩, fun i => (first i).val, fun w hw => (co.bound w hw).trans hl⟩

variable (hN : Rate k (J ∩ Q) u c N)
include hN

lemma active_point (hs : Ev (a.S = N a.x))
    (hc : Near (𝓝 (c z)) (c a.x)) (he : c z ≠ 0) :
    Point k (coeff W p u) u N a.x := by
  have cutjet : SJ a k 1 (cut c u) := by
    obtain ⟨C, hC⟩ := hN.bound
    refine ⟨hx.mono (fun hi => h.cut_k hi.1), fun w hw => .of_at C ?_⟩
    filter_upwards [hx, hs, a.pos] with i hi hsi hp
    rw [abs_of_nonneg (norm_nonneg _), one_mul, abs_of_pos (pow_pos hp _), hsi]
    exact hC _ hi w hw
  have nz := hc.ev_ne (.const _) he
  have cj : SJ a k 1 c :=
    .periodic h.ambient h.per_c h.cd_c hn hz (hx.mono fun hi => h.sub hi.1)
  have ic : SJ a k 1 (fun x => (c x)⁻¹) := cj.post hc (contDiffAt_id.inv he)
  have sj : SJ a k 1 (state u) := by
    refine (ic.smul cutjet).congr ?_
    filter_upwards [nz, cj.cd] with i ni ci
    exact (ci.continuousAt.eventually_ne ni).mono fun _ hy => (inv_smul_smul₀ hy _).symm
  obtain ⟨s, hsK, ns⟩ := h.compact.exists_near
    ((hx.and nz).mono fun hi => h.active _ hi.1 hi.2)
  have e : p z = s.1.1 := (h.param_near hx hz hn).unique ns.fst.fst
  have hd : (p z, s.1.2) ∈ W.dom := by rw [e]; exact h.maps hsK
  have ns' : Near (𝓝 (s.1.2, s.2)) (state u a.x) := ns.fst.snd.prodMk ns.snd
  exact h.finish hx hz hn Bound.rfl (.of_ev_eq (hs.mono fun hi => by rw [one_mul, hi]))
    sj (h.rhs_jet hx hz hn sj ns' hd) u sj.fst (fun i => sj.snd.eval i)
    ns.fst.snd hd (.of_forall .rfl)

omit hN in
lemma inactive_finish [FiniteDimensional ℝ E]
    {B : Hy ℝ} (hp : Ev (1 ≤ B)) (hl : B * a.S ^ k ≲ N a.x ^ k)
    (sj : SJ a k B (state u)) (hz' : W.Inactive (p z))
    (hi : Ev (∀ᶠ y in 𝓝 a.x, W.Inactive (p y))) :
    Point k (coeff W p u) u N a.x := by
  have hB : 1 ≲ B := .of_le (.of_forall zero_le_one) hp
  have bp : Ev (B ≠ 0) := hp.mono fun h => (zero_lt_one.trans_le h).ne'
  let t : Hy (V 4 → Jet1 E) := fun y => B⁻¹ • state u y
  have st : SJ a k 1 t :=
    sj.scale (.of_ev_eq (bp.mono fun h => inv_mul_cancel₀ h))
  obtain ⟨t₀, nt⟩ := exists_near_of_bound st.val
  have ft := h.rhs_jet hx hz hn st nt (hz'.dom _)
  have f0 := h.rhs_jet hx hz hn SJ.zero (Near.const _) (hz'.dom _)
  have f : SJ a k B (fun y => rhs W (p y, state u y)) :=
    ((f0.mono hB).add ((ft.sub f0).scale (b := B) (.of_ev_eq (.of_forall (mul_one _))))).congr
      ((hi.and bp).mono fun h => h.1.mono fun _ hy => rhs_scale hy h.2 _)
  refine h.finish hx hz hn hB hl sj f (fun _ => 0) SJ.zero (fun i => SJ.zero.congr ?_)
    (Near.const _) (hz'.dom _) (hi.mono fun hi => hi.mono fun _ hy => congrArg Inv.inv (hy.metric _))
  exact .of_forall (.of_forall (fun _ => pd_const _))

omit hx hz hn

variable [FiniteDimensional ℝ E]

lemma point (x : Hy (V 4)) (hm : Ev (x ∈ slab (J ∩ Q))) :
    Point k (coeff W p u) u N x := by
  obtain ⟨z, hz, hn⟩ := h.spot hm
  have hi : Ev (x ∈ slab I) := hm.mono fun hj => h.sub hj.1
  have nc := near_reduce h.per_c (h.cd_c _ hz).continuousAt hn hi
  have np := hm.mono fun hj => hN.one _ hj
  by_cases hc : c z ≠ 0
  · exact h.active_point (a := ⟨x, N x, np⟩) hm hz hn hN (.of_forall rfl) nc hc
  · have he : c z ≠ 1 := by rw [not_ne_iff.mp hc]; exact zero_ne_one
    refine h.inactive_finish (a := unit x) hm hz hn (np.mono fun hj => one_le_pow₀ (n:=k) hj)
      (.of_ev_eq (.of_forall (by simp [unit])))
      ((h.crude (hm.mono fun hj => hj.1)).mono ?_) (h.inactive z hz he) ?_
    · refine .of_le (.of_forall (Real.sqrt_nonneg _)) ?_
      filter_upwards [hm, np] with i hm np
      rw [Real.sqrt_le_iff]
      exact ⟨zero_le_one.trans (one_le_pow₀ np), by simpa [two_mul, pow_add, sq] using hN.lower _ hm⟩
    · filter_upwards [nc.ev_ne (Near.const _) he, hi] with i hci hi
      filter_upwards [(isOpen_slab h.ambient).eventually_mem hi,
        (h.cd_c _ hi).continuousAt.eventually_ne hci] with y hy hcy using h.inactive y hy hcy

omit hN

/-- The local energy inequality, uniform up to open endpoints. -/
public theorem certificate [StressAPI] : Certificate (J ∩ Q) k u := by
  obtain ⟨N, hN⟩ := h.rate
  refine Local.certificate (g := coeff W p u) (P := N)
    ⟨?_, ?_, fun _ hx => inv_good (h.dom _ hx.1), fun _ hx => h.cd_u _ hx.1,
      fun w => ?_, hN.one, hN.lower, hN.upper, h.point hN⟩
  · intro x hx
    have cp : ContDiffAt ℝ 1 p x := (h.cd_p _ (h.sub hx.1)).of_le le_add_self
    have cu : ContDiffAt ℝ 1 u x :=
      (h.cd_u _ hx.1).of_le ((by decide : (1:ℕ∞ω) ≤ 2).trans le_add_self)
    exact ((inv_cd (h.dom _ hx.1)).of_le (by decide)).comp x (cp.prodMk cu)
  · exact (((h.per_p.mono h.sub).prodMk h.per_u).comp (inv W)).mono inter_subset_left
  · exact (state_per (h.per_u.pds h.interval _) h.interval).mono inter_subset_left

end Setup

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Est
