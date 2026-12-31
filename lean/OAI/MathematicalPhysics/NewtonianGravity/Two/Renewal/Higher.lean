module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Hierarchy
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract.Traverse
public import OAI.MathematicalPhysics.NewtonianGravity.Read

import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder.Visit
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
## Top-order costs for moving jets

Suppose derivatives through order `k-1` converge, but for the `k`th derivative we
only control the limsup defect (norm difference from its reference value),
after multiplication by some given bounded weight. The composition rule for
these defects is **sharp**, and only uses first derivatives at the reference.
In particular for substitutions converging to the identity through order
`k-1`, defect costs for the `k`th derivative just add (here `k ≥ 2`).

We prove the composition rule by induction, also maintaining sharp defect
costs for bilinear operations.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.High
open Filter Function
open scoped Topology FastNormed

variable {ι : Type}

/-- Setup: trying for a limsup bound with a given weight. -/
structure Gauge (ι : Type) where
  l : Filter ι
  r : ι → ℝ
  nonneg : ∀ᶠ i in l, 0 ≤ r i
  bounded : ∃ C, ∀ᶠ i in l, r i ≤ C

/-- Asymptotic bound on the (weighted) error. -/
structure Bound (t : Gauge ι) (a : ℝ) (v : ι → ℝ) : Prop where
  nonneg : 0 ≤ a
  witness : ∃ s : ι → ℝ, Tendsto s t.l (𝓝 a) ∧ ∀ᶠ i in t.l, t.r i * v i ≤ s i

variable {t : Gauge ι} {a b : ℝ} {v w : ι → ℝ}

namespace Bound

theorem mono (h : Bound t a v) (hab : a ≤ b) : Bound t b v := by
  obtain ⟨s, hs, hv⟩ := h.witness
  refine ⟨h.nonneg.trans hab, fun i => max (s i) b, ?_, ?_⟩
  · simpa only [max_eq_right hab] using hs.max (tendsto_const_nhds (x := b))
  · exact hv.mono fun _ hi => hi.trans (le_max_left ..)

theorem of_le (h : Bound t a v) (hw : w ≤ᶠ[t.l] v) : Bound t a w := by
  obtain ⟨s, hs, hv⟩ := h.witness
  refine ⟨h.nonneg, s, hs, ?_⟩
  filter_upwards [t.nonneg, hv, hw] with i hr hv hw
  exact (mul_le_mul_of_nonneg_left hw hr).trans hv

theorem add (h : Bound t a v) (g : Bound t b w) : Bound t (a+b) (fun i => v i + w i) := by
  obtain ⟨s, hs, hv⟩ := h.witness
  obtain ⟨z, hz, hw⟩ := g.witness
  refine ⟨add_nonneg h.nonneg g.nonneg, _, hs.add hz, ?_⟩
  filter_upwards [hv, hw] with i hv hw
  rw [mul_add]
  exact add_le_add hv hw

theorem mul (h : Bound t a v) (hw : Tendsto w t.l (𝓝 b)) (hb : 0 ≤ b) (hw₀ : ∀ i, 0 ≤ w i) :
    Bound t (a*b) (fun i => v i * w i) := by
  obtain ⟨s, hs, hv⟩ := h.witness
  refine ⟨mul_nonneg h.nonneg hb, _, hs.mul hw, ?_⟩
  filter_upwards [hv] with i hv
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv (hw₀ _)

theorem of_tendsto (h : Tendsto v t.l (𝓝 0)) (hv : ∀ i, 0 ≤ v i) : Bound t 0 v := by
  obtain ⟨c, hc⟩ := t.bounded
  have hh := h.const_mul c
  rw [mul_zero] at hh
  exact ⟨le_rfl, _, hh, hc.mono fun _ hi => mul_le_mul_of_nonneg_right hi (hv _)⟩

end Bound

variable {k : ℕ}

structure Profile (t : Gauge ι) (k : ℕ) (a : ℝ) (u : ℕ → ι → ℝ) : Prop where
  lower (j) : j < k → Tendsto (u j) t.l (𝓝 0)
  top : Bound t a (u k)

namespace Profile

variable {u z : ℕ → ι → ℝ}

theorem add (h : Profile t k a u) (g : Profile t k b z) :
    Profile t k (a+b) (fun j i => u j i + z j i) :=
  ⟨fun j hj => by simpa only [add_zero] using (h.lower j hj).add (g.lower j hj), h.top.add g.top⟩

theorem of_le (h : Profile t k a u)
    (hn : ∀ j i, 0 ≤ z j i) (hz : ∀ j ≤ k, z j ≤ᶠ[t.l] u j) : Profile t k a z :=
  ⟨fun j hj => squeeze_zero' (Eventually.of_forall (hn j)) (hz j hj.le) (h.lower j hj),
    h.top.of_le (hz k le_rfl)⟩

theorem succ : Profile t (k+1) a u ↔
    Tendsto (u 0) t.l (𝓝 0) ∧ Profile t k a (fun j => u (j+1)) := by
  constructor
  · exact fun h => ⟨h.lower 0 (Nat.zero_lt_succ k),
      fun j hj => h.lower _ (Nat.succ_lt_succ hj), h.top⟩
  · rintro ⟨ht, hs⟩
    refine ⟨?_, hs.top⟩
    rintro (_|j) hj
    · exact ht
    · exact hs.lower j (Nat.lt_of_succ_lt_succ hj)

end Profile

variable {X E F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

local notation "D" => fderiv ℝ

noncomputable def gap (y : ι → X) (x : X) (f : ι → X → E) (p : X → E)
    (j : ℕ) (i : ι) : ℝ :=
  dist (iteratedFDeriv ℝ j (f i) (y i)) (iteratedFDeriv ℝ j p x)

/-- Top-order defect cost. Comparing jets of `f i` at `y i` to that of `p` at `x`. -/
structure Defect (t : Gauge ι) (k : ℕ) (y : ι → X) (x : X)
    (f : ι → X → E) (p : X → E) (a : ℝ) : Prop where
  cd : ContDiffAt ℝ k p x
  ev : ∀ᶠ i in t.l, ContDiffAt ℝ k (f i) (y i)
  profile : Profile t k a (gap y x f p)

variable {y : ι → X} {x : X} {f : ι → X → E} {p : X → E}

theorem gap_zero : gap y x f p 0 = fun i => dist (f i (y i)) (p x) := by
  funext i
  simp only [gap, iteratedFDeriv_zero_eq_comp, comp_apply, LinearIsometryEquiv.dist_map]

theorem gap_succ : (fun j => gap y x f p (j+1)) = gap y x (fun i => D (f i)) (D p) := by
  funext j i
  simp only [gap, iteratedFDeriv_succ_eq_comp_right, comp_apply, LinearIsometryEquiv.dist_map]

namespace Defect

theorem mono (h : Defect t k y x f p a) (hab : a ≤ b) : Defect t k y x f p b :=
  ⟨h.cd, h.ev, h.profile.lower, h.profile.top.mono hab⟩

theorem value (h : Defect t k y x f p a) (hk : 0 < k) :
    Tendsto (fun i => f i (y i)) t.l (𝓝 (p x)) := by
  have h₀ := h.profile.lower 0 hk
  rw [gap_zero] at h₀
  exact tendsto_iff_dist_tendsto_zero.mpr h₀

theorem pred (h : Defect t (k+1) y x f p a) : Defect t k y x f p 0 := by
  have hk : (k : WithTop ℕ∞) ≤ ↑(k+1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ _)
  exact ⟨h.cd.of_le hk, h.ev.mono fun _ hi => hi.of_le hk,
    fun j hj => h.profile.lower j (Nat.lt_succ_of_lt hj),
    Bound.of_tendsto (h.profile.lower k (Nat.lt_succ_self _)) (fun _ => dist_nonneg)⟩

theorem diff (h : Defect t (k+1) y x f p a) :
    Defect t k y x (fun i => D (f i)) (D p) a := by
  have hk : (k : WithTop ℕ∞) + 1 ≤ ↑(k+1 : ℕ) := (Nat.cast_succ _).ge
  refine ⟨h.cd.fderiv_right hk, h.ev.mono (fun _ hi => hi.fderiv_right hk), ?_⟩
  rw [← gap_succ]
  exact (Profile.succ.mp h.profile).2

theorem congr {g : ι → X → E} {q : X → E} (h : Defect t k y x f p a)
    (hg : ∀ᶠ i in t.l, g i =ᶠ[𝓝 (y i)] f i) (hq : q =ᶠ[𝓝 x] p) :
    Defect t k y x g q a := by
  refine ⟨h.cd.congr_of_eventuallyEq hq,
    (h.ev.and hg).mono (fun _ hi => hi.1.congr_of_eventuallyEq hi.2), ?_⟩
  refine h.profile.of_le (fun _ _ => dist_nonneg) ?_
  intro j _
  filter_upwards [hg] with i hi
  rw [gap, gap, (hi.iteratedFDeriv ℝ j).eq_of_nhds, (hq.iteratedFDeriv ℝ j).eq_of_nhds]

theorem add {g : ι → X → E} {q : X → E} (h : Defect t k y x f p a)
    (h' : Defect t k y x g q b) :
    Defect t k y x (fun i => f i + g i) (p+q) (a+b) := by
  refine ⟨h.cd.add h'.cd, (h.ev.and h'.ev).mono (fun _ hi => hi.1.add hi.2),
    (h.profile.add h'.profile).of_le (fun _ _ => dist_nonneg) ?_⟩
  intro j hj
  have hj' := Nat.cast_le (α := WithTop ℕ∞) |>.mpr hj
  filter_upwards [h.ev, h'.ev] with i hf hg
  rw [gap, iteratedFDeriv_add_apply (hf.of_le hj') (hg.of_le hj'),
    iteratedFDeriv_add_apply (h.cd.of_le hj') (h'.cd.of_le hj')]
  exact dist_add_add_le ..

theorem neg (h : Defect t k y x f p a) : Defect t k y x (fun i => -f i) (-p) a := by
  refine ⟨h.cd.neg, h.ev.mono (fun _ hi => hi.neg), ?_⟩
  refine h.profile.of_le (fun _ _ => dist_nonneg) (fun j _ => Eventually.of_forall fun i => ?_)
  rw [gap, gap, iteratedFDeriv_neg_apply, iteratedFDeriv_neg_apply, dist_neg_neg]

theorem base (h : Bound t a (fun i => dist (f i (y i)) (p x))) :
    Profile t 0 a (gap y x f p) :=
  ⟨fun j hj => (Nat.not_lt_zero j hj).elim, by rwa [gap_zero]⟩

theorem val0 (h : Defect t 0 y x f p a) :
    Bound t a (fun i => dist (f i (y i)) (p x)) := by
  have h := h.profile.top
  rwa [gap_zero] at h

theorem succ (h : Tendsto (fun i => f i (y i)) t.l (𝓝 (p x)))
    (d : Defect t k y x (fun i => D (f i)) (D p) a) :
    Profile t (k+1) a (gap y x f p) := by
  rw [Profile.succ, gap_zero, gap_succ]
  exact ⟨tendsto_iff_dist_tendsto_zero.mp h, d.profile⟩

theorem nearDiff (h : ContDiffAt ℝ (k+1 : ℕ) p x) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ p z := by
  filter_upwards [h.eventually (by simp)] with z hz
  exact hz.differentiableAt (by simp)

open ContinuousLinearMap

/-! ### Composition rule

To get the rule, proceed by induction on derivative order. The step
needs a bilinear rule in lower order (to apply with composition of linear
maps). We prove this too by differentiating: derivative of a bilinear
combination gives two terms, each with only one possible source of defect;
differentiating the first factor gives defect cost at most the first
cost times the reference size of the second factor (just its value).

Auxiliary convergence hypotheses for these inductions (second factor
values, resp. inner first derivatives) are automatic in positive,
resp. second and higher, orders.
-/

set_option maxSynthPendingDepth 3

section Bilinear

variable (B : E →L[ℝ] F →L[ℝ] G)

theorem side (hB : ‖B‖ ≤ 1) (u : E) (v v' : F) :
    dist (B u v) (B u v') ≤ dist v v' * ‖u‖ := by
  rw [mul_comm]
  exact ((B u).dist_le_opNorm ..).trans (mul_le_mul_of_nonneg_right
    ((B.le_of_opNorm_le hB u).trans_eq (one_mul _)) dist_nonneg)

theorem two (hB : ‖B‖ ≤ 1) (u u' : E) (v v' : F) :
    dist (B u v) (B u' v') ≤ dist u u' * ‖v‖ + dist v v' * ‖u'‖ :=
  (dist_triangle _ (B u' v) _).trans (add_le_add
    (side B.flip ((opNorm_flip _).le.trans hB) v u u') (side B hB u' v v'))

variable (X) in
noncomputable def left :
    (X →L[ℝ] E) →L[ℝ] F →L[ℝ] X →L[ℝ] G :=
  ((compL ℝ X E G).comp B.flip).flip

theorem left_le (hB : ‖B‖ ≤ 1) : ‖left X B‖ ≤ 1 := by
  rw [left, opNorm_flip]
  exact (opNorm_comp_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_compL_le ..)).trans
    ((opNorm_flip _).le.trans hB))

variable {q : X → F} {g : ι → X → F}

theorem left_diff (hp : ContDiffAt ℝ (k+1 : ℕ) p x) (hq : ContDiffAt ℝ (k+1 : ℕ) q x) :
    D (fun z => B (p z) (q z)) =ᶠ[𝓝 x]
      (fun z => left X B (D p z) (q z)) + fun z => left X B.flip (D q z) (p z) := by
  filter_upwards [nearDiff hp, nearDiff hq] with z hp hq
  exact ((B.flip.hasFDerivAt.comp z hq.hasFDerivAt).clm_apply hp.hasFDerivAt).fderiv

theorem bilinear (hB : ‖B‖ ≤ 1) (hf : Defect t k y x f p a) (hg : Defect t k y x g q b)
    (ht : Tendsto (fun i => g i (y i)) t.l (𝓝 (q x))) :
    Defect t k y x (fun i z => B (f i z) (g i z)) (fun z => B (p z) (q z))
      (a * ‖q x‖ + b * ‖p x‖) := by
  induction k generalizing E F G a b
  all_goals
    refine ⟨(B.contDiff.comp_contDiffAt _ hf.cd).clm_apply hg.cd,
      (hf.ev.and hg.ev).mono
        (fun _ hi => (B.contDiff.comp_contDiffAt _ hi.1).clm_apply hi.2), ?_⟩
  case zero =>
    refine base (((hf.val0.mul ht.norm (norm_nonneg _) (fun _ => norm_nonneg _)).add
      (hg.val0.mul tendsto_const_nhds (norm_nonneg _) (fun _ => norm_nonneg _))).of_le ?_)
    exact Eventually.of_forall fun _ => two B hB ..
  case succ k ih _ _ _ _ _ _ =>
    have vals := hf.value (Nat.succ_pos k)
    have val := (B.isBoundedBilinearMap.continuous.tendsto _).comp (vals.prodMk_nhds ht)
    refine succ val ?_
    have hflip := ((opNorm_flip B).le.trans hB)
    have l := ih (left X B) (left_le B hB) hf.diff hg.pred ht
    have r := ih (left X B.flip) (left_le B.flip hflip) hg.diff hf.pred vals
    rw [zero_mul, add_zero] at l r
    exact (l.add r).congr
      ((hf.ev.and hg.ev).mono fun _ hi => left_diff B hi.1 hi.2)
      (left_diff B hf.cd hg.cd)

end Bilinear

variable {g : ι → E → F} {q : E → F}

theorem comp_diff (hp : ContDiffAt ℝ (k+1 : ℕ) p x)
    (hq : ContDiffAt ℝ (k+1 : ℕ) q (p x)) :
    D (q ∘ p) =ᶠ[𝓝 x] fun z => compL ℝ X E F (D q (p z)) (D p z) := by
  filter_upwards [nearDiff hp, hp.continuousAt.eventually (nearDiff hq)] with z hp hq
  exact fderiv_comp z hq hp

theorem chain (hf : Defect t k y x f p a)
    (hg : Defect t k (fun i => f i (y i)) (p x) g q b)
    (ht : Tendsto (fun i => D (f i) (y i)) t.l (𝓝 (D p x))) :
    Defect t k y x (fun i => g i ∘ f i) (q ∘ p)
      (b * ‖D p x‖^k + a * ‖D q (p x)‖) := by
  induction k generalizing F a b
  all_goals
    refine ⟨hg.cd.comp x hf.cd,
      (hf.ev.and hg.ev).mono (fun _ hi => hi.2.comp _ hi.1), ?_⟩
  case zero =>
    refine base (hg.val0.mono ?_)
    rw [pow_zero, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg hf.profile.top.nonneg (norm_nonneg _))
  case succ k ih _ _ =>
    refine succ (hg.value (Nat.succ_pos k)) ?_
    have first := ih hf.pred hg.diff
    rw [zero_mul, add_zero] at first
    rw [pow_succ, ← mul_assoc]
    exact (bilinear (compL ℝ X E F) (norm_compL_le ℝ X E F) first hf.diff ht).congr
      ((hf.ev.and hg.ev).mono fun _ hi => comp_diff hi.1 hi.2)
      (comp_diff hf.cd hg.cd)

/-- Composition rule. Inner top defect contributes with a factor the norm
of the outer reference derivative; outer defect contributes with a factor
the `k`th power of the norm of the inner reference derivative. -/
theorem post (hf : Defect t k y x f p a) (hk : 2 ≤ k)
    (hg : Defect t k (fun i => f i (y i)) (p x) g q b) :
    Defect t k y x (fun i => g i ∘ f i) (q ∘ p)
      (b * ‖D p x‖^k + a * ‖D q (p x)‖) := by
  refine chain hf hg ?_
  cases k with
  | zero => cases hk
  | succ _ => exact hf.diff.value (Nat.le_of_succ_le_succ hk)

theorem conv (h : CConv k t.l x f p) (hy : Tendsto y t.l (𝓝 x)) : Defect t k y x f p 0 := by
  have pair := tendsto_id.prodMk hy
  have low (j) (hj : j ≤ k) : Tendsto (gap y x f p j) t.l (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp
      ((h.tendsto_iteratedFDeriv j (Nat.cast_le.mpr hj)).comp pair)
  exact ⟨h.contDiffAt, pair.eventually h.eventually_contDiffAt,
    fun j hj => low j hj.le, Bound.of_tendsto (low k le_rfl) (fun _ => dist_nonneg)⟩

theorem fixed (hp : ContDiffAt ℝ k p x) (hy : Tendsto y t.l (𝓝 x)) :
    Defect t k y x (fun _ => p) p 0 :=
  conv (cConv_fixed (hp.eventually (by simp))) hy

theorem sub {g : ι → X → E} {q : X → E} (h : Defect t k y x f p a)
    (h' : Defect t k y x g q b) :
    Defect t k y x (fun i => f i - g i) (p - q) (a+b) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sub_id_iff {f : ι → X → X} (hy : Tendsto y t.l (𝓝 x)) :
    Defect t k y x (fun i => f i - id) 0 a ↔ Defect t k y x f id a := by
  have h : Defect t k y x (fun _ => id) id 0 := conv cConv_id hy
  constructor
  · exact fun g => by simpa only [sub_add_cancel, zero_add, add_zero] using g.add h
  · exact fun g => by simpa only [sub_self, add_zero] using g.sub h

end Defect

/-! ## Contraction argument for raising the order

Consider finite tables of maps on compact patches, varying continuously in
a compact parameter at each level. Suppose we have uniform convergence to
identity through order `k-1` as the level increases.

To also get convergence in order `k`, it's enough to know the following about
defects in passing from one table (parent) to the next (child): if every lookup
in the parent costs at most two (at moving points limiting to the patch interiors),
then any given entry lookup in the child (limits in the closed patch), if costing
one, in fact costs only 1/2.

Indeed, for every threshold ε > 0, at high enough levels we must have the recurrence:
if top errors ≤ 2B for the parent, they are ≤ B for the child (for B ≥ ε).
Otherwise, take a bad sequence and as weight use the reciprocal of the norm of
an offending top derivative. Then the corresponding child defect of exactly one
would have to be reduced to 1/2.
-/

open Set

section Raise

variable {I A : Type}

def Decays (K : I → Set X) (u : ℕ → A → I → X → X) (k : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ a e x, x ∈ K e → CBound k (u n a e - id) x ε

def Reads (K : I → Set X) (u : ι → I → X → X) (k : ℕ) (t : Gauge ι) : Prop :=
  ∀ e, ∀ x ∈ interior (K e), ∀ y, Tendsto y t.l (𝓝 x) →
    Defect t k y x (fun i => u i e) id 2

def Improves (K : I → Set X) (u : ℕ → A → I → X → X) (k : ℕ) : Prop :=
  ∀ (t : Gauge ℕ) (n : ℕ → ℕ) (a : ℕ → A), Tendsto n t.l atTop →
    Reads K (fun i => u (n i) (a i)) k t →
    ∀ e, ∀ x ∈ K e, ∀ y, Tendsto y t.l (𝓝 x) →
      Defect t k y x (fun i => u (n i + 1) (a i) e) id 1 →
      Defect t k y x (fun i => u (n i + 1) (a i) e) id (1/2)

variable [TopologicalSpace A] {K : I → Set X} {u : ℕ → A → I → X → X}

def Families (K : I → Set X) (u : ℕ → A → I → X → X) (k : ℕ) : Prop :=
  ∀ n a e, CConvOn k (𝓝 a) (K e) (fun b => u n b e) (u n a e)

noncomputable def err (k : ℕ) (g : X → X) (x : X) : ℝ :=
  ‖iteratedFDeriv ℝ k (g - id) x‖

theorem gap_err (v : ι → X → X) :
    gap y x (fun i => v i - id) 0 = fun j i => err j (v i) (y i) := by
  funext j i
  rw [gap, iteratedFDeriv_zero, Pi.zero_apply, dist_zero_right, err]

theorem lookup (fam : Families K u k) (low : Decays K u (k-1))
    {n : ι → ℕ} (hn : Tendsto n t.l atTop) (w : ι → A) (e : I)
    (hy : Tendsto y t.l (𝓝 x)) (hmem : ∀ᶠ i in t.l, y i ∈ K e)
    (ha : 0 ≤ a) (he : ∀ᶠ i in t.l, t.r i * err k (u (n i) (w i) e) (y i) ≤ a) :
    Defect t k y x (fun i => u (n i) (w i) e) id a := by
  apply (Defect.sub_id_iff hy).mp
  refine ⟨contDiffAt_const,
    hmem.mono (fun _ hi => (fam _ _ _ _ hi).contDiffAt.sub contDiffAt_id), ?_⟩
  rw [gap_err]
  refine ⟨fun j hj => Metric.tendsto_nhds.mpr fun ε hε => ?_, ha, _, tendsto_const_nhds, he⟩
  filter_upwards [hmem, hn.eventually (low _ (half_pos hε))] with i hi dec
  rw [Real.dist_0_eq_abs, err, abs_of_nonneg (norm_nonneg _)]
  exact ((dec _ e _ hi).bound j (Nat.le_sub_one_of_lt hj)).trans_lt (half_lt_self hε)

def Holds (K : I → Set X) (u : ℕ → A → I → X → X) (k n : ℕ) (B : ℝ) : Prop :=
  ∀ e a, ∀ x ∈ K e, err k (u n a e) x ≤ B

theorem no_bad (fam : Families K u k) (low : Decays K u (k-1))
    (upgrade : Improves K u k)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (w : ℕ → A) (e : I)
    {y : ℕ → X} (hx : x ∈ K e) (hy : Tendsto y atTop (𝓝 x)) (hmem : ∀ i, y i ∈ K e)
    {ε : ℝ} (hε : 0 < ε) (B : ℕ → ℝ) (hb : ∀ i, ε ≤ B i)
    (parent : ∀ i, Holds K u k (n i) (2 * B i))
    (bad : ∀ i, B i < err k (u (n i + 1) (w i) e) (y i)) : False := by
  let z i := err k (u (n i + 1) (w i) e) (y i)
  have lower (i) : ε ≤ z i := (hb i).trans (bad i).le
  have pos (i) := hε.trans_le (lower i)
  let t : Gauge ℕ :=
    ⟨atTop, fun i => (z i)⁻¹, Eventually.of_forall (fun i => (inv_pos.mpr (pos i)).le),
      ε⁻¹, Eventually.of_forall fun i => (inv_le_inv₀ (pos i) hε).mpr (lower i)⟩
  have one (i) : t.r i * z i = 1 := inv_mul_cancel₀ (pos i).ne'
  have reads : Reads K (fun i => u (n i) (w i)) k t := by
    intro e' x' hx' y' hy'
    have mem := hy'.eventually (mem_interior_iff_mem_nhds.mp hx')
    refine lookup fam low hn w e' hy' mem zero_le_two ?_
    filter_upwards [mem] with i hi
    apply (inv_mul_le_iff₀ (pos i)).mpr
    rw [mul_comm _ 2]
    exact (parent i e' _ _ hi).trans
      (mul_le_mul_of_nonneg_left (bad i).le zero_le_two)
  have child : Defect t k y x (fun i => u (n i + 1) (w i) e) id 1 :=
    lookup fam low ((tendsto_add_atTop_nat 1).comp hn) w e hy (Eventually.of_forall hmem)
      zero_le_one (Eventually.of_forall fun i => (one i).le)
  have bound := ((Defect.sub_id_iff hy).mpr
    (upgrade t n w hn reads e x hx y hy child)).profile.top
  rw [gap_err] at bound
  obtain ⟨_, lim, eventual⟩ := bound.witness
  have : t.l.NeBot := inferInstanceAs (NeBot (atTop : Filter ℕ))
  exact (half_lt_self one_pos).not_ge (ge_of_tendsto lim
    (eventual.mono fun i hi => (one i).ge.trans hi))

variable [Finite I]

theorem halve (hc : ∀ e, IsCompact (K e))
    (fam : Families K u k) (low : Decays K u (k-1)) (upgrade : Improves K u k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B ≥ ε, Holds K u k n (2*B) → Holds K u k (n+1) B := by
  suffices h : ∀ᶠ n in atTop, ∀ e, ∀ B ≥ ε, Holds K u k n (2*B) →
      ∀ a, ∀ x ∈ K e, err k (u (n+1) a e) x ≤ B by
    exact h.mono fun _ hn B hb p e => hn e B hb p
  refine eventually_all.mpr fun e => ?_
  rw [eventually_atTop]
  by_contra! bad
  choose n hn B hb p w y mem bad using bad
  have lim : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨x, hx, φ, mono, hy⟩ := (hc e).tendsto_subseq mem
  exact no_bad fam low upgrade (lim.comp mono.tendsto_atTop) (w ∘ φ) e hx hy
    (fun i => mem (φ i)) hε (B ∘ φ) (fun i => hb (φ i))
    (fun i => p (φ i)) (fun i => bad (φ i))

variable [CompactSpace A]

theorem bounded (hc : ∀ e, IsCompact (K e)) (fam : Families K u k) (n : ℕ) :
    ∀ᶠ B in atTop, Holds K u k n B := by
  refine eventually_all.mpr fun e => ?_
  have cont : ContinuousOn (fun z => err k (u n z.1 e) z.2) (univ ×ˢ K e) := by
    rintro ⟨a, x⟩ ⟨-, hx⟩
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, nhds_prod_eq]
    exact (((fam n a e x hx).sub cConv_id).tendsto_iteratedFDeriv k le_rfl).norm
  obtain ⟨B, hb⟩ := (isCompact_univ.prod (hc e)).bddAbove_image cont
  filter_upwards [eventually_ge_atTop B] with z hz a x hx
  exact (hb ⟨(a, x), ⟨trivial, hx⟩, rfl⟩).trans hz

theorem recurrence {P : ℕ → ℝ → Prop} {ε : ℝ} (hε : 0 < ε)
    (start : ∀ n, ∀ᶠ B in atTop, P n B)
    (step : ∀ᶠ n in atTop, ∀ B ≥ ε, P n (2*B) → P (n+1) B) :
    ∀ᶠ n in atTop, P n ε := by
  obtain ⟨n, step⟩ := eventually_atTop.mp step
  have aux (m : ℕ) : ∀ B ≥ ε, P n (2^m * B) → P (m+n) B := by
    induction m with
    | zero =>
      intro B _
      rw [pow_zero, one_mul, zero_add]
      exact id
    | succ m ih =>
      intro B hb
      rw [pow_succ, mul_assoc, Nat.succ_add]
      have hb' := hb.trans (le_mul_of_one_le_left (hε.le.trans hb) one_le_two)
      exact fun h => step _ (Nat.le_add_left ..) _ hb (ih _ hb' h)
  rw [← map_add_atTop_eq_nat n, eventually_map]
  exact (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hε).eventually
    (start n)).mono fun m => aux m ε le_rfl

/-- Raise convergence to the next order. -/
theorem raise (hc : ∀ e, IsCompact (K e))
    (fam : Families K u k) (low : Decays K u (k-1)) (upgrade : Improves K u k) :
    Decays K u k := by
  intro ε hε
  have top := recurrence hε (bounded hc fam) (halve hc fam low upgrade hε)
  filter_upwards [low ε hε, top] with n low high a e x hx
  refine ⟨(fam n a e x hx).contDiffAt.sub contDiffAt_id, fun j hj => ?_⟩
  rcases hj.eq_or_lt with rfl | hj
  · exact high e a x hx
  · exact (low a e x hx).bound j (Nat.le_sub_one_of_lt hj)

end Raise
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.High

/-! ## Application to reproduction -/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
open Set Filter FinOrder
open scoped Topology FastNormed OAI.MathematicalPhysics.NewtonianGravity.Two.Fast
variable {d : ℕ} {m : Machine d}

namespace High

variable {j : ℕ} {ι : Type} {t : Gauge ι}

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {x : X} {y : ι → X} {f g h : ι → X → X} {a b : ℝ}

theorem unit_cost (hb : 0 ≤ b) : b * ‖fderiv ℝ id x‖^j ≤ b := by
  rw [fderiv_id]
  exact mul_le_of_le_one_right hb (pow_le_one₀ (norm_nonneg _) ContinuousLinearMap.norm_id_le)

theorem combine (hj : 2 ≤ j) (hf : Defect t j y x f id a)
    (hg : Defect t j (fun i => f i (y i)) x g id b) :
    Defect t j y x (fun i => g i ∘ f i) id (b+a) := by
  refine (hf.post hj hg).mono (add_le_add (unit_cost hg.profile.top.nonneg) ?_)
  rw [fderiv_id]
  exact mul_le_of_le_one_right hf.profile.top.nonneg ContinuousLinearMap.norm_id_le

/-- A way of dealing with inverse steps: in `g ∘ h = f`, if `g` and `f`
have small defect cost, and `h` already has some bound, recover a small
cost for `h`. -/
theorem recover (hj : 2 ≤ j) (hf : Defect t j y x f id a)
    (hh : Defect t j y x h id 1)
    (hg : Defect t j (fun i => h i (y i)) x g id b)
    (eq : ∀ i, g i ∘ h i = f i) :
    Defect t j y x h id (a+b) := by
  -- `(g-id) ∘ h = f-h`; the factor on `h`'s cost is zero!
  have val := hh.value (one_le_two.trans hj)
  have hh' := hh.post hj ((Defect.sub_id_iff val).mpr hg)
  have eq' : (fun i => f i - (g i - id) ∘ h i) = h := by
    funext i z
    rw [← eq]
    exact sub_sub_cancel _ _
  rw [fderiv_zero, Pi.zero_apply, norm_zero, mul_zero, add_zero, Function.comp_id] at hh'
  have done := hf.sub (hh'.mono (unit_cost hg.profile.top.nonneg))
  rwa [eq', sub_zero] at done

theorem conj (hj : 2 ≤ j) (hy : Tendsto y t.l (𝓝 x)) {p : X ≃ X}
    (hp : ContDiffAt ℝ j p x) (hp' : ContDiffAt ℝ j p.symm (p x))
    (hf : Tendsto (fun i => p (y i)) t.l (𝓝 (p x)) →
      Defect t j (fun i => p (y i)) (p x) f id a) :
    Defect t j y x (fun i => p.symm ∘ (f i ∘ p)) id
      (a * ‖fderiv ℝ p x‖^j * ‖fderiv ℝ p.symm (p x)‖) := by
  have fix := Defect.fixed (t := t) hp hy
  have left := fix.post hj (hf (fix.value (one_le_two.trans hj)))
  rw [zero_mul, add_zero, Function.id_comp] at left
  have out := left.post hj (Defect.fixed hp' (left.value (one_le_two.trans hj)))
  rwa [zero_mul, zero_add, Equiv.symm_comp_self] at out
end

/-! ### Script estimate -/

variable {s : Scheme m} {U : ι → Table m} {x : PC d} {p : Problem d}
  {door : Door d} {k : ℕ} {M R θ N ρ τ : ℝ}

def patches (e : m.Edge) := e.K

structure Boot (s : Scheme m) (p : Problem d) (door : Door d) (k j : ℕ)
    (M R θ N ρ τ : ℝ) : Prop extends Contract.Tuned s p door k M R θ N ρ τ where
  thin : ρ^k * M^10 ≤ 1
  mate_le : ‖mate d‖ ≤ M
  hj : 2 ≤ j
  high : k ≤ j

def Cost (s : Scheme m) (t : Gauge ι) (j : ℕ) (U : ι → Table m) (x : PC d)
    (b : ℝ) (v : Move m) : Prop :=
  ∀ y, Tendsto y t.l (𝓝 x) → Defect t j y x (fun i => ⇑(s.move (U i) v)) id b

def rate (M ρ : ℝ) (k : ℕ) := 2 * ρ^k * M^3

theorem cost_run (hj : 2 ≤ j) {b : ℝ} {l : List (Move m)}
    (hc : ∀ v ∈ l, Cost s t j U x b v) :
    ∀ y, Tendsto y t.l (𝓝 x) →
      Defect t j y x (fun i => ⇑(run (s.move (U i)) l)) id (l.length * b) := by
  induction l with
  | nil =>
    intro y hy
    rw [List.length_nil, Nat.cast_zero, zero_mul]
    exact Defect.fixed contDiffAt_id hy
  | cons v l ih =>
    intro y hy
    obtain ⟨hv, hc⟩ := List.forall_mem_cons.mp hc
    have hv := hv y hy
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h := combine hj hv (ih hc _ (hv.value (one_le_two.trans hj)))
    exact h

namespace Boot

variable (h : Boot s p door k j M R θ N ρ τ)
    (read : Reads patches (fun i e => ⇑(U i e)) j t)
    (factor : Tendsto (fun i => s.factor (U i)) t.l (𝓝 1))

include h

theorem rate_nn : 0 ≤ rate M ρ k :=
  mul_nonneg (mul_nonneg zero_le_two (pow_nonneg h.positive.le _)) (pow_nonneg h.pos.le _)

theorem budget : 4 * M * rate M ρ k ≤ 1/2 := by
  have nn := pow_nonneg h.positive.le k
  unfold rate
  est [h.thin, h.radix, nn]

include read in
theorem cost_read {K : Set (PC d)} {r : Read m} (hx : x ∈ K)
    (info : Contract.ReadInfo k M ρ K r) :
    Cost s t j U x (rate M ρ k) (.read r false) := by
  intro y hy
  have c := conj h.hj hy
    (info.chart.ratio.analytic.contDiffAt.of_le le_top)
    (info.chart.symm.ratio.analytic.contDiffAt.of_le le_top)
    (read r.edge _ (info.inside hx) _)
  refine c.mono ?_
  have small := (info.bound x hx).norm_fderiv_le (Nat.succ_pos k)
  rw [fderiv_sub_const] at small
  have one : ρ ≤ 1 := h.quarter.le.trans (by norm_num)
  have pow := (pow_le_pow_left₀ (norm_nonneg _) small j).trans
    (pow_le_pow_of_le_one h.positive.le one h.high)
  have inv : ‖fderiv ℝ r.before.symm (r.before x)‖ ≤ M^3 := by
    rw [adjoint_formula info.chart.ratio, inv_inv, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    rw [pow_succ M 2]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact ((mate d).le_of_opNorm_le h.mate_le (fderiv ℝ r.before x)).trans
      (mul_le_of_le_one_right h.pos.le (small.trans one))
  exact mul_le_mul (mul_le_mul_of_nonneg_left pow zero_le_two) inv (norm_nonneg _)
    (mul_nonneg zero_le_two (pow_nonneg h.positive.le _))

include factor in
theorem cost_inflate {φ : PC d ≃ PC d} (hp : Contract.Chart φ 1) :
    Cost s t j U x (rate M ρ k) (.inflate φ false) := by
  have scale : CConv j t.l (φ x) (fun i => ⇑(dil (s.factor (U i)))) id := by
    refine ((cConv_const factor).smul cConv_id).congr ?_
      (Eventually.of_forall fun _ => (one_smul _ _).symm)
    filter_upwards [tendsto_fst.eventually (factor.eventually (compl_singleton_mem_nhds one_ne_zero))]
      with z hz using dil_apply hz _
  intro y hy
  have c := conj h.hj hy
    (hp.ratio.analytic.contDiffAt.of_le le_top)
    (hp.symm.ratio.analytic.contDiffAt.of_le le_top)
    (Defect.conv scale)
  rw [zero_mul, zero_mul] at c
  exact c.mono h.rate_nn

def lhs (s : Scheme m) (e : m.Edge) :=
  s.correct e.src ++ insertions (s.reads e)

def rhs (s : Scheme m) (e : m.Edge) :=
  (s.correct e.tgt).map (Move.pre e.G)

variable (e : m.Edge) (hx : x ∈ e.K)

/-- Script identity, written with only forward moves. -/
theorem step_eq (T : Table m) :
    (s.step T e).trans (run (s.move T) (rhs s e)) = run (s.move T) (lhs s e) := by
  have eq : run (s.move T) (lhs s e ++ undo (rhs s e)) = s.step T e :=
    h.run_script T e false
  rw [← eq, run_append, Scheme.run_undo, Equiv.trans_assoc, Equiv.symm_trans_self]
  rfl

theorem total :
    (lhs s e).length * rate M ρ k + (rhs s e).length * rate M ρ k ≤ 1/2 := by
  have len : ((lhs s e ++ undo (rhs s e)).length : ℝ) ≤ 4*M := h.script_length e false
  rw [List.length_append, undo, List.length_map, List.length_reverse, Nat.cast_add] at len
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right len h.rate_nn).trans h.budget

include read factor hx

theorem left : ∀ v ∈ lhs s e, Cost s t j U x (rate M ρ k) v := by
  rw [lhs, List.forall_mem_append, Scheme.correct, List.forall_mem_cons,
    insertions, List.forall_mem_map, insertions, List.forall_mem_map]
  exact ⟨⟨h.cost_inflate factor Contract.Chart.refl,
      fun _ hr => h.cost_read read hx (h.at_source (h.subset_disk e) _ _ hr)⟩,
    fun _ hr => h.cost_read read hx (h.through e _ hr)⟩

theorem right : ∀ v ∈ rhs s e, Cost s t j U x (rate M ρ k) v := by
  rw [rhs, List.forall_mem_map, Scheme.correct, List.forall_mem_cons,
    insertions, List.forall_mem_map]
  exact ⟨h.cost_inflate factor (Contract.chart_G e),
    fun _ hr => h.cost_read read hx (h.at_target e _ hr)⟩

theorem improve {y : ι → PC d} (hy : Tendsto y t.l (𝓝 x))
    (child : Defect t j y x (fun i => ⇑(s.step (U i) e)) id 1) :
    Defect t j y x (fun i => ⇑(s.step (U i) e)) id (1/2) :=
  (recover h.hj
    (cost_run h.hj (h.left read factor e hx) _ hy)
    child
    (cost_run h.hj (h.right read factor e hx) _ (child.value (one_le_two.trans h.hj)))
    (fun i => congrArg Equiv.toFun (h.step_eq e (U i)))
  ).mono (h.total e)

end Boot

/-! ### Families at each level -/

section
variable {A : Type} [TopologicalSpace A]

def entries (s : Scheme m) (T : A → Table m) (n : ℕ) (a : A) (e : m.Edge) :=
  ⇑(s.level (T a) n e)

theorem families (hj : 1 ≤ j) (hp : Plan s p door M) (T : A → Table m)
    (safe : ∀ a n, Safe s door M θ (s.level (T a) n) j)
    (root : ∀ a e, CConvOn j (𝓝 a) (patches e) (fun b => ⇑(T b e)) (T a e)) :
    Families patches (entries s T) j := by
  intro n a
  induction n with
  | zero => exact root a
  | succ n ih =>
    let q : Trial A := ⟨j, hj, 𝓝 a, fun _ => 0, True⟩
    let V : Node A → Table m := fun i =>
      s.level (T ((i.map Prod.fst).getD a)) n
    have hs : Secure s door M θ (V none) j :=
      ⟨safe a n, by
        change Lands (s.step (s.level (T a) n))
        rw [← Scheme.level_succ]
        exact (safe a (n+1)).actual_in⟩
    have checks : Checks q V := by
      refine checks_of (Eventually.of_forall fun _ => (safe _ n).regular) ?_
      exact fun e x hx => ⟨fun _ => ih e x (interior_subset hx), 0,
        by dsimp [q]; simp only [zero_smul]; exact cConv_zero, fun _ => rfl⟩
    intro e x hx
    simp only [entries, Scheme.level_succ]
    exact (hp.step hs checks e x hx).conv false

end

end High

open High

/-- Convergence through every available higher order. -/
public theorem higher {s : Scheme m} {p : Problem d} {door : Door d}
    {k D : ℕ} {M R θ N ρ τ η C : ℝ}
    (hk : 2 ≤ k) (hD : 0 < D) (hmate : ‖mate d‖ ≤ M)
    (h : Contract.Tuned s p door k M R θ N ρ τ) (thin : ρ^k * M^10 ≤ 1)
    (hη : 0 < η) (through : Through s door M θ k D η C) :
    s.Higher k η := by
  intro j hj A _ _ T root regular conv
  have fam := families (h.order.trans hj) ⟨h.toPlanned, h.valid, h.door⟩ T
    (fun a => through.smooth (root a) j hj (regular a)) conv
  have limit : Tendsto (fun n : ℕ => C * η * (M⁻¹ ^ n)^D) atTop (𝓝 0) := by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr h.pos).le
      (inv_lt_one_of_one_lt₀ (one_lt_two.trans_le h.radix))
    simpa only [zero_pow hD.ne', mul_zero] using (t.pow D).const_mul (C * η)
  have err (a : A) := through.error (root a) hη.le le_rfl
  have base : Decays patches (entries s T) (k-1) := by
    intro ε hε
    filter_upwards [limit.eventually (ge_mem_nhds hε)] with n hn a e x hx
    exact ((err a n).bound (.entry e) x hx).mono hn
  have upgrade (l) (hl : k ≤ l) : Improves patches (entries s T) l := by
    intro t n a hn read e x hx y hy child
    let U i := s.level (T (a i)) (n i)
    have factor : Tendsto (fun i => s.factor (U i)) t.l (𝓝 1) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [hn.eventually (limit.eventually (gt_mem_nhds hε))] with i hi
      rw [Real.dist_eq, ← s.factor_nominal]
      exact (err _ _).factor.trans_lt hi
    have boot : Boot s p door k l M R θ N ρ τ := ⟨h, thin, hmate, hk.trans hl, hl⟩
    simp only [entries, Scheme.level_succ] at child ⊢
    exact boot.improve (U := U) read factor e hx hy child
  have step (l) (hl : k-1 ≤ l) (hj : l ≤ j) : Decays patches (entries s T) l := by
    induction l, hl using Nat.le_induction with
    | base => exact base
    | succ n hl ih =>
      have := h.enlarges.finite_edge
      exact raise h.compact (fun i a e x hx => (fam i a e x hx).of_le (Nat.cast_le.mpr hj))
        (ih ((Nat.le_succ n).trans hj)) (upgrade _ (by omega))
  exact step j ((Nat.sub_le k 1).trans hj) le_rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
