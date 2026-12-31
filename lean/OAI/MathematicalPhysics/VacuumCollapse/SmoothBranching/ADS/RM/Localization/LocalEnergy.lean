module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Localization.LocalTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoTools

/-!
# Sobolev localization: energy induction

Continuing LocalSobAPI. We do one argument for spatial, spacetime
and time-only Sobolev exponents, and simultaneously for one patch or any
finite atlas of controlled overlap. No losses on the period or number
of patches. Positive integer bounds in both directions by the exact
change of frame, then duality and interpolation.

Then finish with vector fields (including half-density momenta)
and assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Localization

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped FastInstances.Normed
open Filter MeasureTheory

open Set Matrix
open scoped Topology

open SmoothBranching.Extensions
open Micro

variable {n : ℕ} {I J : Type}

variable {σ : Type} {d : Page}

/-! ## Column stacks -/

/-- A family of operators with common domain, as one operator. -/
def tower (P : σ → MatOp I J) : MatOp I (J × σ) :=
  ⟨fun k i => (P k.2).get k.1 i⟩

lemma pr_tower (P : σ → MatOp I J) (l) : MatOp.pr l ⊚ tower P = P l := by
  ext
  rw [MatOp.pr_mul_get]; rfl

lemma pr_tower_ap (P : σ → MatOp I J) (l) (x : Arr I) :
    pr l (tower P x) = P l x := by
  rw [← pr_tower P l, (MatOp.RowFin.pr l).mul_ap, MatOp.run_pr]

lemma tower_l2 [Fintype σ] {P : σ → MatOp I J} {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ i x, Fits 1 x → Fits 1 (P i x))
    (h : MBd 1 1 (∑ i, (P i)† ⊚ P i) (A ^ 2)) : MBd 1 1 (tower P) A := by
  apply MBd.of_test
  intro x hx h1
  have hs' (i) : Fits 1 (pr i (tower P x)) := by
    rw [pr_tower_ap]; exact hs i x h1.fits
  have hy : Fits 1 (tower P x) := (Ball.of_pr (fun i => (hs' i).self)).fits
  have hy' : Fits (1 : Wt (J × σ))⁻¹ (tower P x) := by rw [inv_one]; exact hy
  refine hy.ball_iff_wpair.mpr ⟨hA, ?_⟩
  have le := h1.pair_le_one (h.ap h1)
  rw [mul_one, one_mul, MatOp.sum_ap, pair_sum_right] at le
  rw [wpair_one, Fits.pair_sum_pr (w := 1) hy' hy]
  apply (Complex.re_le_norm _).trans
  simpa only [pr_tower_ap, MatOp.pair_finSupp hx, MatOp.mul_ap_finSupp hx] using le

/-- Pullback stack for a finite family of charts. -/
def stack [Period] (s : σ → d.Chart) (a : σ → d.Vec → ℝ) :
    MatOp (d.Idx × I) ((Λ d.dim × I) × σ) :=
  tower fun l => pull (s l) (a l)

lemma exists_rep [BaseAPI] [Period] [Fintype I] {x : d.Field I} (hx : Fits 1 x) :
    ∃ f, d.Rep x f := by
  cases d
  · exact ⟨_, SRep.to_fn hx⟩
  · exact ⟨_, CRep.to_fn hx⟩

lemma mbd_sop [BaseAPI] [Period] [Fintype I] {f : d.M → ℂ} (hf : Continuous f)
    {A} (h : ∀ p, ‖f p‖ ≤ A) : MBd 1 1 (d.waves.sop (I := I) f) A := by
  cases d
  · exact mbd_sscalarOp hf.aestronglyMeasurable (.of_forall h)
  · exact mbd_scalarOp hf.aestronglyMeasurable (.of_forall h)

/-- Square overlap hypothesis, measured on the weights themselves. -/
structure Overlap [Period] [Fintype σ] (s : σ → d.Chart) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  bound {a : σ → d.Vec → ℝ} {A : ℝ} (hs : ∀ l, InCube (a l)) (ha : ∀ l x, ‖a l x‖ ≤ A) (p : d.M) :
    ∑ l, d.weight (s l) (a l) p ^ 2 ≤ (D * A) ^ 2

lemma stack_l2 [Period] [BaseAPI] [LocalGeoAPI] [Fintype I] [Fintype σ] [Nonempty σ]
    {s : σ → d.Chart} {D} (hs : Overlap s D) {a : σ → d.Vec → ℝ} {A}
    (hc : ∀ l, CubeCut (a l)) (ha : ∀ l x, ‖a l x‖ ≤ A) :
    MBd 1 1 (stack (I := I) s a) (D * A) := by
  refine tower_l2 (mul_nonneg hs.nonneg ((norm_nonneg _).trans (ha (Classical.ofNonempty) 0))) ?_ ?_
  · intro l x hx
    obtain ⟨_,hf⟩ := exists_rep (d := d) hx
    exact tor_fits (rep_pull _ (hc l) hf)
  · simp_rw [dag_pull _ (hc _) (hc _), ← sq]
    rw [← map_sum]
    refine mbd_sop ?_ (fun p => ?_)
    · change Continuous (fun x => (_ : d.M → ℂ) x)
      simp only [Finset.sum_apply]
      exact continuous_finsetSum _ fun l _ => cont_cplx
        ((d.continuous_weight _ (hc l).supp (hc l).continuous).pow _)
    rw [Finset.sum_apply, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    exact hs.bound (fun l => (hc l).supp) ha p

/-! ## Energies and directions -/

variable {κ : Type}

lemma energy_pointwise [Fintype κ] {z w : Wt I} {D : κ → MatOp I I}
    (e : ∀ (u : Arr I) i, (z i * ‖u i‖) ^ 2 =
        (w i * ‖u i‖) ^ 2 + ∑ j, (w i * ‖D j u i‖) ^ 2) :
    Energy z w D := by
  have forward {u} (hu : Fits z u) : Fits w u ∧ ∀ j, Fits w (D j u) := by
    constructor
    · refine fits_iff.mpr (.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) hu.summable_sq)
      rw [e]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · intro j
      refine fits_iff.mpr (.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) hu.summable_sq)
      rw [e]
      apply le_trans _ (le_add_of_nonneg_left (sq_nonneg _))
      exact Finset.single_le_sum (f := fun j => (w i * ‖D j u i‖) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have back {u} (h : Fits w u ∧ ∀ j, Fits w (D j u)) :
      HasSum (fun i => (z i * ‖u i‖) ^ 2) (wnorm w u ^ 2 + ∑ j, wnorm w (D j u) ^ 2) := by
    rw [funext (e u)]
    exact h.1.energy.add (hasSum_sum fun j _ => (h.2 j).energy)
  exact ⟨fun _ => ⟨forward, fun h => fits_iff.mpr (back h).summable⟩,
    fun hu => hu.energy.unique (back (forward hu))⟩

def tdiffValue (j : Fin n) (k : Λ n) : ℂ := Complex.I * Micro.freq k j

def stackDiff (j : Fin n) : MatOp ((Λ n × I) × σ) ((Λ n × I) × σ) :=
  MatOp.diag (fun k => tdiffValue j k.1.1)

inductive Span : Page → Type
 | total {d : Page} : Span d
 | time : Span .cyl

namespace Span

def globalSob [Period] : {d : Page} → Span d → SobWt (d.Idx × I)
  | .space, .total => spat
  | .cyl, .total => full
  | _, .time => temp

def torSob : {d : Page} → Span d → SobWt (Λ d.dim × I)
  | _, .total => ⟨fun k => brk (Micro.freq k.1), fun _ => one_le_brk _⟩
  | _, .time => ⟨fun k => br (Micro.freq k.1 0), fun _ => one_le_br _⟩

def Dir : {d : Page} → Span d → Type
  | d, .total => Fin d.dim
  | _, .time => Unit

instance : {d : Page} → (m : Span d) → Fintype m.Dir
  | d, .total => inferInstanceAs (Fintype (Fin d.dim))
  | _, .time => inferInstanceAs (Fintype Unit)

def index : {d : Page} → (m : Span d) → m.Dir → Fin d.dim
  | _, .total => id
  | _, .time => fun _ => 0

variable (m : Span d)

lemma index_inj : Function.Injective m.index := by
  cases m with
  | total => exact Function.injective_id
  | time => intro x y _; cases x; cases y; rfl

lemma block (s : d.Chart) (x : d.Vec) (i : m.Dir) {j} (hj : j ∉ range m.index) :
    d.cot s x (m.index i) j = 0 ∧ d.freq s x (m.index i) j = 0 := by
  cases m with
  | total => exact (hj ⟨j,rfl⟩).elim
  | time =>
    change Fin 4 at j
    cases j using Fin.cases
    · exact (hj ⟨i,rfl⟩).elim
    · rename_i j
      have h (a B) : Patch.block a B 0 j.succ = 0 := by
        rw [Patch.block, of_apply, vecT_zero, vecT_succ]; rfl
      exact ⟨h _ _, h _ _⟩

lemma energy_global [Period] [BaseAPI] (r : ℝ) : Energy
    (m.globalSob (I := I) (r+1)) (m.globalSob r) (fun i => frame d (m.index i)) := by
  cases m with
  | total =>
    cases d
    · exact energy_spat r
    · exact energy_full r
  | time => exact energy_temp r

lemma freq_tor (k : Λ d.dim × I) :
    m.torSob.freq k ^ 2 = 1 + ∑ i, Micro.freq k.1 (m.index i) ^ 2 := by
  cases m with
  | total => exact brk_sq _
  | time =>
    change br _ ^ 2 = 1 + ∑ _i : Unit, Micro.freq k.1 0 ^ 2
    rw [br_sq, Fintype.sum_unique]

lemma energy_tor (r : ℝ) :
    Energy (m.torSob.fiber (r+1) : Wt ((Λ d.dim × I) × σ)) (m.torSob.fiber r)
      (fun j => stackDiff (m.index j)) := by
  apply energy_pointwise
  rintro u ⟨k,l⟩
  change (m.torSob (r+1) k * ‖u (k,l)‖) ^ 2 = (m.torSob r k * ‖u (k,l)‖) ^ 2 +
    ∑ j, (m.torSob r k * ‖stackDiff (m.index j) u (k,l)‖) ^ 2
  rw [add_comm r, m.torSob.add, Wt.mul_apply, m.torSob.one,
    mul_assoc, mul_pow, m.freq_tor, add_mul, one_mul, Finset.sum_mul]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [stackDiff, MatOp.diag_ap, norm_mul, mul_left_comm (m.torSob r k) ‖tdiffValue ..‖,
    tdiffValue, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs]

end Span

/-! ## Stack differentiation -/

section

variable [Period]

lemma stack_get (s : σ → d.Chart) (a) (q l k) :
    (stack (I := I) s a).get (q,l) k = (pull (s l) (a l)).get q k := rfl

lemma stack_mul_get (s : σ → d.Chart) (a) (P : MatOp J (d.Idx × I)) (q l k) :
    (stack s a ⊚ P).get (q,l) k = (pull (s l) (a l) ⊚ P).get q k := by
  rw [← MatOp.pr_mul_get, ← (MatOp.RowFin.pr l).mul_assoc, stack, pr_tower]

lemma diff_stack_get (s : σ → d.Chart) (a) (j q l k) :
    (stackDiff j ⊚ stack (I := I) s a).get (q,l) k =
      (torDiffOp j ⊚ pull (s l) (a l)).get q k := by
  rw [stackDiff, torDiffOp_eq, MatOp.diag_mul_get, MatOp.diag_mul_get]; rfl

lemma pull_zero (s : d.Chart) : pull (I := I) s 0 = 0 := by
  apply MatOp.ext
  intro q k
  change analyze (pullFn s 0 (d.waves.mode k.1)) _ * _ = 0
  rw [show pullFn s 0 (d.waves.mode k.1) = 0 from funext fun _ => by
    rw [pullFn, Pi.zero_apply, zero_mul, zero_smul]; rfl]
  rw [map_zero, Pi.zero_apply, zero_mul]

variable [BaseAPI] [LocalGeoAPI] [Fintype I] (m : Span d) (s : σ → d.Chart) {a : σ → d.Vec → ℝ}
    (hs : ∀ l, InCube (a l)) (ha : ∀ l, ContDiff ℝ 1 (a l))

include hs ha

lemma diff_stack (j : m.Dir) :
    stackDiff (m.index j) ⊚ stack (I := I) s a =
      (∑ i, stack s (fun l => viaCot (s l) (m.index j) (m.index i) (a l)) ⊚ frame d (m.index i)) +
      stack s (fun l => cut (s l) (m.index j) (a l)) := by
  apply MatOp.ext
  rintro ⟨q,l⟩ k
  rw [diff_stack_get, diff_pull _ (hs _) (ha _), MatOp.add_get, MatOp.add_get, stack_get,
    MatOp.sum_get, MatOp.sum_get, add_left_inj]
  symm
  apply Fintype.sum_of_injective m.index m.index_inj
  · intro i hi
    have e : viaCot (s l) (m.index j) i (a l) = 0 :=
      funext fun x => by rw [viaCot, (m.block _ _ _ hi).1, mul_zero]; rfl
    rw [e, pull_zero, MatOp.zero_mul]; rfl
  · intro i; rw [stack_mul_get]

lemma stack_frame (i : m.Dir) :
    stack (I := I) s a ⊚ frame d (m.index i) =
      ∑ j, (stackDiff (m.index j) ⊚
          stack s (fun l => viaFreq (s l) (m.index i) (m.index j) (a l)) -
        stack s (fun l => viaFreq (s l) (m.index i) (m.index j)
          (cut' (s l) (m.index j) (a l)))) := by
  apply MatOp.ext
  rintro ⟨q,l⟩ k
  rw [stack_mul_get, pull_frame _ (hs _) (ha _), MatOp.sum_get, MatOp.sum_get]
  symm
  apply Fintype.sum_of_injective m.index m.index_inj
  · intro j hj
    have e (b) : viaFreq (s l) (m.index i) j b = 0 :=
      funext fun x => by rw [viaFreq, (m.block _ _ _ hj).2, mul_zero]; rfl
    rw [e,e,pull_zero,MatOp.mul_zero,sub_zero]; rfl
  · intro j; rw [MatOp.sub_get, diff_stack_get, stack_get, MatOp.sub_get]

end

lemma dag_stackDiff (j : Fin n) :
    (stackDiff (I := I) (σ := σ) j)† = -stackDiff j := by
  rw [stackDiff, MatOp.dag_diag, ← map_neg]
  apply congrArg
  funext k
  change conj (tdiffValue j k.1.1) = -tdiffValue j k.1.1
  rw [tdiffValue, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-! ## The finite cutoff family for a single energy step -/

inductive Move (d : Page)
  | stay
  | forward (j i : Fin d.dim)
  | back (i j : Fin d.dim)
  | edge (j : Fin d.dim)
  | edge' (j : Fin d.dim)
  | corner (i j : Fin d.dim)
  deriving Fintype

def Move.act (m : Move d) (s : d.Chart) (a : d.Vec → ℝ) : d.Vec → ℝ :=
  match m with
  | .stay => a
  | .forward j i => viaCot s j i a
  | .back i j => viaFreq s i j a
  | .edge j => cut s j a
  | .edge' j => cut' s j a
  | .corner i j => viaFreq s i j (cut' s j a)

lemma Move.supp (m : Move d) (s : d.Chart) {a : d.Vec → ℝ} {r}
    (ha : ∀ y, r < ‖y‖ → a y = 0) : ∀ y, r < ‖y‖ → m.act s a y = 0 := by
  intro y hy
  have ev := off_eventually ha hy
  cases m with
  | stay => exact ha y hy
  | forward j i => rw [act, viaCot, ha y hy, zero_mul]
  | back i j => rw [act, viaFreq, ha y hy, zero_mul]
  | edge j => exact cut_zero s ev j
  | edge' j => exact cut'_zero s ev j
  | corner i j => rw [act, viaFreq, cut'_zero s ev, zero_mul]

section
variable {b : Budget} {A : Hy ℝ} {a : Hy (d.Vec → ℝ)} {x : Hy d.Vec} {k : ℕ}

lemma jet_mul_one (ha : JetAt b k A a x) {g : Hy (d.Vec → ℝ)} (hg : JetAt b k 1 g x) :
    JetAt b k A (fun y => a y * g y) x := by
  simpa only [mul_one] using ha.mul hg (.const k)

lemma jet_entry {g : Hy (d.Vec → Mat d.dim d.dim)} (hg : JetAt b k 1 g x) (i j) :
    JetAt b k 1 (fun y => g y i j) x :=
  hg.map (entryLinearMap ℝ ℝ i j).toContinuousLinearMap

variable [LocalGeoAPI]

lemma Move.jet (m : Move d) (s : Hy d.Chart) (hs : Ev (InCube a)) (ha : JetAt b (k+1) A a x) :
    JetAt b k A (m.act s a) x := by
  by_cases hx : Ev (‖x‖ ≤ 25/64)
  case neg =>
    apply JetAt.zero.congr
    filter_upwards [ev_not.mpr hx, hs] with _ hx hs
    exact off_eventually (m.supp s hs) (lt_of_not_ge hx)
  have hc (j) : JetAt b k A (cut s j a) x := by
    have h : JetAt b (k+1) A (a * d.half s) x :=
      jet_mul_one ha (d.jet_half s b hx (k+1))
    apply (jet_mul_one (h.pd j) (d.jet_half_inv s b hx k)).congr
    exact .of_forall (Eventually.of_forall fun _ => div_eq_mul_inv ..)
  have hc' (j) : JetAt b k A (cut' s j a) x := by
    apply (((ha.pd j).add (ha.pd j)).sub (hc j)).congr
    exact .of_forall (Eventually.of_forall fun _ => congrArg (· - _) (two_mul _))
  have hk : JetAt b k A a x := ha.of_le (.of_forall (Nat.le_succ k))
  have hf := d.jet_freq s b hx k
  cases m with
  | stay => exact hk
  | forward j i => exact jet_mul_one hk (jet_entry (d.jet_cot s b hx k) j i)
  | back i j => exact jet_mul_one hk (jet_entry hf i j)
  | edge j => exact hc j
  | edge' j => exact hc' j
  | corner i j => exact jet_mul_one (hc' j) (jet_entry hf i j)

lemma Move.bump (m : Move d) (s : Hy d.Chart) (ha : Bump b A a) : Bump b A (m.act s a) where
  supp := by
    obtain ⟨r,hr,h⟩ := ha.supp
    refine ⟨r,hr,?_⟩
    filter_upwards [h] with _ hi
    exact m.supp _ hi
  jet x k := m.jet s ha.inCube (ha.jet x (k+1))

end

structure Tame (k : ℕ) (A : ℝ) (a : V n → ℝ) : Prop where
  supp : InCube a
  point (x) : ContDiffAt ℝ k a x ∧ jnorm k a x ≤ A

namespace Tame

variable {k : ℕ} {A : ℝ} {a : V n → ℝ}

lemma cd (h : Tame k A a) : ContDiff ℝ k a :=
  contDiff_iff_contDiffAt.mpr fun x => (h.point x).1

lemma mono (h : Tame k A a) {B} (hab : A ≤ B) : Tame k B a :=
  ⟨h.supp, fun x => ⟨(h.point x).1, (h.point x).2.trans hab⟩⟩

lemma value (h : Tame k A a) (x) : ‖a x‖ ≤ A :=
  (norm_le_jnorm ..).trans (h.point x).2

lemma nonneg (h : Tame k A a) : 0 ≤ A := (norm_nonneg _).trans (h.value 0)

end Tame

lemma Move.tame [LocalGeoAPI] (m : Move d) (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ A a, Tame (k+1) A a → ∀ s, Tame k (C*A) (m.act s a) := by
  obtain ⟨C,_,hc,h⟩ := jetAt_uniform (α := d.Chart × ℝ × (d.Vec → ℝ) × d.Vec)
    Budget.base (fun q => Tame (k+1) q.2.1 q.2.2.1) (fun _ => k) (fun q => q.2.1)
    (fun q => m.act q.1 q.2.2.1) (fun q => q.2.2.2) (fun q h => by
      refine m.jet q.1 ?_ (JetAt.of_bound (.refl _) ?_)
      · filter_upwards [h] with _ h; exact h.supp
      · filter_upwards [h] with _ h; exact h.point _)
  obtain ⟨i,hc,h⟩ := (hc.and h).exists
  refine ⟨@C i, hc, fun A a ha s => ⟨m.supp s ha.supp,fun x => ?_⟩⟩
  rw [← abs_of_nonneg ha.nonneg]
  exact h (s,A,a,x) ha

lemma all_tame [LocalGeoAPI] (d : Page) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ A a, Tame (k+1) A a → ∀ (m : Move d) s, Tame k (C*A) (m.act s a) := by
  choose C hc h using fun m : Move d => m.tame k
  refine ⟨∑ m, C m, Finset.sum_nonneg (fun m _ => (hc m).le), fun A a ha m s => ?_⟩
  exact (h m A a ha s).mono (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun m _ => (hc m).le) (Finset.mem_univ m)) ha.nonneg)

/-! ## The energy induction -/

def stepCost (κ : Type) [Fintype κ] : ℝ :=
  Real.sqrt (1 + Fintype.card κ * (1 + 2 * (Fintype.card κ : ℝ)) ^ 2)

lemma boost [BaseAPI] [Fintype κ] {w : Wt I} {z z' : Wt J} {D : κ → MatOp J J} {T : MatOp I J}
    (hd : Energy z' z D) {A : ℝ} (h : MBd w z T A)
    (h' : ∀ i, MBd w z (D i ⊚ T) ((1 + 2 * Fintype.card κ) * A)) :
    MBd w z' T (stepCost κ * A) := by
  apply MBd.of_test
  intro x hx h1
  have hi : ∀ i, Ball z (D i (T x)) ((1 + 2 * Fintype.card κ) * A) := by
    intro i
    rw [← MatOp.mul_ap_finSupp hx]
    simpa only [mul_one] using (h' i).ap h1
  have hh := hd.ball (h.ap h1) hi
  rw [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, ← mul_assoc] at hh
  unfold stepCost
  nth_rw 1 [← Real.sqrt_sq h.nonneg]
  rw [← Real.sqrt_mul (by positivity), add_mul, one_mul]
  exact hh

def Span.both [Period] (m : Span d) (r : ℝ)
    (T : MatOp (d.Idx × I) ((Λ d.dim × I) × σ)) (A : ℝ) : Prop :=
  MBd (m.globalSob r) (m.torSob.fiber r) T A ∧
  MBd (m.torSob.fiber r) (m.globalSob r) (T†) A

lemma step [Period] [BaseAPI] [LocalGeoAPI] [Fintype I] (m : Span d)
    (s : σ → d.Chart) {a : σ → d.Vec → ℝ} (hs : ∀ l, InCube (a l))
    (ha : ∀ l, ContDiff ℝ 1 (a l)) {A r : ℝ}
    (h : ∀ n : Move d, m.both r (stack (I := I) s (fun l => n.act (s l) (a l))) A) :
    m.both (r+1) (stack (I := I) s a) (stepCost m.Dir * A) := by
  have eg := m.energy_global (I := I) r
  have et := m.energy_tor (I := I) (σ := σ) r
  have wg := (m.globalSob (I := I)).mono (le_add_of_nonneg_right (a := r) zero_le_one)
  have wt : (m.torSob.fiber r : Wt ((Λ d.dim × I) × σ)) ≤ m.torSob.fiber (r+1) :=
    SobWt.mono _ (le_add_of_nonneg_right zero_le_one)
  have hA := (h .stay).1.nonneg
  refine ⟨boost et ((h .stay).1.wmono wg le_rfl) ?_, boost eg ((h .stay).2.wmono wt le_rfl) ?_⟩
  · intro j
    rw [diff_stack m s hs ha]
    refine (MBd.add (MBd.sum_const (c := A * 1) ?_)
      ((h (.edge (m.index j))).1.wmono wg le_rfl)).mono ?_
    · exact fun i _ => (h (.forward (m.index j) (m.index i))).1.mul (eg.mbd i)
    · rw [Finset.card_univ]
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card m.Dir)) hA]
  · intro i
    have e : frame d (m.index i) ⊚ (stack (I := I) s a)† =
        -(stack s a ⊚ frame d (m.index i))† := by
      rw [MatOp.dag_mul, dag_frame, MatOp.neg_mul, neg_neg]
    change MBd _ _ (frame d (m.index i) ⊚ (stack s a)†) _
    rw [e, stack_frame m s hs ha, MatOp.dag_sum]
    refine (MBd.sum_const (c := A * 1 + A) ?_).neg.mono ?_
    · intro j _
      rw [MatOp.dag_sub, MatOp.dag_mul, dag_stackDiff]
      exact ((h (.back (m.index i) (m.index j))).2.mul (et.mbd j).neg).sub
        ((h (.corner (m.index i) (m.index j))).2.wmono wt le_rfl)
    · rw [Finset.card_univ]; linarith only [hA]

lemma bound_integer [BaseAPI] [LocalGeoAPI] (I : Type) [Fintype I]
    (m : Span d) {D : ℝ} (hD : 0 ≤ D) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ [Period] (σ : Type) [Fintype σ] [Nonempty σ]
      (s : σ → d.Chart), Overlap s D →
      ∀ a A, (∀ l, Tame k A (a l)) →
        m.both k (stack (I := I) s a) (C*A) := by
  induction k with
  | zero =>
    refine ⟨D,hD,?_⟩
    intro _ σ _ _ s hs a A ha
    have h := stack_l2 (I := I) hs (fun l => ⟨(ha l).supp,(ha l).cd.continuous⟩)
      (fun l => (ha l).value)
    rw [Span.both, Nat.cast_zero, SobWt.zero, SobWt.zero]
    exact ⟨h, h.dag_one⟩
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨M,hM,h'⟩ := all_tame d k
    refine ⟨stepCost m.Dir * C * M,
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) hM,?_⟩
    intro _ σ _ _ s hs a A ha
    rw [mul_assoc, mul_assoc, Nat.cast_succ]
    apply step m s (fun l => (ha l).supp)
    · exact fun l => (ha l).cd.of_le (by exact_mod_cast Nat.succ_pos k)
    · exact fun n => h σ s hs _ _ fun l => h' _ _ (ha l) n (s l)

lemma mix_sob (w : SobWt I) (r s t) :
    (w r).mix (w s) t = w ((1-t) * r + t * s) := by
  rw [w.add, mul_comm _ r, mul_comm _ s, w.mul, w.mul]
  rfl

lemma of_ends (w : SobWt I) (v : SobWt J) {r s : ℝ} (hr : |r| ≤ s)
    {P : MatOp I J} {A : ℝ}
    (hp : MBd (w s) (v s) P A) (hn : MBd (v s) (w s) P† A) :
    MBd (w r) (v r) P A := by
  have h : r ∈ segment ℝ (-s) s := by
    rw [segment_eq_Icc ((abs_le.mp hr).1.trans (abs_le.mp hr).2)]
    exact abs_le.mp hr
  rw [segment_eq_image] at h
  obtain ⟨t,ht,rfl⟩ := h
  have hn' := hn.dag
  rw [w.inv,v.inv,MatOp.dag_dag] at hn'
  have h' := hn'.interp hp ht
  rw [mix_sob,mix_sob,← Real.rpow_add' hp.nonneg (by rw [sub_add_cancel]; norm_num),
    sub_add_cancel, Real.rpow_one] at h'
  exact h'

lemma bound_stack [BaseAPI] [LocalGeoAPI] (I : Type) [Fintype I] (m : Span d)
    {D : ℝ} (hD : 0 ≤ D) (k : ℕ) {r : ℝ} (hr : |r| ≤ k) :
    ∃ C : ℝ, ∀ [Period] (σ : Type) [Fintype σ] [Nonempty σ]
      (s : σ → d.Chart), Overlap s D → ∀ a A, (∀ l, Tame k A (a l)) →
        MBd (m.globalSob r) (m.torSob r).fiber (stack (I := I) s a) (C*A) := by
  obtain ⟨C,_,h⟩ := bound_integer I m hD k
  refine ⟨C,?_⟩
  intro _ σ _ _ s hs a A ha
  obtain ⟨hp,hn⟩ := h σ s hs a A ha
  exact of_ends _ _ hr hp hn

lemma omb_stack [BaseAPI] [LocalGeoAPI] [Fintype I] [HPeriod] (m : Span d)
    {σ : Hy Type} [∀ [UIdx], Fintype σ] [∀ [UIdx], Nonempty σ] {D : ℝ} (hD : 0 ≤ D)
    (s : [UIdx] → σ → d.Chart) (hs : Ev (Overlap s D))
    {b : Budget} {A : Hy ℝ} {a : [UIdx] → σ → d.Vec → ℝ}
    (ha : ∀ i : [UIdx] → σ, Bump b A (a i)) (r : ℝ) :
    OMB b (m.globalSob r) (m.torSob r).fiber (stack (I := I) s a) A := by
  obtain ⟨k,hk⟩ := exists_nat_ge |r|
  obtain ⟨C,h⟩ := bound_stack I m hD k hk
  obtain ⟨M,hM,_,h'⟩ := b.uniform (α := σ × d.Vec) (fun _ => True)
    (fun q => jnorm k (a q.1) q.2) (fun _ => A) (fun q _ => ((ha q.1).jet q.2 k).bound)
  have hb : Ev (∀ i, Tame k (M * |A|) (a i)) := by
    refine ev_forall'.mpr fun i => ?_
    filter_upwards [(ha i).cd k, (ha i).inCube, h'] with _ hc hs hj
    exact ⟨hs, fun x => ⟨hc.contDiffAt, (le_abs_self _).trans (hj (i,x) trivial)⟩⟩
  refine ⟨C * (M * |A|), ?_, ?_⟩
  · filter_upwards [hs,hb] with _ hs hb
    exact h σ s hs a _ hb
  · simpa only [one_mul] using (Budget.Bound.const C).mul
      ((b.bound_one.mpr hM).mul (Budget.Bound.refl A).abs)

/-! ## Single patch specialization -/

lemma weight_sq [Period] (s : d.Chart) {a : d.Vec → ℝ} {A} (ha : ∀ x, ‖a x‖ ≤ A) (p) :
    d.weight s a p ^ 2 ≤ A ^ 2 := by
  rw [d.weight_def]; split
  · exact sq_le_sq.mpr ((ha _).trans (le_abs_self _))
  · rw [zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _

lemma overlap_unit [Period] (s : d.Chart) : Overlap (fun _ : Unit => s) 1 where
  nonneg := zero_le_one
  bound _ ha p := by
    rw [Fintype.sum_unique,one_mul]; exact weight_sq s (ha _) p

section
variable [BaseAPI] [LocalGeoAPI] [Fintype I]

omit [BaseAPI] [LocalGeoAPI] [Fintype I] in
lemma mbd_single [Period] {s : d.Chart} {a w z A}
    (h : MBd w (Wt.fiber z) (stack (I := I) (fun _ : Unit => s) (fun _ => a)) A) :
    MBd w z (pull s a) A := by
  have h' := (MBd.pr z ()).mul h
  rwa [stack,pr_tower,one_mul] at h'

lemma pull_l2 [Period] (s : d.Chart) {a : d.Vec → ℝ} (ha : CubeCut a)
    {A : ℝ} (h : ∀ x, ‖a x‖ ≤ A) :
    MBd 1 1 (pull (I := I) s a) A := by
  have h' := stack_l2 (I := I) (overlap_unit s) (fun _ => ha) (fun _ => h)
  rw [one_mul] at h'
  exact mbd_single h'

lemma bound_pull (m : Span d) (r : ℝ) (k : ℕ) (hr : |r| ≤ k) :
    ∃ C : ℝ, ∀ [Period] (s : d.Chart) (a) (A : ℝ), InCube a → ContDiff ℝ k a →
      (∀ x, jnorm k a x ≤ A) →
      MBd (m.globalSob r) (m.torSob r) (pull (I := I) s a) (C*A) := by
  obtain ⟨C,h⟩ := bound_stack I m zero_le_one k hr
  refine ⟨C, ?_⟩
  intro _ s a A hs hc hj
  exact mbd_single (h Unit _ (overlap_unit s) _ A (fun _ => ⟨hs,fun x => ⟨hc.contDiffAt,hj x⟩⟩))

variable [HPeriod] (m : Span d) (s : Hy d.Chart)
  {b : Budget} {A : Hy ℝ} {a : Hy (d.Vec → ℝ)}

lemma omb_pull (ha : Bump b A a) (r : ℝ) :
    OMB b (m.globalSob r) (m.torSob r) (pull (I := I) s a) A := by
  obtain ⟨c,h,hc⟩ := omb_stack (I := I) m zero_le_one (fun _ : Unit => s)
    (.of_forall (overlap_unit s)) (a := fun _ => a) (fun _ => ha) r
  refine ⟨c,?_,hc⟩
  filter_upwards [h] with _ h
  exact mbd_single h

lemma omb_push (ha : Bump b A a) (r : ℝ) :
    OMB b (m.torSob r) (m.globalSob r) ((pull (I := I) s a)†) A := by
  simpa only [SobWt.inv, neg_neg] using RMB.dag (omb_pull (I := I) m s ha (-r))

end

section
variable [BaseAPI] [LocalGeoAPI]

lemma provideDiffSpace : LocalSobDiffSPatch :=
  letI : Period := ⟨1,le_rfl⟩
  { diff_pull := diff_pull (d := .space)
    pull_frame := pull_frame (d := .space)
    bump_cutDeriv := fun s _ _ _ ha j => Move.bump (d := .space) (.edge j) s ha
    bump_cutDeriv' := fun s _ _ _ ha j => Move.bump (d := .space) (.edge' j) s ha }

lemma provideDiffCyl : LocalSobDiffPatch where
  diff_pull := diff_pull (d := .cyl)
  pull_frame := pull_frame (d := .cyl)
  bump_cutDeriv := fun s _ _ _ ha j => Move.bump (d := .cyl) (.edge j) s ha
  bump_cutDeriv' := fun s _ _ _ ha j => Move.bump (d := .cyl) (.edge' j) s ha

lemma provideBdCyl : LocalSobBdPatch where
  mbd_pull_one := pull_l2 (d := .cyl)
  mbd_pull := bound_pull (d := .cyl) .total
  omb_pull := omb_pull (d := .cyl) .total
  omb_push := omb_push (d := .cyl) .total

lemma provideBdSpace : LocalSobBdSPatch where
  mbd_pull_one :=
    letI : Period := ⟨1,le_rfl⟩
    pull_l2 (d := .space)
  mbd_pull {I} _ r k hk := by
    obtain ⟨C,h⟩ := bound_pull (I := I) (d := .space) .total r k hk
    exact ⟨C, @h ⟨1,le_rfl⟩⟩
  omb_pull :=
    letI : HPeriod := ⟨⟨1,le_rfl⟩⟩
    omb_pull (d := .space) .total
  omb_push :=
    letI : HPeriod := ⟨⟨1,le_rfl⟩⟩
    omb_push (d := .space) .total

lemma provideTemporal : LocalSobTemporal where
  mbd_pull_temp := bound_pull .time
  omb_pull_temp := omb_pull .time
  omb_push_temp := omb_push .time
  comm_matrix := comm_matrix

end

/-! ## Schur summation between stacks -/

lemma schur_sum [Fintype σ] {m : σ → σ → ℝ} {B} (hm : Schur m B)
    {x y : σ → ℝ} {A C : ℝ}
    (hx : Ball 1 (fun i => (x i : ℂ)) A) (hy : Ball 1 (fun j => (y j : ℂ)) C) :
    ∑ i, ∑ j, x i * (m i j * y j) ≤ A * (B * C) := by
  refine le_trans ?_ (Ball.sum_mul_le (w := 1) (by rw [inv_one]; exact hx) (hm.ap hy) Finset.univ)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum,tsum_fintype, Complex.norm_real, Complex.norm_real, ← norm_mul]
  exact le_abs_self _

lemma sandwich {K L : Type} [Fintype σ]
    {P : σ → MatOp J L} {Y : σ → σ → MatOp K L} {Q : σ → MatOp I K}
    {m : σ → σ → ℝ} {w z u v A B C}
    (hp : MBd z⁻¹ (Wt.fiber v⁻¹) (tower P) A)
    (hm : Schur m B) (hy : ∀ i j, MBd u v (Y i j) (m i j))
    (hq : MBd w (Wt.fiber u) (tower Q) C) :
    MBd w z (∑ i, ∑ j, (P i)† ⊚ Y i j ⊚ Q j) (A * (B * C)) := by
  apply MBd.of_pair
  intro x t hx ht h1 h2
  have g := hq.ap h1
  have h := hp.ap h2
  rw [mul_one] at g h
  simp only [MatOp.sum_ap,pair_sum_right]
  refine le_trans ?_ (schur_sum hm h.pr_norms g.pr_norms)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [MatOp.mul_ap_finSupp hx, MatOp.mul_ap_finSupp hx, ← MatOp.pair_finSupp ht,
    ← pr_tower_ap P, ← pr_tower_ap Q]
  exact (h.fits.pr i).self.pair_le ((hy i j).ap (g.fits.pr j).self)

/-! ## Cylinder meshes -/

def fee [Period] (t : ℝ) (i : Pane × Bool) : ℝ :=
  ((1 + arc t (mark i.1)) ^ 2)⁻¹

lemma fee_nonneg [Period] (t i) : 0 ≤ fee t i := inv_nonneg.mpr (sq_nonneg _)

lemma sum_fee [PaneAPI] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ [Period] (t), ∑ i, fee t i ≤ B := by
  obtain ⟨C,h⟩ := sum_mark_decay
  refine ⟨2*|C|, by positivity, ?_⟩
  intro _ t
  rw [Fintype.sum_prod_type_right]
  simp only [fee, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ((h t).trans (le_abs_self _)) zero_le_two

lemma fee_schur [PaneAPI] :
    ∃ B : ℝ, ∀ [Period], Schur (fun i : Pane × Bool => fee (mark i.1)) B := by
  obtain ⟨B,hb,h⟩ := sum_fee
  refine ⟨B,?_⟩
  intro _
  have hr (t) (p) : ∑ i ∈ p, fee t i ≤ B :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => fee_nonneg ..)).trans
      (h t)
  refine Schur.of_row_col (fun _ => fee_nonneg _) hb (fun _ => hr _) (fun j p => ?_)
  refine le_trans ?_ (hr (mark j.1) p)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [fee,fee,arc_comm]

section
variable [LocalGeoAPI]

lemma overlap_mesh [PaneAPI] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ [Period], Overlap (d := .cyl) meshChart D := by
  obtain ⟨B,hb,h⟩ := sum_fee
  refine ⟨√(25*B),Real.sqrt_nonneg _,?_⟩
  intro _
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  intro a A hs ha p
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h p.1) (by norm_num)) (sq_nonneg _))
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : p ∈ areaBox (d := .cyl) (meshChart i)
  · have h1 : arc p.1 (mark i.1) ≤ 4 := arc_of_focus (meshChart i) hi.2
    have h2 := arc_nonneg p.1 (mark i.1)
    have h3 : 1 ≤ 25 * fee p.1 i := by
      rw [fee, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      rw [show (25:ℝ) = 5^2 by norm_num]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [h1]) _
    exact (weight_sq _ (ha i) p).trans (le_mul_of_one_le_left (sq_nonneg _) h3)
  · rw [weight_zero _ (hs i) hi,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by norm_num) (fee_nonneg ..)) (sq_nonneg _)

variable [BaseAPI] [PaneAPI] [Fintype I]

lemma bound_mesh (r : ℝ) (k : ℕ) (hk : |r| ≤ k) :
    ∃ C : ℝ, ∀ [Period] (d : Pane × Bool → V 4 → ℝ) (A : ℝ),
      (∀ i, InCube (d i) ∧ ContDiff ℝ k (d i) ∧ ∀ x, jnorm k (d i) x ≤ A) →
      MBd (full r) (vsob r).fiber (meshPull (I := I) d) (C * A) := by
  obtain ⟨D,hd,h⟩ := overlap_mesh
  obtain ⟨C,h'⟩ := bound_stack I (d := .cyl) .total hd k hk
  refine ⟨C, ?_⟩
  intro _ a A ha
  exact h' _ _ h a A fun i =>
    ⟨(ha i).1,fun x => ⟨(ha i).2.1.contDiffAt,(ha i).2.2 x⟩⟩

end

section

variable [BaseAPI] [LocalGeoAPI] [PaneAPI] [HPeriod] [Fintype I] [Fintype J]
  {b : Budget} {A B C : Hy ℝ} {r s : ℝ}
  {a e : [UIdx] → Pane × Bool → V 4 → ℝ}

lemma omb_mesh (h : ∀ i : [UIdx] → Pane × Bool, Bump b A (a i)) (r : ℝ) :
    OMB b (full r) (vsob r).fiber (meshPull (I := I) a) A := by
  obtain ⟨D,hd,ho⟩ := overlap_mesh
  exact omb_stack (d := .cyl) .total hd meshChart (.of_forall ho) h r

lemma omb_mesh_temp (h : ∀ i : [UIdx] → Pane × Bool, Bump b A (a i)) (r : ℝ) :
    OMB b (temp r) (torTemp r).fiber (meshPull (I := I) a) A := by
  obtain ⟨D,hd,ho⟩ := overlap_mesh
  exact omb_stack .time hd meshChart (.of_forall ho) h r

lemma omb_two {Y : [UIdx] → Pane × Bool → Pane × Bool → MatOp (Λ 4 × I) (Λ 4 × J)}
    (ha : ∀ i : [UIdx] → Pane × Bool, Bump b A (a i))
    (he : ∀ i : [UIdx] → Pane × Bool, Bump b C (e i))
    (hy : ∀ i j : [UIdx] → Pane × Bool,
      OMB b (vsob r) (vsob s) (Y i j) (B * fee (mark i.1) j)) :
    OMB b (full r) (full s)
      (∑ i, ∑ j, ((meshChart i).pull (a i))† ⊚ Y i j ⊚ (meshChart j).pull (e j))
      (A * B * C) := by
  obtain ⟨M,h⟩ := fee_schur
  obtain ⟨p,hp,hpA⟩ := omb_mesh (I := J) ha (-s)
  obtain ⟨q,hq,hqC⟩ := omb_mesh (I := I) he r
  obtain ⟨d,hd,hpos,h'⟩ := b.uniform (α := (Pane × Bool) × (Pane × Bool)) (fun _ => True)
    (fun k => bdNorm (vsob r) (vsob s) (Y k.1 k.2).run) (fun k => B * fee (mark k.1.1) k.2)
    (fun k _ => (RMB.iff.mp (hy k.1 k.2)).2)
  have hy' : Ev (∀ i j, MBd (vsob r) (vsob s) (Y i j) (d * |B| * fee (mark i.1) j)) := by
    refine ev_forall'.mpr fun i => ev_forall'.mpr fun j => ?_
    filter_upwards [(RMB.iff.mp (hy i j)).1, h'] with _ hy h'
    have hh := h' (i,j) trivial
    dsimp only at hh
    rw [abs_mul, abs_of_nonneg (fee_nonneg ..), ← mul_assoc] at hh
    exact hy.self.mono ((le_abs_self _).trans hh)
  refine ⟨p * (d * |B| * M * q), ?_, ?_⟩
  · filter_upwards [hp,hq,hpos,hy'] with _ hp hq hpos hy
    rw [SobWt.neg, vsob_neg] at hp
    exact sandwich hp (h.mul (mul_nonneg hpos.le (abs_nonneg B))) hy hq
  · simpa only [mul_assoc,one_mul] using hpA.mul
      ((((b.bound_one.mpr hd).mul (Budget.Bound.refl B).abs).mul (.const M)).mul hqC)

lemma omb_one {Y : [UIdx] → Pane × Bool → MatOp (Λ 4 × I) (Λ 4 × J)}
    (ha : ∀ i : [UIdx] → Pane × Bool, Bump b A (a i))
    (he : ∀ i : [UIdx] → Pane × Bool, Bump b C (e i))
    (hy : ∀ i : [UIdx] → Pane × Bool,
      OMB b (vsob r) (vsob s) (Y i) B) :
    OMB b (full r) (full s)
      (∑ i, ((meshChart i).pull (a i))† ⊚ Y i ⊚ (meshChart i).pull (e i))
      (A * B * C) := by
  classical
  let Z : [UIdx] → Pane × Bool → Pane × Bool → MatOp (Λ 4 × I) (Λ 4 × J) :=
    fun i j => if i = j then Y i else 0
  refine RMB.congr (omb_two (Y := Z) ha he ?_) ?_
  · intro i j
    by_cases h : Ev (i = j)
    · obtain ⟨d,hd,hle⟩ := hy i
      refine ⟨d, ?_, hle.trans ?_⟩
      · filter_upwards [hd,h] with _ hd h
        simpa only [Z, ite_eq_left h] using hd
      · apply Budget.Bound.of_abs_le
        filter_upwards [h] with _ h
        rw [fee,h,arc_self,add_zero,one_pow,inv_one,mul_one]
    · apply RMB.congr RMB.zero
      filter_upwards [ev_not.mpr h] with _ h
      rw [show Z i j = 0 from ite_eq_right h]
  · apply Ev.of_forall
    intro _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [show Z i i = Y i from ite_eq_left rfl]
    · intro j _ hj
      rw [show Z i j = 0 from ite_eq_right (Ne.symm hj), MatOp.zero_mul, MatOp.mul_zero]

end

lemma provideMesh [BaseAPI] [LocalGeoAPI] [PaneAPI] : LocalSobMesh where
  mbd_meshPull := bound_mesh
  omb_meshPull := omb_mesh
  omb_meshPull_temp := omb_mesh_temp
  omb_mesh_sum := omb_one
  omb_mesh_sum_sum ha he hy :=
    omb_two ha he (fun i j => by simpa only [fee,div_eq_mul_inv] using hy i j)

namespace Momentum

/-! ## Vector fields

Contract the two frame-change identities, then symmetrize. Derivatives
of the volume factor in the two formulas cancel. The vector field
itself need only be continuous; in particular we justify even products
differentiating a continuous function in the weak sense (we need pull
to act at negative order).
-/

variable [Period]

def vop (v : ESU → V 4) (i : Fin 4) : COp I I := scalarOp fun p => v p i
def wop (w : V 4 → V 4) (j : Fin 4) : MatOp (Λ 4 × I) (Λ 4 × I) := torScalarOp fun x => w x j

structure Pairing (s : Patch) (a : V 4 → ℝ) (v : ESU → V 4) (w : V 4 → V 4) : Prop where
  supp : InCube a
  cd : ContDiff ℝ 1 a
  vp : Per v
  vc : Continuous v
  wp : TPer w
  wc : Continuous w
  agree (x) : a x ≠ 0 → w x = (s.freq x)ᵀ *ᵥ v (s.pt x)

lemma pull_add (s : Patch) (a b) :
    s.pull (I := I) (a+b) = s.pull a + s.pull b := by
  ext j i
  have e (f : ESU → ℂ) : s.pullFn (a+b) f = s.pullFn a f + s.pullFn b f := by
    funext x; rw [Pi.add_apply, Patch.pullFn, Patch.pullFn, Patch.pullFn,
      Pi.add_apply, add_mul, add_smul]
  rw [MatOp.add_get]
  simp only [Patch.pull, e, map_add, Pi.add_apply, add_mul]

lemma pull_sum (s : Patch) (a : Fin 4 → V 4 → ℝ) :
    s.pull (I := I) (∑ i, a i) = ∑ i, s.pull (a i) := by
  let F : (V 4 → ℝ) →+ MatOp (CIdx × I) (Λ 4 × I) :=
    { toFun := s.pull, map_add' := pull_add s, map_zero' := pull_zero (d := .cyl) s }
  exact map_sum F a _

lemma pull_negative [LocalSobBdPatch] [Fintype I]
    (s : Patch) {a : V 4 → ℝ} (hs : InCube a) (ha : ContDiff ℝ 1 a) :
    MMaps (full (-1)) (vsob (-1)) (s.pull (I := I) a) := by
  have hc : ContDiff ℝ ((1 : ℕ) : ℕ∞ω) a := ha
  obtain ⟨B,hB⟩ := (isCompact_closedBall 0 (25/64)).exists_bound_of_continuousOn
    hc.continuous_jnorm.continuousOn
  obtain ⟨_,h⟩ := Patch.mbd_pull (I := I) (-1) 1 (by norm_num)
  apply (h s a (max B 0) hs hc _).maps
  intro x
  rcases le_or_gt ‖x‖ (25/64) with hx|hx
  · exact (le_abs_self _).trans ((hB x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left ..))
  rw [jnorm_congr (off_eventually hs hx), show (0 : V 4 → ℝ) = fun _ => 0 from rfl, jnorm_const, norm_zero]
  exact le_max_right ..

namespace Pairing

variable {s : Patch} {a : V 4 → ℝ} {v : ESU → V 4} {w : V 4 → V 4}
  (h : Pairing s a v w)
include h

lemma cube : CubeCut a := ⟨h.supp,h.cd.continuous⟩

variable [LocalGeoAPI]

lemma agree' (x) (hx : ¬ a =ᶠ[𝓝 x] 0) : w x = (s.freq x)ᵀ *ᵥ v (s.pt x) := by
  by_contra hn
  apply hx
  have hc : Continuous (fun y => (s.freq y)ᵀ *ᵥ v (s.pt y)) :=
    s.contDiff_freq.continuous.matrix_transpose.matrix_mulVec (h.vc.comp (Page.continuous_pt .cyl s))
  filter_upwards [(isOpen_ne_fun h.wc hc).mem_nhds hn] with y hy
  exact not_ne_iff.mp fun he => hy (h.agree _ he)

lemma via_w (i) :
    (∑ j, fun x => a x * s.cot x j i * w x j) =
      fun x => a x * v (s.pt x) i := by
  funext x
  simp only [Finset.sum_apply, mul_assoc, ← Finset.mul_sum]
  by_cases hx : a x = 0
  · rw [hx,zero_mul,zero_mul]
  congr 1
  change ((s.cot x)ᵀ *ᵥ w x) i = _
  rw [h.agree x hx, mulVec_mulVec, ← transpose_mul, s.freq_cot, transpose_one, one_mulVec]

lemma via_v (j) (b : V 4 → ℝ) (hb : ∀ x, a =ᶠ[𝓝 x] 0 → b x = 0) :
    (∑ i, fun x => b x * s.freq x i j * v (s.pt x) i) =
      fun x => b x * w x j := by
  funext x
  simp only [Finset.sum_apply, mul_assoc, ← Finset.mul_sum]
  by_cases hx : a =ᶠ[𝓝 x] 0
  · rw [hb x hx,zero_mul,zero_mul]
  rw [h.agree' x hx]
  rfl

variable [BaseAPI] [LocalSobPhysPatch] [LocalSobDiffPatch] [Fintype I]

omit [LocalGeoAPI] [BaseAPI] [LocalSobDiffPatch] in
lemma right (b) (hb : CubeCut b) (i) :
    s.pull (I := I) b ⊚ vop v i = s.pull (fun x => b x * v (s.pt x) i) :=
  s.pull_scalar hb (show Per (fun p => v p i) from
    per_map (d := .cyl) h.vp (fun x => x i)) ((continuous_apply _).comp h.vc)

omit [LocalGeoAPI] [BaseAPI] [LocalSobDiffPatch] in
lemma left (b) (hb : CubeCut b) (j) :
    wop w j ⊚ s.pull (I := I) b = s.pull (fun x => b x * w x j) :=
  s.scalar_pull hb (f := fun x => w x j)
    (fun x k => congrFun (h.wp x k) j) ((continuous_apply _).comp h.wc)

lemma row_step (j) :
    (wop w j ⊚ torDiffOp j) ⊚ s.pull (I := I) a =
      (∑ i, s.pull (fun x => a x * s.cot x j i * w x j) ⊚ frameOp i)
      + s.pull (fun x => s.cutDeriv j a x * w x j) := by
  rw [torDiffOp_eq, MatOp.mul_diag_assoc, ← torDiffOp_eq, s.diff_pull h.supp h.cd,
    MatOp.mul_add, MatOp.mul_sum,
    h.left (s.cutDeriv j a) (cube_cut (d := .cyl) s h.supp h.cd j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (colFin_frameOp _).mul_assoc,
    h.left (fun x => a x * s.cot x j i) (cube_viaCot (d := .cyl) s h.cube j i)]

lemma row :
    (∑ j, wop w j ⊚ torDiffOp j) ⊚ s.pull (I := I) a =
      s.pull a ⊚ diffOp v + ∑ j, s.pull (fun x => s.cutDeriv j a x * w x j) := by
  simp only [MatOp.sum_mul, h.row_step, Finset.sum_add_distrib]
  rw [Finset.sum_comm, diffOp_def, MatOp.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MatOp.sum_mul, ← pull_sum, h.via_w, ← h.right _ h.cube i,
    (colFin_frameOp _).mul_assoc]; rfl

variable [LocalSobBdPatch]

omit [LocalGeoAPI] [LocalSobDiffPatch] [LocalSobPhysPatch] in
lemma weak_assoc (i) :
    s.pull (I := I) a ⊚ frameOp i ⊚ vop v i = (s.pull a ⊚ frameOp i) ⊚ vop v i := by
  have d := (mbd_frameOp (I := I) i (-1)).maps
  rw [neg_add_cancel, full.zero] at d
  exact ((pull_negative s h.supp h.cd).mul_assoc d (mmaps_scalarOp
    (memLp_cylVol (cont_cplx ((continuous_apply _).comp h.vc))))).symm

lemma column_step (i) :
    s.pull (I := I) a ⊚ frameOp i ⊚ vop v i =
      ∑ j, (torDiffOp j ⊚ s.pull (fun x => a x * s.freq x i j * v (s.pt x) i)
        - s.pull (fun x => s.cutDeriv' j a x * s.freq x i j * v (s.pt x) i)) := by
  rw [h.weak_assoc, s.pull_frame h.supp h.cd, MatOp.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MatOp.sub_mul, torDiffOp_eq, MatOp.diag_mul_assoc,
    h.right (fun x => a x * s.freq x i j) (cube_viaFreq (d := .cyl) s h.cube i j),
    h.right (fun x => s.cutDeriv' j a x * s.freq x i j)
      (cube_viaFreq (d := .cyl) s (cube_cut' (d := .cyl) s h.supp h.cd j) i j)]

lemma column :
    s.pull (I := I) a ⊚ (∑ i, frameOp i ⊚ vop v i) =
      (∑ j, torDiffOp j ⊚ wop w j) ⊚ s.pull a
      - ∑ j, s.pull (fun x => s.cutDeriv' j a x * w x j) := by
  simp only [MatOp.mul_sum, h.column_step]
  rw [Finset.sum_comm, MatOp.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_sub_distrib, ← MatOp.mul_sum, ← pull_sum, ← pull_sum,
    h.via_v _ a (fun _ he => he.self_of_nhds),
    h.via_v _ (s.cutDeriv' j a) (fun _ he => cut'_zero (d := .cyl) s he j),
    torDiffOp_eq, MatOp.diag_mul_assoc, h.left _ h.cube]

end Pairing

omit [Period] in
lemma wop_dag (w : V 4 → V 4) (j) :
    (wop (I := I) w j)† = wop w j := by
  rw [wop, provideMatrix.dag_torScalarOp]
  exact congrArg _ (funext fun x => Complex.conj_ofReal _)

omit [Period] in
lemma tor_mom (w : V 4 → V 4) :
    torMomOp (I := I) w =
      (-Complex.I / 2) • ((∑ j, wop w j ⊚ torDiffOp j) + ∑ j, torDiffOp j ⊚ wop w j) := by
  change (-Complex.I / 2) • (_ - (∑ j, wop w j ⊚ torDiffOp j)†) = _
  simp only [MatOp.dag_sum, MatOp.dag_mul, dag_torDiffOp, wop_dag,
    MatOp.neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  rfl

lemma vop_dag (v : ESU → V 4) (i) :
    (vop (I := I) v i)† = vop v i := by
  rw [vop, dag_scalarOp]
  simp only [Complex.conj_ofReal]

lemma cyl_mom [BaseAPI] (v : ESU → V 4) :
    momOp (I := I) v =
      (-Complex.I / 2) • (diffOp v + ∑ i, frameOp i ⊚ vop v i) := by
  have h : (diffOp (I := I) v)† = -(∑ i, frameOp i ⊚ vop v i) := by
    rw [diffOp_def, MatOp.dag_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (vop v i ⊚ frameOp i)† = _
    rw [MatOp.dag_mul, dag_frameOp, vop_dag, MatOp.neg_mul]
  rw [momOp,h,sub_neg_eq_add]

lemma correction (s : Patch) (a : V 4 → ℝ) (w : V 4 → V 4) :
    (∑ j, s.pull (I := I) (fun x => s.cutDeriv j a x * w x j)) +
    (∑ j, s.pull (fun x => s.cutDeriv' j a x * w x j)) =
    s.pull (bumpDir w a) + s.pull (bumpDir w a) := by
  rw [← pull_sum, ← pull_sum, ← pull_add, ← pull_add]
  congr 1
  funext x
  simp only [Pi.add_apply, Finset.sum_apply, bumpDir, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Patch.cutDeriv']
  ring

omit [Period] in
lemma average {E : Type} [AddCommGroup E] [Module ℂ E] (p q c d z : E) (h : c+d = z+z) :
    (-Complex.I / 2) • (p + (q - d)) =
      (-Complex.I / 2) • (p+c+q) + Complex.I • z := by
  rw [eq_sub_of_add_eq h]
  module

lemma Pairing.momentum [BaseAPI] [LocalGeoAPI] [LocalSobPhysPatch]
    [LocalSobDiffPatch] [LocalSobBdPatch] [Fintype I]
    {s a v w} (h : Pairing s a v w) :
    s.pull (I := I) a ⊚ momOp v =
      torMomOp w ⊚ s.pull a + Complex.I • s.pull (bumpDir w a) := by
  rw [cyl_mom, tor_mom, MatOp.mul_smul, MatOp.smul_mul, MatOp.mul_add, MatOp.add_mul,
    h.row, h.column]
  exact average _ _ _ _ _ (correction s a w)

end Momentum

namespace Fields

def factor (x : V 4) := sph.factor ((16 : ℝ) • space x) * 16

lemma cd_factor : ContDiff ℝ 1 factor :=
  let hx : ContDiff ℝ 1 (space : V 4 → V 3) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  ((sph.contDiff_factor 1).comp (hx.const_smul (16 : ℝ))).mul contDiff_const

lemma factor_ne (x) : factor x ≠ 0 :=
  mul_ne_zero (sph.factor_pos _).ne' (by norm_num)

variable [LocalGeoAPI] (s : Patch)

lemma height : (fun x => ESU.z (s.pt x)) = factor * fun x => x 3 := by
  funext x; rw [s.z_pt, Pi.mul_apply, factor, mul_assoc]

lemma cm : Cm ESU 1 ESU.z := by
  intro p
  obtain ⟨r,x,-,rfl⟩ := Patch.cover p
  rw [r.cmAt_pt, height]
  exact (cd_factor.mul (contDiff_apply ℝ ℝ 3)).contDiffAt
  exact one_inf

lemma wall (x) : ESU.z (s.pt x) = 0 ↔ x 3 = 0 := by
  rw [congrFun (height s) x, Pi.mul_apply, mul_eq_zero, or_iff_right (factor_ne _)]

lemma normal {x : V 4} (hx : x 3 = 0) (i) :
    Ederiv i ESU.z (s.pt x) = s.freq x i 3 * factor x := by
  rw [s.deriv_pt (cm _)]
  change ∑ j, _ * pd j (fun y => ESU.z (s.pt y)) x = _
  have coord (j : Fin 4) : pd j (fun y : V 4 => y 3) x = (Pi.single j 1 : V 4) 3 := by
    rw [← pd_id (x := x)]
    exact pd_apply (Φ := id) differentiableAt_id 3
  rw [height s]
  simp [pd_mul (cd_factor.differentiable one_ne_zero x)
    (differentiableAt_apply (𝕜 := ℝ) 3 x),hx,coord,Pi.single_apply]

lemma tangent_iff {x : V 4} (hx : x 3 = 0) (u : V 4) :
    ∑ i, u i * Ederiv i ESU.z (s.pt x) = 0 ↔ ((s.freq x)ᵀ *ᵥ u) 3 = 0 := by
  simp only [normal s hx, ← mul_assoc, ← Finset.sum_mul, mul_eq_zero,
    or_iff_left (factor_ne _)]
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (u i) _)]
  rfl

lemma tor (a) {v} (hv : IsTangent v) (x : V 4) (hx : x 3 = 0) :
    s.vectorTor a v x 3 = 0 := by
  have h : intoCube x 3 = 0 := by
    rw [intoCube,hx]; exact (toIcoMod_eq_self _).mpr ⟨by norm_num,by norm_num⟩
  rw [Patch.vectorTor, Pi.smul_apply,
    (tangent_iff s h _).mp (hv _ ((wall s _).mpr h)), smul_zero]

variable [Period]

lemma cyl (a w) (p) :
    (s.freq (s.focus p))ᵀ *ᵥ s.vectorCyl a w p = s.weight a p • w (s.focus p) := by
  rw [Patch.vectorCyl,mulVec_smul,mulVec_mulVec,← transpose_mul,s.cot_freq,transpose_one,one_mulVec]

lemma tangent [BaseAPI] (a) {w : V 4 → V 4} (hw : ∀ x : V 4, x 3 = 0 → w x 3 = 0) :
    IsTangent (s.vectorCyl a w) := by
  intro p hp
  by_cases h : s.valid p
  · have zp : Per ESU.z := by intro; rfl
    have e {f : ESU → ℝ} (hf : Per f) := Page.Per.eq_of_cdist .cyl hf (s.pt_focus h)
    have hx := (wall s _).mp ((e zp).trans hp)
    have ez (i) : Ederiv i ESU.z (s.pt (s.focus p)) = Ederiv i ESU.z p := e (zp.ederiv cm i)
    simp only [← ez]
    rw [tangent_iff s hx, cyl, Pi.smul_apply, hw _ hx, smul_zero]
  simp only [Patch.vectorCyl, Patch.weight, ite_eq_right h, zero_smul, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero]

end Fields

section Jets

variable {b : Budget} {A B : Hy ℝ}

lemma dir_bump {a : Hy (V n → ℝ)} (ha : Bump b A a)
    {w : Hy (V n → V n)} (hw : TorCoeff b B w) : Bump b (A*B) (bumpDir w a) where
  supp := by
    obtain ⟨r,h,h'⟩ := ha.supp
    refine ⟨r,h,?_⟩
    filter_upwards [h'] with _ h''
    intro x hx
    exact Finset.sum_eq_zero fun _ _ => by rw [(off_eventually h'' hx).pd_eq,pd_zero,mul_zero]
  jet x := AllJetAt.sum (f := fun i y => w y i * pd i a y) fun i _ =>
    (((hw.jet x).apply i).mul ((ha.jet x).pd i)).mono (.of_ev_eq (.of_forall (mul_comm _ _)))

lemma jet_rotate {M : Hy (V 4 → Mat 4 4)} {w : Hy (V 4 → V 4)} {x : Hy (V 4)}
    (hM : AllJetAt b 1 M x) (hw : AllJetAt b B w x) :
    AllJetAt b B (fun y => (M y)ᵀ *ᵥ w y) x := by
  refine AllJetAt.pi fun j =>
    AllJetAt.sum (s := Finset.univ) (f := fun i y => M y i j * w y i) fun i _ => ?_
  have h : AllJetAt b 1 (fun y => M y i j) x := fun k => jet_entry (d := .cyl) (hM k) i j
  simpa only [one_mul] using h.mul (hw.apply i)

variable [LocalGeoAPI]

lemma tor_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy (V n → ℝ)} (ha : Bump b A a) {f : Hy (V n → E)}
    (hf : ∀ x : Hy (V n), Ev (‖x‖ ≤ 25/64) → AllJetAt b B f x) :
    TorCoeff b (A*B) (fun x => a (intoCube x) • f (intoCube x)) where
  per := .of_forall fun x k => by simp only [intoCube_add]
  jet x := by
    by_cases h : Ev (‖intoCube x‖ ≤ 25/64)
    · have h' := (ha.jet _).smul (hf (intoCube x) h)
      have e : Ev (intoCube x = (intoCube x - x) + x) :=
        .of_forall (sub_add_cancel _ _).symm
      apply (AllJetAt.comp_add_left (intoCube x - x) (h'.congr_point e)).congr
      filter_upwards [h] with _ hx
      filter_upwards [eventually_intoCube (box_lt hx)] with y hy
      rw [hy, show y - x + intoCube x = intoCube x - x + y by abel]
    · apply AllJetAt.zero.congr
      filter_upwards [ev_not.mpr h,ha.inCube] with _ hx hs
      filter_upwards [continuous_norm_intoCube.continuousAt.eventually
        (lt_mem_nhds (lt_of_not_ge hx))] with y hy
      rw [hs _ hy, zero_smul]

lemma vectorCyl_eq [Period] (s : Patch) (a w) :
    s.vectorCyl a w = s.pushFn a (fun y => s.half y • ((s.cot y)ᵀ *ᵥ w y)) := by
  funext p
  rw [Patch.vectorCyl, Patch.weight, Patch.pushFn]
  split
  · rw [smul_smul,div_mul_cancel₀ _ (s.half_pos _).ne']
  · rw [zero_smul]

end Jets

theorem provideVector [LocalGeoAPI] [BaseAPI] [LocalSobPhysPatch]
    [LocalSobDiffPatch] [LocalSobBdPatch] : LocalSobVector where
  mom_pull _ _ hs hd _ hp hv _ ht hw he :=
    Momentum.Pairing.momentum ⟨hs,hd,hp,hv,ht,hw,he⟩
  coeffTor_pt _ _ _ _ hx := by rw [Patch.coeffTor, intoCube_eq (box_lt hx)]
  vectorTor_pt _ _ _ _ hx := by rw [Patch.vectorTor, intoCube_eq (box_lt hx)]
  vectorCyl_pt s a w x hx := by
    have e := Fields.cyl s a w (s.pt x)
    rwa [Patch.weight, ite_eq_left (s.valid_pt _), s.focus_pt hx] at e
  tangent_vectorTor := Fields.tor
  tangent_vectorCyl s a := Fields.tangent s a
  torCoeff_coeffTor s _ ha _ _ _ _ hf :=
    tor_local ha (fun _ hx => Patch.jet_of_coeff s hf hx)
  torCoeff_vectorTor s _ ha _ hv :=
    tor_local ha (fun _ hx =>
      jet_rotate (Patch.jet_freq s _ hx) (Patch.jet_of_coeff s hv hx))
  coeff_vectorCyl s _ ha _ hw := by
    simp only [vectorCyl_eq]
    apply Bump.coeff_pushFn ha
    intro x hx
    simpa only [one_mul] using
      (Patch.jet_half s _ hx).smul (jet_rotate (Patch.jet_cot s _ hx) (hw x hx))
  torCoeff_of_local := tor_local
  bump_bumpDir := dir_bump

/-- Assembly of the Sobolev localization API. -/
theorem provider [BaseAPI] [LocalGeoAPI] [PaneAPI] : LocalSobAPI :=
  haveI := providePhysCyl
  haveI := provideDiffCyl
  haveI := provideBdCyl
  ⟨provideRep, providePhysSpace, providePhysCyl,
    provideDiffSpace, provideDiffCyl, provideBdSpace, provideBdCyl,
    provideTemporal, provideMatrix, provideVector, provideMesh⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Localization.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Localization
