module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyExtra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.GalaxyWindowOperators
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.ReflectDecay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsErgoHSum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.GalaxyWindowScalar

/-!
# Deep locality

For ADS Y setup. We prove deep locality criteria, operations, and
locality/use of windows via agreement in a galaxy.

* `brightGate`: keep rapid window tails through diagonalization.
* `makeSeparated`: off-diagonal smoothing for the operator calculus.
* `high`, `ad`: deep locality criteria from cost improvements.
* `block`: automatic deep locality in a block, by clock commutation.
* `makeDiagonal`: transfer methods from blocks.
* `transitionGate`: frequency transitions after diagonalization.

Stability and applications:

* Rough deep operators are negligibly smoothing between distant tiles.
* Composition works despite changes of lane and order losses.
* The inverse by Neumann series is again deep (in L²).
* Deep operators preserve agreement in a galaxy (negligible errors).

At the end we assemble `GalaxyAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

noncomputable section
open scoped FilterAll

section
namespace Sky
open scoped DiagGate

open Micro Ultra

section
variable [Request] [Design]

/-! ## Scale facts -/

lemma hugeMinv [Scene] : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  price [ha]

lemma sameMinv [Scene] : m⁻¹ ≐[coarse] 1 :=
  hugeMinv.same_poly

lemma strictMinv [Scene] : 1 ≺[faint] m⁻¹ :=
  hugeMinv.one_strict

omit [Request] [Design] in
theorem makeScales : StarFacts.Scales where
  paneCount_coarse := by
    intro _ _ _
    change Nat.cast ⌈Years.Yperiod⌉₊ ≲[coarse] 1
    unfold Years.Yperiod Years.Yradius
    price [sameMinv]
  paneCount_faint := by
    intro _ _ _ _
    change Nat.cast ⌈Years.Yperiod⌉₊ ≲[faint] 1
    unfold Years.Yperiod Years.Yradius
    refine hugeMinv.bound_subpow_iff.mpr (fun ε hε hp => ?_)
    obtain ⟨a, ha⟩ := std_zero_iff.mp hε
    price [ha, hp]

section
variable [Scene]

/-- Negligibility via countably many tests. -/
lemma tiny_iff {x : Hy ℝ} :
    x ≺[coarse] 1 ↔ ∀ n : ℕ, Ev (|x| ≤ m ^ n) := by
  rw [hugeMinv.strict_poly_iff]
  constructor
  · intro h n
    price [h _ (.const (n : ℝ))]
  intro h p hp
  obtain ⟨a, ha⟩ := std_zero_iff.mp hp
  obtain ⟨n, hn⟩ := exists_nat_gt a
  price [hn, h n, ha]

lemma tiny_op {I J : Type} {w : Hy (Wt I)} {z : Hy (Wt J)} {T : Hy (MatOp I J)} :
    RMB coarse.Little w z T 1 ↔ ∀ n : ℕ, Ev (MBd w z T (m ^ n)) := by
  constructor
  · rintro ⟨x, hx, he⟩ n
    have h : x ≺[coarse] 1 := by price [he]
    exact filter_all _ => Bd.mono ¡hx ((le_abs_self x).trans ¡(tiny_iff.mp h n))
  intro h
  refine RBd.iff.mpr ⟨(h 0).mono (Bd.maps ·), .inr (tiny_iff.mpr fun n => ?_)⟩
  filter_upwards [h n] with _ ht
  rw [abs_of_nonneg (Bd.maps ht).self.nonneg]
  exact Bd.bdNorm_le ht

lemma threshold {s t : Hy ℝ} :
    FarArc s t ↔ ∃ q : {q : ℚ // (0 : ℝ) < q}, Ev (d ^ (-(q.val : ℝ)) ≤ arc s t) := by
  constructor
  · rintro ⟨ε, hε, h⟩
    obtain ⟨q, hq, hl⟩ := exists_rat_btwn hε
    refine ⟨⟨q, hq⟩, ?_⟩
    change Ev (d ^ (-(q : ℝ)) ≤ arc s t)
    price [hl, h]
  · rintro ⟨q, h⟩
    exact ⟨_, q.property, h⟩

end

section
variable [Blocks] {I J : Type}

lemma family {α : Type}
    (X : [Track] → Hy (α → COp I J)) (P : [Track] → Hy (α → Prop))
    (h : ∀ [Track] (a : Hy α), Ev (P a) → Deep (X a)) :
    DiagGate (∀ a : Hy α, Ev (takeDiag P a) → Deep (takeDiag X a)) := by
  let test (q : {q : ℚ // (0 : ℝ) < q}) (n : ℕ) : Across :=
    ∀ a (i j : Pane), P a → d ^ (-(q.val : ℝ)) ≤ arc (mark i) (mark j) →
      MBd 1 1 (tile i ⊚ X a ⊚ tile j) (m ^ n)
  have gate : DiagGate (∀ q n, Ev (takeDiag (test q n))) := by
    refine DiagGate.all fun q => DiagGate.all fun n => DiagGate.transfer ?_
    intro _
    refine ev_forall.mpr fun a => ev_forall'.mpr fun i => ev_forall'.mpr fun j => ?_
    refine ev_imp.mpr fun hp => ev_imp.mpr fun hd => ?_
    exact tiny_op.mp (h a hp i j (threshold.mpr ⟨q, hd⟩)) n
  refine gate.mono (fun hall a hp i j hd => ?_)
  obtain ⟨q, hq⟩ := threshold.mp hd
  refine tiny_op.mpr (fun n => ?_)
  exact filter_all _ => (¡(hall q n)) a i j ¡hp ¡hq

lemma diagOp (X : [Track] → Hy (COp I J)) (h : ∀ [Track], Deep X) :
    DiagGate (Deep (takeDiag X)) :=
  (family (α := Unit) (fun _ => X) (fun _ => True) (fun _ _ => h)).mono
    fun g => g () (.of_forall trivial)

end

omit [Request] [Design] in
theorem makeDiagonal [RoughAPI] [StarFacts.DeepBuilders] :
    StarFacts.Diagonal where
  deep_gate {_ _ _ _ _ P} h := family id P h
  deep_family X P h := family X P h
  deep_transfer X h := diagOp X h
  deep_station T _ h := diagOp T (deep_block (h.rough.mono_budget (Budget.base_le _)) .rfl)

/-! ## Rapid decay

Suppose we have arbitrarily many inverse powers of a large parameter,
with subpower losses. -/

lemma rapidTiny [Scene] {L x A : Hy ℝ} (hl : 1 ≺[faint] L)
    (ha : A ≲[coarse] 1) (h : ∀ n : ℕ, L ^ n * x ≲[faint] A) :
    x ≺[coarse] 1 := by
  have hd : L⁻¹ ≺[faint] 1 := by price [hl]
  exact Budget.decay hd ha fun n => by price [hl, h n]

lemma blockFar [Block] {s t : Hy ℝ} (h : FarArc s t) :
    1 ≺[faint] 1 + arc s t := by
  obtain ⟨ε, hε, h⟩ := h
  price [hε, h, strictMinv]

section
variable [Blocks]

/-- A fixed rapid decay modulus can still guarantee negligibility on
the diagonal, provided it applies *internally*, even at nonstandard
exponents. The diagonal has to be chosen appropriately, so here we
could allow countably many fixed moduli but not arbitrary ones.
For families we use moduli uniform in their parameters. -/
lemma rapidGate (C : ℕ → ℝ) :
    DiagGate (∀ s t x : Hy ℝ, FarArc s t →
      Ev (∀ n, (1 + arc s t) ^ n * |x| ≤ C n) → x ≺[coarse] 1) := by
  let test (q : {q : ℚ // (0 : ℝ) < q}) (k : ℕ) : Across :=
    ∀ s t x, d ^ (-(q.val : ℝ)) ≤ arc s t →
      (∀ n, (1 + arc s t) ^ n * |x| ≤ C n) → |x| ≤ m ^ k
  have gate : DiagGate (∀ q k, Ev (takeDiag (test q k))) := by
    refine DiagGate.all fun q => DiagGate.all fun k => DiagGate.transfer ?_
    intro _
    refine ev_forall.mpr fun s => ev_forall.mpr fun t => ev_forall.mpr fun x => ?_
    refine ev_imp.mpr fun hd => ev_imp.mpr fun h => tiny_iff.mp ?_ k
    refine rapidTiny (blockFar (threshold.mpr ⟨q, hd⟩)) .rfl fun n => ?_
    have hs : Ev (0 ≤ arc s t) := .of_forall (arc_nonneg ..)
    price [hs, ev_forall.mp h n]
  refine gate.mono fun hall s t x hd h => ?_
  obtain ⟨q, hq⟩ := threshold.mp hd
  exact tiny_iff.mpr fun k => filter_all _ => (¡(hall q k)) s t x ¡hq ¡h

lemma windowGate (F : [Period] → Pane → ℝ → ℝ)
    (h : ∀ n k : ℕ, ∃ C, ∀ [Period] i t,
      (1 + arc t (mark i)) ^ n * |iteratedDeriv k (F i) t| ≤ C) :
    DiagGate (∀ k : ℕ, ∀ {i : HPane} {t : Hy ℝ}, FarArc t (mark i) →
      iteratedDeriv k (F i) t ≺[coarse] 1) := by
  choose C hC using h
  refine DiagGate.all fun k => (rapidGate (fun n => C n k)).mono ?_
  exact fun g _ _ hd => g _ _ _ hd (.of_forall fun n => hC n k ..)

/-- Securing the rapid window tails for diagonal use. -/
@[diag_gate] public theorem brightGate [GalaxyAPI] : DiagGate BrightSky :=
  ((windowGate _ filmFn_decay).and (windowGate _ paneFn_decay)).mono fun h => ⟨h.1, h.2⟩

end

/-! ## From tails to mosaics -/

section
variable [StarFacts.Scales] [Scene]

lemma count (s : [UIdx] → Finset Pane) :
    Nat.cast s.card ≲[coarse] 1 := by
  have le : Ev (s.card ≤ paneCount) := by
    refine .of_forall ?_
    intro _
    simpa only [Fintype.card_fin] using s.card_le_univ
  price [le, paneCount_coarse]

lemma sumTiny {s : [UIdx] → Finset Pane} {f : [UIdx] → Pane → ℝ}
    (h : ∀ i : HPane, Ev (i ∈ s) → f i ≺[coarse] 1) :
    (∑ i ∈ s, f i) ≺[coarse] 1 := by
  have hh : (∑ i ∈ s, f i) ≺₀[coarse] 1 :=
    GRel.hsum_card (count s) (fun i hi => .inr (h i hi))
  price [hh]

variable [StarFacts.Partitions] [BrightSky]

lemma tail (k : ℕ)
    (s : [UIdx] → Finset Pane) {t : Hy ℝ}
    (h : ∀ i : HPane, Ev (i ∈ s) → FarArc t (mark i)) :
    iteratedDeriv k (mosaicFn s) t ≺[coarse] 1 := by
  have eq [UIdx] : iteratedDeriv k (mosaicFn s) t = ∑ i ∈ s, iteratedDeriv k (paneFn i) t :=
    iteratedDeriv_fun_sum (fun i _ => ((pane_narrow i).smooth.of_le (by
      rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  simp only [eq]
  exact sumTiny fun i hi => paneFn_tail k (h i hi)

lemma center (k : ℕ)
    (s : [UIdx] → Finset Pane) {t : Hy ℝ}
    (h : ∀ i : HPane, Ev (i ∉ s) → FarArc t (mark i)) :
    iteratedDeriv k (1 - mosaicFn s) t ≺[coarse] 1 := by
  have eq [UIdx] : 1 - mosaicFn s = mosaicFn sᶜ := by
    funext t
    simp only [mosaicFn, Pi.sub_apply, Pi.one_apply, sub_eq_iff_eq_add]
    rw [s.sum_compl_add_sum, sum_paneFn]
  simp only [eq]
  exact tail k _ fun i hi => h i (hi.mono (Finset.mem_compl.mp ·))

end

omit [Request] [Design] in
theorem makeTails [StarFacts.Scales] [StarFacts.Partitions] : StarFacts.Tails where
  mosaicFn_tail k s _ h := tail k s h
  mosaicFn_center k s _ h := center k s h
  WideFn_tail k i t h := by
    refine tail k (wideSet i) fun j hj => ⟨1, zero_lt_one, ?_⟩
    filter_upwards [h, hj] with _ h hj
    simp only [wideSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [arc_comm] at hj
    rw [Real.rpow_neg_one]
    linarith [arc_triangle t (mark j) (mark i)]
  WideFn_center k i t h := by
    refine center k (wideSet i) fun j hj => farArc_of_bound zero_lt_one ?_
    have hh : Ev (d⁻¹ / 2 ≤ arc t (mark j)) := by
      filter_upwards [h, hj] with _ h hj
      simp only [wideSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      rw [arc_comm] at h
      linarith [arc_triangle (mark i) t (mark j)]
    price [hh]

end

/-! ## Off-diagonal smoothing

By commuting with a coefficient which takes different constant
values on two regions. -/

variable {I J K L : Type}

lemma ad_step {X : MatOp I J} {T : MatOp J K} {Y : MatOp K L}
    {P : MatOp J J} {Q : MatOp K K} {w x y z}
    (hp : MMaps x x P) (hq : MMaps y y Q)
    (hx : MMaps w x X) (ht : MMaps x y T) (hy : MMaps y z Y)
    (h₁ : P ⊚ X = 0) (h₂ : Y ⊚ Q = Y) :
    Y ⊚ (Q ⊚ T - T ⊚ P) ⊚ X = Y ⊚ T ⊚ X := by
  rw [MatOp.sub_mul, ht.mul_assoc hp hx, h₁, MatOp.mul_zero, sub_zero,
    hq.mul_assoc ht hx, ← hy.mul_assoc hq (ht.mul hx), h₂]

section
variable [RoughAPI] [HPeriod]

lemma lane [Fintype I] [Fintype J] {g : Budget} {A : Hy ℝ} {X : Hy (COp I J)}
    (h : Smooth g A 0 X) (a : Lane) : Shift g A 0 a a X := by
  cases a
  · exact h.rough.shift
  · exact (h.tt le_rfl).shift

lemma separate [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {T : Hy (COp J K)} {X : Hy (COp I J)} {Y : Hy (COp K L)}
    {A B C : Hy ℝ} {u v w : ℝ} {a b c e : Lane} {g : Budget}
    {f : Hy (ESU → ℂ)}
    (ht : Rough g B v b c T)
    (hx : Shift g C w a b X) (hy : Shift g A u c e Y)
    (hf : Coeff g 1 f)
    (h₁ : Ev (scalarOp f ⊚ X = 0)) (h₂ : Ev (Y ⊚ scalarOp f = Y))
    (p : ℝ) : Shift g (A * (B * C)) p a e (Y ⊚ T ⊚ X) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (u + (v + w) - p)
  induction n generalizing T v with
  | zero =>
    push_cast at hn
    exact (hy.mul (ht.shift.mul hx)).order (sub_neg.mp hn).le
  | succ n ih =>
    refine (ih (ht.ad (g := .scalar f) hf) ?_).congr ?_
    · change u + (v - 1 + w) - p < n
      push_cast at hn
      linarith
    exact filter_all _ => ad_step
      ¡((hf.rough_scalarOp (I := J) (i := b)).shift.omb (add_zero (0 + u + v)).le).maps
      ¡((hf.rough_scalarOp (I := K) (i := c)).shift.omb (add_zero (0 + u)).le).maps
      ¡(hx.omb (t := 0 + u + v) le_rfl).maps
      ¡(ht.shift.omb (t := 0 + u) le_rfl).maps
      ¡(hy.omb (t := 0) le_rfl).maps ¡h₁ ¡h₂

end

section
variable [StarFacts.Partitions] [StarFacts.Unions]

section
variable [Period] [Fintype I]

def pad (i : Pane) : Finset Pane :=
  Finset.univ.filter fun j => arc (mark i) (mark j) < 2

lemma pad_active (i : Pane) :
    tile i ⊚ quilt (pad i) = tile (I := I) i := by
  rw [quilt_sum, MatOp.mul_sum]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans ?_
  · intro j _ hj
    simp only [pad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact tile_disjoint (by linarith)
  rw [← MatOp.mul_sum, sum_tile, MatOp.mul_one]

lemma pad_dark {i j : Pane} (h : 4 ≤ arc (mark i) (mark j)) :
    quilt (pad i) ⊚ tile (I := I) j = 0 := by
  rw [quilt_sum, MatOp.sum_mul]
  refine Finset.sum_eq_zero fun k hk => tile_disjoint ?_
  have := (Finset.mem_filter.mp hk).2
  linarith [arc_triangle (mark i) (mark k) (mark j)]

omit [StarFacts.Unions] in
lemma pad_fn (i : Pane) {t : ℝ} (h : 3 ≤ arc t (mark i)) :
    quiltFn (pad i) t = 0 := by
  refine Finset.sum_eq_zero fun k hk => tileFn_zero ?_
  have := (Finset.mem_filter.mp hk).2
  rw [arc_comm] at this
  linarith [arc_triangle t (mark k) (mark i)]

end

theorem makeSeparated [RoughAPI] [StarFacts.Uniform] :
    StarFacts.Separated where
  separated := separate
  tile_separated := by
    intro _ _ _ _ _ _ _ _ _ _ g i _ h hij p
    simpa only [mul_one, one_mul] using
      separate h (lane (smooth_tile _ _) _) (lane (smooth_tile _ _) _)
        (coeff_quiltFn g (pad i)) (hij.mono (pad_dark ·)) (.of_forall (pad_active _)) p

end

/-! ## Arbitrarily many powers by high-pass estimates
or scalar commutators -/

section
variable [Request] [Design] [Scene]

lemma powers {X : Hy (COp I J)} {ε : ℝ} (hp : 0 < ε) (C : ℝ) (n₀ : ℕ)
    (h : ∀ n : ℕ, n₀ ≤ n → OMB faint 1 1 X (m ^ (ε * n - C))) :
    RMB coarse.Little 1 1 X 1 := by
  refine tiny_op.mpr fun n => ?_
  obtain ⟨k, hks⟩ := exists_nat_gt (max (n₀ : ℝ) ((n + C) / ε))
  have hk₀ : n₀ ≤ k := by exact_mod_cast ((max_lt_iff.mp hks).1).le
  have hk : n + C < k * ε := (div_lt_iff₀ hp).mp ((max_lt_iff.mp hks).2)
  obtain ⟨b, hb, he⟩ := h k hk₀
  have hh : Ev (b ≤ m ^ n) := by price [hk, he, strictMinv]
  exact filter_all _ => MBd.mono ¡hb ¡hh

lemma high [RoughAPI] [StarFacts.Separated] [Fintype I] [Fintype J]
    {X : Hy (COp I J)} {a b} {ε : ℝ} (hp : 0 < ε) (C : ℝ) (n₀ : ℕ)
    (h : ∀ n : ℕ, n₀ ≤ n → Rough faint (m ^ (ε * n - C)) n a b X) :
    Deep X := by
  intro i j hd
  have h4 := (hd.large 4).mono (le_of_lt ·)
  exact powers hp C n₀ fun n hn => ((h n hn).tile_separated h4 0).l2

lemma ad [StarFacts.Partitions] [StarFacts.Shutters]
    [StarFacts.Unions] [StarFacts.Uniform] [Fintype I] [Fintype J]
    {X : Hy (COp I J)} {ε : ℝ} (hp : 0 < ε)
    (h : ∀ (f : Hy (ESU → ℂ)), Coeff .base 1 f → ∀ n : ℕ,
      OMB faint 1 1 (adWord (List.replicate n (.scalar f)) X) (m ^ (ε * n))) :
    Deep X := by
  intro i j hd
  let f : Hy (ESU → ℂ) := fun x => quiltFn (pad i) x.1
  let Y (n : ℕ) : Hy (COp I J) := adWord (List.replicate n (.scalar f)) X
  have hy (n) : OMB faint 1 1 (Y n) (m ^ (ε * n)) :=
    h f (coeff_quiltFn ..) n
  have hi : OMB faint 1 1 (tile (I := J) i) 1 :=
    ⟨_, .of_forall (tile_shutter i).mbd, .rfl⟩
  have hj : OMB faint 1 1 (tile (I := I) j) 1 :=
    ⟨_, .of_forall (tile_shutter j).mbd, .rfl⟩
  refine powers hp 0 0 fun n _ => ?_
  have eq : Ev (tile i ⊚ Y n ⊚ tile j = tile i ⊚ X ⊚ tile j) := by
    induction n with
    | zero => apply Ev.of_forall; simp [Y]
    | succ n ih =>
      filter_upwards [ih (Nat.zero_le _), hi.maps, hj.maps, (hy n).maps, hd.large 4]
        with _ ih hi hj hm h4
      rw [show Y (n + 1) = (Probe.scalar f).ad (Y n) by
        simp only [Y, List.replicate_succ, adWord_cons]]
      exact (ad_step (quilt_shutter _).mbd.maps (quilt_shutter _).mbd.maps
        hj hm hi (pad_dark h4.le) (pad_active _)).trans ih
  simpa only [mul_one, one_mul, sub_zero] using (hi.mul ((hy n).mul hj)).congr eq

end

/-! ## Clock commutator

Between the two tiles it gives a clock difference, of size comparable
to arc distance. Bounded errors due to the width of the tiles can be
absorbed. -/

open MeasureTheory

section
variable [Period]

def Z : COp I I := scalarOp (clockFn true)

def phase (t : ℝ) : ℂ := Period.rad * tchar 1 t

lemma chord (s t : ℝ) :
    arc s t ≤ 2 * ‖phase s - phase t‖ ∧ ‖phase s - phase t‖ ≤ arc s t := by
  have eq := tchar_add 1 (s - t) t
  rw [sub_add_cancel] at eq
  have e : phase s - phase t =
      (tchar 1 (s - t) - 1) * Period.rad * tchar 1 t := by
    rw [phase, phase, eq]
    ring
  rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Period.rad_pos.le,
    norm_tchar, mul_one]
  simpa only [arc, sub_zero] using WindowScalar.chord (s - t)

lemma mem : MemLp (clockFn true) 2 cylVol := by
  refine MemLp.of_bound ?_ Period.rad ?_
  · unfold clockFn tchar
    fun_prop
  exact Filter.Eventually.of_forall fun p => by simp [clockFn, abs_of_pos Period.rad_pos]

def offset (i : Pane) : ESU → ℂ := (clockFn true) - (fun _ => phase (mark i))

def err (i : Pane) : COp I I := scalarOp (offset i) ⊚ quilt (pad i)

variable [BaseAPI] [Fintype I]

lemma comm {g : ℝ → ℝ} {X} (h : Shutter g X) [StarFacts.Shutters]
    {f : ESU → ℂ} (m : MemLp f 2 cylVol) :
    scalarOp f ⊚ X I = X I ⊚ scalarOp f := by
  rw [h.eq_scalar, scalarOp_mul_scalarOp m h.memLp, scalarOp_mul_scalarOp h.memLp m]
  exact congrArg scalarOp (funext fun _ => mul_comm ..)

omit [Fintype I] in
lemma off (i : Pane) :
    scalarOp (offset i) = Z (I := I) - phase (mark i) • 1 := by
  rw [offset, map_sub, scalarOp_const]; rfl

variable [StarFacts.Shutters] [StarFacts.Unions] [StarFacts.Partitions]

lemma error (i : Pane) : MBd 1 1 (err (I := I) i) 3 := by
  have hq := quilt_shutter (pad i)
  have hm : MemLp (offset i) 2 cylVol := mem.sub (memLp_const _)
  rw [err, hq.eq_scalar, scalarOp_mul_scalarOp hm hq.memLp]
  refine mbd_scalarOp (hm.aestronglyMeasurable.mul (hq.memLp (p := 2)).aestronglyMeasurable) (Filter.Eventually.of_forall fun p => ?_)
  rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total 3 (arc p.1 (mark i)) with h | h
  · rw [pad_fn i h, abs_zero, mul_zero]; norm_num
  · exact (mul_le_mul_of_nonneg_left (hq.bound _) (norm_nonneg _)).trans
      ((mul_one _).trans_le ((chord _ _).2.trans h))

omit [BaseAPI] [StarFacts.Unions] [StarFacts.Partitions] in
lemma laneMaps {f : ℝ → ℝ} {X} (h : Shutter f X) (a : Lane) (s : ℝ) :
    MMaps (a.wt s) (a.wt s) (X I) := by
  cases a
  · exact h.full_maps s
  · exact h.temp_maps s

variable [Fintype J]

def wrap (i j : Pane) (T : COp I J) : COp I J :=
  tile i ⊚ T ⊚ tile j

def opNorm (T : COp I J) := bdNorm 1 1 T.run

def adZ (T : COp I J) := Z ⊚ T - T ⊚ Z

lemma step {T : COp I J} {a b : Lane} {s t : ℝ} {i j : Pane}
    (ht : MMaps (a.wt s) (b.wt t) T)
    (zi : MMaps (b.wt t) (b.wt t) (Z (I := J)))
    (zj : MMaps (a.wt s) (a.wt s) (Z (I := I)))
    (h : MMaps 1 1 (wrap i j T)) (h' : MMaps 1 1 (wrap i j (adZ T)))
    (hd : 100 ≤ arc (mark i) (mark j)) :
    (1 + arc (mark i) (mark j)) * opNorm (wrap i j T) ≤
      4 * opNorm (wrap i j (adZ T)) := by
  let Y := wrap i j T
  have hi := laneMaps (I := J) (tile_shutter i) b t
  have hj := laneMaps (I := I) (tile_shutter j) a s
  have ym : MMaps (a.wt s) (b.wt t) Y := hi.mul (ht.mul hj)
  have commZ (l : Pane) {K : Type} [Fintype K] :
      Z ⊚ tile l = tile (I := K) l ⊚ Z := comm (tile_shutter l) mem
  have chain : wrap i j (adZ T) = Z ⊚ Y - Y ⊚ Z := by
    unfold Y wrap adZ
    rw [MatOp.sub_mul, MatOp.mul_sub, zi.mul_assoc ht hj, ht.mul_assoc zj hj,
      ← hi.mul_assoc zi (ht.mul hj), ← commZ i, zi.mul_assoc hi (ht.mul hj),
      commZ j, hi.mul_assoc (ht.mul hj) zj, ht.mul_assoc hj zj]
  have pi := laneMaps (I := J) (quilt_shutter (pad i)) b t
  have pj := laneMaps (I := I) (quilt_shutter (pad j)) a s
  have mi := zi.sub (MMaps.one.smul (phase (mark i)))
  have mj := zj.sub (MMaps.one.smul (phase (mark j)))
  have left : err i ⊚ Y = Z ⊚ Y - phase (mark i) • Y := by
    have active : quilt (pad i) ⊚ Y = Y := by
      unfold Y wrap
      rw [← pi.mul_assoc hi (ht.mul hj), (quilt_shutter _).comm (tile_shutter i), pad_active]
    rw [err, off, mi.mul_assoc pi ym, active, MatOp.sub_mul, MatOp.smul_mul, MatOp.one_mul]
  have right : Y ⊚ err j = Y ⊚ Z - phase (mark j) • Y := by
    have active : Y ⊚ quilt (pad j) = Y := by
      unfold Y wrap
      rw [hi.mul_assoc (ht.mul hj) pj, ht.mul_assoc hj pj, pad_active]
    have mo : MemLp (offset j) 2 cylVol := mem.sub (memLp_const _)
    rw [err, comm (quilt_shutter _) mo, off, ← ym.mul_assoc pj mj, active,
      MatOp.mul_sub, MatOp.mul_smul, MatOp.mul_one]
  let δ := phase (mark i) - phase (mark j)
  have eq : δ • Y = wrap i j (adZ T) - err i ⊚ Y + Y ⊚ err j := by
    rw [chain, left, right]
    unfold δ
    rw [sub_smul]
    abel
  have byc : MBd 1 1 Y (opNorm Y) := h.self
  let r := opNorm (wrap i j (adZ T))
  have cost : MBd 1 1 (δ • Y) (r + 3 * opNorm Y + opNorm Y * 3) := by
    rw [eq]
    exact (h'.self.sub ((error i).mul byc)).add (byc.mul (error j))
  have ge : arc (mark i) (mark j) ≤ 2 * ‖δ‖ := (chord _ _).1
  have pos : 0 < ‖δ‖ := by linarith only [ge, hd]
  have fin := cost.smul δ⁻¹
  rw [norm_inv, inv_smul_smul₀ (norm_pos_iff.mp pos)] at fin
  have paid := (le_inv_mul_iff₀ pos).mp (Bd.bdNorm_le fin)
  change ‖δ‖ * opNorm Y ≤ _ at paid
  change _ * opNorm Y ≤ 4 * r
  linarith only [paid, byc.nonneg, mul_le_mul_of_nonneg_right hd byc.nonneg,
    mul_le_mul_of_nonneg_right ge byc.nonneg]

end

section
variable [BaseAPI] [StarFacts.Shutters] [StarFacts.Partitions] [StarFacts.Unions]

section
variable [RoughAPI] [StarFacts.Separated] [Request] [Design] [Block]

omit [BaseAPI] [StarFacts.Shutters] [StarFacts.Partitions] [StarFacts.Unions]
  [StarFacts.Separated] in
lemma Z_maps [Fintype I] (a : Lane) (s : ℝ) :
    Ev (MMaps (a.wt s) (a.wt s) (Z (I := I))) :=
  (((coeff_clockFn (b := faint) true).rough_scalarOp (i := a)
    (I := I)).shift.omb (add_zero s).le).maps

lemma block [Fintype I] [Fintype J]
    {X : Hy (COp I J)} {A : Hy ℝ} {k : ℝ} {a b}
    (h : Rough faint A k a b X) (ha : A ≲[coarse] 1) :
    Deep X := by
  intro i j hd
  let L : Hy ℝ := 1 + arc (mark i) (mark j)
  have cheap {k} {X : Hy (COp I J)} (h : Rough faint A k a b X) :
      OMB faint 1 1 (wrap i j X) A :=
    (h.tile_separated ((hd.large 4).mono (le_of_lt ·)) 0).l2
  refine RMB.iff.mpr ⟨(cheap h).maps, .inr (rapidTiny (blockFar hd) ha ?_)⟩
  change ∀ n : ℕ, L ^ n * opNorm (wrap i j X) ≲[faint] A
  intro n
  induction n generalizing k X with
  | zero =>
    simp only [pow_zero, one_mul]
    exact (RMB.iff.mp (cheap h)).2
  | succ n ih =>
    have g : Rough faint A (k - 1) a b (adZ X) :=
      h.ad (g := .clock true) trivial
    have st : Ev (L * opNorm (wrap i j X) ≤ 4 * opNorm (wrap i j (adZ X))) :=
      filter_all _ => step ¡(h.shift.omb (t := 0) le_rfl).maps
        ¡(Z_maps (I := J) b 0) ¡(Z_maps (I := I) a (0 + k))
        ¡(cheap h).maps ¡(cheap g).maps (le_of_lt ¡(hd.large _))
    have p : Ev (0 ≤ L * opNorm (wrap i j X)) :=
      (cheap h).maps.mono fun m =>
        mul_nonneg (add_nonneg zero_le_one (arc_nonneg ..)) m.self.nonneg
    simp only [pow_succ, mul_assoc]
    price [p, st, ih g]

end

end

/-! ## Frequency transitions

Keep spatial frequency and fiber index as parameters; no regularity
in those is needed. Regularity in temporal frequency gives decay, by
the same clock argument and finite differences. -/

open WindowScalar
open scoped ContDiff

section

def dropIdx (k : ℤ) (p : CIdx × I) : CIdx × I :=
  ((p.1.1 - k, p.1.2), p.2)

lemma drop_inj (k : ℤ) : Function.Injective (dropIdx (I := I) k) := by
  rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
  simp [dropIdx]

lemma drop_add (k l : ℤ) :
    dropIdx (I := I) k ∘ dropIdx l = dropIdx (k + l) := by
  funext p
  simp only [Function.comp_apply, dropIdx, sub_add_eq_sub_sub_swap]

variable [Period] (f : S3.Freq × I → ℝ → ℂ)

local notation "R" => Period.rad

def mode (n : ℕ) (p : CIdx × I) :=
  (R : ℂ) ^ n * diff (R⁻¹) (f (p.1.2, p.2)) n (tau p.1.1)

def beam (n : ℕ) : COp I I :=
  MatOp.diag (mode f n) ⊚ MatOp.reindex (dropIdx n)

lemma beam_init : beam f 0 = MatOp.diag (fun p => f (p.1.2, p.2) (tau p.1.1)) := by
  have h : dropIdx (I := I) ↑(0 : ℕ) = id := by ext <;> simp [dropIdx]
  rw [beam, h, MatOp.reindex_id, MatOp.mul_one]
  exact congrArg _ (funext fun p => by simp [mode, diff])

lemma z_phase [BaseAPI] :
    Z (I := I) = (R : ℂ) • MatOp.reindex (dropIdx 1) := by
  have e : clockFn true = (R : ℂ) • (fun x : ESU => tchar 1 x.1) := rfl
  rw [Z, e, map_smul, scalarOp_tchar]
  rfl

lemma ad_beam [BaseAPI] (n : ℕ) : adZ (beam f n) = beam f (n + 1) := by
  rw [adZ, beam, beam, z_phase, MatOp.smul_mul, MatOp.mul_smul,
    ← MatOp.mul_diag_assoc, MatOp.reindex_mul_diag, MatOp.diag_mul_assoc,
    MatOp.diag_mul_assoc, MatOp.reindex_mul_reindex, MatOp.reindex_mul_reindex,
    drop_add, drop_add, add_comm 1, Nat.cast_add, Nat.cast_one]
  refine MatOp.ext fun p q => ?_
  have e : tau (p.1.1 - 1) = tau p.1.1 + R⁻¹ := by
    simp only [tau, Int.cast_sub, Int.cast_one]
    ring
  rw [MatOp.sub_get, MatOp.smul_get, MatOp.smul_get, MatOp.diag_mul_get,
    MatOp.diag_mul_get, MatOp.diag_mul_get, smul_eq_mul, smul_eq_mul, Function.comp_apply]
  simp only [mode, dropIdx, e, diff]
  ring

lemma cheap_beam (hc : ∀ i, ContDiff ℝ ∞ (f i)) (n : ℕ) {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ i t, ‖iteratedDeriv n (f i) t‖ ≤ B) :
    MBd 1 1 (beam f n) B := by
  have g : MBd 1 1 (MatOp.diag (mode f n)) B := by
    refine MBd.diag hb fun p => ?_
    change 1 * ‖mode f n p‖ ≤ B * 1
    rw [mode, one_mul, mul_one, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Period.rad_pos.le]
    apply (mul_le_mul_of_nonneg_left
      (diff_bound (hc _) _ _ (h _) _) (pow_nonneg Period.rad_pos.le _)).trans
    rw [abs_of_pos (inv_pos.mpr Period.rad_pos), mul_left_comm, inv_pow,
      mul_inv_cancel₀ (pow_pos Period.rad_pos n).ne', mul_one]
  simpa only [beam, mul_one] using g.mul (MBd.reindex 1 (drop_inj n))

lemma flash [BaseAPI] [StarFacts.Shutters] [StarFacts.Partitions]
    [StarFacts.Unions] [Fintype I] (C : ℕ → ℝ)
    (hc : ∀ i, ContDiff ℝ ∞ (f i)) (h : ∀ n i t, ‖iteratedDeriv n (f i) t‖ ≤ C n)
    {i j : Pane} (hd : 100 ≤ arc (mark i) (mark j)) :
    let Y := wrap i j (MatOp.diag fun p => f (p.1.2, p.2) (tau p.1.1))
    MMaps 1 1 Y ∧ ∀ n, (1 + arc (mark i) (mark j)) ^ n * |opNorm Y| ≤
      4 ^ n * max 0 (C n) := by
  have hz : MMaps (Lane.F.wt 0) (Lane.F.wt 0) (Z (I := I)) := by
    rw [Lane.wt_zero, z_phase]
    exact (MBd.reindex 1 (drop_inj 1)).maps.smul _
  have g (n) := cheap_beam f hc n (le_max_left 0 (C n))
    (fun i t => (h n i t).trans (le_max_right ..))
  let y n := wrap i j (beam f n)
  have r (n) : MBd 1 1 (y n) (max 0 (C n)) := by
    simpa only [y, wrap, mul_one, one_mul] using
      (tile_shutter i).mbd.mul ((g n).mul (tile_shutter j).mbd)
  rw [← beam_init f]
  refine ⟨(r 0).maps, fun n => le_trans ?_
    (mul_le_mul_of_nonneg_left (Bd.bdNorm_le (r n)) (by positivity))⟩
  change _ * |opNorm (y 0)| ≤ _ * opNorm (y n)
  induction n with
  | zero =>
    have : 0 ≤ opNorm (y 0) := (r 0).maps.self.nonneg
    rw [pow_zero, pow_zero, abs_of_nonneg this]
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (by linarith)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold y
    rw [← ad_beam]
    exact step (by rw [Lane.wt_zero]; exact (g n).maps) hz hz
      (r n).maps (by rw [ad_beam]; exact (r _).maps) hd

end

/-! ## Uniformity for templated profiles -/

open Filter Topology

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}

structure Template (f : E → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  far : ∀ x, 2 < ‖x‖ → ∃ c : ℂ, ‖c‖ ≤ 1 ∧ f =ᶠ[𝓝 x] fun _ => c

lemma Template.bound [ProperSpace E] (hf : Template f) (D : ℝ) (n : ℕ) :
    ∃ C, ∀ a b : E, ‖a‖ ≤ D → ∀ t : ℝ,
      ‖iteratedDeriv n (fun s : ℝ => f (s • a + b)) t‖ ≤ C := by
  let F (m : ℕ) (p : (E × E) × ℝ) :=
    iteratedDeriv m (fun s : ℝ => f (s • p.1.1 + p.1.2)) p.2
  have hc (m) : ContDiff ℝ ∞ (F m) := by
    induction m with
    | zero =>
      simp only [F, iteratedDeriv_zero]
      exact hf.smooth.comp (by fun_prop)
    | succ m ih =>
      let G (p : (E × E) × ℝ) t := F m (p.1, t)
      have h : ContDiff ℝ ∞ (Function.uncurry G) :=
        ih.comp (by fun_prop)
      simp only [F, iteratedDeriv_succ]
      exact (h.fderiv contDiff_snd (by simp)).clm_apply contDiff_const
  have K := (isCompact_closedBall (0 : E) D).prod (isCompact_closedBall (0 : E) 2)
  obtain ⟨C, hC⟩ := K.exists_bound_of_continuousOn
    ((hc n).continuous.comp (continuous_id.prodMk (continuous_const (y := 0)))).continuousOn
  refine ⟨max C 1, fun a b ha t => ?_⟩
  rcases le_or_gt ‖t • a + b‖ 2 with h | h
  · have h' := hC (a, t • a + b) (by simpa using And.intro ha h)
    have eq := congrFun (iteratedDeriv_comp_add_const n
      (fun s : ℝ => f (s • a + b)) t) 0
    simp only [add_smul, add_assoc, zero_add] at eq
    rw [← eq]
    exact h'.trans (le_max_left ..)
  · obtain ⟨c, hc, e⟩ := hf.far _ h
    have ee : (fun s : ℝ => f (s • a + b)) =ᶠ[𝓝 t] fun _ => c :=
      (show ContinuousAt (fun s : ℝ => s • a + b) t by fun_prop).eventually e
    rw [ee.iteratedDeriv_eq n, iteratedDeriv_const]
    apply le_trans _ (le_max_right ..)
    split
    · exact hc
    · simp

variable [Request] [Design]

def Effect (f : E → ℂ) [Scene] : Prop :=
  ∀ {I : Type} [Fintype I] (a b : Hy (S3.Freq × I → E)),
    (∀ k : Hy (S3.Freq × I), ‖a k‖ ≲ 1) →
    Deep (MatOp.diag fun p : CIdx × I =>
      f (tau p.1.1 • a (p.1.2, p.2) + b (p.1.2, p.2)))

lemma Template.gate [BaseAPI] [GalaxyAPI] [Blocks] [ProperSpace E]
    (hf : Template f) : DiagGate (Effect f) := by
  choose C hC using hf.bound
  let D (d n : ℕ) := 4 ^ n * max 0 (C d n)
  have g : DiagGate (∀ (d : ℕ) (s t x : Hy ℝ), FarArc s t →
      Ev (∀ n, (1 + arc s t) ^ n * |x| ≤ D d n) → x ≺[coarse] 1) :=
    DiagGate.all fun d => rapidGate (D d)
  apply g.mono
  intro _ hall I _ a b ha i j hd
  obtain ⟨d, hd'⟩ : ∃ d : ℕ, Ev (∀ k, ‖a k‖ ≤ d) := by
    refine uniformize _ (.of_forall fun _ _ _ h h' => h'.trans (Nat.cast_le.mpr h)) fun k => ?_
    obtain ⟨c, _, h⟩ := ha k
    simp only [abs_norm, abs_one, mul_one] at h
    exact ⟨⌈c⌉₊, h.mono fun h => h.trans (Nat.le_ceil _)⟩
  let Y : Hy (COp I I) := wrap i j (MatOp.diag fun p =>
    f (tau p.1.1 • a (p.1.2, p.2) + b (p.1.2, p.2)))
  have g' : Ev (MMaps 1 1 Y ∧ ∀ n,
      (1 + arc (mark i) (mark j)) ^ n * |opNorm Y| ≤ D d n) := by
    filter_upwards [hd', hd.large 100] with _ hd' h
    exact flash (fun k t => f (t • a k + b k)) (C d)
      (fun _ => hf.smooth.comp (by fun_prop)) (fun n k => hC _ n _ _ (hd' k)) h.le
  exact RMB.iff.mpr ⟨g'.mono (·.1), .inr (hall d _ _ (opNorm Y) hd (g'.mono (·.2)))⟩

end

open Real (smoothTransition)

def halfLine (x : ℝ) : ℂ := smoothTransition x
def ball (x : ℝ × ℝ) : ℂ := smoothTransition (2 - x.1 ^ 2 - x.2 ^ 2)
def ring (x : ℝ × ℝ) : ℂ := smoothTransition (Real.sqrt (x.1 ^ 2 + x.2 ^ 2) - 1)

lemma halfLine_template : Template halfLine where
  smooth := Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff
  far x h := by
    rw [Real.norm_eq_abs, lt_abs] at h
    rcases h with h | h
    · refine ⟨1, norm_one.le, ?_⟩
      filter_upwards [lt_mem_nhds h] with y hy
      rw [halfLine, Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one]
    · refine ⟨0, (by simp), ?_⟩
      filter_upwards [gt_mem_nhds (show x < 0 by linarith)] with y hy
      rw [halfLine, Real.smoothTransition.zero_of_nonpos hy.le, Complex.ofReal_zero]

lemma square_large (x : ℝ × ℝ) (h : 2 < ‖x‖) :
    4 < x.1 ^ 2 + x.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff, lt_abs, lt_abs] at h
  rcases h with (h | h) | (h | h) <;> nlinarith

lemma ball_template : Template ball where
  smooth := halfLine_template.smooth.comp (by fun_prop)
  far x h := by
    refine ⟨0, (by simp), ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
    rw [ball, Real.smoothTransition.zero_of_nonpos (by linarith [square_large y hy]),
      Complex.ofReal_zero]

lemma ring_template : Template ring where
  smooth := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    let f (x : ℝ × ℝ) := x.1 ^ 2 + x.2 ^ 2
    have c : ContDiff ℝ ∞ f := by unfold f; fun_prop
    by_cases h : f x = 0
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [c.continuous.continuousAt.eventually
        (gt_mem_nhds (show f x < 1 by simp [h]))] with y hy
      rw [ring, Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero]
      exact sub_nonpos.mpr (Real.sqrt_le_one.mpr hy.le)
    · exact halfLine_template.smooth.contDiffAt.comp x
        ((c.contDiffAt.sqrt h).sub contDiffAt_const)
  far x h := by
    refine ⟨1, norm_one.le, ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
    rw [ring, Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
    have : 2 ≤ Real.sqrt (y.1 ^ 2 + y.2 ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [square_large y hy])
    linarith

variable [Request] [Design]

lemma coord [Scene] [Fintype I] {g : ℝ × ℝ → ℂ} (hg : Effect g)
    (a b c : Hy (S3.Freq × I → ℝ)) (h : ∀ i : Hy (S3.Freq × I), a i ≲ 1) :
    Deep (MatOp.diag fun p : CIdx × I =>
      g (a (p.1.2, p.2) * tau p.1.1 + b (p.1.2, p.2), c (p.1.2, p.2))) := by
  have v (i : Hy (S3.Freq × I)) : ‖(a i, (0 : ℝ))‖ ≲ 1 := by
    simp only [Prod.norm_def]
    price [h i]
  simpa only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add,
    mul_comm, zero_mul] using hg (fun i => (a i, 0)) (fun i => (b i, c i)) v

omit [Request] [Design] in
lemma lam_id [Period] (r : ℝ) (k : CIdx) :
    (lam k / r) ^ 2 = (r⁻¹ * tau k.1) ^ 2 + (slam k.2 / r) ^ 2 := by
  rw [div_pow, lam_sq]
  ring

/-- Deep locality of frequency transitions. -/
@[diag_gate] public theorem transitionGate [Blocks] [BaseAPI] [GalaxyAPI] :
    DiagGate FlashGate := by
  apply (halfLine_template.gate.and (ball_template.gate.and ring_template.gate)).mono
  rintro _ ⟨L, B, R⟩
  constructor
  · intro I _ a b h
    simpa only [halfLine, smul_eq_mul, mul_comm] using L a b (fun i => by price [h i])
  · intro I _ a b c h
    exact coord B a b c h
  · intro I _ a b c h
    exact coord R a b c h
  · intro I _ r h
    apply Deep.congr (coord B (fun _ => r⁻¹) (fun _ => 0) (fun p => slam p.1 / r)
      (fun _ => by price [h]))
    exact .of_forall (congrArg _ (funext fun p => by
      rw [ball, lam_id, add_zero, sub_add_eq_sub_sub]))
  · intro I _ r hp h
    apply Deep.congr (coord R (fun _ => r⁻¹) (fun _ => 0) (fun p => slam p.1 / r)
      (fun _ => by price [h]))
    filter_upwards [hp] with _ hp
    refine congrArg _ (funext fun p => ?_)
    rw [ring, add_zero, ← lam_id r p.1, Real.sqrt_sq (div_pos (lam_pos _) hp).le]

end Sky
end

section
namespace Sky
open scoped Extensions.Matrix
open Micro Ultra MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable {I J K : Type}

/-! ## Linear operations -/

theorem makeDeepSimple : StarFacts.DeepSimple where
  congr h e i j hij := (h i j hij).congr (by filter_upwards [e] with _ h; rw [h])
  range h i j hij := RMB.zero.congr ((h i j hij).mono Eq.symm)
  zero i j _ := by simp only [MatOp.zero_mul, MatOp.mul_zero]; exact RMB.zero
  add h g i j hij := by
    simp only [MatOp.add_mul, MatOp.mul_add]
    exact (h i j hij).add (g i j hij)
  neg h i j hij := by
    simp only [MatOp.neg_mul, MatOp.mul_neg]
    exact (h i j hij).neg
  sub h g i j hij := by
    simp only [MatOp.sub_mul, MatOp.mul_sub]
    exact (h i j hij).sub (g i j hij)
  smul h hc i j hij := by
    simpa only [MatOp.smul_mul, MatOp.mul_smul, one_mul] using (h i j hij).smul hc
  smul_real h hc i j hij := by
    simpa only [MatOp.smul_mul, MatOp.mul_smul, one_mul] using (h i j hij).rsmul hc
  sum _ _ h i j hij := by
    simp only [MatOp.sum_mul, MatOp.mul_sum]
    exact RMB.sum fun p hp => h p hp i j hij
  hsum _ _ _ hs h i j hij := by
    simp only [MatOp.sum_mul, MatOp.mul_sum]
    exact RMB.hsum_card hs fun p hp => h p hp i j hij

section
variable [StarFacts.Shutters] [StarFacts.Partitions]

lemma mapsTile [Period] [Fintype I] (i : Pane) (a : Lane) (s : ℝ) :
    MMaps (a.wt s) (a.wt s) (tile (I := I) i) :=
  laneMaps (tile_shutter _) _ _

section
variable [Request] [Design] [Scene] [Fintype I] [Fintype J] {i j : HPane}
  {a b : Lane} {s t : ℝ} {w : Hy (Wt (CIdx × I))} {z : Hy (Wt (CIdx × J))}
  {X : Hy (COp I J)}

lemma adj (g : Ev (MMaps (a.wt s) (b.wt t) X))
    (h : RMB coarse.Little w z (tile i ⊚ X ⊚ tile j) 1) :
    RMB coarse.Little (z⁻¹) (w⁻¹) (tile j ⊚ X† ⊚ tile i) 1 := by
  refine h.dag.congr ?_
  filter_upwards [g] with _ hx
  rw [← (mapsTile _ _ _).mul_assoc hx (mapsTile _ _ _), MatOp.dag_mul,
    MatOp.dag_mul, (tile_shutter _).dag, (tile_shutter _).dag]

lemma conjugate [BaseAPI] (g : Ev (MMaps (a.wt s) (b.wt t) X))
    (h : RMB coarse.Little w z (tile i ⊚ X ⊚ tile j) 1)
    (hw : ∀ [UIdx], CRadial w) (hz : ∀ [UIdx], CRadial z) :
    RMB coarse.Little w z (tile i ⊚ barMat X ⊚ tile j) 1 := by
  obtain ⟨A, hA, e⟩ := h
  refine ⟨A, ?_, e⟩
  filter_upwards [hA, g] with _ h hx
  have hb := mbd_barMat h hw hz
  rw [barMat_mul (.of_mmaps (mapsTile _ _ _) (hx.mul (mapsTile _ _ _))),
    barMat_mul (.of_mmaps hx (mapsTile _ _ _)), (tile_shutter _).barMat_eq,
    (tile_shutter _).barMat_eq] at hb
  exact hb

end
end

lemma radialLane [Period] (a : Lane) (s : ℝ) : CRadial (I := I) (a.wt s) := by
  cases a
  · exact radial_full _
  · exact radial_temp _

/-! ## Composition with an intermediate tile

We estimate a distant interaction through X then Y. For each intermediate
tile, we can exploit deep locality on either the right or the left.
Importantly we can use *different* intermediate Sobolev orders in these
two cases.
-/

section
variable [RoughAPI] [StarFacts.Uniform] [Request] [Design] [Scene]

lemma boundTile [Fintype I] (a : Lane) (s : ℝ) (i : HPane) :
    OMB coarse (a.wt s) (a.wt s) (tile (I := I) i) 1 := by
  simpa only [add_zero] using (lane (smooth_tile (I := I) coarse i) a).bound s

variable [Fintype I] [Fintype J] [Fintype K] [StarFacts.Partitions] [StarFacts.Scales]

lemma compose {Y : Hy (COp J K)} {X : Hy (COp I J)} {a b c : Lane}
    {r s s' t t' : ℝ} {i j : HPane} (hij : Distant i j)
    (gx : OMB coarse (a.wt r) (b.wt s) X 1)
    (gy : OMB coarse (b.wt s') (c.wt t) Y 1)
    (gy' : Ev (MMaps (b.wt s) (c.wt t') Y))
    (hx : ∀ k : HPane, Distant k j → RMB coarse.Little (a.wt r) (b.wt s') (tile k ⊚ X ⊚ tile j) 1)
    (hy : ∀ k : HPane, Distant i k → RMB coarse.Little (b.wt s) (c.wt t) (tile i ⊚ Y ⊚ tile k) 1) :
    RMB coarse.Little (a.wt r) (c.wt t) (tile i ⊚ (Y ⊚ X) ⊚ tile j) 1 := by
  have gj := boundTile (I := I) a r j
  have e : Ev ((∑ k, tile i ⊚ Y ⊚ tile k ⊚ X ⊚ tile j) =
      tile i ⊚ (Y ⊚ X) ⊚ tile j) := by
    filter_upwards [gx.maps, gy', gj.maps] with _ Xb Yb jb
    rw [← MatOp.mul_sum, ← MatOp.mul_sum, ← MatOp.sum_mul, sum_tile, MatOp.one_mul,
      Yb.mul_assoc Xb jb]
  refine RMB.congr ?_ e
  refine RMB.hsum_card (count _) ?_
  intro k _
  rcases hij.split k with h | h
  · have H := (hy k h).mul (gx.mul gj)
    simp only [one_mul] at H
    refine H.congr ?_
    filter_upwards [(gx.mul gj).maps, gy', (boundTile (I := K) c t' i).maps,
      (boundTile (I := J) b s k).maps] with _ Xjb Yb ib kb
    rw [ib.mul_assoc (Yb.mul kb) Xjb, Yb.mul_assoc kb Xjb]
  · simpa only [one_mul] using (boundTile c t i).mul_right (gy.mul_right (hx k h))

lemma composeZero {Y : Hy (COp J K)} {X : Hy (COp I J)} (hy : Deep Y) (hx : Deep X)
    (gy : OMB coarse 1 1 Y 1) (gx : OMB coarse 1 1 X 1) : Deep (Y ⊚ X) := by
  intro i j hij
  simpa only [Lane.wt_zero] using compose (a := .T) (b := .T) (c := .T)
    (r := 0) (s := 0) (s' := 0) (t := 0) (t' := 0) (X := X) (Y := Y) hij
    (by simpa using gx) (by simpa using gy) (by simpa using gy.maps)
    (fun _ h => by simpa using hx _ _ h) (fun _ h => by simpa using hy _ _ h)

end

lemma mixFromOne (w : SobWt I) (s θ : ℝ) :
    Wt.mix 1 (w s) θ = w (s * θ) := by
  ext i
  change 1 ^ (1 - θ) * (w.freq i ^ s) ^ θ = w.freq i ^ (s * θ)
  rw [Real.one_rpow, one_mul, Real.rpow_mul (one_pos.trans_le (w.one_le_freq i)).le]

lemma midpoint [Period] (a : Lane) (s : ℝ) :
    Wt.mix 1 (a.wt (I := I) (2 * s)) (1/2) = a.wt s := by
  cases a <;> simp only [Lane.wt, mixFromOne, show 2 * s * (1/2) = s by ring]

theorem makeDeepLanes [BaseAPI] [RoughAPI] [StarFacts.Shutters]
    [StarFacts.Partitions] [StarFacts.Uniform] [StarFacts.Scales] [StarFacts.Separated] :
    StarFacts.DeepLanes where
  deep h i j hij := by simpa only [Lane.wt_zero] using h i j hij 0 0
  congr h e i j hij s t := (h i j hij s t).congr (by filter_upwards [e] with _ h; rw [h])
  range h i j hij _ _ := RMB.zero.congr ((h i j hij).mono Eq.symm)
  of_comm h he i j hij _ _ := by
    refine RMB.zero.congr ?_
    filter_upwards [h, he j, hij.large (3/2)] with _ hh hj ha
    rw [← hj, ← (mapsTile _ _ _).mul_assoc (mapsTile _ _ _) hh, tile_disjoint ha.le, MatOp.zero_mul]
  mul hy hx gy gx i j hij r u := by
    rename_i s t
    exact compose (s := r - s) (t' := r - s - t) hij (gx.omb (by linarith)) (gy.bound u)
      ((gy.omb (by linarith)).maps) (fun _ h => hx _ _ h _ _) (fun _ h => hy _ _ h _ _)
  lane h g i j hij s t := by
    have k := (g.tile_separated ((hij.large 4).mono le_of_lt) (2 * s - 2 * t)).omb
      (s := 2 * s) (t := 2 * t) (by linarith)
    simpa only [midpoint, abs_one, Real.one_rpow, one_mul] using
      (h i j hij).interp_left k (θ := 1/2) ⟨by norm_num, by norm_num⟩
  zero i j _ _ _ := by simp only [MatOp.zero_mul, MatOp.mul_zero]; exact RMB.zero
  add h g i j hij s t := by
    simp only [MatOp.add_mul, MatOp.mul_add]
    exact (h i j hij s t).add (g i j hij s t)
  neg h i j hij s t := by
    simp only [MatOp.neg_mul, MatOp.mul_neg]
    exact (h i j hij s t).neg
  sub h g i j hij s t := by
    simp only [MatOp.sub_mul, MatOp.mul_sub]
    exact (h i j hij s t).sub (g i j hij s t)
  smul h hc i j hij s t := by
    simpa only [MatOp.smul_mul, MatOp.mul_smul, one_mul] using (h i j hij s t).smul hc
  smul_real h hc i j hij s t := by
    simpa only [MatOp.smul_mul, MatOp.mul_smul, one_mul] using (h i j hij s t).rsmul hc
  dag h _ _ g i j hij s t := by
    simpa only [Lane.wt_inv, neg_neg] using adj g (h _ _ hij.symm (-t) (-s))
  bar h _ _ g i j hij s t :=
    conjugate g (h _ _ hij s t) (fun [_] => radialLane _ _) (fun [_] => radialLane _ _)

/-! ## Contraction inverse

For a deep contraction X, we want deep locality of the inverse of 1-X.
We bound the output tail for input in a unit tile. With each additional
step in distance, the tail bound shrinks by a factor, up to a negligible
remainder.
-/

section
variable [StarFacts.Shutters] [StarFacts.Partitions] [StarFacts.Unions] [Fintype I]

/-- Quantitative tail estimate, with step size D and leakage cost δ. -/
lemma tailBound [Period] {X : COp I I} (hx : MBd 1 1 X (1/2))
    {D δ : ℝ} (hD : 2 ≤ D) (hp : 0 ≤ δ)
    (leak : ∀ a b : Finset Pane, (∀ i ∈ a, ∀ k ∈ b, D ≤ arc (mark i) (mark k)) →
      MBd 1 1 (quilt a ⊚ X ⊚ quilt b) δ)
    (j : Pane) (n : ℕ) (a : Finset Pane)
    (ha : ∀ i ∈ a, n * D ≤ arc (mark i) (mark j)) :
    MBd 1 1 (quilt a ⊚ X.neumann ⊚ tile j) (2 * (1/2) ^ n + 4 * δ) := by
  have ht := (tile_shutter j).mbd (I := I)
  have hy := hx.neumann_half
  have hz := hy.mul ht
  induction n generalizing a with
  | zero => exact ((quilt_shutter _).mbd.mul hz).mono (by rw [pow_zero]; linarith)
  | succ n ih =>
    let b := Finset.univ.filter fun k => n * D ≤ arc (mark k) (mark j)
    simp only [Nat.cast_succ, add_mul, one_mul] at ha
    have far (i) (hi : i ∈ a) (k) (hk : k ∈ bᶜ) : D ≤ arc (mark i) (mark k) := by
      simp [b] at hk
      linarith [ha i hi, arc_triangle (mark i) (mark k) (mark j)]
    have kill : quilt (I := I) a ⊚ tile j = 0 := by
      rw [quilt_sum, MatOp.sum_mul]
      have : 0 ≤ n * D := mul_nonneg (by positivity) (by linarith)
      exact Finset.sum_eq_zero fun i hi => tile_disjoint (by linarith [ha i hi])
    have recur : quilt a ⊚ X.neumann ⊚ tile j = quilt a ⊚ X ⊚ X.neumann ⊚ tile j := by
      rw [← hx.maps.mul_assoc hy.maps ht.maps, ← sub_eq_zero, ← MatOp.mul_sub,
        ← MatOp.sub_mul]
      have eq := hx.mul_neumann (by norm_num)
      rw [MatOp.sub_mul, MatOp.one_mul] at eq
      rw [eq, MatOp.one_mul, kill]
    have q := (quilt_shutter a).mbd (I := I)
    have r := (quilt_shutter bᶜ).mbd (I := I)
    have outer := q.mul (hx.mul (ih b fun k hk => (Finset.mem_filter.mp hk).2))
    have inner := (leak a bᶜ far).mul hz
    rw [q.maps.mul_assoc (hx.maps.mul r.maps) hz.maps, hx.maps.mul_assoc r.maps hz.maps] at inner
    have total := outer.add inner
    rw [← MatOp.mul_add, ← MatOp.mul_add, ← MatOp.add_mul, quilt_compl,
      add_sub_cancel, MatOp.one_mul] at total
    rw [recur]
    exact total.mono (by rw [pow_succ]; linarith)

lemma contractionDeep [StarFacts.Scales] [Request] [Design] [Scene] {X : Hy (COp I I)}
    (hx : Deep X) (hs : Ev (MBd 1 1 X (1/2))) : Deep X.neumann := by
  rintro i j ⟨ε, he, far⟩
  refine tiny_op.mpr fun k => ?_
  let D : Hy ℝ := d ^ (-(ε/3))
  let δ : Hy ℝ := m ^ (k + 1)
  have leak : Ev (∀ a b : Finset Pane, (∀ p ∈ a, ∀ q ∈ b, D ≤ arc (mark p) (mark q)) →
      MBd 1 1 (quilt a ⊚ X ⊚ quilt b) δ) := by
    refine ev_forall'.mpr fun a => ev_forall'.mpr fun b => ev_imp.mpr fun h => tiny_op.mp ?_ (k + 1)
    simp only [quilt_sum, MatOp.sum_mul]
    simp only [MatOp.mul_sum]
    refine RMB.hsum_card (count _) fun p hp => RMB.hsum_card (count _) fun q hq => ?_
    exact hx _ _ ⟨ε/3, by positivity, filter_all _ => (¡h) p ¡hp q ¡hq⟩
  let n : Hy ℕ := ⌈D⌉₊
  have hd : Ev (2 ≤ D) := by unfold D; price [he]
  have hp : Ev (0 ≤ δ) := by unfold δ; price []
  have hi : Ev (n * D ≤ arc (mark i) (mark j)) := by unfold n D; price [he, far]
  have cost : Ev (2 * (1/2) ^ n + 4 * δ ≤ m ^ k) := by
    have hn : Real.log m ≺ Nat.cast n := by unfold n D; price [he]
    have tiny (l : Hy ℕ) (hl : Real.log m ≺ Nat.cast l) : (1/2) ^ l ≺ m ^ k := by price [hl]
    have add (x : Hy ℝ) (hx : x ≺ m ^ k) : Ev (2 * x + 4 * δ ≤ m ^ k) := by unfold δ; price [hx]
    exact add _ (tiny n hn)
  filter_upwards [hs, hd, hp, leak, hi, cost] with _ hX hD hδ hl hij hc
  have b := (tailBound hX hD hδ hl j n {i} (by simpa using hij)).mono hc
  simpa only [quilt_sum, Finset.sum_singleton] using b

end

theorem makeDeepAlgebra [BaseAPI] [RoughAPI] [StarFacts.Shutters]
    [StarFacts.Partitions] [StarFacts.Unions] [StarFacts.Uniform] [StarFacts.Scales]
    [StarFacts.DeepLanes] : StarFacts.DeepAlgebra where
  one i j hij := by
    refine RMB.zero.congr ?_
    filter_upwards [hij.large (3/2)] with _ h
    rw [MatOp.one_mul, tile_disjoint h.le]
  mul₀ := composeZero
  mul hy hx _ _ _ _ _ gy gx := ((hy.lane gy).mul (hx.lane gx) gy.shift gx.shift).deep
  dag h _ _ _ _ g i j hij := by simpa only [inv_one] using adj g (h _ _ hij.symm)
  dag₀ h g i j hij := by
    simpa only [inv_one] using adj (a := .T) (b := .T) (s := 0) (t := 0)
      (by simpa only [Lane.wt_zero] using g) (h _ _ hij.symm)
  bar h _ _ _ _ g i j hij := conjugate g (h i j hij) (fun [_] => .one) (fun [_] => .one)
  negligible h i j _ := by
    simpa only [one_mul] using RMB.mul_right (RMB.of_mbd (.of_forall (tile_shutter i).mbd))
      (h.mul (RMB.of_mbd (.of_forall (tile_shutter j).mbd)))
  neumann := contractionDeep

/-! ## Local operators -/

section
variable [StarFacts.Shutters] [StarFacts.Partitions] [Fintype J]

section
variable [Period]

lemma kill {i j : Pane} {x : CField J}
    (h : 3/2 ≤ arc (mark i) (mark j)) (hx : Fits 1 x) :
    tile i (tile j x) = 0 := by
  rw [← (tile_shutter i).mbd.maps.mul_ap (tile_shutter j).mbd.maps hx,
    tile_disjoint h, MatOp.zero_ap]

lemma killMat {i j : Pane} {X : COp I J} (h : 3/2 ≤ arc (mark i) (mark j))
    (hx : ∀ p, Fits 1 (X.col p)) (e : X ⊚ tile j = tile j ⊚ X) :
    tile i ⊚ X ⊚ tile j = 0 := by
  rw [e]
  refine MatOp.ext_col fun p => ?_
  rw [MatOp.mul_col, MatOp.mul_col, kill h (hx p), MatOp.zero_col]

/-- For spatial action regardless of bounds: after commuting through
the second tile, we can restrict output to one spatial index, making
the relevant column finite. -/
lemma killSpatial [Fintype I] {i j : Pane} (h : 3/2 ≤ arc (mark i) (mark j))
    (T : SOp I J) : tile i ⊚ fiberOp (fun _ => T) ⊚ tile j = 0 := by
  classical
  rw [(tile_shutter j).spatial]
  refine MatOp.ext_col fun p => ?_
  rw [MatOp.mul_col, MatOp.mul_col, MatOp.zero_col]
  funext q
  let d (s : S3.Freq × J) : ℂ := if s = (q.1.2, q.2) then 1 else 0
  let P (r : CIdx × J) := d (r.1.2, r.2)
  have comm (k : Pane) (x : CField J) :
      MatOp.diag P (tile k x) = tile k (MatOp.diag P x) := by
    have e := (tile_shutter k).spatial (MatOp.diag d)
    rw [fiberOp_diag] at e
    rw [← MatOp.diag_mul_ap, e, MatOp.mul_diag_ap]
  have fin : FinSupp (MatOp.diag P ((fiberOp fun _ => T).col p)) := by
    refine (Set.finite_singleton ((p.1.1, q.1.2), q.2)).subset ?_
    rintro ⟨⟨r, s⟩, k⟩ ne
    simp [MatOp.diag_ap, P, d, MatOp.col, fiberOp_get] at ne
    simp [ne]
  have a := kill h (fin.fits _)
  rw [← comm, ← comm] at a
  simpa [MatOp.diag_ap, P, d] using congrFun a q

lemma killShift [BaseAPI] {i j : Pane} {t : ℝ}
    (h : arc t 0 + 3/2 ≤ arc (mark i) (mark j)) :
    tile (I := J) i ⊚ shiftOp t ⊚ tile j = 0 := by
  have sj := tile_shutter j
  have e : (fun x : ESU =>
      (tileFn i x.1 : ℂ) * tileFn j (ESU.shift t x).1) = 0 := by
    funext x
    change _ * (tileFn j (x.1 + t) : ℂ) = 0
    by_cases h₁ : 3 / 4 ≤ arc x.1 (mark i)
    · rw [tileFn_zero h₁, Complex.ofReal_zero, zero_mul]
    have h₂ : 3 / 4 ≤ arc (x.1 + t) (mark j) := by
      have : arc x.1 (x.1 + t) = arc t 0 := by rw [arc_comm]; simp [arc]
      linarith [arc_triangle (mark i) x.1 (mark j), arc_comm x.1 (mark i),
        arc_triangle x.1 (x.1 + t) (mark j)]
    rw [tileFn_zero h₂, Complex.ofReal_zero, mul_zero]
  have cf : (shiftOp (I := J) t).ColFin := by unfold shiftOp; exact .diag _
  have int := sj.memLp.integrable (show (1 : ENNReal) ≤ 2 by norm_num)
  rw [tile, tile, shiftOp_scalarOp sj.per int, ← cf.mul_assoc,
    scalarOp_mul_scalarOp (tile_shutter _).memLp (sj.per.memLp_shift sj.memLp t),
    e, map_zero, MatOp.zero_mul]

end

variable [StarFacts.DeepLanes] [Request] [Design] [Scene] {a b : Lane}

lemma spatial [Fintype I] (T : Hy (SOp I J)) :
    DeepLane a b (fiberOp fun _ => T) :=
  .range fun _ _ h => (h.large (3/2)).mono fun hh => killSpatial hh.le _

variable [BaseAPI]

lemma matrix [Fintype I] {F : Hy (ESU → Matrix J I ℂ)} (h : Ev (MemLp F 2 cylVol)) :
    DeepLane a b (matrixOp F) := by
  refine .range fun i j hij => ?_
  filter_upwards [hij.large (3/2), h] with _ hh hf
  refine killMat hh.le (fits_matrixOp_col hf) ?_
  rw [tile, tile, matrixOp_mul_scalarOp hf (tile_shutter _).memLp,
    scalarOp_mul_matrixOp (tile_shutter _).memLp hf]

lemma scalar {f : Hy (ESU → ℂ)} (h : Ev (MemLp f 2 cylVol)) :
    DeepLane a b (scalarOp (I := J) f) := by
  refine .range fun i j hij => ?_
  filter_upwards [hij.large (3/2), h] with _ hh hf
  exact killMat hh.le (fits_scalarOp_col hf) (comm (tile_shutter _) hf)

end

theorem makeDeepBuilders [BaseAPI] [RoughAPI] [StarFacts.Shutters]
    [StarFacts.Partitions] [StarFacts.Unions] [StarFacts.Uniform]
    [StarFacts.Separated] [StarFacts.DeepSimple] [StarFacts.DeepLanes] :
    StarFacts.DeepBuilders where
  of_spatial := spatial
  of_matrix := matrix
  of_scalar := scalar
  deep_spatial T := (spatial (a := .T) (b := .T) T).deep
  deep_matrixOp h := (matrix (a := .T) (b := .T) h).deep
  deep_scalarOp h := (scalar (a := .T) (b := .T) h).deep
  deep_shift h := by
    rename_i t
    refine .range fun i j hij => ?_
    obtain ⟨ε, he, far⟩ := hij
    have close : ¬ Ev (d ^ (-(ε/2)) ≤ arc t 0) := fun g => h ⟨_, by positivity, g⟩
    have : Ev (arc t 0 + 3/2 ≤ arc (mark i) (mark j)) := by price [far, he, close]
    exact this.mono killShift
  deep_block := block
  deep_high := high
  deep_ad := ad

/-! ## Agreeing on a galaxy -/

section
variable [StarFacts.Shutters] [StarFacts.Partitions]

section
variable [Request] [Design] [Scene] [Fintype I]

lemma paneBd (i : HPane) : OMB coarse 1 1 (pane (I := I) i) 1 :=
  .of_mbd (.of_forall (pane_narrow i).mbd)

lemma tileBd (i : HPane) : OMB coarse 1 1 (tile (I := I) i) 1 :=
  .of_mbd (.of_forall (tile_shutter i).mbd)

end

theorem makeAgreement [BaseAPI] [StarFacts.Scales] :
    StarFacts.Agreement where
  refl _ _ _ _ := by simp only [sub_self, map_zero]; exact RBall.zero
  symm h j g := by simpa only [← map_neg, neg_sub] using (h j g).neg
  trans h k j g := by simpa only [← map_add, sub_add_sub_cancel] using (h j g).add (k j g)
  congr h hx hy j g := (h j g).congr (by filter_upwards [hx, hy] with _ a b; rw [a, b])
  add h k j g := by
    simp only [add_sub_add_comm, map_add]
    exact (h j g).add (k j g)
  sub h k j g := by
    refine ((h j g).sub (k j g)).congr (.of_forall ?_)
    intro _
    rw [← map_sub, sub_sub_sub_comm]
  neg h j g := by simpa only [← map_neg, neg_sub, neg_sub_neg] using (h j g).neg
  smul h hc j g := by
    simpa only [← smul_sub, map_smul, one_mul] using (h j g).smul hc
  smul_real h hc j g := by
    simpa only [← smul_sub, LinearMap.map_smul_of_tower, one_mul] using (h j g).rsmul hc
  sum _ _ _ h j g := by
    simp only [← Finset.sum_sub_distrib, map_sum]
    exact RBall.sum fun p hp => h p hp j g
  hsum _ _ _ _ hs h j g := by
    simp only [← Finset.sum_sub_distrib, map_sum]
    exact RBall.hsum_card hs fun p hp => h p hp j g
  bar h j g := by
    obtain ⟨t, b, e⟩ := h j g
    refine ⟨t, ?_, e⟩
    filter_upwards [b] with _ b
    have r := bar_ball .one b
    rw [← barMat_ap_barOp (.of_rowFin (pane_narrow _).rowFin),
      (pane_narrow _).barMat_eq, map_sub] at r
    exact r
  of_moot h j _ := by simpa only [one_mul] using (paneBd j).ap_right h
  moot_of_agree h := by
    rename_i x y
    refine RBall.congr (x := ∑ i, pane i (x - y))
      (RBall.hsum_card (count _) (fun i _ => (h i).moot_pane)) ?_
    refine .of_forall ?_
    intro _
    rw [← MatOp.sum_ap, sum_pane, MatOp.one_ap]

end

/-! ## Localizing to a galaxy or halo -/

variable [StarFacts.Shutters] [StarFacts.Partitions] [StarFacts.Scales]

section
variable [Request] [Design] [Scene] {i : HPane} {x : Hy (CField I)}

section
variable [BrightSky]

omit [StarFacts.Shutters] [StarFacts.Partitions] [StarFacts.Scales] in
lemma paneTail {t : Hy ℝ} (h : FarArc t (mark i)) : paneFn i t ≺[coarse] 1 := by
  simpa only [iteratedDeriv_zero] using paneFn_tail 0 h

variable [Fintype I] [BaseAPI]

omit [StarFacts.Scales] in
lemma focusDistant {f : Hy (ℝ → ℝ)} {X : Hy (∀ J, COp J J)}
    (g : ∀ [UIdx], Shutter f X)
    (hx : OBall coarse 1 x 1)
    (tail : ∀ t : Hy ℝ, FarArc t (mark i) → f t ≺[coarse] 1) :
    ∀ j : HPane, Distant i j → Moot (pane j (X I x)) := by
  intro j hij
  have overlap : RMB coarse.Little 1 1 (pane j ⊚ X I) 1 := by
    refine tiny_op.mpr fun n => ?_
    have b : Ev (∀ t, |paneFn j t * f t| ≤ m ^ n) := by
      refine ev_forall.mpr fun t => tiny_iff.mp ?_ n
      rcases FarArc.split hij t with h | h
      · have : Ev (|paneFn j t| ≤ 1) := .of_forall ((pane_narrow j).bound t)
        price [this, tail t h.symm]
      · have : Ev (|f t| ≤ 1) := .of_forall (g.bound t)
        price [this, paneTail h]
    filter_upwards [b] with _ b
    have p := (pane_narrow j).memLp (p := 2)
    have q := g.memLp (p := 2)
    rw [pane, g.eq_scalar, scalarOp_mul_scalarOp p q]
    refine mbd_scalarOp (p.aestronglyMeasurable.mul q.aestronglyMeasurable) (.of_forall fun z => ?_)
    simpa using b z.1
  have e := overlap.ap hx
  simp only [one_mul] at e
  exact e.congr (filter_all _ => (pane_narrow j).mbd.maps.mul_ap g.mbd.maps ¡(hx.fits))

omit [StarFacts.Scales] in
lemma focus {f : Hy (ℝ → ℝ)} {X : Hy (∀ J, COp J J)}
    (g : ∀ [UIdx], Shutter f X)
    (hx : OBall coarse 1 x 1)
    (tail : ∀ t : Hy ℝ, FarArc t (mark i) → f t ≺[coarse] 1) :
    Near (X I x) i :=
  fun j hij => focusDistant g hx tail j (distant_of_not_galaxy hij)

omit [StarFacts.Scales] in
lemma focusPane (i : HPane) (hx : OBall coarse 1 x 1) : Near (pane i x) i :=
  focus (pane_narrow i).toShutter hx (fun _ => paneTail)

end

variable [StarFacts.Unions]

omit [StarFacts.Partitions] [StarFacts.Shutters] in
lemma mosaicTiny (s : [UIdx] → Finset Pane)
    (h : ∀ i : HPane, Ev (i ∈ s) → Moot (pane i x)) :
    Moot (mosaic s x) := by
  simp only [mosaic_sum, MatOp.sum_ap]
  exact RBall.hsum_card (count _) h

variable [BrightSky] [BaseAPI] [Fintype I]

lemma mosaicZero (s : [UIdx] → Finset Pane)
    (hx : OBall coarse 1 x 1) (h : ∀ j : HPane, Galaxy i j → Ev (j ∉ s)) :
    Agree (mosaic s x) 0 i := by
  refine agree_zero_iff.mpr fun j hij => ?_
  simp only [mosaic_sum, MatOp.sum_ap, map_sum]
  refine RBall.hsum_card (count _) fun k hk => focusPane k hx j fun hkj => ?_
  exact ev_not.mp (h k (hij.trans hkj.symm)) hk

lemma mosaicOne [StarFacts.Agreement] (s : [UIdx] → Finset Pane)
    (hx : OBall coarse 1 x 1) (h : ∀ j : HPane, Galaxy i j → Ev (j ∈ s)) :
    Agree (mosaic s x) x i := by
  refine Agree.symm (agree_sub_iff.mp ?_)
  simpa only [mosaic_compl, MatOp.sub_ap, MatOp.one_ap] using
    mosaicZero (i := i) (sᶜ) hx (fun j hij => by simpa using h j hij)

end

theorem makeLocalize [StarFacts.Agreement] [StarFacts.Unions] [BaseAPI] :
    StarFacts.Localize where
  near_pane i _ hx := focusPane i hx
  near_film i _ hx := focus (film_narrow i).toShutter hx (fun _ h => by
    simpa only [iteratedDeriv_zero] using filmFn_tail 0 h)
  near_tile i _ hx := focus (tile_shutter i) hx (fun t h => by
    have z : Ev (tileFn i t = 0) := (h.large _).mono fun hh => tileFn_zero hh.le
    price [z])
  near_windowOp i _ hx := focus (window_shutter i) hx (fun t h => by
    have z : Ev (window i t = 0) := (h.large _).mono fun hh => window_zero hh.le
    price [z])
  moot_mosaic s _ _ h := mosaicTiny s (fun i hi => (h i hi).moot_pane)
  agree_mosaic_zero s _ _ hx h := mosaicZero s hx h
  agree_mosaic s _ _ hx h := mosaicOne s hx h
  agree_Wide i _ hx := mosaicOne (wideSet i) hx (fun _ h => h.wide)
  around_Wide i _ hx := by
    refine around_iff.mpr fun j hij => mosaicZero (wideSet i) hx (fun k h => ?_)
    exact ev_not.mpr fun hk => hij ((halo_of_wide hk).trans h.halo.symm)
  moot_Wide h := by
    rename_i i
    exact mosaicTiny (wideSet i) (fun j hj => (h j (halo_of_wide hj)).moot_pane)
  Wide_moot h := by
    rename_i x i
    have h' : Moot (mosaic (wideSet i)ᶜ x) := by
      refine mosaicTiny _ fun j hj => h j fun hij => ?_
      exact ev_not.mp (hj.mono Finset.mem_compl.mp) hij.wide
    change Moot (mosaic (wideSet i) x - x)
    simpa only [mosaic_compl, MatOp.sub_ap, MatOp.one_ap, neg_sub] using h'.neg

/-! ## Equivalent tests -/

section
variable [Fintype I]

section
variable [Request] [Design] [Scene] {x y z : Hy (CField I)} {i : HPane}

lemma pairing (h : Agree x y i) (g : Near z i)
    (hd : OBall coarse 1 (x - y) 1) (hz : OBall coarse 1 z 1) :
    ‖pair z (x - y)‖ ≺[coarse] 1 := by
  have small : coarse.Little (∑ j, ‖pair (pane j z) (x - y)‖) 1 := by
    refine GRel.hsum_card (count _) fun j _ => ?_
    by_cases e : Galaxy i j
    · have p : Ev (‖pair (pane j z) (x - y)‖ = ‖pair (pane j (x - y)) z‖) := by
        filter_upwards [hz.fits, hd.fits] with _ hz' hd'
        rw [(pane_narrow j).mbd.maps.law hz' (by simpa), (pane_narrow j).dag,
          ← conj_pair, RCLike.norm_conj]
      price [p, (h j e).pair_one hz]
    · simpa only [one_mul] using (g j e).pair_one hd
  have le : Ev (‖pair z (x - y)‖ ≤ ∑ j, ‖pair (pane j z) (x - y)‖) := by
    refine .of_forall ?_
    intro _
    simpa only [← pair_sum_left, ← MatOp.sum_ap, sum_pane, MatOp.one_ap] using
      norm_sum_le Finset.univ (fun j => pair (pane j z) (x - y))
  price [small, le]

omit [StarFacts.Scales] in
lemma filmTiny (hx : OBall coarse 1 x 1)
    (h : ‖pair (pane i x) x‖ ≺[coarse] 1) : Moot (film i x) := by
  have mf : OMB coarse 1 1 (film (I := I) i) 1 := .of_mbd (.of_forall (film_narrow i).mbd)
  have hx' := (mf.ap hx).fits
  refine RBall.iff.mpr ⟨hx', ?_⟩
  have sq : Ev (‖pair (pane i x) x‖ = wnorm 1 (film i x) ^ 2) := by
    filter_upwards [mf.maps, hx.fits, hx'] with _ g hx₁ hx₂
    rw [← film_sq, g.mul_ap g hx₁, g.law hx₂ (by simpa), (film_narrow i).dag,
      hx₂.pair_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  price [h, sq]

end

variable [BaseAPI]

omit [StarFacts.Scales] in
lemma tileFactor [Period] (i : Pane) {c : ℝ} (hp : 0 < c)
    (hc : ∀ t, arc t (mark i) ≤ 1 → c ≤ paneFn i t) :
    ∃ B : COp I I, MBd 1 1 B (1/c) ∧ tile i = B ⊚ pane i := by
  let f (x : ESU) := (tileFn i x.1 : ℂ) / paneFn i x.1
  have spec (x) : ‖f x‖ ≤ 1/c ∧ f x * paneFn i x.1 = (tileFn i x.1 : ℂ) := by
    unfold f
    by_cases h : 3 / 4 ≤ arc x.1 (mark i)
    · rw [tileFn_zero h, Complex.ofReal_zero, zero_div, zero_mul, norm_zero]
      exact ⟨by positivity, rfl⟩
    · have p := hc x.1 (by linarith)
      have q := hp.trans_le p
      constructor
      · simpa [abs_of_pos q] using div_le_div₀ zero_le_one ((tile_shutter i).bound x.1) hp p
      · exact div_mul_cancel₀ _ (by exact_mod_cast q.ne')
  have p := (pane_narrow i).memLp (p := 2)
  have hm : AEStronglyMeasurable f cylVol :=
    ((tile_shutter i).memLp (p := 2)).aestronglyMeasurable.div₀ p.aestronglyMeasurable
  have b := Filter.Eventually.of_forall (f := MeasureTheory.ae cylVol) (fun x => (spec x).1)
  refine ⟨scalarOp f, mbd_scalarOp hm b, ?_⟩
  rw [pane, scalarOp_mul_scalarOp (.of_bound hm _ b) p, tile]
  exact congrArg _ (funext fun x => (spec x).2.symm)

omit [StarFacts.Scales] in
lemma moot_tile_of_pane [Request] [Design] [Scene] {i : HPane} {x : Hy (CField I)}
    (h : Moot (pane i x)) (hd : Ev (Fits 1 x)) : Moot (tile i x) := by
  obtain ⟨c, hp, hc⟩ := paneFn_lower
  have fact : ∀ [UIdx], ∃ B : COp I I, MBd 1 1 B (1/c) ∧ tile i = B ⊚ pane i :=
    tileFactor i hp (fun _ => hc)
  choose B hb he using @fact
  have u := (RMB.of_mbd (.of_forall hb)).ap_right h
  refine (u.trans (by price [])).congr ?_
  filter_upwards [hd] with _ hx
  rw [he, hb.maps.mul_ap (pane_narrow i).mbd.maps hx]

end

theorem makeAgreeTests [BaseAPI] [StarFacts.Localize] :
    StarFacts.AgreeTests where
  pair := pairing
  moot_film h hd := filmTiny hd (by price [h.moot_pane.pair_one hd])
  of_test hd h j hij := by
    have a := filmTiny hd (h _ ((near_pane j hd).center hij.symm)
      (by simpa only [one_mul] using (paneBd j).ap hd))
    have f := (RMB.of_mbd (.of_forall (film_narrow j).mbd)).ap_right a
    simp only [one_mul] at f
    refine f.congr ?_
    filter_upwards [hd.fits] with _ hx
    rw [← (film_narrow j).mbd.maps.mul_ap (film_narrow j).mbd.maps hx, film_sq]
  moot_tile h hd := moot_tile_of_pane h.moot_pane hd
  of_tile hd h j hij := by
    rename_i x y i
    have expand : Ev ((∑ k, pane j (tile k (x - y))) = pane j (x - y)) := by
      refine .of_forall ?_
      intro _
      rw [← map_sum, ← MatOp.sum_ap, sum_tile, MatOp.one_ap]
    refine RBall.congr ?_ expand
    refine RBall.hsum_card (count _) fun k _ => ?_
    by_cases g : Galaxy k j
    · simpa only [one_mul] using (paneBd j).ap_right (h k (hij.trans g.symm))
    · exact near_tile k hd j g

/-! ## Deep operators preserve agreement -/

section

variable [Request] [Design] [Scene] {a : Lane} {r s : ℝ} {x y : Hy (CField I)}

omit [StarFacts.Shutters] [StarFacts.Partitions] [StarFacts.Scales] in
lemma upgrade (hx : Moot x) (hs : OBall coarse (a.wt s) x 1)
    (hr : r ≤ 0 ∨ r < s) :
    RBall coarse.Little (a.wt r) x 1 := by
  rcases le_or_gt r 0 with hr'|hr'
  · exact hx.wmono_ev (.of_forall fun [_] => by simpa using a.wt_mono (I := I) hr')
  have hl := hr.resolve_left hr'.not_ge
  let θ := r/s
  have sp := hr'.trans hl
  have hp : 0 < θ := div_pos hr' sp
  have ht : θ < 1 := (div_lt_one sp).mpr hl
  obtain ⟨u, p, b⟩ := hx
  obtain ⟨v, q, c⟩ := hs
  refine ⟨u ^ (1 - θ) * v ^ θ, ?_, ?_⟩
  · filter_upwards [p, q] with _ h k
    have e : s * θ = r := mul_div_cancel₀ r sp.ne'
    have mix := h.interp k ⟨hp.le, ht.le⟩
    change Ball _ x _
    cases a <;> simpa only [Lane.wt, mixFromOne, e] using mix
  · have hu : Ev (0 ≤ u) := p.mono Ball.nonneg
    have hv : Ev (0 ≤ v) := q.mono Ball.nonneg
    have b' : u ^ (1 - θ) ≺[coarse] 1 := by price [b, ht, hu]
    have c' : v ^ θ ≲[coarse] 1 := by price [c, hp, hv]
    price [b', c']

variable [RoughAPI] [StarFacts.Uniform] [StarFacts.AgreeTests] [BrightSky]

lemma transfer [Fintype I] [Fintype J] {i : HPane} {T : Hy (COp I J)}
    (h : Agree x y i) (g : Deep T) (ht : OMB coarse (a.wt r) 1 T 1)
    (hd : OBall coarse (a.wt s) (x - y) 1) (hs : 0 ≤ s) (hr : r ≤ 0 ∨ r < s) :
    Agree (T x) (T y) i := by
  have hrs : r ≤ s := hr.elim (·.trans hs) (·.le)
  have hd₀ : OBall coarse 1 (x - y) 1 := hd.wmono_ev (.of_forall fun [_] => by
    simpa using a.wt_mono (I := I) hs)
  have hd' := hd.wmono_ev (.of_forall (a.wt_mono hrs))
  refine .of_tile (by simpa only [one_mul, map_sub] using ht.ap hd') ?_
  intro j hij
  have expand : Ev ((∑ k, tile j (T (tile k (x - y)))) = tile j (T x - T y)) := by
    refine .of_forall ?_
    intro _
    rw [← map_sum, ← map_sum, ← MatOp.sum_ap, sum_tile, MatOp.one_ap, map_sub]
  refine RBall.congr ?_ expand
  refine RBall.hsum_card (count _) fun k _ => ?_
  by_cases hjk : Galaxy j k
  · -- No distant interaction needed; interpolate the local smallness instead.
    have tiny := upgrade ((h.center (hij.trans hjk)).moot_tile hd₀.fits) (a := a)
      (by simpa only [one_mul] using (boundTile a s k).ap hd) hr
    simpa only [one_mul] using (tileBd j).ap_right (ht.ap_right tiny)
  · have tiny := (g j k (distant_of_not_galaxy hjk)).ap hd₀
    simp only [one_mul] at tiny
    refine tiny.congr ?_
    filter_upwards [ht.maps, hd'.fits] with _ tm d
    have km := mapsTile (I := I) k a r
    rw [(tile_shutter j).mbd.maps.mul_ap (tm.mul km) d, tm.mul_ap km d]

end

theorem makeAgreeOps [RoughAPI] [StarFacts.Uniform] [StarFacts.AgreeTests] :
    StarFacts.AgreeOps where
  op h g ht hd := transfer (a := .T) (r := 0) h g (by simpa using ht)
    (by simpa using hd) le_rfl (.inl le_rfl)
  op_high h g ht hd hs hr := transfer h g ht hd hs (.inr hr)

end Sky
end

/-! ## Assembly -/

open Sky WindowOps

public theorem makeGalaxyAPI [PaneAPI] [BaseAPI] [TimeAPI] [RoughAPI] : GalaxyAPI :=
  let shutters := makeShutters
  let partitions := makePartitions
  let unions := makeUnions
  let uniform := makeUniform
  let scales := makeScales
  let separated := makeSeparated
  let deepSimple := makeDeepSimple
  let deepLanes := makeDeepLanes
  let deepBuilders := makeDeepBuilders
  let agreement := makeAgreement
  let localize := makeLocalize
  let agreeTests := makeAgreeTests
  { shutters, partitions, unions, uniform, scales, separated,
    deepSimple, deepLanes, deepBuilders, agreement, localize, agreeTests,
    wideOps := makeWideOps
    tails := makeTails
    kernel := WindowKernel.makeKernel
    deepAlgebra := makeDeepAlgebra
    agreeOps := makeAgreeOps
    diagonal := makeDiagonal }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.makeGalaxyAPI

open Micro Ultra in
public theorem makeGalaxyExtraAPI [PaneAPI] [BaseAPI] [GalaxyAPI] : GalaxyExtraAPI where
  moot_tile_pane h ht hx g := by
    rename_i T x i j
    have b : OBall coarse 1 (pane i x) 1 := by simpa only [one_mul] using (paneBd i).ap hx
    have expand : Ev ((∑ k, tile j (T (tile k (pane i x)))) = tile j (T (pane i x))) := by
      refine .of_forall ?_
      intro _
      rw [← map_sum, ← map_sum, ← MatOp.sum_ap, sum_tile, MatOp.one_ap]
    refine RBall.congr ?_ expand
    refine RBall.hsum_card (count _) fun k _ => ?_
    rcases g.split k with d | d
    · have small : Moot (tile k (pane i x)) :=
        moot_tile_of_pane
          (focusDistant (pane_narrow i).toShutter hx (fun _ => paneTail) k d)
          b.fits
      simpa only [one_mul] using (tileBd j).ap_right (ht.ap_right small)
    · have small := (h j k d.symm).ap b
      simp only [one_mul] at small
      refine small.congr ?_
      filter_upwards [ht.maps, b.fits] with _ tm hd
      rw [(tile_shutter j).mbd.maps.mul_ap (tm.mul (tile_shutter k).mbd.maps) hd,
        tm.mul_ap (tile_shutter k).mbd.maps hd]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.makeGalaxyExtraAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
