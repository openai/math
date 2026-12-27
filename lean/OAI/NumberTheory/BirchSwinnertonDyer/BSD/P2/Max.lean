module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeDefs
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Tactic.Linarith

/-!
# Maximization of a supermodular degree

Existence of optimizers with both extremal choices canonical.
There is no compactness assumption. We require that both monotone and
antitone nets converge to their order limits. In the main application
this follows from completeness for the gap metric.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter
open scoped Topology

/-- A real-valued degree `deg` on a sublattice `dom`,
viewed as minus infinity elsewhere. -/
structure MaxProblem (X : Type*) [Lattice X] [TopologicalSpace X] where
  dom : Set X
  deg : X → ℝ
  nonempty : dom.Nonempty
  bounded : ∃ b, ∀ x ∈ dom, deg x ≤ b
  closed (t : ℝ) : IsClosed {x | x ∈ dom ∧ t ≤ deg x}
  inf_mem : ∀ ⦃x y⦄, x ∈ dom → y ∈ dom → x ⊓ y ∈ dom
  sup_mem : ∀ ⦃x y⦄, x ∈ dom → y ∈ dom → x ⊔ y ∈ dom
  supermodular : ∀ ⦃x y⦄, x ∈ dom → y ∈ dom → deg x + deg y ≤ deg (x ⊓ y) + deg (x ⊔ y)

namespace MaxProblem

variable {X : Type*} [CompleteLattice X] [TopologicalSpace X] (d : MaxProblem X)

def value := sSup (d.deg '' d.dom)

def winners : Set X := {x | x ∈ d.dom ∧ d.deg x = d.value}

def largest := sSup d.winners
def smallest := sInf d.winners

lemma le_value {x} (hx : x ∈ d.dom) : d.deg x ≤ d.value := by
  obtain ⟨b,hb⟩ := d.bounded
  refine le_csSup ⟨b,?_⟩ (Set.mem_image_of_mem _ hx)
  rintro _ ⟨y,hy,rfl⟩
  exact hb y hy

lemma value_le {v : ℝ} (h : ∀ x ∈ d.dom, d.deg x ≤ v) : d.value ≤ v :=
  csSup_le (d.nonempty.image _) (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)

lemma mem_winners {x} (hx : x ∈ d.dom) (h : d.value ≤ d.deg x) :
    x ∈ d.winners := ⟨hx, (d.le_value hx).antisymm h⟩

lemma sup_mem_winners {x y} (hx : x ∈ d.winners) (hy : y ∈ d.winners) :
    x ⊔ y ∈ d.winners := by
  refine d.mem_winners (d.sup_mem hx.1 hy.1) ?_
  linarith only [d.supermodular hx.1 hy.1, hx.2, hy.2, d.le_value (d.inf_mem hx.1 hy.1)]

lemma inf_mem_winners {x y} (hx : x ∈ d.winners) (hy : y ∈ d.winners) :
    x ⊓ y ∈ d.winners := by
  refine d.mem_winners (d.inf_mem hx.1 hy.1) ?_
  linarith only [d.supermodular hx.1 hy.1, hx.2, hy.2, d.le_value (d.sup_mem hx.1 hy.1)]

lemma closed_winners : IsClosed d.winners := by
  have eq : d.winners = {x | x ∈ d.dom ∧ d.value ≤ d.deg x} := Set.ext fun _ ↦
    ⟨fun h ↦ ⟨h.1,h.2.ge⟩, fun h ↦ d.mem_winners h.1 h.2⟩
  exact eq.symm ▸ d.closed d.value

/-- Superlevel membership at a moving threshold passes to limits. -/
lemma mem_of_frequently {ι : Type*} {l : Filter ι} {f : ι → X} {x : X} {t : ι → ℝ} {b : ℝ}
    (hf : Tendsto f l (𝓝 x)) (ht : Tendsto t l (𝓝 b))
    (h : ∃ᶠ i in l, f i ∈ d.dom ∧ t i ≤ d.deg (f i)) :
    x ∈ d.dom ∧ b ≤ d.deg x := by
  have smaller (c : ℝ) (hc : c < b) : x ∈ d.dom ∧ c ≤ d.deg x :=
    (d.closed c).mem_of_frequently_of_tendsto
      ((h.and_eventually (ht.eventually (lt_mem_nhds hc))).mono fun i hi ↦
        ⟨hi.1.1, (show c < t i from hi.2).le.trans hi.1.2⟩)
      hf
  obtain ⟨c,hc⟩ := exists_lt b
  exact ⟨(smaller c hc).1, le_of_forall_lt_imp_le_of_dense fun c hc ↦ (smaller c hc).2⟩

private def chain (x : ℕ → X) (n : ℕ) : ℕ → X
  | 0 => x n
  | k+1 => x n ⊔ chain x (n+1) k

section Convergence
variable [SupConvergenceClass X] [InfConvergenceClass X]

/-- A limsup on a sequence with summable deficits is a winner.
Here we construct such a sequence and its limsup. -/
lemma winners_nonempty : d.winners.Nonempty := by
  obtain ⟨r,hr,hr0,hrlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  suffices ∀ n, ∃ x ∈ d.dom, d.value - (r n - r (n+1)) ≤ d.deg x by
    choose x hx hsmall using this
    let y (n : ℕ) := ⨆ k, chain x n k
    have hchain (n) : Monotone (chain x n) := by
      apply monotone_nat_of_le_succ
      intro k
      induction k generalizing n with
      | zero => rw [chain, chain]; exact le_sup_left
      | succ k ih =>
        simp only [chain]
        exact sup_le_sup le_rfl (ih (n + 1))
    have hy (n) : y n ∈ d.dom ∧ d.value - r n ≤ d.deg (y n) := by
      refine (d.closed _).mem_of_tendsto (tendsto_atTop_iSup (hchain n)) ?_
      refine Eventually.of_forall fun k ↦ ?_
      change chain x n k ∈ d.dom ∧ _
      induction k generalizing n with
      | zero =>
        rw [chain]
        exact ⟨hx n, by linarith only [hsmall n, hr0 (n+1)]⟩
      | succ k ih =>
        rw [chain]
        obtain ⟨hi,hdeg⟩ := ih (n+1)
        refine ⟨d.sup_mem (hx n) hi, ?_⟩
        linarith only [d.supermodular (hx n) hi, hsmall n, hdeg,
                       d.le_value (d.inf_mem (hx n) hi)]
    have a : Antitone y := by
      exact antitone_nat_of_succ_le fun n ↦
        iSup_le fun k ↦ le_iSup_of_le (k+1) (by rw [chain]; exact le_sup_right)
    have hlim : Tendsto (fun n ↦ d.value - r n) atTop (𝓝 d.value) := by
      simpa using hrlim.const_sub d.value
    obtain ⟨m,h⟩ := d.mem_of_frequently (tendsto_atTop_iInf a) hlim
      (Eventually.of_forall hy).frequently
    exact ⟨_, d.mem_winners m h⟩
  intro n
  have lt : d.value - (r n - r (n+1)) < d.value :=
    sub_lt_self _ (sub_pos.mpr (hr (lt_add_one _)))
  obtain ⟨_, ⟨x,hx,rfl⟩,h⟩ := exists_lt_of_lt_csSup (d.nonempty.image _) lt
  exact ⟨x,hx,h.le⟩

lemma largest_mem : d.largest ∈ d.winners := by
  let : (atTop : Filter d.winners).NeBot := atTop_neBot_iff.mpr
    ⟨d.winners_nonempty.coe_sort,
      ⟨fun x y ↦ ⟨⟨x.val ⊔ y.val, d.sup_mem_winners x.property y.property⟩,le_sup_left,le_sup_right⟩⟩⟩
  exact d.closed_winners.mem_of_tendsto
    (SupConvergenceClass.tendsto_coe_atTop_isLUB _ _ (isLUB_sSup d.winners))
    (Eventually.of_forall fun x ↦ x.property)

lemma smallest_mem : d.smallest ∈ d.winners := by
  let : (atBot : Filter d.winners).NeBot := atBot_neBot_iff.mpr
    ⟨d.winners_nonempty.coe_sort,
      ⟨fun x y ↦ ⟨⟨x.val ⊓ y.val, d.inf_mem_winners x.property y.property⟩,inf_le_left,inf_le_right⟩⟩⟩
  exact d.closed_winners.mem_of_tendsto
    (InfConvergenceClass.tendsto_coe_atBot_isGLB _ _ (isGLB_sInf d.winners))
    (Eventually.of_forall fun x ↦ x.property)

end Convergence

lemma le_largest {x} (h : x ∈ d.winners) : x ≤ d.largest := le_sSup h
lemma smallest_le {x} (h : x ∈ d.winners) : d.smallest ≤ x := sInf_le h

end MaxProblem

/-! ## Dependence on price in a length lattice

As a penalty (price) per unit length rises, the possible winners only
decrease. One-sided limits recover both extremal winners. The limit
values at infinite price (positive or negative) reflect upper
semicontinuity at zero and at the whole object.
-/

namespace MaxProblem

open BSD.SharedCat

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (d : MaxProblem X) {x y : X} {s t : ℝ}

private lemma monotone_size : Monotone (size : X → ℝ) :=
  LengthLattice.isSize.strictMono.monotone

private lemma size_nn (x : X) : 0 ≤ size x :=
  (LengthLattice.isSize (X := X)).bot ▸ monotone_size (bot_le : ⊥ ≤ x)

private lemma cont_size : Continuous (size : X → ℝ) := by
  have le (x y : X) : size x - size y ≤ dist x y := by
    rw [LengthLattice.dist_eq]
    exact sub_le_sub (monotone_size le_sup_left) (monotone_size inf_le_right)
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [le x y, le y x, dist_comm x y, hy]

/-- Subtract the price `s` per unit length. -/
def price (s : ℝ) : MaxProblem X where
  dom := d.dom
  deg x := d.deg x + (-s) * size x
  nonempty := d.nonempty
  bounded := by
    obtain ⟨b,hb⟩ := d.bounded
    exact ⟨b + |-s| * size (⊤ : X), fun x hx ↦ add_le_add (hb x hx)
      (mul_le_mul (le_abs_self _) (monotone_size le_top) (size_nn x) (abs_nonneg _))⟩
  closed t := by
    refine isClosed_iff_frequently.mpr fun x hx ↦ ?_
    have h := d.mem_of_frequently (tendsto_id (x := 𝓝 x))
      (((cont_size.tendsto x).const_mul (-s)).const_sub t)
      (hx.mono fun _ h ↦ ⟨h.1, sub_le_iff_le_add.mpr h.2⟩)
    exact ⟨h.1, sub_le_iff_le_add.mp h.2⟩
  inf_mem := d.inf_mem
  sup_mem := d.sup_mem
  supermodular := by
    intro x y hx hy
    linarith only [d.supermodular hx hy, congrArg (fun z ↦ -s*z) (LengthLattice.isSize.modular x y)]

def transform (s : ℝ) := (d.price s).value
def level (s : ℝ) := (d.price s).largest
def strict (s : ℝ) := (d.price s).smallest
def Wins (s : ℝ) (x : X) := x ∈ d.dom ∧ d.deg x + (-s) * size x = d.transform s

lemma le_transform (hx : x ∈ d.dom) (s : ℝ) :
    d.deg x + (-s) * size x ≤ d.transform s :=
  (d.price s).le_value hx

lemma wins_of_ge (hx : x ∈ d.dom) (h : d.transform s ≤ d.deg x + (-s)*size x) :
    d.Wins s x :=
  (d.price s).mem_winners hx h

variable {d} in
lemma Wins.le_level (h : d.Wins s x) : x ≤ d.level s := (d.price s).le_largest h

variable {d} in
lemma Wins.strict_le (h : d.Wins s x) : d.strict s ≤ x := (d.price s).smallest_le h

/-- Comparison across distinct prices by exchanging meet and join. -/
lemma winner_le (hs : s < t) (hx : d.Wins s x) (hy : d.Wins t y) :
    y ≤ x := by
  have si := d.le_transform (d.inf_mem hx.1 hy.1) t
  have su := d.le_transform (d.sup_mem hx.1 hy.1) s
  have sm := d.supermodular hx.1 hy.1
  have hi : size y ≤ size (x ⊓ y) := by
    refine le_of_mul_le_mul_left ?_ (sub_pos.mpr hs)
    linarith only [hx.2, hy.2, si, su, sm, congrArg (s * ·) (LengthLattice.isSize.modular x y)]
  by_contra h
  exact (LengthLattice.isSize.strictMono (lt_of_le_of_ne inf_le_right (mt inf_eq_right.mp h))).not_ge hi

variable [SupConvergenceClass X] [InfConvergenceClass X]

lemma wins_level (s : ℝ) : d.Wins s (d.level s) := (d.price s).largest_mem
lemma wins_strict (s : ℝ) : d.Wins s (d.strict s) := (d.price s).smallest_mem

lemma strict_le_level (s : ℝ) : d.strict s ≤ d.level s :=
  (d.wins_strict s).le_level

lemma level_le_strict (h : s < t) : d.level t ≤ d.strict s :=
  d.winner_le h (d.wins_strict _) (d.wins_level _)

omit [SupConvergenceClass X] [InfConvergenceClass X] in
lemma wins_antitone {f : ℝ → X} (hf : ∀ s, d.Wins s (f s)) : Antitone f := by
  intro s t h
  rcases eq_or_lt_of_le h with rfl|h
  · exact le_rfl
  · exact d.winner_le h (hf _) (hf _)

lemma antitone_level : Antitone d.level := d.wins_antitone d.wins_level
lemma antitone_strict : Antitone d.strict := d.wins_antitone d.wins_strict

variable {d} in
omit [SupConvergenceClass X] [InfConvergenceClass X] in
lemma Wins.subgradient (h : d.Wins s x) (t : ℝ) :
    (t - s) * -size x ≤ d.transform t - d.transform s := by
  linarith only [h.2, d.le_transform h.1 t]

lemma wins_lim {ι : Type*} {l : Filter ι} {f : ι → X} {p : ι → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hp : Tendsto p l (𝓝 s))
    (h : ∃ᶠ i in l, d.Wins (p i) (f i)) :
    d.Wins s x := by
  -- compare along the net with a fixed winner at s
  let y := d.level s
  have hy : d.Wins s y := d.wins_level _
  have lo : ∃ᶠ i in l, f i ∈ d.dom ∧
      (d.deg y + (-p i)*size y - (-p i)*size (f i)) ≤ d.deg (f i) :=
    h.mono fun i hi ↦ ⟨hi.1, sub_le_iff_le_add.mpr <|
      (d.le_transform hy.1 (p i)).trans_eq hi.2.symm⟩
  obtain ⟨m,j⟩ := d.mem_of_frequently hf
    (((hp.neg.mul_const (size y)).const_add (d.deg y)).sub
      (hp.neg.mul ((cont_size.tendsto x).comp hf))) lo
  exact d.wins_of_ge m (hy.2.symm.trans_le (sub_le_iff_le_add.mp j))

section Limits
variable {f : ℝ → X}

lemma level_eq_iInf (hf : ∀ s, d.Wins s (f s)) (s : ℝ) :
    d.level s = ⨅ t : Set.Iio s, f t := by
  apply le_antisymm
  · exact le_iInf fun t ↦ d.winner_le t.property (hf _) (d.wins_level s)
  have hu : Tendsto f (𝓝[<] s) (𝓝 (⨅ t : Set.Iio s, f t)) := by
    apply (tendsto_comp_coe_Iio_atTop (a := s)).mp
    exact tendsto_atTop_iInf (fun _ _ h ↦ d.wins_antitone hf h)
  exact (d.wins_lim hu (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    (Eventually.of_forall hf).frequently).le_level

lemma strict_eq_iSup (hf : ∀ s, d.Wins s (f s)) (s : ℝ) :
    d.strict s = ⨆ t : Set.Ioi s, f t := by
  have hu : Tendsto f (𝓝[>] s) (𝓝 (⨆ t : Set.Ioi s, f t)) := by
    apply (tendsto_comp_coe_Ioi_atBot (a := s)).mp
    exact tendsto_atBot_iSup (fun _ _ h ↦ d.wins_antitone hf h)
  apply le_antisymm
  · exact (d.wins_lim hu (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      (Eventually.of_forall hf).frequently).strict_le
  · exact iSup_le fun t ↦ d.winner_le t.property (d.wins_strict s) (hf _)

lemma tendsto_level (hf : ∀ s, d.Wins s (f s)) (s : ℝ) :
    Tendsto f (𝓝[<] s) (𝓝 (d.level s)) := by
  rw [d.level_eq_iInf hf]
  exact (tendsto_comp_coe_Iio_atTop (a := s)).mp
    (tendsto_atTop_iInf (fun _ _ h ↦ d.wins_antitone hf h))

lemma tendsto_strict (hf : ∀ s, d.Wins s (f s)) (s : ℝ) :
    Tendsto f (𝓝[>] s) (𝓝 (d.strict s)) := by
  rw [d.strict_eq_iSup hf]
  exact (tendsto_comp_coe_Ioi_atBot (a := s)).mp
    (tendsto_atBot_iSup (fun _ _ h ↦ d.wins_antitone hf h))

private lemma boundary_upper {p : ℝ → ℝ}
    (hp : ∀ t y, y ∈ d.dom → p t * (size y - size x) = t * dist y x)
    {b : ℝ} (hb : x ∈ d.dom → d.deg x < b) :
    ∀ᶠ t in atTop, d.transform (p t) + p t * size x < b := by
  obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp (d.closed b).isOpen_compl x
    (fun h ↦ (hb h.1).not_ge h.2)
  obtain ⟨B,hB⟩ := d.bounded
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_id.atTop_mul_const hε).eventually (eventually_gt_atTop (B-b))] with t ht ht'
  let y := d.level (p t)
  have hy : d.Wins (p t) y := d.wins_level _
  have val : d.transform (p t) + p t * size x = d.deg y - t * dist y x := by
    linarith only [hy.2, hp t y hy.1]
  rw [val]
  rcases lt_or_ge (dist y x) ε with h|h
  · have lt : d.deg y < b := lt_of_not_ge (fun ge ↦ ball h ⟨hy.1,ge⟩)
    exact (sub_le_self _ (mul_nonneg ht dist_nonneg)).trans_lt lt
  · change B-b < t * ε at ht'
    linarith only [mul_le_mul_of_nonneg_left h ht, ht', hB y hy.1]

private lemma transform_boundary {p : ℝ → ℝ}
    (hp : ∀ t y, y ∈ d.dom → p t * (size y - size x) = t * dist y x)
    (hx : x ∈ d.dom) :
    Tendsto (fun t ↦ d.transform (p t) + p t * size x) atTop (𝓝 (d.deg x)) := by
  refine tendsto_order.mpr ⟨?_, fun b hb ↦ d.boundary_upper hp (fun _ ↦ hb)⟩
  exact fun b hb ↦ Eventually.of_forall fun t ↦ by
    linarith only [hb, d.le_transform hx (p t)]

omit [SupConvergenceClass X] [InfConvergenceClass X] in
private lemma wins_boundary {p : ℝ → ℝ}
    (hp : ∀ t y, y ∈ d.dom → p t * (size y - size x) = t * dist y x)
    (hx : x ∈ d.dom) (hf : ∀ s, d.Wins s (f s)) :
    Tendsto (fun t ↦ f (p t)) atTop (𝓝 x) := by
  obtain ⟨B,hB⟩ := d.bounded
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_id.atTop_mul_const hε).eventually (eventually_gt_atTop (B - d.deg x))]
    with t ht ht'
  change B - d.deg x < t * ε at ht'
  refine lt_of_not_ge fun h ↦ ?_
  have hy := hf (p t)
  linarith only [d.le_transform hx (p t), hy.2, hp t _ hy.1,
    hB _ hy.1, ht', mul_le_mul_of_nonneg_left h ht]

omit [SupConvergenceClass X] [InfConvergenceClass X] in
private lemma lower_price (h : ∀ y ∈ d.dom, x ≤ y) (t : ℝ) (y : X) (hy : y ∈ d.dom) :
    t * (size y - size x) = t * dist y x := by
  rw [LengthLattice.dist_eq, sup_eq_left.mpr (h y hy), inf_eq_right.mpr (h y hy)]

omit [SupConvergenceClass X] [InfConvergenceClass X] in
private lemma upper_price (h : ∀ y ∈ d.dom, y ≤ x) (t : ℝ) (y : X) (hy : y ∈ d.dom) :
    (-t) * (size y - size x) = t * dist y x := by
  rw [LengthLattice.dist_eq, sup_eq_right.mpr (h y hy), inf_eq_left.mpr (h y hy),
    neg_mul, ← mul_neg, neg_sub]

lemma transform_atTop (hx : x ∈ d.dom) (h : ∀ y ∈ d.dom, x ≤ y) :
    Tendsto (fun t ↦ d.transform t + t * size x) atTop (𝓝 (d.deg x)) :=
  d.transform_boundary (p := id) (d.lower_price h) hx

lemma transform_atTop_notMem (hx : x ∉ d.dom) (h : ∀ y ∈ d.dom, x ≤ y) :
    Tendsto (fun t ↦ d.transform t + t * size x) atTop atBot :=
  tendsto_atBot.mpr fun b ↦
    (d.boundary_upper (p := id) (d.lower_price h) (b := b) (fun hm ↦ (hx hm).elim)).mono
      (fun _ hlt ↦ hlt.le)

lemma transform_atBot (hx : x ∈ d.dom) (h : ∀ y ∈ d.dom, y ≤ x) :
    Tendsto (fun t ↦ d.transform t + t * size x) atBot (𝓝 (d.deg x)) := by
  simpa only [Function.comp_def, neg_neg] using
    (d.transform_boundary (d.upper_price h) hx).comp tendsto_neg_atBot_atTop

lemma transform_atBot_notMem (hx : x ∉ d.dom) (h : ∀ y ∈ d.dom, y ≤ x) :
    Tendsto (fun t ↦ d.transform t + t * size x) atBot atBot := by
  have lim : Tendsto (fun t ↦ d.transform (-t) + (-t) * size x) atTop atBot :=
    tendsto_atBot.mpr fun b ↦
      (d.boundary_upper (d.upper_price h) (b := b) (fun hm ↦ (hx hm).elim)).mono
        (fun _ hlt ↦ hlt.le)
  simpa only [Function.comp_def, neg_neg] using lim.comp tendsto_neg_atBot_atTop

omit [SupConvergenceClass X] [InfConvergenceClass X] in
lemma wins_atTop (hx : x ∈ d.dom) (h : ∀ y ∈ d.dom, x ≤ y) (hf : ∀ s, d.Wins s (f s)) :
    Tendsto f atTop (𝓝 x) :=
  d.wins_boundary (p := id) (d.lower_price h) hx hf

omit [SupConvergenceClass X] [InfConvergenceClass X] in
lemma wins_atBot (hx : x ∈ d.dom) (h : ∀ y ∈ d.dom, y ≤ x) (hf : ∀ s, d.Wins s (f s)) :
    Tendsto f atBot (𝓝 x) := by
  simpa only [Function.comp_def, neg_neg] using
    (d.wins_boundary (d.upper_price h) hx hf).comp tendsto_neg_atBot_atTop

end Limits

end MaxProblem

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
