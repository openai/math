module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Transfer

/-!
# No spanning

We argue by contradiction. With full-rank orbit lattice Y, there are
`N` translates (where N is the dimension) generating Y, and Y contains
`2^c` times each coordinate axis generator for some `c`.

Lower bound: use the hot hypotheses and the extra size to show
`R(Y) ≥ N(D-l) + 1 - Nδ`.

Upper bound in a packet of comparison: above width `l`, Y contributes
at most `N(D-l)`. Subdivide `[0,l]` into short intervals. On each such
layer, Y can be built by adding the N translates. Transport the
corresponding rank increments back to cold rows, where after summing
over the subdivision we only lose one `δ` per row (not per interval!).
Thus `R(Y) ≤ N(D-l) + Nδ`, a contradiction if `2Nδ < 1`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Impl
open Matrix Submodule Filter

variable {ι : Type} {s : Schedule} {D l : ℕ} {δ : ℝ} {R : Score ι}

private def depth (Y : Cell ι) (a : ℕ → ℕ) (n : ℕ) := layer Y (a n)

private lemma depth_zero (Y : Cell ι) :
    depth Y 0 = fun _ ↦ Y :=
  funext fun _ ↦ layer_zero _

/-! ## Rank lower bound -/

section Lower
variable [Fintype ι] [DecidableEq ι]

private def axes (c : ℕ) (t : Finset ι) : Cell ι :=
  t.sup fun i ↦ cycle (Pi.single i 1) c

private lemma axis_gain (le : l ≤ D) (i : ι) (t) (hi : i ∉ t)
    (hot : Hot s D R (fun _ ↦ Pi.single i 1) l δ)
    {c} (small : ∀ᶠ n in s.u, c ≤ step s l n) :
    (D : ℝ) - l - δ ≤ R (fun _ ↦ axes c (insert i t)) - R (fun _ ↦ axes c t) := by
  apply hot (ratio_step s l) (ratio_step s D)
  filter_upwards [small] with n hn
  refine ⟨le_rfl, step_mono le _, le_rfl, Finset.sup_mono (Finset.subset_insert ..),
    ?_, ?_⟩
  · have sub : axes c t ≤ blackout (Pi.single i 1) (step s D n) := by
      refine Finset.sup_le fun k hk ↦ blackout_cycle.mpr ?_
      have ne : k ≠ i := by rintro rfl; contradiction
      rw [dotProduct_single, Pi.single_eq_of_ne ne.symm]; simp
    exact fun _ hx ↦ sub hx
  · have inc : cycle (Pi.single i 1) c ≤ axes c (insert i t) :=
      Finset.le_sup (f := fun i ↦ cycle (Pi.single i 1) c) (Finset.mem_insert_self i t)
    refine ⟨_, inc (cycle_mem _ _), ?_⟩
    simpa using (pow_dvd_pow (2 : ℤ_[2]) hn)

private lemma lower {e j} (pos : 0 < l) (le : l ≤ D)
    (law : Law s D R) (score : ExtraScores s D l δ e j R)
    (Y : Cell ι) (c : ℕ) (inc : ∀ x, (2 ^ c : ℤ_[2]) • x ∈ Y) :
    (Fintype.card ι : ℝ) * (D - (l : ℝ) - δ) + 1 ≤ R (depth Y 0) := by
  have small := (ratio_const s c).ev_le (ratio_step s l) (by exact_mod_cast pos)
  have key (t) : ((insert j t : Finset ι).card : ℝ) * (D - (l : ℝ) - δ) + 1 ≤
      R (fun _ ↦ axes c (insert j t)) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [show insert j (∅ : Finset ι) = {j} by simp, Finset.card_singleton, Nat.cast_one, one_mul]
      have eq : (fun _ ↦ axes c ({j} : Finset ι)) =
          ray (fun _ ↦ Pi.single j 1) (fun _ ↦ c) :=
        funext fun _ ↦ by simp [ray,axes]
      rw [eq]
      have w := law.width (fun _ ↦ Pi.single j 1) (ratio_zero s) (ratio_const s c)
        (small.mono fun n hn ↦ ⟨Nat.zero_le _, hn.trans (step_mono le _)⟩)
      linarith only [score.extra,w]
    | @insert i t hi ih =>
      rw [Finset.insert_comm]
      by_cases h : i ∈ insert j t
      · rwa [Finset.insert_eq_of_mem h]
      rw [Finset.card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
      linarith only [ih,axis_gain le i _ h (score.hot i) small]
  specialize key Finset.univ
  rw [Finset.insert_eq_of_mem (Finset.mem_univ _), Finset.card_univ] at key
  rw [depth_zero]
  refine key.trans (law.mono (Eventually.of_forall fun _ ↦ ?_))
  exact Finset.sup_le fun i _ ↦ cycle_le.mpr (inc _)

end Lower

/-! ## Upper bound: rank on layer intervals -/

variable [Fintype ι]

omit [Fintype ι] in
private lemma sum_bound (law : Law s D R) (H) (K : ι → ℕ → Cell ι) (t : Finset ι) :
    R (H ⊔ t.sup K) - R H ≤ ∑ i ∈ t, (R (H ⊔ K i) - R H) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert, sup_comm (K i), ← sup_assoc]
    have sub := law.submod (H := H) (H' := H ⊔ t.sup K) (K i)
      (Eventually.of_forall fun _ ↦ le_sup_left)
    linarith only [ih,sub]

private lemma layer_bound (law : Law s D R) (Y : Cell ι)
    (f : ι → L ι) (gen : span ℤ_[2] (Set.range f) = Y)
    (H : ℕ → Cell ι) (a : ℕ → ℕ) :
    R (depth Y a) - R H ≤
      ∑ i, (R (H ⊔ ray (fun _ ↦ f i) a) - R H) := by
  refine le_trans (sub_le_sub ?_ le_rfl)
    (sum_bound law H (fun i ↦ ray (fun _ ↦ f i) a) Finset.univ)
  refine law.mono (Eventually.of_forall fun n ↦ le_trans ?_ le_sup_right)
  rw [depth, ← gen, layer_span_le, Finset.sup_apply]
  exact fun i ↦ Finset.le_sup (f := fun i ↦ ray (fun _ ↦ f i) a n) (Finset.mem_univ i)

private lemma tail_bound (law : Law s D R) (le : l ≤ D) (Y : Cell ι)
    (f : ι → L ι) (gen : span ℤ_[2] (Set.range f) = Y) :
    R (depth Y (step s l)) ≤ (Fintype.card ι : ℝ) * (D - (l : ℝ)) := by
  have sum := layer_bound law Y f gen ⊥ (step s l)
  simp only [bot_sup_eq,law.bot,sub_zero] at sum
  refine sum.trans (le_trans (Finset.sum_le_sum (g := fun _ ↦ (D : ℝ) - l)
    (fun i _ ↦ ?_)) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  have w := law.width (fun _ ↦ f i) (ratio_step s l) (ratio_step s D)
    (Eventually.of_forall fun _ ↦ ⟨step_mono le _,le_rfl⟩)
  rwa [law.cutoff,sub_zero] at w

private def sample (Y : Cell ι) (x : L ι) (a b : ℕ → ℕ) : Test ι :=
  ⟨depth Y b, fun _ ↦ x, a, b⟩

omit [Fintype ι] in
private lemma sample_eq {Y : Cell ι} {x : L ι} (hx : x ∈ Y) (a b) :
    (sample Y x a b).gain R =
    R (depth Y b ⊔ ray (fun _ ↦ x) a) - R (depth Y b) := by
  have sub : ray (fun _ ↦ x) b ≤ depth Y b := fun _ ↦ cycle_layer hx _
  simp [Test.gain,Test.atBits,sample,sup_eq_left.mpr sub]

private lemma telescope (N : ℕ) (F : ℕ → ℝ) (J : ι → ℕ → ℝ)
    (local_bound : ∀ k < N, F k - F (k+1) ≤ ∑ i, (J i k - J i (k+1))) :
    F 0 - F N ≤ ∑ i, (J i 0 - J i N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h₁ := ih fun k hk ↦ local_bound k (Nat.lt_succ_of_lt hk)
    have h₂ := local_bound N (Nat.lt_succ_self _)
    rw [Finset.sum_sub_distrib] at *
    linarith only [h₁,h₂]

variable [DecidableEq ι] {G : Type} [Group G] (ρ : G →* Matrix ι ι ℤ_[2])

private lemma mesh {d : ℕ → ℕ} {ε} (ratio : Ratio s d ε) (pos : 0 < ε)
    (hl : 0 < l) (Y : Cell ι) (stable : Stable ρ Y) :
    ∃ (m : ℕ) (a : ℕ → ℕ → ℕ),
      a 0 = 0 ∧ a m = step s l ∧
      ∀ k, ∀ x ∈ Y, Robust ρ s d (sample Y x (a k) (a (k+1))) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((l : ℝ) / ε)
  have mp : (0 : ℝ) < m := lt_trans (by positivity) hm
  let w := (l : ℝ) / m
  have wp : 0 < w := by dsimp [w]; positivity
  have lt : w < ε := (div_lt_iff₀ mp).mpr (by
    rwa [mul_comm, ← div_lt_iff₀ pos])
  have mw : m * w = (l : ℝ) := by dsimp [w]; field_simp
  refine ⟨m,fun k ↦ mark s (k*w), by simp [mark_zero], by simp only [mw,mark_nat],
    fun k _ hx ↦ ?_⟩
  apply layer_robust stable ratio
    (ratio_mark s (by positivity)) (ratio_mark s (by positivity)) _ _ hx <;>
    push_cast <;> linarith only [wp,lt]

/-- Accumulate all layers up to the cold boundary. -/
private lemma accumulation (hl : 0 < l) (e : ι → ℤ) (j : ι)
    (cmp : Compare ρ s D (ExtraScores s D l δ e j))
    (p : ι → G)
    (gen : span ℤ_[2] (Set.range (orbit ρ e ∘ p)) = lattice ρ e) :
    ∃ R, Law s D R ∧ ExtraScores s D l δ e j R ∧
      R (depth (lattice ρ e) 0) - R (depth (lattice ρ e) (step s l)) ≤
        (Fintype.card ι : ℝ) * δ := by
  let Y := lattice ρ e
  let f := orbit ρ e ∘ p
  have mem (i) : f i ∈ Y := orbit_mem _ _ _
  obtain ⟨d,ε,ratio,pos,comparison⟩ := cmp
  obtain ⟨m,a,left,right,safe⟩ := mesh ρ ratio pos hl Y (lattice_stable ρ e)
  let packet i (_ : ℕ) := (p i)⁻¹
  let T (j : ι × Fin m) := sample Y (f j.1) (a j.2) (a (j.2+1 : ℕ))
  obtain ⟨R,R',law,good,law',good',trans⟩ :=
    comparison.transfer packet T (fun j ↦ safe _ _ (mem _))

  let F k := R (depth Y (a k))
  let J i k := R' i (ray (fun _ ↦ zrow e) (a k))
  have stepwise (k) (hk : k < m) :
      F k - F (k+1) ≤ ∑ i, (J i k - J i (k+1)) := by
    refine (layer_bound law Y f gen (depth Y (a (k+1))) (a k)).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    let idx : ι × Fin m := (i,⟨k,hk⟩)
    have mv : move ρ (T idx) (packet i) =
        sample Y (zrow e) (a k) (a (k+1)) := by
      simp [idx, packet, T, sample, move, Test.changeRow,
        f, orbit, ← label_mul, label_one]
    rw [← sample_eq (mem i)]
    change (T idx).gain R ≤ _
    rw [trans i idx,mv]
    exact Test.gain_le _ (law' i) (safe k _ (mem i)).le

  refine ⟨R,law,good,?_⟩
  rw [← left, ← right]
  refine (telescope m F J stepwise).trans ?_
  have single (i) : J i 0 - J i m ≤ δ := by
    dsimp [J]
    rw [left,right]
    exact (good' i).cold
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ single i)

public theorem no_spanning (e : ι → ℤ) (j : ι)
    (s : Schedule) (D l : ℕ) (hl : 0 < l) (hle : l ≤ D)
    (δ : ℝ) (small : 2 * (Fintype.card ι : ℝ) * δ < 1)
    (cmp : Compare ρ s D (ExtraScores s D l δ e j)) :
    ∃ x ≠ 0, Dead ρ e x := by
  by_contra! hn
  have seek (x : L ι) (hx : x ≠ 0) : ∃ g, orbit ρ e g ⬝ᵥ x ≠ 0 := by
    by_contra! hh
    refine hn (up x) (fun eq ↦ hx ?_) ((dead_up ρ e x).mpr hh)
    exact funext fun i ↦ PadicInt.coe_eq_zero.mp (congrFun eq i)
  obtain ⟨p,gen,c,inc⟩ := generators _ seek
  obtain ⟨R,law,good,layers⟩ := accumulation ρ hl e j cmp p gen
  have low := lower hl hle law good (lattice ρ e) c inc
  have tail := tail_bound law hle (lattice ρ e) (orbit ρ e ∘ p) gen
  linarith only [small,layers,low,tail]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Impl
