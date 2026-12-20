module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Logic.Small.List
public import Mathlib.Order.Extension.Well
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C03.ExtD

universe u v w

/-- A family of trials, with bounded-above scores indexed by a well-order.
We can reset any score to nonnegative without affecting earlier ones. -/
structure Game (I : Type u) (T : Type v) [LinearOrder I] where
  err : T → ℝ
  score : T → I → ℝ
  init : ∃ t, err t ≤ 0
  reset (t : T) (i : I) : ∃ t', err t' ≤ err t ∧
    (∀ j < i, score t' j = score t j) ∧ 0 ≤ score t' i
  bounded (i : I) : ∃ b, ∀ t, score t i ≤ b

namespace Game

variable {I : Type u} {T : Type v} [LinearOrder I] [WellFoundedLT I]
variable (g : Game I T)

/-- Candidate values for the next score given targets on the earlier ones.
Dummy value 0 ensures nonemptiness. -/
def candidates (i : I) (p : ∀ j : I, j < i → ℝ) : Set ℝ :=
  {v | v = 0 ∨
    ∀ (s : Finset I) (h : ∀ j ∈ s, j < i) (a : ℝ), 0 < a →
      ∃ t, g.err t ≤ a ∧
        (∀ j, ∀ hj : j ∈ s, p j (h j hj) - a ≤ g.score t j) ∧ v ≤ g.score t i}

omit [WellFoundedLT I] in
private theorem candidates_bdd (i : I) (p) : BddAbove (g.candidates i p) := by
  obtain ⟨b, hb⟩ := g.bounded i
  refine ⟨max 0 b, ?_⟩
  rintro v (rfl | hv)
  · exact le_max_left ..
  obtain ⟨t, -, -, ht⟩ := hv ∅ (by simp) 1 one_pos
  exact le_max_of_le_right (ht.trans (hb t))

/-- Lexicographically optimal scores (as limiting values). -/
def value : I → ℝ :=
  wellFounded_lt.fix fun i p => sSup (g.candidates i p)

private theorem value_eq (i : I) :
    g.value i = sSup (g.candidates i (fun j _ => g.value j)) :=
  wellFounded_lt.fix_eq (fun i p => sSup (g.candidates i p)) i

/-- Lower approximation simultaneously on any finite list. -/
theorem feasible (s : Finset I) {a : ℝ} (ha : 0 < a) :
    ∃ t, g.err t ≤ a ∧ ∀ j ∈ s, g.value j - a ≤ g.score t j := by
  induction s using Finset.induction_on_max with
  | empty =>
    obtain ⟨t, ht⟩ := g.init
    exact ⟨t, ht.trans ha.le, by simp⟩
  | insert i s h ih =>
    simp only [Finset.forall_mem_insert]
    have hlt : g.value i - a < g.value i := sub_lt_self _ ha
    obtain ⟨v, hk, hv⟩ := exists_lt_of_lt_csSup (by exact ⟨0, Or.inl rfl⟩)
      (hlt.trans_eq (g.value_eq i))
    rcases hk with rfl | h'
    · obtain ⟨t, ht, ht'⟩ := ih
      obtain ⟨t', he, heq, hi⟩ := g.reset t i
      refine ⟨t', he.trans ht, hv.le.trans hi, fun j hj => ?_⟩
      exact (ht' j hj).trans_eq (heq j (h j hj)).symm
    · obtain ⟨t, ht, hj, hi⟩ := h' s h a ha
      exact ⟨t, ht, hv.le.trans hi, hj⟩

/-- Exact upper bound given earlier maxima. -/
theorem score_le (i : I) {t : T} (he : g.err t ≤ 0)
    (h : ∀ j < i, g.value j ≤ g.score t j) : g.score t i ≤ g.value i := by
  rw [value_eq]
  exact le_csSup (g.candidates_bdd ..) (Or.inr fun _ hj _ ha =>
    ⟨t, he.trans ha.le, fun j hj' => (sub_le_self _ ha.le).trans (h j (hj j hj')), le_rfl⟩)

/-- Affine error estimate against finitely many prior deficits. -/
private theorem error_bound (i : I) {a : ℝ} (ha : 0 < a) :
    ∃ s : Finset I, (∀ j ∈ s, j < i) ∧ ∃ b > 0, ∃ K > (0:ℝ), ∀ t, g.err t ≤ b →
      max (g.score t i - g.value i) 0 ≤
        a + K * ∑ j ∈ s, max (g.value j - g.score t j) 0 := by
  have hn : g.value i + a ∉ g.candidates i (fun j _ => g.value j) :=
    fun h => (lt_add_of_pos_right (g.value i) ha).not_ge
      ((le_csSup (g.candidates_bdd ..) h).trans_eq (g.value_eq i).symm)
  simp only [candidates, Set.mem_ofPred_eq, not_or, not_forall] at hn
  obtain ⟨-, s, hs, b, hb, h⟩ := hn
  obtain ⟨d, hd⟩ := g.bounded i
  let D := |d - g.value i| + 1
  have hD : 0 < D := by unfold D; positivity
  let K := D / b
  have hK : 0 < K := div_pos hD hb
  refine ⟨s, hs, b, hb, K, hK, fun t he => ?_⟩
  set z := ∑ j ∈ s, max (g.value j - g.score t j) 0
  have hz : 0 ≤ K * z :=
    mul_nonneg hK.le (Finset.sum_nonneg fun _ _ => le_max_right ..)
  refine max_le ?_ (add_nonneg ha.le hz)
  rcases le_total z b with hsmall | hlarge
  · refine le_add_of_le_of_nonneg (le_of_not_gt fun hbig => ?_) hz
    apply h
    refine ⟨t, he, fun j hj => ?_, (lt_sub_iff_add_lt'.mp hbig).le⟩
    · have : g.value j - g.score t j ≤ b :=
        calc
          _ ≤ max (g.value j - g.score t j) 0 := le_max_left ..
          _ ≤ z := Finset.single_le_sum (f := fun j => max (g.value j - g.score t j) 0)
            (fun _ _ => le_max_right ..) hj
          _ ≤ b := hsmall
      exact sub_le_comm.mp this
  · calc
      _ ≤ d - g.value i := sub_le_sub (hd t) le_rfl
      _ ≤ D := le_add_of_le_of_nonneg (le_abs_self _) zero_le_one
      _ = K * b := (div_mul_cancel₀ D hb.ne').symm
      _ ≤ a + K * z :=
        le_add_of_nonneg_of_le ha.le (mul_le_mul_of_nonneg_left hlarge hK.le)

/-- Uniform threshold for finitely many conditions (with possibly dependent
witnesses). -/
theorem finite_threshold {J : Type*} (s : Finset J) (P : J → ℝ → Prop)
    (h : ∀ j ∈ s, ∃ b > 0, P j b) :
    ∃ c > 0, ∀ j ∈ s, ∃ b ≥ c, P j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert j s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨⟨a, ha, hj⟩, h⟩ := h
    obtain ⟨c, hc, hs⟩ := ih h
    refine ⟨min a c, lt_min ha hc, ?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨⟨a, min_le_left .., hj⟩, fun j hj => ?_⟩
    obtain ⟨b, hb, h⟩ := hs j hj
    exact ⟨b, (min_le_right ..).trans hb, h⟩

private theorem deficit_le {ι : Type*} [Fintype ι] (w d : ι → ℝ)
    (h : 0 ≤ ∑ i, w i * d i) :
    (∑ i, w i * max (-d i) 0) ≤ ∑ i, w i * max (d i) 0 := by
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  simpa only [← mul_sub, show ∀ a : ℝ, max a 0 - max (-a) 0 = a
    from posPart_sub_negPart] using h

/-- Expected positive excess is uniformly small for sufficiently small errors,
provided earlier expected scores attain or exceed their target.
Weights need not be normalized. -/
theorem expected (i : I) (a : ℝ) (ha : 0 < a) :
    ∃ b > 0, ∀ {ι : Type} [Fintype ι] (w : ι → ℝ), (∀ k, 0 ≤ w k) →
      ∀ t : ι → T, (∀ k, g.err (t k) ≤ b) →
        (∀ j < i, 0 ≤ ∑ k, w k * (g.score (t k) j - g.value j)) →
      (∑ k, w k * max (g.score (t k) i - g.value i) 0) ≤
        (∑ k, w k) * a := by
  induction i using (wellFounded_lt (α := I)).induction generalizing a with
  | h i ih =>
    obtain ⟨s, hs, b, hb, K, hK, hmain⟩ := g.error_bound i (half_pos ha)
    let n : ℝ := s.card
    have hp : 0 < n + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
    let e := a / 2 / (K * (n + 1))
    have he : 0 < e := div_pos (half_pos ha) (mul_pos hK hp)
    obtain ⟨c, hc, hs'⟩ := finite_threshold s _
      (fun j hj => ih j (hs j hj) e he)
    refine ⟨min b c, lt_min hb hc, ?_⟩
    intro ι _ w hw t ht hpast
    let W := ∑ k, w k
    let d (j : I) (k : ι) := max (g.value j - g.score (t k) j) 0
    have hprev : ∀ j ∈ s, (∑ k, w k * d j k) ≤ W * e := by
      intro j hj
      obtain ⟨_, hc', h⟩ := hs' j hj
      refine le_trans ?_ (h w hw t (fun k =>
        (le_min_iff.mp (ht k)).2.trans hc') (fun _ hq => hpast _ (hq.trans (hs j hj))))
      simpa only [neg_sub] using deficit_le w _ (hpast j (hs j hj))
    have hW : 0 ≤ W := Finset.sum_nonneg fun k _ => hw k
    calc
      _ ≤ ∑ k, (w k * (a / 2) + K * ∑ j ∈ s, w k * d j k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := mul_le_mul_of_nonneg_left
          (hmain (t k) (le_min_iff.mp (ht k)).1) (hw k)
        rw [← Finset.mul_sum, mul_left_comm K, ← mul_add]
        exact h
      _ = W * (a / 2) + K * ∑ j ∈ s, ∑ k, w k * d j k := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ W * (a / 2) + K * ((n + 1) * (W * e)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hK.le)
        have h := Finset.sum_le_sum hprev
        rw [Finset.sum_const, nsmul_eq_mul] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (mul_nonneg hW he.le))
      _ = W * a := by
        rw [← mul_assoc K, mul_left_comm _ W]
        dsimp only [e]
        rw [mul_div_cancel₀ _ (mul_pos hK hp).ne', ← mul_add, add_halves]

end Game

/-! ## Index of requests

A node carrying root data and a list of weighted pointers to previous nodes.
There is a node for every request built on finitely many given nodes.
We use a finitary W-type and order by height. -/

open scoped NNReal

universe z

inductive Ask {X : Type u} (α : X → Type v) (β : X → X → Type w) :
    X → Type (max u v w)
  | node {x} (data : α x) (n : ℕ) (wt : Fin n → ℝ≥0)
      (src : Fin n → X) (label : ∀ i, β (src i) x)
      (child : ∀ i, Ask α β (src i)) : Ask α β x

namespace Ask

variable {X : Type u} {α : X → Type v} {β : X → X → Type w} {x : X}

def data : Ask α β x → α x
  | node a _ _ _ _ _ => a

abbrev Ptr (α : X → Type v) (β : X → X → Type w) (x : X) :=
  Σ y, β y x × Ask α β y

def deps : Ask α β x → List (ℝ≥0 × Ptr α β x)
  | node _ _ w s l c => List.ofFn fun i => (w i, ⟨s i, l i, c i⟩)

def make (a : α x) (l : List (ℝ≥0 × Ptr α β x)) : Ask α β x :=
  node a l.length (fun i => (l.get i).1)
    (fun i => (l.get i).2.1) (fun i => (l.get i).2.2.1)
    (fun i => (l.get i).2.2.2)

theorem data_make (a : α x) (l : List (ℝ≥0 × Ptr α β x)) :
    (make a l).data = a := rfl

theorem deps_make (a : α x) (l : List (ℝ≥0 × Ptr α β x)) :
    (make a l).deps = l := List.ofFn_get l

def height : {x : X} → Ask α β x → ℕ
  | _, node _ _ _ _ _ c => Finset.univ.sup (fun i => height (c i)) + 1

/-- Index of scores of all sorts. -/
structure Idx (α : X → Type v) (β : X → X → Type w) where
  sort : X
  node : Ask α β sort

def order (i j : Idx α β) := i.node.height < j.node.height

instance : WellFounded (order (α := α) (β := β)) :=
  wellFounded_lt.onFun (f := fun i : Idx α β => i.node.height)

instance : LinearOrder (Idx α β) := WellFounded.wellOrderExtension order

instance : WellFoundedLT (Idx α β) :=
  WellFounded.wellOrderExtension.wellFounded_lt order

def idx (x : Ask α β x) : Idx α β := ⟨_, x⟩

theorem dep_lt (q : Ask α β x) {p : ℝ≥0 × Ptr α β x} (hp : p ∈ q.deps) :
    p.2.2.2.idx < q.idx := by
  suffices h : order p.2.2.2.idx q.idx from
    Prod.Lex.left _ _ (WellFounded.rank_lt_of_rel h)
  cases q with
  | node a n w s l c =>
    rw [deps] at hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    change (c i).height < (node a n w s l c).height
    rw [height]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => height (c i)) (Finset.mem_univ i))

variable [Small.{z} X] [∀ y, Small.{z} (α y)] [∀ y x, Small.{z} (β y x)]

private theorem smallBound (k : ℕ) :
    ∀ x, Small.{z} {q : Ask α β x // q.height ≤ k} := by
  induction k with
  | zero =>
    intro x
    have : IsEmpty {q : Ask α β x // q.height ≤ 0} := by
      constructor
      rintro ⟨q,h⟩
      cases q
      rw [height] at h
      exact Nat.not_succ_le_zero _ h
    infer_instance
  | succ k ih =>
    intro x
    let raw := α x × Σ n, (Fin n → ℝ≥0) × Σ s : Fin n → X,
      (∀ i, β (s i) x) × (∀ i, {q : Ask α β (s i) // q.height ≤ k})
    let f : raw → Ask α β x :=
      fun b => node b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 (fun i => b.2.2.2.2.2 i)
    have : Small.{z} raw := by unfold raw; infer_instance
    refine small_of_surjective
      (f := fun b : {b : raw // (f b).height ≤ k+1} => ⟨f b, b.property⟩) ?_
    rintro ⟨q, h⟩
    cases q with
    | node a n w s l c =>
      have h' (i) : height (c i) ≤ k := by
        rw [height] at h
        exact le_trans (Finset.le_sup (f := fun i => height (c i)) (Finset.mem_univ i))
          (Nat.le_of_succ_le_succ h)
      exact ⟨⟨(a, ⟨n, w, s, l, fun i => ⟨c i, h' i⟩⟩), h⟩, rfl⟩

instance : Small.{z} (Ask α β x) := by
  have hs (k) := smallBound (α := α) (β := β) k x
  exact small_of_surjective
    (f := fun q : Σ k, {q : Ask α β x // q.height ≤ k} => q.2.1)
    (fun q => ⟨⟨q.height, q, le_rfl⟩, rfl⟩)

instance : Small.{z} (Idx α β) :=
  small_of_surjective (f := fun q : Σ x, Ask α β x => q.2.idx)
    (fun q => ⟨⟨q.sort,q.node⟩,rfl⟩)

end Ask

namespace Game

open Filter

variable {I : Type u} {T : Type v} [LinearOrder I] [WellFoundedLT I]
variable (g : Game I T)

/-- One common net simultaneously approaching every target score from below.
The index type fits any universe large enough to index the scores; the
ultrafilter has a fixed choice of unbounded natural. -/
theorem ultraFeasible [Small.{z} I] :
    ∃ (J : Type z) (u : Ultrafilter J) (t : J → T),
      (∃ n : J → ℕ, Tendsto n (u : Filter J) atTop) ∧
      (∀ a : ℝ, 0 < a → ∀ᶠ j in (u : Filter J), g.err (t j) ≤ a) ∧
      ∀ i : I, ∀ a : ℝ, a < g.value i →
        ∀ᶠ j in (u : Filter J), a ≤ g.score (t j) i := by
  classical
  let J := Finset (Shrink.{z} I) × ℕ
  let u := Ultrafilter.of (atTop : Filter J)
  have later (j : J) : ∀ᶠ k in (u : Filter J), j ≤ k :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  have hn (n : ℕ) : ∀ᶠ j in (u : Filter J), n ≤ j.2 :=
    (later (∅,n)).mono fun _ h => h.2
  let e := (equivShrink.{z} I).symm
  let s (j : J) := j.1.map e.toEmbedding
  let a (j : J) : ℝ := 1 / ((j.2 : ℝ) + 1)
  choose t ht using fun j => g.feasible (s j) (a := a j) (by unfold a; positivity)
  have small {b : ℝ} (hb : 0 < b) : ∀ᶠ j in (u : Filter J), a j ≤ b := by
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hb
    exact (hn n).mono fun j h =>
      le_trans (one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.mpr h) le_rfl)) hn'.le
  refine ⟨J, u, t, ⟨Prod.snd, tendsto_atTop.mpr hn⟩, ?_, ?_⟩
  · exact fun _ hb => (small hb).mono fun j h => (ht j).1.trans h
  · intro i v hv
    obtain ⟨y,rfl⟩ := e.surjective i
    refine ((small (sub_pos.mpr hv)).and (later ({y},0))).mono fun j h =>
      le_trans (le_sub_comm.mp h.1) ((ht j).2 _ ?_)
    exact Finset.mem_map.mpr ⟨y, h.2.1 (Finset.mem_singleton_self _), rfl⟩

end Game
end OAI.NumberTheory.BSD.C03.ExtD
