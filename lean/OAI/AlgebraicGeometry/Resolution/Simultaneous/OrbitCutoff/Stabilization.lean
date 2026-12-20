module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Tensor
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Cutoff
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.OrbitFamily
public import Mathlib.RingTheory.FiniteType
import OAI.RingTheory.LogValuation.Chain
import Mathlib.RingTheory.FiniteStability
import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.FractionField
import OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Shortening
import OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.WindowRealization
import OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Window

/-!
# Uniform cutoff for orbit maxima

A motion word fits a window if its letters occur in order in that list of slots.
Adding a slot can shrink the common kernel of the coefficient maps for the
window. Word shortening then gives a tensor on which the valuation
increases to its maximum among all windows up to a given length.

By `OAI.RingTheory.LogValuation.chain_length_le_trdeg`, the transcendence
degree bounds the number of such increases. A stable window then bounds
all words. The fixed-window estimate gives uniform bounds on the degree
attaining each maximum. This reduces simultaneous attainment to finitely
many inequalities on an enlarged set of marks (`uniform_cutoff`).
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff

open FormalMotion

noncomputable section

open Filter

universe u v
variable {k K S ι X : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

namespace Stabilization

/-! ## Word lengths and finiteness -/

def windows (H : ℕ) : Set (List ι) := {W | W.length ≤ H}

lemma finite_windows [Finite ι] (H : ℕ) : (windows (ι := ι) H).Finite := by
  induction H with
  | zero => simp [windows]
  | succ H ih =>
    refine ((Set.finite_univ.image2 List.cons ih).insert ([] : List ι)).subset ?_
    rintro (_ | ⟨i, W⟩) h
    · exact Set.mem_insert _ _
    · exact .inr ⟨i, trivial, W, Nat.le_of_succ_le_succ h, rfl⟩

lemma length_le {W : List ι} {w} (h : FitsWindow W w) : w.length ≤ W.length := by
  induction h with
  | nil => exact le_rfl
  | post _ i j ih =>
    cases j with
    | zero => simpa using ih.trans (Nat.le_succ _)
    | succ _ => rw [Word.length_post _ _ (Nat.succ_pos _)]; exact Nat.succ_le_succ ih

lemma exists_window_length_eq (w : Word ι) : ∃ W, FitsWindow W w ∧ W.length = w.length := by
  induction w using Word.recPost with
  | nil => exact ⟨_, .nil, rfl⟩
  | post w i j hj ih =>
    obtain ⟨W, h, h'⟩ := ih
    exact ⟨_, h.post i j, by rw [Word.length_post _ _ hj, List.length_cons, h']⟩

lemma nil_or_pre (w : Word ι) : w = .nil ∨ ∃ i j, ∃ (v : Word ι), 0 < j ∧ w = v.pre i j := by
  induction w using Word.recPre with
  | nil => exact .inl rfl
  | pre => exact .inr ⟨_, _, _, by assumption, rfl⟩

/-! ## Persistent chains -/

section
variable [CommRing S] {targets targets' : Set (LogValuation S Γ)}
  {v v' : LogValuation S Γ} {n : ℕ}

/-- A chain of length `n` ending at `v`. At each step some value strictly increases
and the new value is at least that given by any valuation in `targets`. -/
def HasPersistentChain (targets : Set (LogValuation S Γ)) (n : ℕ) (v : LogValuation S Γ) : Prop :=
  ∃ g : ℕ → LogValuation S Γ, g n = v ∧ ∀ i < n,
    g i ≤ g (i + 1) ∧ ∃ t, g i t < g (i + 1) t ∧ ∀ u ∈ targets, u t ≤ g (i + 1) t

lemma hasPersistentChain_zero : HasPersistentChain targets 0 v :=
  ⟨fun _ => v, rfl, by simp⟩

lemma HasPersistentChain.step (h : HasPersistentChain targets n v) (le : v ≤ v')
    (sub : targets' ⊆ targets) (step : ∃ t, v t < v' t ∧ ∀ u ∈ targets', u t ≤ v' t) :
    HasPersistentChain targets' (n + 1) v' := by
  obtain ⟨g, rfl, hg⟩ := h
  refine ⟨Function.update g (n + 1) v', Function.update_self .., fun i hi => ?_⟩
  rw [Function.update_of_ne hi.ne]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
  · rw [Function.update_of_ne (Nat.succ_lt_succ h).ne]
    obtain ⟨hle, t, ht, hmax⟩ := hg i h
    exact ⟨hle, t, ht, fun u hu => hmax u (sub hu)⟩
  · rw [Function.update_self]
    exact ⟨le, step⟩

lemma HasPersistentChain.bound [Algebra K S]
    (h : HasPersistentChain targets n v)
    (hv : v ∈ targets) {R : Type u} [CommRing R] [Algebra K R]
    (ψ : S →ₐ[K] R) (hψ : ∀ t, ψ t = 0 → v t = ⊥) :
    (n : Cardinal) ≤ Algebra.trdeg K R := by
  obtain ⟨g, rfl, hg⟩ := h
  refine LogValuation.chain_length_le_trdeg n g (fun i hi => (hg i hi).1) (fun i hi => ?_) ψ hψ
  obtain ⟨t, ht, hmax⟩ := (hg i hi).2
  have up : ∀ j, i + 1 ≤ j → j ≤ n → g (i + 1) ≤ g j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (Nat.le_of_succ_le hj)).trans (hg j hj).1
  exact ⟨t, ht, (up n hi le_rfl t).antisymm (hmax _ hv)⟩

end

/-! ## Bounding all words by a short window

First, a pointwise criterion. We assume a condition that a new slot
can achieve a lasting gain if some new slot would shrink the kernel.
-/

section

variable (σ : ι → FormalMotion A) (m : LogValuation K Γ) (c : ι → Γ)
  (ν : List ι → LogValuation (RelativeTensor A) Γ) (H : ℕ)

def HasWindowMaximaUpTo : Prop :=
  ∀ W ∈ windows H, IsWindowMaximum σ m c W (ν W)

/-- A kernel drop upon adding one slot. -/
def KernelDrop (W : List ι) : Prop :=
  ∃ (t : RelativeTensor A), (∀ w, FitsWindow W w → coeff σ w t = 0) ∧
  ∃ i w, FitsWindow (i :: W) w ∧ coeff σ w t ≠ 0

/-- Adding one slot to `W` strictly increases the value of a tensor to its
maximum among windows of length at most `H`. -/
def HasMaximalGain (W : List ι) : Prop :=
  ∃ i t, ν W t < ν (i :: W) t ∧ ∀ U ∈ windows H, ν U t ≤ ν (i :: W) t

variable {σ m c ν H}

lemma HasWindowMaximaUpTo.le_cons (h : HasWindowMaximaUpTo σ m c ν H) {W : List ι}
    (hw : W.length < H) (i : ι) : ν W ≤ ν (i :: W) := by
  intro t
  obtain ⟨w, hw', e⟩ := (h W hw.le).attains t
  exact e ▸ (h (i :: W) hw).weightedValue_le t (hw'.cons i)

/-- A longest window with persistent increases is stable under adding a slot. -/
lemma exists_stable_window [Finite ι]
    (hpoly : ∀ i, (σ i).IsAlgebraic) (h : HasWindowMaximaUpTo σ m c ν H)
    (hH : Algebra.trdeg K (RelativeTensor A) < H)
    (hgain : ∀ W : List ι, W.length < H → KernelDrop σ W → HasMaximalGain ν H W) :
    ∃ W : List ι, W.length < H ∧ ∀ i, ν (i :: W) ≤ ν W := by
  let Z := ν '' windows H
  obtain ⟨W, ⟨hw, p⟩, hmax⟩ := Set.exists_max_image
    {W ∈ windows H | HasPersistentChain Z W.length (ν W)} List.length
    ((finite_windows H).sep _) ⟨[], Nat.zero_le _, hasPersistentChain_zero⟩
  -- The chain length bound on the relative tensor product makes the inequality strict.
  have short : W.length < H := by
    have hh := p.bound ⟨W, hw, rfl⟩ (AlgHom.id K (RelativeTensor A)) (by
      intro t ht
      change t = 0 at ht
      simp [ht])
    exact_mod_cast hh.trans_lt hH
  -- A strict decrease of the kernel would extend the chain.
  have nogap : ¬KernelDrop σ W := by
    intro hg
    obtain ⟨i, t, lt, best⟩ := hgain W short hg
    refine Nat.not_succ_le_self _ (hmax (i :: W) ⟨short, ?_⟩)
    apply p.step (h.le_cons short i) (Set.Subset.refl Z)
    exact ⟨t, lt, by rintro _ ⟨U, hU, rfl⟩; exact best U hU⟩
  -- Since kernels cannot drop, algebraicity on W precludes further steps.
  obtain ⟨R, _, _, ψ, hR, hψ⟩ := exists_window_realization σ hpoly W
  refine ⟨W, short, fun i t => ?_⟩
  by_contra! lt
  have sub : {ν (i :: W)} ⊆ Z := Set.singleton_subset_iff.mpr ⟨_, short, rfl⟩
  have p' := p.step (h.le_cons short i) sub ⟨t, lt, by simp⟩
  have hh := p'.bound rfl ψ (by
    intro f hf
    obtain ⟨w, hw', e⟩ := (h (i :: W) short).attains f
    rw [← e, weightedValue_eq_bot_iff]
    by_contra ne
    exact nogap ⟨f, hψ f hf, i, w, hw', ne⟩)
  exact Nat.not_succ_le_self W.length (by exact_mod_cast hh.trans hR)

/-- A stable window bounds all words. -/
lemma bounds_all (h : HasWindowMaximaUpTo σ m c ν H) {W : List ι}
    (hw : W.length < H) (stable : ∀ i, ν (i :: W) ≤ ν W)
    (w : Word ι) (t : RelativeTensor A) : weightedValue σ m c w t ≤ ν W t := by
  induction w using Word.recPost generalizing t with
  | nil => exact (h W hw.le).weightedValue_le t (fitsWindow_nil _)
  | post w i j _ ih =>
    obtain ⟨v, hv, e⟩ := (h W hw.le).attains (taylorRight σ (.single i j) t)
    apply le_trans _ (((h (i :: W) hw).weightedValue_le t (hv.post i j)).trans (stable i t))
    rw [weightedValue_post, weightedValue_post, e]
    exact add_le_add (ih _) le_rfl

end

/-! ## Witnesses of strict increase -/

/-- We have a short word attaining some strict improvement on W, dominating
all words up to a longer horizon. Acting on the right tensor factor with a suffix
gives a strict increase after adding just one slot. -/
lemma hasMaximalGain_of_word {σ : ι → FormalMotion A} {m : LogValuation K Γ} {c : ι → Γ}
    {ν : List ι → LogValuation (RelativeTensor A) Γ} {H : ℕ} (h : HasWindowMaximaUpTo σ m c ν H)
    {W : List ι} (hw : W.length < H)
    (t : RelativeTensor A) (w : Word ι) (lt : ν W t < weightedValue σ m c w t)
    (best : ∀ v : Word ι, v.length ≤ H + w.length →
      weightedValue σ m c v t ≤ weightedValue σ m c w t) :
    HasMaximalGain ν H W := by
  let S := {u | ∃ v, FitsWindow W v ∧ weightedValue σ m c w t ≤ weightedValue σ m c (v ++ u) t}
  have hin : w ∈ S := ⟨.nil, fitsWindow_nil W, by simp⟩
  obtain ⟨u, ⟨v, hv, b⟩, min⟩ :=
    (wellFounded_lt.onFun (f := Word.length)).has_min S ⟨_, hin⟩
  change ∀ u' ∈ S, ¬ u'.length < u.length at min
  rcases nil_or_pre u with rfl | ⟨i, j, u', hj, rfl⟩
  · rw [Word.append_nil] at b
    exact ((lt.trans_le (b.trans ((h W hw.le).weightedValue_le _ hv))).false).elim
  rw [Word.pre, ← Word.append_assoc, ← Word.post, weightedValue_append] at b
  replace b := b.trans (add_le_add ((h (i :: W) hw).weightedValue_le _ (hv.post i j)) le_rfl)
  refine ⟨i, taylorRight σ u' t, ?_, ?_⟩
  · by_contra! hn
    obtain ⟨s, hs, e⟩ := (h W hw.le).attains (taylorRight σ u' t)
    exact min u' ⟨s, hs, by rw [weightedValue_append, e]; exact b.trans (add_le_add hn le_rfl)⟩
      (by rw [Word.length_pre _ _ hj]; omega)
  · intro U hU
    obtain ⟨s, hs, e⟩ := (h U hU).attains (taylorRight σ u' t)
    have hl := best (s ++ u') (by
      have le := le_of_not_gt (min _ hin)
      rw [Word.length_pre _ _ hj] at le
      rw [Word.length_append]
      exact Nat.add_le_add ((length_le hs).trans hU) (Nat.le_of_succ_le le))
    rw [weightedValue_append, e] at hl
    exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (hl.trans b)

section

variable [Finite ι]
  {σ : ι → FormalMotion A} {m : X → LogValuation K Γ} {c : X → ι → Γ} {l : Filter X}

variable (l σ m c) in
/-- Eventually all windows of a given length attain maxima, with uniform bounds on
the degrees needed to evaluate each tensor. -/
def EventuallyHasWindowMaxima (ν : X → List ι → LogValuation (RelativeTensor A) Γ) : Prop :=
  ∀ H, ∃ B : RelativeTensor A → ℕ, ∀ᶠ x in l,
    HasWindowMaximaUpTo σ (m x) (c x) (ν x) H ∧
    ∀ W ∈ windows H, ∀ t, ∃ w, FitsWindow W w ∧ w.degree ≤ B t ∧
      weightedValue σ (m x) (c x) w t = ν x W t

variable (l σ m c) in
def EventuallyContracts : Prop :=
  ∀ i j f, ∀ᶠ x in l, m x ((σ i).taylor j f) + ↑(j • c x i) ≤ m x f

lemma eventually_hasMaximalGain (hc : EventuallyContracts σ m c l)
    {ν} (hb : EventuallyHasWindowMaxima σ m c l ν) {H : ℕ} {W : List ι} (hw : W.length < H)
    (gap : KernelDrop σ W) :
    ∀ᶠ x in l, HasMaximalGain (ν x) H W := by
  obtain ⟨t, zero, i, u, fit, nz⟩ := gap
  obtain ⟨N, short⟩ := exists_length_bound l σ m c hc t
  obtain ⟨B, hB⟩ := hb (H + N)
  -- Only finitely many uses of shortening.
  filter_upwards [hB, (Word.finite_degree_le (B t)).eventually_all.mpr
    (fun w _ => short w)] with x hx reduce
  -- Maximize through horizon H + N.
  obtain ⟨U, hU, max⟩ := Set.exists_max_image (windows (H + N))
    (fun V => ν x V t) (finite_windows _) ⟨[], Nat.zero_le _⟩
  obtain ⟨w, -, bw, e⟩ := hx.2 U hU t
  obtain ⟨v, bv, b⟩ := reduce w bw
  rw [e] at b
  have valid : HasWindowMaximaUpTo σ (m x) (c x) (ν x) H :=
    fun V hV => hx.1 V (Nat.le_trans hV (Nat.le_add_right ..))
  refine hasMaximalGain_of_word valid hw t v ?_ ?_
  · obtain ⟨p, hp, e⟩ := (valid W hw.le).attains t
    rw [← e, (weightedValue_eq_bot_iff ..).mpr (zero p hp)]
    refine lt_of_lt_of_le ?_ (((valid (i :: W) hw).weightedValue_le t fit).trans
      ((max _ (Nat.le_trans hw (Nat.le_add_right ..))).trans b))
    exact bot_lt_iff_ne_bot.mpr ((weightedValue_eq_bot_iff ..).not.mpr nz)
  · intro p hp
    obtain ⟨V, hp', hV⟩ := exists_window_length_eq p
    have ok : V ∈ windows (H + N) := hV.le.trans (hp.trans (Nat.add_le_add_left bv H))
    exact ((hx.1 V ok).weightedValue_le t hp').trans ((max V ok).trans b)

lemma exists_tensor_cutoff [Algebra.FiniteType k A]
    (hc : EventuallyContracts σ m c l) {ν} (hb : EventuallyHasWindowMaxima σ m c l ν)
    (hpoly : ∀ i, (σ i).IsAlgebraic) :
    ∃ B : RelativeTensor A → ℕ, ∀ᶠ x in l, ∀ t, ∃ v : Word ι, v.degree ≤ B t ∧
      ∀ w, weightedValue σ (m x) (c x) w t ≤ weightedValue σ (m x) (c x) v t := by
  obtain ⟨n, e⟩ :=
    Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R := K) (S := RelativeTensor A))
  have hH : Algebra.trdeg K (RelativeTensor A) < ↑(n + 1) := by
    rw [e]; exact_mod_cast Nat.lt_succ_self _
  have eventually_gain := (((finite_windows n).sep (KernelDrop σ)).eventually_all
    (p := fun W x => HasMaximalGain (ν x) (n + 1) W)).mpr
    (fun _ h => eventually_hasMaximalGain hc hb (Nat.lt_succ_of_le h.1) h.2)
  obtain ⟨B, hB⟩ := hb (n + 1)
  refine ⟨B, ?_⟩
  filter_upwards [hB, eventually_gain] with x h g
  obtain ⟨W, hw, stable⟩ := exists_stable_window hpoly h.1 hH
    (fun W hw gap => g W ⟨Nat.le_of_lt_succ hw, gap⟩)
  intro t
  obtain ⟨v, -, b, e⟩ := h.2 W hw.le t
  exact ⟨v, b, fun w => e.symm ▸ bounds_all h.1 hw stable w t⟩

end

/-! ## Using just finite tests -/

section

variable (s : Set X) (σ : ι → FormalMotion A) (m : X → LogValuation K Γ) (c : X → ι → Γ)

/-- The filter generated by families passing finite tests on an arbitrary
finite set of marks in the coordinate ring. -/
def testFilter : Filter X where
  sets := {t | ∃ M D, M.Finite ∧ M ⊆ (A : Set K) ∧
    ∀ x ∈ s, RespectsMarks σ (m x) (c x) M D → x ∈ t}
  univ_sets := ⟨∅, 0, Set.finite_empty, Set.empty_subset _, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨M, D, f, a, h⟩ sub
    exact ⟨M, D, f, a, fun x hx p => sub (h x hx p)⟩
  inter_sets := by
    rintro _ _ ⟨M, D, f, a, h⟩ ⟨N, E, g, b, j⟩
    exact ⟨M ∪ N, max D E, f.union g, Set.union_subset a b, fun x hx p =>
      ⟨h x hx (p.mono Set.subset_union_left (le_max_left ..)),
       j x hx (p.mono Set.subset_union_right (le_max_right ..))⟩⟩

variable [IsFractionRing A K]

lemma eventuallyContracts_testFilter : EventuallyContracts σ m c (testFilter s σ m c) := by
  intro i d x
  -- Test on numerator and denominator.
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors A) x
  let y := algebraMap A K (b : A)
  have nz : y ≠ 0 := (IsLocalization.map_units K b).ne_zero
  have ha : x * y ∈ A := by
    change x * y = a at e
    rw [e]
    exact a.property
  refine ⟨{x * y, y}, d, by simp,
    Set.insert_subset ha (Set.singleton_subset_iff.mpr b.val.property),
    fun r _ p => ?_⟩
  let ok (f : K) (j : ℕ) := m r ((σ i).taylor j f) + ↑(j • c r i) ≤ m r f
  have hy (f) (hf : f ∈ ({x * y, y} : Set K)) (j) (hj : j ≤ d) : ok f j := by
    simpa [Word.weightedValue, ok] using p f hf (.single i j) (by simpa)
  suffices ∀ j ≤ d, ok x j from this d le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    apply (WithBot.add_le_add_iff_right ((m r).ne_bot nz)).mp
    rcases (σ i).coeff_via_denominator (m r) (c r i) x y j with e | ⟨i', j', sum, pos, b⟩
    · rw [e, ← (m r).map_mul]
      exact hy _ (by simp) j hj
    · exact b.trans (add_le_add (ih i' (by omega) (by omega))
        (hy y (by simp) j' (by omega)))

lemma eventually_hasWindowMaxima [Finite ι] (L : Set K)
    (hf : L.Finite) (hA : L ⊆ (A : Set K))
    (cutoff : ∀ i, (σ i).HasCutoff s m (fun x => c x i) L) :
    ∃ ν, EventuallyHasWindowMaxima σ m c (testFilter s σ m c) ν := by
  choose D ν hν cut using exists_window_maximum s σ m c L hf hA cutoff
  choose B cut using cut
  refine ⟨fun x W => ν W x, fun H => ?_⟩
  obtain ⟨d, hd⟩ := ((finite_windows H).image D).bddAbove
  have existsB (t) := ((finite_windows H).image (B · t)).bddAbove
  choose B' hB using existsB
  refine ⟨B', L, d, hf, hA, fun x hx p => ?_⟩
  have pass (W) (hw : W ∈ windows H) := p.mono (Set.Subset.refl _) (hd ⟨W, hw, rfl⟩)
  refine ⟨fun W hw => hν W x hx (pass W hw), fun W hw t => ?_⟩
  obtain ⟨w, fit, b, e⟩ := cut W t x hx (pass W hw)
  exact ⟨w, fit, b.trans (hB t ⟨W, hw, rfl⟩), e⟩

end

end Stabilization

open Stabilization TensorProduct

/-- Algebraic motions with individual cutoffs admit joint orbit maxima after
testing all words up to one finite degree on an enlarged set of marks. The
resulting orbit valuations agree with the initial valuations on these marks. -/
public theorem uniform_cutoff [Algebra.FiniteType k A] [IsFractionRing A K] [Finite ι]
    (s : Set X) (σ : ι → FormalMotion A) (m : X → LogValuation K Γ) (c : X → ι → Γ)
    (L : Set K) (f : L.Finite) (a : L ⊆ (A : Set K))
    (algebraic : ∀ i, (σ i).IsAlgebraic)
    (hcutoff : ∀ i, (σ i).HasCutoff s m (fun x => c x i) L) :
    ∃ M D, L ⊆ M ∧ M.Finite ∧ M ⊆ (A : Set K) ∧
      let t := {x ∈ s | RespectsMarks σ (m x) (c x) M D}
      ∃ μ, OrbitOn t σ m c μ ∧ ∀ x ∈ t, Set.EqOn (m x) (μ x) M := by
  obtain ⟨ν, hν⟩ := eventually_hasWindowMaxima s σ m c L f a hcutoff
  obtain ⟨B, M', d, f', a', cut⟩ :=
    exists_tensor_cutoff (eventuallyContracts_testFilter s σ m c) hν algebraic
  -- Return those extra marks, also asking to test them up through attaining degrees.
  let M := L ∪ M'
  have fin : M.Finite := f.union f'
  have sub : M ⊆ (A : Set K) := Set.union_subset a a'
  let b : A → ℕ := fun g => B ((1 : K) ⊗ₜ[k] g)
  obtain ⟨D, bdd⟩ :=
    ((fin.preimage (f := fun g : A => (g : K)) Subtype.val_injective.injOn).image b).bddAbove
  let t := {x ∈ s | RespectsMarks σ (m x) (c x) M (max d D)}
  have hit (x) (hx : x ∈ t) (g : A) :
      ∃ v : Word ι, v.degree ≤ b g ∧
        ∀ w : Word ι, w.weightedValue σ (m x) (c x) g ≤ v.weightedValue σ (m x) (c x) g := by
    simpa only [weightedValue_tmul] using
      cut x hx.1 (hx.2.mono Set.subset_union_right (le_max_left ..)) ((1 : K) ⊗ₜ[k] g)
  have ho : OrbitOn t σ m c (fun x => orbit σ (m x) (c x)) := by
    apply orbitOn_of_cutoff
    intro g hg
    refine ⟨b ⟨g, hg⟩, fun x hx w => ?_⟩
    obtain ⟨v, hv, h⟩ := hit x hx ⟨g, hg⟩
    exact ⟨v, hv, h w⟩
  refine ⟨M, max d D, Set.subset_union_left, fin, sub, _, ho, ?_⟩
  intro x hx g hg
  apply (ho.leOn hx (sub hg)).antisymm
  obtain ⟨v, hv, h⟩ := hit x hx ⟨g, sub hg⟩
  obtain ⟨n, att⟩ := ho.attains (sub hg)
  obtain ⟨w, -, e⟩ := att x hx
  rw [← e]
  exact (h w).trans (hx.2 g hg v (hv.trans ((bdd ⟨_, hg, rfl⟩).trans (le_max_right ..))))

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff
