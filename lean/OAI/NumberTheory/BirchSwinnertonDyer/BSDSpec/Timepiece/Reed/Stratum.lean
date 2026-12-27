module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Passing down from tall windows

Take intersections at greater durations and their images by shortening.
We use the same bookkeeping technique to construct the cropped systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory Limits BSD SharedCat FM
open BSD.Common.Hodge
open scoped Classical

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C] [Length.Complete C]
  {p : Nat.Primes} {M : Type} {L : Levels} {W : Windows p (len : C → ℝ) L}
  {S : Stack (Cp p) M W} {τ : Tuning} {i j : L.Index}

/-! ## Passing down -/

namespace Stratum

/-- At fixed level: universal passage to shorter windows. -/
def down (X : ∀ i, Subobject (W.V i)) (i : L.Index) :=
  ⨅ j, ⨅ (h : i ≤ j), ⨅ (_ : i.m = j.m), (X j).push (W.lower h)

variable {X : ∀ i, Subobject (W.V i)}

def Coherent (X : ∀ i, Subobject (W.V i)) :=
  ∀ ⦃i j⦄ (h : i ≤ j), (X j).push (W.lower h) ≤ X i

def Settled (X : ∀ i, Subobject (W.V i)) (i : L.Index) :=
  ∀ ⦃j⦄ (h : i ≤ j), i.m = j.m → (X j).push (W.lower h) = X i

lemma down_le (h : i ≤ j) (same : i.m = j.m) :
    down X i ≤ (X j).push (W.lower h) :=
  iInf_le_of_le j (iInf_le_of_le h (iInf_le _ same))

lemma Coherent.down_lower (hx : Coherent X) : Coherent (down X) := by
  intro i j h
  refine le_iInf fun k => le_iInf fun e => le_iInf fun s => ?_
  let l := j.atDepth (max k.D j.D)
  have kl : k ≤ l := ⟨s.symm.trans_le h.1, le_max_left ..⟩
  have jl : j ≤ l := ⟨le_rfl, le_max_right ..⟩
  refine (Subobject.push_mono _ (down_le jl rfl)).trans ?_
  rw [← Subobject.push_comp, W.lower_lower, ← W.lower_lower kl e, Subobject.push_comp]
  exact Subobject.push_mono _ (hx kl)

lemma Coherent.down_eq (hx : Coherent X) (h : i ≤ j) (same : i.m = j.m)
    (high : Settled X j) :
    down X i = (X j).push (W.lower h) := by
  refine (down_le h same).antisymm (le_iInf fun k => le_iInf fun e => le_iInf fun s => ?_)
  let l := j.atDepth (max k.D j.D)
  have kl : k ≤ l := ⟨s.symm.trans_le h.1, le_max_left ..⟩
  have jl : j ≤ l := ⟨le_rfl, le_max_right ..⟩
  rw [← high jl rfl, ← Subobject.push_comp, W.lower_lower, ← W.lower_lower kl e,
    Subobject.push_comp]
  exact Subobject.push_mono _ (hx kl)

lemma Coherent.down_same (hx : Coherent X) (high : Settled X i) :
    down X i = X i := by
  rw [hx.down_eq le_rfl rfl high, W.lower_id, Subobject.push_id]

lemma Coherent.down_onto (hx : Coherent X) (h : i ≤ j) (same : i.m = j.m)
    (cofinal : ∃ k, j ≤ k ∧ j.m = k.m ∧ Settled X k) :
    (down X j).push (W.lower h) = down X i := by
  obtain ⟨k, hk, sk, high⟩ := cofinal
  rw [hx.down_eq hk sk high, hx.down_eq (h.trans hk) (same.trans sk) high,
    ← Subobject.push_comp, W.lower_lower]

end Stratum
open Stratum


/-! ## Intersections -/

namespace Stratum

def High (i : L.Index) (F : Finset (Test (Cp p) M)) :=
  ∀ T ∈ F, T.cost ≤ i.dur

lemma high_exists (i : L.Index) (F : Finset (Test (Cp p) M)) :
    ∃ j, i ≤ j ∧ i.m = j.m ∧ High j F := by
  obtain ⟨d, _, hd⟩ := Lens.exists_cap F Test.cost
  refine ⟨i.atDepth (max i.D d), ⟨le_rfl, le_max_left ..⟩, rfl,
    fun T h => (hd T h).trans ((le_max_right i.D d).trans (le_max_left ..))⟩

@[simp] lemma high_empty :
    High i (∅ : Finset (Test (Cp p) M)) := by simp [High]

variable {F G : Finset (Test (Cp p) M)} {T : Test (Cp p) M}

@[simp] lemma high_insert : High i (insert T F) ↔ T.cost ≤ i.dur ∧ High i F := by
  simp [High]

@[simp] lemma high_singleton : High i {T} ↔ T.cost ≤ i.dur := by simp [High]

lemma High.subset (h : High i G) (s : F ⊆ G) : High i F :=
  fun T t => h T (s t)

lemma High.up (hh : High i F) (h : i ≤ j) : High j F :=
  fun T t => (hh T t).trans (Levels.Index.dur_monotone h)

end Stratum

variable {F G : Finset (Test (Cp p) M)} {T : Test (Cp p) M}

omit [Length.Complete C] in
lemma IsCut.pull_eq (hk : IsCut S T) (h : i ≤ j) (same : i.m = j.m)
    (high : T.cost ≤ i.dur) :
    (S.cut i T).pull (W.lower h) = S.cut j T := by
  have eq : (S.cut j T).push (W.lower h) = S.cut i T := hk.onto h same
  rw [← eq]
  apply Subobject.pull_push_of_le
  rw [← W.tail_eq_kernel h same]
  exact (W.tail_anti j high).trans (hk.through j)

omit [Length.Complete C] in
lemma pull_strict (hk : ∀ T, IsCut S T) (h : i ≤ j) (same : i.m = j.m)
    (high : High i F) :
    (S.strict i F).pull (W.lower h) = S.strict j F := by
  unfold Stack.strict
  induction F using Finset.induction_on with
  | empty => simp
  | @insert U F _ ih =>
    obtain ⟨hu, hf⟩ := high_insert.mp high
    rw [Finset.inf_insert, Finset.inf_insert, Subobject.pull_inf, ih hf, (hk U).pull_eq h same hu]

omit [Length.Complete C] in
lemma Stack.strict_anti (S : Stack (Cp p) M W) (i) : Antitone (S.strict i) :=
  fun _ _ h => Finset.inf_mono h


lemma Stack.raw_anti (S : Stack (Cp p) M W) (i) : Antitone (S.raw i) :=
  fun _ _ h => iInf_mono fun j => iInf_mono fun e => iInf_mono fun _ =>
    Subobject.push_mono (W.lower e) (S.strict_anti j h)

namespace Tuned
variable (hk : Tuned τ S)
include hk

omit [Length.Complete C] in
private lemma strict_coherent (F) : Coherent (fun i => S.strict i F) :=
  fun _ _ h => Finset.le_inf fun T t =>
    (Subobject.push_mono _ (Finset.inf_le t)).trans ((hk.cut T).lower h)

omit [Length.Complete C] in
private lemma strict_settled (high : High i F) :
    Settled (fun j => S.strict j F) i := by
  intro j h same
  have := W.epi h
  dsimp only
  rw [← pull_strict hk.cut h same high, Subobject.push_pull_of_epi]

lemma raw_eq (F) {i j} (h : i ≤ j) (same : i.m = j.m) (high : High j F) :
    S.raw i F = (S.strict j F).push (W.lower h) :=
  (hk.strict_coherent F).down_eq h same (hk.strict_settled high)

lemma raw_strict (high : High i F) : S.raw i F = S.strict i F :=
  (hk.strict_coherent F).down_same (hk.strict_settled high)

lemma raw_empty (i) : S.raw i ∅ = ⊤ := by
  rw [hk.raw_strict high_empty, Stack.strict, Finset.inf_empty]

lemma raw_single (i T) : S.raw i {T} = S.cut i T := by
  obtain ⟨j, h, s, hi⟩ := high_exists i {T}
  rw [hk.raw_eq _ h s hi, Stack.strict, Finset.inf_singleton]
  exact (hk.cut T).onto h s

lemma raw_short (h : j ≤ i) (same : j.m = i.m) (F) :
    (S.raw i F).push (W.lower h) = S.raw j F := by
  obtain ⟨k, e, s, hi⟩ := high_exists i F
  exact (hk.strict_coherent F).down_onto h same ⟨k, e, s, hk.strict_settled hi⟩

lemma raw_lower (h : j ≤ i) (F) :
    (S.raw i F).push (W.lower h) ≤ S.raw j F :=
  (hk.strict_coherent F).down_lower h

lemma raw_union (high : High i G) (F) :
    S.raw i (F ∪ G) = S.raw i F ⊓ S.strict i G := by
  obtain ⟨j, h, s, hi⟩ := high_exists i (F ∪ G)
  rw [hk.raw_eq _ h s hi, hk.raw_eq F h s (hi.subset Finset.subset_union_left),
    ← Subobject.push_inf_pull, pull_strict hk.cut h s high]
  simp only [Stack.strict, Finset.inf_union]

lemma raw_insert (i) (T) (high : T.cost ≤ i.dur) (F) :
    S.raw i (insert T F) = S.cut i T ⊓ S.raw i F := by
  simpa [inf_comm, Stack.strict] using hk.raw_union (high_singleton.mpr high) F

omit [Length.Complete C] in
lemma strict_size (high : High i F) :
    size (S.strict i F) = len (W.V i) - W.weight * i.m * bill τ S.width F := by
  rw [← hk.lengths i F high, colen, sub_sub_cancel]; rfl

lemma size_raw (i F) :
    size (S.raw i F) = W.weight * i.m *
      (bill τ S.width (insert (.tail i.dur) F) - bill τ S.width F) := by
  obtain ⟨j, h, s, hi⟩ := high_exists i F
  have ins : S.strict j (insert (.tail i.dur) F) = S.strict j F ⊓ W.tail j i.dur := by
    rw [Stack.strict, Finset.inf_insert, hk.tail, Stack.strict, inf_comm]
  have ht := (high_insert (T := Test.tail i.dur)).mpr ⟨Levels.Index.dur_monotone h, hi⟩
  rw [hk.raw_eq _ h s hi, size_push_eq_dirDist, dirDist, ← W.tail_eq_kernel h s, ← ins,
    hk.strict_size hi, hk.strict_size ht, s]
  ring

lemma raw_same (e : F ⊆ G) (h : bill τ S.width G ≤ bill τ S.width F) (i) :
    S.raw i G = S.raw i F := by
  obtain ⟨j, u, s, hi⟩ := high_exists i G
  rw [hk.raw_eq _ u s hi, hk.raw_eq _ u s (hi.subset e)]
  congr 1
  apply eq_of_le_of_size_le (S.strict_anti j e)
  have := W.weight_pos
  rw [hk.strict_size hi, hk.strict_size (hi.subset e)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (by positivity)) _

lemma raw_le (h : bill τ S.width (F ∪ G) ≤ bill τ S.width F) (i) :
    S.raw i F ≤ S.raw i G := by
  rw [← hk.raw_same Finset.subset_union_left h]
  exact S.raw_anti _ Finset.subset_union_right

lemma cut_le {T U} (h : bill τ S.width {T, U} ≤ bill τ S.width {T}) (i) :
    S.cut i T ≤ S.cut i U := by
  rw [← hk.raw_single, ← hk.raw_single]
  exact hk.raw_le (by simpa) i

lemma cut_cost {T U : Test (Cp p) M} (hb : T.balls = U.balls)
    (hc : U.cost ≤ T.cost) (i) :
    S.cut i T ≤ S.cut i U := by
  obtain ⟨I, _, a, ha, cov⟩ := cover_exists {T, U}
  apply hk.cut_le
  refine bill_contra _ _ a ha (by simpa using cov T (by simp)) cov (Eventually.of_forall ?_)
  intro k x hx
  obtain ⟨hx, h⟩ := mem_page.mp hx
  refine mem_page.mpr ⟨hx, fun V hv => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact h _ (by simp)
  · rw [← hb]
    exact testLat_anti (mul_le_mul_of_nonneg_left hc (by positivity)) (h _ (by simp))

end Tuned

open Stack

/-! ## Billing after a steep

A use of the lens inequality on rates of the polynomial model.
-/

namespace Stratum

lemma bill_tail_union (τ : Tuning) (w : M → ℝ) (high : High i G) (F) :
    bill τ w (insert (.tail i.dur) (F ∪ G)) = bill τ w (insert (.tail i.dur) F) := by
  obtain ⟨I, _, a, ha, cov⟩ := cover_exists (insert (.tail i.dur) (F ∪ G))
  have s := Finset.insert_subset_insert (.tail i.dur)
    (show F ⊆ F ∪ G from Finset.subset_union_left)
  refine le_antisymm (bill_contra _ _ a ha (fun T t => cov T (s t)) cov
    (Eventually.of_forall ?_)) (bill_mono _ _ s)
  intro k x hx
  obtain ⟨hx, h⟩ := mem_page.mp hx
  refine mem_page.mpr ⟨hx, fun T ht => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_union] at ht
  rcases ht with rfl | ht | ht
  · exact h _ (by simp)
  · exact h _ (by simp [ht])
  · apply ballLat_le_testLat
    apply ballLat_anti (mul_le_mul_of_nonneg_left (high T ht) (by positivity))
    rw [← testLat_unit]
    exact h (.tail i.dur) (by simp)

def reduced (w : M → ℝ) (μ) (s) := Function.update w μ (w μ - s)

variable {w : M → ℝ} {μ : M} {a : Center (Cp p)} {s : ℝ}

lemma reduced_self : reduced w μ s μ = w μ - s := Function.update_self ..

lemma reduced_ne {ν} (h : ν ≠ μ) : reduced w μ s ν = w ν :=
  Function.update_of_ne h _ _

lemma surcharge_le_cost (hs : 0 ≤ s) (T : Test (Cp p) M) :
    T.cost ≤ (surcharge μ a s T).cost :=
  le_add_of_nonneg_right (mul_nonneg hs (gain_nonneg ..))

lemma High.of_surcharge (hs : 0 ≤ s) (high : High i (F.image (surcharge μ a s))) :
    High i F :=
  fun T t => (surcharge_le_cost hs T).trans
    (high _ (Finset.mem_image_of_mem (surcharge μ a s) t))

lemma surcharge_eq (h : gain a (T.balls μ) = 0) : surcharge μ a s T = T := by
  simp [surcharge, h]

lemma surcharge_foreign (h : T.balls μ = .unit) : surcharge μ a s T = T :=
  surcharge_eq (by rw [h, gain_unit])

lemma surcharge_tail (d) : surcharge μ a s (.tail d) = .tail d :=
  surcharge_foreign rfl

lemma surcharge_one (b d) :
    surcharge μ a s (oneTest μ b d) = oneTest μ b (d + s * gain a b) := by
  simp [surcharge, oneTest]

lemma surcharge_steep (r t) :
    surcharge μ a s (steep μ a r t) = steep μ a r (t + s) := by
  rw [steep, surcharge_one, steep]
  let b : Ball (Cp p) := ⟨a, max r 0, le_max_right ..⟩
  rw [show gain a b = max r 0 from gain_self b, mul_add, mul_comm s]

/-- Price after a steep. Pull back with the root multiplier for the
width change. The steep then disappears (cost 0). -/
lemma bill_after (τ : Tuning) (a : Center (Cp p)) (hs : 0 ≤ s) (lt : s < w μ)
    (r : ℝ) (inc : F ⊆ G) :
    (w μ - s) / w μ * (bill τ (reduced w μ s) G - bill τ (reduced w μ s) F) ≤
      bill τ w (insert (steep μ a r s) (G.image (surcharge μ a s))) -
        bill τ w (insert (steep μ a r s) (F.image (surcharge μ a s))) := by
  have h := bill_lens τ μ a hs (w := w)
    (w' := reduced w μ s) (by rw [reduced_self]; exact sub_pos.mpr lt)
    reduced_self (fun _ => reduced_ne)
    (Finset.insert_subset_insert (steep μ a r 0) inc)
  have cheap : (steep μ a r 0).cost ≤ 0 := by simp [steep, oneTest]
  rwa [bill_insert_free _ _ G cheap, bill_insert_free _ _ F cheap, reduced_self,
    Finset.image_insert, Finset.image_insert, surcharge_steep, zero_add] at h

end Stratum

namespace Tuned
variable {μ : M} {s : ℝ}

lemma price_union (hk : Tuned τ S) (F) (high : High i G) :
    size (S.raw i F) - size (S.raw i F ⊓ S.strict i G) =
      W.weight * i.m * (bill τ S.width (F ∪ G) - bill τ S.width F) := by
  rw [← hk.raw_union high, hk.size_raw, hk.size_raw, bill_tail_union _ _ high]
  ring

/-- The cashing of the crop formula. Two lower bounds (for the test
conditions, then the tail after them). In the limit they must exhaust
the already known size of the vanishing object. -/
lemma squeeze (hk : Tuned τ S) (a : Center (Cp p)) (hs : 0 ≤ s) (lt : s < S.width μ)
    (lim : Tendsto (fun r : ℝ => S.cut i (steep μ a r s)) atTop (𝓝 (S.vanish i μ a s)))
    (sz : size (S.vanish i μ a s) = len (W.V i) * ((S.width μ - s) / S.width μ))
    (high : High i (F.image (surcharge μ a s))) :
    size (S.vanish i μ a s) -
      size (S.vanish i μ a s ⊓ S.strict i (F.image (surcharge μ a s))) =
    W.weight * i.m * (((S.width μ - s) / S.width μ) * bill τ (reduced S.width μ s) F) := by
  let G := F.image (surcharge μ a s)
  let q := (S.width μ - s) / S.width μ
  let cash := bill τ (reduced S.width μ s) F
  have fac : 0 ≤ W.weight * i.m := mul_nonneg W.weight_pos.le (Nat.cast_nonneg _)
  have t := lim.inf_nhds (tendsto_const_nhds (x := S.strict i G))
  apply le_antisymm
  · suffices W.weight * i.m * (q * (i.dur - cash)) ≤
        size (S.vanish i μ a s ⊓ S.strict i G) by
      rw [sz, W.length]
      exact (sub_le_sub_left this _).trans (by unfold cash q; exact le_of_eq (by ring))
    refine ge_of_tendsto' (continuous_size.continuousAt.tendsto.comp t) (fun r => ?_)
    dsimp only [Function.comp_apply]
    rw [← hk.raw_single, ← hk.raw_union high, hk.size_raw]
    apply mul_le_mul_of_nonneg_left _ fac
    have h := bill_after τ a hs lt r (Finset.subset_insert (.tail i.dur) F)
    rw [bill_insert_tail _ _ (high.of_surcharge hs), max_eq_left i.dur_zero_le,
      Finset.image_insert, surcharge_tail, Finset.insert_comm] at h
    rwa [Finset.singleton_union]
  · refine ge_of_tendsto' ((continuous_size.continuousAt.tendsto.comp lim).sub
      (continuous_size.continuousAt.tendsto.comp t)) (fun r => ?_)
    dsimp only [Function.comp_apply]
    rw [← hk.raw_single, hk.price_union _ high, Finset.singleton_union]
    apply mul_le_mul_of_nonneg_left _ fac
    have h := bill_after τ a hs lt r (Finset.empty_subset F)
    rwa [bill_empty, sub_zero, Finset.image_empty, Finset.insert_empty] at h

end Tuned
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
