module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H.Bundles.Election

/-- A collection of ballots giving scores (points) on any set of indices,
bounded in each coordinate. Also an error parameter that can be made
arbitrarily small. -/
structure Contest (K B : Type*) where
  pts : K → B → ℝ
  bounds (k : K) : ∃ l h, ∀ b, l ≤ pts k b ∧ pts k b ≤ h
  err : B → ℝ
  pos (b : B) : 0 < err b
  seed (η : ℝ) : 0 < η → ∃ b, err b ≤ η

namespace Contest

variable {K B : Type*} [LinearOrder K] (C : Contest K B)

/-- Vector of ultralimit scores such that improving on any coordinate
forces losing on a finite set of earlier coordinates. -/
structure Result where
  ξ : K → ℝ
  constraint (k : K) (ε : ℝ) : 0 < ε →
    ∃ (s : Finset K) (δ : ℝ), (∀ j ∈ s, j < k) ∧ 0 < δ ∧
      ∀ b, C.err b ≤ δ → (∀ j ∈ s, ξ j - δ ≤ C.pts j b) → C.pts k b < ξ k + ε
  u : Ultrafilter B
  small : Tendsto C.err u (𝓝 0)
  tendsto (k : K) : Tendsto (C.pts k) u (𝓝 (ξ k))

section Existence

private def below (k : K) (g : ∀ j : K, j < k → ℝ) : Set ℝ :=
  {x | ∀ (s : Finset K) (hs : ∀ j ∈ s, j < k) (δ : ℝ), 0 < δ →
    ∃ b, C.err b ≤ δ ∧ (∀ j (hj : j ∈ s), g j (hs j hj) - δ ≤ C.pts j b) ∧ x ≤ C.pts k b}

private theorem below_bdd (k : K) (g : ∀ j : K, j < k → ℝ) : BddAbove (C.below k g) := by
  obtain ⟨l, h, p⟩ := C.bounds k
  refine ⟨h, fun x hx ↦ ?_⟩
  obtain ⟨b, -, -, h'⟩ := hx ∅ (by simp) 1 one_pos
  exact h'.trans (p b).2

private def hit (g : K → ℝ) (s : Finset K) : Prop :=
  ∀ δ, 0 < δ → ∃ b, C.err b ≤ δ ∧ ∀ j ∈ s, g j - δ ≤ C.pts j b

omit [LinearOrder K] in
private theorem hit_empty (g : K → ℝ) : C.hit g ∅ := by
  intro δ hδ
  obtain ⟨b,h⟩ := C.seed δ hδ
  exact ⟨b,h,by simp⟩

private theorem hit_all [WellFoundedLT K] (g : K → ℝ)
    (hg : ∀ k, g k = sSup (C.below k (fun j _ ↦ g j))) (s : Finset K) :
    C.hit g s := by
  suffices ∀ k (s : Finset K), (∀ j ∈ s, j ≤ k) → C.hit g s by
    rcases s.eq_empty_or_nonempty with rfl|h
    · exact C.hit_empty g
    exact this (s.max' h) s s.le_max'
  intro k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have ne : (C.below k (fun j _ ↦ g j)).Nonempty := by
      obtain ⟨l, h, p⟩ := C.bounds k
      refine ⟨l, fun s hs δ hδ ↦ ?_⟩
      have : C.hit g s := by
        rcases s.eq_empty_or_nonempty with rfl|h
        · exact C.hit_empty g
        exact ih (s.max' h) (hs _ (s.max'_mem h)) s s.le_max'
      obtain ⟨b,h₁,h₂⟩ := this δ hδ
      exact ⟨b,h₁,h₂,(p b).1⟩
    intro s hs δ hδ
    obtain ⟨x,hx,h⟩ := exists_lt_of_lt_csSup ne ((sub_lt_self _ hδ).trans_eq (hg k))
    have r (j) (hj : j ∈ s.erase k) : j < k :=
      lt_of_le_of_ne (hs j (Finset.mem_of_mem_erase hj)) (Finset.mem_erase.mp hj).1
    obtain ⟨b,h₁,h₂,h₃⟩ := hx _ r δ hδ
    refine ⟨b,h₁,fun j hj ↦ ?_⟩
    rcases eq_or_ne j k with rfl|hjk
    · exact h.le.trans h₃
    exact h₂ j (Finset.mem_erase.mpr ⟨hjk,hj⟩)

omit [LinearOrder K] in
private theorem via_ultra (g : K → ℝ) (h : ∀ s, C.hit g s) :
    ∃ u : Ultrafilter B, ∀ (s : Finset K) (δ : ℝ), 0 < δ →
      ∀ᶠ b in u, C.err b ≤ δ ∧ ∀ j ∈ s, g j - δ ≤ C.pts j b := by
  classical
  let I := Finset K × (Set.Ioi (0 : ℝ))ᵒᵈ
  let δ (i : I) : ℝ := (OrderDual.ofDual i.2).val
  choose m hm using fun i : I ↦ h i.1 (δ i) (OrderDual.ofDual i.2).property
  refine ⟨(Ultrafilter.of atTop).map m, fun s d hd ↦ ?_⟩
  rw [Ultrafilter.coe_map, eventually_map]
  apply Ultrafilter.of_le
  refine eventually_atTop.mpr ⟨(s,OrderDual.toDual ⟨d,hd⟩), fun i hi ↦ ?_⟩
  have hs : s ⊆ i.1 := hi.1
  have hd' : δ i ≤ d := hi.2
  exact ⟨(hm i).1.trans hd',fun j hj ↦ (sub_le_sub_left hd' _).trans ((hm i).2 j (hs hj))⟩

/-- Simultaneous lexicographic maximization. -/
theorem exists_result [WellFoundedLT K] : Nonempty C.Result := by
  let step := fun k g ↦ sSup (C.below k g)
  let g : K → ℝ := wellFounded_lt.fix step
  have eq (k) : g k = sSup (C.below k (fun j _ ↦ g j)) :=
    wellFounded_lt.fix_eq step k
  obtain ⟨u, hu⟩ := C.via_ultra g (C.hit_all g eq)
  have hc (k : K) (ε : ℝ) (he : 0 < ε) :
      ∃ (s : Finset K) (δ : ℝ), (∀ j ∈ s, j < k) ∧ 0 < δ ∧
        ∀ b, C.err b ≤ δ → (∀ j ∈ s, g j - δ ≤ C.pts j b) → C.pts k b < g k + ε := by
    by_contra! h
    have : g k + ε ∈ C.below k (fun j _ ↦ g j) :=
      fun s hs δ hd ↦ h s δ hs hd
    have h' := le_csSup (C.below_bdd ..) this
    rw [← eq] at h'
    linarith only [he,h']
  refine ⟨⟨g,hc,u,?_,?_⟩⟩
  · apply tendsto_order.mpr
    constructor
    · exact fun x hx ↦ Eventually.of_forall fun b ↦ hx.trans (C.pos b)
    · intro x hx
      obtain ⟨d,hd,hd'⟩ := exists_between hx
      exact (hu ∅ d hd).mono fun _ hb ↦ hb.1.trans_lt hd'
  · intro k
    apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨d,hd,hd'⟩ := exists_between (sub_pos.mpr hx)
      exact (hu {k} d hd).mono fun _ hb ↦
        (show x < g k - d by linarith only [hd']).trans_le (hb.2 k (by simp))
    · intro x hx
      obtain ⟨s,d,-,hd,h⟩ := hc k (x-g k) (sub_pos.mpr hx)
      rw [add_sub_cancel] at h
      exact (hu s d hd).mono fun b hb ↦ h b hb.1 hb.2

end Existence

namespace Result

variable {C} (r : C.Result)

/-- Any other limit attaining the earlier scores can do no
better at a given coordinate. Lower-bound form. -/
theorem le {I : Type*} {u : Filter I} [u.NeBot] (k : K) (b : I → B)
    (small : Tendsto (fun i ↦ C.err (b i)) u (𝓝 0))
    (hit : ∀ j < k, Tendsto (fun i ↦ C.pts j (b i)) u (𝓝 (r.ξ j)))
    {f : I → ℝ} {a : ℝ} (hf : Tendsto f u (𝓝 a)) (h : ∀ᶠ i in u, f i ≤ C.pts k (b i)) :
    a ≤ r.ξ k := by
  by_contra! h'
  obtain ⟨ε,he,he'⟩ := exists_between (sub_pos.mpr h')
  obtain ⟨s,d,hs,hd,hc⟩ := r.constraint k ε he
  have s₁ := small.eventually (ge_mem_nhds hd)
  have s₂ : ∀ᶠ i in u, ∀ j ∈ s, r.ξ j - d ≤ C.pts j (b i) :=
    (eventually_all_finset s).mpr fun j hj ↦
      (hit j (hs j hj)).eventually (le_mem_nhds (sub_lt_self _ hd))
  have ha : a ≤ r.ξ k + ε := by
    apply le_of_tendsto hf
    filter_upwards [h,s₁,s₂] with i hi₀ hi₁ hi₂
    exact hi₀.trans (hc _ hi₁ hi₂).le
  linarith only [he',ha]

/-- Linear penalty bound for overshooting a score, charging losses on
finitely many earlier coordinates and trial error. -/
theorem penalty (k : K) (ε : ℝ) (he : 0 < ε) :
    ∃ (s : Finset K) (M : ℝ), (∀ j ∈ s, j < k) ∧ ∀ b,
      max (C.pts k b - r.ξ k) 0 ≤ ε + M * (C.err b + ∑ j ∈ s, |C.pts j b - r.ξ j|) := by
  obtain ⟨s,d,hs,hd,h⟩ := r.constraint k ε he
  obtain ⟨l,H,hH⟩ := C.bounds k
  let M := |H - r.ξ k| / d
  have hm : 0 ≤ M := div_nonneg (abs_nonneg _) hd.le
  refine ⟨s,M,hs,fun b ↦ ?_⟩
  let S := ∑ j ∈ s, |C.pts j b - r.ξ j|
  let T := C.err b + S
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have h₁ : C.err b ≤ T := le_add_of_nonneg_right hS
  have h₂ : S ≤ T := le_add_of_nonneg_left (C.pos b).le
  have h₃ := mul_nonneg hm (hS.trans h₂)
  change _ ≤ ε + M*T
  refine max_le ?_ (add_nonneg he.le h₃)
  rcases le_total d T with hdT|hTd
  · have h₄ : M*d = |H - r.ξ k| := div_mul_cancel₀ _ hd.ne'
    have h₅ : C.pts k b ≤ H := (hH b).2
    linarith only [h₅,he,le_abs_self (H - r.ξ k),h₄,mul_le_mul_of_nonneg_left hdT hm]
  · have hz : ∀ j ∈ s, r.ξ j - d ≤ C.pts j b := by
      intro j hj
      have : |C.pts j b - r.ξ j| ≤ S :=
        Finset.single_le_sum (fun i _ ↦ abs_nonneg (C.pts i b - r.ξ i)) hj
      linarith only [(abs_le.mp (this.trans (h₂.trans hTd))).1]
    linarith only [h b (h₁.trans hTd) hz,h₃]

end Result
end Contest

/-- Moving finite probability spaces, possibly scaled by the same
nonnegative factor throughout. -/
structure Mixture {I : Type*} (u : Filter I) (J : I → Type*) [∀ i, Fintype (J i)] where
  m : ℝ
  w : ∀ i, J i → ℝ
  nn (i) (j) : 0 ≤ w i j
  total (i) : ∑ j, w i j = m

namespace Mixture

variable {I : Type*} {u : Filter I} {J : I → Type*} [∀ i, Fintype (J i)] (p : Mixture u J)

section

variable (f g : ∀ i, J i → ℝ)

def mean (i : I) := ∑ j, p.w i j * f i j

/-- A nonnegative error is small in mean. -/
def Small : Prop := (∀ i j, 0 ≤ f i j) ∧ Tendsto (p.mean f) u (𝓝 0)

/-- L¹ convergence to a constant. -/
def Hits (a : ℝ) : Prop := p.Small (fun i j ↦ |f i j - a|)

theorem mono (i) (h : ∀ j, f i j ≤ g i j) : p.mean f i ≤ p.mean g i :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h j) (p.nn i j)

theorem simple (c : I → ℝ) (i) : p.mean (fun i _ ↦ c i) i = p.m * c i := by
  rw [mean, ← Finset.sum_mul, p.total]

theorem add (i) :
    p.mean (fun i j ↦ f i j + g i j) i = p.mean f i + p.mean g i := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem sub (i) :
    p.mean (fun i j ↦ f i j - g i j) i = p.mean f i - p.mean g i := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem scale (c : ℝ) (i) :
    p.mean (fun i j ↦ c * f i j) i = c * p.mean f i := by
  simp only [mean, Finset.mul_sum, mul_left_comm _ c]

theorem sum {L : Type*} (s : Finset L) (g : L → ∀ i, J i → ℝ) (i) :
    p.mean (fun i j ↦ ∑ l ∈ s, g l i j) i = ∑ l ∈ s, p.mean (g l) i := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

variable {p f g}

theorem Small.add (hf : p.Small f) (hg : p.Small g) :
    p.Small (fun i j ↦ f i j + g i j) := by
  refine ⟨fun i j ↦ add_nonneg (hf.1 i j) (hg.1 i j), ?_⟩
  rw [show p.mean (fun i j ↦ f i j + g i j) = _ from funext (p.add f g)]
  simpa only [add_zero] using hf.2.add hg.2

theorem small_sum {L : Type*} (s : Finset L) (g : L → ∀ i, J i → ℝ)
    (hg : ∀ l ∈ s, p.Small (g l)) : p.Small (fun i j ↦ ∑ l ∈ s, g l i j) := by
  refine ⟨fun i j ↦ Finset.sum_nonneg (fun l h ↦ (hg l h).1 i j), ?_⟩
  rw [show p.mean _ = _ from funext (p.sum s g)]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum s (fun l h ↦ (hg l h).2)

theorem small_of_approx (hf : ∀ i j, 0 ≤ f i j)
    (approx : ∀ ε > (0 : ℝ), ∃ (g : ∀ i, J i → ℝ) (c : ℝ),
      p.Small g ∧ ∀ᶠ i in u, ∀ j, f i j ≤ ε + c * g i j) : p.Small f := by
  refine ⟨hf,tendsto_order.mpr ⟨?_,?_⟩⟩
  · exact fun x hx ↦ Eventually.of_forall fun i ↦ hx.trans_le
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (p.nn i j) (hf i j))
  intro x hx
  let ε := x / (|p.m| + 1)
  have pos : 0 < |p.m| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have he : 0 < ε := div_pos hx pos
  have e : p.m * ε < x := by
    calc
      _ < (|p.m| + 1) * ε :=
        mul_lt_mul_of_pos_right (by linarith only [le_abs_self p.m]) he
      _ = x := mul_div_cancel₀ _ pos.ne'
  obtain ⟨g,c,hg,h⟩ := approx ε he
  have l : Tendsto (fun i ↦ p.m * ε + c * p.mean g i) u (𝓝 (p.m * ε)) := by
    simpa only [mul_zero, add_zero] using (hg.2.const_mul c).const_add (p.m * ε)
  filter_upwards [h,l.eventually (gt_mem_nhds e)] with i hi hi'
  apply lt_of_le_of_lt _ hi'
  change p.mean f i ≤ _
  rw [← p.simple (fun _ ↦ ε) i, ← p.scale, ← p.add]
  exact p.mono _ _ i hi

theorem Small.smaller (hg : p.Small g) (hf : ∀ i j, 0 ≤ f i j) (le : ∀ i j, f i j ≤ g i j) :
    p.Small f :=
  small_of_approx hf (fun _ he ↦ ⟨g,1,hg,Eventually.of_forall fun i j ↦ by
    rw [one_mul]
    exact (le i j).trans (le_add_of_nonneg_left he.le)⟩)

/-- Concentration from one-sided L¹ bound and mean lower bound.
Also upgrades the lower bound to equality. -/
theorem concentrate {a b : ℝ} [u.NeBot]
    (up : p.Small (fun i j ↦ max (f i j - a) 0))
    {h : I → ℝ} (th : Tendsto h u (𝓝 b)) (ge : p.m * a ≤ b)
    (lo : ∀ᶠ i in u, h i ≤ p.mean f i) : p.m * a = b ∧ p.Hits f a := by
  let gap := p.mean (fun i j ↦ |f i j - a|)
  let bound (i) := (2 * p.mean (fun i j ↦ max (f i j - a) 0) i + p.m * a) - h i
  have nn (i) : 0 ≤ gap i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (p.nn i j) (abs_nonneg _)
  have le : gap ≤ᶠ[u] bound := by
    filter_upwards [lo] with i hi
    unfold bound gap
    refine le_trans ?_ (sub_le_sub_left hi _)
    rw [← p.simple (fun _ ↦ a) i, ← p.scale, ← p.add, ← p.sub]
    refine p.mono _ _ i (fun j ↦ abs_le.mpr ⟨?_,?_⟩)
    · linarith only [le_max_right (f i j - a) 0]
    · linarith only [le_max_left (f i j - a) 0]
  have t : Tendsto bound u (𝓝 (p.m * a - b)) := by
    simpa only [mul_zero, zero_add] using
      ((up.2.const_mul 2).add_const (p.m * a)).sub th
  have e : p.m * a = b :=
    ge.antisymm (sub_nonneg.mp <| ge_of_tendsto t
      (by filter_upwards [le] with i hi using (nn i).trans hi))
  rw [e, sub_self] at t
  exact ⟨e, fun _ _ ↦ abs_nonneg _,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall nn) le⟩

theorem small_simple (p : Mixture u J) {g : I → ℝ}
    (nn : ∀ i, 0 ≤ g i) (t : Tendsto g u (𝓝 0)) :
    p.Small (fun i _ ↦ g i) := by
  refine ⟨fun i _ ↦ nn i, ?_⟩
  rw [show p.mean _ = _ from funext (p.simple g)]
  simpa only [mul_zero] using t.const_mul p.m

theorem Hits.moving {a : ℝ} (hf : p.Hits f a) {h : I → ℝ} (t : Tendsto h u (𝓝 a)) :
    p.Small (fun i j ↦ |f i j - h i|) := by
  have hh : p.Small (fun i _ ↦ |a - h i|) :=
    p.small_simple (fun i ↦ abs_nonneg _) (by
      simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := a)).sub t).abs)
  exact (Small.add hf hh).smaller (fun _ _ ↦ abs_nonneg _)
    (fun i j ↦ abs_sub_le (f i j) a (h i))

end

/-- Smallness of a loss at moving arguments in a compact set,
from equicontinuity and pointwise smallness. -/
theorem small_moving {L : Type*} [PseudoMetricSpace L] {f : L → ∀ i, J i → ℝ}
    (hf : ∀ x, p.Small (f x))
    (uc : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x y, dist x y < δ →
      ∀ i j, f x i j ≤ ε + f y i j)
    {K : Set L} (cp : IsCompact K) {z : ∀ i, J i → L}
    (hz : ∀ᶠ i in u, ∀ j, z i j ∈ K) :
    p.Small (fun i j ↦ f (z i j) i j) := by
  apply small_of_approx (fun i j ↦ (hf _).1 i j)
  intro ε he
  obtain ⟨δ,hd,h⟩ := uc ε he
  obtain ⟨s,-,hs,cover⟩ := Metric.finite_approx_of_totallyBounded cp.totallyBounded δ hd
  refine ⟨_,1,small_sum hs.toFinset f (fun x _ ↦ hf x), ?_⟩
  filter_upwards [hz] with i hi
  intro j
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (cover (hi j))
  obtain ⟨xm,hdx⟩ := Set.mem_iUnion.mp hx
  rw [one_mul]
  exact (h (z i j) x hdx i j).trans (add_le_add le_rfl
    (Finset.single_le_sum (f := fun y ↦ f y i j) (fun y _ ↦ (hf y).1 i j)
      (hs.mem_toFinset.mpr xm)))

/-- For random ballots which concentrate on earlier scores,
overshoot tends to zero in mean. -/
theorem overshoot {K B : Type*} [LinearOrder K] {C : Contest K B}
    (r : C.Result) (k : K) (b : ∀ i, J i → B)
    (err : p.Small (fun i j ↦ C.err (b i j)))
    (hits : ∀ l < k, p.Hits (fun i j ↦ C.pts l (b i j)) (r.ξ l)) :
    p.Small (fun i j ↦ max (C.pts k (b i j) - r.ξ k) 0) := by
  apply small_of_approx (fun _ _ ↦ le_max_right _ _)
  intro ε he
  obtain ⟨s,M,hs,hM⟩ := r.penalty k ε he
  exact ⟨_,M,err.add (small_sum s (fun l i j ↦ |C.pts l (b i j) - r.ξ l|)
    (fun l hl ↦ hits l (hs l hl))), Eventually.of_forall fun _ _ ↦ hM _⟩

end Mixture
end BSD.H.Bundles.Election

end OAI.NumberTheory.BirchSwinnertonDyer
