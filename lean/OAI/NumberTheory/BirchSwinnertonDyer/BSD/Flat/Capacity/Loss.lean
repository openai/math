module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity.Model

/-! Width displacement estimate for a Euclidean cube. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.H

variable {P Q K L M : Type}

open Set _root_.Filter Filter Topology
open scoped RealInnerProductSpace Classical
variable {n : ℕ}

open CAT MeasureTheory

variable [Field K] [Infinite K] [MetricSpace P] [CAT0 P] {F : TF P K}
  [Fintype Q]

def w (G : TF P K) (x : Q → P) := G.width (Finset.univ.image x)

def contracted (y : Q → P) (r : ℝ) (i : Q) :=
  Finset.univ.image (fun j => mix r (y i) (y j))

variable (ht : F.Triv) (hr : F.Realizes)
include hr

omit [Infinite K] in
lemma no_gain {y : Q → P} {s : Finset P} (hs : ∀ j, y j ∈ s) (i)
    {r : ℝ} (h : r ∈ Icc 0 1) :
    F.width (s ∪ contracted y r i) ≤ F.width s := by
  let t : Finset (P ⊕ Q) := (s.image Sum.inl) ∪ (Finset.univ.image Sum.inr)
  let ad (f : Q → P) : P ⊕ Q → P := Sum.elim id f
  have he (f) : t.image (ad f) = s ∪ Finset.univ.image f := by
    simp [t,ad,Finset.image_union,Finset.image_image,Function.comp_def]
  have h0 := F.width_convex t (x := ad (fun _ => y i)) (y := ad y)
    (z := ad (fun j => mix r (y i) (y j))) h (by
      rintro (x | j)
      · exact F.between_self ..
      · exact (hr.between_iff ..).mpr (isMix_mix h ..))
  have hu (f : Q → P) (hf : ∀ j, f j ∈ s) : s ∪ Finset.univ.image f = s :=
    Finset.union_eq_left.mpr (Finset.image_subset_iff.mpr (fun j _ => hf j))
  rw [he, he, he, hu _ hs, hu (fun _ => y i) (fun _ => hs i)] at h0
  exact h0.trans_eq (by ring)

include ht

lemma marginal (y : Q → P) (s : Finset P) (hs : ∀ j, y j ∈ s) (i) (x)
    {r : ℝ} (h : r ∈ Icc 0 1) :
    F.width (insert x s) - F.width s ≤
      F.width (insert x (contracted y r i)) - F.width (contracted y r i) := by
  let c := contracted y r i
  have hsub : c ⊆ insert x c ∩ (s ∪ c) :=
    Finset.subset_inter (Finset.subset_insert ..) Finset.subset_union_right
  have hne : c.Nonempty := Finset.image_nonempty.mpr ⟨i,Finset.mem_univ _⟩
  have hmono : insert x s ⊆ insert x c ∪ (s ∪ c) := by
    simp only [Finset.insert_subset_iff, Finset.mem_union, Finset.mem_insert]
    exact ⟨.inl (.inl trivial), Finset.subset_union_left.trans Finset.subset_union_right⟩
  change _ ≤ F.width (insert x c) - _
  have he : F.width (s ∪ c) ≤ F.width s := no_gain hr hs i h
  linarith only [F.width_submod (TF.large_of_triv ht) _ _ (hne.mono hsub),
    F.width_mono hsub, F.width_mono hmono, he]

def step (G : TF P K) (x y : Q → P) (r : ℝ) (i) :=
  G.width (insert (x i) (contracted y r i)) - G.width (contracted y r i)

lemma steps (x y : Q → P) {r : ℝ} (h : r ∈ Icc 0 1) :
    w F x - w F y ≤ ∑ i, step F x y r i := by
  let add (s : Finset Q) := s.image x ∪ Finset.univ.image y
  have hsum (s : Finset Q) :
      F.width (add s) - w F y ≤ ∑ i ∈ s, step F x y r i := by
    induction s using Finset.induction with
    | empty => simp [add,w]
    | @insert i s hi ih =>
      have hm : F.width (insert (x i) (add s)) - F.width (add s) ≤ step F x y r i :=
        marginal ht hr y (add s) (fun j => Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i _ h
      rw [Finset.sum_insert hi, show add (insert i s) = insert (x i) (add s) by simp [add]]
      linarith only [ih,hm]
  exact (sub_le_sub_right (F.width_mono Finset.subset_union_left) _).trans (hsum _)

def before (x y : Q → P) (k : Scale) (i : Q) := mix ((k.1-1)*k.2) (x i) (y i)
def after (x y : Q → P) (k : Scale) (i : Q) := mix (k.1*k.2) (x i) (y i)

def cost (G : TF P K) (x y : Q → P) (R : ℝ) (i) (k : Scale) :=
  step G (before x y k) (after x y k) (R*k.2) i / k.2

lemma loss_rate (x y : Q → P) {R : ℝ} (hR : 0 ≤ R) (c : Q → ℝ)
    (hc : ∀ i, Tendsto (cost F x y R i) zoom (𝓝 (c i))) :
    w F x - w F y ≤ ∑ i, c i := by
  have ht0 : Tendsto (fun k : Scale => (k.1-1)*k.2) zoom (𝓝 0) := by
    refine zoom_tendsto (Eventually.of_forall fun t => ?_)
    simpa using (Motion.tend_zero.const_mul (t-1))
  have hw : Tendsto (fun k => w F (before x y k)) zoom (𝓝 (w F x)) := by
    simp_rw [w, ← TF.pull_width]
    refine ((TF.continuous_width _).tendsto _).comp
      ((hr.continuous_pull.tendsto x).comp (tendsto_pi_nhds.mpr fun i => ?_))
    simpa [before] using ht0.catMix (tendsto_const_nhds (x := x i)) (tendsto_const_nhds (x := y i))
  have hlow := (hw.sub_const (w F y)).div (ht0.const_sub 1) (by simp)
  rw [sub_zero, div_one] at hlow
  refine le_of_tendsto_of_tendsto hlow (tendsto_finsetSum _ (fun i _ => hc i)) ?_
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop 1] with t ht'
  filter_upwards [Motion.small_pos, Motion.small_time hR,
    Motion.small_time (zero_le_one.trans ht')] with h hh hRh ht1
  have hd : h ≤ 1-(t-1)*h := by linarith only [ht1.2]
  have hd' := hh.trans_le hd
  have hb : (t-1)*h ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr ht') hh.le, by linarith only [hd']⟩
  let r := h / (1-(t-1)*h)
  have hrr : r ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hh.le hd'.le,(div_le_one hd').mpr hd⟩
  let p := before x y (t,h)
  let q := after x y (t,h)
  have hm (i) : mix r (p i) (y i) = q i := by
    have he := mix_mix hb (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
      hrr (x i) (y i)
    rw [mix_one, show (1-r)*((t-1)*h)+r*1=t*h by
      have hdiv : r * (1-(t-1)*h) = h := div_mul_cancel₀ _ hd'.ne'
      linear_combination hdiv] at he
    exact he
  have hw' : w F q ≤ (1-r)*w F p + r*w F y := F.width_convex Finset.univ hrr
    (fun i => (hr.between_iff ..).mpr (hm i ▸ isMix_mix hrr ..))
  change (w F p - w F y) / (1-(t-1)*h) ≤ ∑ i, step F p q (R*h) i / h
  rw [← Finset.sum_div, le_div_iff₀ hh]
  refine le_trans ?_ (steps ht hr p q hRh)
  unfold r at hw'
  linear_combination hw'

lemma loss_regular (hn : 0 < n) (x y : Corner n → P) (m : Corner n → Motion P n)
    (hx : ∀ i j, (m i).f (vertex j - vertex i) = x j)
    (hy : ∀ i, (m i).y = y i) :
    Fintype.card (Corner n) * (w F x - w F y) ≤
      2 * Real.sqrt (n+1) * ∑ i, dist (x i) (y i) := by
  have hx0 (i) : (m i).f 0 = x i := by simpa using hx i i
  have hg (R : ℝ) (hR : 0 ≤ R) : w F x - w F y ≤ ∑ i, gain i (-(m i).v) R := by
    apply loss_rate ht hr x y hR
    intro i
    refine (m i).near_increment ht hr i R
      (fun k j => mix (R*k.2) (after x y k i) (after x y k j))
      (fun k => before x y k i) (fun j => ?_) ?_
    · simpa [hx0,hx,hy,after] using (m i).near_chord (vertex j - vertex i) (y j) hR
    · simpa [hx0,hy,before] using (m i).near_before
  choose f hf hb using fun i => gain_limit hn i (-(m i).v)
  choose b hb hb' using hb
  rw [Finset.mul_sum]
  refine le_trans (ge_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ => hb i)) ?_)
    (Finset.sum_le_sum (fun i _ => ?_))
  · filter_upwards [eventually_ge_atTop 0] with R hR
    refine (mul_le_mul_of_nonneg_left (hg R hR) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hf i R
  · simpa [Motion.vnorm,hx0,hy] using hb' i

/-- Width displacement inequality for the cube. -/
theorem loss (hn : 0 < n) {u : E n → P} (hu : Isometry u) (y : Corner n → P) :
    Fintype.card (Corner n) * (2 * Real.sqrt n - w F y) ≤
      2 * Real.sqrt (n+1) * ∑ i, dist (u (vertex i)) (y i) := by
  have hw (z : E n) : w F (fun i => u (z + vertex i)) = 2 * Real.sqrt n := by
    have hu' : (F.pull u).Realizes := by
      intro a b; rw [F.pull_dist, hr _ _, hu.dist_eq]
    rw [← width_cube hn z, ← (F.pull u).width_eq hu'
      (TF.large_of_triv ((F.pull_triv _).mpr ht)), TF.pull_width, Finset.image_image]
    rfl
  let prop (z : E n) := Fintype.card (Corner n) * (2 * Real.sqrt n - w F y) ≤
    2 * Real.sqrt (n+1) * ∑ i, dist (u (z + vertex i)) (y i)
  have hp : IsClosed {z | prop z} := by
    have := hu.continuous
    exact isClosed_le continuous_const (by fun_prop)
  have hm : ∀ᵐ z : E n, prop z := by
    filter_upwards [ae_all_iff.mpr fun i => Motion.ae_motion
      (hu.comp (isometry_add_right (vertex i))) (y i)] with z hz
    choose m hx hy using hz
    unfold prop
    rw [← hw z]
    apply loss_regular ht hr hn _ _ m _ hy
    intro i j
    simp [hx,add_assoc]
  have h0 := Measure.dense_of_ae hm 0
  rw [hp.closure_eq] at h0
  simpa [prop] using (show prop 0 from h0)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity
