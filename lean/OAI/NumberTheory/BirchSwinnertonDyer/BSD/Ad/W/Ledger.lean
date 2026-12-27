module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Ring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.DiskBase
public import OAI.NumberTheory.BirchSwinnertonDyer.Bus

/-!
# Short-step calculus

Telescope frozen inequalities without differentiating or taking normals.
We say `Tracks F q` if on small steps in [0,1], the change of F
is q up to an error negligible compared to step length.
For j along linear paths of hole data, track via sums of frozen fluxes
at a small fixed collar depth t. Estimated error O(step * t)
provided step ≤ t². Thus additive/subtractive inequalities of frozen
fluxes transfer to inequalities of cost differences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W

abbrev dom : Set ℝ := Icc 0 1

/-- Time step r→s=r+h with 0<h≤t². -/
structure Step where
  t : ℝ
  t_pos : 0 < t
  r : ℝ
  s : ℝ
  rm : r ∈ dom
  sm : s ∈ dom
  lt : r < s
  tiny : s - r ≤ t^2

namespace Step

def h (u : Step) : ℝ := u.s - u.r

lemma pos (u : Step) : 0 < u.h := sub_pos.mpr u.lt

/-- Filter of steps for sufficiently small t. -/
def small : Filter Step := comap t (𝓝[>] 0)

lemma eventually {P : Step → Prop} (h : ∀ᶠ u in small, P u) :
    ∃ δ > (0 : ℝ), ∀ u : Step, u.t < δ → P u := by
  obtain ⟨q,hq,h⟩ := h
  obtain ⟨δ,hδ,hq'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hq
  exact ⟨δ,hδ,fun u hu => h (hq' ⟨u.t_pos,hu⟩)⟩

lemma tendsto : Tendsto t small (𝓝[>] 0) := tendsto_comap

lemma small_lt {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ u in small, u.t < δ :=
  tendsto.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ))

/-- Budget unit to absorb errors. -/
def debt (u : Step) : ℝ := u.h * u.t

lemma debt_pos (u : Step) : 0 < u.debt := mul_pos u.pos u.t_pos

lemma sq_div_le_debt (u : Step) : u.h^2 / u.t ≤ u.debt := by
  rw [div_le_iff₀ u.t_pos, debt, mul_assoc, ← sq, sq u.h]
  exact mul_le_mul_of_nonneg_left u.tiny u.pos.le

lemma debt_small (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in small, C * u.debt ≤ ε * u.h := by
  have ht : Tendsto (fun u : Step => C * u.t) small (𝓝 0) := by
    simpa using (tendsto.mono_right nhdsWithin_le_nhds).const_mul C
  filter_upwards [ht.eventually (ge_mem_nhds hε)] with u hu
  rw [debt, mul_comm u.h, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu u.pos.le

/-- Telescope. -/
lemma mono {F : ℝ → ℝ} {a : ℝ}
    (h : ∀ᶠ u in small, F u.s - F u.r ≤ a * u.h) :
    F 1 - F 0 ≤ a := by
  obtain ⟨δ,hδ,h⟩ := eventually h
  let t := δ/2
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / t^2)
  have hn0 : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let p (k : ℕ) := (k:ℝ)/n
  have hp (k) (hk : k ≤ n) : p k ∈ dom :=
    ⟨by unfold p; positivity, (div_le_one hn0).mpr (by exact_mod_cast hk)⟩
  have ind (k) (hk : k ≤ n) : F (p k) - F 0 ≤ a * p k := by
    induction k with
    | zero => simp [p]
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have hd : p (k+1)-p k = 1/n := by simp [p, add_div]
      let u : Step := ⟨t,ht,_,_,hp k hk',hp (k+1) hk,
        sub_pos.mp (by rw [hd]; positivity), by
          rw [hd, div_le_iff₀ hn0, mul_comm]
          exact ((div_lt_iff₀ (by positivity)).mp hn).le⟩
      have hu := h u (show t < δ from by unfold t; linarith)
      change F (p _) - F (p _) ≤ a*(p _-p _) at hu
      linarith only [ih hk', hu]
  simpa [p,hn0.ne'] using ind n le_rfl

end Step

def Tracks (F : ℝ → ℝ) (q : Step → ℝ) : Prop :=
  ∃ C, ∀ᶠ u in Step.small, |F u.s - F u.r - q u| ≤ C * u.debt

namespace Tracks

variable {F G : ℝ → ℝ} {p q : Step → ℝ}

lemma direct (F : ℝ → ℝ) :
    Tracks F (fun u => F u.s - F u.r) :=
  ⟨0, .of_forall fun _ => by simp⟩

lemma add (h : Tracks F p) (k : Tracks G q) :
    Tracks (fun r => F r + G r) (fun u => p u + q u) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,k⟩ := k
  refine ⟨C+D,?_⟩
  filter_upwards [h,k] with u hu ku
  rw [abs_le] at *
  constructor <;> linarith

lemma sub (h : Tracks F p) (k : Tracks G q) :
    Tracks (fun r => F r - G r) (fun u => p u - q u) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,k⟩ := k
  refine ⟨C+D,?_⟩
  filter_upwards [h,k] with u hu ku
  rw [abs_le] at *
  constructor <;> linarith

lemma scale (h : Tracks F p) (b : ℝ) :
    Tracks (fun r => b * F r) (fun u => b * p u) := by
  obtain ⟨C,h⟩ := h
  refine ⟨|b| * C,?_⟩
  filter_upwards [h] with u hu
  rw [← mul_sub, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)

lemma bound_err (h : Tracks F p) {a : ℝ} (C : ℝ)
    (hb : ∀ᶠ u in Step.small, p u ≤ a * u.h + C * u.debt) :
    F 1 - F 0 ≤ a := by
  obtain ⟨D,h⟩ := h
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Step.mono
  filter_upwards [h,hb,Step.debt_small (C+D) hε] with u hu hb hε
  rw [abs_le] at hu
  linarith

lemma bound (h : Tracks F p) {a : ℝ}
    (hb : ∀ᶠ u in Step.small, p u ≤ a * u.h) :
    F 1 - F 0 ≤ a :=
  h.bound_err 0 (by simpa using hb)

lemma abs_bound (h : Tracks F p) {a : ℝ}
    (hb : ∀ᶠ u in Step.small, |p u| ≤ a * u.h) :
    |F 1 - F 0| ≤ a := by
  apply abs_le.mpr
  refine ⟨?_, h.bound <| hb.mono fun _ hu => (abs_le.mp hu).2⟩
  have hh := (h.scale (-1)).bound (a:=a) <| hb.mono fun _ hu => by
    linarith [(abs_le.mp hu).1]
  linarith

lemma same_change (h : Tracks F p) (k : Tracks G q)
    (he : ∀ᶠ u in Step.small, p u = q u) :
    F 1 - F 0 = G 1 - G 0 := by
  have hh := (h.sub k).abs_bound (a:=0) (by simpa [sub_eq_zero] using he)
  rw [abs_le] at hh
  linarith

lemma convex_lower (h : Tracks F p)
    (hc : ∀ t ∈ dom, F t ≤ (1-t)*F 0 + t*F 1)
    {a : ℝ} (hb : ∀ᶠ u in Step.small, u.r = 0 → a * u.h ≤ p u) :
    a ≤ F 1 - F 0 := by
  obtain ⟨C,h⟩ := h
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Step.eventually (h.and (hb.and (Step.debt_small C hε)))
  let t := min 1 (δ/2)
  have ht : 0 < t := lt_min one_pos (by positivity)
  let u : Step := ⟨t,ht,0,t^2,left_mem_Icc.mpr zero_le_one,
    ⟨by positivity, by nlinarith [show t ≤ 1 from min_le_left ..]⟩,
    by positivity, by simp⟩
  obtain ⟨hu,hb,hs⟩ := h u (lt_of_le_of_lt (min_le_right _ (δ/2)) (by linarith))
  have hb' := hb rfl
  have hu' := (abs_le.mp hu).1
  apply le_of_mul_le_mul_right _ u.pos
  have hc' := hc _ u.sm
  have hr : u.r = 0 := rfl
  rw [hr] at hu'
  unfold Step.h at hb' hs ⊢
  rw [hr] at hb' hs ⊢
  linarith only [hu',hc',hb',hs]

end Tracks

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Fintype ι] [Nonempty ι]

omit [GoodMetric S] [CompactSpace S] [ConnectedSpace S] [Nonempty ι] in
lemma small_room (H : Config S ι) :
    ∀ᶠ u in Step.small, H.Room (Real.exp u.t) := by
  obtain ⟨δ,hδ,h⟩ := H.exists_room_exp
  filter_upwards [Step.small_lt hδ] with u hu
  exact h.mono (Real.exp_le_exp.mpr hu.le)

lemma spray_rev (H : Config S ι) {x y : ι → X} {d} (hd : ∀ i, dist (x i) (y i) ≤ d)
    {t} (ht : 0 < t) (hr : H.Room (Real.exp t)) (i) :
    sprayMean H x y t i + sprayMean H y x t i ≤ 2 * π * (d^2/t) := by
  apply ((mean_spray hr ..).add (mean_spray hr ..)).mono (Mean.const _)
  intro z _
  let p := (H.hole i).map z
  have h := quad (y i) (x i) (solve H x p) (solve H y p)
  rw [dist_comm (y i) (x i)] at h
  have hd0 := dist_nonneg.trans (hd i)
  replace h := h.trans <| mul_le_mul (mul_le_mul_of_nonneg_left (hd i) (by norm_num))
    (solve_close H hd p) dist_nonneg (by positivity)
  calc
    _ = π / t *
      (dist (y i) (solve H x p)^2 - dist (x i) (solve H x p)^2
        - dist (y i) (solve H y p)^2 + dist (x i) (solve H y p)^2) := by
        dsimp [spray,p]
        ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans <| le_of_eq (by ring)

lemma frozen_abs {H : Config S ι} {C δ} (h : Regular X H C δ)
    {x y : ι → X} {o : X} {D d : ℝ}
    (hx : ∀ i, dist (x i) o ≤ D) (hy : ∀ i, dist (y i) o ≤ D)
    (hd : ∀ i, dist (x i) (y i) ≤ d) {t} (ht : t ∈ Ioo 0 δ) :
    |j H y - j H x - ∑ i, sprayMean H x y t i| ≤
      C * (d*D*t+d^2/t) + (Fintype.card ι * (2*π)) * (d^2/t) := by
  have hf := h.cost x y o D d hx hy hd t ht
  have hg := h.cost y x o D d hy hx (by simpa [dist_comm] using hd) t ht
  rw [finsum_eq_sum_of_fintype] at hf hg
  change j H y - j H x ≤ (∑ i, sprayMean H x y t i) + _ at hf
  change j H x - j H y ≤ (∑ i, sprayMean H y x t i) + _ at hg
  have hr := h.room.mono (Real.exp_le_exp.mpr ht.2.le)
  rw [abs_le]
  constructor
  · have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => spray_rev H hd ht.1 hr i
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
    linarith only [hs,hg]
  · exact sub_le_iff_le_add'.mpr (hf.trans <| add_le_add le_rfl (le_add_of_nonneg_right <| by
      have := ht.1
      positivity))

def pace (H : Config S ι) (x : ℝ → ι → X) (u : Step) (i : ι) : ℝ :=
  sprayMean H (x u.r) (x u.s) u.t i

/-- Tracking along Lipschitz paths. -/
lemma tracks_j (H : Config S ι) (x : ℝ → ι → X)
    (d : ι → ℝ)
    (hd : ∀ r ∈ dom, ∀ s ∈ dom, ∀ i, dist (x r i) (x s i) ≤ |r-s| * d i) :
    Tracks (fun r => j H (x r)) (fun u => ∑ i, pace H x u i) := by
  let o := x 0 (Classical.arbitrary ι)
  obtain ⟨b,hb⟩ := (finite_range d).bddAbove
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  have hd' {r s} (hr : r ∈ dom) (hs : s ∈ dom) (i) :
      dist (x r i) (x s i) ≤ |r-s| * B :=
    (hd r hr s hs i).trans <| mul_le_mul_of_nonneg_left
      ((hb (mem_range_self i)).trans <| le_max_left ..) (abs_nonneg _)
  obtain ⟨a,ha⟩ := (finite_range fun i => dist (x 0 i) o).bddAbove
  let D := B + a
  have hbnd {r} (hr : r ∈ dom) (i) : dist (x r i) o ≤ D := by
    refine (dist_triangle _ (x 0 i) _).trans (add_le_add ?_ (ha (mem_range_self i)))
    refine (hd' hr (left_mem_Icc.mpr zero_le_one) i).trans ?_
    rw [sub_zero,abs_of_nonneg hr.1]
    exact mul_le_of_le_one_left hB hr.2
  obtain ⟨C,δ,h⟩ := regular X H
  refine ⟨C*(B*D+B^2) + Fintype.card ι * (2*π) * B^2,?_⟩
  filter_upwards [Step.small_lt h.pos] with u hu
  have he : |u.r-u.s| = u.h := by rw [abs_sub_comm]; exact abs_of_pos u.pos
  have hstep : ∀ i, dist (x u.r i) (x u.s i) ≤ u.h * B :=
    fun i => he ▸ hd' u.rm u.sm i
  refine (frozen_abs h (hbnd u.rm) (hbnd u.sm) hstep ⟨u.t_pos, hu⟩).trans ?_
  have herr : (u.h * B)^2 / u.t ≤ u.debt * B^2 := by
    rw [mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right u.sq_div_le_debt (sq_nonneg _)
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl herr) h.c_pos.le)
    (mul_le_mul_of_nonneg_left herr (by positivity))).trans
  exact le_of_eq (by unfold Step.debt; ring)

section
variable {Z : Type*} [MetricSpace Z] [Busemann Z] {I : Type*}

/-- Pointwise geodesic path. -/
def seg (x y : I → Z) (r : ℝ) : I → Z := fun i => mix r (x i) (y i)

@[simp] lemma seg_zero (x y : I → Z) : seg x y 0 = x := by ext; simp [seg]
@[simp] lemma seg_one (x y : I → Z) : seg x y 1 = y := by ext; simp [seg]

lemma step_dist (x y : I → Z) (u : Step) (i : I) :
    dist (seg x y u.r i) (seg x y u.s i) = u.h * dist (x i) (y i) := by
  rw [dist_comm, seg, seg, dist_mix_mix u.sm u.rm, abs_of_pos (sub_pos.mpr u.lt)]
  rfl

lemma seg_const {x y : I → Z} {i} (h : x i = y i) (r : ℝ) :
    seg x y r i = x i := by simp [seg, h]

end

lemma tracks_seg (H : Config S ι) (x y : ι → X) :
    Tracks (fun r => j H (seg x y r)) (fun u => ∑ i, pace H (seg x y) u i) :=
  tracks_j H _ _ (fun _ hr _ hs _ => (dist_mix_mix hr hs ..).le)

lemma pace_zero (H : Config S ι) {x y : ι → X} (u : Step) {i} (h : x i = y i) :
    pace H (seg x y) u i = 0 := by
  unfold pace sprayMean frozen
  simp_rw [seg_const h,sub_self]
  rw [Real.circleAverage_const,mul_zero]

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
