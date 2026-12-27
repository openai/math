module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Travel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Tile

/-!
# Distant probe geometry around a minimal flat

Compute near the flat on all Euclidean points (we will then clip to a
finite boundary by pointwise convergence).

* The pulse tuples track the flat near our point, because each tuple
  is just a translated placement and distances to far probes can
  measure projections on each direction.
* A mixture representing a coarse point must be close to the actual
  point label in an augmented functional. Indeed the variance
  inequality forces this, as distances to each component are bounded
  below (again by far probes).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open _root_.Filter Filter

open Topology
open scoped RealInnerProductSpace

variable {E K U I P : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {u : E}

lemma ray_limit (h : ‖u‖ = 1) (x : E) :
    Tendsto (fun t : ℝ ↦ dist (t • u) x - t) atTop (𝓝 (-⟪u,x⟫)) := by
  let d := ⟪u,x⟫
  have l : Tendsto (fun t : ℝ ↦ dist (t • u) x + (t-d)) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_left dist_nonneg)
      (tendsto_atTop_add_const_right atTop (-d) tendsto_id)
  have g := (tendsto_const_nhds (x := ‖x‖^2-d^2)).div_atTop l
  rw [← zero_sub d]
  refine (g.sub_const d).congr' ?_
  filter_upwards [l.eventually (eventually_gt_atTop 0)] with t ht
  rw [sub_eq_iff_eq_add, div_eq_iff ht.ne']
  have e : dist (t • u) x ^ 2 = t^2 - 2*(t*d) + ‖x‖^2 := by
    rw [dist_eq_norm,norm_sub_sq_real, norm_smul,h,mul_one,
      Real.norm_eq_abs,sq_abs,real_inner_smul_left]
  linarith only [e]

variable [Nontrivial E]

lemma direction (x y : E) : ∃ u : E, ‖u‖ = 1 ∧ ⟪u,x⟫ - ⟪u,y⟫ = dist x y := by
  obtain ⟨z,h,g⟩ : ∃ z : E, z ≠ 0 ∧ (x ≠ y → z = x-y) := by
    by_cases e : x = y
    · simpa [e] using exists_ne (0:E)
    · exact ⟨_,sub_ne_zero.mpr e,fun _ ↦ rfl⟩
  refine ⟨‖z‖⁻¹ • z, by simp [norm_smul,h], ?_⟩
  by_cases e : x = y
  · simp [e]
  rw [dist_eq_norm, ← inner_sub_right, ← g e, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h)]

variable [Field K]
variable {F : TF E K} {ε : ℝ}

lemma near_le {X : Type*} [TopologicalSpace X] {x : X} {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (e : f x < g x) :
    ∀ᶠ y in 𝓝 x, f y ≤ g y :=
  (Filter.eventually_of_mem ((isOpen_lt hf hg).mem_nhds e) (fun _ h ↦ le_of_lt h))

lemma paths_near (h : F.Realizes) (he : 0 < ε) (o : U → E)
    [Finite U] [Finite I] (shift : I → E) (u v : U) :
    let Y := fun i a ↦ o a + shift i
    ∀ᶠ G in 𝓝 F, ∃ p q : E, ∀ i,
      (F.pull o).dist u v ≤ G.dist p (Y i v) - G.dist p (Y i u) + ε ∧
      ∀ x, G.dist p (Y i x) + G.dist q (Y i x) ≤ G.dist p q + ε := by
  intro Y
  obtain ⟨s,hs,d⟩ := direction (o u) (o v)
  rw [TF.pull_dist,h]
  have l (i) : ∀ᶠ t : ℝ in atTop,
      dist (o u) (o v) < dist (t • s) (Y i v) - dist (t • s) (Y i u) + ε := by
    have g := ((ray_limit hs (Y i v)).sub (ray_limit hs (Y i u))).add_const ε
    simp only [Y,inner_add_right,sub_sub_sub_cancel_right] at g
    exact g.eventually (lt_mem_nhds (by linarith only [he,d]))
  have b (x) : ∀ᶠ t : ℝ in atTop,
      dist (t • s) x + dist (t • -s) x < dist (t • s) (t • -s) + ε := by
    have g := (ray_limit hs x).add (ray_limit (u := -s) (by simpa) x)
    simp only [inner_neg_left, neg_neg, neg_add_cancel] at g
    filter_upwards [g.eventually (gt_mem_nhds he), eventually_ge_atTop 0] with t ht p
    have : dist (t • s) (t • -s) = t+t := by
      rw [smul_neg, dist_eq_norm, sub_neg_eq_add, ← add_smul, norm_smul,hs,mul_one]
      exact Real.norm_of_nonneg (by positivity)
    linarith only [ht,this]
  obtain ⟨t,a,c⟩ := ((eventually_all.mpr l).and
    (eventually_all.mpr (fun i ↦ eventually_all.mpr (fun x ↦ b (Y i x))))).exists
  refine (eventually_all.mpr ?_).mono (fun G g ↦ ⟨t • s,t • -s,g⟩)
  intro i
  refine Eventually.and ?_ (eventually_all.mpr (fun x ↦ ?_))
  · exact near_le (by fun_prop) (by fun_prop) (by simp only [h _ _]; exact a i)
  · exact near_le (by fun_prop) (by fun_prop) (by simp only [h _ _]; exact c i x)

lemma tracks_near (h : MinFlat F) (he : 0 < ε) (o : U → E)
    [Finite U] [Finite I] (Y : I → U → E) (Z : Finset (Ten U K))
    (tr : ∀ i, ∃ x, ∀ u, Y i u = o u + x) :
    ∀ᶠ G in 𝓝 F, Tracks G Y (F.pull o) Z ε := by
  choose shift q using tr
  obtain rfl := (show Y = (fun i u ↦ o u + shift i) from
    funext fun i ↦ funext (q i))
  have cost i z : ∀ᶠ G in 𝓝 F, job G z (fun u ↦ o u + shift i) ≤ (F.pull o).real z + ε := by
    refine near_le (TF.continuous_real _) continuous_const ?_
    rw [job, ← Ten.push_push z o (fun x ↦ x + shift i), h.translate,TF.pull_real]
    linarith
  have span i u v : ∀ᶠ G in 𝓝 F, G.dist (o u + shift i) (o v + shift i) ≤
      (F.pull o).dist u v + ε := by
    exact near_le (by fun_prop) continuous_const (by simpa [h.dist _ _])
  filter_upwards [eventually_all.mpr (fun i ↦ (eventually_all_finset Z).mpr (fun z _ ↦ cost i z)),
    eventually_all.mpr (fun i ↦ eventually_all.mpr (fun u ↦ eventually_all.mpr (span i u))),
    eventually_all.mpr (fun u ↦ eventually_all.mpr (paths_near h.dist he o shift u))]
    with G c s p using ⟨c,s,p⟩

/-! ### Coarse alignment -/

variable [Fintype I]

/-- Finite probes witness a bead mixture on x of total mass w close
to y (in any augmentation). -/
def Aligns (F : TF P K) (w : ℝ) (a : I → ℝ) (x : I → P) (y : P) :=
  ∀ i, ∃ q, F.dist (x i) y ^ 2 ≤ 1 +
    max 0 (F.dist (x i) q - (∑ j, a j * F.dist q (x j)) / w) ^ 2

variable {w : ℝ} {a : I → ℝ}

lemma Aligns.push {X : Type} {G : TF P K} (f : X → P) {x : I → X} {y}
    (h : Aligns (G.pull f) w a x y) : Aligns G w a (f ∘ x) (f y) := by
  intro i
  obtain ⟨q,e⟩ := h i
  exact ⟨f q, by simpa using e⟩

lemma Aligns.dist {F : TF P K} {x : I → P} {y} (h : Aligns F w a x y)
    (p : 0 < w) (ha : ∀ i, 0 ≤ a i) (e : ∑ i, a i = w)
    {B} (b : Augments F B) :
    B.dist (beads a x) (particle y) ≤ 1 := by
  let c := beads a x
  have m : Mass c w := e ▸ beads_mass ha x
  have l (i) : F.dist (x i) y ^ 2 ≤ 1 + B.dist (particle (x i)) c ^ 2 := by
    obtain ⟨q,hq⟩ := h i
    refine hq.trans (add_le_add le_rfl (pow_le_pow_left₀ (le_max_left ..)
      (max_le (B.dist_nonneg ..) ?_) _))
    rw [sub_le_iff_le_add, ← b.dist_original]
    refine (B.dist_triangle _ c _).trans (add_le_add le_rfl ?_)
    rw [le_div_iff₀' p,B.dist_comm]
    exact (b.point m p q).trans (beads_apply ..).le
  have s := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ mul_le_mul_of_nonneg_left (l i) (ha i))
  simp only [mul_add,mul_one,Finset.sum_add_distrib,e] at s
  have v := b.variance m p y
  rw [beads_apply,beads_apply] at v
  refine le_of_sq_le_sq (le_of_mul_le_mul_left ?_ p) (by norm_num)
  linarith only [s,v]

lemma aligns_near (h : F.Realizes) (p : 0 < w)
    {x : I → E} {y} (e : ∑ i, a i = w) (l : ∑ i, a i • x i = w • y) :
    ∀ᶠ G in 𝓝 F, Aligns G w a x y := by
  refine eventually_all.mpr (fun i ↦ ?_)
  obtain ⟨u,hu,d⟩ := direction y (x i)
  have g : Tendsto
      (fun t : ℝ ↦ dist (x i) (t • u) - (∑ j, a j * dist (t • u) (x j)) / w)
      atTop (𝓝 (dist (x i) y)) := by
    have t := (ray_limit hu (x i)).sub
      ((tendsto_finsetSum Finset.univ (fun j _ ↦ (ray_limit hu (x j)).const_mul (a j))).div_const w)
    have s : ∑ j, a j * ⟪u,x j⟫ = w * ⟪u,y⟫ := by
      simp only [← real_inner_smul_right, ← inner_sum,l]
    simp only [mul_neg,Finset.sum_neg_distrib,s, neg_div, mul_div_cancel_left₀ _ p.ne',
      sub_neg_eq_add] at t
    rw [dist_comm (x i) y, ← d, sub_eq_add_neg, add_comm]
    refine t.congr (fun t ↦ ?_)
    simp only [mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul, e, sub_div,
      mul_div_cancel_left₀ _ p.ne', sub_sub_sub_cancel_right]
    rw [dist_comm (x i)]
  have G := (((tendsto_const_nhds (x := (0:ℝ))).max g).pow 2).const_add 1
  rw [max_eq_right dist_nonneg] at G
  obtain ⟨t,k⟩ := (G.eventually (lt_mem_nhds (show dist (x i) y ^ 2 < _ from lt_one_add _))).exists
  refine Eventually.mono ?_ (fun G g ↦ ⟨t • u,g⟩)
  exact near_le (by fun_prop) (by fun_prop) (by simpa only [h _ _])

omit [InnerProductSpace ℝ E] in
lemma clip (h : MinFlat F) {A : TF E K → Prop} (g : ∀ᶠ H in 𝓝 F, A H) :
    ∃ (P : Type) (_ : Finite P) (_ : Nonempty P) (f : E → P)
      (w : ℝ) (_ : 0 < w) (G : TestPoint P K w),
      ∀ᶠ H in 𝓝 G.F, A (H.pull f) := by
  classical
  obtain ⟨x,y,e⟩ := exists_pair_ne E
  let T (s : Finset E) := insert x (insert y s)
  let i (s) : T s := ⟨x, by simp [T]⟩
  let j (s) : T s := ⟨y, by simp [T]⟩
  let f (s) (z) : T s := if h : z ∈ s then ⟨z, by simp [T,h]⟩ else i s
  let H (s) := F.pull ((↑) : T s → E)
  have l : Tendsto (fun s ↦ (H s).pull (f s)) atTop (𝓝 F) := by
    have p z : ∀ᶠ s in atTop, (f s z).val = id z := by
      filter_upwards [eventually_ge_atTop {z}] with s hs
      simp [f,(show z ∈ s from hs (by simp))]
    simpa [H] using tendsto_pull F _ _ p
  obtain ⟨s,b⟩ := (l.eventually g.eventually_nhds).exists
  have d : 0 < (H s).dist (i s) (j s) := by
    rw [TF.pull_dist,h.dist]
    exact dist_pos.mpr e
  exact ⟨_, inferInstance, ⟨i s⟩, f s, _, d.trans_le (TF.dist_le_full ..),
    ⟨H s,h.mod.pull _,rfl⟩, (TF.continuous_pull _).continuousAt.eventually b⟩

/-! ### Corner mixture

A simplex parametrization: nonnegative coordinates with sum ≤ W;
make up the balance at the origin label. One label for each axis,
placed near distance W⋅‖offset‖. We use this with W on the order
of the coarse side length, for both coarse and fine positions.
-/

def weights (W : ℝ) (x : I → ℝ) : Option I → ℝ
  | none => W - ∑ i, x i
  | some i => x i

lemma weights_sum (W : ℝ) (x : I → ℝ) : ∑ i, weights W x i = W := by
  simp [Fintype.sum_option,weights]

def Fits (W : ℝ) (x : I → ℝ) :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ W

lemma Fits.weights {x : I → ℝ} (h : Fits w x) : ∀ i, 0 ≤ weights w x i
  | none => sub_nonneg.mpr h.2
  | some i => h.1 i

def cone (c : Option I → P) (W : ℝ) (x : I → ℝ) : Pool P :=
  beads (weights W x) c

lemma Fits.mass {x : I → ℝ} (h : Fits w x) (c : Option I → P) :
    Mass (cone c w x) w := by
  simpa only [weights_sum, cone] using beads_mass h.weights c

lemma cone_step (c : Option I → P) (x : I → ℝ) (a : I → ℝ) (W : ℝ) :
    cone c W (x+a) =
      beads a (c ∘ some) + cone c (W - ∑ i, a i) x := by
  unfold cone beads
  rw [Fintype.sum_option,Fintype.sum_option (fun i ↦ weights (W - _) x i • _)]
  simp [weights,add_smul,Finset.sum_add_distrib]
  module

lemma cone_base (c : Option I → P) (x : I → ℝ) (W r : ℝ) :
    cone c W x =
      r • particle (c none) + cone c (W-r) x := by
  simp [cone,beads,Fintype.sum_option,weights]
  module

lemma cone_tip [DecidableEq I] (c : Option I → P) (x : I → ℝ) (i : I) (W r : ℝ) :
    cone c W (x + Pi.single i r) =
      r • particle (c (some i)) + cone c (W-r) x := by
  rw [cone_step]
  simp [beads, Pi.single_apply,ite_smul]

lemma cone_job [DecidableEq I] (t : Ten I K)
    {F : TF P K} {B} (b : Augments F B) (c : Option I → P)
    {x : I → ℝ} {r} (p : 0 < w) (fit : Fits (w-r) x) (hr : 0 ≤ r) :
    w * job B t (fun i ↦ cone c w (x + Pi.single i r)) ≤ r * job F t (c ∘ some) := by
  have h := b.cost_shift t (singleton_mass (c ∘ some) hr) (fit.mass c) (by simpa)
  simp only [marginal,map_smul,channel_particle] at h
  simpa [cone_tip] using h

lemma cone_close [Finite P] {F : TF P K} {B} (b : Augments F B) (c : Option I → P)
    {R : I → ℝ} (h : ∀ i, F.dist (c none) (c (some i)) ≤ w * R i)
    {x y : I → ℝ} (p : 0 < w) (hx : ∀ i, 0 ≤ x i) (fit : ∑ i, y i ≤ w)
    (xy : ∀ i, x i ≤ y i ∧ y i ≤ x i + 1) :
    B.dist (cone c w x) (cone c w y) ≤ ∑ i, R i := by
  let a i := y i - x i
  have ha i : 0 ≤ a i := sub_nonneg.mpr (xy i).1
  have f : Fits (w - ∑ i, a i) x := by
    refine ⟨hx,?_⟩
    simp only [a,Finset.sum_sub_distrib]
    linarith only [fit]
  have d := b.dist_shift (beads_mass ha id) (f.mass c) (by simpa)
    (fun _ ↦ c none) (c ∘ some)
  rw [channel_const (beads_mass ha id),channel_beads, Function.comp_id,
    ← cone_step, ← cone_base, add_sub_cancel] at d
  rw [show x + a = y from funext fun i ↦ by simp [a], beads_apply] at d
  refine le_of_mul_le_mul_left (d.trans ?_) p
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ ↦ le_trans ?_ (h i))
  exact mul_le_of_le_one_left (F.dist_nonneg ..) (sub_le_iff_le_add'.mpr (xy i).2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
