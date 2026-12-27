module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Tags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RecordPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Convex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Diagonal
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Base market and vanishing deck widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat _root_.Filter Filter Topology Mat
open scoped Classical ENNReal

variable {J K : Type} [Field K] {A B C D : Shape J}

/-- Normalized setting on the base. -/
structure Hub (J K : Type) [Field K] extends Market J Base K where
  real_dist (j) : (p j).Realizes
  large (j) : (p j).Large
  issue : J → ℝ → K
  log_issue (j c) : (p j).logVal (issue j c) = ↑c

def tube (s : Set Base) (ε : ℝ) : Set Base :=
  {x | ∃ y ∈ s, dist x y ≤ ε}

theorem subset_tube (s : Set Base) {ε} (he : 0 ≤ ε) :
    s ⊆ tube s ε := fun _ h => ⟨_,h,by simpa⟩

namespace Hub

variable (m : Hub J K)

def pay (n : J → ℝ) : J → K := fun j => m.issue j (n j)

theorem pays_pay (n) : m.Pays (m.pay n) n := fun _ => m.log_issue ..

def cash (v : ℝ) : J → K := m.pay (fun _ => v)

theorem pays_cash (v) : m.Pays (m.cash v) (fun _ => v) := m.pays_pay _

theorem small_cash {v} (hv : v ≤ 0) : m.Small (m.cash v) :=
  (m.pays_cash _).small fun _ => hv

theorem w_cash {F : Deck Base A} {G : Deck Base B} {d s} (v x) :
    m.w d s F G (m.cash v • x) = fire d (↑v) * m.w d s F G x :=
  (m.pays_cash v).w_smul_const ..


def Near (s : Set Base) (F : Deck Base A) : Prop :=
  ∀ ε > 0, ∀ᶠ j in m.u, F.On j (tube s ε)

variable {m} {s t : Set Base} {F : Deck Base A} {G : Deck Base B}

theorem Near.mono (h : m.Near s F) (i : s ⊆ t) : m.Near t F :=
  fun _ he => (h _ he).mono fun _ hj => hj.mono fun _ ⟨_,hy,he⟩ => ⟨_,i hy,he⟩

theorem Near.of_env (h : m.Near s F) (f : ∀ j, B j → A j)
    (g : ∀ j, Function.Injective (f j)) :
    m.Near s (F.subset f g) := h

theorem Near.prod (h : m.Near s F) (g : m.Near s G) : m.Near s (F.prod G) :=
  fun _ he => ((h _ he).and (g _ he)).mono fun _ hj => hj.1.prod hj.2

theorem Near.map (h : m.Near s F) {f} (hf : Isometry f) (i : Set.MapsTo f s t) :
    m.Near t (F.map f) :=
  fun _ he => (h _ he).mono fun _ hj =>
    hj.map fun _ ⟨_,hy,he⟩ => ⟨_,i hy,by rwa [hf.dist_eq]⟩

theorem near_leg {p} (hp : p ∈ s) :
    m.Near s (.leg p A) := fun _ he => .of_forall <|
      Deck.on_leg (subset_tube _ he.le hp) _

section

open ProbabilityTheory MeasureTheory
open scoped RealInnerProductSpace


private theorem inner_tube {x y z : Base} {ε} (hz : z ∈ tube (segment ℝ x y) ε) (q) :
    ⟪z,q⟫ ≤ max ⟪x,q⟫ ⟪y,q⟫ + ε * ‖q‖ := by
  obtain ⟨u,⟨a,b,ha,hb,e,h⟩,hu⟩ := hz
  have h1 : ⟪z-u,q⟫ ≤ ε * ‖q‖ :=
    (le_abs_self _).trans <| (abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (by rwa [← dist_eq_norm]) (norm_nonneg _))
  have h2 : ⟪u,q⟫ ≤ max ⟪x,q⟫ ⟪y,q⟫ := by
    rw [← h, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) ha)
      (mul_le_mul_of_nonneg_left (le_max_right ..) hb)).trans_eq (by rw [← add_mul,e,one_mul])
  rw [inner_sub_left] at h1
  linarith

private theorem tube_bound (x y : Base) :
    ∃ C : ℝ, ∀ ε > (0 : ℝ), ∀ t : Finset Base, t.Nonempty →
      (↑t : Set Base) ⊆ tube (segment ℝ x y) ε →
      gwidth t ≤ dist x y + ε * C := by
  let L := Real.sqrt (2*Real.pi)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  refine ⟨L * ∫ q, ‖q‖ ∂stdGaussian Base, ?_⟩
  intro ε he t ht hs
  rw [gwidth_eq, _root_.dite_eq_left ht]

  let M (q) := max ⟪x,q⟫ ⟪y,q⟫
  have hi (z : Base) : Integrable (fun q => ⟪z,q⟫) (stdGaussian Base) :=
    (innerSL ℝ z).integrable_comp IsGaussian.integrable_id
  have hm : Integrable M (stdGaussian Base) := (hi x).sup (hi y)
  have hd : L * ∫ q, M q ∂stdGaussian Base = dist x y := by
    simpa [gwidth_eq,L,M] using gwidth_pair x y
  have hn : Integrable (fun q => ε * ‖q‖) (stdGaussian Base) :=
    IsGaussian.integrable_id.norm.const_mul _
  by_cases h : Integrable (fun q => t.sup' ht (⟪·,q⟫)) (stdGaussian Base)
  · have h' := mul_le_mul_of_nonneg_left (integral_mono h (hm.add hn) <|
      fun q => Finset.sup'_le _ _ fun _ hz => inner_tube (hs hz) q) hL
    simp only [Pi.add_apply] at h'
    rw [integral_add hm hn, integral_const_mul,mul_add,hd,mul_left_comm L ε] at h'
    exact h'
  · rw [integral_undef h, mul_zero]
    exact add_nonneg dist_nonneg (mul_nonneg he.le (mul_nonneg hL
      (integral_nonneg fun _ => norm_nonneg _)))

end

theorem tendsto_width (m : Hub J K) {x y : Base} (T : J → Finset Base)
    (hx : ∀ j, x ∈ T j) (hy : ∀ j, y ∈ T j)
    (hn : ∀ ε > 0, ∀ᶠ j in m.u, (↑(T j) : Set Base) ⊆ tube (segment ℝ x y) ε) :
    Tendsto (fun j => (m.p j).width (T j)) m.u (𝓝 (dist x y)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    refine Eventually.of_forall fun j => ?_
    rw [← m.real_dist j x y, ← TF.width_pair] at hb
    exact hb.trans_le ((m.p j).width_mono (by simp [Finset.insert_subset_iff,hx,hy]))
  · intro b hb
    obtain ⟨C,hC⟩ := tube_bound x y
    have h : Tendsto (fun ε => dist x y + ε * C) (𝓝[>] 0) (𝓝 (dist x y)) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi _) tendsto_id).mul_const C
        |>.const_add (dist x y) : Tendsto _ (𝓝[>] (0:ℝ)) _)
    obtain ⟨ε,he,hb'⟩ := ((eventually_mem_nhdsWithin).and (h.eventually (gt_mem_nhds hb))).exists
    filter_upwards [hn ε he] with j hj
    rw [TF.width_eq _ (m.real_dist j) (m.large j)]
    exact (hC ε he _ ⟨_,hx j⟩ hj).trans_lt hb'


theorem edge_of_near {x y : Base}
    (hf : m.Near (segment ℝ x y) F) (hg : m.Near (segment ℝ x y) G) :
    m.Edge x y F G (dist x y) := by
  let T j := insert x (insert y
    ((F.fmt j).finite_support.toFinset ∪ (G.fmt j).finite_support.toFinset))
  refine ⟨T,.of_forall fun j =>
    ⟨by simp [T],by simp [T],?_,?_,m.large j,m.real_dist j x y⟩,
    m.tendsto_width T (by simp [T]) (by simp [T]) ?_⟩
  · rw [Deck.On,Format.on_iff]
    intro _ hz
    simp [T,hz]
  · rw [Deck.On,Format.on_iff]
    intro _ hz
    simp [T,hz]
  · intro ε he
    filter_upwards [hf ε he,hg ε he] with j hj hj'
    simp [T, Set.insert_subset_iff, Set.union_subset_iff,(Format.on_iff _).mp hj,(Format.on_iff _).mp hj',
      subset_tube _ he.le (left_mem_segment ℝ x y),
      subset_tube _ he.le (right_mem_segment ℝ x y)]

theorem band_local {x}
    (hf : m.Near {x} F) (hg : m.Near {x} G) :
    m.Band F G 0 := by
  simpa using (edge_of_near (x:=x) (y:=x)
    (hf.mono (Set.singleton_subset_iff.mpr (left_mem_segment ..)))
    (hg.mono (Set.singleton_subset_iff.mpr (left_mem_segment ..)))).band


end Hub

/-- Axis coordinate. Our axis points towards the partner end.
In terms of the SiteMap orientation this means the axis will be
`-(s.e)`. -/
def pos (e : Axis) (d : ℝ) : Base := d • (e : Base)

@[simp] theorem pos_zero (e) : pos e 0 = 0 := zero_smul ..

theorem pos_add (e a b) : pos e (a+b) = pos e a + pos e b := add_smul ..

@[simp] theorem pos_neg (e a) : pos e (-a) = -pos e a := neg_smul ..

theorem pos_sub (e a b) : pos e (a-b) = pos e a - pos e b := sub_smul ..

theorem smul_pos_vec (e a b) : a • pos e b = pos e (a*b) := (mul_smul ..).symm

@[simp] theorem norm_pos_vec (e a) : ‖pos e a‖ = |a| := by simp [pos,norm_smul,e.property]


theorem dist_pos_vec (e a b) : dist (pos e a) (pos e b) = |a-b| := by
  rw [dist_eq_norm, ← pos_sub, norm_pos_vec]

def rev (e : Axis) : Axis := ⟨-(e : Base), by simp [e.property]⟩

@[simp] theorem rev_rev (e) : rev (rev e) = e := Subtype.ext (neg_neg _)

@[simp] theorem pos_rev (e d) : pos (rev e) d = -pos e d := smul_neg ..

theorem pos_mem_segment (e) {s t} (hs : 0 < s) (hst : s < t) :
    pos e s ∈ segment ℝ (0 : Base) (pos e t) := by
  have ht := hs.trans hst
  refine ⟨1-s/t, s/t, sub_nonneg.mpr ((div_le_one ht).mpr hst.le), by positivity,
    sub_add_cancel .., ?_⟩
  rw [smul_zero, zero_add, smul_pos_vec, div_mul_cancel₀ _ ht.ne']


/-- Any realized TF on Euclidean space is translation invariant.
Each translate's pullback belongs to the compact fiber of fixed
valuation and distances, and each price varies convexly. -/
theorem translation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : TF E K} (h : F.Realizes) (a : E) : F.Invariant (· + a) := by
  intro t
  let f (x : E) := (F.pull (· + x)).real t
  have hb : BddAbove (Set.range f) :=
    ((TF.isCompact_fiber F.logVal F.dist).image (TF.continuous_real t)).bddAbove.mono (by
      rintro _ ⟨x,rfl⟩
      exact ⟨F.pull (·+x),⟨rfl,by funext p q; rw [TF.pull_dist,h,h,dist_add_right]⟩,rfl⟩)
  have le (x : E) : ⨆ y, f y ≤ f x := by
    suffices (⨆ y, f y) ≤ (1 - 1/2) * f x + 1/2 * ⨆ y, f y by linarith
    apply ciSup_le
    intro y
    let z := y + y - x
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_ciSup hb z) (by norm_num)))
    unfold f
    simp only [TF.pull_real]
    refine h.convex _ ⟨by norm_num,by norm_num⟩ (fun p => ?_)
    simp only [CAT.IsMix,dist_add_left]

    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,show y-z=x-y by unfold z; abel,
      show x-z=(2:ℝ) • (x-y) by unfold z; rw [two_smul];abel,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    constructor <;> linarith
  have u := ((le_ciSup hb a).antisymm (le a)).trans ((le_ciSup hb 0).antisymm (le 0)).symm
  unfold f at u
  rw [show (fun x : E => x + 0) = id by ext; simp,TF.pull_id] at u
  change (F.pull (· + a)) t = _
  by_cases ht : t.NZ
  · rw [← TF.coe_real _ ht,← TF.coe_real F ht,u]
  · rw [(TF.eq_bot_iff ..).mpr ht,(TF.eq_bot_iff F _).mpr ht]

namespace Deck
variable (F : Deck Base A)

/-- Place relative to a center. -/
@[instance_reducible] def atPos (p : Base) := F.map (· + p)

@[simp] theorem atPos_zero : F.atPos 0 = F := by
  simpa only [atPos, add_zero] using! F.map_id

@[simp] theorem atPos_atPos (p q) : (F.atPos p).atPos q = F.atPos (p+q) := by
  simp [atPos, add_assoc]

@[simp] theorem atPos_prod (G : Deck Base B) (p) :
    (F.prod G).atPos p = (F.atPos p).prod (G.atPos p) := map_prod ..

@[simp] theorem atPos_leg (p q : Base) : (leg p A).atPos q = leg (p+q) A := map_leg ..

end Deck

namespace Hub
variable (m : Hub J K) {F : Deck Base A} {G : Deck Base B}
variable {d : ℝ} {n : J → ℝ}

@[simp] theorem cost_atPos (p) (x) :
    (F.atPos p).cost (G.atPos p) m.p x = F.cost G m.p x :=
  by
    funext j
    unfold Deck.atPos
    rw [Deck.cost, Deck.cost, Deck.tensor_map, translation (m.real_dist j) p]

@[simp] theorem w_atPos (p x) :
    m.w d n (F.atPos p) (G.atPos p) x = m.w d n F G x :=
  by rw [Market.w,m.cost_atPos]; rfl

@[simp] theorem free_atPos (p x) :
    m.Free (F.atPos p) (G.atPos p) x ↔ m.Free F G x :=
  by rw [Market.Free,m.cost_atPos]; rfl

@[simp] theorem plain_atPos (p) : m.Plain (F.atPos p) ↔ m.Plain F :=
  m.free_atPos ..

variable {m}

theorem Near.atPos (h : m.Near {0} F) (p) : m.Near {p} (F.atPos p) :=
  h.map (isometry_add_right p) (by simp)

theorem edge {p} (hd : ‖p‖ = d) (hf : m.Near {0} F) (hg : m.Near {p} G) :
    m.Edge 0 p F G d := by
  rw [← hd, ← dist_zero_left]
  exact edge_of_near (hf.mono (Set.singleton_subset_iff.mpr (left_mem_segment ..)))
    (hg.mono (Set.singleton_subset_iff.mpr (right_mem_segment ..)))

end Hub
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
