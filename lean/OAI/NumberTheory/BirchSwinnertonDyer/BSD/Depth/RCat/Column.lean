module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RCat.Peel
public import Mathlib.Analysis.Normed.Group.Completion

/-!
# Point columns: the dense subgroup

We use *actual depth columns* (from a core object) as the raw
columns, algebraically convenient as we can multiply them, before
completing. Rank of such a column, e.g. a cut-off column through a
given depth, is tested by all ways to push it to a core object.
Prefix rank is used for a sequence of seminorms.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RCat
open CategoryTheory RankCat Filter Topology UniformSpace

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
variable {T : TameSys C} [T.Law] [T.RankComplete] [T.AllObj] [T.AllMap] {r : Regime}
variable {R S A : C} {X Y Z : RCat T r}

namespace Column

section Rank

/-- Supremum of ranks seen by all outgoing probes. -/
def rank (x : (core T r).obj R ⟶ X) : ℝ :=
  ⨆ p : Σ A, X ⟶ (core T r).obj A, rk ((x ≫ p.2) () ())

variable {x : (core T r).obj R ⟶ X}

lemma rank_le {a : ℝ} (h : ∀ (A : C) (f : X ⟶ (core T r).obj A), rk ((x ≫ f) () ()) ≤ a) :
    rank x ≤ a := by
  have : Nonempty (Σ A, X ⟶ (core T r).obj A) := ⟨R, 0⟩
  exact ciSup_le fun p => h _ _

variable (x) (y : (core T r).obj R ⟶ X)

lemma rank_bound : rank x ≤ rk (𝟙 R) :=
  rank_le fun _ f => by simpa using rk_comp_le_left (𝟙 R) ((x ≫ f) () ())

lemma le_rank (f : X ⟶ (core T r).obj A) :
    rk ((x ≫ f) () ()) ≤ rank x := by
  unfold rank
  refine le_ciSup (f := fun p : Σ A, X ⟶ (core T r).obj A => rk ((x ≫ p.2) () ())) ?_ ⟨A,f⟩
  refine ⟨rk (𝟙 R), ?_⟩
  rintro _ ⟨p,rfl⟩
  simpa using rk_comp_le_left (𝟙 R) ((x ≫ p.2) () ())

lemma rank_nonneg : 0 ≤ rank x :=
  (rk_nonneg _).trans (le_rank (A:=R) x 0)

lemma entry_le (i : X.ι) : rk (x i ()) ≤ rank x := by
  simpa using le_rank x (X.πCore i)

lemma rank_probe (f : (core T r).obj R ⟶ (core T r).obj S) :
    rank f = rk (f () ()) := by
  refine le_antisymm (rank_le fun _ g => ?_) (entry_le _ _)
  simpa [Mat.comp_apply] using rk_comp_le_left (f () ()) (g () ())

lemma rank_core (f : R ⟶ S) : rank ((core T r).map f) = rk f :=
  rank_probe _

@[simp] lemma rank_zero : rank (0 : (core T r).obj R ⟶ X) = 0 :=
  le_antisymm (rank_le (by simp)) (rank_nonneg _)

lemma rank_add : rank (x + y) ≤ rank x + rank y :=
  rank_le fun _ f => by
    rw [Preadditive.add_comp]
    exact (rk_add_le ..).trans (add_le_add (le_rank ..) (le_rank ..))

@[simp] lemma rank_neg : rank (-x) = rank x := by
  simp [rank]

lemma rank_post (f : X ⟶ Y) : rank (x ≫ f) ≤ rank x :=
  rank_le fun _ g => by rw [Category.assoc]; exact le_rank ..

lemma rank_pre (f : S ⟶ R) : rank ((core T r).map f ≫ x) ≤ rank x :=
  rank_le fun _ g => by
    rw [Category.assoc]
    have h : rk (((core T r).map f ≫ x ≫ g) () ()) ≤ rk ((x ≫ g) () ()) := by
      rw [MatSystem.mat_comp, Mat.comp_apply]
      simpa using rk_comp_le_right f ((x ≫ g) () ())
    exact h.trans (le_rank ..)

/-- Rank in a prefix (depths < k). -/
@[expose] def rate (k : ℤ) (x : (core T r).obj R ⟶ X) :=
  rank (x ≫ X.mask (X.lt k))

lemma rate_le_rank (k : ℤ) : rate k x ≤ rank x := rank_post ..

lemma rate_nonneg (k : ℤ) : 0 ≤ rate k x := rank_nonneg _

lemma rate_mono {k l : ℤ} (h : k ≤ l) : rate k x ≤ rate l x := by
  unfold rate
  rw [← X.mask_comp_of_ge (X.lt l) _ (fun _ hx => lt_of_lt_of_le hx h), ← Category.assoc]
  exact rank_post ..

lemma rate_add (k : ℤ) : rate k (x + y) ≤ rate k x + rate k y := by
  unfold rate
  rw [Preadditive.add_comp]
  exact rank_add ..

@[simp] lemma rate_zero (k : ℤ) : rate k (0 : (core T r).obj R ⟶ X) = 0 := by simp [rate]

@[simp] lemma rate_neg (k : ℤ) : rate k (-x) = rate k x := by
  unfold rate; rw [Preadditive.neg_comp, rank_neg]

lemma rate_pre (f : S ⟶ R) (k : ℤ) :
    rate k ((core T r).map f ≫ x) ≤ rate k x := by
  unfold rate; rw [Category.assoc]
  exact rank_pre ..

end Rank

lemma rate_early {I : Type} {x : I → ((core T r).obj R ⟶ X)}
    (u : Uniform x) {ε : ℝ} (h : 0 < ε) :
    ∃ k, ∀ i, rate k (x i) ≤ ε := by
  obtain ⟨k,w⟩ := u.early () h
  refine ⟨k,fun i => rank_le fun _ f => ?_⟩
  rw [Category.assoc]
  exact w _ _ (fun _ ge => X.mask_comp_apply_zero _ _ _ (not_lt.mpr ge)) i

/-- Rank through an arrow bounded by sum of all entry ranks. -/
lemma rank_series (x : (core T r).obj R ⟶ X) (f : X ⟶ Y)
    {p : X.ι × Y.ι → ℝ} (hp : Summable p) (h : ∀ i j, rk (f j i) ≤ p (i,j)) :
    rank (x ≫ f) ≤ ∑' z, p z := by
  refine rank_le fun _ g => ?_
  rw [hp.tsum_prod, Category.assoc]
  refine comp_bound _ _ _ _ hp.prod fun i =>
    (rk_comp_le_right ..).trans (comp_bound _ _ _ _ (hp.prod_factor i) fun j =>
      (rk_comp_le_left ..).trans (h i j))

/-- Modulus: a sufficiently late source prefix accounts for the target
prefix up to ε, uniformly in the column. -/
lemma through {I : Type} {f : I → (X ⟶ Y)} (u : Uniform f) (l : ℤ)
    {ε : ℝ} (h : 0 < ε) :
    ∃ k, ∀ i {R : C} (x : (core T r).obj R ⟶ X), rate l (x ≫ f i) ≤ rate k x + ε := by
  obtain ⟨a,ha,na,q⟩ := u.quadrant 0 l
  obtain ⟨n,b,hb,nb,w,hn,e⟩ := cutoff (fun p : X.ι × Y.ι => -X.d p.1) ha na h
  let k := 1 - n
  refine ⟨k, fun i R x => ?_⟩
  let m := Y.mask (Y.lt l)
  let g := f i ≫ m
  rw [rate, Category.assoc]
  change rank (x ≫ g) ≤ _

  rw [← Category.id_comp g, ← X.tail_head_add k,
    Preadditive.add_comp, Preadditive.comp_add, add_comm]
  refine (rank_add ..).trans (add_le_add ?_ ((rank_series _ _ hb ?_).trans w))
  · rw [← Category.assoc]; exact rank_post ..
  intro r s
  by_cases hx : k ≤ X.d r
  · rw [X.mask_comp_apply _ _ _ hx]
    unfold g m
    by_cases hy : Y.d s < l
    · rw [Y.comp_mask_apply _ _ _ hy, e (r,s) (by dsimp; omega)]
      exact q i (r,s) ⟨by dsimp; omega, hy.le⟩
    · rw [Y.comp_mask_apply_zero _ _ _ hy, rk_zero]
      exact nb _
  · rw [X.mask_comp_apply_zero _ _ _ hx, rk_zero]
    exact nb _

end Column

/-- Raw columns, as a normed group below. -/
@[expose] def Column (R : C) (X : RCat T r) := (core T r).obj R ⟶ X

namespace Column

instance : AddCommGroup (Column R X) :=
  inferInstanceAs (AddCommGroup ((core T r).obj R ⟶ X))

@[expose] def arrow : Column R X →+ ((core T r).obj R ⟶ X) where
  toFun x := x
  map_zero' := rfl
  map_add' _ _ := rfl

@[expose] def mk : ((core T r).obj R ⟶ X) →+ Column R X where
  toFun x := x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma arrow_mk (x : (core T r).obj R ⟶ X) : arrow (mk x) = x := rfl
@[simp] lemma mk_arrow (x : Column R X) : mk (arrow x) = x := rfl

def weight (k : ℤ) := Real.exp (-(max (k:ℝ) 0))

lemma weight_pos (k : ℤ) : 0 < weight k := Real.exp_pos _

lemma weight_le (k : ℤ) : weight k ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right ..))

def cost (x : Column R X) := ⨆ k, weight k * rate k (arrow x)

private lemma rate_le (x : Column R X) (k : ℤ) :
    weight k * rate k (arrow x) ≤ cost x := by
  unfold cost
  refine le_ciSup (f := fun k => weight k * rate k (arrow x))
    ⟨rank (arrow x), ?_⟩ k
  rintro _ ⟨j,rfl⟩
  exact (mul_le_of_le_one_left (rate_nonneg ..) (weight_le j)).trans (rate_le_rank ..)

lemma cost_add (x y : Column R X) : cost (x+y) ≤ cost x + cost y := by
  refine ciSup_le fun k => ?_
  rw [map_add]
  refine (mul_le_mul_of_nonneg_left (rate_add ..) (weight_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (rate_le ..) (rate_le ..)

lemma cost_comm (x y : Column R X) : cost (x-y) = cost (y-x) := by
  unfold cost
  rw [← neg_sub y x, map_neg]
  apply iSup_congr; intro k; rw [rate_neg]

lemma cost_sep (x : Column R X) (h : cost x = 0) : x = 0 := by
  rw [← mk_arrow x]
  suffices arrow x = 0 by rw [this,map_zero]
  refine hom_ext' fun i _ => ?_
  let k := X.d i + 1
  have a := rate_le x k
  rw [h, ← mul_zero (weight k), mul_le_mul_iff_right₀ (weight_pos _)] at a
  have b := (entry_le _ i).trans a
  rw [X.comp_mask_apply _ _ _ (lt_add_one (X.d i))] at b
  exact (rk_eq_zero _).mp (b.antisymm (rk_nonneg _))

instance : NormedAddCommGroup (Column R X) where
  norm := cost
  dist x y := cost (x - y)
  dist_self x := by simp [cost]
  dist_comm := cost_comm
  dist_triangle x y z := by simpa using cost_add (x-y) (y-z)
  eq_of_dist_eq_zero h := sub_eq_zero.mp (cost_sep _ h)
  dist_eq x y := by rw [add_comm, ← sub_eq_add_neg, cost_comm]

lemma rate_le_norm (x : Column R X) (k : ℤ) :
    weight k * rate k (arrow x) ≤ ‖x‖ := rate_le x k

lemma rate_uniform (k : ℤ) :
    UniformContinuous (fun x : Column R X => rate k (arrow x)) := by
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨(weight k)⁻¹, (inv_pos.mpr (weight_pos k)).le⟩)
    (fun x y => ?_)).uniformContinuous
  rw [dist_eq_norm_sub, Real.norm_eq_abs, dist_eq_norm_sub]
  have w := rate_le_norm (x-y) k
  rw [map_sub] at w
  refine le_trans ?_ ((le_inv_mul_iff₀ (weight_pos k)).mpr w)
  have a := rate_add (arrow x - arrow y) (arrow y) k
  have b := rate_add (-(arrow x - arrow y)) (arrow x) k
  rw [sub_add_cancel] at a
  rw [rate_neg, neg_sub, sub_add_cancel] at b
  rw [abs_le]
  constructor <;> linarith

lemma norm_via {ε : ℝ} (h : 0 < ε) :
    ∃ k, ∀ x : Column R X, ‖x‖ ≤ rate k (arrow x) + ε := by
  have w : Tendsto (fun j : ℤ => weight j * rk (𝟙 R)) atTop (𝓝 0) := by
    simpa [weight] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_atTop_mono (fun j : ℤ => le_max_left (j:ℝ) 0)
        tendsto_intCast_atTop_atTop)).mul_const (rk (𝟙 R))
  obtain ⟨k,w⟩ := eventually_atTop.mp (w.eventually (ge_mem_nhds h))
  refine ⟨k,fun x => ciSup_le fun j => ?_⟩
  rcases le_total j k with d|d
  · exact le_add_of_le_of_nonneg
      ((mul_le_of_le_one_left (rate_nonneg ..) (weight_le j)).trans (rate_mono _ d)) h.le
  · exact le_add_of_nonneg_of_le (rate_nonneg ..)
      ((mul_le_mul_of_nonneg_left ((rate_le_rank ..).trans (rank_bound _)) (weight_pos _).le).trans (w j d))

@[expose] def post (f : X ⟶ Y) : Column R X →+ Column R Y where
  toFun x := mk (arrow x ≫ f)
  map_zero' := by simp
  map_add' _ _ := by rw [map_add, Preadditive.add_comp, map_add]

@[expose] def pre (f : S ⟶ R) : Column R X →+ Column S X where
  toFun x := mk ((core T r).map f ≫ arrow x)
  map_zero' := by simp
  map_add' _ _ := by rw [map_add, Preadditive.comp_add, map_add]

lemma post_mk (x : (core T r).obj R ⟶ X) (f : X ⟶ Y) :
    post f (mk x) = mk (x ≫ f) := rfl

lemma pre_mk (x : (core T r).obj R ⟶ X) (f : S ⟶ R) :
    pre f (mk x) = mk ((core T r).map f ≫ x) := rfl

lemma continuous_pre (f : S ⟶ R) : Continuous (pre (X:=X) f) := by
  refine (LipschitzWith.of_dist_le_mul (K:=1) fun x y => ?_).continuous
  rw [dist_eq_norm_sub, ← map_sub, NNReal.coe_one, one_mul, dist_eq_norm_sub]
  exact ciSup_le fun k => (mul_le_mul_of_nonneg_left
    (rate_pre (arrow (x-y)) f k) (weight_pos _).le).trans (rate_le_norm ..)

lemma continuous_post (f : X ⟶ Y) : Continuous (post (R:=R) f) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero,Metric.tendsto_nhds]
  intro ε h
  have h' : 0 < ε/3 := by positivity
  obtain ⟨l,w⟩ := norm_via (R:=R) (X:=Y) h'
  obtain ⟨k,e⟩ := through (Uniform.const (I:=Unit) f) l h'
  have t := (rate_uniform (R:=R) (X:=X) k).continuous.tendsto 0
  rw [map_zero,rate_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds h')] with x (hx : rate k (arrow x) < _)
  rw [dist_zero_right]
  refine (w _).trans_lt (lt_of_le_of_lt
    (add_le_add_left (e () (arrow x)) _) ?_)
  linarith

end Column

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RCat
