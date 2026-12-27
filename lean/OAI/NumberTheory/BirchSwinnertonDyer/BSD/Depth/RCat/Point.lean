module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RCat.Peel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RCat.Column

/-!
# Rank depth points

Points with their prefix rank seminorms, total rank, and action
of rank-depth arrows.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RCat
open CategoryTheory RankCat Filter Topology UniformSpace

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
variable {T : TameSys C} [T.Law] [T.RankComplete] [T.AllObj] [T.AllMap] {r : Regime}
variable {R S A : C} {X Y Z : RCat T r}

/-- Points (columns), completed for rank on every prefix. Total
rank is not the norm for this topology; see `total`. -/
def Point (R : C) (X : RCat T r) := Completion (Column R X)

namespace Point

set_option backward.isDefEq.respectTransparency false

@[no_expose] instance : NormedAddCommGroup (Point R X) :=
  inferInstanceAs (NormedAddCommGroup (Completion (Column R X)))

instance : CompleteSpace (Point R X) :=
  inferInstanceAs (CompleteSpace (Completion (Column R X)))

/-- A column gives a point. -/
def of : ((core T r).obj R ⟶ X) →+ Point R X :=
  Completion.toCompl.comp Column.mk

private lemma of_arrow (x : Column R X) : of (Column.arrow x) = (x : Completion _) := rfl

lemma denseRange_of : DenseRange (of (X:=X) (R:=R)) :=
  Completion.denseRange_coe.mono (by rintro _ ⟨x,rfl⟩; exact ⟨_,of_arrow x⟩)

lemma of_injective : Function.Injective (of (X:=X) (R:=R)) := by
  intro x y h
  have e : Column.mk x = Column.mk y := Completion.coe_inj.mp h
  exact congrArg Column.arrow e

@[elab_as_elim]
lemma induction {p : Point R X → Prop} (x : Point R X)
    (h : IsClosed {x | p x}) (g : ∀ x, p (of x)) : p x :=
  denseRange_of.induction_on x h g

def post (f : X ⟶ Y) : Point R X →+ Point R Y :=
  (Column.post f).completion (Column.continuous_post f)

def pre (f : S ⟶ R) : Point R X →+ Point S X :=
  (Column.pre f).completion (Column.continuous_pre f)

@[fun_prop]
lemma continuous_post (f : X ⟶ Y) : Continuous (post (R:=R) f) :=
  (Column.post f).continuous_completion _

@[fun_prop]
lemma continuous_pre (f : S ⟶ R) : Continuous (pre (X:=X) f) :=
  (Column.pre f).continuous_completion _

lemma post_of (x : (core T r).obj R ⟶ X) (f : X ⟶ Y) :
    post f (of x) = of (x ≫ f) :=
  (Column.post f).completion_coe _ (Column.mk x)

lemma pre_of (x : (core T r).obj R ⟶ X) (f : S ⟶ R) :
    pre f (of x) = of ((core T r).map f ≫ x) :=
  (Column.pre f).completion_coe _ (Column.mk x)

variable (x y : Point R X)

@[simp] lemma post_id : post (𝟙 X) x = x :=
  induction x (isClosed_eq (continuous_post _) continuous_id)
    (by intro a; rw [post_of, Category.comp_id])

@[simp] lemma pre_id : pre (𝟙 R) x = x :=
  induction x (isClosed_eq (continuous_pre _) continuous_id)
    (by intro a; rw [pre_of, (core T r).map_id, Category.id_comp])

lemma post_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    post (f ≫ g) x = post g (post f x) :=
  induction x (isClosed_eq (by fun_prop) (by fun_prop))
    (by intro a; rw [post_of,post_of,post_of,Category.assoc])

lemma pre_comp (g : A ⟶ S) (f : S ⟶ R) :
    pre (g ≫ f) x = pre g (pre f x) :=
  induction x (isClosed_eq (by fun_prop) (by fun_prop))
    (by intro a; rw [pre_of,pre_of,pre_of,(core T r).map_comp,Category.assoc])

lemma pre_post (f : S ⟶ R) (g : X ⟶ Y) :
    pre f (post g x) = post g (pre f x) :=
  induction x (isClosed_eq (by fun_prop) (by fun_prop))
    (by intro a; rw [post_of, pre_of, pre_of, post_of, Category.assoc])

@[simp] lemma post_zero : post (0 : X ⟶ Y) x = 0 :=
  induction x (isClosed_eq (continuous_post _) continuous_const)
    (by intro a; rw [post_of, Limits.comp_zero, map_zero])

@[simp] lemma pre_zero : pre (0 : S ⟶ R) x = 0 :=
  induction x (isClosed_eq (continuous_pre _) continuous_const)
    (by intro a; rw [pre_of, Functor.map_zero, Limits.zero_comp, map_zero])

lemma post_add (f g : X ⟶ Y) :
    post (f+g) x = post f x + post g x :=
  induction x (isClosed_eq (continuous_post _) (by fun_prop))
    (by intro a; rw [post_of, post_of, post_of, Preadditive.comp_add, map_add])

lemma pre_add (f g : S ⟶ R) :
    pre (f+g) x = pre f x + pre g x :=
  induction x (isClosed_eq (continuous_pre _) (by fun_prop))
    (by intro a; rw [pre_of, pre_of, pre_of, Functor.map_add, Preadditive.add_comp, map_add])

@[simp] lemma post_neg (f : X ⟶ Y) : post (-f) x = - post f x :=
  eq_neg_of_add_eq_zero_left (by rw [← post_add, neg_add_cancel, post_zero])

@[simp] lemma pre_neg (f : S ⟶ R) : pre (-f) x = - pre f x :=
  eq_neg_of_add_eq_zero_left (by rw [← pre_add, neg_add_cancel, pre_zero])

lemma post_sub (f g : X ⟶ Y) : post (f-g) x = post f x - post g x := by
  rw [sub_eq_add_neg, post_add, post_neg, sub_eq_add_neg]

lemma pre_sub (f g : S ⟶ R) : pre (f-g) x = pre f x - pre g x := by
  rw [sub_eq_add_neg, pre_add, pre_neg, sub_eq_add_neg]

lemma post_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    post (∑ i ∈ s, f i) x = ∑ i ∈ s, post (f i) x :=
  map_sum (⟨⟨fun g => post g x, post_zero _⟩, post_add x⟩ :
    (X ⟶ Y) →+ Point R Y) f s

lemma pre_sum {ι : Type*} (s : Finset ι) (f : ι → (S ⟶ R)) :
    pre (∑ i ∈ s, f i) x = ∑ i ∈ s, pre (f i) x :=
  map_sum (⟨⟨fun g => pre g x, pre_zero _⟩, pre_add x⟩ :
    (S ⟶ R) →+ Point S X) f s

/-- Rank on depths < k. -/
def rate (k : ℤ) : Point R X → ℝ :=
  Completion.extension (fun x : Column R X => Column.rate k (Column.arrow x))

@[fun_prop] lemma continuous_rate (k : ℤ) : Continuous (rate (R:=R) (X:=X) k) :=
  Completion.continuous_extension

private lemma rate_of (a : (core T r).obj R ⟶ X) (k : ℤ) :
    rate k (of a) = Column.rate k a :=
  Completion.extension_coe (Column.rate_uniform k) (Column.mk a)

lemma rate_nonneg (k : ℤ) : 0 ≤ rate k x :=
  induction x (isClosed_le continuous_const (continuous_rate _))
    (by intro a; rw [rate_of]; exact Column.rate_nonneg ..)

lemma rate_bound (k : ℤ) : rate k x ≤ rk (𝟙 R) :=
  induction x (isClosed_le (continuous_rate _) continuous_const)
    (by intro a; rw [rate_of]; exact (Column.rate_le_rank ..).trans (Column.rank_bound _))

lemma rate_mono {k l : ℤ} (h : k ≤ l) : rate k x ≤ rate l x :=
  induction x (isClosed_le (continuous_rate _) (continuous_rate _))
    (by intro a; rw [rate_of,rate_of]; exact Column.rate_mono _ h)

@[simp] lemma rate_zero (k : ℤ) : rate k (0 : Point R X) = 0 := by
  rw [← map_zero of, rate_of, Column.rate_zero]

@[simp] lemma rate_neg (k : ℤ) : rate k (-x) = rate k x :=
  induction x (isClosed_eq (by fun_prop) (continuous_rate _))
    (by intro a; rw [← map_neg, rate_of, rate_of, Column.rate_neg])

lemma rate_add (k : ℤ) : rate k (x+y) ≤ rate k x + rate k y := by
  refine denseRange_of.induction_on₂ (p := fun x y => rate k (x+y) ≤ rate k x + rate k y)
    (isClosed_le (by fun_prop) (by fun_prop)) ?_ x y
  intro a b
  rw [← map_add, rate_of, rate_of, rate_of]
  exact Column.rate_add ..

lemma rate_pre (f : S ⟶ R) (k : ℤ) : rate k (pre f x) ≤ rate k x :=
  induction x (isClosed_le (by fun_prop) (continuous_rate _))
    (by intro a; rw [pre_of, rate_of, rate_of]; exact Column.rate_pre ..)

lemma through {I : Type} {f : I → (X ⟶ Y)} (u : Uniform f) (l : ℤ)
    {ε : ℝ} (h : 0 < ε) :
    ∃ k, ∀ i {R : C} (x : Point R X), rate l (post (f i) x) ≤ rate k x + ε := by
  obtain ⟨k,e⟩ := Column.through u l h
  refine ⟨k,fun i R x => induction x (isClosed_le (by fun_prop) (by fun_prop)) (fun a => ?_)⟩
  rw [post_of, rate_of, rate_of]
  exact e ..

lemma norm_via {ε : ℝ} (h : 0 < ε) :
    ∃ k, ∀ x : Point R X, ‖x‖ ≤ rate k x + ε := by
  obtain ⟨k,e⟩ := Column.norm_via (X:=X) (R:=R) h
  refine ⟨k,fun x => induction x (isClosed_le continuous_norm (by fun_prop)) (fun a => ?_)⟩
  rw [rate_of]
  change ‖(Column.mk a : Completion (Column R X))‖ ≤ _
  rw [Completion.norm_coe]
  exact e _

lemma tendsto_zero {I : Type*} {L : Filter I} {x : I → Point R X} :
    Tendsto x L (𝓝 0) ↔ ∀ k, Tendsto (fun i => rate k (x i)) L (𝓝 0) := by
  refine ⟨fun h k => by simpa [Function.comp_def] using ((continuous_rate k).tendsto 0).comp h,
    fun h => Metric.tendsto_nhds.mpr (fun ε e => ?_)⟩
  obtain ⟨k,w⟩ := norm_via (X:=X) (R:=R) (half_pos e)
  filter_upwards [(h k).eventually (gt_mem_nhds (half_pos e))] with i hi
  rw [dist_zero_right, ← add_halves ε]
  exact (w _).trans_lt (add_lt_add_left hi _)

lemma early_of {I : Type} {a : I → ((core T r).obj R ⟶ X)}
    (u : Uniform a) {ε : ℝ} (h : 0 < ε) :
    ∃ k, ∀ i, rate k (of (a i)) ≤ ε := by
  obtain ⟨k,w⟩ := Column.rate_early u h
  exact ⟨k, fun i => by rw [rate_of]; exact w i⟩

lemma early {ε : ℝ} (h : 0 < ε) : ∃ k, rate k x ≤ ε := by
  let f := fun y => rate 0 (x-y)
  have lt : f x < ε / 2 := by simpa [f] using half_pos h
  obtain ⟨a,e⟩ := denseRange_of.exists_mem_open
    (isOpen_lt (show Continuous f by unfold f; fun_prop) continuous_const) ⟨x,lt⟩
  obtain ⟨k,w⟩ := early_of (Uniform.const (I:=Unit) a) (half_pos h)
  refine ⟨min k 0, ?_⟩
  have b := rate_add (x - of a) (of a) (min k 0)
  rw [sub_add_cancel] at b
  rw [← add_halves ε]
  exact b.trans (add_le_add
    ((rate_mono _ (min_le_right ..)).trans (le_of_lt e))
    ((rate_mono _ (min_le_left ..)).trans (w ())))

/-- Rank over all prefixes. -/
def total (x : Point R X) : ℝ := ⨆ k, rate k x

lemma rate_le (k : ℤ) : rate k x ≤ total x :=
  le_ciSup (f := fun k => rate k x) ⟨_,Set.forall_mem_range.mpr (rate_bound x)⟩ k

lemma total_le {x : Point R X} {a : ℝ} : total x ≤ a ↔ ∀ k, rate k x ≤ a :=
  ⟨fun h k => (rate_le x k).trans h, ciSup_le⟩

lemma isClosed_total_le (a : ℝ) : IsClosed {x : Point R X | total x ≤ a} := by
  simp only [total_le, _root_.Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le (continuous_rate _) continuous_const

lemma norm_le : ‖x‖ ≤ total x := by
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨k,w⟩ := norm_via (X:=X) (R:=R) h
  exact (w x).trans (add_le_add_left (rate_le ..) _)

lemma total_nonneg : 0 ≤ total x := (norm_nonneg x).trans (norm_le x)

lemma total_bound : total x ≤ rk (𝟙 R) := total_le.mpr (rate_bound x)

@[simp] lemma total_zero : total (0 : Point R X) = 0 :=
  le_antisymm (total_le.mpr (by simp)) (total_nonneg _)

@[simp] lemma total_eq_zero : total x = 0 ↔ x = 0 :=
  ⟨fun h => norm_le_zero_iff.mp ((norm_le x).trans h.le), by rintro rfl; simp⟩

@[simp] lemma total_neg : total (-x) = total x := by simp [total]

lemma total_add : total (x+y) ≤ total x + total y :=
  total_le.mpr fun _ => (rate_add ..).trans (add_le_add (rate_le ..) (rate_le ..))

lemma total_post (f : X ⟶ Y) : total (post f x) ≤ total x :=
  total_le.mpr fun l => le_of_forall_pos_le_add fun ε h => by
    obtain ⟨k,w⟩ := through (Uniform.const (I:=Unit) f) l h
    exact (w () x).trans (add_le_add_left (rate_le ..) _)

lemma total_post_split (f : X ⟶ Y) [IsSplitMono f] :
    total (post f x) = total x := by
  obtain ⟨⟨s⟩⟩ := ‹IsSplitMono f›
  have h := total_post (post f x) s.retraction
  rw [← post_comp, s.id, post_id] at h
  exact (total_post ..).antisymm h

lemma total_pre (f : S ⟶ R) : total (pre f x) ≤ total x :=
  total_le.mpr fun k => (rate_pre x f k).trans (rate_le ..)

/-- Total rank on a prefix truncation is the prefix seminorm. -/
lemma total_prefix (k : ℤ) : total (post (X.mask (X.lt k)) x) = rate k x := by
  refine le_antisymm (total_le.mpr fun l => ?_) (le_trans ?_ (rate_le _ k))
  · refine induction x (isClosed_le (by fun_prop) (continuous_rate _)) ?_
    intro a
    rw [post_of, rate_of, rate_of]
    exact Column.rank_post ..
  · refine induction x (isClosed_le (continuous_rate _) (by fun_prop)) ?_
    intro a
    rw [post_of, rate_of, rate_of]
    simp [Column.rate]

lemma total_of_bounded (k : ℤ) (h : ∀ i, X.d i < k) :
    total x = rate k x := by
  have a : X.mask (X.lt k) = 𝟙 _ := ιCore_ext fun i => by
    rw [X.ιCore_mask _ (h i), Category.comp_id]
  rw [← total_prefix, a, post_id]

lemma continuous_total (h : ∃ k, ∀ i, X.d i < k) :
    Continuous (total (R:=R) (X:=X)) := by
  obtain ⟨k,h⟩ := h
  rw [show (total (R:=R) (X:=X)) = rate k from funext fun x => total_of_bounded x k h]
  exact continuous_rate _

lemma total_of_core (f : R ⟶ A) : total (of ((core T r).map f)) = rk f := by
  rw [total_of_bounded _ 1 (fun _ => Int.zero_lt_one), rate_of, Column.rate,
    (comp_mask_eq_self_iff ..).mpr _, Column.rank_core]
  exact fun _ _ _ => Int.zero_lt_one

lemma total_pre_rk (f : S ⟶ R) : total (pre f x) ≤ rk f := by
  refine induction x ((isClosed_total_le _).preimage (continuous_pre _)) (fun a => ?_)
  rw [pre_of, ← post_of, ← total_of_core (T:=T) (r:=r)]
  exact total_post ..

lemma tendsto_prefix :
    Tendsto (fun k => post (X.mask (X.lt k)) x) atTop (𝓝 x) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero]
  intro l
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop l] with k hk
  rw [← total_prefix, map_sub, ← post_comp,
    mask_comp_of_ge _ _ _ (fun _ h => lt_of_lt_of_le h hk), sub_self,total_zero]

lemma tendsto_early :
    Tendsto (fun k => post (X.mask (X.lt k)) x) atBot (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε h => ?_
  obtain ⟨k,e⟩ := early x (half_pos h)
  filter_upwards [eventually_le_atBot k] with l hl
  rw [dist_zero_right]
  refine (norm_le _).trans_lt ?_
  rw [total_prefix]
  exact ((rate_mono _ hl).trans e).trans_lt (half_lt_self h)

lemma tendsto_middle (l : ℤ) :
    Tendsto (fun k => post (X.mask (X.mid k l)) x) atBot
      (𝓝 (post (X.mask (X.lt l)) x)) := by
  have h := (tendsto_const_nhds (x:=post (X.mask (X.lt l)) x)).sub (tendsto_early x)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_le_atBot l] with k hk
  rw [← X.head_middle_add hk, post_add, add_sub_cancel_left]

omit [T.AllObj] [T.AllMap] in
private lemma finite_mask (p : X.ι → Prop) [Fintype (Subtype p)] :
    X.mask p = ∑ i : Subtype p, X.πCore i ≫ X.ιCore i := by
  classical
  apply ιCore_ext
  intro i
  rw [Preadditive.comp_sum]
  by_cases h : p i
  · rw [Finset.sum_eq_single (⟨i,h⟩ : Subtype p)]
    · rw [X.ιCore_mask _ h]
      simp
    · intro j _ n
      rw [ιCore_πCore_ne_assoc (fun e => n (Subtype.ext e.symm)), Limits.zero_comp]
    · simp
  · rw [X.ιCore_mask_zero _ h, Finset.sum_eq_zero]
    intro j _
    rw [ιCore_πCore_ne_assoc, Limits.zero_comp]
    rintro rfl

    exact h j.property

private lemma build {P : Point R X → Prop}
    (c : IsClosed {x | P x}) (z : P 0)
    (a : ∀ u v, P u → P v → P (u+v))
    (h : ∀ i, P (post (X.ιCore i) (post (X.πCore i) x))) : P x := by
  classical
  refine c.mem_of_tendsto (tendsto_prefix x) (.of_forall fun l =>
    c.mem_of_tendsto (tendsto_middle x l) (.of_forall fun k => ?_))
  change P (post _ x)
  have : Finite (Subtype (X.mid k l)) := X.finite_middle k l
  let := Fintype.ofFinite (Subtype (X.mid k l))
  rw [finite_mask, post_sum]
  exact Finset.sum_induction _ P a z (fun _ _ => by rw [post_comp]; exact h _)

lemma ext {x y : Point R X} (h : ∀ i, post (X.πCore i) x = post (X.πCore i) y) :
    x = y := by
  rw [← sub_eq_zero]
  refine build (P := (· = 0)) _ (isClosed_eq continuous_id continuous_const) rfl
    (by rintro _ _ rfl rfl; simp) (fun i => ?_)
  rw [map_sub, h, sub_self, map_zero]

/-- Coordinate generators suffice for additive, closed P. -/
lemma span {P : Point R X → Prop} (c : IsClosed {x | P x}) (z : P 0)
    (a : ∀ u v, P u → P v → P (u+v))
    (h : ∀ i f, P (of ((core T r).map f ≫ X.ιCore i))) : P x := by
  refine build x c z a (fun i => ?_)
  generalize post (X.πCore i) x = y

  refine induction y (c.preimage (continuous_post _)) (fun g => ?_)
  rw [post_of, ← (core T r).map_preimage g]
  exact h _ _

/-- Detecting equality of depth arrows by action. -/
lemma post_ext {f g : X ⟶ Y} (h : ∀ {R : C} (x : Point R X), post f x = post g x) :
    f = g :=
  ιCore_ext fun i => of_injective (by rw [← post_of, ← post_of]; exact h _)

/-- To get density it suffices to realize generators through
each prefix. -/
lemma span_prefix {P : Point R X → Prop} (c : IsClosed {x | P x}) (z : P 0)
    (a : ∀ u v, P u → P v → P (u+v))
    (h : ∀ i f (k : ℤ), ∃ y, P y ∧
      rate k (y - of ((core T r).map f ≫ X.ιCore i)) = 0) : P x := by
  refine span x c z a (fun i f => ?_)
  choose y hy e using h i f
  refine c.mem_of_tendsto (b := atTop) (f:=y) ?_ (.of_forall hy)
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero]
  intro k
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with l hl
  exact (rate_nonneg ..).antisymm ((rate_mono _ hl).trans (e l).le)
lemma rate_zero_iff (k : ℤ) : rate k x = 0 ↔ post (X.mask (X.lt k)) x = 0 := by
  rw [← total_prefix,total_eq_zero]

lemma rate_sub_zero_iff (k : ℤ) :
    rate k (x-y) = 0 ↔ post (X.mask (X.lt k)) x = post (X.mask (X.lt k)) y := by
  rw [rate_zero_iff,map_sub,sub_eq_zero]

lemma rate_zero_tail {k : ℤ} (h : rate k x = 0) : post (X.mask (X.ge k)) x = x := by
  rw [rate_zero_iff] at h
  rw [← add_zero (post _ x), ← h,← post_add, X.tail_head_add,post_id]

lemma rate_post {k l} {f : X ⟶ Y} (h : f.mat.Allows k l) :
    rate l (post f x) ≤ rate k x := by
  have e : X.mask (X.lt k) ≫ f ≫ Y.mask (Y.lt l) = f ≫ Y.mask (Y.lt l) := by
    nth_rw 2 [← Category.id_comp (f ≫ _)]
    rw [← X.tail_head_add k,
      Preadditive.add_comp,(allows_iff_mask_zero f).mp h, zero_add]
  rw [← total_prefix,← post_comp,← e,post_comp, ← total_prefix]
  exact total_post ..

end Point
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RCat
