module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Plates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Config
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Program
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PackPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

/-! # An absolute choice of radii, tier depending on the coefficient -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4

namespace Basin
variable (B : Basin)

/-- Reserved axes (before horizontal trivializations). -/
def park : Set ℝ := insert B.spare (Set.range B.axis)

lemma range_park : Set.range B.axis ⊆ B.park := Set.subset_insert _ _

lemma spare_park : B.spare ∈ B.park := Set.mem_insert _ _

lemma axis_park (n) : B.axis n ∈ B.park := B.range_park ⟨_,rfl⟩

lemma park_countable : B.park.Countable :=
  (Set.countable_range _).insert _

lemma park_axes : B.park ⊆ B.model.axes :=
  Set.insert_subset B.spare_live B.range_axis_subset

/-- Pool for horizontal trivialization at the compact port. -/
def pool : Pool B.toContext :=
  B.choice

lemma pool_free : Disjoint B.pool.active B.park :=
  B.choice_free

/-- Auxiliary pool, for constructing the low-frequency contraction. -/
def poolAux : Pool B.toContext :=
  (Pool.exists_disjoint _ (B.park_countable.union B.pool.countable_active)).choose

lemma poolAux_free_joint : Disjoint B.poolAux.active (B.park ∪ B.pool.active) :=
  (Pool.exists_disjoint _ (B.park_countable.union B.pool.countable_active)).choose_spec.mono_left
    B.poolAux.active_subset_supp

lemma poolAux_free : Disjoint B.poolAux.active B.park :=
  B.poolAux_free_joint.mono_right Set.subset_union_left

lemma pool_disjoint : Disjoint B.pool.active B.poolAux.active :=
  (B.poolAux_free_joint.mono_right Set.subset_union_right).symm

end Basin

namespace Rec
open P3.Stars Rect Filter Rope

def High (w : Window) (z : ℝ) : Prop :=
  Spoke.height (fun _ => w) < Real.exp z

lemma eventually_high (S : Set Window) (h : S.Finite) :
    ∀ᶠ z in atTop, ∀ w ∈ S, High w z :=
  h.eventually_all.mpr fun _ _ => Real.tendsto_exp_atTop.eventually (eventually_gt_atTop _)

lemma High.le {w z} (h : High w z) (x : ℝ) :
    Real.exp x * w x < Real.exp z :=
  lt_of_le_of_lt ((Spoke.Valid.const w).le_height 1 x) h

lemma thin_of_high {s : Scene} {z}
    (h : ∀ i, s.Leaf i → High (s.wind i ()) z) : Thin s z :=
  fun i hi => (h i hi).le

structure Raised (z : ℝ) : Prop where
  large : 300*T₀ ≤ z
  quality : ∃ S c, S.Finite ∧ (program P₀).FineAt 0 S c ∧ ∀ w ∈ S, High w z
  one : High (P₀.window 1) z

lemma exists_raised : ∃ z, Raised z := by
  obtain ⟨S,c,fin,f⟩ := program_quality P₀ 0
  apply Filter.Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop (300*T₀), eventually_high _ fin,
    eventually_high _ (Set.finite_singleton (P₀.window 1))]
  exact fun _ h g x => ⟨h, ⟨_,_,fin,f,g⟩, x _ rfl⟩

def jetty := exists_raised.choose

theorem raised : Raised jetty := exists_raised.choose_spec

theorem jetty_pos : 0 < jetty := lt_of_lt_of_le (by have := T₀_pos; positivity) raised.large

@[instance_reducible] def r₀ : Radii where
  T := T₀
  o := jetty + 7*T₀
  large := by linarith [T₀_large]

@[simp] theorem r₀_T : r₀.T = T₀ := rfl

theorem r₀_o : r₀.o = jetty + 7*T₀ := rfl

/-- Inequalities among the absolute recurrence radii. -/
macro "radii₀" : tactic =>
  `(tactic| (have := raised.large
             have := T₀_large
             simp only [Radii.z,Radii.φ,Radii.ν,Radii.a,Radii.ell,
               r₀_o,r₀_T,P₀.T_eq] at *
             linarith))

lemma endpoint_support (k) :
    tsupport (P₀.window k : ℝ → ℝ) ⊆ Set.Icc (-0.1) (T₀+0.1) :=
  closure_minimal (fun x hx =>
    Set.Ioo_subset_Icc_self ((P₀.window_pos k x).mp
      (lt_of_le_of_ne ((P₀.window k).nonneg x) (Ne.symm hx))))
    isClosed_Icc

/-- Generous frequency margin for the probe stars. -/
lemma endpoint_clear {s : Scene}
    (h : ∀ i, s.Leaf i → s.wind i () = P₀.window 1) :
    Clear (fun _ => 100*T₀) s r₀.z where
  le := by radii₀
  thin := (thin_of_high (z := jetty) fun i hi => by rw [h i hi]; exact raised.one).mono
    (by radii₀)
  leaf i hi x hx := by
    rw [h i hi] at hx
    have := (endpoint_support _ hx).2
    radii₀

/-- Low-frequency block used in the repair. -/
abbrev lakeBed : Slab := ⟨r₀.φ, r₀.ν⟩

/-- A super-star window, needed to read the whole sounder cell, outside rope
test vocabulary (still inside the basin rim). It agrees with the probe at
depth k on the whole endpoint zone. -/
def broadPane (k : ℕ) : Window :=
  P₀.withCut k (.plateau (-(23*T₀)) (23*T₀) 1)

lemma broadPane_eq (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (-(23*T₀)) (23*T₀)) :
    broadPane k s = P₀.plane k s :=
  P₀.eq_plateau k zero_lt_one hs

lemma window_broadPane (k : ℕ) : P₀.window k ≤ broadPane k := by
  intro s
  obtain h|h := le_or_gt (P₀.window k s) 0
  · exact h.trans ((broadPane k).nonneg _)
  obtain ⟨ha,hb⟩ := (P₀.window_pos k s).mp h
  rw [broadPane_eq k (by constructor <;> radii₀)]
  exact P₀.window_le k s

structure Deep (h : ℕ) (k : ℕ) : Prop where
  one : 1 ≤ k
  cover :
    ∀ u ∈ Set.Icc r₀.φ r₀.ell,
      ∀ v ∈ Set.Icc r₀.φ r₀.ell, 2 * (h:ℝ) * Real.exp v < broadPane k (u-v)

lemma exists_deep (h) : ∃ k, Deep h k := by
  have z : Tendsto width atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)).const_mul_atTop
      (by norm_num : (0:ℝ)<10)
  have z' : Tendsto (fun k => width k * Real.exp (-(23*T₀))) atTop atTop :=
    z.atTop_mul_const (Real.exp_pos _)
  apply Filter.Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 1,
    z'.eventually (eventually_gt_atTop (4 * (h:ℝ) * Real.exp r₀.ell))]
  intro k hk w
  refine ⟨hk, fun u ⟨hu,hu'⟩ v ⟨hv,hv'⟩ => ?_⟩
  rw [broadPane_eq k (by constructor <;> radii₀), Config.plane,P₀.scale_eq]
  have l : width k * Real.exp (-(23*T₀)) ≤ width k * Real.exp (-(u-v)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by radii₀)) (width_pos _).le
  linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv')
    (show (0:ℝ) ≤ h by positivity)]

/-- Delay for the Spot projection to front faces. -/
def tier (Y : Primary) := (exists_deep Y.height).choose

theorem deep (Y : Primary) : Deep Y.height (tier Y) := (exists_deep Y.height).choose_spec

theorem tier_congr {Y Z : Primary} (h : Y.height = Z.height) : tier Y = tier Z :=
  congrArg (fun t => (exists_deep t).choose) h

/-- Narrow interval in which to detect horizontal input. -/
abbrev iris : Slab := ⟨r₀.φ, r₀.φ + Real.log 2⟩

theorem iris_lt : iris.lo < iris.hi :=
  lt_add_of_pos_right _ (Real.log_pos (by norm_num))

theorem iris_length : Real.exp iris.hi - Real.exp iris.lo = Real.exp r₀.φ := by
  change Real.exp (_ + Real.log 2) - Real.exp r₀.φ = _
  rw [Real.exp_add, Real.exp_log (by norm_num)]
  ring

theorem b_lt_iris : b₀ < Real.exp iris.hi - Real.exp iris.lo := by
  rw [iris_length]
  unfold b₀
  exact lt_of_lt_of_le (by radii₀) (Real.add_one_le_exp _)

theorem lake_iris : lakeBed ≤ iris := by
  refine ⟨le_rfl, ?_⟩
  change r₀.φ + Real.log 2 ≤ r₀.ν
  have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  radii₀

end Rec
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
