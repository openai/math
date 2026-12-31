module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Rim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Ramp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Vessel

/-!
# Pixel: quantitative stencil stock

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


variable {B : Type} [Fintype B]

def StepBy (l : LieQuotient K) (x y : TimeGroup K) (X : LieAlg l.G) : Prop :=
  l.proj (x.2⁻¹ * y.2) = LieAlg.exp X ∨ l.proj (y.2 * x.2⁻¹) = LieAlg.exp X

variable (K B) in
structure Stock extends Gauge where
  P : Profile K
  l : LieQuotient K
  A : ℝ
  bound : Bound l A A T P
  f : TimeGroup K → B → ℝ
  cont : Continuous f
  cost : Fintype.card B * (P.mass + P.moment) ≤ exp T
  rate (x y : TimeGroup K) (X : LieAlg l.G) : StepBy l x y X → 0 < P x → 0 < P y →
    dist (f x) (f y) ≤ exp T * (|x.1.toAdd - y.1.toAdd| + ‖X‖)

namespace Stock

variable (s : Stock K B)

/-- Only nonempty strict bins count as labels. -/
abbrev Bin (u : ℝ) :=
  {k : B → ℤ // ∃ x, 0 < s.P x ∧ dist (s.f x) (peg s.w u k) < s.w}

lemma finite (u) :
    Set.Finite {k : B → ℤ | ∃ x, 0 < s.P x ∧ dist (s.f x) (peg s.w u k) < s.w} := by
  obtain ⟨C,hC⟩ := s.P.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    s.cont.continuousOn
  apply (peg_finite s.w_pos u (C + s.w)).subset
  rintro k ⟨x,hx,d⟩
  rw [mem_ofPred]
  have h := hC x (subset_tsupport _ hx.ne')
  calc
    _ = dist 0 (peg s.w u k) := (dist_zero_left _).symm
    _ ≤ dist 0 (s.f x) + dist (s.f x) _ := dist_triangle ..
    _ ≤ _ := by rw [dist_zero_left]; exact add_le_add h d.le

instance (u) : Fintype (s.Bin u) := (s.finite u).fintype

variable {u : ℝ} (i : s.Bin u)

def tag := i.prop.choose

def depth (x) := dist (s.f x) (peg s.w u i.val)

lemma tag_pos : 0 < s.P (s.tag i) := i.prop.choose_spec.1
lemma tag_depth : s.depth i (s.tag i) < s.w := i.prop.choose_spec.2

lemma depth_cont : Continuous (s.depth i) := s.cont.dist continuous_const

def ink (n : ℕ) : Profile K where
  toFun x := s.ramp n (s.depth i x) * s.P x
  isSignal := s.P.isSignal.continuous_mul ((s.ramp_cont n).comp (s.depth_cont i))
  nonneg x := mul_nonneg (s.ramp_nn ..) (s.P.nonneg x)

lemma ink_apply (n x) : s.ink i n x = s.ramp n (s.depth i x) * s.P x := rfl

lemma ink_le (n) : s.ink i n ≤ s.P :=
  fun x => mul_le_of_le_one_left (s.P.nonneg x) (s.ramp_le ..)

lemma ink_mono : Monotone (s.ink i) :=
  fun _ _ h x => mul_le_mul_of_nonneg_right (s.ramp_mono _ h) (s.P.nonneg x)

lemma ink_depth {n x} (h : 0 < s.ink i n x) : s.depth i x < s.w - s.r n :=
  (s.ramp_pos ..).mp (pos_of_mul_pos_left h (s.P.nonneg _))

lemma ink_bound (n) : Bound s.l s.A s.A (s.L n) (s.ink i n) where
  height_nonneg := s.bound.height_nonneg
  one_le_lip := s.L_one n
  height x := (s.ink_le i n x).trans (s.bound.height x)
  one_le := s.bound.one_le
  region x h := s.bound.region x (h.trans_le (s.ink_le i n x))
  lip x y X h := by
    rw [abs_sub_comm]
    apply s.ink_lip n (by positivity) (s.P.nonneg _) (s.P.nonneg _) (s.bound.height _)
    · rw [abs_sub_comm]; exact s.bound.lip _ _ _ h
    · intro a b
      apply (abs_dist_sub_le ..).trans
      have st : StepBy s.l x (x*y) X := Or.inl (by simpa)
      simpa using s.rate _ _ X st a b

lemma ink_close {x n} (h : 0 < s.ink i n x) :
    dist (s.f x) (s.f (s.tag i)) ≤ s.err / 2 := by
  apply (dist_triangle_right _ _ (peg s.w u i.val)).trans
  change s.depth i x + s.depth i (s.tag i) ≤ _
  have e : s.err / 2 = 2*s.w := by unfold Gauge.w; ring
  linarith [s.ink_depth i h,s.tag_depth i,s.r_pos n]

lemma ink_support {x n} (h : x ∈ tsupport (s.ink i n)) :
    s.depth i x ≤ s.w - s.r n := by
  exact (closure_minimal (s := Function.support (s.ink i n))
    (fun y hy => (s.ink_depth i ((s.ink i n).nonneg_apply y |>.lt_of_ne
      (Ne.symm hy))).le)
    (isClosed_le (s.depth_cont i) continuous_const)) h

variable {i} {j : s.Bin u}

lemma depth_gap (ne : i ≠ j) (x y) :
    2*s.w ≤ s.depth i x + dist (s.f x) (s.f y) + s.depth j y := by
  apply (peg_spacing s.w_pos u (show i.val ≠ j.val from
    fun h => ne (Subtype.ext h))).trans
  rw [depth,dist_comm (s.f x)]
  exact (dist_triangle _ (s.f y) _).trans
    (add_le_add (dist_triangle _ (s.f x) _) le_rfl)

lemma ink_gap (ne : i ≠ j) {n x y}
    (a : 0 < s.ink i n x) (b : 0 < s.ink j n y) :
    s.r n ≤ dist (s.f x) (s.f y) := by
  linarith [s.depth_gap ne x y, s.ink_depth i a, s.ink_depth j b, s.r_pos n]

lemma ink_disjoint (ne : i ≠ j) (n) :
    Disjoint (tsupport (s.ink i n)) (tsupport (s.ink j n)) := by
  refine Set.disjoint_left.mpr fun x a b => ?_
  have := s.depth_gap ne x x
  rw [dist_self] at this
  linarith [s.ink_support i a, s.ink_support j b, s.r_pos n]

lemma ink_dry (ne : i ≠ j) (n) : Dry (s.ink i n) (s.ink j n) :=
  fun _ a b => Set.disjoint_left.mp (s.ink_disjoint ne n)
    (subset_tsupport _ a.ne') (subset_tsupport _ b.ne')

end Stock

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
