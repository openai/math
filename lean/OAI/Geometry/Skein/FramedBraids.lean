import OAI.Geometry.Skein.Projection.ColoredDegree

/-!
Smooth disjoint strand graphs form a framed braid, and two framed curves that agree near a fiber can
be spliced there.
-/

namespace OAI.Geometry.Skein.TangleWord

noncomputable section
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

variable {a b c x : ℝ} {f : ℝ→ℝ}
open Real

structure SmoothRamp (f : ℝ→ℝ) (a b c : ℝ) : Prop where
  left_lt_mid : a < c
  mid_lt_right : c < b
  smooth : ContDiff ℝ ∞ f
  mem_unitInterval x : f x ∈ Icc (0 : ℝ) 1
  deriv_pos : 0 < deriv f c
  eq_half : f c = 1/2
  lt_half x (m : x < c) : f x < 1/2
  half_lt x (m : c < x) : 1/2 < f x
  eventually_zero x (m : x ≤ a) : f=ᶠ[𝓝 x] fun _ => 0
  eventually_one x (m : b ≤ x) : f=ᶠ[𝓝 x] fun _ => 1

private lemma expNegInvGlue_lt {u v : ℝ} (m : u < v) (h : 0 < v) :
    expNegInvGlue u < expNegInvGlue v := by
  rcases le_or_gt u 0 with l|l
  · rw [expNegInvGlue.zero_of_nonpos l]; exact expNegInvGlue.pos_of_pos h
  simp only [expNegInvGlue, ite_eq_right (not_le.mpr l), ite_eq_right (not_le.mpr h), exp_lt_exp,
     neg_lt_neg_iff]; gcongr

private lemma smoothTransition_lt_half (h : x < 1/2) : smoothTransition x < 1/2 := by
  rw [smoothTransition, div_lt_iff₀ (smoothTransition.pos_denom x)]
  linarith [expNegInvGlue_lt (show x < 1-x by linarith) (by linarith)]

private lemma half_lt_smoothTransition (h : 1/2 < x) : 1/2 < smoothTransition x := by
  rw [smoothTransition, lt_div_iff₀ (smoothTransition.pos_denom x)]
  linarith [expNegInvGlue_lt (show 1-x < x by linarith) (by linarith)]

private lemma hasDerivAt_smoothTransition_half : HasDerivAt smoothTransition 2 (1/2) := by
  let u := (1 : ℝ)/2
  have h (x) : HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have e := (h u).div ((h u).add ((h (1-u)).comp u ((hasDerivAt_id' u).const_sub 1)))
      (smoothTransition.pos_denom u).ne'
  refine (Eq.mp (congrArg (fun x => HasDerivAt smoothTransition x u) ?_) e)
  have g := expNegInvGlue.pos_of_pos (x := 1/2) (by norm_num)
  norm_num only [Pi.add_apply, comp_apply, u, show (1 : ℝ)-1/2 = 1/2 by norm_num]
  field_simp; ring

lemma exists_smoothRamp (m : a < b) : ∃ c f, SmoothRamp f a b c := by
  let d := b-a; have z : 0 < d := sub_pos.mpr m
  let c := (a+b)/2
  have p : c-a=d/2 := by unfold c d; ring
  have q : b-c=d/2 := by unfold c d; ring
  let w (x : ℝ) := (x-c)/d * 2 + 1/2
  have k : w c=1/2 := by simp [w]
  have s : StrictMono w := by intro i j m; unfold w; gcongr
  have h : w a=(-1:ℝ)/2 := by unfold w; rw [←neg_sub (a:=c), p]; field_simp; ring
  have l : w b=3/2 := by unfold w; rw [q]; field_simp; ring
  refine ⟨c, smoothTransition ∘ w,
      (sub_pos.mp (by linarith)), (sub_pos.mp (by linarith)), by unfold w;fun_prop,
      fun x => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, ?_, ?_,
      fun x i => smoothTransition_lt_half ((s i).trans_eq k), fun x i => half_lt_smoothTransition (k ▸ s i),
      fun x X => ?_, fun x X => ?_⟩
  · have u : HasDerivAt w (d⁻¹ * 2) c := by
      simpa [w, one_div] using (((((hasDerivAt_id' c).sub_const c).div_const d).mul_const
            2).add_const (1/2 : ℝ))
    rw [((show HasDerivAt smoothTransition 2 (w c) from k.symm ▸
            hasDerivAt_smoothTransition_half).comp c u).deriv]
    positivity
  · simp only [Function.comp_apply, k, smoothTransition, show (1 : ℝ)-1/2 = 1/2 by norm_num]
    have m := expNegInvGlue.pos_of_pos (x := 1/2) (by norm_num)
    field_simp; ring
  · exact ( (show ContinuousAt w x by unfold w; fun_prop).eventually_lt continuousAt_const
      (show w x < 0 from lt_of_le_of_lt ((s.monotone X).trans_eq h) (by norm_num))).mono fun _ z=>
      smoothTransition.zero_of_nonpos z.le
  exact (continuousAt_const.eventually_lt (show ContinuousAt w x by unfold w;fun_prop)
      (show 1 < w x from lt_of_lt_of_le (show 1 < w b by rw [l]; norm_num) (s.monotone X))).mono fun _ z=>
    smoothTransition.one_of_one_le z.le

end

end OAI.Geometry.Skein.TangleWord

/-! Transfer by equality of picture and conormal in strips. -/

namespace OAI.Geometry.Skein.TangleWord

noncomputable section
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open Projection Lee.Diagram
variable {L M N : FramedCurve} {w : Space} {a b c x : ℝ} {A B : OrientedBoundary}
    {y : Word A B} {f : Space → Bool}

structure AgreeAt (L M : FramedCurve) (v : Space) : Prop where
  mem_iff : v ∈ L.support ↔ v ∈ M.support
  conormal_eq : L.conormal v = M.conormal v

lemma AgreeAt.symm (h : AgreeAt L M w) : AgreeAt M L w := ⟨h.mem_iff.symm, h.conormal_eq.symm⟩

lemma AgreeAt.trans (h : AgreeAt L M w) (k : AgreeAt M N w) : AgreeAt L N w :=
  ⟨h.mem_iff.trans k.mem_iff, h.conormal_eq.trans k.conormal_eq⟩

abbrev AgreeNear (L M : FramedCurve) (w : Space) := ∀ᶠ z in 𝓝 w, AgreeAt L M z

lemma AgreeNear.regularAt (h : AgreeNear L M w) (m : FramedLocus.RegularAt
      (fun _ : ℝ => framedSurface L) 0 w) :
    FramedLocus.RegularAt (fun _ : ℝ => framedSurface M) 0 w := by
  have t := h.self_of_nhds
  have q := (continuousAt_snd (p := ((0 : ℝ), w))).eventually h
  constructor
  · intro i
    filter_upwards [m.away (mt t.mem_iff.mp i), q] with x u k
    exact mt k.mem_iff.mpr u
  · exact fun i => show Surjective (M.conormal w) from t.conormal_eq ▸
      (show Surjective (L.conormal w) from m.rank (t.mem_iff.mpr i))
  intro i; obtain ⟨g, u, v, s⟩ := m.form (t.mem_iff.mpr i)
  exact ⟨g, u, (v.and q).mono (fun _ j => j.2.mem_iff.symm.trans j.1),
     (s.and q).mono (fun _ j h => (j.1 (j.2.mem_iff.mpr h)).trans j.2.conormal_eq)⟩

lemma AgreeNear.simpleFold (h : AgreeNear L M w) (m : L.simpleFold w) : M.simpleFold w := by
  obtain ⟨g, u, v, q⟩ := m
  exact ⟨g, u, (v.and h).mono (fun _ j h => (j.1 (j.2.mem_iff.mpr h)).trans
      (congrArg vx j.2.conormal_eq)), h.self_of_nhds.conormal_eq ▸ q⟩

abbrev AgreeOnFiber (L M : FramedCurve) (x : ℝ) := ∀ w : TransversePlane, AgreeAt L M (x, w)

abbrev AgreeNearFiber (L M : FramedCurve) (x : ℝ) := ∀ᶠ z in 𝓝 x, AgreeOnFiber L M z

abbrev AgreeOnStrip (L M : FramedCurve) (a b : ℝ) := ∀ x ∈ Icc a b, AgreeOnFiber L M x

lemma AgreeNear.of_agreeNearFiber {w} (h : AgreeNearFiber L M w.1) : AgreeNear L M w :=
  (continuousAt_fst.eventually h).mono fun w i => i w.2

lemma AgreeOnFiber.points_eq (h : AgreeOnFiber L M x) : L.curve.fiber x = M.curve.fiber x :=
  Set.ext fun z => (h z).mem_iff

lemma AgreeNearFiber.genericAt (h : AgreeNearFiber L M x) (m : L.GenericAt x) : M.GenericAt x := by
  have t := h.self_of_nhds
  have y (z) : M.slope (x,z)=L.slope (x,z) := by unfold FramedCurve.slope;rw [(t z).conormal_eq]
  constructor
  · intro v p n
    obtain ⟨s, u, q, k⟩ := m.fold v ((t v).mem_iff.mpr p) ((t v).conormal_eq ▸ n)
    refine ⟨(t v).conormal_eq ▸ s, (AgreeNear.of_agreeNearFiber (w := (x, v)) h).simpleFold u,
        fun w e a =>
       (t w).conormal_eq ▸ q w ((t w).mem_iff.mpr e) a, ?_⟩
    unfold FramedCurve.separated FramedCurve.fiber at *; rw [← t.points_eq]; exact k
  intro i j b e v o; rw [y, y]
  have p := m.crossing _ _ ((t i).mem_iff.mpr b) ((t j).mem_iff.mpr e) v o
  exact ⟨p.1, fun u k y z w m p' => p.2 u ((t u).mem_iff.mpr k) y z w ((t w).mem_iff.mpr m) p'⟩

lemma AgreeOnFiber.sorted {p} (h : AgreeOnFiber L M a) (g : OrderedFiber L.curve a A p) :
    OrderedFiber M.curve a A p where
  range_eq_fiber := h.points_eq.symm.trans g.range_eq_fiber
  strictMono_y := g.strictMono_y
  directions i := Eq.trans (congrArg (fun m => signOption (vx m)) (h (p i)).conormal_eq.symm) (g.directions _)

def transportStrandGraphs (h : ∀ x ∈ uIcc a c, AgreeOnFiber L M x)
    (g : StrandGraphs L.curve a c A) :
    StrandGraphs M.curve a c A where
  graph := g.graph
  ne := g.ne
  continuousOn := g.continuousOn
  limit_mem i := (h c right_mem_uIcc _).mem_iff.mp (g.limit_mem i)
  sorted x m e := (h x m).sorted (g.sorted x m e)

lemma transport_elementaryStrip (h : AgreeOnStrip L M a b) (g : ElementaryStrip L.curve a b y) :
    ElementaryStrip M.curve a b y := by
  cases g with
  | regularStrip f =>
    exact .regularStrip ⟨transportStrandGraphs (fun _ v => h _ (uIcc_of_lt f.lt ▸ v))
        f.toStrandGraphs, f.lt,
      (h b (right_mem_Icc.mpr f.lt.le)).sorted f.sorted_right⟩
  | @box _ c f s t =>
    have x : AgreeOnFiber L M c := h c ⟨f.lower.le, f.upper.le⟩
    let p : SingularFiber M.curve a c b _ _ := { -- Projection ranges literal.
      lower := f.lower
      upper := f.upper
      left := transportStrandGraphs (fun i v=> h i <| Icc_subset_Icc le_rfl f.upper.le (uIcc_of_lt f.lower ▸ v)) f.left
      right := transportStrandGraphs (fun i v=> h i <| Icc_subset_Icc f.lower.le le_rfl <|
          uIcc_of_gt f.upper ▸ v) f.right
      singular := fun ⟨A, y, u⟩ => f.singular ⟨_, _, AgreeOnFiber.sorted (fun w => (x w).symm) u⟩ }
    apply ElementaryStrip.box p
    cases s with
    | cup i o w u => exact ⟨x.points_eq.symm.trans (FoldLimits.fiber_eq_range t),FoldLimits.eq_off_fold (f:=f.left) t,
        FoldLimits.fold (g := f.right) t, FoldLimits.unique_pair t⟩
    | cap i o w u => exact ⟨x.points_eq.symm.trans (FoldLimits.fiber_eq_range t),FoldLimits.eq_off_fold (f:=f.right) t,
        FoldLimits.fold (g := f.left) t, FoldLimits.unique_pair t⟩
    | cross i o w d u => exact ⟨x.points_eq.symm.trans (CrossingLimits.fiber_eq_range t),CrossingLimits.inj (f:=f.left) t,CrossingLimits.eq_swap (f:=f.left) t,CrossingLimits.eq_y (f:=f.left) t,CrossingLimits.depth_order (f:=f.left) t⟩

lemma transport_reading {j} (h : AgreeOnStrip L M a b) (g : ReadsStates L.curve f a b y j) :
    ReadsMovie M.curve a b y := by
  induction g with
  | box m => exact (transport_elementaryStrip h m).reads
  | chain p q u v =>
    exact ReadsMovie.append (u fun x i => h x (Icc_subset_Icc le_rfl q.ends.1.le i))
      (v fun x i => h x (Icc_subset_Icc p.ends.1.le le_rfl i))

end

end OAI.Geometry.Skein.TangleWord

namespace OAI.Geometry.Skein.TangleWord

noncomputable section
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open Projection Lee.Diagram
variable {n : ℕ} {ι : Type}
    {L M N : FramedCurve} {v : Space} {a b c x : ℝ} {A B C : OrientedBoundary}
      {s : Space→TransversePlane}

structure IsRegular (L : FramedCurve) : Prop where
  regularAt (v : Space) : FramedLocus.RegularAt (fun _ : ℝ => framedSurface L) 0 v
  zeroOffSupport : L.ZeroOffSupport

/-- Horizontal-by-x concatenation. -/
def splice (L M : FramedCurve) (x : ℝ) : FramedCurve where
  support := {v| if v.1<x then v∈L.support else v∈M.support}
  conormal v := if v.1 < x then L.conormal v else M.conormal v

lemma agreeOnFiber_splice_left (L M) (h : a < x) : AgreeOnFiber L (splice L M x) a :=
  fun _ => ⟨by simp [splice, h], by simp [splice, h]⟩

lemma agreeOnFiber_splice_right (L M) (h : x ≤ b) : AgreeOnFiber M (splice L M x) b :=
  fun _ => ⟨by simp [splice, h.not_gt], by simp [splice, h.not_gt]⟩

lemma agreeNearFiber_splice_left (h : AgreeNearFiber L M x) (p : a ≤ x) :
    AgreeNearFiber L (splice L M x) a := by
  rcases eq_or_lt_of_le p with rfl | l
  · exact h.mono fun z b => if h : z < a then agreeOnFiber_splice_left L M h else
      fun u => (b u).trans (agreeOnFiber_splice_right L M (le_of_not_gt h) u)
  exact (eventually_lt_nhds l).mono fun _ j => agreeOnFiber_splice_left L M j

lemma agreeNearFiber_splice_right (h : AgreeNearFiber L M x) (p : x ≤ a) :
    AgreeNearFiber M (splice L M x) a := by
  rcases eq_or_lt_of_le p with rfl | l
  · exact h.mono fun z b => if h : z < x then fun u => (b u).symm.trans
      (agreeOnFiber_splice_left L M h u) else agreeOnFiber_splice_right L M (le_of_not_gt h)
  exact (eventually_gt_nhds l).mono fun _ j => agreeOnFiber_splice_right L M j.le

lemma IsRegular.splice (h : IsRegular L) (m : IsRegular M) (e : AgreeNearFiber L M x) :
    IsRegular (splice L M x) := by
  constructor
  · exact fun v => (le_total v.1 x).elim (fun j => AgreeNear.regularAt
        (AgreeNear.of_agreeNearFiber (agreeNearFiber_splice_left e j)) (h.regularAt _))
      (fun j => AgreeNear.regularAt (AgreeNear.of_agreeNearFiber (agreeNearFiber_splice_right e j)) (m.regularAt _))
  intro v g
  change ¬ite _ _ _ at g
  unfold TangleWord.splice; dsimp only; split_ifs with k
  · exact h.zeroOffSupport v (by rwa [ite_eq_left k] at g)
  exact m.zeroOffSupport v (by rwa [ite_eq_right k] at g)

lemma IsRegular.isClosed_support (h : IsRegular L) : IsClosed L.support := by
  rw [←isOpen_compl_iff]; apply isOpen_iff_mem_nhds.mpr; intro v j
  exact (continuousAt_const.prodMk continuousAt_id).eventually ((h.regularAt v).away j)

/-- Solution set of two equations, regularly framed. -/
def zeroLocus (s : Space→TransversePlane) : FramedCurve where
  support := s ⁻¹' {0}
  conormal v := if s v = 0 then fderiv ℝ s v else 0

lemma IsRegular.zeroLocus (m : ContDiff ℝ ∞ s) (h : ∀v, s v = 0 → Surjective (fderiv ℝ s v)) :
    IsRegular (Skein.TangleWord.zeroLocus s) := by
  constructor
  · intro v
    refine ⟨fun i => ?_, fun j => ?_, fun w => ⟨s ∘ Prod.snd, Eventually.of_forall
      (fun _ => (m.comp contDiff_snd).contDiffAt), Eventually.of_forall (fun _ => Iff.rfl),
      Eventually.of_forall (fun z y => show _ = ite _ _ _ from (ite_eq_left y).symm) ⟩⟩
    · exact (continuousAt_snd (p := ((0 : ℝ), v))).eventually
        ((isClosed_singleton.preimage m.continuous).isOpen_compl.eventually_mem (show v ∈ (s ⁻¹' {0})ᶜ from i))
    dsimp only [framedSurface, Skein.TangleWord.zeroLocus] at j ⊢; rw [ite_eq_left (show s v = 0 from j)];exact h v j
  intro v i; exact ite_eq_right i

def finiteUnion [Fintype ι] (f : ι→FramedCurve) : FramedCurve where
  support := ⋃ i, (f i).support
  conormal := ∑ i, (f i).conormal

section pack
variable [Fintype ι] (f : ι→FramedCurve) (p : ∀ i, IsRegular (f i))
  (h : Pairwise (Disjoint on fun i => (f i).support))

include p in
lemma zeroOffSupport_finiteUnion : (finiteUnion f).ZeroOffSupport := by
  intro v a; unfold finiteUnion; dsimp only; rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ => (p i).zeroOffSupport _ (fun j => a (mem_iUnion_of_mem i j))

include p h in
lemma agreeNear_finiteUnion {i w} (m : w ∈ (f i).support) : AgreeNear (f i) (finiteUnion f) w := by
  have s : ∀ᶠ z in 𝓝 w, ∀ j : ι, j ≠ i → z ∉ (f j).support := eventually_all.mpr fun j =>
    if y : j = i then Eventually.of_forall (fun _ k => (k y).elim) else
      ((p j).isClosed_support.isOpen_compl.eventually_mem (fun t => disjoint_left.mp (h y) t m)).mono
       fun _ g _ => g
  filter_upwards [s] with z u
  constructor
  · refine ⟨fun k => mem_iUnion_of_mem i k, fun j => ?_⟩
    obtain ⟨s, l⟩ := mem_iUnion.mp j
    exact (Classical.byContradiction (fun k => u s k l) : s = i) ▸ l
  unfold finiteUnion; dsimp only; rw [Finset.sum_apply, Finset.sum_eq_single i
    (fun k _ j=>(p k).zeroOffSupport z (u k j)) (by simp)]

lemma IsRegular.finiteUnion (g : ∀ i, IsRegular (f i))
    (h : Pairwise (Disjoint on fun i => (f i).support)) :
    IsRegular (Skein.TangleWord.finiteUnion f) where
  zeroOffSupport := zeroOffSupport_finiteUnion f g
  regularAt v := by
    by_cases m : v ∈ (Skein.TangleWord.finiteUnion f).support
    · obtain ⟨i, h'⟩ := mem_iUnion.mp m; exact AgreeNear.regularAt (agreeNear_finiteUnion f g h h') ((g i).regularAt v)
    have p : IsClosed (Skein.TangleWord.finiteUnion f).support :=
      isClosed_iUnion_of_finite fun i => (g i).isClosed_support
    exact ⟨fun i => (continuousAt_snd (p := ((0 : ℝ), v))).eventually
        (p.isOpen_compl.eventually_mem m),
       fun i => (m i).elim, fun i => (m i).elim⟩

end pack

def union (L M : FramedCurve) : FramedCurve := finiteUnion (fun b : Bool => if b then L else M)

lemma mem_union : v ∈ (union L M).support ↔ v ∈ L.support ∨ v ∈ M.support := by
  simp [union, finiteUnion, or_comm]

lemma isRegular_ite (p : IsRegular L) (q : IsRegular M) :
    ∀ b : Bool, IsRegular (if b then L else M) := by
  simp [p, q]

lemma pairwise_disjoint_ite (h : Disjoint L.support M.support) :
    Pairwise (Disjoint on fun b : Bool => (if b then L else M).support) := by
  intro a b; cases a <;> cases b <;> simp [onFun, h, h.symm]

lemma IsRegular.union (p : IsRegular L) (q : IsRegular M) (h : Disjoint L.support M.support) :
    IsRegular (Skein.TangleWord.union L M) :=
  IsRegular.finiteUnion _ (isRegular_ite p q) (pairwise_disjoint_ite h)

lemma agreeNear_union (p : IsRegular L) (q : IsRegular M) (h : Disjoint L.support M.support) :
    (v ∈ L.support → AgreeNear L (union L M) v) ∧ (v ∈ M.support → AgreeNear M (union L M) v) := by
  constructor <;> intro i
  · simpa only [union, ite_true, ite_false, Bool.false_eq_true]
      using agreeNear_finiteUnion _ (isRegular_ite p q) (pairwise_disjoint_ite h) (w := v) (i := true) (by simp [i])
  · simpa only [union, ite_true, ite_false, Bool.false_eq_true]
      using agreeNear_finiteUnion _ (isRegular_ite p q) (pairwise_disjoint_ite h) (w := v) (i := false) (by simp [i])

end

end OAI.Geometry.Skein.TangleWord

namespace OAI.Geometry.Skein.TangleWord

noncomputable section
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open Projection Lee.Diagram
variable {b : Bool} {u : ℝ→TransversePlane} {a c d x y z : ℝ} {v w : Space}

abbrev projX : Space→L[ℝ]ℝ := .fst ..

abbrev projYZ : Space→L[ℝ]TransversePlane := .snd ..

abbrev projY : Space→L[ℝ]ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L projYZ

abbrev projZ : Space→L[ℝ]ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L projYZ

def orientationSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma signOption_orientationSign (b) : signOption (orientationSign b) = some b := by
  cases b <;> norm_num [orientationSign, signOption]

@[simp] lemma orientationSign_mul_self (b) : orientationSign b * orientationSign b = 1 := by
  cases b <;> norm_num [orientationSign]

lemma orientationSign_ne_zero (b) : orientationSign b ≠ 0 := by
  cases b <;> norm_num [orientationSign]

def orient (b : Bool) : TransversePlane→L[ℝ]TransversePlane :=
  (orientationSign b • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (.snd ..)

lemma orient_apply (b u) : TangleWord.orient b u = (orientationSign b*u.1, u.2) := rfl

@[simp] lemma orient_orient (b u) : TangleWord.orient b (TangleWord.orient b u) = u := by
  simp [TangleWord.orient_apply, ←mul_assoc]

theorem orient_eq_zero_iff (b u) : TangleWord.orient b u = 0 ↔ u = 0 := by
  exact ⟨fun i => by rw [←orient_orient b u, i, map_zero], fun i => by rw [i, map_zero]⟩

def strand (b : Bool) (u : ℝ→TransversePlane) : FramedCurve :=
  zeroLocus fun x => TangleWord.orient b (x.2-u x.1)

@[simp] lemma mem_strand : v ∈ (strand b u).support ↔ v.2 = u v.1 :=
  (orient_eq_zero_iff ..).trans sub_eq_zero

def strandConormal (b : Bool) (u : TransversePlane) : Frame :=
  TangleWord.orient b ∘L (projYZ - projX.smulRight u)

lemma strandConormal_apply (b u w) :
    strandConormal b u w = (orientationSign b*(w.2.1-w.1*u.1), w.2.2-w.1*u.2) := rfl

theorem surjective_strandConormal (b u) : Surjective (strandConormal b u) :=
  fun q => ⟨(0, TangleWord.orient b q), by
  simp [strandConormal, projX, projYZ]⟩

@[simp] theorem vx_strandConormal (b u) : vx (strandConormal b u) = orientationSign b := by
  simp [vx, e₂, e₃, strandConormal_apply, det]

@[simp] theorem vy_strandConormal (b u) : vy (strandConormal b u) = orientationSign b*u.1 := by
  simp [vy, e₁, e₃, strandConormal_apply, det]

lemma fderiv_strandFunction (b) (h : DifferentiableAt ℝ u v.1) :
    fderiv ℝ (fun x : Space => TangleWord.orient b (x.2-u x.1)) v = strandConormal b
      (deriv u v.1) := by
  refine ((TangleWord.orient b).hasFDerivAt.comp v ((hasFDerivAt_snd).sub
        (h.hasDerivAt.hasFDerivAt.comp v (hasFDerivAt_fst)))).fderiv.trans ?_
  ext <;> simp [strandConormal, projX, projYZ, ContinuousLinearMap.comp_apply]

lemma conormal_strand (b) (h : DifferentiableAt ℝ u v.1) (p : v.2 = u v.1) :
    (strand b u).conormal v = strandConormal b (deriv u v.1) := Eq.trans
  (ite_eq_left (c := TangleWord.orient b (v.2-u v.1) = 0) ((orient_eq_zero_iff ..).mpr
        (sub_eq_zero.mpr p))) (fderiv_strandFunction b h)

lemma IsRegular.strand (b) (h : ContDiff ℝ ∞ u) : IsRegular (Skein.TangleWord.strand b u) :=
  IsRegular.zeroLocus
    (by fun_prop) (fun v _ => by rw [fderiv_strandFunction b (h.differentiable (by simp) _)]; exact surjective_strandConormal _ _)

variable {A B C : OrientedBoundary} {P : Fin A.n→ℝ→TransversePlane}

def braid (A : OrientedBoundary) (P : Fin A.n→ℝ→TransversePlane) :=
  finiteUnion fun i => strand (A.directions i) (P i)

lemma fiber_braid : (braid A P).fiber x = range (fun i => P i x) := by
  ext u; simp [FramedCurve.fiber, OrientedCurve.fiber, FramedCurve.curve, braid, finiteUnion, eq_comm]

structure IsBraid (A : OrientedBoundary) (P : Fin A.n→ℝ→TransversePlane) : Prop where
  smooth (i) : ContDiff ℝ ∞ (P i)
  injective x : Injective fun i => P i x

namespace IsBraid
variable (h : IsBraid A P)
include h

lemma pairwise_disjoint :
    Pairwise (Disjoint on fun i => (strand (A.directions i) (P i)).support) := fun i j e =>
  disjoint_left.mpr fun w m s => e (h.injective w.1 (a₁ := i) (a₂ := j)
      ((mem_strand.mp m).symm.trans (mem_strand.mp s)))

lemma isRegular : IsRegular (braid A P) :=
  IsRegular.finiteUnion _ (fun _ => IsRegular.strand _ (h.smooth _)) h.pairwise_disjoint

lemma conormal_eq (i) (x) :
    (braid A P).conormal (x, P i x) = strandConormal (A.directions i) (deriv (P i) x) := by
  have z : AgreeNear (strand (A.directions i) (P i)) (braid A P) (x, P i x) :=
    agreeNear_finiteUnion _ (fun i => IsRegular.strand _ (h.smooth i)) h.pairwise_disjoint (mem_strand.mpr rfl)
  exact z.self_of_nhds.conormal_eq.symm.trans (conormal_strand _ ((h.smooth _).differentiable
        (by simp) _) rfl)

lemma slope_eq (i x) : (braid A P).slope (x, P i x) = (deriv (P i) x).1 := by
  simp [FramedCurve.slope, h.conormal_eq, orientationSign_ne_zero]

lemma sorted (p : StrictMono fun i => (P i x).1) :
    OrderedFiber (braid A P).curve x A (fun i => P i x) :=
  ⟨fiber_braid, p, fun i => by
  simp only [FramedCurve.curve, h.conormal_eq, vx_strandConormal, signOption_orientationSign]⟩

end IsBraid

lemma genericAt_of_sorted {L : FramedCurve} {p} (h : OrderedFiber L.curve a A p) : L.GenericAt a :=
  FramedCurve.generic_of_regular _ _ (regularFiber_params ⟨_, _, h⟩).1
    (regularFiber_params ⟨_, _, h⟩).2

end

end OAI.Geometry.Skein.TangleWord
