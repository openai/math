import OAI.Geometry.ExoticSphere.Holonomy.FiberEmbeddings
import OAI.Geometry.ExoticSphere.Pages.PlanarPages

/-!
A squared polynomial vanishing at the punctures determines overlapping disk charts on the plane
pages.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Holonomy
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Pages.PlanarCurves
open Set Function Filter _root_.Topology

open scoped ContDiff _root_.Manifold

namespace BandIntervals

structure BandEmbedding where
  f : Band → ℝ
  pos : Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation Manifold.Orientation.realOrientation f
  inj : Injective f

def unit : BandEmbedding :=
  ⟨Subtype.val, Manifold.Orientation.positive_band_val, Subtype.val_injective⟩

def φ (x : ℝ) := (1+x)/(1-x)

def up : BandEmbedding where
  f x := φ x.val
  pos := Manifold.Orientation.positive_of fun x => (Manifold.Orientation.positive_band_val.pointwise x).comp <| by
    have h : 0 < 1 - x.val := by linarith [x.prop.2]
    apply Manifold.Orientation.positiveAt_real (f := φ)
    · filter_upwards [eventually_lt_nhds x.prop.2] with y hy
      unfold φ
      fun_prop (disch := linarith)
    · have d := (((hasDerivAt_id _).const_add 1).div (hasDerivAt_const _ 1 |>.sub (hasDerivAt_id _))
        h.ne').deriv
      change deriv φ _ = _ at d
      rw [d]
      apply div_pos _ (sq_pos_of_pos h)
      dsimp
      linarith
  inj := by
    intro x y h
    have e := (div_eq_div_iff (by linarith [x.prop.2]) (by linarith [y.prop.2])).mp h
    exact Subtype.ext (by linarith)

lemma pos_up (x) : 0 < up.f x :=
  div_pos (by linarith [x.prop.1]) (by linarith [x.prop.2])

lemma mem_up (x) : x ∈ range up.f ↔ 0 < x := by
  refine ⟨by rintro ⟨y, rfl⟩; exact pos_up y, fun h => ?_⟩
  let y := (x-1)/(x+1)
  have y1 : y < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨⟨y, (lt_div_iff₀ (by positivity)).mpr (by linarith), y1⟩, ?_⟩
  apply (div_eq_iff (show 1-y ≠ 0 by linarith)).mpr
  unfold y
  field_simp
  ring

def line : BandEmbedding where
  f := Real.log ∘ up.f
  inj x y e := up.inj <| by
    calc up.f x
        _ = Real.exp (Real.log (up.f x)) := (Real.exp_log (pos_up x)).symm
        _ = Real.exp (Real.log (up.f y)) := congrArg _ e
        _ = up.f y := Real.exp_log (pos_up y)
  pos := Manifold.Orientation.positive_of fun x => (up.pos.pointwise x).comp <| by
    apply Manifold.Orientation.positiveAt_real (f := Real.log)
    · filter_upwards [eventually_gt_nhds (pos_up x)] with y hy
      fun_prop (disch := linarith)
    · rw [Real.deriv_log]
      exact inv_pos.mpr (pos_up x)

lemma onto : Surjective line.f := fun x => by
  obtain ⟨y, e⟩ := (mem_up _).mpr (Real.exp_pos x)
  exact ⟨y, (congrArg Real.log e).trans (Real.log_exp x)⟩

def down : BandEmbedding where
  f x := -Real.exp (-line.f x)
  inj _ _ e := line.inj (neg_inj.mp (Real.exp_injective (neg_inj.mp e)))
  pos := line.pos.comp <| Manifold.Orientation.positive_real (f := fun x => -Real.exp (-x)) (by fun_prop)
    fun x => lt_of_lt_of_eq (by simp [Real.exp_pos])
      (hasDerivAt_id' x).neg.exp.neg.deriv.symm

lemma mem_down (x) : x ∈ range down.f ↔ x < 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact neg_neg_of_pos (Real.exp_pos _)
  · intro h
    obtain ⟨y, e⟩ := onto (-Real.log (-x))
    exact ⟨y, by dsimp [down]; rw [e, neg_neg, Real.exp_log (by linarith), neg_neg]⟩

def top : BandEmbedding :=
  ⟨_, up.pos.comp (Manifold.Orientation.positive_real_add 1), (add_right_injective _).comp up.inj⟩

lemma mem_top (x) : x ∈ range top.f ↔ 1 < x :=
  ⟨by
    rintro ⟨y, rfl⟩
    exact lt_add_of_pos_right _ (pos_up y), fun h => by
    obtain ⟨y, e⟩ := (mem_up (x-1)).mpr (by linarith)
    exact ⟨y, show 1+up.f y = x by linarith⟩⟩

def core : BandEmbedding where
  f x := (1+x.val)/2
  inj x y e := Subtype.ext (by linarith)
  pos := Manifold.Orientation.positive_band_val.comp <|
    Manifold.Orientation.positive_real (f := fun x => (1+x)/2) (by fun_prop) fun x => by simp

lemma mem_core (x) : x ∈ range core.f ↔ x ∈ Ioo 0 1 :=
  ⟨by
    rintro ⟨y, rfl⟩
    dsimp [core]
    constructor <;> linarith [y.prop.1, y.prop.2], fun h =>
    ⟨⟨2*x-1,by constructor <;> linarith [h.1,h.2]⟩, by dsimp [core]; ring⟩⟩

/-! ## Widths for one and two punctures -/

structure HeightProfile (n : ℕ) where
  w : ℝ → ℝ
  smooth : ContDiff ℝ ∞ w
  noneg x : 0 ≤ w x
  pos x : 0 < w x ↔ ∀ i : Fin n, x ≠ i.val
  bandEmbedding : Fin (n+1) → BandEmbedding
  arcs x : 0 < w x ↔ ∃ i, x ∈ range (bandEmbedding i).f
  uniq (i j : Fin (n+1)) x : x ∈ range (bandEmbedding i).f → x ∈ range (bandEmbedding j).f → i = j

def one : HeightProfile 1 where
  w x := x^2
  smooth := by fun_prop
  noneg _ := sq_nonneg _
  pos x := by simp [sq_pos_iff]
  bandEmbedding := ![down, up]
  arcs x := by simp [sq_pos_iff, Fin.exists_fin_two, -Set.mem_range, mem_down, mem_up]
  uniq i j x := by fin_cases i <;> fin_cases j <;> simp [-Set.mem_range, mem_down, mem_up] <;> intros <;> linarith

def two : HeightProfile 2 where
  w x := (x * (x-1))^2
  smooth := by fun_prop
  noneg _ := sq_nonneg _
  pos x := by simp [sq_pos_iff, sub_eq_zero, Fin.forall_fin_two]
  bandEmbedding := ![down, core, top]
  arcs x := by simp [sq_pos_iff, sub_eq_zero, Fin.exists_fin_succ, -Set.mem_range, mem_down, mem_core, mem_top]; grind
  uniq i j x := by fin_cases i <;> fin_cases j <;> simp [-Set.mem_range, mem_down,mem_core,mem_top] <;> grind

variable {n : ℕ}

def chart (A B : BandEmbedding) (p q : ℝ → ℝ)
    (sp : ContDiff ℝ ∞ p) (sq : ContDiff ℝ ∞ q)
    (h : ∀ x, 0 < q (A.f x))
    (mem : ∀ x y, (⟨A.f x, p (A.f x) - q (A.f x) * B.f y⟩ : ℂ) ∈
        Pages.PlanarCurves.puncturedPlane n) :
    Manifold.Collars.OrientedEmbedding Disk (page n) where
  f u := ⟨_, mem u.1 u.2⟩
  inj := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ e
    have a : x = x' := A.inj (congrArg (fun z => z.val.re) e)
    subst x'
    exact Prod.ext rfl (B.inj (mul_left_cancel₀ (h x).ne'
      (sub_right_inj.mp (congrArg (fun z => z.val.im) e))))
  preservesOrientation := by
    let F (z : ℝ × ℝ) := p z.1 - q z.1 * z.2
    have s :
        (Manifold.Orientation.realLine.prod Manifold.Orientation.realLine).atlas.SmoothMap
          Manifold.Orientation.realLine.atlas F := by
      change CMDiff ∞ F
      erw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (show ContDiff ℝ ∞ F by unfold F; fun_prop).contMDiff
    have zpos :
        Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
            Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation.neg)
          Manifold.Orientation.complexOrientation
        (fun z => (⟨z.1, z.2⟩ : ℂ)) := by
      rw [Manifold.Orientation.rightFirst_neg_right]
      exact Manifold.Orientation.positive_complex
    apply (positive_val n).of_comp_left Subtype.val_injective
    refine Manifold.Orientation.positive_of fun u =>
      (((A.pos.prod B.pos).pointwise u).comp
        ((Manifold.Orientation.positiveAt_over_iff (Skein.FramedFamily.smoothAt_of_global s _)).mpr ?_)).comp (zpos.pointwise _)
    exact (Manifold.Orientation.negative_real
      (f := fun y => p (A.f u.1) - q (A.f u.1) * y) (by fun_prop)
      (fun _ => by simpa using h u.1)).pointwise _

namespace HeightProfile
variable (P : HeightProfile n)

lemma mem (x y : ℝ) : (⟨x, y⟩ : ℂ) ∈ Pages.PlanarCurves.puncturedPlane n ↔ (y = 0 → 0 < P.w x) := by
  rw [P.pos, puncturedPlane_iff]
  exact ⟨fun h e i k => h i (by rw [Complex.ext_iff]; simp [k, e]), fun h i k =>
    h (by simpa using congrArg Complex.im k) i (by simpa using congrArg Complex.re k)⟩

def left := chart (n := n) line down (-P.w) (fun _ => 1)
  P.smooth.neg contDiff_const (fun _ => one_pos)
  fun x y => (P.mem ..).mpr fun e => by
    have := (mem_down _).mp ⟨y, rfl⟩
    dsimp at e
    linarith

def right := chart (n := n) line up P.w (fun _ => 1)
  P.smooth contDiff_const (fun _ => one_pos)
  fun x y => (P.mem ..).mpr fun e => by linarith [pos_up y]

lemma span (i x) : 0 < P.w ((P.bandEmbedding i).f x) := (P.arcs _).mpr ⟨i, x, rfl⟩

def middle (i) := chart (n := n) (P.bandEmbedding i) unit (fun _ => 0) P.w
  contDiff_const P.smooth (P.span i) (fun x _ => (P.mem ..).mpr fun _ => P.span i x)

abbrev X (z : (page n).X) := z.val.re

abbrev Y (z : (page n).X) := z.val.im

lemma left_iff (z) : z ∈ range P.left.f ↔ -P.w (X z) < Y z := by
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    change -P.w (line.f x) < -P.w (line.f x) - 1 * down.f y
    linarith [(mem_down _).mp ⟨y, rfl⟩]
  · intro h
    obtain ⟨x, e⟩ := onto (X z)
    obtain ⟨y, f⟩ := (mem_down (-P.w (X z) - Y z)).mpr (by linarith)
    refine ⟨(x, y), Subtype.ext (Complex.ext e ?_)⟩
    change -P.w (line.f x) - 1 * down.f y = Y z
    rw [e, f]; ring

lemma right_iff (z) : z ∈ range P.right.f ↔ Y z < P.w (X z) := by
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    change P.w (line.f x) - 1 * up.f y < P.w (line.f x)
    linarith [pos_up y]
  · intro h
    obtain ⟨x, e⟩ := onto (X z)
    obtain ⟨y, f⟩ := (mem_up (P.w (X z) - Y z)).mpr (by linarith)
    refine ⟨(x, y), Subtype.ext (Complex.ext e ?_)⟩
    change P.w (line.f x) - 1 * up.f y = Y z
    rw [e, f]; ring

lemma middle_iff (i z) :
    z ∈ range (P.middle i).f ↔ X z ∈ range (P.bandEmbedding i).f ∧ |Y z| < P.w (X z) := by
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    change |0 - P.w ((P.bandEmbedding i).f x) * y.val| < P.w ((P.bandEmbedding i).f x)
    rw [abs_lt]
    constructor <;> nlinarith [P.span i x, y.prop.1, y.prop.2]
  · rintro ⟨⟨x, e⟩, k⟩
    obtain ⟨m, n'⟩ := abs_lt.mp k
    have w : 0 < P.w (X z) := by linarith
    refine ⟨(x, ⟨-Y z / P.w (X z), (lt_div_iff₀ w).mpr (by linarith),
      (div_lt_iff₀ w).mpr (by linarith)⟩),Subtype.ext (Complex.ext e ?_)⟩
    change 0 - P.w ((P.bandEmbedding i).f x) * (-Y z / P.w (X z)) = Y z
    rw [e]
    field_simp; ring

def height (z : (page n).X) := -Y z / max (P.w (X z)) |Y z|

lemma dp (z : (page n).X) : 0 < max (P.w (X z)) |Y z| := by
  by_cases e : Y z = 0
  · exact lt_max_of_lt_left ((P.mem ..).mp z.prop e)
  · exact lt_max_of_lt_right (abs_pos.mpr e)

lemma height_lt_one_iff (z) : P.height z < 1 ↔ -P.w (X z) < Y z := by
  rw [height, div_lt_one (P.dp z)]
  grind [P.noneg (X z)]

lemma neg_one_lt_height_iff (z) : -1 < P.height z ↔ Y z < P.w (X z) := by
  rw [height, lt_div_iff₀ (P.dp z)]
  grind [P.noneg (X z)]

def heightDecomposition : HeightDecomposition (page n) where
  height := P.height
  continuous := by
    have x : Continuous (X (n := n)) :=
      Complex.continuous_re.comp continuous_subtype_val
    have y : Continuous (Y (n := n)) :=
      Complex.continuous_im.comp continuous_subtype_val
    exact y.neg.div ((P.smooth.continuous.comp x).max y.abs) fun z => (P.dp z).ne'
  left := P.left
  right := P.right
  left_range := by ext; rw [P.left_iff, mem_ofPred, P.height_lt_one_iff]
  right_range := by ext; rw [P.right_iff, mem_ofPred, P.neg_one_lt_height_iff]
  n := n+1
  pos := by omega
  middle := P.middle
  disjoint := fun i j h => disjoint_left.mpr fun _ e f =>
    h (P.uniq i j _ ((P.middle_iff ..).mp e).1 ((P.middle_iff ..).mp f).1)
  middle_range := by
    ext z
    rw [mem_iUnion, mem_ofPred, P.height_lt_one_iff, P.neg_one_lt_height_iff]
    simp only [P.middle_iff, exists_and_right, ← P.arcs, abs_lt]
    exact ⟨fun h => h.2.symm, fun h => ⟨by linarith [h.1, h.2], h.symm⟩⟩
  level i x y := by
    rw [height, max_eq_left ((P.middle_iff i _).mp ⟨_, rfl⟩).2.le]
    change -(0 - P.w ((P.bandEmbedding i).f x) * y.val) / P.w ((P.bandEmbedding i).f x) = y.val
    exact (div_eq_iff (P.span i x).ne').mpr (by ring)

end HeightProfile
end BandIntervals

/-! ## Transfer and annulus -/

def HeightDecomposition.back {S T} (b : HeightDecomposition T)
    (p : Manifold.Collars.OrientedEmbedding S T) (onto : Surjective p.f) :
    HeightDecomposition S :=
  let e := Equiv.ofBijective p.f ⟨p.inj, onto⟩
  let q : Manifold.Collars.OrientedEmbedding T S :=
    ⟨e.symm, p.preservesOrientation.inverse e.left_inv onto, e.symm.injective⟩
  have hit (r : Manifold.Collars.OrientedEmbedding Disk T) (x) :
      x ∈ range (r.comp q).f ↔ p.f x ∈ range r.f :=
    ⟨by rintro ⟨y,rfl⟩; exact ⟨y,(e.right_inv _).symm⟩,
      by rintro ⟨y,h⟩; exact ⟨y,(congrArg q.f h).trans (e.left_inv _)⟩⟩
  { height := b.height ∘ p.f
    continuous := b.continuous.comp p.embedding.continuous
    left := b.left.comp q
    right := b.right.comp q
    left_range := by ext; rw [hit,b.left_range]; rfl
    right_range := by ext; rw [hit,b.right_range]; rfl
    n := b.n
    pos := b.pos
    middle i := (b.middle i).comp q
    disjoint := fun _ _ h => disjoint_left.mpr fun _ u v =>
      disjoint_left.mp (b.disjoint h) ((hit ..).mp u) ((hit ..).mp v)
    middle_range := by
      ext x
      rw [mem_iUnion]
      simp only [hit, ← mem_iUnion, b.middle_range]
      rfl
    level i y w := (congrArg b.height (e.right_inv _)).trans (b.level i y w) }

namespace BandIntervals

lemma mk_one (z : ℂ) : z ∈ Pages.PlanarCurves.puncturedPlane 1 ↔ z ≠ 0 := by
  simp [puncturedPlane_iff]

def radialCoords (p : Annulus.X) : ℂ := up.f p.2 • (p.1 : ℂ)

lemma norm_earth (p) : ‖radialCoords p‖ = up.f p.2 := by
  simp [radialCoords, abs_of_pos (pos_up p.2)]

def annulusPlacement : Manifold.Collars.OrientedEmbedding Annulus (page 1) where
  f p := ⟨radialCoords p, (mk_one _).mpr (norm_pos_iff.mp (by rw [norm_earth]; exact pos_up _))⟩
  inj := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have e : radialCoords (a, b) = radialCoords (c, d) := congrArg Subtype.val h
    have k := congrArg norm e
    rw [norm_earth, norm_earth] at k
    obtain rfl : b = d := up.inj k
    exact Prod.ext (Subtype.ext (smul_right_injective _ (pos_up b).ne' e)) rfl
  preservesOrientation := (positive_val _).of_comp_left Subtype.val_injective <| Manifold.Orientation.positive_of fun p =>
    (((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod up.pos).pointwise p).comp (Manifold.Orientation.positiveAt_polar _ (pos_up _))

lemma span_globe : Surjective annulusPlacement.f := by
  rintro ⟨z, h⟩
  have hz := (mk_one _).mp h
  obtain ⟨b, e⟩ := (mem_up _).mpr (norm_pos_iff.mpr hz)
  refine ⟨(⟨‖z‖⁻¹ • z, by change _ ∈ Metric.sphere (0 : ℂ) 1; simp [hz]⟩, b), Subtype.ext ?_⟩
  exact (congrArg (· • (‖z‖⁻¹ • z)) e).trans
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z)

end BandIntervals

def annulusHeightDecomposition : HeightDecomposition Annulus :=
  BandIntervals.one.heightDecomposition.back BandIntervals.annulusPlacement BandIntervals.span_globe

def pageTwoHeightDecomposition : HeightDecomposition (page 2) :=
  BandIntervals.two.heightDecomposition

end Holonomy

end

end OAI.Geometry.ExoticSphere
