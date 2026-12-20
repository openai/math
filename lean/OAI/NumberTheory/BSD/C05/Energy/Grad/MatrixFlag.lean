module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.RefineFlag
public import OAI.NumberTheory.BSD.C05.Energy.Hypograph
public import OAI.NumberTheory.BSD.C11.A.Bridge.Full

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Filter

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open Paint

variable {P : Paint}

section Maps

variable {L M : Type*} [RankLat L] [RankLat M]
variable {D : MatrixDegree P L} {E : MatrixDegree P M} {f : L → M}

/-- A monotone map preserving rank, increasing regular matrix degree, exact at top. -/
structure GradeMap (D : MatrixDegree P L) (E : MatrixDegree P M) (f : L → M) : Prop
    extends Grade 1 f where
  reg {x} : D.reg x → E.reg (f x)
  d_le {x} : D.reg x → D.d x ≤ E.d (f x)
  d_top : E.d ⊤ = D.d ⊤

namespace GradeMap
variable (hf : D.GradeMap E f)
include hf

lemma view (X : P.Swatch) : (D.view X).GradeMap (E.view X) f where
  toGrade := hf.toGrade
  reg := hf.reg
  d_le hx := P.dot_mono_right (P.test_nonneg X) (hf.d_le hx)
  d_top := congrArg (fun m => P.test X ⬝ₘ m) hf.d_top

lemma simple {x : F L} (hx : D.Simple x) : E.Simple (pushF f x) :=
  ⟨hx.simple.pushF hf.toGrade.toPush, fun t => by
    rw [hf.toGrade.toPush.cut_pushF]
    exact hf.reg (hx.reg t)⟩

lemma spread_le_regular {x : F L} (hx : D.Regular x) (hy : E.Regular (pushF f x)) :
    D.spread x ≤ E.spread (pushF f x) := by
  apply P.le_iff_probe.mpr
  intro i u
  rw [spread, spread, P.dot_integral _ hx.int, P.dot_integral _ hy.int]
  apply integral_mono_ae (P.integrable_dot _ hx.int) (P.integrable_dot _ hy.int)
  filter_upwards [hx.reg] with t ht
  apply P.dot_mono_right (P.probe_nonneg i u)
  rw [layer, layer, hf.d_top, hf.toGrade.toPush.cut_pushF]
  exact sub_le_sub (hf.d_le ht) le_rfl

lemma spread_le {x : F L} (hx : D.Simple x) : D.spread x ≤ E.spread (pushF f x) :=
  hf.spread_le_regular hx.regular (hf.simple hx).regular

lemma layer_eq {x : F L} {t : ℝ} (hx : E.d (f (cut x t)) = D.d (cut x t)) :
    E.layer (pushF f x) t = D.layer x t := by
  rw [layer, layer, hf.d_top, hf.toGrade.toPush.cut_pushF, hx]

lemma spread_eq {x : F L} (hx : ∀ᵐ t ∂volume, E.d (f (cut x t)) = D.d (cut x t)) :
    E.spread (pushF f x) = D.spread x :=
  integral_congr_ae (hx.mono fun _ => hf.layer_eq)

lemma regular_iff {x : F L} (hr : ∀ t, E.reg (f (cut x t)) ↔ D.reg (cut x t))
    (hd : ∀ t, E.d (f (cut x t)) = D.d (cut x t)) :
    E.Regular (pushF f x) ↔ D.Regular x := by
  have he : E.layer (pushF f x) = D.layer x := funext fun t => hf.layer_eq (hd t)
  have hr' (t) : E.reg (cut (pushF f x) t) ↔ D.reg (cut x t) := by
    rw [hf.toGrade.toPush.cut_pushF, hr]
  constructor
  · rintro ⟨hx,hi⟩
    rw [he] at hi
    exact ⟨hx.mono fun t => (hr' t).mp,hi⟩
  · rintro ⟨hx,hi⟩
    exact ⟨hx.mono fun t => (hr' t).mpr,by rw [he]; exact hi⟩

lemma simple_iff {x : F L} (hr : ∀ t, E.reg (f (cut x t)) ↔ D.reg (cut x t)) :
    E.Simple (pushF f x) ↔ D.Simple x := by
  refine ⟨fun hx => ⟨?_,fun t => (hr t).mp ?_⟩, hf.simple⟩
  · obtain ⟨s,hs⟩ := hx.simple.finite_displ
    rw [hf.toGrade.marginal_pushF, ENNReal.ofReal_one, one_smul] at hs
    exact ShaFiniteness.Simple.of_finite_displ s.finite_toSet hs
  · rw [← hf.toGrade.toPush.cut_pushF]
    exact hx.reg t

end GradeMap

/-! ## Full embeddings -/

/-- A rank embedding surjective on the regular lattice. -/
structure FullEmbedding (D : MatrixDegree P L) (E : MatrixDegree P M) (f : L → M) : Prop where
  embed : Embed 1 f
  reg (x) : E.reg (f x) ↔ D.reg x
  d (x) : E.d (f x) = D.d x
  surj {y} : E.reg y → ∃ x, f x = y

namespace FullEmbedding

lemma refl (D : MatrixDegree P L) : D.FullEmbedding D id where
  embed := Embed.id
  reg _ := Iff.rfl
  d _ := rfl
  surj _ := ⟨_, rfl⟩

lemma mk' (he : Embed 1 f)
    (hr : ∀ x, D.reg x → E.reg (f x) ∧ E.d (f x) = D.d x)
    (hs : ∀ y, E.reg y → ∃ x, D.reg x ∧ f x = y) :
    D.FullEmbedding E f := by
  have h (x) : E.reg (f x) ↔ D.reg x := by
    refine ⟨fun hx => ?_, fun hx => (hr _ hx).1⟩
    obtain ⟨x',hx',eq⟩ := hs _ hx
    exact he.injective zero_lt_one eq ▸ hx'
  refine ⟨he,h,fun x => ?_, fun hy => ?_⟩
  · by_cases hx : D.reg x
    · exact (hr x hx).2
    · rw [D.d_eq_zero hx, E.d_eq_zero ((h x).not.mpr hx)]
  obtain ⟨x,-,eq⟩ := hs _ hy
  exact ⟨x,eq⟩

lemma of_iso (e : RIso L M) (hr : ∀ x, E.reg (e x) ↔ D.reg x)
    (hd : ∀ x, D.reg x → E.d (e x) = D.d x) :
    D.FullEmbedding E e :=
  mk' e.embed (fun x hx => ⟨(hr x).mpr hx, hd x hx⟩) fun y hy => by
    obtain ⟨x,rfl⟩ := e.toOrderIso.surjective y
    exact ⟨x,(hr x).mp hy,rfl⟩

variable (hf : D.FullEmbedding E f)
include hf

lemma trans {N : Type*} [RankLat N] {G : MatrixDegree P N} {g : M → N}
    (hg : E.FullEmbedding G g) :
    D.FullEmbedding G (g ∘ f) where
  embed := by simpa only [one_mul] using hg.embed.comp hf.embed
  reg x := (hg.reg _).trans (hf.reg x)
  d x := (hg.d _).trans (hf.d x)
  surj hz := by
    obtain ⟨y,rfl⟩ := hg.surj hz
    obtain ⟨x,rfl⟩ := hf.surj ((hg.reg y).mp hz)
    exact ⟨x,rfl⟩

lemma view (X : P.Swatch) : (D.view X).FullEmbedding (E.view X) f where
  embed := hf.embed
  reg := hf.reg
  d x := congrArg (fun m => P.test X ⬝ₘ m) (hf.d x)
  surj := hf.surj

lemma gradeMap : D.GradeMap E f where
  toGrade := hf.embed.toGrade
  reg := (hf.reg _).mpr
  d_le _ := (hf.d _).ge
  d_top := by rw [← hf.embed.top, hf.d]

lemma spread (x : F L) : E.spread (pushF f x) = D.spread x :=
  hf.gradeMap.spread_eq (.of_forall fun _ => hf.d _)

lemma regular (x : F L) : E.Regular (pushF f x) ↔ D.Regular x :=
  hf.gradeMap.regular_iff (fun _ => hf.reg _) (fun _ => hf.d _)

lemma simple (x : F L) : E.Simple (pushF f x) ↔ D.Simple x :=
  hf.gradeMap.simple_iff (fun _ => hf.reg _)

-- Same proof as BSD.Degree.FullEmbedding.closed_iff.
lemma closed_iff : E.Closed ↔ D.Closed := by
  have eq : E.hypograph = Prod.map f id '' D.hypograph := by
    ext ⟨y,t⟩
    constructor
    · rintro ⟨hy,ht⟩
      obtain ⟨x,rfl⟩ := hf.surj hy
      exact ⟨(x,t),⟨(hf.reg _).mp hy,ht.trans_eq (hf.d x)⟩,rfl⟩
    · rintro ⟨⟨x,t'⟩,⟨hx,ht⟩,he⟩
      rw [← he]
      exact ⟨(hf.reg _).mpr hx,ht.trans_eq (hf.d x).symm⟩
  rw [Closed, Closed, eq]
  exact ((hf.view 0).isometry.isClosedEmbedding.prodMap .id).isClosed_iff_image_isClosed.symm

lemma shifted (s : P.Swatch) : (D.shift s).FullEmbedding (E.shift s) f :=
  mk' hf.embed
    (fun x hx => ⟨(hf.reg _).mpr hx, by
      rw [D.d_shift hx, E.d_shift ((hf.reg _).mpr hx), hf.d, hf.embed.len_eq, one_mul]⟩)
    (fun _ hy => by
      obtain ⟨x,rfl⟩ := hf.surj hy
      exact ⟨x,(hf.reg x).mp hy,rfl⟩)

end FullEmbedding

/-! ## Grading -/

variable (D) {g h : Grading L} {hg : D.GradingRegular g} {hh : D.GradingRegular h}

lemma gradeMap_grade (hg : D.GradingRegular g) : D.GradeMap (D.graded hg) g.grade where
  toGrade := g.grade_grade
  reg := D.reg_grade hg
  d_le := D.d_le_grade hg
  d_top := D.d_graded_top hg

lemma simple_grade (hg : D.GradingRegular g) {x : F L} (hx : D.Simple x) :
    (D.graded hg).Simple (g.gradeF x) :=
  (D.gradeMap_grade hg).simple hx

lemma reg_grade_iff {x : L} (ha : g.Aligned x) :
    (D.graded hg).reg (g.grade x) ↔ D.reg x :=
  (D.view 0).reg_grade_iff (hg := hg) ha

lemma d_grade {x : L} (ha : g.Aligned x) :
    (D.graded hg).d (g.grade x) = D.d x := by
  apply P.eq_of_probe
  intro i u
  have hX := P.probe_nonneg i u
  rw [← d_view _ hX, ← d_view _ hX, view_graded D hX]
  exact Degree.d_grade _ ha

lemma spread_grade {x : F L} (ha : g.AlignedF x) :
    (D.graded hg).spread (g.gradeF x) = D.spread x :=
  (D.gradeMap_grade hg).spread_eq (.of_forall fun t => D.d_grade (ha t))

lemma simple_grade_iff {x : F L} (ha : g.AlignedF x) :
    (D.graded hg).Simple (g.gradeF x) ↔ D.Simple x :=
  (D.gradeMap_grade hg).simple_iff (fun t => D.reg_grade_iff (ha t))

lemma regular_grade_iff {x : F L} (ha : g.AlignedF x) :
    (D.graded hg).Regular (g.gradeF x) ↔ D.Regular x :=
  (D.gradeMap_grade hg).regular_iff (fun t => D.reg_grade_iff (ha t)) (fun t => D.d_grade (ha t))

lemma simple_concat {x : F g.Gr} (hx : (D.graded hg).Simple x) (ho : g.OrderedF x) :
    D.Simple (g.concatF x) := by
  rwa [← D.simple_grade_iff (hg := hg) (g.alignedF_concatF ho), g.gradeF_concatF ho]

lemma gradingRegular_single : D.GradingRegular (Grading.single L) :=
  fun _ => ⟨D.reg_bot, D.reg_top⟩

lemma fullEmbedding_single :
    D.FullEmbedding (D.graded D.gradingRegular_single) (Grading.single L).grade :=
  FullEmbedding.of_iso (Grading.singleIso L)
    (fun x => D.reg_grade_iff (Grading.aligned_single x))
    (fun x _ => D.d_grade (Grading.aligned_single x))

variable (r : g.Refinement h)

lemma gradeMap_refine (hg : D.GradingRegular g) (hh : D.GradingRegular h) :
    (D.graded hg).GradeMap (D.graded hh) r.grade where
  toGrade := r.grade_gradeMap
  reg := D.reg_refine r hh
  d_le := D.d_le_refine r hh
  d_top := by rw [d_graded_top, d_graded_top]

lemma simple_refine (hh : D.GradingRegular h) {x : F g.Gr}
    (hx : (D.graded hg).Simple x) :
    (D.graded hh).Simple (r.gradeF x) :=
  (D.gradeMap_refine r hg hh).simple hx

lemma spread_refine {x : F g.Gr} (hx : (D.graded hg).Regular x) (ha : r.AlignedF x) :
    (D.graded hh).spread (r.gradeF x) = (D.graded hg).spread x :=
  (D.gradeMap_refine r hg hh).spread_eq (hx.reg.mono fun t ht => D.d_refine r ht (ha t))

/-! ## Degree shifts -/

variable {x : F L} {s : P.Swatch}

@[simp] lemma simple_shift : (D.shift s).Simple x ↔ D.Simple x :=
  ⟨fun hx => ⟨hx.simple,hx.reg⟩, fun hx => ⟨hx.simple,hx.reg⟩⟩

private lemma lenInt (x : F L) : Integrable (HeckeWeil.AR.layer len x) := by
  have hp : (fun u => pair (ind u) (anchor 1 : F L)) = len := funext fun u => by
    rw [pair_anchor, one_mul, len_ind]
  rw [← hp]
  exact integrable_layer_pair ..

lemma layer_shift {t : ℝ} (hx : D.reg (cut x t)) (s : P.Swatch) :
    (D.shift s).layer x t = D.layer x t + HeckeWeil.AR.layer len x t • s := by
  rw [layer, layer, HeckeWeil.AR.layer, D.d_shift hx, D.d_shift D.reg_top]
  split
  · rw [sub_smul]
    abel
  · simp

private lemma shift_regular (hx : D.Regular x) (s : P.Swatch) : (D.shift s).Regular x :=
  ⟨hx.reg, (hx.int.add ((lenInt x).smul_const s)).congr
    (hx.reg.mono fun _ ht => (D.layer_shift ht s).symm)⟩

@[simp] lemma regular_shift : (D.shift s).Regular x ↔ D.Regular x := by
  refine ⟨fun hx => ?_, fun hx => D.shift_regular hx s⟩
  simpa only [shift_shift, add_neg_cancel, shift_zero] using (D.shift s).shift_regular hx (-s)

lemma shift_spread (hx : D.Regular x) (s : P.Swatch) :
    (D.shift s).spread x = D.spread x + len x • s := by
  rw [spread, spread, ← ShaFiniteness.spread_len, ShaFiniteness.spread, ← integral_smul_const,
    ← integral_add hx.int ((lenInt x).smul_const s)]
  exact integral_congr_ae (hx.reg.mono fun _ ht => D.layer_shift ht s)

end Maps

/- Product API parallels scalar `Grade`. -/
/-! ## Products -/

section Pi
variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]
variable (D : ∀ i, MatrixDegree P (M i)) {x : F (LatPi M)}

lemma simple_pi : (pi D).Simple x ↔ ∀ i, (D i).Simple (WProd.get x i) := by
  refine ⟨fun hx i => ⟨WProd.simple_iff.mp hx.simple i,fun t => ?_⟩,
    fun hx => ⟨WProd.simple_iff.mpr (fun i => (hx i).simple),fun t i => ?_⟩⟩
  · rw [WProd.cut_get]
    exact hx.reg t i
  · have he := (hx i).reg t
    rwa [WProd.cut_get] at he

lemma simple_pi_join {y : ∀ i, F (M i)} :
    (pi D).Simple (WProd.join y) ↔ ∀ i, (D i).Simple (y i) := by
  rw [simple_pi, WProd.get_join]

lemma layer_pi {t : ℝ} (hx : (pi D).reg (cut x t)) :
    (pi D).layer x t = ∑ i, (D i).layer (WProd.get x i) t := by
  simp only [layer, d_pi D hx, WProd.cut_get, Finset.sum_sub_distrib]
  split
  · rw [d_pi_top]
  · rw [Finset.sum_const_zero]

lemma regular_pi (hx : ∀ i, (D i).Regular (WProd.get x i)) :
    (pi D).Regular x := by
  have hr : ∀ᵐ t ∂volume, (pi D).reg (cut x t) := by
    simp only [reg_pi, ← WProd.cut_get]
    exact eventually_all.mpr fun i => (hx i).reg
  refine ⟨hr, ?_⟩
  exact (integrable_finsetSum Finset.univ fun i _ => (hx i).int).congr
    (hr.mono fun _ ht => (layer_pi D ht).symm)

lemma spread_pi (hx : ∀ i, (D i).Regular (WProd.get x i)) :
    (pi D).spread x = ∑ i, (D i).spread (WProd.get x i) := by
  unfold spread
  rw [← integral_finsetSum _ (fun i _ => (hx i).int)]
  exact integral_congr_ae ((regular_pi D hx).reg.mono fun _ => layer_pi D)

lemma spread_pi_simple (hx : (pi D).Simple x) :
    (pi D).spread x = ∑ i, (D i).spread (WProd.get x i) :=
  spread_pi D fun i => ((simple_pi D).mp hx i).regular

/-! ## Central slide -/

lemma simple_central (s : ι → ℝ) : (pi D).Simple (LatPi.central s) := by
  rw [simple_pi]
  intro i
  rw [LatPi.get_central]
  exact (D i).simple_anchor _

lemma spread_central (s : ι → ℝ) :
    (pi D).spread (LatPi.central s) = ∑ i, s i • (D i).d ⊤ := by
  rw [spread_pi_simple D (simple_central D s)]
  simp only [LatPi.get_central, spread_anchor]

lemma simple_slide (hx : (pi D).Simple x) (s : ι → ℝ) :
    (pi D).Simple (LatPi.slide s x) :=
  hx.cadd (simple_central D s)

lemma spread_slide (hx : (pi D).Simple x) (s : ι → ℝ) :
    (pi D).spread (LatPi.slide s x) = (pi D).spread x + (pi D).spread (LatPi.central s) := by
  rw [spread_pi_simple D (simple_slide D hx s), spread_pi_simple D hx, spread_central,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [LatPi.get_slide, (D i).spread_shift_simple ((simple_pi D).mp hx i).simple]

end Pi

end OAI.NumberTheory.BSD.Paints.MatrixDegree
