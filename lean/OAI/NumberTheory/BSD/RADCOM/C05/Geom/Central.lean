module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Concat
public import OAI.NumberTheory.ShaFiniteness.Flags.Basis
public import OAI.NumberTheory.ShaFiniteness.Flags.Convex

/-!
# Componentwise translation by constants; product helpers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.WProd
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, RankLat (L i)]
variable {w : ι → {r : ℝ // 0 < r}}

section

variable (x y : F (WProd L w))

theorem simple_get_iff : Simple x ↔ ∀ i, Simple (get x i) := by
  refine ⟨fun h i => h.pushF (push_eval i), fun h => ?_⟩
  refine (Set.Finite.pi' fun i => (h i).finite).subset ?_
  rintro _ ⟨t,rfl⟩
  exact fun i => ⟨t, cut_get x i t⟩

theorem simpleOn_get_iff (D : ∀ i, Set (L i)) :
    SimpleOn (X := F (WProd L w)) {U : WProd L w | ∀ i, U i ∈ D i} x ↔ ∀ i, SimpleOn (D i) (get x i) := by
  constructor
  · exact fun h i => ⟨(simple_get_iff _).mp h.simple i,
      fun t => by rw [cut_get]; exact h.mem t i⟩
  · exact fun h => ⟨(simple_get_iff _).mpr (fun i => (h i).simple),
      fun t i => cut_get x i t ▸ (h i).mem t⟩

theorem supports_get_iff (g : Levels) :
    g.Supports x ↔ ∀ i, g.Supports (get x i) := by
  refine ⟨fun h i => h.pushF (push_eval i), fun h _ _ k => WProd.ext fun i => ?_⟩
  rw [← cut_get, ← cut_get, h i k]

theorem get_indic (U : WProd L w) (i) :
    get (indic U) i = indic (U i) :=
  (push_eval i).pushF_indic _

theorem get_anchor (a : ℝ) (i) :
    get (anchor a : F (WProd L w)) i = anchor a :=
  (push_eval (w := w) (L := L) i).pushF_anchor _

theorem get_clip (a b) (i) :
    get (clip x a b) i = clip (get x i) a b :=
  (push_eval i).pushF_clip x _ _

theorem inCap_get_iff (a b) : InCap a b x ↔ ∀ i, InCap a b (get x i) := by
  unfold InCap
  rw [le_get_iff, le_get_iff x]
  simp only [get_anchor, forall_and]

end

variable (s t : ι → ℝ)

theorem get_central (i) :
    get (central s : F (WProd L w)) i = anchor (s i) :=
  congrFun (get_join _) i

theorem cut_central (a : ℝ) (i) :
    cut (central s : F (WProd L w)) a i = if a ≤ s i then ⊤ else ⊥ := by
  rw [← cut_get, get_central, cut_anchor]

theorem simple_central : Simple (central s : F (WProd L w)) := by
  rw [simple_get_iff]
  simp only [get_central, simple_anchor, implies_true]

theorem central_const (a : ℝ) : central (fun _ => a) = (anchor a : F (WProd L w)) :=
  get_ext fun i => by rw [get_central, get_anchor]

theorem central_zero : central 0 = (0 : F (WProd L w)) :=
  (central_const 0).trans (by simp)

theorem central_add : central (s + t) =
    cadd (central s : F (WProd L w)) (central t) :=
  get_ext fun i => by rw [get_central, get_cadd, get_central, get_central, cadd_anchor,
    shift_anchor, Pi.add_apply]

theorem central_smul {r : ℝ} (h : 0 ≤ r) :
    central (r • s) = dil r (central s : F (WProd L w)) :=
  get_ext fun i => by rw [get_central, get_dil, get_central, dil_anchor h]; rfl

theorem central_mono : Monotone (central : _ → F (WProd L w)) := by
  intro s t h
  rw [le_get_iff]
  intro i
  rw [get_central, get_central]
  exact anchor_mono (h i)

theorem continuous_central : Continuous (central : _ → F (WProd L w)) :=
  continuous_join.comp (continuous_pi fun i => continuous_anchor.comp (continuous_apply i))

theorem len_central : len (central s : F (WProd L w)) =
    ∑ i, (w i).1 * (total (L i) * s i) := by
  rw [len_get]
  simp only [get_central, len_anchor, rate_F]

theorem size_central_sq : size (central s : F (WProd L w)) ^ 2 =
    ∑ i, (w i).1 * (total (L i) * s i ^ 2) := by
  rw [size_sq_get]
  simp only [get_central, size_sq_anchor, rate_F]

variable (x y : F (WProd L w))

theorem pair_central : pair x (central s) =
    ∑ i, (w i).1 * (s i * len (get x i)) := by
  rw [pair_get]
  simp only [get_central, pair_anchor]

theorem pair_central_central : pair (central s : F (WProd L w)) (central t) =
    ∑ i, (w i).1 * (total (L i) * (s i * t i)) := by
  rw [pair_central]
  simp only [get_central, len_anchor, rate_F]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem get_translate (i) : get (translate s x) i = shift (get x i) (s i) := by
  rw [translate, get_cadd, get_central, cadd_anchor]

theorem cut_translate (a) (i) : cut (translate s x) a i = cut x (a - s i) i := by
  rw [← cut_get, get_translate, cut_shift, cut_get]

theorem simple_translate {x : F (WProd L w)} (h : Simple x) : Simple (translate s x) := by
  rw [simple_get_iff] at *
  intro i
  rw [get_translate]
  exact (h i).shift _

theorem simpleOn_translate (D : ∀ i, Set (L i)) {x : F (WProd L w)}
    (h : SimpleOn (X := F (WProd L w)) {U : WProd L w | ∀ i, U i ∈ D i} x) :
    SimpleOn (X := F (WProd L w)) {U : WProd L w | ∀ i, U i ∈ D i} (translate s x) := by
  rw [simpleOn_get_iff] at *
  intro i
  rw [get_translate]
  exact (h i).shift _

theorem translate_const (a : ℝ) : translate (fun _ => a) x = shift x a := by
  rw [translate, central_const, cadd_anchor]

theorem translate_zero : translate s (0 : F (WProd L w)) = central s := by
  simp [translate]

theorem zero_translate : translate 0 x = x := by
  rw [translate, central_zero, cadd_zero]

theorem translate_translate : translate t (translate s x) = translate (s + t) x :=
  get_ext fun i => by rw [get_translate, get_translate, shift_shift, get_translate, Pi.add_apply]

theorem cadd_translate :
    cadd (translate s x) (translate t y) = translate (s + t) (cadd x y) :=
  get_ext fun i => by
    rw [get_cadd, get_translate, get_translate, cadd_shift, get_translate, get_cadd, Pi.add_apply]

theorem dist_translate : dist (translate s x) (translate s y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq_get, dist_sq_get x]
  simp only [get_translate, dist_shift]

theorem gap_translate : gap (translate s x) (translate s y) = gap x y := by
  rw [gap_get, gap_get x]
  simp only [get_translate, gap_shift]

theorem pair_translate : pair x (translate s y) = pair x y + pair x (central s) := by
  rw [pair_central, pair_get, pair_get x y]
  simp only [get_translate, pair_shift_right, mul_add, Finset.sum_add_distrib]

theorem len_translate : len (translate s x) = len x + len (central s : F (WProd L w)) :=
  len_cadd ..

theorem size_translate_sq : size (translate s x) ^ 2 =
    size x ^ 2 + size (central s : F (WProd L w)) ^ 2 + 2 * pair x (central s) :=
  size_sq_cadd ..

end OAI.NumberTheory.ShaFiniteness.WProd

namespace OAI.NumberTheory.BSD.RADCOM.FChain
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open OAI.NumberTheory.ShaFiniteness.WProd (get central translate)

variable {L : Type*} [RankLat L] (c : FChain L) (s : c.ι → ℝ)

theorem len_center : len (c.center s) = ∑ i, c.mass i * s i := by
  rw [center, WProd.len_central]
  simp only [one_mul, total_layer]

theorem size_center_sq : size (c.center s) ^ 2 = ∑ i, c.mass i * s i ^ 2 := by
  rw [center, WProd.size_central_sq]
  simp only [one_mul, total_layer]

theorem pair_center (x : F c.Gr) :
    pair x (c.center s) = ∑ i, s i * len (get x i) := by
  rw [center, WProd.pair_central]
  simp only [one_mul]

theorem simple_center : Simple (c.center s) := WProd.simple_central _

theorem simpleOn_translate (D : Set L) {x : F c.Gr} (h : SimpleOn (c.grOn D) x) :
    SimpleOn (c.grOn D) (translate s x) :=
  WProd.simpleOn_translate s (fun i => {u : c.Layer i | (u : L) ∈ D}) h

variable {c s} {x : F c.Gr}

theorem canCatF_translate {a b : ℝ} (h : InCap a b x)
    (sep : ∀ ⦃i j⦄, i < j → b + s j ≤ a + s i) : c.CanCatF (translate s x) := by
  intro r i j hij
  rw [WProd.cut_translate, WProd.cut_translate]
  rcases le_or_gt (r - s i) a with l|g
  · left
    rw [h.cut_top l]
    rfl
  · right
    rw [h.cut_bot (by linarith [sep hij])]
    rfl

theorem eventually_canCatF_translate (hx : Capped x) (hs : StrictAnti s) :
    ∀ᶠ t : ℝ in atTop, c.CanCatF (translate (t • s) x) := by
  obtain ⟨a,b,h⟩ := hx
  have e : ∀ᶠ t : ℝ in atTop, ∀ i j, i < j → b + t * s j ≤ a + t * s i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · filter_upwards [eventually_ge_atTop ((b - a) / (s i - s j))] with t ht _
      linarith [(div_le_iff₀ (sub_pos.mpr (hs hij))).mp ht]
    · exact .of_forall (fun _ h' => (hij h').elim)
  exact e.mono fun _ sep => canCatF_translate h (fun {i j} => sep i j)

theorem Refine.trF_translate {d : FChain L} (r : c.Refine d) (s : c.ι → ℝ) (x : F c.Gr) :
    r.trF (translate s x) = translate (s ∘ r.parent) (r.trF x) := by
  refine WProd.get_ext fun i => ?_
  rw [r.get_trF, WProd.get_translate, WProd.get_translate, r.get_trF,
      (r.push_child i).pushF_shift, Function.comp_apply]

theorem Refine.pair_trF_center {d : FChain L} (r : c.Refine d) (s : c.ι → ℝ) (x : F c.Gr) :
    pair (r.trF x) (d.center (s ∘ r.parent)) = pair x (c.center s) := by
  rw [pair_center, pair_center, ← Finset.sum_fiberwise _ r.parent]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← r.sum_len_get_trF, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i h => by rw [Function.comp_apply, (Finset.mem_filter.mp h).2]

/-! ## Admissible cuts -/

variable {D : Set L}

theorem CanCatF.simpleOn_catF (h : c.CanCatF x) (hx : SimpleOn (c.grOn D) x) (bot : ⊥ ∈ D) :
    SimpleOn D (c.catF x) :=
  ⟨h.simple_catF hx.simple, fun t => by rw [h.cut_catF]; exact cat_mem bot (hx.mem t)⟩

theorem simpleOn_center (s : c.ι → ℝ)
    (lo : ∀ i, c.lo i ∈ D) (hi : ∀ i, c.hi i ∈ D) :
    SimpleOn (c.grOn D) (c.center s) := by
  refine ⟨c.simple_center s, fun t i => ?_⟩
  rw [center, WProd.cut_central]
  split
  · exact hi i
  · exact lo i

variable (b : IsBasisLattice D) (lo : ∀ i, c.lo i ∈ D) (hi : ∀ i, c.hi i ∈ D)
include b lo hi

theorem basis_grOn : IsBasisLattice (c.grOn D) where
  bot_mem i := lo i
  top_mem i := hi i
  infClosed _ hu _ hv i := b.inf_mem (hu i) (hv i)
  supClosed _ hu _ hv i := b.sup_mem (hu i) (hv i)

theorem grade_mem : Set.MapsTo c.grade D (c.grOn D) :=
  fun _ hu i => b.sup_mem (lo i) (b.inf_mem (hi i) hu)

theorem simpleOn_gradeF {z : F L} (hz : SimpleOn D z) :
    SimpleOn (c.grOn D) (c.gradeF z) :=
  ⟨c.simple_gradeF hz.simple, fun t => by rw [cut_gradeF]; exact grade_mem b lo hi (hz.mem t)⟩

theorem Refine.tr_mem {d : FChain L} (r : d.Refine c) :
    Set.MapsTo r.tr (d.grOn D) (c.grOn D) :=
  fun _ hu i => b.sup_mem (lo i) (b.inf_mem (hi i) (hu (r.parent i)))

theorem Refine.simpleOn_trF {d : FChain L} (r : d.Refine c) {z : F d.Gr}
    (hz : SimpleOn (d.grOn D) z) :
    SimpleOn (c.grOn D) (r.trF z) :=
  ⟨hz.simple.pushF r.push_tr, fun t => by rw [r.cut_trF]; exact r.tr_mem b lo hi (hz.mem t)⟩

end OAI.NumberTheory.BSD.RADCOM.FChain
