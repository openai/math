module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Drop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Measure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutGradeDefs
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Bands
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Grade

/-!
# Slope law on intervals of dual cuts

Use **puts** on dual slopes; equally, calls on primal slopes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat

open MeasureTheory

variable {A : Arith} {U V : Glass A} {x y z : Cut U}

/-- Primal bundle corresponding to `y/x`, for rational `x ≤ y`. -/
def layer (x y : Cut U) : A.C := cutGrade (pr y) (pr x)

structure Band (x y : Cut U) : Prop where
  lo : Ratl x
  hi : Ratl y
  le : x ≤ y

/-- Put on dual slopes. Cut formula works even if lower endpoint nonrational. -/
def put (x y : Cut U) (d : ℝ) : ℝ :=
  betweenH (pr y) (pr x) d - cutChi (pr y) d

lemma put_top (x : Cut U) (d : ℝ) :
    put x ⊤ d = Hcut (pr x) d := by
  change _ - cutChi ⊥ d = _
  rw [cutChi_bot, sub_zero]
  rfl

lemma Band.bundle (h : Band x y) : Bundle (layer x y) :=
  h.hi.primal.bundle_cutGrade _

lemma Band.mass_eq (h : Band x y) : mass (layer x y) = dirDist y x := by
  rw [layer,mass_cutGrade h.hi.primal h.lo.primal h.le,dirDist_pr]
  exact (dirDist_of_ge (show pr y ≤ pr x from h.le)).symm

lemma Band.degree (h : Band x y) : deg (layer x y) = cost y - cost x := by
  rw [layer,deg_cutGrade h.hi.primal h.lo.primal h.le,cost,cost,neg_sub_neg]

lemma Band.calls (h : Band x y) : H0 (layer x y) = put x y :=
  funext <| H0_cutGrade h.hi.primal h.lo.primal h.le

lemma Band.put_integral (h : Band x y) (b : ℝ) :
    put x y b = ∫ s, max (s + b) 0 ∂sigma (layer x y) := by
  have := h.bundle
  rw [← h.calls,H0_eq_integral]

lemma Ratl.band_top (hx : Ratl x) : Band x ⊤ := ⟨hx,rat_top,le_top⟩
lemma Ratl.band_bot (hx : Ratl x) : Band ⊥ x := ⟨rat_bot,hx,bot_le⟩

lemma Band.deriv (h : Band x y) (d : ℝ) :
    HasDerivWithinAt (put x y) ((sigma (layer x y)).real (Set.Ici (-d))) (Set.Ioi d) d := by
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
  change Tendsto (fun a => slope (put x y) d a) _ _
  simp_rw [slope_def_field, h.put_integral,
    ← integral_sub (integrable_sigma_call ..) (integrable_sigma_call ..), ← integral_div]
  rw [show (sigma (layer x y)).real (Set.Ici (-d)) =
    ∫ s, (Set.Ici (-d)).indicator (fun _ => (1 : ℝ)) s ∂sigma (layer x y) by
      rw [integral_indicator_const _ measurableSet_Ici,smul_eq_mul,mul_one]]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) (Eventually.of_forall fun s => ?_)
  · exact Eventually.of_forall fun a => Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with a (ha : d < a)
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sub_pos.mpr ha), div_le_one (sub_pos.mpr ha)]
    grind
  · rcases lt_or_ge s (-d) with hs | hs
    · rw [Set.indicator_of_notMem (Set.notMem_Ici.mpr hs)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show d < -s by linarith))] with a ha
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, zero_div]
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a (ha : d < a)
      rw [max_eq_left (by linarith), max_eq_left (by linarith), add_sub_add_left_eq_sub,
        div_self (sub_ne_zero.mpr ha.ne')]

variable {B : Arith} {W : Glass B} {x' y' : Cut W}

lemma Band.sigma_eq (h : Band x y) (g : Band x' y')
    (eq : put x y = put x' y') :
    sigma (layer x y) = sigma (layer x' y') := by
  have := h.bundle
  exact sigma_eq_of_call _ (integrable_sigma _) fun b => by rw [h.calls,eq,g.put_integral]

lemma Band.sigma_scale (h : Band x y) (g : Band x' y') {t : ℝ} (ht : 0 < t)
    (eq : ∀ d, put x' y' (t*d) = t * put x y d) :
    sigma (layer x' y') = (sigma (layer x y)).map (t * ·) := by
  have := g.bundle
  refine sigma_eq_of_call _ ?_ (fun b => ?_)
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (integrable_sigma _).const_mul t
  · obtain ⟨d,rfl⟩ : ∃ d, t*d=b := ⟨_,mul_div_cancel₀ _ ht.ne'⟩
    rw [integral_map (by fun_prop) (by fun_prop),g.calls,eq,h.put_integral,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s => by
      beta_reduce
      rw [mul_max_of_nonneg _ _ ht.le,mul_add,mul_zero])

lemma Band.has (h : Band x y) : HasRational (pr y) (pr x) := h.hi.primal.has_left h.le

lemma Band.tail (h : Band x y) (s : ℝ) :
    (sigma (layer x y)).real (Set.Ici s) = size (betweenGE (pr y) (pr x) s) - size (pr y) := by
  have w := h.has.winsGE s
  rw [layer,sigma_Ici,geCut_cutGrade h.hi.primal h.lo.primal h.le,
    size_cutGradeIn h.hi.primal h.lo.primal w.lower w.upper]

lemma Band.open_tail (h : Band x y) (s : ℝ) :
    (sigma (layer x y)).real (Set.Ioi s) = size (betweenGT (pr y) (pr x) s) - size (pr y) := by
  have w := h.has.winsGT s
  rw [layer,sigma_Ioi,gtCut_cutGrade h.hi.primal h.lo.primal h.le,
    size_cutGradeIn h.hi.primal h.lo.primal w.lower w.upper]

lemma Band.tail_le (h : Band x z) (g : Band y z) (hxy : x ≤ y) (s : ℝ) :
    (sigma (layer y z)).real (Set.Ici s) ≤ (sigma (layer x z)).real (Set.Ici s) := by
  rw [h.tail,g.tail]
  exact sub_le_sub_right (size_mono (g.has.GE_mono h.has le_rfl hxy s)) _

lemma put_le_iff (hy : Ratl y) (h : x ≤ y) {s r : ℝ} : put x y s ≤ r ↔
    ∀ v : Cut U, Ratl v → x ≤ v → v ≤ y →
      cost y - cost v + s * dirDist y v ≤ r := by
  have iff {v : Cut U} (i : v ≤ y) :
      cost y - cost v + s * dirDist y v ≤ r ↔
      cutChi (pr v) s ≤ r + cutChi (pr y) s := by
    rw [dirDist_pr,dirDist_of_ge (show pr y ≤ pr v from i)]
    unfold cost cutChi
    constructor <;> intro hv <;> linarith only [hv]
  rw [put,sub_le_iff_le_add]
  constructor
  · exact fun le _ hv j i => (iff i).mpr ((hv.primal.le_betweenH i j s).trans le)
  · intro le
    exact (hy.primal.has_left (show pr y ≤ pr x from h)).betweenH_le fun v hv i j =>
      (iff (show du _ v ≤ y from i)).mp (le _ hv j i)

lemma put_pre (f : Drop V U) (hy : Ratl y) (h : x ≤ y) :
    put (pre f x) (pre f y) = put x y := by
  ext s
  apply eq_of_forall_ge_iff
  intro r
  rw [put_le_iff (hy.pre f) (pre_mono f h), put_le_iff hy h]
  constructor
  · intro b v hv j i
    simpa only [cost_pre f hy,cost_pre f hv,dirDist_pre] using
      b _ (hv.pre f) (pre_mono f j) (pre_mono f i)
  · intro b v hv j i
    obtain ⟨w,rfl⟩ := pre_full f ((pre_mono f bot_le).trans j)
    rw [rat_pre] at hv
    rw [pre_le_pre] at j i
    rw [cost_pre f hy,cost_pre f hv,dirDist_pre]
    exact b w hv j i

lemma put_top_support (x : Cut U) (d b : ℝ) :
    put x ⊤ d + (b-d)*size (betweenGE ⊥ (pr x) (-d)) ≤ put x ⊤ b := by
  rw [put_top,put_top]
  rw [← le_sub_iff_add_le']
  exact ((hasRational_bot (pr x)).winsGE_neg d).subgradient b

lemma put_top_incr (x : Cut U) {d b : ℝ} (h : d ≤ b) :
    put x ⊤ b ≤ put x ⊤ d + (b-d) * cod x := by
  rw [put_top,put_top,cod_pr]
  rw [← sub_le_iff_le_add']
  exact (hasRational_bot (pr x)).incr_upper h

lemma cost_put (x : Cut U) (a c : ℝ) : (Ratl x ∧ cost x ≤ c) ↔
    ∀ b > a, b * cod x - put x ⊤ b ≤ c := by
  simp only [cost,cod_pr,put_top,neg_le,sub_le_comm (c := c)]
  constructor
  · rintro ⟨hx,h⟩ b _
    apply le_trans _ (hx.primal.le_Hcut le_rfl b)
    rw [cutChi]
    linarith only [h]
  · intro h
    apply rational_of_Hcut
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop a] with b hb
    linarith only [h b hb]

lemma Ratl.lim_put (hx : Ratl x) :
    Tendsto (fun a => a * cod x - put x ⊤ a) atTop (𝓝 (cost x)) := by
  let h := hx.band_top
  have e (a : ℝ) : a * cod x - put x ⊤ a = ∫ s, min a (-s) ∂sigma (layer x ⊤) := by
    rw [h.put_integral, mul_comm, ← top_dirDist, ← h.mass_eq,
      ← sigma_univ, ← smul_eq_mul, ← integral_const,
      ← integral_sub (integrable_const _) (integrable_sigma_call ..)]
    exact integral_congr_ae (Eventually.of_forall fun s => by dsimp only; grind)
  have := h.bundle
  have e' : cost x = ∫ s, -s ∂sigma (layer x ⊤) := by
    rw [integral_neg,← deg_eq_integral,h.degree,cost_top]
    ring
  simp_rw [e,e']
  refine tendsto_of_subseq_tendsto fun a ha => ?_
  obtain ⟨k,hk,hm⟩ := strictMono_subseq_of_tendsto_atTop ha
  refine ⟨k, integral_tendsto_of_tendsto_of_monotone
    (fun n => (integrable_const _).inf (integrable_sigma _).neg)
    (integrable_sigma _).neg
    (Eventually.of_forall fun s _ _ i => min_le_min (hm.monotone i) le_rfl)
    (Eventually.of_forall fun s => ?_)⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(ha.comp hk.tendsto_atTop).eventually (eventually_ge_atTop (-s))] with n hn
  exact (min_eq_right hn).symm

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
