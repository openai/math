module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Link
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat

open MeasureTheory

variable {A B : Arith} {U : Glass A} {V : Glass B}
variable {x y z : Cut U} {a b : Cut V}

/-- Integral of largest slopes over rank r, assuming nonnegative slopes.
Equivalent to integrating the top-r tail's survival function.
Even if there are negative slopes, gives the integral for positive parts. -/
def polygon (x y : Cut U) (r : ℝ) : ℝ :=
  ∫ s in Set.Ioi 0, min r ((sigma (layer x y)).real (Set.Ici s))


private lemma cake (X : A.C) {t : ℝ} (ht : 0 < t) :
    ∫ s, (s/t)⁺ ∂sigma X = ∫ s in Set.Ioi 0, (sigma X).real (Set.Ici (t*s)) := by
  have h : Integrable (fun s => (s/t)⁺) (sigma X) :=
    ((integrable_sigma X).div_const t).pos_part
  rw [h.integral_eq_integral_meas_le (Eventually.of_forall fun _ => posPart_nonneg _)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  congr 1
  ext u
  rw [_root_.Set.mem_ofPred_eq, Set.mem_Ici, posPart_def, le_sup_iff, or_iff_left hs.not_ge,
    le_div_iff₀ ht, mul_comm]

private lemma tail_int (X : A.C) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => (sigma X).real (Set.Ici (t*s))) (Set.Ioi 0) := by
  by_contra h
  have h0 := (cake X ht).trans (integral_undef h)
  rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => posPart_nonneg _)
    (((integrable_sigma X).div_const t).pos_part)] at h0
  apply h
  refine (integrable_zero _ _ _).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 = _
  symm
  rw [measureReal_eq_zero_iff]
  have i : ∀ᵐ u ∂sigma X, u < t*s := by
    filter_upwards [h0] with u (hu : (u/t)⁺ = 0)
    rw [posPart_eq_zero,div_le_iff₀ ht,zero_mul] at hu
    exact hu.trans_lt (mul_pos ht hs)
  simp only [ae_iff,not_lt] at i
  exact i

private lemma tail_int' (X : A.C) :
    Integrable (fun s => (sigma X).real (Set.Ici s)) (volume.restrict (Set.Ioi 0)) := by
  simpa only [one_mul,IntegrableOn] using tail_int X zero_lt_one

private lemma prefix_int (X : A.C) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun s => min r ((sigma X).real (Set.Ici s))) (volume.restrict (Set.Ioi 0)) :=
  (tail_int' X).mono_nonneg
    (aestronglyMeasurable_const.inf (tail_int' X).1)
    (Eventually.of_forall fun _ => le_min hr measureReal_nonneg)
    (Eventually.of_forall fun _ => min_le_right ..)

lemma polygon_small (x y : Cut U) : Tendsto (polygon x y) (𝓝[≥] 0) (𝓝 0) := by
  let f := fun s => (sigma (layer x y)).real (Set.Ici s)
  have hm (s) : min 0 (f s) = 0 := min_eq_left measureReal_nonneg
  have : ∫ s in Set.Ioi 0, min 0 (f s) = 0 := by simp [hm]
  conv => rhs; rw [← this]
  unfold polygon
  refine tendsto_integral_filter_of_dominated_convergence f
    (Eventually.mono self_mem_nhdsWithin fun r hr => (prefix_int _ hr).1)
    ?_ (tail_int' _) (Eventually.of_forall fun _ =>
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.min tendsto_const_nhds))
  filter_upwards [self_mem_nhdsWithin] with r hr
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min hr measureReal_nonneg)]
  exact min_le_right ..

lemma polygon_bound (h : Band x z) (g : Band y z) (ix : x ≤ y)
    {t : ℝ} (ht : 0 < t)
    (e : sigma (layer x z) = (sigma (layer a b)).map (t * ·)) :
    (cost z - cost y) / t ≤ polygon a b (dirDist z y) := by
  have := g.bundle
  rw [← g.degree, deg_eq_integral, ← integral_div]
  have i := (integrable_sigma (layer y z)).div_const t
  apply (integral_mono i i.pos_part (fun s => le_posPart _)).trans
  apply (cake _ ht).le.trans
  refine integral_mono (tail_int _ ht) (prefix_int _ (dirDist_nonneg ..)) ?_
  intro s
  apply le_min
  · rw [← g.mass_eq, ← sigma_univ]
    exact measureReal_mono (Set.subset_univ _)
  · apply (h.tail_le g ix _).trans
    rw [e,Measure.real,Measure.map_apply (by fun_prop) measurableSet_Ici]
    have : (t * ·) ⁻¹' Set.Ici (t*s) = Set.Ici s := Set.ext fun _ => mul_le_mul_iff_right₀ ht
    rw [this]
    exact le_rfl


namespace Link.Integral

variable {V : Glass A} {L : Link U V B}

/-- The two steps of projecting away the clear cut (primal): first away
from the mono supplied by the horizontal quotient, then away from the
rest. Written on the dual side: kill R, by intersecting x first with
the kernel and then with R itself. -/
lemma bound (h : L.Integral)
    {x R : Cut U} (hx : Ratl x) (hR : Free R) (kill : L.Sends R ⊥)
    {y b : Cut V} (hy : Ratl y) (send : L.Sends x y)
    {t : ℝ} (ht : 0 < t)
    (law : sigma (layer ⊥ y) = (sigma (layer ⊥ b)).map (t * ·)) :
    (cost (R ⊓ x) - cost x + cost y) / t ≤ polygon ⊥ b (L.defc x y) := by
  obtain ⟨P,d,hd⟩ := h.onto
  have ker : pre d ⊥ = L.ker := by rw [← P.full,hd]; rfl
  -- z corresponds to the primal preimage under the mono
  obtain ⟨z,ez⟩ := pre_full d (x := L.lift x) (by rw [ker]; exact le_sup_right)
  have fk : Free L.ker := ker ▸ free_bot.pre _
  have rz : Ratl z := (rat_pre d _).mp
    (ez ▸ (show Ratl (L.lift x) from (h.pure.rat hx).sup fk.rat))
  have e : cost (R ⊓ x) ≤ cost (L.src x ⊓ L.ker) := by
    rw [← h.pure.pay (hR.rat.inf hx),L.src.inf]
    have a := (h.pure.free hR).inf_cost ((h.pure.rat hx).inf fk.rat)
    rw [← inf_assoc,inf_of_le_left (show _ ≤ L.ker from inf_le_left.trans kill.le)] at a
    exact a
  have c : cost (R ⊓ x) ≤ cost x - cost z := by
    have a := cost_submod (h.pure.rat hx) fk.rat
    rw [← Link.lift,ez,cost_pre d rz,h.pure.pay hx,fk.cost_zero,add_zero] at a
    exact e.trans (le_sub_iff_add_le'.mpr a)
  -- Compare to the fixed slope law
  have band := (P.pure.rat hy).band_bot
  have law' : sigma (layer ⊥ (P.view y)) = (sigma (layer ⊥ b)).map (t * ·) :=
    (band.sigma_eq hy.band_bot (by rw [← P.full]; exact P.pure.grade hy.band_bot)).trans law
  have le : z ≤ P.view y := by
    rw [← pre_le_pre d,← ez,hd]
    exact send.upper
  rw [defc,ez,← hd,dirDist_pre]
  refine le_trans ?_ (polygon_bound band ⟨rz,band.hi,le⟩ bot_le ht law')
  rw [P.pure.pay hy]
  exact div_le_div_of_nonneg_right (by linarith only [c]) ht.le

end Link.Integral

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
