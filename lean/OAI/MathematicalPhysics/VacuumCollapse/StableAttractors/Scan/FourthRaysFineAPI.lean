module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysCoarseAPI

/-!
# Fine paths: basic calculus

A finite-resolution additive error calculus for paths in phase space,
using an extrinsic log-frequency coordinate (`Fine`, `Approx`).
The main results are:

* Cheap operations on `Fine`: concatenate, jump across a straight
  segment, rescale momentum.
* From approximate trajectories to `Fine` via mean value.
* Conversely, regularize into genuine time and a C¹ approximate
  trajectory by integrating velocity in log coordinates and projecting
  back. In particular this does not need *a priori* Gronwall control even
  if crossing turbulent regions of a metric.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open Extensions
open scoped Price

open Set Node intervalIntegral

variable {g : X 4 → Mat 4} {D : Set (X 4)} {ε δ a b : ℝ} {z : ℝ → Node} {x y : Node}

/-! ### Additive calculus -/

namespace FinePath
variable (h : FinePath g D ε a b z)
include h

lemma ha : a ∈ Icc a b := ⟨le_rfl, h.le⟩
lemma hb : b ∈ Icc a b := ⟨h.le, le_rfl⟩

lemma nonneg : 0 ≤ ε := (norm_nonneg _).trans (h.error a h.ha a h.ha)

lemma integral_time {t u : ℝ} (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    (∫ v in t..u, rhs g (z v)).1 0 = u - t := by
  let T : X 4 × X 3 × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 4)).comp (.fst ..)
  change T (∫ v in t..u, rhs g (z v)) = _
  rw [← T.intervalIntegral_comp_comm
    (h.rhs_cont.mono (uIcc_subset_Icc ht hu)).intervalIntegrable]
  change (∫ _ in t..u, (1 : ℝ)) = _
  rw [integral_const, smul_eq_mul, mul_one]

lemma fine : Fine g D ε (z a) (z b) := ⟨_, _, _, h, rfl, rfl⟩

lemma congr {z' : ℝ → Node} (e : EqOn z' z (Icc a b)) : FinePath g D ε a b z' where
  le := h.le
  ok _ ht := e ht ▸ h.ok _ ht
  mem _ ht := e ht ▸ h.mem _ ht
  cont := h.cont.congr e
  rhs_cont := h.rhs_cont.congr (fun _ ht => congrArg _ (e ht))
  error _ ht _ hu := by
    rw [e ht, e hu, integral_congr (g := fun v => rhs g (z v))
      (fun _ hv => congrArg _ (e (uIcc_subset_Icc ht hu hv)))]
    exact h.error _ ht _ hu

lemma shift (d : ℝ) :
    FinePath g D ε (a - d) (b - d) (fun t => z (t + d)) := by
  have H : MapsTo (fun t => t + d) (Icc (a - d) (b - d)) (Icc a b) :=
    fun _ ht => ⟨sub_le_iff_le_add.mp ht.1, le_sub_iff_add_le.mp ht.2⟩
  refine ⟨sub_le_sub h.le le_rfl, fun _ ht => h.ok _ (H ht), fun _ ht => h.mem _ (H ht),
    h.cont.comp (by fun_prop) H, h.rhs_cont.comp (by fun_prop) H, ?_⟩
  intro t ht u hu
  rw [integral_comp_add_right (fun v => rhs g (z v))]
  exact h.error _ (H ht) _ (H hu)

lemma union {c : ℝ} (k : FinePath g D δ b c z) : FinePath g D (ε + δ) a c z := by
  have U := Icc_union_Icc_eq_Icc h.le k.le
  have hf : ContinuousOn (fun t => rhs g (z t)) (Icc a c) :=
    U ▸ h.rhs_cont.union_of_isClosed k.rhs_cont isClosed_Icc isClosed_Icc
  refine ⟨h.le.trans k.le, ?_, ?_, U ▸
    h.cont.union_of_isClosed k.cont isClosed_Icc isClosed_Icc, hf, ?_⟩
  · rw [← U]; exact fun t ht => Or.elim ht (h.ok t) (k.ok t)
  · rw [← U]; exact fun t ht => Or.elim ht (h.mem t) (k.mem t)
  intro t ht u hu
  have hb : b ∈ Icc a c := ⟨h.le, k.le⟩
  have split := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hf.mono (uIcc_subset_Icc ht hb)).intervalIntegrable
    (hf.mono (uIcc_subset_Icc hb hu)).intervalIntegrable
  let E s v := (z v).log - (z s).log - ∫ r in s..v, rhs g (z r)
  have H : ‖E t u‖ ≤ ‖E t b‖ + ‖E b u‖ := by
    rw [show E t u = E t b + E b u by unfold E; rw [← split]; abel]
    exact norm_add_le _ _
  rw [← U] at ht hu
  rcases ht with ht | ht <;> rcases hu with hu | hu
  · exact (h.error _ ht _ hu).trans (le_add_of_nonneg_right k.nonneg)
  · exact H.trans (add_le_add (h.error _ ht _ h.hb) (k.error _ k.ha _ hu))
  · rw [add_comm ε]; exact H.trans (add_le_add (k.error _ ht _ k.ha) (h.error _ h.hb _ hu))
  · exact (k.error _ ht _ hu).trans (le_add_of_nonneg_left h.nonneg)

lemma mono (hle : ε ≤ δ) : FinePath g D δ a b z :=
  { h with error := fun _ ht _ hu => (h.error _ ht _ hu).trans hle }

end FinePath
namespace Fine
variable (h : Fine g D ε x y)
include h

lemma start (s : ℝ) :
    ∃ b z, FinePath g D ε s b z ∧ z s = x ∧ z b = y := by
  obtain ⟨a, b, z, k, rfl, rfl⟩ := h
  have H := k.shift (a - s)
  rw [sub_sub_cancel] at H
  exact ⟨_, _, H, by rw [add_sub_cancel], by rw [sub_add_cancel]⟩

lemma trans {w : Node} (h' : Fine g D δ y w) : Fine g D (ε + δ) x w := by
  obtain ⟨a, b, p, hp, rfl, rfl⟩ := h
  obtain ⟨c, q, hq, e, rfl⟩ := h'.start b
  let r t := if t ≤ b then p t else q t
  have hl : EqOn r p (Icc a b) := fun _ ht => ite_eq_left ht.2
  have hr : EqOn r q (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · exact (hl hp.hb).trans e.symm
    · exact ite_eq_right hlt.not_ge
  exact ⟨_, _, _, (hp.congr hl).union (hq.congr hr), hl hp.ha, hr hq.hb⟩

lemma mono (he : ε ≤ δ) : Fine g D δ x y := by
  obtain ⟨_, _, _, k, rfl, rfl⟩ := h
  exact (k.mono he).fine

end Fine

lemma Node.unit_eq (x : Node) : x.unit = (x.t, x.x, x.dir) := rfl

lemma log_rhs_dil (g : X 4 → Mat 4) (x : Node) {k : ℝ} (hk : 0 < k) :
    rhs g (x.dil k) = rhs g x := by
  unfold rhs
  rw [unit_eq, unit_eq, dir_dil _ hk]
  rfl

lemma FinePath.dil (h : FinePath g D ε a b z) {k : ℝ} (hk : 0 < k) :
    FinePath g D ε a b (fun t => (z t).dil k) where
  le := h.le
  ok t ht := ok_dil (h.ok t ht) hk
  mem := h.mem
  cont := h.cont.fst.prodMk (h.cont.snd.fst.prodMk (h.cont.snd.snd.const_smul k))
  rhs_cont := h.rhs_cont.congr (fun t _ => log_rhs_dil g (z t) hk)
  error t ht u hu := by
    have E : ((z u).dil k).log - ((z t).dil k).log = (z u).log - (z t).log := by
      simp only [log, Prod.mk_sub_mk, dir_dil _ hk, lf_dil (h.ok _ ht) hk,
        lf_dil (h.ok _ hu) hk, add_sub_add_left_eq_sub]
      rfl
    simp_rw [E, log_rhs_dil _ _ hk]
    exact h.error t ht u hu

lemma Node.freq_unit (hx : x.ok) : x.unit.freq = 1 := len_dir hx
lemma Node.ok_unit (hx : x.ok) : x.unit.ok := ok_dil hx (inv_pos.mpr hx.pos)

lemma continuousAt_unit (hx : x.ok) : ContinuousAt unit x :=
  continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk
    (((continuous_len.continuousAt.comp continuousAt_snd.snd).inv₀ hx.pos.ne').smul
      continuousAt_snd.snd))

lemma continuousAt_rhs (hx : x.ok) (hg : TemporalAt 1 g x.pt) :
    ContinuousAt (rhs g) x := by
  let d (y : Node) := Ray.drhs g y.t y.z
  let r (y : Node) := Ray.rate g y.t y.z
  have hne := ok_iff.mp (ok_unit hx)
  have hd : ContinuousAt d x.unit :=
    (Ray.drhs_reg (k := 0) (t := x.unit.t) (z := x.unit.z) hg hne).continuousAt
  have hr : ContinuousAt r x.unit :=
    (Ray.rate_reg (k := 0) (t := x.unit.t) (z := x.unit.z) hg hne).continuousAt
  have E : rhs g = (fun y => (X.cons 1 (d y).1, (d y).2, r y)) ∘ unit := by
    funext y
    simp only [Function.comp_apply, d, Ray.drhs, Prod.fst_sub, Prod.smul_fst,
      smul_zero, sub_zero]
    rfl
  rw [E]
  exact ((continuousAt_const.xcons hd.fst).prodMk
    (hd.snd.prodMk hr)).comp (continuousAt_unit hx)

lemma continuousOn_rhs (hc : ContinuousOn z (Icc a b)) (hok : ∀ t ∈ Icc a b, (z t).ok)
    (hg : ∀ t ∈ Icc a b, TemporalAt 1 g (z t).pt) :
    ContinuousOn (fun t => rhs g (z t)) (Icc a b) :=
  fun _ ht => (continuousAt_rhs (hok _ ht) (hg _ ht)).comp_continuousWithinAt (hc _ ht)

lemma Fine.dil (h : Fine g D ε x y) {k : ℝ} (hk : 0 < k) : Fine g D ε (x.dil k) (y.dil k) := by
  obtain ⟨_, _, _, H, rfl, rfl⟩ := h
  exact (H.dil hk).fine

lemma Fine.refl (hx : x.ok) (hm : x.pt ∈ D) : Fine g D 0 x x := by
  refine ⟨0, 0, fun _ => x,
    ⟨le_rfl, fun _ _ => hx, fun _ _ => hm, continuousOn_const, continuousOn_const, ?_⟩,
    rfl, rfl⟩
  intro t ht u hu
  rw [show t = u by price only [ht, hu], integral_same, sub_self, sub_zero, norm_zero]

/-! ### Approximate trajectories -/

private lemma primitive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContinuousOn f (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) (c : E) :
    ∃ F : ℝ → E, (∀ u ∈ Icc a b, F u = c + ∫ v in t..u, f v) ∧
      (∀ u ∈ Icc a b, HasDerivAt F (f u) u) := by
  let r := projIcc a b (ht.1.trans ht.2)
  let g x := f (r x)
  have hc : Continuous g := hf.domRestrict.comp continuous_projIcc
  have eq : EqOn g f (Icc a b) := fun _ hu => by unfold g r; rw [projIcc_of_mem _ hu]
  refine ⟨fun u => c + ∫ v in t..u, g v, fun u hu =>
    congrArg _ (integral_congr (eq.mono (uIcc_subset_Icc ht hu))), ?_⟩
  intro u hu
  rw [← eq hu]
  exact (integral_hasDerivAt_right (hc.intervalIntegrable t u)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

lemma finePath_of_deriv (hab : a ≤ b) (hok : ∀ t ∈ Icc a b, (z t).ok)
    (hm : ∀ t ∈ Icc a b, (z t).pt ∈ D)
    (hc : ContinuousOn z (Icc a b))
    (hg : ∀ t ∈ Icc a b, TemporalAt 1 g (z t).pt)
    (h : ∀ t ∈ Icc a b, ∃ v,
      HasDerivWithinAt (fun u => (z u).log) v (Icc a b) t ∧ dist v (rhs g (z t)) ≤ ε) :
    FinePath g D ((b - a) * ε) a b z := by
  have hc' := continuousOn_rhs hc hok hg
  refine ⟨hab, hok, hm, hc, hc', ?_⟩
  intro t ht u hu
  choose! v dv bv using h
  obtain ⟨F, eq, dF⟩ := primitive hc' ht (z t).log
  have H := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => (z s).log - F s) (f' := fun s => v s - rhs g (z s)) (C := ε)
    (fun s hs => (dv s hs).sub (dF s hs).hasDerivWithinAt)
    (fun s hs => by rw [← dist_eq_norm]; exact bv s hs) ht hu
  rw [eq t ht, integral_same, add_zero, sub_self, sub_zero, eq u hu, ← sub_sub] at H
  rw [mul_comm]
  exact H.trans (mul_le_mul_of_nonneg_left (by price only [ht, hu])
    (dist_nonneg.trans (bv t ht)))

abbrev LogPhase := X 4 × X 3 × ℝ

/-- Velocity in log phase space given the base velocity
and the covector velocity divided by frequency. -/
def logVel (x : Node) (v : X 4) (n : X 3) : LogPhase :=
  (v, n - (x.dir ⬝ᵥ n) • x.dir, x.dir ⬝ᵥ n)

lemma deriv_logVel {s : Set ℝ} {t : ℝ} {v : Node} (hd : HasDerivWithinAt z v s t)
    (hx : (z t).ok) :
    HasDerivWithinAt (fun u => (z u).log)
      (logVel (z t) v.pt ((z t).freq⁻¹ • v.p)) s t := by
  have dz := (ContinuousLinearMap.snd ..).hasFDerivAt.comp_hasDerivWithinAt _ hd
  have dt := (ContinuousLinearMap.fst ..).hasFDerivAt.comp_hasDerivWithinAt _ hd
  have dx := (ContinuousLinearMap.fst ..).hasFDerivAt.comp_hasDerivWithinAt _ dz
  have dpt := (X.consEquiv 3).hasFDerivAt.comp_hasDerivWithinAt _ (dt.prodMk dx)
  have dp := (ContinuousLinearMap.snd ..).hasFDerivAt.comp_hasDerivWithinAt _ dz
  change HasDerivWithinAt (fun u => (z u).p) v.p s t at dp
  have df := (differentiableAt_len (ok_iff.mp hx)).hasFDerivAt.comp_hasDerivWithinAt _ dp
  rw [fderiv_len (ok_iff.mp hx)] at df
  change HasDerivWithinAt (fun u => (z u).freq) ((z t).p ⬝ᵥ v.p / (z t).freq) s t at df
  -- The identity is just the product rule on (p/‖p‖₂, log ‖p‖₂).
  let f := (z t).freq
  let d := (z t).p ⬝ᵥ v.p / f
  have radial : (z t).dir ⬝ᵥ f⁻¹ • v.p = d / f := by
    rw [dir, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    unfold d f; ring
  rw [logVel, radial, dir, ← mul_smul, sub_eq_add_neg, ← neg_smul,
    show -(d / f * f⁻¹) = -d / f ^ 2 by ring]
  exact dpt.prodMk (((df.inv hx.pos.ne').smul dp).prodMk (df.log hx.pos.ne'))

lemma rhs_eq_unit (hx : x.ok) :
    rhs g x = logVel x (X.cons 1 (Ray.rhs g 0 x.t x.unit.z).1) (Ray.rhs g 0 x.t x.unit.z).2 := by
  unfold rhs Ray.rate
  rw [show Ray.freq x.unit.z = 1 from freq_unit hx, one_pow, div_one]
  rfl

lemma log_rhs_eq (hx : x.ok) :
    rhs g x =
      logVel x (X.cons 1 (Ray.rhs g 0 x.t x.z).1) (x.freq⁻¹ • (Ray.rhs g 0 x.t x.z).2) := by
  rw [rhs_eq_unit hx, show x.unit.z = Ray.dil x.freq⁻¹ x.z from rfl,
    Ray.rhs_dil g (inv_pos.mpr hx.pos)]
  rfl

lemma len_le_twice (v : X 3) : len v ≤ 2 * ‖v‖ := by
  refine (len_le v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Fintype.card_fin, Real.sqrt_le_iff]
  norm_num

lemma abs_dot_dir (hx : x.ok) (v : X 3) : |x.dir ⬝ᵥ v| ≤ 2 * ‖v‖ :=
  (abs_dot_le _ _).trans (by rw [len_dir hx, one_mul]; exact len_le_twice _)

lemma Node.norm_dir (hx : x.ok) : ‖x.dir‖ ≤ 1 := (norm_le_len _).trans_eq (len_dir hx)

lemma norm_logVel (hx : x.ok) {q : X 4} {v : X 3} (hq : ‖q‖ ≤ ε) (hv : ‖v‖ ≤ ε) :
    ‖logVel x q v‖ ≤ 10 * ε := by
  have hd := abs_dot_dir hx v
  refine max_le (hq.trans (by price only [hq])) (max_le ((norm_sub_le _ _).trans ?_) (by
    change |x.dir ⬝ᵥ v| ≤ _
    price only [hv, hd]))
  rw [norm_smul]
  price only [hv, hd, norm_dir hx]

lemma logVel_sub (x : Node) (q r : X 4) (v w : X 3) :
    logVel x (q - r) (v - w) = logVel x q v - logVel x r w := by
  rw [logVel, dotProduct_sub, sub_smul, sub_sub_sub_comm]
  rfl

lemma finePath_of_approx (hab : a ≤ b) (hok : ∀ t ∈ Icc a b, (z t).ok)
    (hm : ∀ t ∈ Icc a b, (z t).pt ∈ D)
    (hg : ∀ t ∈ Icc a b, TemporalAt 1 g (z t).pt)
    (h : ∀ t ∈ Icc a b, ∃ v : Node, HasDerivWithinAt z v (Icc a b) t ∧
      |v.t - 1| ≤ ε ∧
      ‖v.x - (Ray.rhs g 0 (z t).t (z t).z).1‖ ≤ ε ∧
      ‖v.p - (Ray.rhs g 0 (z t).t (z t).z).2‖ ≤ ε * (z t).freq) :
    FinePath g D ((b - a) * (10 * ε)) a b z := by
  refine finePath_of_deriv hab hok hm (fun t ht => ?_) hg ?_
  · obtain ⟨_, hd, _⟩ := h t ht
    exact hd.continuousWithinAt
  intro t ht
  obtain ⟨v, hd, hdt, hdx, hdp⟩ := h t ht
  have ho := hok t ht
  refine ⟨_, deriv_logVel hd ho, ?_⟩
  rw [log_rhs_eq ho, dist_eq_norm, ← logVel_sub]
  refine norm_logVel ho ?_ ?_
  · rw [pt, Ray.event, ← X.cons_sub, X.norm_cons]
    exact max_le hdt hdx
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ho.pos.le),
      inv_mul_le_iff₀ ho.pos, mul_comm]
    exact hdp

lemma FinePath.flow (ht : x.t ≤ b) (h : Ray.Segment g x.t b x.z D) :
    FinePath g D 0 x.t b (fun t => (t, Ray.flow g 0 x.t t x.z)) := by
  have h' {t} (ht : t ∈ Icc x.t b) := h.mono (Icc_subset_uIcc ht)
  rw [show (0 : ℝ) = (b - x.t) * (10 * 0) by ring]
  refine finePath_of_approx ht (fun _ ht => (h' ht).flows.freq_pos)
    (fun _ ht => (h' ht).mem) (fun _ ht => ?_) ?_
  · have H := (h' ht).flows.good.metric
    exact ⟨H.smooth.of_le (by decide), H.eventually_temporal⟩
  intro t ht
  refine ⟨_, ((hasDerivAt_id' t).prodMk (h' ht).flows.hasDerivAt).hasDerivWithinAt, ?_⟩
  simp [Node.t, Node.x, Node.z, Node.p]

lemma Fine.flow (ht : x.t ≤ b) (h : Ray.Segment g x.t b x.z D) :
    Fine g D 0 x (b, Ray.flow g 0 x.t b x.z) :=
  ⟨_, _, _, FinePath.flow ht h, by rw [Ray.flow_self], rfl⟩

/-! ### Projection from log phase space -/

open Real (exp)

namespace LogPhase

def project (q : LogPhase) : Node := Node.mk q.1 (exp q.2.2 • q.2.1)

lemma continuous_project : Continuous project :=
  ((continuous_apply _).comp continuous_fst).prodMk
    (continuous_fst.xtail.prodMk
      ((Real.continuous_exp.comp continuous_snd.snd).smul continuous_snd.fst))

lemma pt_project (q : LogPhase) : (project q).pt = q.1 := pt_mk _ _

lemma freq_project (q : LogPhase) : (project q).freq = exp q.2.2 * len q.2.1 := by
  change len (exp _ • _) = _
  rw [len_smul, abs_of_pos (Real.exp_pos _)]

lemma project_log (hx : x.ok) : project x.log = x := by
  change Node.mk x.pt (exp x.lf • x.dir) = _
  rw [exp_lf hx, freq_smul_dir hx, mk_pt_p]

lemma len_near {q : LogPhase} (hx : x.ok) (hq : dist q x.log ≤ ε) :
    |len q.2.1 - 1| ≤ 2 * ε := by
  rw [← len_dir hx]
  refine (abs_len_sub_len_le _ _).trans ((len_le_twice _).trans ?_)
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (max_le_iff.mp (max_le_iff.mp hq).2).1 (by norm_num)

lemma near_project {q : LogPhase} (hx : x.ok) (hq : dist q x.log ≤ ε) (he : ε ≤ 0.01) :
    (project q).ok ∧ x.gap (project q) ≤ 10 * ε := by
  have hl := len_near hx hq
  have hp : 0 < len q.2.1 := by price only [hl, he]
  have ho : (project q).ok := by
    rw [ok, freq_project]; exact mul_pos (Real.exp_pos _) hp
  have h0 := dist_nonneg.trans hq
  suffices dist (project q).log q ≤ 4 * ε by
    rw [gap_comm]
    exact ⟨ho, (dist_triangle _ q _).trans ((add_le_add this hq).trans (by price only [h0]))⟩
  change max (dist (project q).pt q.1)
    (max (dist (project q).dir q.2.1) |(project q).lf - q.2.2|) ≤ _
  rw [pt_project, dist_self]
  refine max_le (by price only [h0]) (max_le ?_ ?_)
  · have h := freq_smul_dir ho
    rw [freq_project, mul_smul] at h
    have e := smul_right_injective _ (Real.exp_ne_zero _) h
    calc
      dist (project q).dir q.2.1 = ‖(1 - len q.2.1) • (project q).dir‖ := by
        rw [sub_smul, one_smul, e, dist_eq_norm]
      _ ≤ _ := by
        rw [norm_smul]
        price only [hl, norm_dir ho]
  · rw [lf, freq_project, Real.log_mul (Real.exp_ne_zero _) hp.ne',
      Real.log_exp, add_sub_cancel_left]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h
    price only [hl, he, h, Real.log_le_sub_one_of_pos hp]

end LogPhase
open LogPhase

lemma Node.eq_of_gap (hx : x.ok) (hy : y.ok) (e : x.gap y = 0) : x = y := by
  rw [← project_log hx, ← project_log hy, dist_eq_zero.mp e]

/-- Rapidly traverse a short continuous path. -/
lemma Fine.quick (hc : ContinuousOn z (Icc 0 1)) (hok : ∀ t ∈ Icc 0 1, (z t).ok)
    (hm : ∀ t ∈ Icc 0 1, (z t).pt ∈ D) (hg : ∀ p ∈ D, TemporalAt 1 g p)
    (hb : ∀ t ∈ Icc 0 1, (z 0).gap (z t) ≤ ε) :
    Fine g D (3 * ε) (z 0) (z 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases (gap_nonneg.trans (hb 1 h1)).eq_or_lt with e | he
  · rw [← eq_of_gap (hok _ h0) (hok _ h1)
      (((hb _ h1).trans_eq e.symm).antisymm gap_nonneg), ← e, mul_zero]
    exact Fine.refl (hok _ h0) (hm _ h0)
  have hc' := continuousOn_rhs hc hok (fun _ ht => hg _ (hm _ ht))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  have hC0 := (norm_nonneg _).trans (hC 0 h0)
  let d := ε / (C + 1)
  have hd : 0 < d := div_pos he (by price only [hC0])
  have M : MapsTo (fun t => t / d) (Icc 0 d) (Icc 0 1) :=
    fun _ ht => ⟨div_nonneg ht.1 hd.le, (div_le_one hd).mpr ht.2⟩
  have cm : ContinuousOn (fun t => t / d) (Icc 0 d) := continuousOn_id.div_const _
  refine ⟨0, d, fun t => z (t / d), ⟨hd.le, fun _ ht => hok _ (M ht), fun _ ht => hm _ (M ht),
    hc.comp cm M, hc'.comp cm M, ?_⟩, congrArg z (zero_div d), congrArg z (div_self hd.ne')⟩
  intro t ht u hu
  have hCd : C * |u - t| ≤ ε := by
    refine (mul_le_mul_of_nonneg_left (show |u - t| ≤ d by price only [ht, hu]) hC0).trans ?_
    unfold d
    price only [hC0, he]
  rw [show 3 * ε = (ε + ε) + ε by ring]
  refine (norm_sub_le _ _).trans (add_le_add ?_
    ((norm_integral_le_of_norm_le_const ?_).trans hCd))
  · rw [← dist_eq_norm]
    exact (gap_triangle _ (z 0) _).trans
      (add_le_add ((gap_comm _ _).trans_le (hb _ (M hu))) (hb _ (M ht)))
  · exact fun _ hv => hC _ (M (uIcc_subset_Icc ht hu (Ioc_subset_Icc_self hv)))

lemma Fine.jump (hx : x.ok) (hy : y.ok)
    (hg : ∀ p ∈ D, TemporalAt 1 g p)
    (hD : segment ℝ x.pt y.pt ⊆ D)
    (hxy : x.gap y ≤ 0.01) :
    Fine g D (100 * x.gap y) x y := by
  let q (t : ℝ) := x.log + t • (y.log - x.log)
  let z t := project (q t)
  have h0 : z 0 = x := by unfold z q; rw [zero_smul, add_zero, project_log hx]
  have h1 : z 1 = y := by unfold z q; rw [one_smul, add_sub_cancel, project_log hy]
  have hc : ContinuousOn z (Icc 0 1) :=
    (continuous_project.comp (continuous_const.add
      (continuous_id.smul continuous_const))).continuousOn
  have hq {t} (ht : t ∈ Icc (0 : ℝ) 1) : dist (q t) x.log ≤ x.gap y := by
    unfold q
    rw [gap_comm, gap, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by price only [ht])
  have hm : ∀ t ∈ Icc 0 1, (z t).pt ∈ D := by
    intro t ht
    apply hD
    unfold z
    rw [pt_project, segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have H {t} (ht : t ∈ Icc (0 : ℝ) 1) := near_project hx (hq ht) hxy
  have h := Fine.quick hc (fun _ ht => (H ht).1) hm hg (ε := 10 * x.gap y)
    (fun _ ht => by rw [h0]; exact (H ht).2)
  rw [h0, h1] at h
  exact h.mono (by price only [show 0 ≤ x.gap y from gap_nonneg])

/-! ### Regularization -/

namespace LogPhase

def push (q v : LogPhase) : Ray.Phase 3 :=
  (X.tail v.1, exp q.2.2 • (v.2.1 + v.2.2 • q.2.1))

lemma continuous_push : Continuous (Function.uncurry push) :=
  continuous_snd.fst.xtail.prodMk
    ((Real.continuous_exp.comp continuous_fst.snd.snd).smul
      (continuous_snd.snd.fst.add (continuous_snd.snd.snd.smul continuous_fst.snd.fst)))

lemma deriv_project {q : ℝ → LogPhase} {v : LogPhase} {t : ℝ}
    (hd : HasDerivAt q v t) :
    HasDerivAt (fun u => (project (q u)).z) (push (q t) v) t := by
  rw [push, smul_add, ← mul_smul]
  exact hd.fst_val.xtail.prodMk (hd.snd_val.snd_val.exp.smul hd.snd_val.fst_val)

lemma dist_node (x y : Node) :
    dist x y = max (dist x.pt y.pt) (dist x.p y.p) := by
  change max _ (max _ _) = _
  rw [← max_assoc, dist_pt]
  rfl

lemma residual_push {C : ℝ} (hx : x.ok) (he : ε ≤ 0.01) (hC : 1 ≤ C)
    (hv : ‖Ray.rhs g 0 x.t x.unit.z‖ ≤ C)
    (hlip : ∀ y : Node, dist x.unit y ≤ ε →
      dist (Ray.rhs g 0 x.t x.unit.z) (Ray.rhs g 0 y.t y.z) ≤ C * ε)
    {q : LogPhase} (hq : dist q x.log ≤ ε) :
    let v := push q (rhs g x) - Ray.rhs g 0 (project q).t (project q).z
    ‖v.1‖ ≤ 100 * C * ε ∧ ‖v.2‖ ≤ 100 * C * ε * (project q).freq := by
  have h0 := dist_nonneg.trans hq
  obtain ⟨hq₁, hq₂⟩ := max_le_iff.mp hq
  have hd : dist q.2.1 x.dir ≤ ε := (max_le_iff.mp hq₂).1
  let y := Node.mk q.1 q.2.1
  let u := Ray.rhs g 0 x.t x.unit.z
  let v := Ray.rhs g 0 y.t y.z
  have hdiff : ‖u - v‖ ≤ C * ε := by
    rw [← dist_eq_norm]
    apply hlip
    rw [dist_comm, dist_node, pt_mk]
    exact max_le hq₁ hd
  obtain ⟨hdx, hdp⟩ := max_le_iff.mp hdiff
  rw [rhs_eq_unit hx, freq_project, show (project q).t = y.t from rfl,
    show (project q).z = Ray.dil (exp q.2.2) y.z from rfl, Ray.rhs_dil _ (Real.exp_pos _)]
  let a := x.dir ⬝ᵥ u.2
  constructor
  · change ‖X.tail (X.cons 1 u.1) - v.1‖ ≤ _
    rw [X.tail_cons]
    exact hdx.trans (by price only [h0, hC])
  change ‖exp _ • (u.2 - a • x.dir + a • q.2.1) - exp _ • v.2‖ ≤ _
  have ha : |a| ≤ 2 * C :=
    (abs_dot_dir hx u.2).trans (mul_le_mul_of_nonneg_left (max_le_iff.mp hv).2 (by norm_num))
  have ha' : ‖a • (q.2.1 - x.dir)‖ ≤ 2 * C * ε := by
    rw [norm_smul, ← dist_eq_norm]
    exact mul_le_mul ha hd dist_nonneg (by price only [hC])
  rw [← smul_sub, show u.2 - a • x.dir + a • q.2.1 - v.2 =
    u.2 - v.2 + a • (q.2.1 - x.dir) by rw [smul_sub]; abel, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm (100 * C * ε)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (norm_add_le _ _).trans ((add_le_add hdp ha').trans ?_)
  have hlo : 0.5 ≤ len q.2.1 := by price only [len_near hx hq, he]
  price only [hC, h0, hlo]

end LogPhase

/-- Regularize by integrating the ray field along the path
and projecting from log coordinates. Start the path parameter at
the first node's time (see `Fine.start`). -/
lemma FinePath.regularize {C : ℝ} (h : FinePath g D ε a b z)
    (start : (z a).t = a)
    (he : ε ≤ 0.01) (hC : 1 ≤ C)
    (hv : ∀ x : Node, x.freq = 1 → x.pt ∈ D →
      ‖Ray.rhs g 0 x.t x.z‖ ≤ C)
    (hlip : ∀ x y : Node, x.freq = 1 → x.pt ∈ D → dist x y ≤ ε →
      dist (Ray.rhs g 0 x.t x.z) (Ray.rhs g 0 y.t y.z) ≤ C * ε) :
    ∃ w : ℝ → Ray.Phase 3,
      Approx g (100 * C * ε) a b w ∧
      w a = (z a).z ∧
      ∀ t ∈ Icc a b, (z t).gap (t, w t) ≤ 10 * ε := by
  obtain ⟨q, hq, dq⟩ := primitive h.rhs_cont h.ha (z a).log
  let w t := (project (q t)).z
  have qt {t} (ht : t ∈ Icc a b) : project (q t) = (t, w t) := by
    refine Prod.ext ?_ rfl
    rw [hq t ht]
    change (z a).t + (∫ v in a..t, rhs g (z v)).1 0 = t
    rw [start, h.integral_time h.ha ht, add_sub_cancel]
  have near {t} (ht : t ∈ Icc a b) : dist (q t) (z t).log ≤ ε := by
    rw [dist_comm, dist_eq_norm, hq t ht, ← sub_sub]
    exact h.error _ h.ha _ ht
  have dw {t} (ht : t ∈ Icc a b) : HasDerivAt w (push (q t) (rhs g (z t))) t :=
    deriv_project (dq t ht)
  have residual {t} (ht : t ∈ Icc a b) :
      ‖(deriv w t - Ray.rhs g 0 t (w t)).1‖ ≤ 100 * C * ε ∧
      ‖(deriv w t - Ray.rhs g 0 t (w t)).2‖ ≤ 100 * C * ε * Ray.freq (w t) := by
    have ho := h.ok _ ht
    have hf := freq_unit ho
    have hm := h.mem _ ht
    have H := residual_push (g := g) ho he hC (hv (z t).unit hf hm)
      (fun y => hlip (z t).unit y hf hm) (near ht)
    rw [qt ht] at H
    rw [(dw ht).deriv]
    exact H
  have hn {t} (ht : t ∈ Icc a b) := near_project (h.ok _ ht) (near ht) he
  refine ⟨w, ⟨h.le, fun _ hu => (hn hu).1,
    fun _ hu => (dw hu).differentiableAt, ?_,
    fun _ hu => (residual hu).1, fun _ hu => (residual hu).2⟩, ?_, ?_⟩
  · have cq : ContinuousOn q (Icc a b) :=
      fun _ ht => (dq _ ht).continuousAt.continuousWithinAt
    exact (continuous_push.comp_continuousOn (cq.prodMk h.rhs_cont)).congr
      (fun _ hu => (dw hu).deriv)
  · unfold w
    rw [hq _ h.ha, integral_same, add_zero, project_log (h.ok _ h.ha)]
  · intro t ht
    rw [← qt ht]
    exact (hn ht).2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
