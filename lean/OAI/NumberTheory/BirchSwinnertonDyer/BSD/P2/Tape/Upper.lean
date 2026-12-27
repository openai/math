module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sweep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Subdivision
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GoodAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Prefix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Degree

/-!
# Upper bound on degree of an induced cut

We subdivide by bisection of time and depth, using weak approximation
for each fixed penalty, then increase the penalty.
For the prefix rank condition we also test intersections with
cylinders from a clear coefficient cut, so the result can serve
as well to deduce behavior on generic kernels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2
open SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

variable {A : Arith}

namespace Tape

variable {F : Level} {p q r : Profile} {w : ℝ}
    (T : Tape A) {X : A.C} {s : Cut X}

lemma Inc.slice (g : Inc F w p q)
    (P : Profile → Profile → Prop)
    (trans : ∀ {p r q}, Inc F w p r → Inc F w r q → P p r → P r q → P p q)
    (thin : ∃ δ > 0, ∀ z {p q}, Inc F w p q →
      (q-p).Within F z δ → P p q) : P p q := by
  obtain ⟨δ,hδ,t⟩ := thin
  refine Profile.bisect hδ (fun p q => Safe F w q → P p q) ?_ ?_ g.reg g.hi.reg g.le g.hi
  · intro p r q hp hr _ pr rq a b h
    have i : Inc F w r q := ⟨hr,h,rq⟩
    exact trans ⟨hp,i.lo,pr⟩ i (a i.lo) (b h)
  · exact fun hp _ le y v h => t y ⟨hp,h,le⟩ v

/-- Portion of a grade over the tape prefix `e` and coefficient cut `u`. -/
def stripe (q : Profile) (e : Cut (T.obj w)) (u : Cut X) :=
  T.wall w q X ⊔ e ⊗ₖ u

lemma size_stripe {e} (he : T.kernel w q ≤ e) (u : Cut X) :
    size (T.stripe q e u) =
    size (T.wall w q X) + (size e - size (T.kernel w q)) * size u := by
  rw [stripe, slotMod, wall, cylL, ← tensorCut_inf_inf, inf_of_le_left he, top_inf_eq]
  simp only [size_tensorCut]
  ring

lemma stripe_top {e} (he : T.kernel w q ≤ e) :
    T.stripe q e (⊤ : Cut X) = e ⊗ₖ ⊤ :=
  sup_of_le_right (tensorCut_mono he le_rfl)

section
variable [T.Base]

lemma shield_inf (h : Safe F w q) (u v : Cut X) :
    T.shield w q (u ⊓ v) = T.shield w q u ⊓ T.shield w q v := by
  apply eq_of_le_of_size_eq
  · exact le_inf (sup_le_sup le_rfl (tensorCut_mono le_rfl inf_le_left))
      (sup_le_sup le_rfl (tensorCut_mono le_rfl inf_le_right))
  · have j := size_inf_add_size_sup (T.shield w q u) (T.shield w q v)
    have sup : T.shield w q (u ⊔ v) = T.shield w q u ⊔ T.shield w q v := by
      simp only [shield, tensorCut_sup]
      ac_rfl
    rw [← sup, T.size_shield h, T.size_shield h, T.size_shield h, slotMod] at j
    rw [T.size_shield h]
    linarith only [j]

omit [T.Base] in
lemma shield_clip {e} (he : T.kernel w q ≤ e) (u : Cut X) :
    T.shield w q u ⊓ (e ⊗ₖ ⊤) = T.stripe q e u := by
  rw [shield, stripe, wall, cylL, sup_inf_assoc_of_le _ (tensorCut_mono he le_rfl),
    ← tensorCut_inf_inf, top_inf_eq, inf_top_eq]

lemma shield_inf_stripe (h : Safe F w q) {e} (he : T.kernel w q ≤ e) (v u : Cut X) :
    T.shield w q v ⊓ T.stripe q e u = T.stripe q e (v ⊓ u) := by
  rw [← T.shield_clip he, ← inf_assoc, ← T.shield_inf h, T.shield_clip he]

lemma stripe_inf_wall (k : Inc F w r q) (e) (u : Cut X) :
    T.stripe q e u ⊓ T.wall w r X = T.stripe q (e ⊓ T.kernel w r) u := by
  rw [stripe, stripe, sup_inf_assoc_of_le _ (T.wall_anti k X)]
  unfold wall cylL
  rw [← tensorCut_inf_inf, inf_top_eq]

lemma stripe_sup_wall (k : Inc F w r q) (e) (u : Cut X) :
    T.stripe q e u ⊔ T.wall w r X = T.stripe r (e ⊔ T.kernel w r) u := by
  rw [sup_comm, stripe, ← sup_assoc, sup_of_le_left (T.wall_anti k X), stripe, sup_tensorCut,
    sup_comm (e ⊗ₖ u), ← sup_assoc]
  rw [sup_of_le_left (show T.kernel w r ⊗ₖ u ≤ T.wall w r X from tensorCut_mono le_rfl le_top)]

end

/-- Bound to prove for a grade; trace over an arbitrary tape prefix, allowing
intersection with the cylinder of a clear coefficient cut as well. -/
private def traceGood (w : ℝ) (s u : Cut X) (ε : ℝ) (p q : Profile) : Prop :=
  ∀ e, T.kernel w q ≤ e → e ≤ T.kernel w p →
    size (T.induced w p q s ⊓ T.stripe q e u) ≤
      size (T.wall w q X) + (size e - size (T.kernel w q)) * size (s ⊓ u) +
        (q.mu-p.mu) * ε

private lemma trace_trans [T.Base] (s u : Cut X) (ε : ℝ)
    (g : Inc F w p r) (k : Inc F w r q)
    (a : T.traceGood w s u ε p r) (b : T.traceGood w s u ε r q) :
    T.traceGood w s u ε p q := by
  intro e l h
  have t := size_inf_add_size_sup (T.induced w p q s ⊓ T.stripe q e u) (T.wall w r X)
  have inj : (T.induced w p q s ⊓ T.stripe q e u) ⊓ T.wall w r X ≤
      T.induced w r q s ⊓ T.stripe q (e ⊓ T.kernel w r) u := by
    rw [← T.induced_inf_wall g, ← T.stripe_inf_wall k]
    exact le_inf (inf_le_inf inf_le_left le_rfl) (inf_le_inf inf_le_right le_rfl)
  have prj : T.induced w p q s ⊓ T.stripe q e u ⊔ T.wall w r X ≤
      T.induced w p r s ⊓ T.stripe r (e ⊔ T.kernel w r) u := by
    rw [← T.induced_sup_wall g k, ← T.stripe_sup_wall k]
    exact le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl)
  have low := (size_mono inj).trans (b _ (le_inf l (T.kernel_antitone w k.reg.nonneg k.le))
    inf_le_right)
  have high := (size_mono prj).trans (a _ le_sup_right (sup_le h
    (T.kernel_antitone w g.reg.nonneg g.le)))
  rw [slotMod e] at high
  linarith only [low, high, t]

variable [Shifts A] [H.Good A] {T} [T.Good] [Neutral X] {u : Cut X}

private lemma trace_all (hs : T.Core F s) (hu : Clear u)
    (g : Inc F w p q) {ε : ℝ} (he : 0 < ε) : T.traceGood w s u ε p q := by
  refine g.slice _ (fun g k ↦ trace_trans T s u ε g k) ?_
  obtain ⟨δ,hδ,t⟩ := hs.induced_thin he
  refine ⟨δ,hδ, fun y {p q} k hw e l _ ↦ ?_⟩
  have close := (dirDist_inf_right_le _ _ (T.stripe q e u)).trans (t k y hw)
  have m := (size_sub_le_dirDist ..).trans close
  rw [T.shield_inf_stripe k.hi l, T.size_stripe l, ((hs.orbit).inf (T.orbit_clear F hu)).size] at m
  exact sub_le_iff_le_add'.mp m

private lemma le_of_scaled {a b c : ℝ} (h : ∀ ε > (0 : ℝ), a ≤ b + c * ε) : a ≤ b := by
  have t : Tendsto (fun ε => b + c * ε) (𝓝[>] 0) (𝓝 b) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul c)).const_add b)
  exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono h)

lemma Core.induced_trace (hs : T.Core F s) (g : Inc F w p q) (hu : Clear u)
    (e) (l : T.kernel w q ≤ e) (h : e ≤ T.kernel w p) :
    size (T.induced w p q s ⊓ T.stripe q e u) ≤
      size (T.wall w q X) + (size e - size (T.kernel w q)) * size (s ⊓ u) :=
  le_of_scaled fun _ he => trace_all hs hu g he e l h

lemma Core.induced_prefix (hs : T.Core F s) (g : Inc F w p q)
    (e) (l : T.kernel w q ≤ e) (h : e ≤ T.kernel w p) :
    size (T.induced w p q s ⊓ e ⊗ₖ ⊤) - size (T.wall w q X) ≤
      size s * (size e - size (T.kernel w q)) := by
  rw [sub_le_iff_le_add', mul_comm, ← T.stripe_top l]
  simpa only [inf_top_eq] using hs.induced_trace g (clear_top X) e l h

variable (T)

lemma rational_safe (h : Safe F w p) : Rational (T.kernel w p) :=
  T.rational_kernel h.reg.nonneg h.reg.compact h.reg.bv

lemma rational_wall (h : Safe F w p) (Y : A.C) : Rational (T.wall w p Y) :=
  (T.rational_safe h).tensor (rational_top _)

/-- Degree excess of the induced cut over prediction (to be shown zero). -/
def degreeExcess (w : ℝ) (p q : Profile) (s : Cut X) : ℝ :=
  cutDeg (T.induced w p q s) - cutDeg (T.wall w q X) -
    ((cutDeg (T.kernel w p) - cutDeg (T.kernel w q)) * size s +
      (q.nu-p.nu) * cutDeg s)

section
omit [Neutral X]

lemma rat_induced_left (g : Inc F w p r) (k : Inc F w r q)
    (ri : Rational (T.induced w p q s)) : Rational (T.induced w p r s) := by
  rw [← T.induced_sup_wall g k]
  exact ri.sup (T.rational_wall g.hi X)

lemma rat_induced_right (g : Inc F w p r)
    (ri : Rational (T.induced w p q s)) : Rational (T.induced w r q s) := by
  rw [← T.induced_inf_wall g]
  exact ri.inf (T.rational_wall g.hi X)

lemma degreeExcess_le (g : Inc F w p r) (k : Inc F w r q)
    (ri : Rational (T.induced w p q s)) :
    T.degreeExcess w p q s ≤ T.degreeExcess w p r s + T.degreeExcess w r q s := by
  have l := ri.supermodular (T.rational_wall g.hi X)
  rw [T.induced_sup_wall g k, T.induced_inf_wall g] at l
  unfold degreeExcess
  linarith only [l]

lemma sat_induced_join (g : Inc F w p r) (k : Inc F w r q)
    (ri : Rational (T.induced w p q s))
    (h : T.degreeExcess w p r s + T.degreeExcess w r q s ≤ T.degreeExcess w p q s) :
    sat (T.induced w p r s) = sat (T.induced w p q s) ⊔ sat (T.wall w r X) := by
  have rw' := T.rational_wall g.hi X
  have l : Saturated (sat (T.induced w p q s) ⊔ sat (T.wall w r X)) := by
    rw [← ri.supermodular_le_iff rw', T.induced_sup_wall g k, T.induced_inf_wall g]
    unfold degreeExcess at h
    linarith only [h]
  rw [← l.sat_liftCut, liftCut_sup, ri.liftCut_sat, rw'.liftCut_sat, T.induced_sup_wall g k]

end

variable {T}

open MeasureTheory NNReal BSD.H.Bundles

private lemma pen_integrable (hs : T.Core F s) (n : ℝ≥0) (p : Profile) :
    Integrable (fun z => p z * (cutD X).penalty (T.tr z s) n) := by
  have k := (cutD X).penalty_lipschitz n
  apply p.integrable.mul_bdd (k.continuous.comp hs.continuous_tr).aestronglyMeasurable
    (c := n * size s + ‖(cutD X).penalty ⊥ n‖)
  refine .of_forall fun z => ?_
  have h := k.dist_le_mul (T.tr z s) ⊥
  rw [dist_eq_norm] at h
  replace h := (norm_sub_norm_le _ _).trans h
  rw [dist_eq_size_sub bot_le, size_bot, sub_zero, hs.size_tr] at h
  exact sub_le_iff_le_add.mp h

/-- Quantitative weak approximation for one penalty and one leaf:
test against `z ↦ penalty (tr z s)`. Need only one direction. -/
private lemma pen_integral_leaf (hs : T.Core F s) (n : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ y : TimeAxis, ∀ p : Profile, 0 ≤ p → p.Within F y δ →
      p.mu * ((cutD X).penalty (T.tr y s) n - n * ε) ≤
        ∫ z, p z * (cutD X).penalty (T.tr z s) n := by
  have c : Continuous fun t => T.tr ⟨t,1⟩ s :=
    hs.continuous_tr.comp (TimeType.continuous_mk continuous_id continuous_const)
  obtain ⟨d,hd,h⟩ := Metric.continuous_iff.mp c 0 ε he
  rw [show (⟨0,1⟩ : TimeAxis) = 1 from rfl, hs.tr_one] at h
  refine ⟨d/2,half_pos hd,fun y p hp hw => ?_⟩
  rw [Profile.mu, ← integral_mul_const]
  refine integral_mono (p.integrable.mul_const _) (pen_integrable hs n p) fun z => ?_
  by_cases hz : p z = 0
  · simp [hz]
  refine mul_le_mul_of_nonneg_left (sub_le_comm.mp ?_) (hp z)
  apply le_trans (le_abs_self _)
  rw [← Real.dist_eq]
  apply ((cutD X).penalty_lipschitz n |>.dist_le_mul _ _).trans
  refine mul_le_mul_of_nonneg_left ?_ n.coe_nonneg
  have k : F.resTime z = F.resTime ((⟨z.t-y.t,1⟩ : TimeAxis)*y) := by
    ext <;> simp [hw.colour z hz]
  rw [hs.tr_congr k, ← hs.tr_tr, hs.dist_tr (hs.tr_mem _), dist_comm]
  exact (h _ (by rw [Real.dist_eq, sub_zero]
                 exact (hw.radius z hz).trans_lt (half_lt_self hd))).le

private lemma upper_penalty (hs : T.Core F s) (rs : Rational s)
    (g : Inc F w p q) (ri : Rational (T.induced w p q s)) (n : ℝ≥0) :
    T.degreeExcess w p q s ≤
      (∫ z, (q-p) z * (cutD X).penalty (T.tr z s) n) - (q-p).nu * cutDeg s := by
  have := H.Good.frameCompat A
  refine le_of_scaled (c := (q.mu-p.mu) * (3*n)) (fun ε he => ?_)
  refine g.slice (fun p q => Rational (T.induced w p q s) → T.degreeExcess w p q s ≤
    (∫ z, (q-p) z * (cutD X).penalty (T.tr z s) n) - (q-p).nu * cutDeg s +
      (q.mu-p.mu) * (3*n) * ε) ?_ ?_ ri
  · intro p r q g k a b r0
    refine (T.degreeExcess_le g k r0).trans ((add_le_add
      (a (T.rat_induced_left g k r0))
      (b (T.rat_induced_right g r0))).trans_eq ?_)
    rw [show q-p = (r-p) + (q-r) by abel, Profile.nu_add]
    simp_rw [Profile.add_apply, add_mul]
    rw [integral_add (pen_integrable hs _ _) (pen_integrable hs _ _)]
    ring
  obtain ⟨d,hd,h⟩ := pen_integral_leaf hs n he
  obtain ⟨b,hb,l⟩ := hs.induced_thin he
  refine ⟨min d b, lt_min hd hb, fun y {p q} g hw ri => ?_⟩
  specialize h y _ (sub_nonneg.mpr g.le) (hw.mono (min_le_left ..))
  rw [Profile.mu_sub] at h
  have leak := mul_le_mul_of_nonneg_left (l g y (hw.mono (min_le_right ..)))
    (by positivity : 0 ≤ 2 * (n:ℝ))
  have m : size (T.kernel w p) - size (T.kernel w q) = q.mu-p.mu := by
    rw [T.size_kernel_safe g.lo, T.size_kernel_safe g.hi]; ring
  have hi := T.rational_safe g.hi
  have lo := T.rational_safe g.lo
  have k := (FrameCompat.frame (T.obj w) X).prefix_interval
    ((cutD_rat _).mpr hi) ((cutD_rat _).mpr lo) (T.kernel_antitone w g.reg.nonneg g.le)
    ((cutD_rat _).mpr ri) (T.wall_le_induced g _) inf_le_right (T.tr y s)
  rw [hs.size_tr, m, show cylL _ X = T.wall w q X from rfl,
    cutD_val ri, cutD_val (T.rational_wall g.hi X), cutD_val lo, cutD_val hi,
    show _ ⊔ cylR _ _ = T.shield w q (T.tr y s) from rfl] at k
  specialize k (by rw [hs.size_induced rs g]; ring) (hs.induced_prefix g) n
  rw [degreeExcess, Profile.nu_sub]
  linarith only [k,h,leak]

/-- The degree upper bound, whenever rationality is already known. -/
lemma Core.degreeExcess_nonpos (hs : T.Core F s) (rs : Rational s)
    (g : Inc F w p q) (ri : Rational (T.induced w p q s)) :
    T.degreeExcess w p q s ≤ 0 := by
  suffices Tendsto (fun n : ℕ => ∫ z, (q-p) z * (cutD X).penalty (T.tr z s) n) atTop
      (𝓝 ((q-p).nu * cutDeg s)) by
    rw [← sub_self ((q-p).nu * cutDeg s)]
    exact ge_of_tendsto' (this.sub_const _) (fun n => upper_penalty hs rs g ri n)
  rw [Profile.nu, ← integral_mul_const]
  refine integral_tendsto_of_tendsto_of_antitone (fun _ => pen_integrable hs _ _)
    ((q-p).integrable_R.mul_const _) (.of_forall fun _ _ _ h =>
      mul_le_mul_of_nonneg_left ((cutD X).penalty_anti _ (Nat.cast_le.mpr h))
        ((sub_nonneg.mpr g.le) _)) (.of_forall fun z => ?_)
  have rt := (hs.rational_tr z).mpr rs
  have lim := Degree.penalty_limit ((cutD_rat _).mpr rt)
  rw [cutD_val rt, hs.degree_tr rs] at lim
  rw [mul_comm z.R, mul_assoc]
  exact lim.const_mul _

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
