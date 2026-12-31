module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APICalibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIFluor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref.Estimates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Along a generator

Some basic fluence estimates, and access to compact calibration,
for the probe and density arguments (ADS). Tick s from 0 to 1.
Use the cutoff R⁻¹ to stay safely outside the tip, as negative powers
of tick can amplify errors there.

Main tools:
* `Safe`: tick away from the tip on the cutoff scale.
* `Source`: half-news as a function of tick, with first order
  estimates.
* `Calm`, `Fine`: a quiet blend in the rough and smooth regimes,
  respectively, with some calibration facts accessible.
* `fluence_transfer` (alternative step for ADS):
  if frame variable Q is L²-close
  on two generators, then so is the normalized news and
  (in our application to comparison with a smooth probe)
  fluence is close. Hardy inequality.
* `Projective.compare` (cf. ADS aprobe §§5–6): fluence comparison by
  matching up to a change of scale near the tip. The projective
  regraduation here is just translation in the noncompact time
  (Bondi u). We use an ODE comparison to control the mismatch
  `press`, later in the probe argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref

set_option autoImplicit false

@[expose] public section
noncomputable section
open Ultra.Extensions
open scoped Extensions.Matrix FilterAll Ultra.Grow

open Filter Set Cartan Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {B : Budget} {a b c d : Hy ℝ}

/-! ### Reparametrizing integrals -/

lemma ev01 : Ev ((0 : ℝ) ≤ 1) := .of_forall zero_le_one

lemma In.tick_nn {t : Hy ℝ} (h : In 0 1 t) : Ev (0 ≤ t) :=
  (h.icc ev01).left

lemma In.tick_le {t : Hy ℝ} (h : In 0 1 t) : Ev (t ≤ 1) :=
  (h.icc ev01).right

lemma In.tick_cost {t : Hy ℝ} (h : In 0 1 t) : t ≲ 1 :=
  .of_le h.tick_nn h.tick_le

lemma subst_integral {f g : Hy (ℝ → ℝ)} (p v : Hy (ℝ → ℝ))
    (l : Ev (p a = c)) (r : Ev (p b = d))
    (hp : ∀ t : Hy ℝ, In a b t → Ev (HasDerivAt p (v t) t))
    (hv : Through a b v)
    (hc : ∀ t : Hy ℝ, In a b t → Ev (ContinuousAt g (p t)))
    (he : ∀ t : Hy ℝ, In a b t → Ev (f t = g (p t) * v t)) :
    Ev (∫ t in a..b, f t = ∫ u in c..d, g u) :=
  filter_all _ => by
    rw [¡(int_congr he), ← ¡l, ← ¡r]
    refine intervalIntegral.integral_comp_mul_deriv' ¡(in_all hp) ¡hv.on ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ((¡(in_all (p := fun t => ContinuousAt g (p t)) hc)) _ ht).continuousWithinAt

lemma int_strict_real {f : Hy (ℝ → ℝ)} {x : Hy ℝ} (hlen : b - a ≲[B] 1)
    (h : ∀ t : Hy ℝ, In a b t → f t ≺[B] x) :
    (∫ t in a..b, f t) ≺[B] x := by
  have i := int_strict (f := f) (x := x) hlen fun t ht => by ugrow [h t ht]
  ugrow [i]

/-- The integrand is bounded, and tiny away from the first endpoint
(in budget terms). -/
lemma Through.off {f : Hy (ℝ → ℝ)} (hf : Through a b f) (hlen : b - a ≲[B] 1)
    (h : ∀ t : Hy ℝ, In a b t → f t ≲[B] 1)
    (k : ∀ t : Hy ℝ, In a b t → 1 ≲[B] t - a → f t ≺[B] 1) :
    (∫ t in a..b, f t) ≺[B] 1 := by
  let p : Hy (ℝ → ℝ) := fun t => t ^ 2 * (b - a) + a
  let v : Hy (ℝ → ℝ) := fun t => 2 * t * (b - a)
  have mem {t : Hy ℝ} (ht : In 0 1 t) : In a b (p t) :=
    filter_all _ => by
      simpa only [AffineMap.lineMap_apply_module', smul_eq_mul] using
        (convex_uIcc (𝕜 := ℝ) a b).mapsTo_lineMap left_mem_uIcc right_mem_uIcc
          (show t ^ 2 ∈ Icc (0 : ℝ) 1 from ⟨sq_nonneg _, pow_le_one₀ ¡ht.tick_nn ¡ht.tick_le⟩)
  have e : Ev (∫ t in (0 : ℝ)..1, f (p t) * v t = ∫ t in a..b, f t) := by
    refine subst_integral p v (.of_forall (by simp [p])) (.of_forall (by simp [p]))
      (fun _ _ => .of_forall ?_) (fun _ _ => .of_forall ?_) (fun _ ht => hf _ (mem ht))
      (fun _ _ => .of_forall rfl)
    · intro i
      rename_i t _
      have sq : HasDerivAt (fun y => y ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact (sq.mul_const _).add_const _
    · unfold v; fun_prop
  suffices (∫ t in (0 : ℝ)..1, f (p t) * v t) ≺[B] 1 by ugrow [this, e]
  refine int_strict_real (by ugrow []) fun t ht => ?_
  unfold v
  by_cases far : 1 ≲[B] p t - a
  · ugrow [k _ (mem ht) far, ht.tick_cost, hlen]
  · have pe : Ev (p t - a = t ^ 2 * (b - a)) := .of_forall (add_sub_cancel_right _ _)
    ugrow [far, pe, h _ (mem ht), hlen]

/-! ### Budgets -/

lemma huge_base {H : Hy ℝ} (pos : Ev (0 < H)) (hb : 1 ≺ H) : Huge 0 H := by
  intro x hx
  obtain ⟨c, hc⟩ := std_zero_iff.mp hx
  ugrow [pos, hb, hc, Bound.const c]

section
variable (z : Depth)

lemma deep : 1 ≺[z.cheap] z.R := z.gap

lemma huge_R : Huge 0 z.R := huge_base z.positive (deep z).strict

lemma huge_h : Huge 0 z.h⁻¹ :=
  huge_base (by ugrow [z.h_pos]) (by ugrow [z.h_pos, z.tiny])

lemma haze_imp : z.haze ≤ z.cheap := Budget.subpow_le_poly ..

lemma cheap_imp : z.cheap ≤ z.large :=
  ((huge_R z).le_subpow_iff (Budget.poly_powers ..)).mpr z.gap |>.trans
    (Budget.subpow_le_poly ..)

lemma deep_paid : z.R ≐[z.large] 1 := (huge_R z).same_poly

lemma tiny_cut : z.R⁻¹ ≺[z.cheap] 1 := by ugrow [deep z]

lemma cut_pos : Ev (0 < z.R⁻¹) := z.positive.mono inv_pos.mpr
lemma cut_le_one : Ev (z.R⁻¹ ≤ 1) := by ugrow [tiny_cut z]

end

variable {z : Depth}

/-- A tick where we can divide safely. -/
structure Safe (z : Depth) (t : Hy ℝ) : Prop where
  tick : In 0 1 t
  enough : z.R⁻¹ ≲ t

namespace Safe

lemma pos (ha : Safe z a) : Ev (0 < a) := by
  ugrow [ha.tick.tick_nn, ha.enough, cut_pos z]

lemma cost (ha : Safe z a) : a ≐[z.large] 1 := by
  ugrow [ha.enough, ha.tick.tick_cost, deep_paid z]

lemma between (ha : Safe z a) (hb : Safe z b) (h : In a b c) : Safe z c where
  tick := h.trans ha.tick hb.tick
  enough := by
    have k : Ev (a ≤ c ∨ b ≤ c) := filter_all _ => min_le_iff.mp (¡h).1
    ugrow [ha.enough, hb.enough, ha.pos, hb.pos, k]

lemma cut : Safe z z.R⁻¹ :=
  ⟨.of_le ((cut_pos z).mono le_of_lt) (cut_le_one z), .rfl⟩

lemma one : Safe z 1 := ⟨.stop, (tiny_cut z).strict.bound⟩

end Safe

/-! ### Squaring and integrating -/

abbrev News := Mat 3 3

lemma fluxSq_smul (k : ℝ) (P : News) : fluxSq (k • P) = k ^ 2 * fluxSq P := by
  simp only [fluxSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

lemma fluxSq_zero : fluxSq 0 = 0 := by simp [fluxSq]

lemma fluxSq_c : Continuous fluxSq := by
  unfold fluxSq; fun_prop

lemma entry_cost {m n : ℕ} (P : Hy (Mat m n)) (i j) : P i j ≲ ‖P‖ :=
  .of_abs_le (.of_forall (P.norm_entry_le_entrywise_sup_norm.trans (le_abs_self _)))

lemma fluxSq_sub (P Q : Hy News) :
    fluxSq P - fluxSq Q ≲ ‖P - Q‖ * (‖P‖ + ‖Q‖) := by
  simp only [fluxSq, ← Finset.sum_sub_distrib]
  refine .sum fun i _ => .sum fun j _ => ?_
  have e : Ev ((P i j) ^ 2 - (Q i j) ^ 2 = (P - Q) i j * (P i j + Q i j)) :=
    filter_all _ => by rw [Matrix.sub_apply]; ring
  ugrow [e, entry_cost P i j, entry_cost Q i j, entry_cost (P - Q) i j]

lemma fluxSq_cost (P : Hy News) : fluxSq P ≲ ‖P‖ ^ 2 := by
  simpa only [fluxSq_zero, sub_zero, norm_zero, add_zero, pow_two] using fluxSq_sub P 0

/-- Squared news, with Jacobian, for tick integration. -/
def watts (t : ℝ) (P : News) : ℝ := 4 * fluxSq P / t ^ 2

lemma watts_cost (t : Hy ℝ) (P : Hy News) : watts t P ≲ (‖P‖ / t) ^ 2 := by
  unfold watts
  ugrow [fluxSq_cost P]

lemma watts_sub (t : Hy ℝ) (P Q : Hy News) :
    watts t P - watts t Q ≲ (‖P - Q‖ / t) * ((‖P‖ + ‖Q‖) / t) := by
  simp only [watts, ← sub_div, ← mul_sub]
  ugrow [fluxSq_sub P Q]

lemma watts_cont {F : ℝ → News} {t : ℝ} (h : ContinuousAt F t) (ht : 0 < t) :
    ContinuousAt (fun s => watts s (F s)) t :=
  (continuousAt_const.mul (fluxSq_c.continuousAt.comp h)).div
    (continuousAt_id.pow 2) (pow_ne_zero _ ht.ne')

variable {F G : Hy (ℝ → News)}

/-- Continuity to integrate. -/
def Lit (a b : Hy ℝ) (F : Hy (ℝ → News)) := Through a b (fun t => watts t (F t))

lemma Through.lit (h : Through a b F) (p : ∀ t : Hy ℝ, In a b t → Ev (0 < t)) :
    Lit a b F :=
  fun t ht => filter_all _ => watts_cont ¡(h t ht) ¡(p t ht)

lemma Lit.through (h : Lit a b F) : Through a b (fun t => watts t (F t)) := h

lemma Lit.sub (h : Lit a b F) (k : Lit a b G) :
    Ev (∫ t in a..b, watts t (F t) - watts t (G t) = fluence F a b - fluence G a b) :=
  h.through.sub_int k

lemma Lit.add (h : Lit a b F) (k : Lit b c F) :
    Ev (fluence F a b + fluence F b c = fluence F a c) :=
  filter_all _ => intervalIntegral.integral_add_adjacent_intervals
    ¡h.through.int ¡k.through.int

lemma fluence_cost (h : ∀ t : Hy ℝ, In a b t → ‖F t‖ ≲[B] c * t) :
    fluence F a b ≲[B] (b - a) * c ^ 2 := by
  have i := int_supB (x := c ^ 2) (B := B) (f := fun t => watts t (F t))
    (fun t ht => by ugrow [watts_cost t (F t), h t ht])
  change ‖fluence F a b‖ ≲[B] _ at i
  ugrow [i]

lemma Lit.compare (hF : Lit a b F) (hG : Lit a b G)
    (h : ∀ t : Hy ℝ, In a b t →
      ‖F t - G t‖ ≲ c * t ∧ ‖F t‖ ≲ d * t ∧ ‖G t‖ ≲ d * t) :
    fluence F a b - fluence G a b ≲ (b - a) * (c * d) := by
  have i := int_sup (x := c * d) (f := fun t => watts t (F t) - watts t (G t))
    (fun t ht => by ugrow [watts_sub t (F t) (G t), h t ht])
  ugrow [i, hF.sub hG]

/-! ### A source with control to tip -/

structure Source (z : Depth) (B : Budget) (F : Hy (ℝ → News)) : Prop where
  trail : Trail 0 1 F
  tip : ‖F 0‖ ≺[z.large] 1
  deriv_cost (t : Hy ℝ) : In 0 1 t → ‖deriv F t‖ ≲[B] 1

namespace Source

lemma change (h : Source z B F) (ha : In 0 1 a) (hb : In 0 1 b) :
    ‖F b - F a‖ ≲[B] b - a := by
  have e := (h.trail.cut ha hb).changeB (fun t ht => h.deriv_cost t (ht.trans ha hb))
  ugrow [e]

lemma cost (h : Source z B F) (ha : Safe z a) : ‖F a‖ ≲[B] a := by
  have base : ‖F 0‖ ≲ a := by ugrow [h.tip, ha.cost]
  vgrow! [base, h.change .start ha.tick]

lemma lit (h : Source z B F) (ha : Safe z a) (hb : Safe z b) : Lit a b F :=
  (h.trail.cut ha.tick hb.tick).through.lit (fun _ ht => (ha.between hb ht).pos)

lemma fluence_cost (h : Source z B F) (ha : Safe z a) (hb : Safe z b) :
    fluence F a b ≲[B] b - a := by
  have k := Ref.fluence_cost (c := 1) (B := B) (F := F)
    (fun t ht => by ugrow [h.cost (ha.between hb ht)])
  ugrow [k]

lemma add (h : Source z B F) (ha : Safe z a) (hb : Safe z b) (hc : Safe z c) :
    Ev (fluence F a b + fluence F b c = fluence F a c) :=
  (h.lit ha hb).add (h.lit hb hc)

end Source

/-! ### Quiet generators -/

variable {M : Model} {ρ : ℝ} {f : Hy Rig} {x : Hy (V 3)} {s : Hy ℝ}

structure Angle (x : Hy (V 3)) : Prop where
  cost : ‖x‖ ≲ 1
  lower : 1 ≲ ‖x‖

lemma Angle.neg (hx : Angle x) : Angle (-x) :=
  ⟨by vgrow [hx.cost], by vgrow [hx.lower]⟩

section
variable {E : Type*} [NormedAddCommGroup E] {u : Hy E} {y : E}

lemma has_near [ProperSpace E] (h : ‖u‖ ≲ 1) : ∃ y : E, Near (𝓝 y) u :=
  (bound_one_iff.mp h).elim fun _ hu =>
    exists_near_of_norm_le (hu.mono fun h => (le_abs_self _).trans h)

lemma near_iff : Near (𝓝 y) u ↔ ‖u - y‖ ≺ 1 := by
  simp only [near_nhds_iff, dist_eq_norm]

lemma near_cost (h : Near (𝓝 y) u) : ‖u‖ ≲ 1 := by
  vgrow! [near_iff.mp h, Bound.const ‖y‖]

lemma fixed_lower (t : ℝ) (h : t ≠ 0) : 1 ≲ t := by
  ugrow [h, Bound.const t⁻¹]

lemma near_nz (h : Near (𝓝 y) u) : y ≠ 0 ↔ 1 ≲ ‖u‖ := by
  constructor
  · intro q
    vgrow! [near_iff.mp h, fixed_lower ‖y‖ (norm_ne_zero_iff.mpr q)]
  · rintro k rfl
    exact (near_iff.mp h) (by simpa only [sub_zero] using k)

lemma near_pair {v : Hy E} (h : Near (𝓝 y) u) (k : Near (𝓝 y) v) :
    ‖u - v‖ ≺ 1 := by
  simpa only [sub_self, sub_zero] using near_iff.mp (h.sub k)

lemma near_shift {v : Hy E} (h : Near (𝓝 y) u) (k : ‖v - u‖ ≺ 1) : Near (𝓝 y) v :=
  near_iff.mpr (by
    have e : Ev ((v - u) + (u - y) = v - y) := .of_forall (sub_add_sub_cancel ..)
    vgrow [e, k, near_iff.mp h])

end

lemma Angle.near (h : Angle x) : ∃ x₀ : V 3, x₀ ≠ 0 ∧ Near (𝓝 x₀) x := by
  obtain ⟨x₀, k⟩ := has_near h.cost
  exact ⟨x₀, (near_nz k).mpr h.lower, k⟩

lemma Angle.unit (h : Ev (rad x = 1)) : Angle x := by
  obtain ⟨y, hy, k⟩ := (isCompact_rad_eq 1).exists_near h
  have hy' : 0 < rad y := zero_lt_one.trans_eq (Eq.symm hy)
  exact ⟨near_cost k, (near_nz k).mp (rad_pos_iff.mp hy')⟩

lemma Angle.rad_cost (h : Angle x) : rad x ≐ 1 := by
  obtain ⟨y, hy, k⟩ := h.near
  have n := k.map_nhds continuous_rad.continuousAt
  ugrow [near_cost n, (near_nz n).mp (rad_pos_iff.mpr hy).ne']

lemma Angle.ne (h : Angle x) : Ev (x ≠ 0) := by
  have k : Ev (‖x‖ ≠ 0) := by ugrow [h.lower]
  exact k.mono norm_ne_zero_iff.mp

lemma face (co : M.Coast ∞) (q : M.quiet = true)
    {x₀ : V 3} (hx : x₀ ≠ 0) {s₀ : ℝ} (hs : s₀ ∈ Icc (0 : ℝ) 1) :
    tx s₀ x₀ ∈ M.Face := by
  simp only [Model.Face, mem_ofPred_eq, sp_tx, tx_zero, (co.edge_zero hx).mpr q]
  exact ⟨hx, hs⟩

lemma face_arc {δ : ℝ} (hd : 0 < δ) {p : V 4} (hp : p ∈ M.Face) : p ∈ M.Arcs δ :=
  ⟨hp.1, (sub_lt_self _ hd).trans_le hp.2.1, hp.2.2.trans_lt (lt_add_of_pos_right _ hd)⟩

lemma label_near (co : M.Coast ∞) (q : M.quiet = true) (hx : Angle x) (hs : In 0 1 s) :
    ∃ p ∈ M.Face, Near (𝓝 p) (tx s x) := by
  obtain ⟨x₀, hx₀, k⟩ := hx.near
  obtain ⟨s₀, hs₀, n⟩ := isCompact_Icc.exists_near (hs.icc ev01)
  exact ⟨_, face co q hx₀ hs₀,
    (n.prodMk k).map_nhds (txCLE 3).continuous.continuousAt⟩

/-- A quiet blend with its calibration, bundled for working along
generators. -/
structure Calm (M : Model) (ρ : ℝ) (z : Depth) (f : Hy Rig) : Prop where
  quiet : M.quiet = true
  blend : Blend M ∞ ρ z f
  coast : M.Coast ∞
  pad : ∃ δ, M.Pad ∞ ρ δ
  curve {x : Hy (V 3)} {s : Hy ℝ} : Angle x → In 0 1 s →
    CurveGood M ∞ ρ z f (tx s x)
  laws {x : Hy (V 3)} {s : Hy ℝ} : Angle x → In 0 1 s →
    ∃ ε : Hy ℝ, ε ≺[z.large] 1 ∧ Ev ((f.cal M.sl).Laws f (tx s x) ε)
  tip {x : Hy (V 3)} : Angle x →
    ∃ ε : Hy ℝ, ε ≺[z.large] 1 ∧ Ev ((f.cal M.sl).AtTip f x ε)

lemma calm [CoastAPI] [PadAPI] [CurveAPI] [ScriAPI] (q : M.quiet = true)
    (b : Blend M ∞ ρ z f) : Calm M ρ z f := by
  have co := CoastAPI.coast b.valid
  obtain ⟨δ, d⟩ := (PadAPI.pad b.valid b.pos).exists
  have arc {x : Hy (V 3)} {s : Hy ℝ} (hx : Angle x) (hs : In 0 1 s) :
      M.Arc δ (tx s x) := by
    obtain ⟨p, hp, k⟩ := label_near co q hx hs
    exact ⟨p, face_arc d.pos hp, near_iff.mp k⟩
  exact ⟨q, b, co, ⟨δ, d⟩, fun hx hs => CurveAPI.curve b d (arc hx hs),
    fun hx hs => ScriAPI.frame b d (arc hx hs),
    fun hx => ScriAPI.tip _ b q hx.cost hx.lower⟩

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma afford {g : Hy (E → G)} {u : Hy E} (h : z.Affords ∞ g u) :
    SmoothJetAt z.cheap 1 g u :=
  ⟨fun k => ⟨h.cd.mono (fun a => a.of_le (WithTop.coe_le_coe.mpr le_top)),
    h.bound k (WithTop.coe_le_coe.mpr le_top)⟩, fun _ => h.cd⟩

lemma path {g : Hy (V 4 → E)} (h : SmoothJetAt B 1 g (tx s x))
    (hx : Angle x) (hs : In 0 1 s) :
    SmoothJetAt B 1 (fun t => g (tx t x)) s :=
  (JAt.map (txCLE 3).toContinuousLinearMap
    ((JAt.id (by ugrow [hs.tick_cost])).prodMk
      (.const (B.of_bound hx.cost)))).comp_left h

lemma deriv_cost {g : Hy (ℝ → E)} (h : SmoothJetAt B a g s) : ‖deriv g s‖ ≲[B] a := by
  unfold deriv
  vgrow [h.fderiv.val]

end

abbrev line (M : Model) (f : Rig) := f.cal M.sl

/-- Half-news on generator x. -/
abbrev half (M : Model) (f : Rig) (x : V 3) (s : ℝ) := (line M f).P f (tx s x)

lemma match_err {E : Type*} [SeminormedAddCommGroup E] {ε : Hy ℝ} {u v : Hy E}
    (h : ε ≺[B] 1) (m : Ev (Match ε u v)) : ‖u - v‖ ≺[B] 1 := by
  unfold Match at m
  ugrow [h, m]

lemma match_none {E : Type*} [SeminormedAddCommGroup E] {ε : Hy ℝ} {u : Hy E}
    (h : ε ≺[B] 1) (m : Ev (Match ε u 0)) : ‖u‖ ≺[B] 1 := by
  simpa only [sub_zero] using match_err h m

namespace Calm

variable (field : Calm M ρ z f)
include field

lemma state (hx : Angle x) (hs : In 0 1 s) :
    SmoothJetAt z.cheap 1 (line M f).state (tx s x) :=
  afford (field.curve hx hs).cost

lemma frame (hx : Angle x) (hs : In 0 1 s) :
    SmoothJetAt z.cheap 1 ((line M f).frame f) (tx s x) :=
  afford ((field.curve hx hs).cost_frame ∞ (WithTop.coe_le_coe.mpr le_top))

lemma at_tip (hx : Angle x) : ‖half M f x 0‖ ≺[z.large] 1 := by
  obtain ⟨ε, h, k⟩ := field.tip hx
  exact match_none h (k.mono Lace.AtTip.P)

lemma source_of (hx : Angle x)
    (jet : ∀ s : Hy ℝ, In 0 1 s → SmoothJetAt B 1 ((line M f).frame f) (tx s x)) :
    Source z B (half M f x) := by
  have p (s : Hy ℝ) (hs : In 0 1 s) : SmoothJetAt B 1 (half M f x) s :=
    path (jet s hs).snd.snd.snd.snd.fst hx hs
  exact ⟨fun s hs => (p s hs).sm.mono (fun h => h.of_le (by simp)),
    field.at_tip hx, fun s hs => deriv_cost (p s hs)⟩

lemma source (hx : Angle x) : Source z z.cheap (half M f x) :=
  field.source_of hx (fun _ => field.frame hx)

end Calm

/-! ### Geometry through the curve -/

variable {p p' : Hy (V 4)}

/-- In the monad of a baseline scri point. -/
def Post (M : Model) (p : Hy (V 4)) : Prop := ∃ c ∈ M.Face, Near (𝓝 (M.line.pos c)) p

lemma Post.shift (hp : Post M p) (k : ‖p' - p‖ ≺ 1) : Post M p' := by
  obtain ⟨_, m, n⟩ := hp
  exact ⟨_, m, near_shift n k⟩

lemma Post.cost (hp : Post M p) : ‖p‖ ≲ 1 := by
  obtain ⟨_, _, n⟩ := hp
  exact near_cost n

abbrev stateAt (M : Model) (f : Rig) (x : V 3) (s : ℝ) :=
  (line M f).state (tx s x)
abbrev point (M : Model) (f : Rig) (x : V 3) (s : ℝ) :=
  (line M f).pos (tx s x)

namespace Calm
open SmoothBranching.Extensions

variable (field : Calm M ρ z f)
include field

lemma margin {p : V 4} (hp : p ∈ M.Face) : M.Margin ∞ p :=
  (field.coast.margin hp).self_of_nhds

lemma room (hp : Post M p) : Ev (p ∈ M.Room ρ) := by
  obtain ⟨_, m, n⟩ := hp
  obtain ⟨_, d⟩ := field.pad
  exact n.mem (mem_interior_iff_mem_nhds.mp (d.mem (face_arc d.pos m)))

lemma regular (hp : Post M p) : Ev (f.Regular ∞ p) :=
  (field.blend.regular _ (field.room hp)).mono (fun h => h.self_of_nhds)

lemma raw (hp : Post M p) : SmoothJetAt z.cheap 1 f.raw p :=
  afford (field.blend.raw _ (field.room hp))

lemma B_near {c₀ : V 4} (hc : c₀ ∈ M.Face) (hp : Near (𝓝 (M.line.pos c₀)) p) :
    Near (𝓝 (M.f.B (M.line.pos c₀))) (f.B p) :=
  near_shift (hp.map_nhds (field.margin hc).field.cd_B.continuousAt)
    (field.blend.near_B _ (field.room ⟨_, hc, hp⟩))

lemma near_state {c₀ : V 4} (hc : c₀ ∈ M.Face) (hx : Angle x) (hs : In 0 1 s)
    (hn : Near (𝓝 c₀) (tx s x)) :
    Near (𝓝 (M.line.state c₀)) (stateAt M f x s) :=
  near_shift (hn.map_nhds (field.margin hc).cd.continuousAt) (field.curve hx hs).near

lemma state_limit (hx : Angle x) (hs : In 0 1 s) :
    ∃ c₀ ∈ M.Face, Near (𝓝 (M.line.state c₀)) (stateAt M f x s) := by
  obtain ⟨c₀, hc, k⟩ := label_near field.coast field.quiet hx hs
  exact ⟨_, hc, field.near_state hc hx hs k⟩

lemma point_post (hx : Angle x) (hs : In 0 1 s) : Post M (point M f x s) := by
  obtain ⟨_, hc, k⟩ := field.state_limit hx hs
  exact ⟨_, hc, k.fst⟩
lemma point_near (hx : Angle x) (hs : In 0 1 s) :
    ‖point M f x s - point M M.f x s‖ ≺ 1 := by
  change ‖(stateAt M f x s - stateAt M M.f x s).1‖ ≺ 1
  have k : ‖stateAt M f x s - stateAt M M.f x s‖ ≺ 1 := (field.curve hx hs).near
  vgrow [k]

lemma dpoint_limit {c₀ : V 4} (hc : c₀ ∈ M.Face) (hx : Angle x) (hs : In 0 1 s)
    (hn : Near (𝓝 c₀) (tx s x)) :
    Near (𝓝 (pd 0 M.line.pos c₀)) (deriv (point M f x) s) := by
  have cd := (field.margin hc).cd
  have m := near_shift (hn.map_nhds (cd.pd 0 (m := 0) (by simp)).continuousAt)
    (field.curve hx hs).near_d
  have e : pd 0 M.line.pos c₀ = (pd 0 M.line.state c₀).1 :=
    pd_fst (cd.differentiableAt (by simp))
  rw [e]
  apply m.fst.congr
  filter_upwards [(field.state hx hs).sm] with i h
  have d := h.differentiableAt (by simp)
  exact ((hasDerivAt_tx_left d.fst).deriv.trans (pd_fst d)).symm

lemma point_jet (hx : Angle x) (hs : In 0 1 s) :
    SmoothJetAt z.cheap 1 (point M f x) s :=
  path (field.state hx hs).fst hx hs

lemma shadow (hx : Angle x) :
    ∃ x₀ : V 3, Shadow M ρ (tx 0 x₀) (point M f x) := by
  obtain ⟨x₀, hx₀, n⟩ := hx.near
  refine ⟨x₀, face_arc field.blend.pos
    (face field.coast field.quiet hx₀ (left_mem_Icc.mpr zero_le_one)), ?_⟩
  rw [tx_zero, sp_tx]
  intro t ht
  refine ⟨ev_and.mpr ⟨field.room (field.point_post hx ht),
    (field.point_jet hx ht).sm.mono fun h => h.of_le (by simp)⟩, ?_⟩
  obtain ⟨t₀, ht₀, k⟩ := isCompact_Icc.exists_near (In.icc ht ev01)
  have f₀ := face field.coast field.quiet hx₀ ht₀
  have p := (k.prodMk n).map_nhds (txCLE 3).continuous.continuousAt
  have p₀ := (k.prodMk (.const x₀)).map_nhds (txCLE 3).continuous.continuousAt
  have cd : ContDiffAt ℝ ∞ M.line.pos (tx t₀ x₀) := (field.margin f₀).cd.fst
  constructor
  · exact near_pair (field.near_state f₀ hx ht p).fst (p₀.map_nhds cd.continuousAt)
  · exact near_pair (field.dpoint_limit f₀ hx ht p)
      (p₀.map_nhds (cd.pd 0 (m := 0) (by simp)).continuousAt)

lemma lam_cost (hx : Angle x) (hs : In 0 1 s) :
    (line M f).lam (tx s x) ≐ 1 := by
  obtain ⟨c₀, hc, k⟩ := field.state_limit hx hs
  have n : Near (𝓝 (M.line.lam c₀)) ((line M f).lam (tx s x)) := k.snd.fst
  ugrow [near_cost n, (near_nz n).mp (field.margin hc).lam.ne']

lemma state_cost (hx : Angle x) (hs : In 0 1 s) : ‖stateAt M f x s‖ ≲ 1 := by
  obtain ⟨_, _, k⟩ := field.state_limit hx hs
  exact near_cost k

end Calm

/-! ### Smooth curves -/

/-- In a clear blend the jets have no losses. -/
structure Fine (M : Model) (ρ : ℝ) (z : Depth) (f : Hy Rig) : Prop extends Calm M ρ z f where
  stateFirm {x : Hy (V 3)} {s : Hy ℝ} : Angle x → In 0 1 s →
    SmoothJetAt .base 1 (line M f).state (tx s x)
  frameFirm {x : Hy (V 3)} {s : Hy ℝ} : Angle x → In 0 1 s →
    SmoothJetAt .base 1 ((line M f).frame f) (tx s x)
  rawFirm {p : Hy (V 4)} : Post M p → SmoothJetAt .base 1 f.raw p

lemma Fine.model (k : Calm M ρ z M.f) : Fine M ρ z M.f where
  toCalm := k
  stateFirm hx hs := by
    obtain ⟨_, hc, n⟩ := label_near k.coast k.quiet hx hs
    exact ⟨AllJetAt.of_near (k.margin hc).cd n, (k.state hx hs).sm_if⟩
  frameFirm {x s} hx hs := by
    obtain ⟨x₀, hx₀, xn⟩ := hx.near
    obtain ⟨s₀, hs₀, sn⟩ := isCompact_Icc.exists_near (hs.icc ev01)
    have xx : Angle x₀ := ⟨.const _, fixed_lower _ (norm_ne_zero_iff.mpr hx₀)⟩
    have tt : In 0 1 s₀ := .of_icc (.of_forall hs₀)
    have cd := ev_const.mp (k.frame xx tt).sm
    exact ⟨AllJetAt.of_near cd
      ((sn.prodMk xn).map_nhds (txCLE 3).continuous.continuousAt), (k.frame hx hs).sm_if⟩
  rawFirm hp := by
    refine ⟨?_, (k.raw hp).sm_if⟩
    obtain ⟨_, hc, n⟩ := hp
    exact AllJetAt.of_near (k.margin hc).field.cd_raw n

private lemma from_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Hy (V 4 → E)} (ju : SmoothJetAt B 1 u p) (jv : SmoothJetAt .base 1 v p)
    (close : CloseJet ∞ u v p) : SmoothJetAt .base 1 u p := by
  refine ⟨fun n => ?_, ju.sm_if⟩
  have d : JetAt .base n 1 (fun y => u y - v y) p :=
    ⟨filter_all _ => (¡(ju.jet n).cd).sub ¡(jv.jet n).cd,
      Budget.bound_base.mpr (close n (WithTop.coe_le_coe.mpr le_top)).bound⟩
  simpa only [sub_add_cancel] using d.add (jv.jet n)

lemma Fine.from {σ : ℝ} (k : Calm M ρ z f) (firm : Firm M ∞ ρ f)
    (m₀ : Fine M σ z M.f) : Fine M ρ z f where
  toCalm := k
  stateFirm hx hs := from_close (k.state hx hs) (m₀.stateFirm hx hs)
    ((k.curve hx hs).firm firm)
  frameFirm hx hs := from_close (k.frame hx hs) (m₀.frameFirm hx hs)
    ((k.curve hx hs).firm_frame firm ∞ (WithTop.coe_le_coe.mpr le_top))
  rawFirm hp := from_close (k.raw hp) (m₀.rawFirm hp) (firm.raw _ (k.room hp))

lemma Fine.strong (h : Fine M ρ z f) (hx : Angle x) : Source z .base (half M f x) :=
  h.source_of hx (fun _ => h.frameFirm hx)

lemma Fine.bounded (h : Fine M ρ z f) (hx : Angle x) : fluor M.sl f z.R x ≲ 1 := by
  change fluence (half M f x) _ _ ≲ _
  ugrow [(h.strong hx).fluence_cost .cut .one, tiny_cut z]

/-! ### Hardy transfer on calibrated generators -/

lemma Source.compare {G : Hy (ℝ → News)} (h : Source z z.cheap F) (k : Source z .base G)
    (light : Light B z.R⁻¹ 1 (fun t => ‖F t - G t‖ / t)) :
    fluence F z.R⁻¹ 1 - fluence G z.R⁻¹ 1 ≺[B] 1 := by
  let r : Hy (ℝ → ℝ) := fun t => ‖F t - G t‖ / t
  change Light B _ _ r at light
  have w := (light.toWeight.add light.sq)
  have size : (∫ t in z.R⁻¹..1, r t + r t ^ 2) ≺[B] 1 := by
    ugrow [light.l1 (by ugrow [tiny_cut z]), light.light, light.cont.add_int light.sq.cont]
  have i := w.compare (f := fun t => watts t (F t) - watts t (G t)) fun t ht => by
    have safe := Safe.cut.between .one ht
    have g := Budget.bound_base.mp (k.cost safe)
    have tri : Ev (‖F t‖ ≤ ‖F t - G t‖ + ‖G t‖) :=
      .of_forall (norm_le_norm_sub_add ..)
    unfold r
    ugrow [watts_sub t (F t) (G t), tri, g, safe.pos]
  ugrow [size, i, (h.lit .cut .one).sub (k.lit .cut .one)]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma path_trail {g : Hy (V 4 → E)} (hx : Angle x)
    (h : ∀ s : Hy ℝ, In 0 1 s → SmoothJetAt B 1 g (tx s x)) :
    Trail 0 1 (fun t => g (tx t x)) :=
  fun t ht => (path (h t ht) hx ht).sm.mono (fun c => c.of_le (by simp))

lemma path_der {g : Hy (V 4 → E)} (h : SmoothJetAt B 1 g (tx s x)) :
    Ev (deriv (fun t => g (tx t x)) s = pd 0 g (tx s x)) :=
  filter_all _ => (hasDerivAt_tx_left ((¡h.sm).differentiableAt (by simp))).deriv

end

abbrev shearAux (M : Model) (f : Rig) (x : V 3) (s : ℝ) :=
  (line M f).Q f (tx s x)

namespace Calm
variable (field : Calm M ρ z f)
include field

lemma jetP (hx : Angle x) (hs : In 0 1 s) :
    SmoothJetAt z.cheap 1 ((line M f).P f) (tx s x) :=
  (field.frame hx hs).snd.snd.snd.snd.fst

lemma jetQ (hx : Angle x) (hs : In 0 1 s) :
    SmoothJetAt z.cheap 1 ((line M f).Q f) (tx s x) :=
  (field.frame hx hs).snd.snd.snd.snd.snd

lemma trailP (hx : Angle x) : Trail 0 1 (half M f x) := (field.source hx).trail

lemma trailQ (hx : Angle x) : Trail 0 1 (shearAux M f x) :=
  path_trail hx (fun _ => field.jetQ hx)

lemma news (hx : Angle x) (hs : In 0 1 s) :
    ‖deriv (half M f x) s - s • deriv (shearAux M f x) s‖ ≺[z.large] 1 := by
  obtain ⟨ε, h, k⟩ := field.laws hx hs
  apply match_err h
  unfold half shearAux
  filter_upwards [path_der (field.jetP hx hs), path_der (field.jetQ hx hs), k] with i p q law
  rw [p, q]
  simpa only [tx_zero] using law.news

lemma hardy_start (hx : Angle x) :
    ‖half M f x z.R⁻¹ - z.R⁻¹ • shearAux M f x z.R⁻¹‖ ≲[z.cheap] z.R⁻¹ := by
  have q : ‖shearAux M f x z.R⁻¹‖ ≲[z.cheap] 1 := (field.jetQ hx Safe.cut.tick).val
  vgrow [(field.source hx).cost .cut, q]

end Calm

section
variable {E : Type*} [SeminormedAddCommGroup E] {u v : Hy E}

lemma sub_cost (h : ‖u‖ ≲[B] a) (k : ‖v‖ ≲[B] a) : ‖u - v‖ ≲[B] a := by
  ugrow [h, k, show Ev (‖u - v‖ ≤ ‖u‖ + ‖v‖) from .of_forall (norm_sub_le ..)]

lemma sub_tiny (h : ‖u‖ ≺[B] a) (k : ‖v‖ ≺[B] a) : ‖u - v‖ ≺[B] a := by
  ugrow [h, k, show Ev (‖u - v‖ ≤ ‖u‖ + ‖v‖) from .of_forall (norm_sub_le ..)]

end

private lemma rearr (t : ℝ) (a b c d : News) :
    a - b - t • (c - d) = (a - t • c) - (b - t • d) := by
  rw [smul_sub]; abel

lemma fluence_transfer {σ : ℝ} {g : Hy Rig}
    (k : Calm M ρ z f) (probe : Fine M σ z g) (hx : Angle x)
    (q : Light z.haze 0 1 (fun t => ‖shearAux M f x t - shearAux M g x t‖)) :
    fluor M.sl f z.R x - fluor M.sl g z.R x ≺[z.haze] 1 := by
  change fluence (half M f x) _ _ - fluence (half M g x) _ _ ≺[z.haze] 1
  refine (k.source hx).compare (probe.strong hx)
    (hardy_transfer (cut_pos z) (cut_le_one z) (by ugrow [tiny_cut z])
      (((k.trailP hx).sub (probe.trailP hx)).cut Safe.cut.tick .stop)
      (((k.trailQ hx).sub (probe.trailQ hx)).cut Safe.cut.tick .stop)
      ?_ ?_ (q.cut Safe.cut.tick .stop))
  · simp only [rearr]
    ugrow [sub_cost (k.hardy_start hx) (probe.hardy_start hx), tiny_cut z, haze_imp z]
  · intro t ht
    have hs := ht.trans Safe.cut.tick .stop
    have e : Ev (deriv (fun t => half M f x t - half M g x t) t -
        t • deriv (fun t => shearAux M f x t - shearAux M g x t) t =
        (deriv (half M f x) t - t • deriv (shearAux M f x) t) -
        (deriv (half M g x) t - t • deriv (shearAux M g x) t)) :=
      filter_all _ => by
        rw [¡((k.trailP hx).sub_der (probe.trailP hx) hs),
          ¡((k.trailQ hx).sub_der (probe.trailQ hx) hs), rearr]
    ugrow [norm_eq e, sub_tiny (k.news hx hs) (probe.news hx hs), (haze_imp z).trans (cheap_imp z)]

/-! ### Bulk: intervals away from tick zero -/

structure Bulk (a : Hy ℝ) : Prop where
  tick : In 0 1 a
  big : 1 ≲ a

namespace Bulk

lemma safe (ha : Bulk a) (z : Depth) : Safe z a :=
  ⟨ha.tick, (tiny_cut z).strict.bound.trans ha.big⟩

lemma pos (ha : Bulk a) : Ev (0 < a) := by ugrow [ha.big, ha.tick.tick_nn]

lemma between (ha : Bulk a) (hb : Bulk b) (h : In a b c) : Bulk c := by
  refine ⟨h.trans ha.tick hb.tick, ?_⟩
  have k : Ev (a ≤ c ∨ b ≤ c) := filter_all _ => min_le_iff.mp (¡h).1
  ugrow [ha.big, hb.big, ha.pos, hb.pos, k]

lemma fixed {k : ℝ} (h : 0 < k) (h' : k ≤ 1) : Bulk k :=
  ⟨.of_icc (.of_forall ⟨h.le, h'⟩), fixed_lower _ h.ne'⟩

lemma one : Bulk 1 := fixed zero_lt_one le_rfl

lemma cut_in (ha : Bulk a) (z : Depth) : In 0 a z.R⁻¹ :=
  .of_le ((cut_pos z).mono le_of_lt) (by ugrow [ha.big, ha.pos, tiny_cut z])

lemma lit (ha : Bulk a) (hb : Bulk b) (h : Through a b F) : Lit a b F :=
  h.lit (fun _ ht => (ha.between hb ht).pos)

lemma compare (ha : Bulk a) (hb : Bulk b) (hF : Lit a b F) (hG : Lit a b G) (cd : c ≲ d)
    (h : ∀ t : Hy ℝ, In a b t → ‖F t - G t‖ ≲ c ∧ ‖G t‖ ≲ d) :
    fluence F a b - fluence G a b ≲ c * d := by
  have k := Lit.compare (c := c) (d := d) hF hG fun t ht => by
    have big := (ha.between hb ht).big
    vgrow! [big, h t ht, cd]
  ugrow [k, ha.tick.tick_cost, hb.tick.tick_cost]

lemma cost (ha : Bulk a) (hb : Bulk b) (h : ∀ t : Hy ℝ, In a b t → ‖F t‖ ≲ c) :
    fluence F a b ≲ (b - a) * c ^ 2 :=
  Budget.bound_base.mp (fluence_cost fun t ht =>
    by ugrow [h t ht, (ha.between hb ht).big])

lemma jump (ha : Bulk a) (hb : Bulk b) (h : Source z .base F)
    (low : ‖F a‖ ≲ c) (span : b - a ≲ c) :
    fluence F a b ≲ c ^ 3 := by
  have k := ha.cost (c := c) (F := F) hb fun t ht => by
    vgrow! [span, ht.bound .start, low, h.change ha.tick (ha.between hb ht).tick]
  ugrow [k, span]

end Bulk

/-! ### Projective regraduation near the tip

We can compare sources after applying a projective reparametrization
fixing tick zero and with unit first derivative there. It preserves
the fluence integral up to moving the endpoints. -/

def dial (β s : ℝ) : ℝ := 1 + β * s
def retick (β s : ℝ) : ℝ := s / dial β s

lemma dial_der (β s : ℝ) : HasDerivAt (dial β) β s := by
  unfold dial
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul β).const_add 1

lemma dial_cd (β : ℝ) : ContDiff ℝ ∞ (dial β) := by unfold dial; fun_prop

lemma retick_zero (β : ℝ) : retick β 0 = 0 := zero_div _

lemma retick_der {β s : ℝ} (h : dial β s ≠ 0) :
    HasDerivAt (retick β) ((dial β s)⁻¹ ^ 2) s := by
  refine ((hasDerivAt_id' s).div (dial_der β s) h).congr_deriv ?_
  rw [inv_pow, div_eq_mul_inv]
  unfold dial
  ring

structure Projective (β c : Hy ℝ) : Prop where
  small : β ≺ 1
  bulk : Bulk c
  gap : 1 ≲ 1 - c

namespace Projective
open scoped RealArith

variable {β : Hy ℝ} (m : Projective β c)
include m

lemma tick (hs : In 0 c s) : In 0 1 s := hs.trans .start m.bulk.tick

lemma dial_cost (hs : In 0 c s) : dial β s ≐ 1 := by
  unfold dial; ugrow [m.small, (m.tick hs).tick_cost]

lemma dial_pos (hs : In 0 c s) : Ev (0 < dial β s) := by
  unfold dial; ugrow [m.small, (m.tick hs).tick_cost]

lemma cost (hs : In 0 c s) : retick β s ≐ s := by
  unfold retick; ugrow [m.dial_cost hs]

lemma change (hs : In 0 c s) : retick β s - s ≲ β := by
  have e : Ev ((retick β s - s) * dial β s = -β * s ^ 2) :=
    filter_all _ => by
      rw [sub_mul, retick, div_mul_cancel₀ _ (¡(m.dial_pos hs)).ne']
      unfold dial
      ring
  ugrow [e, m.dial_cost hs, (m.tick hs).tick_cost]

lemma run (hs : In 0 c s) : In 0 1 (retick β s) := by
  have le : Ev (s ≤ c) := (hs.icc m.bulk.tick.tick_nn).right
  refine .of_le (filter_all _ => div_nonneg ¡(m.tick hs).tick_nn (¡(m.dial_pos hs)).le) ?_
  have d : Ev (retick β s - s ≤ 1 - c) := by
    ugrow [m.bulk.tick.tick_le, m.gap, m.change hs, m.small]
  exact filter_all _ => by rarith [¡d, ¡le]

lemma bulk_end : Bulk (retick β c) :=
  ⟨m.run .stop, m.bulk.big.trans (m.cost .stop).2⟩

lemma safe (hs : In 0 c s) (h : Safe z s) : Safe z (retick β s) :=
  ⟨m.run hs, h.enough.trans (m.cost hs).2⟩

lemma cd (hs : In 0 c s) : Ev (ContDiffAt ℝ ∞ (retick β) s) :=
  filter_all _ => contDiffAt_id.div (dial_cd β).contDiffAt (¡(m.dial_pos hs)).ne'

lemma trail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Hy (ℝ → E)}
    (hu : Trail 0 1 u) : Trail 0 c (fun t => u (retick β t)) :=
  fun t ht => filter_all _ =>
    (¡(hu _ (m.run ht))).comp t ((¡(m.cd ht)).of_le (by simp))

lemma substitute (h : Source z .base F) :
    Ev (fluence (fun t => F (retick β t)) z.R⁻¹ c =
      fluence F (retick β z.R⁻¹) (retick β c)) := by
  have seg {s : Hy ℝ} (hs : In z.R⁻¹ c s) : In 0 c s :=
    hs.trans (m.bulk.cut_in z) .stop
  refine subst_integral (g := fun t => watts t (F t))
    (retick β) (fun s => (dial β s)⁻¹ ^ 2) (.of_forall rfl) (.of_forall rfl) ?_ ?_ ?_ ?_
  · exact fun _ hs => filter_all _ => retick_der (¡(m.dial_pos (seg hs))).ne'
  · exact fun _ hs => filter_all _ =>
      ((dial_cd β).continuous.continuousAt.inv₀ (¡(m.dial_pos (seg hs))).ne').pow 2
  · intro s hs
    have k := m.safe (seg hs) (Safe.cut.between (m.bulk.safe z) hs)
    exact filter_all _ => watts_cont ¡(h.trail.through _ k.tick) ¡k.pos
  · intro s hs
    filter_upwards [m.dial_pos (seg hs)] with i hi
    unfold watts retick
    symm
    rw [inv_pow, div_pow, div_div_eq_mul_div, mul_div_right_comm, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hi.ne'), mul_one]

lemma stable (h : Source z .base F)
    (hb : β ≲ a) (hc : ‖F c‖ ≲ a) (low : z.R⁻¹ ≲ a ^ 3) :
    fluence F z.R⁻¹ c - fluence (fun t => F (retick β t)) z.R⁻¹ c ≲ a ^ 3 := by
  have cut := m.bulk.cut_in z
  have s := m.safe cut .cut
  have top := m.bulk.safe z
  have k := h.add .cut s (m.bulk_end.safe z)
  have l := h.add .cut top (m.bulk_end.safe z)
  have e : Ev (fluence F z.R⁻¹ c - fluence (fun t => F (retick β t)) z.R⁻¹ c =
      fluence F z.R⁻¹ (retick β z.R⁻¹) - fluence F c (retick β c)) := by
    filter_upwards [k, l, m.substitute h] with i k l g
    rw [g]
    rarith [k, l]
  have upper := m.bulk.jump m.bulk_end h hc ((m.change .stop).trans hb)
  ugrow [e, upper, h.fluence_cost .cut s, m.cost cut, low]

lemma compare (h : Source z .base F) (k : Source z .base G)
    (hb : β ≲ a) (hc : ‖F c‖ ≲ a) (low : z.R⁻¹ ≲ a ^ 3)
    (press : ∀ s : Hy ℝ, In 0 c s →
      ‖deriv (fun t => F (retick β t)) s - deriv G s‖ ≲ a ^ 3) :
    fluence F z.R⁻¹ c - fluence G z.R⁻¹ c ≲ a ^ 3 := by
  have cut := m.bulk.cut_in z
  have top := m.bulk.safe z
  have tf := m.trail h.trail
  have tg := k.trail.cut .start top.tick
  have tip : ‖F (retick β 0) - G 0‖ ≲ z.R⁻¹ * z.R⁻¹ := by
    simp only [retick_zero]
    vgrow [h.tip, k.tip, deep_paid z]
  have err {s : Hy ℝ} (hs : In 0 c s) (safe : Safe z s) :
      ‖F (retick β s) - G s‖ ≲ a ^ 3 * s := by
    have u := ((tf.sub tg).cut .start hs).change (x := a ^ 3) fun t ht => by
      have i := ht.trans .start hs
      vgrow [tf.sub_der tg i, press t i]
    vgrow! [u, tip, safe.enough, low]
  have lt : Lit z.R⁻¹ c (fun t => F (retick β t)) :=
    (tf.cut cut .stop).through.lit (fun _ ht => (Safe.cut.between top ht).pos)
  have main := lt.compare (c := a ^ 3) (d := 1) (k.lit .cut top) fun t ht => by
    have i := ht.trans cut .stop
    have s := Safe.cut.between top ht
    exact ⟨err i s, by ugrow [h.cost (m.safe i s), m.cost i], by ugrow [k.cost s]⟩
  have change := m.stable h hb hc low
  have e : Ev (fluence F z.R⁻¹ c - fluence G z.R⁻¹ c =
      fluence F z.R⁻¹ c - fluence (fun t => F (retick β t)) z.R⁻¹ c +
      (fluence (fun t => F (retick β t)) z.R⁻¹ c - fluence G z.R⁻¹ c)) :=
    .of_forall (sub_add_sub_cancel ..).symm
  ugrow [e, main, change, tiny_cut z, top.tick.tick_cost]

end Projective

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref
