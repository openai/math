module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesCylAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve

/-!
# Trace and multilayer products on frequency bands

A trace bound for frequency bands against a density satisfying
a hypersurface-type upper bound (at a single scale). Proof by
shifting and reabsorbing a small multiple of the optimal constant.
This and off-diagonal decay suffice to control the products
from the collar.

`Pad.trace` is the deterministic estimate. Let `U` be the best
cost to control mass (weighted energy) by unweighted energy,
on a frequency band `k`. We work on the torus, with weight
supported strictly inside the centered cell. For a band
function `z`, the mass of its shift by `y` is bounded below by
half the original mass minus `U` times the energy of the
difference. At shifts of size `c/k`, that energy is a small
fraction of the total energy, by Parseval. On the other hand
the average mass of such shifts costs only the maximal average
of the weight on balls of this radius.

`Glass.gain` applies the trace estimate: if the weight is of
Layer type (at thickness `r`), the gain per band function is
`drip (r*k)`, comparable to `min(1, sqrt (r*k))`.
`Veil.rapid` handles triple products of the weight with two band
functions, with additional decay in `1+r*(k+q)` when the
two frequencies `k, q` are separated. This decay is obtained
by transferring derivatives to the weight, which we assume is
of Layer type through scaled derivatives.

`Veil.mul` does the multiplier estimate associated to the Layer.
We also track the case of a particularly small (through derivatives)
multiplier: parameter `ζ` records an extra sup gain `ζ²`, and
improves one band's gain to `ζ`. `Ordinary.high`, `Ordinary.low`
are complementary products of two unrestricted Sobolev inputs.
All these torus estimates work by testing against a single band
and selecting dyads on the inputs. The price for selecting a dyad
is isolated in `Fee`: cheap when selected frequency is comparable
to testing frequency; otherwise it costs a power of `1+r*q`
for selected frequency `q`. This is why heavy weights still work.

Finally, localize by spot masks and extend to finite-dimensional targets.
-/

set_option autoImplicit false

public section
noncomputable section
section
namespace Surface
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Auction
  SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Rig.Spaces SmoothBranching.Rig.Zoom SmoothBranching.Ultra Filter Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open MeasureTheory SmoothBranching.Gauge SmoothBranching.Micro
open scoped SmoothBranching.FastInstances.Normed

local notation "F" => V 4 → ℝ

/-! ## Deterministic trace estimate -/

open Metric

def energy (z : F) : ℝ := ∫ x, z x ^ 2 ∂tvol
def mass (A z : F) : ℝ := ∫ x, A x * z x ^ 2 ∂tvol

lemma energy_nonneg (z : F) : 0 ≤ energy z := integral_nonneg fun _ => sq_nonneg _

namespace Shrink

section

variable {z : F} {C k : ℝ}

private abbrev ray := rayAnalyze (ContinuousLinearMap.id ℝ ℝ) (n := 4)

private lemma parseval (hz : Continuous z) : HasSum (fun i => ‖ray z i‖ ^ 2) (energy z) := by
  have hc := Complex.ofRealCLM.continuous.comp hz
  have eq : energy z = ∫ x, ‖(Complex.ofRealCLM ∘ z) x‖ ^ 2 ∂tvol := by simp [energy]
  rw [eq]
  exact hasSum_analyze_sq (memLp_tvol hc _)

private lemma phase (i : Λ 4) (y : V 4) :
    ‖1 - osc i y‖ ≤ 4 * ‖freq i‖ * ‖y‖ := by
  rw [norm_sub_rev]
  have g := mul_le_mul (rad_le (freq i)) (rad_le y) (rad_nonneg _) (by positivity)
  refine (show ‖osc i y - 1‖ ≤ |freq i ⬝ᵥ y| from by
      simpa [osc] using norm_cis_sub_le (freq i ⬝ᵥ y) 0).trans
    ((abs_dotProduct_le _ _).trans (g.trans ?_))
  apply le_of_eq
  linear_combination ‖freq i‖ * ‖y‖ * Real.sq_sqrt (Nat.cast_nonneg 4)

lemma shift (hz : Band C k z) (y : V 4) (hy : 4 * (C*k) * ‖y‖ ≤ 1/2) :
    energy (z - sh y z) ≤ (1/2)^2 * energy z := by
  apply hasSum_le _ (parseval (hz.sub (hz.shift _)).reg.c) ((parseval hz.reg.c).mul_left _)
  intro i
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have eq : ray (z - sh y z) i = (1 - osc i y) * ray z i := by
    rw [map_sub, Pi.sub_apply, sub_mul, one_mul, ray_sh _ hz.reg.base]
  rw [eq, norm_mul]
  by_cases h : ray z i = 0
  · rw [h, norm_zero, mul_zero, mul_zero]
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have l := (norm_le_brk _).trans (hz.band _ h).2
    exact (phase i y).trans (le_trans (by gcongr) hy)

end

end Shrink

structure Pad (A : F) : Prop where
  c : Continuous A
  p : TPer A
  nn (x) : 0 ≤ A x
  inside {x} : ‖x‖ ≤ 1/2 → A x ≠ 0 → ‖x‖ ≤ 1/5

namespace Pad

variable {A z : F} (h : Pad A)
include h

lemma cell (hz : TPer z) :
    mass A z = ∫ x in closedBall 0 (1/2), A x * z x ^ 2 :=
  (TPer.integral_closedBall (f := fun x => A x * z x ^ 2)
    (fun x i => by dsimp only; rw [h.p, hz]) _).symm

lemma rough {M : ℝ} (hM : ∀ x, ‖x‖ ≤ 1/2 → A x ≤ M)
    (hz : Spaces.Reg 0 z) :
    mass A z ≤ M * energy z := by
  rw [h.cell hz.p, energy, ← (hz.p.map (· ^ 2)).integral_closedBall 0, ← integral_const_mul]
  have d := hz.c.pow 2
  have w := isCompact_closedBall (0 : V 4) (1/2)
  exact integral_mono_ae ((h.c.mul d).continuousOn.integrableOn_compact w)
    ((continuous_const.mul d).continuousOn.integrableOn_compact w)
    ((ae_restrict_mem w.measurableSet).mono fun x hx =>
      mul_le_mul_of_nonneg_right (hM _ (mem_closedBall_zero_iff.mp hx)) (sq_nonneg _))

lemma move {y : V 4} (hy : ‖y‖ ≤ 1/8) (hz : TPer (sh (-y) z)) :
    mass A (sh (-y) z) = ∫ x in closedBall 0 (3/8), A (x + y) * z x ^ 2 := by
  rw [h.cell hz, ← (measurePreserving_add_right volume (-y)).setIntegral_preimage_emb
      (Homeomorph.addRight _).measurableEmbedding _ (closedBall 0 (3/8))]
  simp only [neg_add_cancel_right]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall
  · intro x hx
    have g := norm_add_le (x + -y) y
    rw [neg_add_cancel_right] at g
    have b : ‖x + -y‖ ≤ 3/8 := mem_closedBall_zero_iff.mp hx
    exact mem_closedBall_zero_iff.mpr (by linarith)
  · rintro x ⟨hx, n⟩
    by_contra a
    have b := h.inside (mem_closedBall_zero_iff.mp hx) (left_ne_zero_of_mul a)
    have g := norm_add_le x (-y)
    rw [norm_neg] at g
    exact n (mem_closedBall_zero_iff.mpr (by linarith))

lemma average {t M d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/8)
    (hM : 0 ≤ M) (hm : ∀ x, ‖x‖ ≤ 3/8 → (∫ y in closedBall x t, A y) ≤ M)
    (hz : Spaces.Reg 0 z)
    (hd : ∀ y, ‖y‖ ≤ t → d ≤ mass A (sh (-y) z)) :
    (2*t)^4 * d ≤ M * energy z := by
  let Y := closedBall (0 : V 4) t
  let X := closedBall (0 : V 4) (3/8)
  have hi : Integrable (fun p : V 4 × V 4 => A (p.2 + p.1) * z p.2 ^ 2)
      ((volume.restrict Y).prod (volume.restrict X)) := by
    rw [Measure.prod_restrict]
    exact ((h.c.comp (continuous_snd.add continuous_fst)).mul
      ((hz.c.comp continuous_snd).pow _)).continuousOn.integrableOn_compact
      ((isCompact_closedBall ..).prod (isCompact_closedBall ..))
  calc
    _ = ∫ _y in Y, d := by
      simp [Y, measureReal_def, Real.volume_pi_closedBall _ ht,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*t)^4)]
    _ ≤ ∫ y in Y, ∫ x in X, A (x + y) * z x ^ 2 := by
      apply integral_mono_ae (continuousOn_const.integrableOn_compact (isCompact_closedBall ..))
        hi.integral_prod_left
      refine (ae_restrict_mem measurableSet_closedBall).mono fun y hy => ?_
      have v := mem_closedBall_zero_iff.mp hy
      exact (hd y v).trans (h.move (v.trans ht') (hz.shift _).p).le
    _ = ∫ x in X, ∫ y in Y, A (x + y) * z x ^ 2 := integral_integral_swap hi
    _ ≤ ∫ x in X, M * z x ^ 2 := by
      apply integral_mono_ae hi.integral_prod_right
        ((continuous_const.mul (hz.c.pow _)).continuousOn.integrableOn_compact
          (isCompact_closedBall ..))
      refine (ae_restrict_mem measurableSet_closedBall).mono fun x hx => ?_
      dsimp only
      rw [integral_mul_const]
      refine mul_le_mul_of_nonneg_right (le_trans ?_
        (hm x (mem_closedBall_zero_iff.mp hx))) (sq_nonneg _)
      have eq : (x + ·) ⁻¹' closedBall x t = Y := by ext; simp [Y]
      rw [← eq, (measurePreserving_add_left volume x).setIntegral_preimage_emb
        (Homeomorph.addLeft _).measurableEmbedding A]
    _ ≤ _ := by
      rw [energy, ← (hz.p.map (· ^ 2)).integral_closedBall 0, integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hM
      exact setIntegral_mono_set
        ((hz.c.pow _).continuousOn.integrableOn_compact (isCompact_closedBall ..))
        (.of_forall fun _ => sq_nonneg _) (.of_forall
          fun _ hx => closedBall_subset_closedBall (by norm_num) hx)

lemma half {v : F} (hz : Continuous z) (hv : Continuous v) :
    mass A z / 2 ≤ mass A v + mass A (z - v) := by
  unfold mass
  refine le_trans ?_ (integral_add (tor_int (h.c.mul (hv.pow 2))) (tor_int (h.c.mul ((hz.sub hv).pow 2)))).le
  rw [← integral_div]
  apply integral_mono (tor_int ((h.c.mul (hz.pow 2)).div_const 2))
    (tor_int ((h.c.mul (hv.pow 2)).add (h.c.mul ((hz.sub hv).pow 2))))
  intro x
  change A x * z x ^ 2 / 2 ≤ A x * v x ^ 2 + A x * (z x - v x)^2
  linear_combination mul_nonneg (h.nn x) (sq_nonneg (z x - 2 * v x)) / 2

lemma trace {C k t M : ℝ} (ht : 0 < t) (ht' : t ≤ 1/8) (hCk : 0 ≤ C*k)
    (htk : 4 * (C*k) * t ≤ 1/2)
    (hM : 0 ≤ M) (hm : ∀ x, ‖x‖ ≤ 3/8 → (∫ y in closedBall x t, A y) ≤ M)
    (hz : Band C k z) :
    mass A z ≤ (4 * (M / (2*t)^4)) * energy z := by
  let S := {U : ℝ | 0 ≤ U ∧ ∀ v : F, Band C k v → mass A v ≤ U * energy v}
  have n : S.Nonempty := by
    obtain ⟨U,hU⟩ := (isCompact_closedBall 0 (1/2)).bddAbove_image h.c.continuousOn
    exact ⟨max U 0, le_max_right .., fun v g => h.rough (fun x hx =>
      le_max_of_le_left (hU ⟨_, mem_closedBall_zero_iff.mpr hx, rfl⟩)) g.reg.base⟩
  have b : BddBelow S := ⟨0, fun _ g => g.1⟩
  have c : IsClosed S := by
    simp only [S, ofPred_and, ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id'.mul continuous_const))
  let U := sInf S
  obtain ⟨u,bd⟩ : U ∈ S := c.csInf_mem n b
  have e : U ≤ 2 * (M / (2*t)^4) + U/2 := by
    apply csInf_le b
    refine ⟨by positivity, fun v g => ?_⟩
    have d : mass A v / 2 - U/4 * energy v ≤ M / (2*t)^4 * energy v := by
      rw [div_mul_eq_mul_div M, le_div_iff₀' (by positivity : 0 < (2*t)^4)]
      apply h.average ht.le ht' hM hm g.reg.base
      intro y hy
      have hv := g.shift (-y)
      have he := Shrink.shift g (-y) (by rw [norm_neg]; exact le_trans (by gcongr) htk)
      linear_combination h.half g.reg.c hv.reg.c + bd _ (g.sub hv) + U * he
    linear_combination 2 * d
  exact (bd z hz).trans (mul_le_mul_of_nonneg_right (by linear_combination 2 * e)
    (energy_nonneg z))

end Pad

def triple (z v A : F) : ℝ := ∫ x, z x * v x * A x ∂tvol
def felt (A : F) : F := fun x => |A x|

lemma cauchy {A z v : F} (hz : Continuous z) (hv : Continuous v) (h : Continuous A) :
    triple z v A ^ 2 ≤ mass (felt A) z * mass (felt A) v := by
  suffices discrim (mass (felt A) z) (triple z v A * 2) (mass (felt A) v) ≤ 0 by
    unfold discrim at this
    linear_combination this/4
  apply discrim_le_zero
  intro y
  have h₁ := tor_int (h.abs.mul (hz.pow 2))
  have h₂ := tor_int ((hz.mul hv).mul h)
  have h₃ := tor_int (h.abs.mul (hv.pow 2))
  unfold mass triple
  rw [mul_assoc _ 2, ← integral_mul_const, ← integral_mul_const,
    ← integral_add, ← integral_add]
  · apply integral_nonneg
    intro x
    dsimp only [felt, Pi.zero_apply]
    rcases le_total 0 (A x) with k|k
    · rw [abs_of_nonneg k]
      linear_combination mul_nonneg k (sq_nonneg (y * z x + v x))
    · rw [abs_of_nonpos k]
      linear_combination mul_nonneg (neg_nonneg.mpr k) (sq_nonneg (y * z x - v x))
  · exact (h₁.mul_const _).add (h₂.mul_const _)
  · exact h₃
  · exact h₁.mul_const _
  · exact h₂.mul_const _

/-- The restriction to little discs, for use with `Pad.trace`. -/
def Inset (A : F) : Prop :=
  ∀ x : V 4, ‖x‖ ≤ 1/2 → A x ≠ 0 → x ∈ ringSet

lemma Inset.disc {A : F} (h : Inset A) {t : ℝ} (ht : t ≤ 1/8)
    {x : V 4} (hx : ‖x‖ ≤ 3/8) :
    (∫ y in closedBall x t, felt A y) = ∫ y, ‖A y‖ ∂discVol x t := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall
    inter_subset_right ?_
  rintro y ⟨hy, n⟩
  have g : ‖y‖ ≤ 1/2 := (norm_le_norm_add_norm_sub x y).trans (by
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hy; linarith)
  exact abs_eq_zero.mpr (not_ne_iff.mp fun a => n ⟨h y g a, hy⟩)

/-! ## Trace for layers -/

section

variable [Zoom] [Depth]

structure Glass (A : Hy (F)) (a ζ : Hy ℝ) : Prop where
  base : TR 0 A
  inset : Ev (Inset A)
  film : Film A a
  small (x : Hy (V 4)) : Ev (x ∈ ringSet) → A x ≲[poly] a*ζ^2

variable {A z v : Hy (F)} {a ζ k q Z W : Hy ℝ}

omit [Depth] in
lemma energy_cost (hz : z ≲g[poly,L2 tvol] Z) : energy z ≲[poly] Z^2 := by
  simpa only [Real.norm_eq_abs, sq_abs, energy] using hz.lintegral_sq

omit [Zoom] [Depth] in
lemma mass_nn (A z : F) : 0 ≤ mass (felt A) z :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)

namespace Glass

variable (h : Glass A a ζ)
include h

lemma pad : Ev (Pad (felt A)) := by
  exact filter_all _ => {
    c := (¡h.base).c.abs
    p := (¡h.base).p.map abs
    nn := fun _ => abs_nonneg _
    inside := fun hx n => (norm_le_rad _).trans ((¡h.inset) _ hx (abs_ne_zero.mp n)).2
  }

lemma disc {t l : Hy ℝ} (ht : Ev (t ≤ 1/8)) (htl : Ev (t ≤ l)) (hl : Ev (l ∈ Icc r 1))
    (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 3/8)) :
    (∫ y in closedBall x t, felt A y) ≲[poly] a*r*l^3 := by
  have g : A ≲g[poly,L1 (discVol x t)] a*r*l^3 := (h.film.mass x l hl).lsubset
    (htl.mono fun e => inter_subset_inter_right _ (closedBall_subset_closedBall e))
  have eq : Ev ((∫ y in closedBall x t, felt A y) = ∫ y, ‖A y‖ ∂discVol x t) :=
    filter_all _ => (¡h.inset).disc ¡ht ¡hx
  ugrow [eq, g.lnorm.lintegral_real]

lemma plain {b : Hy ℝ} (hb : ∀ x : Hy (V 4), Ev (x ∈ ringSet) → A x ≲[poly] b)
    (hz : TR 0 z) :
    mass (felt A) z ≲[poly] b * energy z := by
  obtain ⟨C,o,p,g⟩ := poly.uniform (· ∈ ringSet) A (fun _ => b) hb
  have l : Ev (0 ≤ mass (felt A) z ∧ mass (felt A) z ≤ C * |b| * energy z) := by
    filter_upwards [h.pad,h.inset,hz,p,g] with _ d i e p g
    refine ⟨mass_nn .., d.rough (fun x hx => ?_) e⟩
    by_cases n : A x = 0
    · rw [felt, n, abs_zero]; positivity
    exact g x (i x hx n)
  ugrow [l,o]

variable [Early]

lemma fine (hz : OnBand k z) (hlow : Ev (r*k ≤ 1)) :
    mass (felt A) z ≲[poly] a * (r*k) * energy z := by
  obtain ⟨C,hC,band⟩ := hz.band
  let t : Hy ℝ := 1/(8*(C*k))
  have hl : Ev (k⁻¹ ∈ Icc r 1) := filter_all _ =>
    ⟨(le_inv_comm₀ ¡r_pos (one_pos.trans_le ¡hz.one)).mpr
      (by rw [← one_div]; exact (le_div_iff₀' ¡r_pos).mpr ¡hlow),
      inv_le_one_of_one_le₀ ¡hz.one⟩
  have e : Ev (0 < t ∧ t ≤ 1/8 ∧ t ≤ k⁻¹ ∧ 0 ≤ C*k ∧ 4*(C*k)*t ≤ 1/2) := by
    filter_upwards [hz.one] with _ hk
    dsimp only [t]
    have l : k ≤ C*k := le_mul_of_one_le_left (by positivity) hC
    refine ⟨by positivity, by gcongr; linarith, ?_, by positivity, ?_⟩
    · rw [← one_div]; gcongr; linarith
    · apply le_of_eq; field_simp; ring
  obtain ⟨D,o,p,g⟩ := poly.uniform (fun x : V 4 => ‖x‖ ≤ 3/8)
    (fun x => ∫ y in closedBall x t, felt A y) (fun _ => a*r*k⁻¹^3)
    (h.disc (e.mono (·.2.1)) (e.mono (·.2.2.1)) hl)
  have l : Ev (0 ≤ mass (felt A) z ∧ mass (felt A) z ≤
      4 * (D * |a*r*k⁻¹^3| / (2*t)^4) * energy z) := by
    filter_upwards [h.pad,e,p,g,band] with _ d e p g band
    exact ⟨mass_nn .., d.trace e.1 e.2.1 e.2.2.2.1 e.2.2.2.2 (by positivity)
      (fun x hx => (le_abs_self _).trans (g x hx)) band⟩
  unfold t at l
  ugrow [l,o,hC,hz.one]

end Glass

/-- The gain per test factor. -/
def drip (x : ℝ) := √(x/(1+x))

def Allowed (ζ k d : Hy ℝ) : Prop :=
  drip (r*k) ≲[poly] d ∨ ζ ≲[poly] d

namespace Glass

variable (h : Glass A a ζ) [Early]
include h

lemma gain {d : Hy ℝ} (hz : OnBand k z) (hd : Allowed ζ k d) :
    mass (felt A) z ≲[poly] a * d^2 * energy z := by
  rcases hd with hd|hd
  · unfold drip at hd
    rcases ev_or.mp (.of_forall (le_total (r*k) 1)) with lo|hi
    · exact (h.fine hz lo).trans (by ugrow [lo,hd,r_pos,hz.one])
    · exact (h.plain h.film.sup hz.base).trans (by ugrow [hi,hd])
  · exact (h.plain h.small hz.base).trans (by ugrow [hd])

lemma test {d e : Hy ℝ} (hz : OnBand k z) (hd : Allowed ζ k d)
    (hv : OnBand q v) (he : Allowed ζ q e)
    (hZ : z ≲g[poly,L2 tvol] Z) (hW : v ≲g[poly,L2 tvol] W) :
    triple z v A ≲[poly] d*e*a*Z*W := by
  have l : Ev (triple z v A ^ 2 ≤ mass (felt A) z * mass (felt A) v) :=
    filter_all _ => cauchy (¡hz.base).c (¡hv.base).c (¡h.base).c
  ugrow [l, h.gain hz hd, h.gain hv he, energy_cost hZ, energy_cost hW]

end Glass

/-! ## Off-diagonal decay -/

structure Veil (A : Hy (F)) (a ζ : Hy ℝ) : Prop where
  tr (n : ℕ) : TR n A
  deriv (ds : List (Fin 4)) : Glass (pds ds A) (a / r^ds.length) ζ

private def tri : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (.mul ℝ ℝ)

omit [Zoom] [Depth] in
private lemma tri_apply (a z v : ℝ) : tri a z v = z*v*a :=
  mul_comm _ _

variable [Early]

/-- One input for triple tests. -/
structure DepthTest (ζ k : Hy ℝ) (z : Hy (F)) (d Z : Hy ℝ) : Prop where
  onb : OnBand k z
  gain : Allowed ζ k d
  size : z ≲g[poly,L2 tvol] Z

variable {d e : Hy ℝ}

omit [Early] in
lemma DepthTest.shift (h : DepthTest ζ k z d Z) (y : Hy (V 4)) :
    DepthTest ζ k (sh y z) d Z := by
  obtain ⟨C,hC,g⟩ := h.onb.band
  exact ⟨Spaces.onb h.onb.one hC (g.mono fun b => b.shift _), h.gain,
    l2_shift h.onb.base h.size y⟩

lemma Glass.triple_bound (h : Glass A a ζ) (hz : DepthTest ζ k z d Z)
    (hv : DepthTest ζ q v e W) :
    triple z v A ≲[poly] d*e*a*Z*W :=
  h.test hz.onb hz.gain hv.onb hv.gain hz.size hv.size

omit [Zoom] [Depth] [Early] in
private lemma damp {x y : Hy ℝ} {L : ℝ} {n : ℕ} (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y))
    (h : x ≲ y) (b : L < n) :
    (1+x)^L ≲ 1+y^n := by
  have one : Ev (1 ≤ 1+x) := hx.mono fun e => le_add_of_nonneg_right e
  have l : (1+x)^L ≲ (1+x)^n := by aprice [one,b]
  apply l.trans
  by_cases small : x ≲ 1
  · have g : 1+x ≲ 1 := by ugrow [small]
    have g' : (1+x)^n ≲ 1 := by aprice [g]
    ugrow [g', show Ev (0 ≤ y^n) from hy.mono fun p => pow_nonneg p _]
  · have g : 1+x ≲ y := by ugrow [h,small]
    have g' : (1+x)^n ≲ y^n := by aprice [g]
    ugrow [g', show Ev (0 ≤ y^n) from hy.mono fun p => pow_nonneg p _]

namespace Veil

variable (h : Veil A a ζ) (hz : DepthTest ζ k z d Z) (hv : DepthTest ζ q v e W)
include h

omit [Early] in
lemma base : Glass A a ζ := by simpa using h.deriv []

include hz hv
variable [KernelAPI]

lemma off (sep : q ≺ k) (n : ℕ) :
    (r*k)^n * triple z v A ≲[poly] d*e*a*Z*W := by
  obtain ⟨C,hC,b,c⟩ := hz.onb.both hv.onb
  have l : k^n * ‖triple z v A‖ ≲[poly] d*e*(a/r^n)*Z*W := by
    simp only [triple, ← tri_apply]
    refine offdiag_bil n 0 tri hv.onb.one (by ugrow [sep,hz.onb.one]) hC b c (h.tr n) ?_
    intro ds eq y
    simp only [pow_zero, one_mul, tri_apply]
    change ‖triple (sh y z) (sh y v) (pds ds A)‖ ≲[poly] _
    rw [← eq]
    ugrow [(h.deriv ds).triple_bound (hz.shift y) (hv.shift y)]
  simp only [mul_pow]
  ugrow [l,r_pos]

lemma rapid (ne : ¬ k ≐ q) (L : ℝ) :
    (1 + r*(k+q)) ^ L * triple z v A ≲[poly] d*e*a*Z*W := by
  have hk := hz.onb.one
  have hq := hv.onb.one
  obtain ⟨n,b⟩ := exists_nat_gt L
  have raw := h.base.triple_bound hz hv
  rcases show q ≺ k ∨ k ≺ q by ugrow [ne] with sep|sep
  · have le : (1 + r*(k+q)) ^ L ≲ 1 + (r*k)^n := by
      refine damp ?_ ?_ (by ugrow [sep]) b
      all_goals filter_upwards [hk,hq,r_pos] with _ hk hq hr; positivity
    ugrow [le, raw, h.off hz hv sep n]
  · have le : (1 + r*(k+q)) ^ L ≲ 1 + (r*q)^n := by
      refine damp ?_ ?_ (by ugrow [sep]) b
      all_goals filter_upwards [hk,hq,r_pos] with _ hk hq hr; positivity
    have eq : Ev (triple z v A = triple v z A) :=
      .of_forall fun {_} => by simp [triple, mul_comm]
    ugrow [le, raw, h.off hv hz sep n, eq]

end Veil

end

/-! ## Dyad testing for torus products -/

lemma triple_swap (z v A : F) : triple z v A = triple z A v := by
  unfold triple
  simp_rw [mul_right_comm _ (v _) (A _)]

lemma triple_flip (z v A : F) : triple z v A = triple v z A := by
  unfold triple
  simp_rw [mul_comm (z _) (v _)]

lemma triple_mul (z v A : F) : triple z v A = test (z*v) A := by
  rw [test]; rfl

lemma triple_test (z v A : F) : test z (A*v) = triple z v A := by
  simp [test, triple, mul_assoc, mul_comm (A _) (v _)]

variable [Zoom]

structure Packet (k : Hy ℝ) (z : Hy (F)) (Z : Hy ℝ) : Prop where
  onb : OnBand k z
  size : z ≲g[poly,L2 tvol] Z

variable {A z v : Hy (F)} {a ζ b k q Z W : Hy ℝ} {s : ℝ} {w : Hy (ℝ → ℝ)}

lemma ht_mul (hA : TR 0 A) (hv : TR 0 v)
    (h : ∀ (k : Hy ℝ) (z : Hy (F)), Packet k z (√k)⁻¹ →
      k^(s+1/2) * w k * triple z v A ≲[poly] a) :
    A*v ≲g[poly,Ht s w] a := by
  refine yt_iff.mpr ⟨(hA.smul hv).p, (hA.smul hv).c, fun k m z hz => ?_⟩
  have hk := hz.mono Atom.k1
  have g : Packet k z (√k)⁻¹ :=
    ⟨onb hk (by norm_num : (1:ℝ) ≤ 4) (hz.mono Atom.band),
      _, hz.mono Atom.size, by ugrow [hk,hz.mono Atom.m1]⟩
  simp only [triple_test]
  ugrow [h k z g]

lemma ht_tr (h : v ≲g[poly,Ht s w] b) : TR 0 v :=
  TR.mk0 (yt_iff.mp h).1 (yt_iff.mp h).2.1

variable [Depth]

structure Fee (k q f : Hy ℝ) : Prop where
  raw : f ≲[poly] 1+r*q
  near : k ≐ q → f ≲[poly] 1

variable [Early]

lemma select [KernelAPI] [Slow] (hw : Moderate w)
    (hz : TR 0 z) (hk : Ev (1 ≤ k)) (hA : TR 0 A)
    (hv : v ≲g[poly,Ht s w] b) :
    ∃ (q f : Hy ℝ) (u : Hy (F)), Packet q u (b / (q^s * w q)) ∧ Fee k q f ∧
      triple z v A ≲[poly] f * triple z u A := by
  have adm : Ev (Admits (fun u => ‖triple z u A‖)) := by
    filter_upwards [(hz.smul hA).c] with _ c
    simp only [triple_swap _ _ A, triple_mul]
    exact Admits.test c
  obtain ⟨q,d,g,j⟩ := (ht_tr hv).select_near adm hk one_pos
  have hq := dy_one d
  have p : Packet q (dyad q v) (b / (q^s * w q)) :=
    ⟨dyad_onb hq _, ((HCost.ht_iff subp_poly hw).mp hv).2.2 q d⟩
  by_cases eq : k ≐ q
  · exact ⟨q,1,_,p,⟨by ugrow [r_pos,hq], fun _ => .refl _⟩, by ugrow [hk,hq,eq,j]⟩
  · have l := (logFee_tau hq (by norm_num : (0:ℝ)<1/2)).mono subp_poly
    unfold tau at l
    exact ⟨q,1+r*q,_,p,⟨.refl _, fun e => (eq e).elim⟩, by ugrow [r_pos,hq,g,l]⟩

/-! ## Weight qualities -/

structure Thick (w : Hy (ℝ → ℝ)) : Prop where
  modulate : Moderate w
  lower {k : Hy ℝ} : Ev (1 ≤ k) → (1+r*k)^10 ≲ w k
  mono {k q : Hy ℝ} : Ev (1 ≤ k) → Ev (1 ≤ q) → k ≲ q → w k ≲ w q
  upper : ∃ L : ℝ, 0 ≤ L ∧ ∀ {k : Hy ℝ}, Ev (1 ≤ k) → w k ≲ (1+r*k)^L

omit [Zoom] [Depth] [Early] in
lemma rise {x y : Hy ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : x ≲ y) (p : Ev (0 < x)) (q : Ev (0 < y)) : x^s ≲ y^s := by
  aprice [hs,h,p,q]

lemma thick (h : Heavy w) : Thick w := by
  obtain ⟨J,m,i,N,hJ,hm,hN,e⟩ := h
  have g := Moderate.wt (r_pos.mono le_of_lt)
    (hN.mono (le_trans zero_le_one)) J m i
  have eq (k : Hy ℝ) : Ev (w k = wt r N J m i k) :=
    e.mono fun h => congrFun h k
  refine ⟨g.congr (fun k hk => by ugrow [g.pos hk,eq k]) (fun k _ => by ugrow [eq k]),
    fun {k} hk => ?_, fun {k q} hk hq p => ?_,
    J+i+m, by linarith, fun {k} hk => ?_⟩
  all_goals simp only [wt, tw, tau] at eq
  · aprice [hJ,hm,hN,r_pos,hk,eq k]
  · have t : (1+r*k)^(J+i) ≲ (1+r*q)^(J+i) := by
      apply rise (by linarith) <;> ugrow [r_pos,hk,hq,p]
    have u : (1+r/N*k)^m ≲ (1+r/N*q)^m := by
      apply rise hm <;> ugrow [r_pos,hN,hk,hq,p]
    ugrow [t,u,eq k,eq q]
  · have u : (1+r/N*k)^m ≲ (1+r*k)^m := by
      apply rise hm <;> ugrow [r_pos,hN,hk]
    have v : Ev ((1+r*k)^(J+i+m) = (1+r*k)^(J+i)*(1+r*k)^m) := by
      filter_upwards [hk,r_pos] with _ hk hr using Real.rpow_add (by positivity) _ _
    ugrow [eq k,u,v]

/-! ## Torus products with veils -/

namespace Veil

variable [KernelAPI] (h : Veil A a ζ)
include h

lemma mul [Slow] (hw : Thick w) (hv : v ≲g[poly,Ht (-1/2) w] b) :
    A*v ≲g[poly,Ht (-1/2) w] ζ*a*b := by
  refine ht_mul h.base.base (ht_tr hv) (fun k z hz => ?_)
  have hk := hz.onb.one
  obtain ⟨q,f,u,hu,fee,g⟩ := select hw.modulate hz.onb.base hk h.base.base hv
  have hq := hu.onb.one
  have dz : DepthTest ζ k z (drip (r*k)) (√k)⁻¹ :=
    ⟨hz.onb,.inl (.refl _),hz.size⟩
  have du : DepthTest ζ q u ζ (b / (q^((-1:ℝ)/2) * w q)) :=
    ⟨hu.onb,.inr (.refl _),hu.size⟩
  have pw := hw.modulate.pos hq
  by_cases near : k ≐ q
  · have raw := h.base.triple_bound dz du
    unfold drip at raw
    have mw := hw.mono hk hq (by ugrow [near])
    ugrow [r_pos,hk,hq,raw,g,fee.near near,pw,mw,near]
  · obtain ⟨L,hL,wL⟩ := hw.upper
    have lw : w k ≲ (1+r*(k+q))^L := (wL hk).trans (by
      apply rise hL <;> ugrow [r_pos,hk,hq])
    have rapid := h.rapid dz du near L
    unfold drip at rapid
    ugrow [r_pos,hk,hq,g,fee.raw,pw,lw,hw.lower hq,rapid]

omit h [Depth] [Early] [KernelAPI] in
private lemma unitPacket : Packet 1 1 1 := by
  have b : Band 1 1 (1 : F) := by
    refine ⟨fun _ _ => rfl, contDiff_const, fun L i hi => ?_⟩
    have eq : i = 0 := by
      by_contra n
      apply hi
      rw [ray_eq]
      change analyze (fun _ => complexRay L 1) i = 0
      rw [analyze_const]
      simp [n]
    simp [freqSet,eq,brk]
  obtain ⟨D,g⟩ := tor_l2 (v := (1 : F)) continuous_const
  exact ⟨onb (.of_forall le_rfl) le_rfl (.of_forall b), D, .of_forall g, by ugrow []⟩

lemma value [Slow] (j : ℝ) :
    A ≲g[poly,Ht (-1/2) (tw r j)] a*r := by
  suffices A*1 ≲g[poly,Ht (-1/2) (tw r j)] a*r by simpa only [mul_one]
  refine ht_mul h.base.base unitPacket.onb.base (fun k z hz => ?_)
  have hk := hz.onb.one
  have dz : DepthTest ζ k z (drip (r*k)) (√k)⁻¹ :=
    ⟨hz.onb,.inl (.refl _),hz.size⟩
  have du : DepthTest ζ 1 1 (drip (r*1)) 1 :=
    ⟨unitPacket.onb,.inl (.refl _),unitPacket.size⟩
  simp only [tw, tau]
  by_cases near : k ≐ 1
  · have raw := h.base.triple_bound dz du
    unfold drip at raw
    have lw : (1+r*k)^j ≲ 1 := by aprice [r_pos,r_lt,hk,near]
    ugrow [r_pos,hk,raw,lw]
  · have rapid := h.rapid dz du near j
    unfold drip at rapid
    have comp : 1+r*k ≐ 1+r*(k+1) := by ugrow [r_pos,hk]
    have lw : (1+r*k)^j ≲ (1+r*(k+1))^j := by aprice [r_pos,hk,comp]
    ugrow [r_pos,hk,rapid,lw]

end Veil

/-! ## Unrestricted torus products -/

namespace Ordinary

variable {u : Hy (F)} {p P Q f g : Hy ℝ}

omit [Depth] [Early] in
lemma bern (hz : Packet k z Z) (hu : Packet p u P) (hv : Packet q v Q) :
    triple z u v ≲[poly] k^2 * Z * P * Q := by
  have h : z*u ≲g[poly,L2 tvol] k^2 * Z * P :=
    hu.size.lscale (fun x => by
      simp only [Pi.mul_apply, norm_mul]; ugrow [hz.onb.sup hz.size x])
  simp only [triple_mul]
  ugrow [test_bound h hv.size]

variable [KernelAPI]

omit [Zoom] [Depth] [Early] in
lemma triangle (hz : OnBand k z) (hu : OnBand p u) (hv : OnBand q v)
    (h : p ≺ k) (ne : ¬ Ev (triple z u v = 0)) :
    k ≐ q := by
  by_contra n
  apply ne
  simp only [triple_mul]
  refine test_zero_off (k := k) ?_ hv n
  obtain ⟨C,hC,b,c⟩ := hz.both hu
  refine onb hz.one (by linarith : 1 ≤ 2*C) ?_
  have l : Ev (2*C^2*p ≤ k) := by ugrow [h,hz.one]
  exact filter_all _ => Band.mul_hi hC ¡hu.one ¡l ¡b ¡c

lemma ordered (hw : Thick w)
    (hz : Packet k z Z) (hu : Packet p u P) (hv : Packet q v Q)
    (hf : Fee k p f) (hg : Fee k q g) (le : p ≲ q) :
    (p⁻¹ + q⁻¹ + k⁻¹ + r) * f*g * w k * triple z u v ≲[poly]
      r^(-1.5:ℝ) * (w p/√p*P) * (w q/√q*Q) * (√k*Z) := by
  have hk := hz.onb.one
  have hp := hu.onb.one
  have hq := hv.onb.one
  by_cases n : Ev (triple z u v = 0)
  · ugrow [n]
  have lk : k ≲ q := by
    by_contra e
    exact e (by ugrow [triangle hz.onb hu.onb hv.onb (by ugrow [le,e]) n])
  have wq := hw.mono hk hq lk
  have wp := hw.lower hp
  by_cases h : p ≺ q
  · have eq : k ≐ q := by
      have ne : ¬ Ev (triple v u z = 0) := fun e => n (e.mono fun b => by
        rw [triple_swap, triple_flip, triple_swap]; exact b)
      ugrow [triangle hv.onb hu.onb hz.onb h ne]
    have flip : Ev (triple z u v = triple u z v) := .of_forall (triple_flip ..)
    ugrow [r_pos,hk,hp,hq,bern hu hz hv,flip,wq,wp,hf.raw,hg.near eq,eq,le]
  · ugrow [r_pos,hk,hp,hq,bern hz hu hv,wq,wp,hf.raw,hg.raw,le,h,lk]

lemma packet (hw : Thick w)
    (hz : Packet k z Z) (hu : Packet p u P) (hv : Packet q v Q)
    (hf : Fee k p f) (hg : Fee k q g) :
    (p⁻¹ + q⁻¹ + k⁻¹ + r) * f*g * w k * triple z u v ≲[poly]
      r^(-1.5:ℝ) * (w p/√p*P) * (w q/√q*Q) * (√k*Z) := by
  by_cases le : p ≲ q
  · exact ordered hw hz hu hv hf hg le
  have h := ordered hw hz hv hu hg hf (by ugrow [le])
  have eq : Ev (triple z u v = triple z v u) := .of_forall (triple_swap ..)
  ugrow [r_pos,hz.onb.one,hu.onb.one,hv.onb.one,h,eq]

variable [Slow]

lemma test (hw : Thick w)
    (hz : Packet k z (√k)⁻¹)
    (hu : u ≲g[poly,Ht s w] a)
    (hv : v ≲g[poly,Ht (-1/2) w] b) :
    ∃ p : Hy ℝ, Ev (1 ≤ p) ∧
      (p⁻¹ + k⁻¹ + r) * w k * triple z v u ≲[poly]
        r^(-1.5:ℝ) * a/(p^s * √p) * b := by
  have hk := hz.onb.one
  obtain ⟨q,g,v',hv',hg,j⟩ := select hw.modulate hz.onb.base hk (ht_tr hu) hv
  obtain ⟨p,f,u',hu',hf,i⟩ := select hw.modulate hz.onb.base hk hv'.onb.base hu
  have swap : Ev (triple z v' u = triple z u v') := .of_forall (triple_swap ..)
  have hp := hu'.onb.one
  have hq := hv'.onb.one
  refine ⟨p,hp,?_⟩
  ugrow [r_pos,hk,hp,hq,j,i,swap,packet hw hz hu' hv' hf hg]

lemma high (hw : Thick w)
    (hu : u ≲g[poly,Ht (1/2) w] a)
    (hv : v ≲g[poly,Ht (-1/2) w] b) :
    u*v ≲g[poly,Ht (-1/2) w] r^(-1.5:ℝ)*a*b := by
  refine ht_mul (ht_tr hu) (ht_tr hv) (fun k z hz => ?_)
  obtain ⟨p,hp,h⟩ := test hw hz hu hv
  ugrow [r_pos,hz.onb.one,hp,h]

lemma low (hw : Thick w)
    (hu : u ≲g[poly,Ht (-1/2) w] a)
    (hv : v ≲g[poly,Ht (-1/2) w] b) :
    u*v ≲g[poly,Ht (-3/2) (w * tau r)] r^(-1.5:ℝ)*a*b := by
  refine ht_mul (ht_tr hu) (ht_tr hv) (fun k z hz => ?_)
  obtain ⟨p,hp,h⟩ := test hw hz hu hv
  simp only [Pi.mul_apply, tau]
  ugrow [r_pos,hz.onb.one,hp,h]

end Ordinary

/-! ## Localization -/

variable [Slow]

lemma veil (slick : Slick A) (h : Layer A a) (small : ThinJet A (a*ζ^2)) (j : Hy ℤ) :
    Veil (spot j A) a ζ := by
  simp only [spot_frame]
  have mask := TestMask.spot_in
  have off (n : ℕ) : Ev (OffReg n (recenter j A)) :=
    filter_all _ => fun _ hx => ((¡(slick.isCd n)).recenter _).contDiffAt hx
  have tr (n : ℕ) : TR n (framed spotIn (recenter j A)) :=
    (off n).mono fun d => d.reg mask
  refine ⟨tr, fun ds => ?_⟩
  let D : Hy (F) := pds ds (framed spotIn (recenter j A))
  have pos : Ev (0 < r^ds.length) := r_pos.mono fun e => pow_pos e _
  have jet (x : Hy (V 4)) (hx : Ev (x ∈ ringSet)) :
      D x ≲[poly] (r^ds.length)⁻¹ * density ds.length r (recenter j A) x := by
    have g : r^ds.length * ‖D x‖ ≲[poly] density ds.length r (recenter j A) x :=
      frame_point (δ := r) (by ugrow [r_pos,r_lt]) mask (off _) ds le_rfl x hx
    ugrow [g,pos]
  change Glass D _ _
  refine ⟨(tr ds.length).pds ds (by simp), ?_,
    ((h.film _ _).scale jet).trans (by ugrow []),
    fun x hx => by ugrow [jet x hx, small ds.length j x hx]⟩
  exact .of_forall fun {_} _ hx n => by_contra fun m => n (framed_out mask _ _ hx m)

lemma layer_value [KernelAPI] (slick : Slick A) (h : Layer A a) (j : ℝ) :
    A ≲g[poly,H (-1/2) (tw r j)] a*r :=
  h_iff.mpr ⟨(slick.isCd 0).mono (·.1), fun i =>
    (veil slick h (ζ := 1) (by simpa using h.sup) i).value j⟩

variable [CylAPI]

lemma via_spot {t : ℝ} {w' : Hy (ℝ → ℝ)} {c : Hy ℝ} (hw : Thick w)
    (hv : v ≲g[poly,H s w] b)
    (h : ∀ (j : Hy ℤ) (v' : Hy (F)), v' ≲g[poly,Ht s w] b →
      spot j A * v' ≲g[poly,Ht t w'] c) :
    A*v ≲g[poly,H t w'] c := by
  refine h_iff.mpr ⟨(h_iff.mp hv).1.mono (fun p => by simp [p]), fun j => ?_⟩
  obtain ⟨η,mask,e⟩ := TestMask.spot_in.enlarge
  refine (h j _ (((spaces subp_poly).h_bridge hw.modulate).look mask hv j)).congr (.of_forall ?_)
  intro _
  funext x
  simp only [spot, Pi.mul_apply, look_apply, smul_eq_mul]
  by_cases n : spotIn (wrap x) = 0
  · simp [n]
  have g : η (wrap x) = 1 :=
    subset_of_mem_nhdsSet e (subset_tsupport _ n)
  rw [g, one_mul, mul_assoc]

variable [KernelAPI]

lemma veil_product (hw : Thick w) (slick : Slick A)
    (h : Layer A a) (small : ThinJet A (a*ζ^2))
    (hv : v ≲g[poly,H (-1/2) w] b) :
    A*v ≲g[poly,H (-1/2) w] ζ*a*b :=
  via_spot hw hv fun j _ hv' => (veil slick h small j).mul hw hv'

lemma scalar (hw : Thick w) (slick : Slick A) :
    BilinearBounds w (.mul ℝ ℝ) A v where
  high h hv := via_spot hw hv fun j _ => Ordinary.high hw ((h_iff.mp h).2 j)
  low h hv := via_spot hw hv fun j _ => Ordinary.low hw ((h_iff.mp h).2 j)
  thin h hv := veil_product hw slick (.of_small h) (h.trans (by ugrow [r_pos])) hv
  layer h hv := (veil_product hw slick h (ζ := 1) (by simpa using h.sup) hv).trans (by ugrow [])

/-! ## Finite-dimensional targets -/

variable {E D G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {u : Hy (V 4 → E)} {y : Hy (V 4 → D)}

omit [CylAPI] in
lemma layer_high (hu : Layer u a) (hs : Slick u) (j : ℝ) :
    u ≲g[poly,H (-1/2) (tw r j)] a*r := by
  have h : (∑ i : Dim E, Spaces.dir i ∘ coord i ∘ u)
      ≲g[poly,H (-1/2) (tw r j)] a*r :=
    h_ok.sum fun i _ =>
      (layer_value (hs.clm _) (hu.clm hs (coord i)) j).hClm (Spaces.dir i)
  exact h.congr (.of_forall (fun {_} => funext fun x => by
    rw [Finset.sum_apply]; exact reassemble (u x)))

omit [Depth] [Early] [Slow] [KernelAPI] [CylAPI] in
lemma assemble (L : E →L[ℝ] D →L[ℝ] G)
    (h : ∀ i j, ((coord i ∘ u) * (coord j ∘ y)) ≲g[poly,H s w] a) :
    (fun x => L (u x) (y x)) ≲g[poly,H s w] a := by
  let term (i : Dim E) (j : Dim D) : ℝ →L[ℝ] G :=
    (L (Spaces.dir i 1)).comp (Spaces.dir j)
  have g : (∑ i, ∑ j, term i j ∘ ((coord i ∘ u) * (coord j ∘ y))) ≲g[poly,H s w] a :=
    h_ok.sum fun i _ => h_ok.sum fun j _ => (h i j).hClm _
  refine g.congr (.of_forall ?_)
  intro _
  funext x
  conv_rhs => rw [← reassemble (u x), ← reassemble (y x), map_sum L, sum_apply]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let c := coord i (u x)
  let d := coord j (y x)
  change term i j (c • d) = L (Spaces.dir i c) (Spaces.dir j d)
  rw [map_smul, show Spaces.dir i c = c • Spaces.dir i 1 by rw [← map_smul, smul_eq_mul, mul_one],
    map_smul]; rfl

lemma product (hw : Heavy w) (hs : Slick u) (L : E →L[ℝ] D →L[ℝ] G) :
    BilinearBounds w L u y := by
  have h (i : Dim E) (j : Dim D) := scalar (thick hw)
    (hs.clm (coord i)) (v := coord j ∘ y)
  exact {
    high := fun hu hy => assemble L (fun i j => (h i j).high (hu.hClm _) (hy.hClm _))
    low := fun hu hy => assemble L (fun i j => (h i j).low (hu.hClm _) (hy.hClm _))
    thin := fun hu hy => assemble L (fun i j => (h i j).thin
      (fun n l _ hx => (density_clm n l hx _ (hs.isCd n)).trans (hu n l _ hx))
      (hy.hClm _))
    layer := fun hu hy => assemble L (fun i j => (h i j).layer (hu.clm hs _) (hy.hClm _))
  }

end Surface
end

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Rig.Spaces SmoothBranching.Micro

theorem surface_layer [CylAPI] [KernelAPI] : LayerAPI where
  product hw hf _ := Surface.product hw hf
  layer := Surface.layer_high

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Solve.surface_layer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve
