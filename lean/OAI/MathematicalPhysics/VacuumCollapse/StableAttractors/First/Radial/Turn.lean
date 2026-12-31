module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Volterra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODETransportIntegral

/-!
# Radial system and turn solver

For the construction corresponding to [V] C5.

Our metric in the inner region has the form

    exp(-2s) [2q ds² + 2(1-2p) ds dy - 2l p dy² + dω²],   p = 1-ql.

The functions depend on y, increasing from first to second center.
At the second horizon we use the same gauge with y reversed and p
replaced by 1-p (so again p avoids 0 in that orientation).

We parameterize gas directions at unit angular momentum by a
signed velocity v: y-speed in the product metric multiplied by sign of energy.
This lets us use the same equations through turns and horizons.
Our gas will stay bounded in energy, separated from energy zero.

* `State`: algebra including moments (`c,D,j` and fluxes `M,N`).
* Dynamics: regularity and evolution of states (`Reg`, `Evol`),
  flux differentiation, constraint propagation.
* `Turn`: clipped Volterra solver around the turning of null geodesics,
  up to q=-h very close to the first horizon. See also file `Horizon`
  (unified horizon solver) and `Shot` (estimates, shooting).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

set_option autoImplicit false
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open scoped Est Price

open Set Filter Real
open scoped Topology

/-! ## Smooth extension of sqrt and reciprocal -/

def soften (x : ℝ) := Fillet.blend (1/2) x (1/2)

lemma soften_ge (x) : 1/2 ≤ soften x :=
  Fillet.right_le_blend (half_pos zero_lt_one) ..

lemma soften_pos (x) : 0 < soften x := by price only [soften_ge x]

lemma soften_eq {x : ℝ} (h : 1 ≤ x) : soften x = x :=
  Fillet.blend_left (half_pos zero_lt_one) (by price)

lemma soften_cases (x : ℝ) : soften x = x ∨ soften x ≤ 1 := by
  simpa only [add_halves] using! Fillet.blend_cases (half_pos zero_lt_one) x (1/2)

def sqr (x : ℝ) := √(soften x)
def recip (x : ℝ) := (soften x)⁻¹

lemma sqr_pos (x : ℝ) : 0 < sqr x := Real.sqrt_pos.mpr (soften_pos _)
lemma sqr_sq {x : ℝ} (h : 1 ≤ x) : sqr x ^ 2 = x := by
  rw [sqr, sq_sqrt (soften_pos x).le, soften_eq h]

lemma recip_eq {x : ℝ} (h : 1 ≤ x) : recip x = x⁻¹ := by rw [recip, soften_eq h]

lemma recip_pos (x) : 0 < recip x := inv_pos.mpr (soften_pos x)

lemma recip_le (x) : recip x ≤ 2 := by
  rw [recip]
  price only [soften_ge x]

section
variable {n : ℕ∞}
lemma smooth_soften : ContDiff ℝ n soften :=
  contDiff_iff_contDiffAt.mpr fun _ => Fillet.blend_smooth _ contDiffAt_id contDiffAt_const

lemma smooth_sqr : ContDiff ℝ n sqr := smooth_soften.sqrt fun _ => (soften_pos _).ne'

lemma smooth_recip : ContDiff ℝ n recip := smooth_soften.inv fun _ => (soften_pos _).ne'

@[fun_prop] lemma continuous_sqr : Continuous sqr := (smooth_sqr (n := ⊤)).continuous
end

/-! ## Radial states -/

/-- Metric fields q, l and k (=-q' in a solution), and gas field B.
We track the regularity of these fields individually (no topology
on states). -/
@[ext] structure State where
  q : ℝ
  l : ℝ
  k : ℝ
  B : ℝ → ℝ

namespace State

variable (s : State)

def p := 1 - s.q * s.l
/-- Energy squared on the range of interest. -/
def μ (v : ℝ) := v^2 - 2*s.q
/-- Magnitude of energy, smoothly filled in at low values. -/
def e (v : ℝ) := sqr (s.μ v)
/-- Signed null velocity coordinate. `z=0` can occur on a horizon. -/
def z (v : ℝ) := v + s.e v
/-- Square-root brightness variable (W ≥ 0; the sign of B can vary).
In this form even the moments that seem singular at z=0 are regular. -/
def W (v : ℝ) := s.z v * s.B v

/-- Integration against the weight B²/e.
With our bounds (`Physical` and q ≤ 32) the weight vanishes for |v| ≥ 32. -/
def avg (f : ℝ → ℝ) := ∫ v in (-32:ℝ)..32, f v * ((s.B v)^2 / s.e v)

/-! ### Moments

The stress will reduce to D, c, j. The fluxes M, N in the constraints
also have such algebraic expressions (`Physical.M_eq`, `Physical.N_eq`);
they are chosen so their y-derivatives are easy to calculate.
-/

def D := s.avg fun _ => 1
def c := s.avg fun v => (s.z v)^2
def j := s.avg fun v => (s.z v)^4 / 4

/-- Flux for test function f. We'll differentiate for tests that
can depend on y as well as v. -/
def flux (f : ℝ → ℝ) := s.avg fun v => v * s.z v * f v

def M := s.flux fun _ => 2

/-- This flux is ∫ v W². -/
def N := s.flux fun v => s.z v * s.e v

/-! ### Right-hand sides and constraints -/

def dl := s.l^2 - s.D
def dp := s.k*s.l - s.q*s.dl
def dM := (4+2*s.k)*s.D - 2*s.l*s.M
def dN := s.c - 2*s.q*s.D - 2*s.l*s.N
def dk := -2*s.dp + s.dN

def err := s.k - (1 - 2*s.p + s.N)
def con := 1 - 2*s.l*(s.p + s.N) - s.M

/-- Conditions on the gas field including support in the energy range. -/
structure Physical : Prop where
  cont : Continuous s.B
  support : ∀ v, s.B v ≠ 0 → s.μ v ∈ Icc 2 441
  positive : ∀ v, s.B v ≠ 0 → 0 < s.W v

/-- Physical and satisfying both constraints. -/
structure Exact : Prop extends s.Physical where
  err : s.err = 0
  con : s.con = 0

/-! ### Algebra for signed speed -/

lemma p_eq : s.p = 1 - s.q*s.l := rfl
lemma W_eq (v) : s.W v = s.z v * s.B v := rfl
lemma μ_eq (v) : s.μ v = v^2 - 2*s.q := rfl
lemma z_eq (v) : s.z v = v + s.e v := rfl
lemma e_pos (v) : 0 < s.e v := sqr_pos _
lemma e_sq {v} (hv : 1 ≤ s.μ v) : (s.e v)^2 = s.μ v := sqr_sq hv

lemma z_prod {v} (hv : 1 ≤ s.μ v) :
    s.z v * (v - s.e v) = 2*s.q := by
  price only [s.z_eq v, s.e_sq hv, s.μ_eq v]

lemma μ_neg (v) : s.μ (-v) = s.μ v := by unfold μ; rw [neg_sq]
lemma e_neg (v) : s.e (-v) = s.e v := congrArg sqr (s.μ_neg v)

@[fun_prop] lemma continuous_μ : Continuous s.μ := by unfold μ; fun_prop
@[fun_prop] lemma continuous_e : Continuous s.e := continuous_sqr.comp s.continuous_μ
@[fun_prop] lemma continuous_z : Continuous s.z := continuous_id.add s.continuous_e

variable {s}

lemma Physical.W_zero_iff (h : s.Physical) {v} : s.W v = 0 ↔ s.B v = 0 :=
  ⟨fun hv => by_contra fun hn => (h.positive v hn).ne' hv,
    fun hv => by rw [W, hv, mul_zero]⟩

lemma Physical.dead (h : s.Physical) {v} (hv : s.μ v < 2) : s.B v = 0 :=
  not_ne_iff.mp fun hb => hv.not_ge (h.support v hb).1

lemma Physical.nonneg (h : s.Physical) (v) : 0 ≤ s.W v := by
  by_cases hv : s.B v = 0
  · rw [W, hv, mul_zero]
  exact (h.positive v hv).le

lemma Physical.z_zero (h : s.Physical) {v} (hz : s.z v = 0) :
    s.B v = 0 :=
  h.W_zero_iff.mp (by rw [W, hz, zero_mul])

lemma Physical.W_div (h : s.Physical) (v) : s.W v / s.z v = s.B v := by
  by_cases hz : s.z v = 0
  · rw [hz, div_zero, h.z_zero hz]
  exact mul_div_cancel_left₀ _ hz

lemma Physical.B_unique {t : State} (h : s.Physical) (ht : t.Physical)
    (eq : s.q = t.q) (he : ∀ v, s.W v = t.W v) : s.B = t.B := by
  have ez : s.z = t.z := by unfold z e μ; rw [eq]
  funext v
  rw [← h.W_div, ← ht.W_div, he, ez]

lemma Physical.contW (h : s.Physical) : Continuous s.W := s.continuous_z.mul h.cont

lemma Physical.small (h : s.Physical) (hq : s.q ≤ 32) {v} (hv : s.B v ≠ 0) :
    v ∈ Ioo (-32) 32 := by
  price only [hq, s.μ_eq v, h.support v hv]

lemma Physical.data (h : s.Physical) {v} (hv : s.B v ≠ 0) :
    s.μ v ∈ Icc 2 441 ∧
    s.μ v = v^2 - 2*s.q ∧
    0 < s.e v ∧
    (s.e v)^2 = s.μ v ∧
    s.z v = v + s.e v :=
  ⟨h.support v hv, s.μ_eq v, s.e_pos v,
    s.e_sq (by price only [h.support v hv]), s.z_eq v⟩

/-! ### Algebra for moments -/

lemma range_le : (-32:ℝ) ≤ 32 := by norm_num

/-- Package a moment identity y = avg f; lets us reduce estimates to
pointwise ones (`Physical.le`). For composability, the continuity of B
is only needed when applying the identity. -/
structure Has (s : State) (y : ℝ) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  eq : Continuous s.B → s.avg f = y

namespace Has

variable {x y : ℝ} {f g : ℝ → ℝ}

lemma integrand (hf : s.Has x f) (h : Continuous s.B) :
    Continuous (fun v => f v * ((s.B v)^2 / s.e v)) :=
  hf.cont.mul ((h.pow 2).div s.continuous_e (fun _ => (s.e_pos _).ne'))

lemma empty (hf : s.Has x f) (h : ∀ v, s.B v = 0) : x = 0 := by
  have hb : s.B = fun _ => 0 := funext h
  rw [← hf.eq (by rw [hb]; exact continuous_const)]
  simp [avg, h]

lemma lit (hf : s.Has x f) (hx : x ≠ 0) : ∃ v, s.B v ≠ 0 := by
  by_contra! h
  exact hx (hf.empty h)

lemma zero (s : State) : s.Has 0 (fun _ => 0) :=
  ⟨continuous_const, fun _ => by simp only [avg, zero_mul, intervalIntegral.integral_zero]⟩

lemma add (hf : s.Has x f) (hg : s.Has y g) :
    s.Has (x+y) (fun v => f v + g v) := by
  refine ⟨hf.cont.add hg.cont, fun h => ?_⟩
  rw [← hf.eq h, ← hg.eq h]
  unfold avg
  simp only [add_mul]
  exact intervalIntegral.integral_add ((hf.integrand h).intervalIntegrable ..)
    ((hg.integrand h).intervalIntegrable ..)

lemma mul (a : ℝ) (hf : s.Has x f) :
    s.Has (a*x) (fun v => a * f v) := by
  refine ⟨continuous_const.mul hf.cont, fun h => ?_⟩
  rw [← hf.eq h]
  simp only [avg, mul_assoc, intervalIntegral.integral_const_mul]

lemma sub (hf : s.Has x f) (hg : s.Has y g) :
    s.Has (x-y) (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.mul (-1))

end Has

lemma has_avg (s : State) {f} (hf : Continuous f) : s.Has (s.avg f) f :=
  ⟨hf, fun _ => rfl⟩

namespace Physical

variable {f g : ℝ → ℝ} {x y : ℝ}

lemma le (h : s.Physical) (hf : s.Has x f) (hg : s.Has y g)
    (hle : ∀ v, s.B v ≠ 0 → f v ≤ g v) :
    x ≤ y := by
  rw [← hf.eq h.cont, ← hg.eq h.cont]
  refine intervalIntegral.integral_mono range_le
    ((hf.integrand h.cont).intervalIntegrable ..)
    ((hg.integrand h.cont).intervalIntegrable ..) (fun v => ?_)
  by_cases hv : s.B v = 0
  · simp [hv]
  exact mul_le_mul_of_nonneg_right (hle v hv) (div_nonneg (sq_nonneg _) (s.e_pos _).le)

lemma eq (h : s.Physical) (hf : s.Has x f) (hg : s.Has y g)
    (he : ∀ v, s.B v ≠ 0 → f v = g v) :
    x = y :=
  le_antisymm (h.le hf hg fun v hv => (he v hv).le)
    (h.le hg hf fun v hv => (he v hv).ge)

end Physical

section

variable (s : State)

lemma has_c : s.Has s.c (fun v => (s.z v)^2) := s.has_avg (by fun_prop)
lemma has_D : s.Has s.D (fun _ => 1) := s.has_avg continuous_const
lemma has_j : s.Has s.j (fun v => (s.z v)^4/4) := s.has_avg (by fun_prop)

lemma has_M : s.Has s.M (fun v => v * s.z v * 2) := s.has_avg (by fun_prop)

lemma has_N : s.Has s.N (fun v => v * s.e v * (s.z v)^2) := by
  have h : (fun v => v * s.e v * (s.z v)^2)
      = (fun v => v * s.z v * (s.z v * s.e v)) := by
    funext v
    price only
  rw [h]
  exact s.has_avg (by fun_prop)

end

namespace Physical

lemma D_nonneg (h : s.Physical) : 0 ≤ s.D :=
  h.le (.zero s) s.has_D fun _ _ => zero_le_one
lemma c_nonneg (h : s.Physical) : 0 ≤ s.c :=
  h.le (.zero s) s.has_c fun _ _ => sq_nonneg _

lemma M_eq (h : s.Physical) : s.M = s.c + 2*s.q*s.D :=
  h.eq s.has_M (s.has_c.add (s.has_D.mul _))
    fun v hv => by price +ideal only [h.data hv]

lemma N_eq (h : s.Physical) : s.N = s.j - s.q^2*s.D :=
  h.eq s.has_N (s.has_j.sub (s.has_D.mul _))
    fun v hv => by price +ideal only [h.data hv]

open intervalIntegral in
/-- Transfer a lower bound on W to c. -/
lemma c_lower (h : s.Physical)
    {a b r : ℝ} (ha : -32 ≤ a) (hb : a ≤ b) (hc : b ≤ 32)
    (hr : 0 ≤ r) (hw : ∀ v ∈ Icc a b, r ≤ s.W v) :
    (b-a)*r^2 ≤ 21*s.c := by
  rw [← (s.has_c.mul 21).eq h.cont]
  let f v := 21*(s.z v)^2*((s.B v)^2/s.e v)
  have cf : Continuous f :=
    (s.has_c.mul 21).integrand h.cont
  have pos (v) : 0 ≤ f v := by unfold f; price only [s.e_pos v]
  calc
    _ = ∫ _ in a..b, r^2 := by rw [integral_const, smul_eq_mul]
    _ ≤ ∫ v in a..b, f v := by
      refine integral_mono_on hb intervalIntegrable_const (cf.intervalIntegrable ..) ?_
      intro v hv
      by_cases h0 : s.B v = 0
      · price only [hw v hv, hr, s.W_eq v, h0, pos v]
      unfold f
      have h1 : 0 < s.e v ∧ s.e v ≤ 21 := by price only [h.data h0]
      have h2 : r^2 ≤ (s.z v)^2 * (s.B v)^2 := by price only [hr, hw v hv, s.W_eq v]
      rw [← mul_div_assoc, le_div_iff₀ h1.1]
      price only [h1, h2]
    _ ≤ _ := integral_mono_interval ha hb hc (.of_forall pos) (cf.intervalIntegrable ..)

end Physical

/-! ### Constrained states -/

namespace Exact

lemma k_eq (h : s.Exact) : s.k = 1 - 2*s.p + s.N := sub_eq_zero.mp h.err

lemma relation (h : s.Exact) : 1 = 2*s.l*(s.p + s.N) + s.M := by
  have t := h.con
  unfold State.con at t
  price only [t]

lemma dp_eq (h : s.Exact) : 2*s.dp = 1 - 4*s.l*s.p - s.c := by
  unfold dp dl
  price +ideal only [h.k_eq, h.relation, h.toPhysical.M_eq, s.p_eq]

lemma q_dp (h : s.Exact) : s.q*s.dp = s.j - s.k*s.p - s.p^2 := by
  unfold dp dl
  price +ideal only [h.k_eq, h.toPhysical.N_eq, s.p_eq]

lemma dk_eq (h : s.Exact) : s.dk = -2 + 6*s.l*s.p + 3*s.c := by
  unfold dk dN
  price +ideal only [h.dp_eq, h.relation, h.toPhysical.M_eq]

lemma dk_key (h : s.Exact) :
    (1+s.N)*s.dk = (1-s.N)^2 + s.N*(3*s.c-s.N) - 6*s.q*(s.D + s.l^2*s.N) := by
  price +ideal only [h.dk_eq, h.relation, h.toPhysical.M_eq, s.p_eq]

end Exact

/-! ### Reversal in q>0 -/

variable (s)

/-- Change to the other gauge (including reversing y-orientation). -/
def rev : State :=
  ⟨s.q, s.p / s.q, -s.k, fun v => (-(s.z (-v))^2 / (2*s.q)) * s.B (-v)⟩

lemma rev_q : s.rev.q = s.q := rfl
lemma rev_l : s.rev.l = s.p / s.q := rfl
lemma rev_k : s.rev.k = -s.k := rfl
lemma rev_e : s.rev.e = s.e := rfl
lemma rev_z : s.rev.z = s.z := rfl

variable {s}

lemma rev_p (hq : 0 < s.q) : s.rev.p = 1 - s.p := by
  rw [p, rev_q, rev_l]
  price +ideal only [hq]

namespace Physical

lemma pair_z (h : s.Physical) {v} (hv : s.B v ≠ 0) :
    s.z v * s.z (-v) = -2*s.q := by
  rw [s.z_eq (-v), s.e_neg]
  price +ideal only [h.data hv]

lemma rev_B (v) : s.rev.B (-v) = (-(s.z v)^2 / (2*s.q)) * s.B v := by
  simp only [rev, neg_neg]

lemma rev_W (h : s.Physical) (hq : 0 < s.q) (v) :
    s.rev.W (-v) = s.W v := by
  rw [W, rev_z, rev_B, W]
  by_cases hv : s.B v = 0
  · rw [hv, mul_zero, mul_zero, mul_zero]
  price +ideal only [h.pair_z hv, hq]

lemma B_ne_of_rev {v} (h : s.rev.B (-v) ≠ 0) : s.B v ≠ 0 :=
  fun hv => h (by rw [rev_B, hv, mul_zero])

lemma rev_physical (h : s.Physical) (hq : 0 < s.q) : s.rev.Physical where
  cont := (((s.continuous_z.comp continuous_id'.neg).pow 2).neg.div_const _).mul
    (h.cont.comp continuous_id'.neg)
  support v := by
    rw [← neg_neg v]
    intro hv
    change s.μ (- -v) ∈ _
    rw [μ_neg]
    exact h.support (-v) (B_ne_of_rev hv)
  positive v := by
    rw [← neg_neg v]
    intro hv
    rw [h.rev_W hq]
    exact h.positive (-v) (B_ne_of_rev hv)

lemma rev_rev (h : s.Physical) (hq : 0 < s.q) : s.rev.rev = s := by
  apply State.ext
  · rfl
  · rw [rev_l, rev_p hq, rev_q]
    price +ideal only [s.p_eq, hq]
  · exact neg_neg _
  · have g := h.rev_physical hq
    refine (g.rev_physical hq).B_unique h rfl fun v => ?_
    rw [← h.rev_W hq, ← g.rev_W hq, neg_neg]

lemma rev_transfer (h : s.Physical) (hq : 0 < s.q)
    {f g : ℝ → ℝ} {x y : ℝ} (hf : s.rev.Has x f) (hg : s.Has y g)
    (he : ∀ v, s.B v ≠ 0 → f (-v) * (s.z v)^4 = g v * (4*s.q^2)) :
    x = y := by
  rw [← hf.eq (h.rev_physical hq).cont, ← hg.eq h.cont]
  unfold avg
  have neg (a : ℝ → ℝ) :
      ∫ v in (-32:ℝ)..32, a (-v) = ∫ v in (-32:ℝ)..32, a v := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  rw [← neg]
  refine intervalIntegral.integral_congr (fun v _ => ?_)
  rw [rev_B, rev_e, e_neg]
  by_cases hv : s.B v = 0
  · rw [hv]
    price only
  price +ideal only [he v hv, hq]

lemma rev_c (h : s.Physical) (hq : 0 < s.q) : s.rev.c = s.c := by
  refine h.rev_transfer hq s.rev.has_c s.has_c fun v hv => ?_
  rw [rev_z]
  price +ideal only [h.pair_z hv]

lemma rev_N (h : s.Physical) (hq : 0 < s.q) : s.rev.N = -s.N := by
  rw [← neg_one_mul]
  refine h.rev_transfer hq s.rev.has_N (s.has_N.mul _) fun v hv => ?_
  rw [rev_z, rev_e, e_neg]
  price +ideal only [h.pair_z hv]

lemma rev_D (h : s.Physical) (hq : 0 < s.q) : s.q^2 * s.rev.D = s.j := by
  refine h.rev_transfer hq (s.rev.has_D.mul _) s.has_j fun _ _ => ?_
  price only

end Physical

namespace Exact

lemma rev_exact (h : s.Exact) (hq : 0 < s.q) : s.rev.Exact := by
  have g := h.toPhysical
  have G := g.rev_physical hq
  refine ⟨G, ?_, ?_⟩
  · rw [State.err, rev_k, rev_p hq, g.rev_N hq]
    price only [h.k_eq]
  rw [State.con, rev_l, rev_p hq, g.rev_N hq, G.M_eq, g.rev_c hq, rev_q]
  price +ideal only [h.relation, hq, g.M_eq, g.rev_D hq, g.N_eq, s.p_eq]

lemma rev_dk (h : s.Exact) (hq : 0 < s.q) : s.rev.dk = s.dk := by
  rw [(h.rev_exact hq).dk_eq, h.dk_eq, rev_p hq, rev_l, h.toPhysical.rev_c hq]
  price +ideal only [s.p_eq, hq]

lemma rev_dl (h : s.Exact) (hq : 0 < s.q) :
    s.rev.dl = -(s.dp * s.q + s.p*s.k) / s.q^2 := by
  rw [dl, rev_l]
  price +ideal only [h.q_dp, h.toPhysical.rev_D hq, hq]

end Exact
end State

/-! ### Flat solution -/

/-- Minkowski profile, used on `y ≤ −3`. -/
def flat (y : ℝ) : State := ⟨-y*(y+2)/2, -1/y, y+1, fun _ => 0⟩

namespace Flat
variable {y : ℝ}

lemma q (y) : (flat y).q = -y*(y+2)/2 := rfl
lemma k (y) : (flat y).k = y+1 := rfl
lemma l (y) : (flat y).l = -1/y := rfl
lemma B (y v) : (flat y).B v = 0 := rfl

lemma p (hy : y ≠ 0) : (flat y).p = -y/2 := by rw [State.p, q, l]; price +ideal

lemma N (y) : (flat y).N = 0 := (flat y).has_N.empty (B y)
lemma M (y) : (flat y).M = 0 := (flat y).has_M.empty (B y)

lemma empty (y) : (flat y).Physical :=
  ⟨continuous_const, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩

lemma exact' (hy : y ≠ 0) : (flat y).Exact := by
  refine ⟨empty y, ?_, ?_⟩
  · rw [State.err, N, p hy, k]; price only
  · rw [State.con, N, M, p hy, l]; price +ideal

end Flat

/-!
## Dynamics

States evolving by the radial equations, differentiating moments and
constraint propagation. We derive all the flux equations together by
a test function identity. Also rules for regularity of moments.
-/

section Dynamics
open Extensions

/-! ### Regularity -/

section

variable {T E F : Type} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {t : T} {x : E} {n : ℕ∞}

@[est] lemma joint_sqr {f : T → E → ℝ} (hf : Joint n f t x) :
    Joint n (fun t y => sqr (f t y)) t x :=
  hf.post' smooth_sqr

@[est] lemma joint_transition {f : T → E → ℝ} (hf : Joint n f t x) :
    Joint n (fun t y => smoothTransition (f t y)) t x :=
  hf.post' smoothTransition.contDiff

@[est] lemma joint_recip {f : T → E → ℝ} (hf : Joint n f t x) :
    Joint n (fun t y => recip (f t y)) t x :=
  hf.post' smooth_recip

/-- Local joint regularity in E with parameters in T;
for B this includes the v variable as well. -/
@[estimate s +n]
structure Reg (n : ℕ∞) (s : T → E → State) (t : T) (x : E) : Prop where
  q : Joint n (fun t y => (s t y).q) t x
  k : Joint n (fun t y => (s t y).k) t x
  l : Joint n (fun t y => (s t y).l) t x
  field (v) : Joint n (fun t (y : E × ℝ) => (s t y.1).B y.2) t (x, v)

namespace Reg
attribute [est] q k l

variable {s : T → E → State} {v : T → E → ℝ}

lemma contB (hs : Reg n s t x) : Continuous (s t x).B :=
  continuous_iff_continuousAt.mpr fun v =>
    (hs.field v).contDiffAt.continuousAt.comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl

@[est_weaken] lemma lower (hs : Reg n s t x) {m} (h : m ≤ n) : Reg m s t x :=
  ⟨hs.q.of_le h, hs.k.of_le h, hs.l.of_le h, fun v => (hs.field v).of_le h⟩

lemma param {T' : Type} [TopologicalSpace T'] {g : T' → T} {t' : T'}
    (hs : Reg n s (g t') x) (hg : Continuous g) :
    Reg n (fun t y => s (g t) y) t' x :=
  ⟨hs.q.param' hg, hs.k.param' hg, hs.l.param' hg, fun v => (hs.field v).param' hg⟩

@[est low] lemma comp {g : T → F → E} {p : F}
    (hs : Reg n s t (g t p)) (hg : Joint n g t p) :
    Reg n (fun t y => s t (g t y)) t p := by
  refine ⟨?_, ?_, ?_, fun v => ?_⟩
  · exact hs.q.comp hg
  · exact hs.k.comp hg
  · exact hs.l.comp hg
  · exact (hs.field v).comp (x := (p, v))
      (f := fun t (z : F × ℝ) => (g t z.1, z.2)) (by est)

@[est] lemma B (hs : Reg n s t x) (hv : Joint n v t x) :
    Joint n (fun t y => (s t y).B (v t y)) t x :=
  (hs.field _).comp (f := fun t y => (y, v t y)) (joint_id.prodMk hv)

@[est] lemma μ (hs : Reg n s t x) (hv : Joint n v t x) :
    Joint n (fun t y => (s t y).μ (v t y)) t x := by
  unfold State.μ
  est_core

@[est] lemma e (hs : Reg n s t x) (hv : Joint n v t x) :
    Joint n (fun t y => (s t y).e (v t y)) t x := by
  unfold State.e
  est_core

@[est] lemma z (hs : Reg n s t x) (hv : Joint n v t x) :
    Joint n (fun t y => (s t y).z (v t y)) t x := by
  unfold State.z
  est_core

@[est] lemma W (hs : Reg n s t x) (hv : Joint n v t x) :
    Joint n (fun t y => (s t y).W (v t y)) t x := by
  unfold State.W
  est_core

@[est] lemma avg (hs : Reg n s t x) {g : T → E → ℝ → ℝ}
    (hg : ∀ v, Joint n (fun t (y : E × ℝ) => g t y.1 y.2) t (x, v)) :
    Joint n (fun t y => (s t y).avg (g t y)) t x := by
  unfold State.avg
  est_core
  exact (State.e_pos ..).ne'

@[est] lemma p (hs : Reg n s t x) :
    Joint n (fun t y => (s t y).p) t x := by
  unfold State.p
  est_core

@[est] lemma D (hs : Reg n s t x) :
    Joint n (fun t y => (s t y).D) t x := by
  unfold State.D
  est_core

@[est] lemma N (hs : Reg n s t x) :
    Joint n (fun t y => (s t y).N) t x := by
  unfold State.N State.flux
  est_core

@[est] lemma dl (hs : Reg n s t x) :
    Joint n (fun t y => (s t y).dl) t x := by
  unfold State.dl
  est_core

@[est] lemma dk (hs : Reg n s t x) :
    Joint n (fun t y => (s t y).dk) t x := by
  unfold State.dk State.dp State.dN State.c
  est_core

end Reg
end

/-! ### Differentiation in the strip -/

private lemma split_clm (L : ℝ × ℝ →L[ℝ] ℝ) (a b) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  rw [show (a, b) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) by simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma move_snd {f : ℝ × ℝ → ℝ} {x y d : ℝ}
    (hf : DifferentiableAt ℝ f (x, y))
    (hd : HasDerivAt (fun z => f (x, z)) d y)
    (v : ℝ) :
    Moves f (x, y) (0, v) (f (x, y)) (v*d) := by
  refine ⟨hf, rfl, ?_⟩
  rw [split_clm, zero_mul, zero_add, hf.along_right.unique hd]

lemma split_move {f : ℝ × ℝ → ℝ} {x y a b r c : ℝ}
    (hf : DifferentiableAt ℝ f (x, y)) (ha : a ≠ 0)
    (he : a*c + b*deriv (fun z => f (x, z)) y = r) :
    Moves f (x, y) (a, b) (f (x, y)) r ↔ HasDerivAt (fun z => f (z, y)) c x := by
  rw [hf.along_right.deriv] at he
  constructor
  · intro h
    have v := h.velocity
    rw [split_clm] at v
    exact hf.along_left.congr_deriv (mul_left_cancel₀ ha (add_right_cancel (v.trans he.symm)))
  · intro h
    refine ⟨hf, rfl, ?_⟩
    rw [split_clm, hf.along_left.unique h, he]

/-- Horizontal derivative of a flux, expressed via the phase derivative
in direction `(v,c)` (the extra vertical term integrates to zero). -/
private lemma strip {x a b : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ∀ v, ContDiffAt ℝ 1 f (x, v)) (edge : f (x, b) = f (x, a)) (c : ℝ) :
    HasDerivAt (fun x => ∫ v in a..b, v * f (x, v))
      (∫ v in a..b, fderiv ℝ f (x, v) (v, c)) x := by
  obtain ⟨d, fd⟩ := integrate_transport (a := a) (b := b) le_rfl continuous_id (fun v _ => hf v)
  refine (d.differentiableAt (by simp)).hasFDerivAt.hasDerivAt.congr_deriv ?_
  simpa [edge] using (fd 1 c).2

/-! ### Evolution equations -/

open State

/-- Transport in signed velocity coordinates. -/
def Transport (s : ℝ → State) (x a : ℝ) : Prop :=
  ∀ v, Moves (fun z : ℝ × ℝ => (s z.1).W z.2)
    (x, v) (v, -a*(s x).k) ((s x).W v)
    (a * ((s x).B v - (s x).l * v * (s x).W v))

/-- The evolution equations at x with radial speed a (=dy/dx; allowed
to be negative or zero). Includes regularity and bounds as needed for
flux differentiation. The constraints (`State.Exact`) are separate,
to be propagated along solutions. -/
structure Evol (s : ℝ → State) (x a : ℝ) : Prop where
  dq : HasDerivAt (fun y => (s y).q) (-a * (s x).k) x
  dl : HasDerivAt (fun y => (s y).l) (a * (s x).dl) x
  dk : HasDerivAt (fun y => (s y).k) (a * (s x).dk) x
  tr : Transport s x a
  physical : (s x).Physical
  bounded : (s x).q ≤ 32
  reg : Reg 1 (fun _ : Unit => s) () x

section
variable {s : ℝ → State} {x a : ℝ}

lemma Evol.dp (h : Evol s x a) : HasDerivAt (fun y => (s y).p) (a * (s x).dp) x := by
  unfold State.p State.dp
  exact ((h.dq.mul h.dl).const_sub 1).congr_deriv (by price only)

/-- μ is conserved in phase direction (v,−a k). -/
lemma move_μ (h : HasDerivAt (fun y => (s y).q) (-a * (s x).k) x) (v) :
    Moves (fun z : ℝ × ℝ => (s z.1).μ z.2)
      (x, v) (v, -a*(s x).k) ((s x).μ v) 0 := by
  have i := Moves.id (x, v) (v, -a*(s x).k)
  refine ((i.snd.pow 2).sub ((Moves.const _ _ 2).mul (i.fst.deriv h))).change rfl ?_
  ring

lemma move_e (h : HasDerivAt (fun y => (s y).q) (-a * (s x).k) x) (v) :
    Moves (fun z : ℝ × ℝ => (s z.1).e z.2)
      (x, v) (v, -a*(s x).k) ((s x).e v) 0 :=
  ((move_μ h v).deriv ((smooth_sqr (n := 1)).differentiable
    (by simp) _).hasDerivAt).change rfl (zero_smul ..)

lemma move_z (h : HasDerivAt (fun y => (s y).q) (-a * (s x).k) x) (v) :
    Moves (fun z : ℝ × ℝ => (s z.1).z z.2)
      (x, v) (v, -a*(s x).k) ((s x).z v) (-a*(s x).k) :=
  (((Moves.id _ _).snd).add (move_e h v)).change rfl (add_zero _)

end

/-! ### Flux differentiation -/

namespace Evol

variable {s : ℝ → State} {x a : ℝ}

/-- Derivative of z B² along the phase-flow direction.
Differentiate W once by transport and once as z B. No division by z. -/
private lemma move_weight (h : Evol s x a) (v : ℝ) :
    let r := s x
    Moves (fun z : ℝ × ℝ => (s z.1).W z.2 * (s z.1).B z.2)
      (x, v) (v, -a*r.k) (r.W v * r.B v)
      (a * (2 + r.k - 2*r.l*v*r.z v) * (r.B v)^2) := by
  let G (z : ℝ × ℝ) := (s z.1).B z.2
  have hb := (h.reg.field v).contDiffAt
  have m := Moves.of_diff (f := G) (x := (x, v)) (v := (v, -a*(s x).k))
    (hb.differentiableAt (by simp))
  change Moves _ _ _ ((s x).B v) _ at m
  have t := (h.tr v).eq ((move_z h.dq v).mul m) (Eventually.of_forall fun _ => rfl)
  dsimp only
  refine ((h.tr v).mul m).change rfl ?_
  price +ideal only [t, (s x).W_eq v]

/-- Flux derivative rule for an arbitrary test g.
If G agrees with the indicated expression on support, the x derivative
of flux(g) is avg(G). This is the strip lemma applied with F = g W B / e;
its phase derivative is G B²/e. -/
private lemma flux (h : Evol s x a)
    {g : ℝ × ℝ → ℝ} (hg : ∀ v, Joint 1 (fun _ : Unit => g) () (x, v))
    {R : ℝ} {G : ℝ → ℝ} (hR : (s x).Has R G)
    (test : let r := s x
            ∀ v, r.B v ≠ 0 →
              G v = g (x, v) * a * (2+r.k - 2*r.l*v*r.z v) + r.z v * fderiv ℝ g (x, v) (v, -a*r.k)) :
    HasDerivAt (fun x => (s x).flux (fun v => g (x, v))) R x := by
  let F (z : ℝ × ℝ) :=
    g z * ((s z.1).W z.2 * (s z.1).B z.2) * ((s z.1).e z.2)⁻¹
  have reg := h.reg
  have hF v : Joint 1 (fun _ : Unit => F) () (x, v) := by
    unfold F
    est_core
    exact (e_pos ..).ne'
  have eq y : (s y).flux (fun v => g (y, v)) = ∫ v in (-32:ℝ)..32, v * F (y, v) := by
    unfold State.flux avg
    refine intervalIntegral.integral_congr (fun v _ => ?_)
    simp only [F, State.W]
    price only
  have edge0 v (hv : v ∉ Ioo (-32) 32) : F (x, v) = 0 := by
    have : (s x).B v = 0 := by_contra fun hne =>
      hv (h.physical.small h.bounded hne)
    simp only [F, this, mul_zero, zero_mul]
  have edge : F (x, 32) = F (x, -32) :=
    (edge0 _ (by price)).trans (edge0 _ (by price)).symm
  simp_rw [eq]
  rw [← hR.eq h.physical.cont]
  apply (strip (fun v => (hF v).contDiffAt) edge (-a*(s x).k)).congr_deriv
  refine intervalIntegral.integral_congr (fun v _ => ?_)
  have inv := (move_e h.dq v).inv ((e_pos ..).ne')
  have m := Moves.of_diff (f := g) (v := (v, -a*(s x).k))
    ((hg v).contDiffAt.differentiableAt (by simp))
  refine ((m.mul (h.move_weight v)).mul inv).velocity.trans ?_
  by_cases hv : (s x).B v = 0
  · rw [hv]
    price only
  · rw [test v hv, W]
    price +defeq only

lemma M (h : Evol s x a) :
    HasDerivAt (fun y => (s y).M) (a * (s x).dM) x := by
  let r := s x
  refine h.flux (g := fun _ => 2) (fun _ => joint_const)
    (((r.has_D.mul (4+2*r.k)).sub (r.has_M.mul (2*r.l))).mul a)
    (fun v _ => ?_)
  rw [fderiv_fun_const, Pi.zero_apply, zero_apply]
  price! only

lemma N (h : Evol s x a) :
    HasDerivAt (fun y => (s y).N) (a * (s x).dN) x := by
  let r := s x
  refine h.flux (g := fun t => (s t.1).z t.2 * (s t.1).e t.2) (fun v => ?_)
    (((r.has_c.sub (r.has_D.mul (2*r.q))).sub (r.has_N.mul (2*r.l))).mul a)
    (fun v hv => ?_)
  · have reg := h.reg
    est_core
  rw [((move_z h.dq v).mul (move_e h.dq v)).velocity]
  dsimp only [r]
  price +ideal only [h.physical.data hv]

/-! ### Constraint propagation -/

lemma derr (h : Evol s x a) : HasDerivAt (fun y => (s y).err) 0 x := by
  unfold State.err
  refine (h.dk.sub (((h.dp.const_mul 2).const_sub 1).add h.N)).congr_deriv ?_
  rw [State.dk]
  price only

lemma dcon (h : Evol s x a) :
    HasDerivAt (fun y => (s y).con)
      (-a * 2 * ((s x).D + (s x).l^2) * (s x).err) x := by
  unfold State.con
  refine ((((h.dl.const_mul 2).mul (h.dp.add h.N)).const_sub 1).sub h.M).congr_deriv ?_
  simp only [Pi.add_apply]
  rw [State.err, State.dp, State.dN, State.dM, State.dl,
    h.physical.M_eq, State.p]
  price only

end Evol

lemma transport_zero {f : ℝ → ℝ} {a b : ℝ}
    (ha : f a = 0) (hf : ∀ x ∈ uIcc a b, HasDerivAt f 0 x) : f b = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => 0) hf intervalIntegrable_const
  rw [intervalIntegral.integral_zero, ha, sub_zero] at h
  exact h.symm

/-- Along evolution, err is constant; if it vanishes, con is constant too. -/
lemma propagate {s : ℝ → State} {speed : ℝ → ℝ} {a b : ℝ}
    (ha : (s a).Exact) (hs : ∀ x ∈ uIcc a b, Evol s x (speed x)) :
    (s b).Exact := by
  have E x (hx : x ∈ uIcc a b) : (s x).err = 0 :=
    transport_zero (f := fun x => (s x).err) ha.err
      (fun y hy => (hs y (uIcc_subset_uIcc_left hx hy)).derr)
  refine ⟨(hs b right_mem_uIcc).physical, E b right_mem_uIcc,
    transport_zero (f := fun x => (s x).con) ha.con (fun x hx => ?_)⟩
  have h := (hs x hx).dcon
  rw [E x hx, mul_zero] at h
  exact h

end Dynamics

/-!
## Tools for both Volterra solvers

Global clipped solutions with joint regularity; rules allowing moment
feedback and smooth initial data. Saturation keeps dependence on
arbitrary paths globally Lipschitz.
-/

lemma deriv_transport {f : ℝ → ℝ} (hf : Continuous f) (a b x : ℝ) :
    HasDerivAt (fun y => b * exp (∫ t in a..y, f t))
      (b * exp (∫ t in a..x, f t) * f x) x := by
  rw [mul_assoc]
  exact (hf.integral_hasStrictDerivAt a x).hasDerivAt.exp.const_mul b

section

open Volterra

variable {T V : Type} [TopologicalSpace T]
variable [MetricSpace V]

namespace Volterra.Good

variable {f : C(ℝ, V) → T → ℝ}

@[est] lemma sqr (hf : Good f) :
    Good (fun v t => sqr (f v t)) :=
  hf.smooth smooth_sqr

@[est] lemma recip (hf : Good f) :
    Good (fun v t => recip (f v t)) :=
  hf.smooth smooth_recip

@[est] lemma inv_sqr (hf : Good f) :
    Good (fun v t => (Radial.sqr (f v t))⁻¹) :=
  hf.smooth (smooth_sqr.inv (fun _ => (sqr_pos _).ne'))

@[est] lemma transition (hf : Good f) :
    Good (fun v t => smoothTransition (f v t)) :=
  hf.smooth smoothTransition.contDiff

end Volterra.Good

/-! ### Moment feedback -/

/-- A state-valued functional, bounded Lipschitz in path argument
(localized to compact sets of the other inputs as in `Volterra.Good`).
Then so are dk and dl, which involve moments of B. -/
structure Op (s : C(ℝ, V) → T → State) : Prop where
  q : Good (fun v t => (s v t).q)
  l : Good (fun v t => (s v t).l)
  k : Good (fun v t => (s v t).k)
  B : Good (fun v (t : T × ℝ) => (s v t.1).B t.2)

theorem Op.feedback {s : C(ℝ, V) → T → State} (h : Op s) :
    Good (fun v t => (s v t).dk) ∧ Good (fun v t => (s v t).dl) := by
  obtain ⟨hq, hl, hk, hb⟩ := h
  have hq' := hq.pre (continuous_fst (Y := ℝ))
  constructor
  all_goals
    dsimp only [State.dk, State.dp, State.dN, State.N, State.flux,
      State.c, State.dl, State.D, State.avg, State.z, State.e, State.μ]
    simp only [div_eq_mul_inv]
    est_core
  all_goals fun_prop

end

/-!
## Primary turn solver

Around the turning of null geodesics (v=0) as in [V] C5.1. Here we solve
in q=x, starting flat at x=−1.5; we specify the gas at turns (squared energies
slightly below 3). We aim to reach x=−h by constructing globally smooth (in x)
solutions of a clipped system. On the range where the clips are inactive
we prove they solve the exact system. That this holds all the way to x=−h
for certain parameters is part of the shooting argument.
-/

/-! ### Band function and small scales -/

def band (u : ℝ) := smoothTransition (2-u^2)

lemma band_nonneg (u : ℝ) : 0 ≤ band u := smoothTransition.nonneg _

lemma band_support {u : ℝ} (h : band u ≠ 0) : u ∈ Ioo (-2) 2 := by
  have e : 0 < 2-u^2 :=
    lt_of_not_ge fun w => h (smoothTransition.zero_of_nonpos w)
  price only [e]

lemma band_one {u : ℝ} (h : u ∈ Icc (-1) 1) : band u = 1 :=
  smoothTransition.one_of_one_le (by price only [h])

@[fun_prop] lemma continuous_band : Continuous band :=
  smoothTransition.continuous.comp (by fun_prop)

/-- Small target rate for shooting. -/
abbrev Target : Type := Ioo (0:ℝ) 0.0000001

namespace Target

variable (t : Target)

def κ := t.val

-- Scale for horizon parameterization.

def ν := t.κ * 0.00001

-- Tiny threshold for |q|; also width scale of turn band.

def h := t.ν ^ 4

@[fun_prop] lemma continuous_κ : Continuous κ := continuous_subtype_val
@[fun_prop] lemma continuous_ν : Continuous ν := continuous_κ.mul continuous_const
@[fun_prop] lemma continuous_h : Continuous h := continuous_ν.pow _

lemma bounds :
    t.κ ∈ Ioo 0 0.0000001 ∧
    t.ν = t.κ * 0.00001 ∧
    0 < t.h ∧ t.h < t.ν := by
  refine ⟨t.2, rfl, ?_⟩
  have : 0 < t.ν ∧ t.ν < 1 := by unfold ν κ; price only [t.property]
  unfold h
  price only [this]

lemma κ_pos : 0 < t.κ := t.property.1
lemma ν_pos : 0 < t.ν := by price only [t.bounds]
lemma h_pos : 0 < t.h := by price only [t.bounds]

def factor := 6/t.h

@[fun_prop] lemma continuous_factor : Continuous factor :=
  continuous_const.div continuous_h fun t => t.h_pos.ne'

lemma factor_pos : 0 < t.factor := div_pos (by norm_num) t.h_pos
lemma factor_h : t.factor*t.h = 6 := div_mul_cancel₀ _ t.h_pos.ne'

/-- Bump centered at squared energy `3−h/2`. -/
def ψ (m : ℝ) := band ((m-3)*t.factor + 3)

lemma ψ_support {m} (h : t.ψ m ≠ 0) : m ∈ Ioo (3-t.h) 3 := by
  price only [band_support h, t.factor_pos, t.factor_h]

/-- Reciprocal exact above h/6. -/
def inverse (z : ℝ) := t.factor * recip (z*t.factor)

lemma inverse_pos (z) : 0 < t.inverse z := mul_pos t.factor_pos (recip_pos _)

lemma inverse_exact {z} (hz : t.h/6 ≤ z) : z * t.inverse z = 1 := by
  have hz' : 1 ≤ z*t.factor := by price only [hz, t.factor_h, t.factor_pos]
  rw [inverse, recip_eq hz', ← mul_assoc]
  exact mul_inv_cancel₀ (by price only [hz'])

end Target

namespace Turn

open Volterra

/-! ### The equation -/

/-- Target, and a shooting parameter controlling the amplitude of the turn data. -/
abbrev Param := Target × unitInterval
def amp (p : Param) := p.2.val * p.1.factor

@[fun_prop] lemma continuous_amp : Continuous amp :=
  (continuous_subtype_val.comp continuous_snd).mul (Target.continuous_factor.comp continuous_fst)

lemma amp_nonneg (p) : 0 ≤ amp p :=
  mul_nonneg p.2.property.1 p.1.factor_pos.le

/-- Unknown path of the clipped equation. Its components saturate
to the scalar fields l and k. -/
abbrev Curve := C(ℝ, ℝ × ℝ)

def L (w : Curve) (x : ℝ) := sat 8 (w x).1
def K (w : Curve) (x : ℝ) := sat 8 (w x).2

/-- Transport coefficient for W along a characteristic with fixed μ=m:
dW/dv = (1/z − l v) W/(−k). Here divisions are regularized. -/
def integrand (w : Curve) (p : Param) (m v : ℝ) :=
  let x := (v^2 - m)/2
  p.1.inverse (-(K w x)) * (p.1.inverse (v + sqr m) - L w x * v)

/-- W in squared energy and signed speed (transported from the turns). -/
def basis (w : Curve) (p : Param) (m v : ℝ) :=
  amp p * p.1.ψ m * exp (∫ t in (0:ℝ)..v, integrand w p m t)

/-- Form state at x: compute B via this W and regularized division by z. -/
def core (w : Curve) (p : Param) (x : ℝ) : State where
  q := x
  k := K w x
  l := L w x
  B v :=
    let m := v^2 - 2*x
    basis w p m v * p.1.inverse (v + sqr m)

/-- Clipped system. As q=x, the radial speed should be 1/(−k). -/
def rhs (w : Curve) (z : Param × ℝ) :=
  let s := core w z.1 z.2
  (z.1.1.inverse (-s.k) * s.dl, z.1.1.inverse (-s.k) * s.dk)

/-! ### Volterra checks -/

section
variable {T : Type} [TopologicalSpace T] {x : T → ℝ}

lemma good_L (hx : Continuous x) :
    Good (fun w t => L w (x t)) :=
  Good.eval_sat continuous_const LipschitzWith.prod_fst hx

lemma good_K (hx : Continuous x) :
    Good (fun w t => K w (x t)) :=
  Good.eval_sat continuous_const LipschitzWith.prod_snd hx

end

attribute [local est] good_L good_K

lemma good_rhs : Good rhs := by
  have h : Op (fun w (z : Param × ℝ) => core w z.1 z.2) := by
    unfold core
    constructor
    · exact Good.param continuous_snd
    · exact good_L continuous_snd
    · exact good_K continuous_snd
    dsimp only [basis, Target.ψ, integrand, Target.inverse]
    est_core
    all_goals fun_prop
  obtain ⟨hk, hl⟩ := h.feedback
  have hK := h.k
  unfold rhs
  dsimp only [Target.inverse]
  est_core
  all_goals fun_prop

def start : ℝ := -1.5

/-- Only earlier positions are needed to evaluate the gas fields:
the defining integral samples the path back to x=−m/2, and m < 3
on the band. -/
lemma rhs_past : Causal start rhs := by
  intro p x w w' he
  suffices eq : core w p x = core w' p x by
    simp only [rhs, eq]
  unfold core K L
  rw [he right_mem_uIcc]
  congr 1
  funext v
  simp only [basis]
  by_cases h : p.1.ψ (v^2 - 2*x) = 0
  · simp only [h, mul_zero, zero_mul]
  congr 3
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  have ht' : t ∈ Icc (min 0 v) (max 0 v) := ht
  have mem : (t^2 - (v^2 - 2*x))/2 ∈ Icc start x := by
    unfold start
    price only [p.1.ψ_support h, ht']
  simp only [integrand, K, L, he (Icc_subset_uIcc mem)]

section

variable {w : Param → Curve} {n : ℕ∞}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m v : Param → E → ℝ} {p : Param} {x : E}

@[local est] lemma reg_integrand (hw : ∀ p x, Joint n (fun p y => w p y) p x)
    (hm : Joint n m p x) (hv : Joint n v p x) :
    Joint n (fun p y => integrand (w p) p (m p y) (v p y)) p x := by
  dsimp only [integrand, K, L, Target.inverse]
  est_core
  all_goals first | fun_prop | norm_num

@[local est] lemma reg_basis (hw : ∀ p x, Joint n (fun p y => w p y) p x)
    (hm : Joint n m p x) (hv : Joint n v p x) :
    Joint n (fun p y => basis (w p) p (m p y) (v p y)) p x := by
  unfold basis Target.ψ band
  est_core
  all_goals fun_prop

lemma reg_core (hw : ∀ p x, Joint n (fun p y => w p y) p x) (p x) :
    Reg n (fun p y => core (w p) p y) p x := by
  constructor
  all_goals dsimp only [core, K, L, Target.inverse]
  all_goals est_core
  all_goals fun_prop

lemma reg_rhs (hw : ∀ p x, Joint n (fun p y => w p y) p x) (p x) :
    Joint n (fun p y => rhs (w p) (p, y)) p x := by
  have := reg_core hw p x
  dsimp only [rhs, Target.inverse]
  est_core
  all_goals fun_prop

end

theorem solve :
    ∃ w : Param → Curve,
      (∀ p, w p start = (1/3, -2)) ∧
      (∀ p x, HasDerivAt (w p) (rhs (w p) (p, x)) x) ∧
      (∀ p x, Joint ⊤ (fun p y => w p y) p x) := by
  let : LocallyCompactSpace Target := isOpen_Ioo.locallyCompactSpace
  exact smooth_solve _ good_rhs rhs_past (fun _ _ => reg_rhs) continuous_const

/-! ### The clipped solution -/

def path : Param → Curve := solve.choose

/-- Turn solution. Between here and `evol` we check its evolution. -/
def st (p : Param) (x : ℝ) : State := core (path p) p x

def speed (p : Param) (x : ℝ) := p.1.inverse (-(st p x).k)

lemma path_reg : ∀ p x, Joint ⊤ (fun p y => path p y) p x :=
  solve.choose_spec.2.2

@[est] lemma reg (p x) : Reg ⊤ st p x := reg_core path_reg p x

@[est] lemma speed_reg (p x) : Joint ⊤ speed p x := by
  unfold speed Target.inverse
  est_core
  all_goals fun_prop

lemma q_eq (p x) : (st p x).q = x := rfl

lemma B_eq (p x v) :
    (st p x).B v = basis (path p) p ((st p x).μ v) v * p.1.inverse ((st p x).z v) := rfl

variable {p : Param} {x : ℝ}

lemma cont_integrand (p m) : Continuous (integrand (path p) p m) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (reg_integrand path_reg joint_const joint_id).contDiffAt.continuousAt

lemma support {v} (hv : (st p x).B v ≠ 0) :
    (st p x).μ v ∈ Ioo (3-p.1.h) 3 := by
  refine p.1.ψ_support (fun h => hv ?_)
  rw [B_eq, basis, h, mul_zero, zero_mul, zero_mul]

lemma invZ_exact (hx : x < -p.1.h/2)
    (v : ℝ) (hv : (st p x).μ v ∈ Icc 2 3) :
    (st p x).z v * p.1.inverse ((st p x).z v) = 1 := by
  let s := st p x
  have hm : 1 ≤ s.μ v ∧ s.μ v ≤ 3 := by price! only [hv]
  have q : s.q < -p.1.h/2 := hx
  have w : s.e v - v ∈ Ioo 0 6 := by
    price only [hm, s.e_sq hm.1, s.e_pos v, s.μ_eq v, q, p.1.h_pos]
  have z : s.z v * (s.e v - v) = -2*s.q := by price only [s.z_prod hm.1]
  apply p.1.inverse_exact
  change _ ≤ s.z v
  price only [z, w, q, p.1.h_pos]

lemma W_eq (hx : x < -p.1.h/2) (v) :
    (st p x).W v = basis (path p) p ((st p x).μ v) v := by
  rw [State.W, B_eq, mul_left_comm]
  by_cases h : p.1.ψ ((st p x).μ v) = 0
  · rw [basis, h, mul_zero, zero_mul, zero_mul]
  rw [invZ_exact hx v (by price only [p.1.ψ_support h, p.1.bounds]), mul_one]

lemma physical (hx : x < -p.1.h/2) : (st p x).Physical := by
  refine ⟨(reg p x).contB, fun v hv => ?_, fun v hv => ?_⟩
  · price only [support hv, p.1.bounds]
  rw [W_eq hx]
  refine lt_of_le_of_ne ?_ fun e => hv ?_
  · exact mul_nonneg (mul_nonneg (amp_nonneg p) (band_nonneg ..)) (exp_pos _).le
  · rw [B_eq, ← e, zero_mul]

lemma speed_pos (p x) : 0 < speed p x :=
  p.1.inverse_pos _

lemma speed_exact (hk : (st p x).k ≤ -p.1.κ/2) :
    -speed p x * (st p x).k = 1 := by
  have ez := p.1.inverse_exact (z := -(st p x).k) (by price only [hk, p.1.bounds])
  unfold speed
  price only [ez]

/-! ### Exact evolution -/

/-- Transport: combine μ conservation and the v ODE for W. -/
lemma tr (hx : x < -p.1.h/2) (hk : (st p x).k ≤ -p.1.κ/2) :
    Transport (st p) x (speed p x) := by
  intro v
  let m := (st p x).μ v
  have dq : HasDerivAt (fun y => (st p y).q) (-speed p x * (st p x).k) x := by
    rw [speed_exact hk]
    exact hasDerivAt_id' x
  have rb : Joint ⊤ (fun p (z : ℝ × ℝ) => basis (path p) p z.1 z.2) p (m, v) :=
    reg_basis path_reg joint_id.fst joint_id.snd
  have d : HasDerivAt (basis (path p) p m)
      (basis (path p) p m v * integrand (path p) p m v) v :=
    deriv_transport (cont_integrand p m) 0 _ v
  have hb := ((move_μ dq v).pair (Moves.id _ _).snd).trans
    (move_snd (rb.contDiffAt.differentiableAt (by simp)) d _)
  refine (hb.change (W_eq hx v).symm ?_).congr ?_
  · rw [speed_exact hk, W_eq hx, B_eq]
    have eq : integrand (path p) p m v =
        speed p x * (p.1.inverse ((st p x).z v) - (st p x).l * v) := by
      have : (v^2 - m)/2 = x := by unfold m; rw [State.μ, q_eq]; price only
      simp only [integrand, this]
      rfl
    rw [eq]
    dsimp only [m]
    price only
  · filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hx)] with z hz
    exact W_eq hz z.2

/-- In the active range, no clips: exact evolution holds. -/
lemma evol (hx : x < -p.1.h/2)
    (hk : (st p x).k ≤ -p.1.κ/2)
    (kk : |(st p x).k| < 8)
    (ll : |(st p x).l| < 8) :
    Evol (st p) x (speed p x) := by
  have d : HasDerivAt (path p) (rhs (path p) (p, x)) x :=
    solve.choose_spec.2.1 p x
  refine ⟨?_, ?_, ?_, tr hx hk, physical hx,
    by price only [hx, q_eq p x, p.1.h_pos],
    ((reg p x).lower le_top).param continuous_const⟩
  · rw [speed_exact hk]
    exact hasDerivAt_id' x
  · exact sat_deriv ll continuousAt_const d.fst
  · exact sat_deriv kk continuousAt_const d.snd

lemma pre (p) (hx : x ≤ start) (v) : (st p x).B v = 0 := by
  by_contra h
  have t := support h
  rw [State.μ, q_eq] at t
  unfold start at hx
  price only [hx, t]

lemma st_start (p) : st p start = flat (-3) := by
  have init : path p start = (1/3, -2) := solve.choose_spec.1 p
  apply State.ext
  · rw [q_eq, Flat.q, start]; norm_num
  · simp only [st, core, L, init, Flat.l]
    rw [sat_eq (by norm_num)]
    norm_num
  · simp only [st, core, K, init, Flat.k]
    rw [sat_eq (by norm_num)]
    norm_num
  · exact funext (pre p le_rfl)

lemma empty (ha : amp p = 0) (x v) : (st p x).B v = 0 := by
  rw [B_eq, basis, ha, zero_mul, zero_mul, zero_mul]

/-! ### Large amplitude

Test at x = −(3 − 0.04²)/2. The square-energy band is sampled
on a speed interval near v=0.04, where W has yet to decrease from
its turn datum (integrand is nonnegative up to v=0.04).
This gives a lower bound for c there.
-/

lemma basis_lower (p : Param) {m v} (hv : v ∈ Icc 0 0.04) (hm : p.1.ψ m = 1) :
    amp p ≤ basis (path p) p m v := by
  rw [basis, hm, mul_one]
  apply le_mul_of_one_le_right (amp_nonneg p)
  refine one_le_exp (intervalIntegral.integral_nonneg hv.1 fun t ht => ?_)
  let x := (t^2-m)/2
  have hl : L (path p) x ≤ 9 :=
    ((le_abs_self _).trans (sat_le _ _)).trans (by norm_num)
  have ha : m ∈ Icc 2 3 := by
    price only [p.1.bounds, p.1.ψ_support (show p.1.ψ m ≠ 0 by rw [hm]; norm_num)]
  have hz : t + sqr m ∈ Icc 1 2 := by
    price only [ht, hv, ha, sqr_pos m, sqr_sq (x := m) (by price only [ha])]
  have inv := p.1.inverse_exact (z := t + sqr m) (by price only [hz, p.1.bounds])
  have il : 0.5 ≤ p.1.inverse (t + sqr m) := by price only [hz, inv]
  apply mul_nonneg (p.1.inverse_pos _).le
  price! only [il, ht, hv, hl]

lemma c_large (ha : p.2 = 1) : 10000 < (st p (-1.4992)).c := by
  have hh : p.1.h ∈ Ioo 0 0.0001 := by price only [p.1.bounds]
  have hx : -1.4992 < -p.1.h/2 := by price only [hh]
  have high := (physical hx).c_lower (a := 0.04 - 6*p.1.h) (b := 0.04 - 5*p.1.h)
    (by price only [hh]) (by price only [hh]) (by price only [hh]) (amp_nonneg p)
    (fun v hv => by
      rw [W_eq hx]
      apply basis_lower p (by price only [hh, hv])
      let m := (st p (-1.4992)).μ v
      have hm : m ∈ Icc (3-0.5*p.1.h) (3-0.35*p.1.h) := by
        unfold m
        rw [State.μ, q_eq]
        price only [hh, hv]
      apply band_one
      price! only [hm, p.1.factor_h, p.1.factor_pos])
  rw [amp, ha, show (1 : unitInterval).val = 1 from rfl, one_mul] at high
  price only [high, p.1.factor_h, hh]

end Turn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial
