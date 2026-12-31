module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Seed
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Dynamics
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Recur
import Mathlib.Algebra.Order.Monoid.Prod
import OAI.Analysis.AsymptoticField.Chain
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Plane
import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Radial
import OAI.Analysis.AsymptoticField.Glue


open OAI.Analysis.AsymptoticField AnalyticDisc
open SmoothRepresentative
open StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Long.Turns
open Analysis.AsymptoticField Set Filter
open Transit (stage₀ tick prev still)
open Function (uncurry invFun)
open scoped FastCol Topology
variable [Scale]

def κ : 𝓡 := 1.000001

lemma limited_κ : Limited κ := by norm_num [κ]; ptrop

lemma amp : Disk.Fat (advance κ) := Disk.fat_exp (duration_limited.mul limited_κ)

/-- A cooperative step and its iterates on the logarithmic stages. -/
structure Motion (F : Plane → Plane) (G : 𝓡 → Plane → Plane) : Prop
    extends Ride F weight κ where
  run {j} : j ∈ stages → DSpan.Run 0 j (fun _ => F) G

/-! ## Telescope on the stages -/

variable {i j : 𝓡}

lemma time (hi : i ∈ stages) : i ≼ₐ clogN := hi.1.1

lemma span_zero (hj : j ∈ stages) : DSpan 0 j :=
  ⟨stage₀.2, hj.2, hj.1.2, by simpa using VScale.le.norm (v := .arch) (time hj)⟩

variable {u : 𝓡 → 𝓡}

lemma increase (nu : NearlyInternalOn u stages) (hi : i ∈ stages) (hj : j ∈ stages) (hij : i ≤ j)
    (hu : ∀ t ∈ stages, t < j → u t ≤ u (t + 1)) : u i ≤ u j := by
  have sub := (irange_mono hi.1.2 le_rfl).trans (prev hj)
  exact irange_increase hi.2 hj.2 hij (nu.mono sub) (fun t h => hu t (sub (irange_here h))
    ((lt_add_one t).trans_le (irange_succ h).2.2))

/-- Iterate a per-step exponential allowance. Used both for an upper bound
on expansion and (starting at zero) to establish an invariant cone. -/
lemma growth {k : 𝓡} (hk : Limited k)
    (nu : NearlyInternalOn u stages)
    (hi : i ∈ stages) (hj : j ∈ stages) (hij : i ≤ j)
    (hu : ∀ t ∈ stages, t < j → u (t + 1) ≤ u t * advance k) :
    u j ≤ u i * advance (k * (j - i)) := by
  have b t (ht : t ∈ stages) : k * t ≼ₐ clogN := by ptrop [hk, time ht]
  have p t ht := advance_pos (b t ht)
  have d := ni_advance ((NearlyInternalOn.const k).mul NearlyInternalOn.id) b
  have pos := advance_pos (show k ≼ₐ clogN by ptrop [hk])
  have key t (ht : t ∈ stages) (lt : t < j) :
      u (t + 1) / advance (k * (t + 1)) ≤ u t / advance (k * t) := by
    refine (div_le_div_of_nonneg_right (hu t ht lt) (p _ (tick ht)).le).trans_eq ?_
    rw [mul_add, mul_one, advance_add (b _ ht) (by ptrop [hk]),
      mul_div_mul_right _ _ pos.ne']
  have m := increase (nu.div d (fun t h => (p _ h).ne')).neg
    hi hj hij (fun t ht lt => neg_le_neg (key t ht lt))
  rw [mul_sub, advance_sub (b j hj) (b i hi), div_eq_mul_inv,
    mul_comm (advance (k * j)), ← mul_assoc, ← div_eq_mul_inv, ← div_le_iff₀ (p _ hj)]
  exact neg_le_neg_iff.mp m

-- The next two barrier tricks both test with infinitesimal multiples.
-- If Q started under control but finally outweighed increasing P,
-- penalize P by the infinitesimal multiple of Q making the final balance zero.
private lemma paid {P Q : 𝓡 → 𝓡} (np : NearlyInternalOn P stages) (nq : NearlyInternalOn Q stages)
    (pos : 0 < P 0) (init : Q 0 ≼ₐ P 0)
    (step : ∀ i ∈ stages, P i ≤ P (i + 1) ∧ Q (i + 1) - Q i ≼ₐ P (i + 1) - P i)
    (hj : j ∈ stages) :
    Q j ≼ₐ P j := by
  by_contra h
  change P j ≺ₐ Q j at h
  let δ := P j / Q j
  have m : δ ≺ₐ 1 := by unfold δ; ctrop [h]
  have n := np.sub ((NearlyInternalOn.const δ).mul nq)
  have mono : P 0 - δ * Q 0 ≤ P j - δ * Q j := by
    refine increase n stage₀ hj hj.1.2 (fun i hi _ => ?_)
    obtain ⟨a, b⟩ := step i hi
    rw [← sub_nonneg, sub_sub_sub_comm, ← mul_sub, sub_nonneg]
    ctrop [m, b, sub_nonneg.mpr a]
  rw [div_mul_cancel₀ _ (show Q j ≠ 0 by ctrop [h]), sub_self] at mono
  exact (show δ * Q 0 < P 0 by ctrop [m, pos, init]).not_ge (sub_nonpos.mp mono)

/-- Test a target estimate by one-sided comparisons at all
infinitesimal (here: polylog-infinitesimal) multiples. -/
lemma dual {q R a b : 𝓡} (pos : 0 < b) (cost : b ≼ₚ R)
    (h : ∀ δ : 𝓡, δ * q ≺ₚ 1 → δ * a ≤ b) :
    a ≼ₚ q * R := by
  by_contra e
  change q * R ≺ₚ a at e
  have t := h ((b + b) / a) (by ctrop [cost, e])
  rw [div_mul_cancel₀ _ (show a ≠ 0 by ctrop [e])] at t
  exact (lt_add_of_pos_right b pos).not_ge t

variable {F : Plane → Plane} {G : 𝓡 → Plane → Plane}

/-! ## Constructing the iterates -/

lemma fixed_zero (f : Ride F weight κ) : F 0 = 0 :=
  (f.center center_zero).trans (map_zero _)

private lemma prefix_run (f : Ride F weight κ) (hj : j ∈ stages) :
    ∃ G, DSpan.Run 0 j (fun _ => F) G := by
  -- Exponential budget, large enough for the bi-Lipschitz constant at each step.
  let L := 16 * advance κ
  have hL : Limited L := by unfold L; ptrop [amp.limited]
  have bound : L ≤ cexp L :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_cexp hL.exp_ok)
  have ok i (hi : i ∈ irange 0 j) : ExpOK (i * L) :=
    exp_ok_of_arch (by ptrop [time (prev hj hi), hL])
  refine (span_zero hj).evolve (f.reg.ni.after NearlyInternalOn.id.snd)
    ((NearlyInternalOn.id.mul (.const L)).cexp ok) (fun i hi => cexp_pos (ok i hi)
      (exp_ok_of_arch (by ptrop [time (prev hj hi), hL]))) zero_lt_one ?_
  intro i hi
  refine ⟨fixed_zero f, f.reg, fun x => ?_, cexp L, ?_, fun x y => ?_, fun x y => ?_⟩
  · simpa only [norm_one] using VJetOffset.sharp (f.poly x)
  · rw [add_mul, one_mul, cexp_add (ok i (irange_here hi)) hL.exp_ok]
  · have h : 4 * advance κ ≤ L :=
      mul_le_mul_of_nonneg_right (by norm_num) amp.pos.le
    exact (regular_lip f.reg f.deriv_bound x y).trans
      (mul_le_mul_of_nonneg_right (h.trans bound) (cmag_nonneg _))
  · obtain ⟨H, r, left, right⟩ := f.inverse
    have h := regular_lip r (f.deriv_inv_bound r right) (F x) (F y)
    rw [left, left] at h
    exact h.trans (mul_le_mul_of_nonneg_right bound (cmag_nonneg _))

lemma motion (f : Ride F weight κ) : ∃ G, Motion F G := by
  -- Choose the iterate at each stage by running up to there.
  -- Consistency follows by uniqueness on common prefixes.
  choose! g run using fun j hj => prefix_run f (j := j) hj
  refine ⟨fun i => g i i, f, fun {j} hj => (run j hj).congr (span_zero hj) ?_⟩
  intro i hi
  funext x
  have stage := prev hj hi
  have s := span_zero stage
  simpa only [(run j hj).start] using
    (run i stage).follow s (((run j hj).path x).mono (irange_mono le_rfl hi.2.2))
      (fun _ h => (run j hj).step
        (irange_mono le_rfl (sub_le_sub_right hi.2.2 1) h) x)
      s.right

/-- Patch near-internality from prefixes to the whole set of stages
via a countable cofinal family. -/
private lemma ni_of_prefix {f : 𝓡 × Plane → Plane}
    (n : ∀ j ∈ stages, NearlyInternalOn f (irange 0 j ×ˢ univ)) :
    NearlyInternalOn f (stages ×ˢ univ) := by
  let t (k : ℕ) := 2 ^ k * clogN + 1
  refine niOn_of_pull_cover NearlyInternalOn.id.fst (fun k => OpenRep.Iio (t k)) ?_ ?_
  · intro p hp
    obtain ⟨k, h⟩ := time hp.1
    rw [abs_of_nonneg hp.1.1.2, abs_of_pos clogN_pos] at h
    exact ⟨k, h.trans_lt (lt_add_one _)⟩
  · intro k
    have h : t k ∈ run := by
      have hk : Limited ((2 : 𝓡)^k) := Limited.pow (by ptrop) k
      exact ⟨by change _ ≼ₐ clogN; unfold t; ptrop [hk],
        add_nonneg (mul_nonneg (by positivity) clogN_pos.le) zero_le_one⟩
    refine (n _ (Transit.stage_floor h)).mono (fun p hp => ?_)
    exact ⟨⟨hp.1.1.2, hp.1.1.1.2, (le_cfloor hp.1.1.2).mpr (le_of_lt hp.2)⟩, trivial⟩

namespace Motion

variable (g : Motion F G)
include g

lemma zero : G 0 = id := funext (g.run stage₀).start

lemma forward_step (hi : i ∈ stages) : G (i + 1) = F ∘ G i :=
  funext ((g.run (tick hi)).step ⟨hi.2, hi.1.2, by simp⟩)

lemma bij (hi : i ∈ stages) : Function.Bijective (G i) :=
  (g.run hi).bij (span_zero hi).right

lemma slice (hi : i ∈ stages) : Regular (G i) :=
  (g.run hi).reg.comp ((RegularOn.const i).prod .id)
    (fun _ _ => ⟨(span_zero hi).right, trivial⟩)

lemma inv_regular (hi : i ∈ stages) : Regular (invFun (G i)) :=
  (g.run hi).inv.comp ((RegularOn.const i).prod .id)
    (fun _ _ => ⟨(span_zero hi).right, trivial⟩)

lemma diff (hi : i ∈ stages) (x) : DifferentiableAt 𝓡 (G i) x :=
  ((g.slice hi).regAt univ_mem).diff

lemma diff_F (x) : DifferentiableAt 𝓡 F x := (g.reg.regAt univ_mem).diff

lemma ni_cds (ds) :
    NearlyInternalOn (fun p : 𝓡 × Plane => cds univ ds (G p.1) p.2) (stages ×ˢ univ) :=
  ni_of_prefix fun _ hi => ((g.run hi).reg.sliceCds_right_prod isOpen_univ ds).ni

lemma ni : NearlyInternalOn (uncurry G) (stages ×ˢ univ) := g.ni_cds []

lemma ni_d (v) :
    NearlyInternalOn (fun p : 𝓡 × Plane => fderiv 𝓡 (G p.1) p.2 v) (stages ×ˢ univ) := by
  simpa only [cds, dirDerivWithin_univ] using g.ni_cds [v]

lemma track (x) : NearlyInternalOn (fun i => G i x) stages :=
  g.ni.comp (NearlyInternalOn.id.prod (.const x)) (fun _ hi => ⟨hi, trivial⟩)

lemma track_d (x v) : NearlyInternalOn (fun i => fderiv 𝓡 (G i) x v) stages :=
  (g.ni_d v).comp (NearlyInternalOn.id.prod (.const x)) (fun _ hi => ⟨hi, trivial⟩)

lemma track_eq {p : 𝓡 → Plane} {x} (np : NearlyInternalOn p stages)
    (init : p 0 = x) (step : ∀ i ∈ stages, p (i + 1) = F (p i))
    (hj : j ∈ stages) : G j x = p j := by
  subst x
  have s := span_zero hj
  exact (g.run hj).follow s (np.mono (prev hj))
    (fun i hi => step i (prev hj (irange_here hi))) s.right

lemma backward_step (hi : i ∈ stages) : G (i + 1) = G i ∘ F := by
  rw [g.forward_step hi]
  funext x
  exact (g.track_eq (g.reg.ni.after (g.track x)) (by rw [g.zero]; rfl)
    (fun i h => by rw [g.forward_step h]; rfl) hi).symm

lemma odd_G (hi : i ∈ stages) (x) : G i (-x) = -G i x := by
  refine g.track_eq (g.track x).neg (by simp [g.zero]) (fun i h => ?_) hi
  rw [g.forward_step h, g.odd]
  rfl

lemma deck_G (hi : i ∈ stages) (x) {d} (hd : Deck d) :
    G i (x + d) = G i x + cat i d := by
  have n := ni_cat NearlyInternalOn.id (fun _ => time) (.const d)
  refine g.track_eq ((g.track x).add n) (by simp [g.zero]) (fun i h => ?_) hi
  rw [g.forward_step h, g.deck _ (cat_deck (time h) h.2 hd),
    add_comm i 1, cat_add _ clock_one (time h)]
  rfl

lemma area_G (hi : i ∈ stages) (x) : jac (G i) x = 1 := by
  have a := g.track_d x (1, 0)
  have b := g.track_d x (0, 1)
  have n : NearlyInternalOn (fun i => jac (G i) x) stages :=
    (a.fst.mul b.snd).sub (a.snd.mul b.fst)
  refine (still n (fun i h => ?_) hi).trans (by rw [g.zero]; exact jac_id x)
  rw [g.forward_step h, Function.comp_def, jac_comp (g.diff_F _) (g.diff h _), g.area, one_mul]

-- The avoidance weight stays at worst logarithmic.
lemma safe {x} (hx : Safe x) (hj : j ∈ stages) : Safe (G j x) := by
  have n : NearlyInternalOn (fun i => weight (G i x)) stages := weight_regular.ni.after (g.track x)
  unfold Safe at *
  suffices weight (G j x) ≼ₐ clogN + j from by ptrop [this, time hj]
  refine paid ((NearlyInternalOn.const clogN).add .id) n (by simpa using clogN_pos)
    (by simpa [g.zero]) (fun i hi => ?_) hj
  rw [← add_assoc, add_sub_cancel_left, g.forward_step hi, Function.comp_apply]
  exact ⟨(lt_add_one _).le, by ptrop [g.change (G i x)]⟩

end Motion

/-! ## Expansion -/

/-- Transport an initial slope by the derivative.
Its first component is our measure of expansion. -/
def push (G : 𝓡 → Plane → Plane) (x : Plane) (s i : 𝓡) :=
  fderiv 𝓡 (G i) x (1, s)

private def xy (z : Plane) := z.1 * z.2

-- Payment identities. If z = A v for a positive determinant-one matrix with
-- columns (a,c), (b,d), then
--   d * Δ(xy) = c * v.x² + b * z.y²,
--   a * Δ(xy) = b * v.y² + c * z.x².
private lemma payments {a b c d : 𝓡} (h : a * d - c * b = 1)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (x y : 𝓡) :
    let D := (x * a + y * b) * (x * c + y * d) - x * y
    0 ≤ D ∧ c * x^2 ≤ d * D ∧ b * y^2 ≤ a * D := by
  have hx : c * x^2 ≤ d * ((x * a + y * b) * (x * c + y * d) - x * y) := by
    linear_combination b * sq_nonneg (x * c + y * d) - x * (x * c + y * d) * h
  refine ⟨nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ c * x^2).trans hx) hd, hx, ?_⟩
  linear_combination c * sq_nonneg (x * a + y * b) - y * (x * a + y * b) * h

variable {A : Plane →L[𝓡] Plane} {r : 𝓡}

-- Thanks to the Sunlit bounds (mixing in proportion to deviation
-- from identity), even changes in squared length are charged to xy.
private lemma pay (h : Sunlit A r κ) (det : wedge (A (1, 0)) (A (0, 1)) = 1) (v) :
    xy v ≤ xy (A v) ∧ rsq (A v) - rsq v ≼ₐ xy (A v) - xy v := by
  have L := h.bright _ (.inl rfl)
  have R := h.bright _ (.inr rfl)
  let D := xy (A v) - xy v
  obtain ⟨p, a, b⟩ :
      0 ≤ D ∧
      (A (1, 0)).2 * v.1^2 ≤ (A (0, 1)).2 * D ∧
      (A (0, 1)).1 * v.2^2 ≤ (A (1, 0)).1 * D := by
    unfold D
    rw [plane_apply A v]
    exact payments det R.x_pos L.y_pos R.y_pos v.1 v.2
  have bound u : cmag (A u) ≼ₐ cmag u := by ptrop [amp.limited, h.upper u]
  have m : r⁻¹ * rsq v ≼ₐ D := by
    unfold rsq
    ptrop [a, b, L.y_lower, R.x_lower, L.y_pos, R.x_pos, bound (1, 0), bound (0, 1)]
  refine ⟨sub_nonneg.mp p, ?_⟩
  change _ ≼ₐ D
  rw [← sq_rad, ← sq_rad, sq_sub_sq]
  ptrop [m, abs_rad_sub_rad_le (A v) v, h.shift v, bound v]

private lemma mono (h : Sunlit A r κ) : Monotone A := by
  have left := h.bright _ (.inl rfl)
  have right := h.bright _ (.inr rfl)
  intro a b e
  rw [plane_apply A a, plane_apply A b]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right e.1 left.x_pos.le)
      (mul_le_mul_of_nonneg_right e.2 right.x_pos.le),
    add_le_add (mul_le_mul_of_nonneg_right e.1 left.y_pos.le)
      (mul_le_mul_of_nonneg_right e.2 right.y_pos.le)⟩

namespace Motion

variable (g : Motion F G) (x : Plane) {s : 𝓡} (hs : s ≺ₐ 1)
include g

/-- Discrete maximum principle in the diagonal frame. -/
private lemma compare (hj : j ∈ stages) {a b : 𝓡 → Plane}
    (na : NearlyInternalOn a stages) (nb : NearlyInternalOn b stages) (hz : a 0 ≤ b 0)
    (step : ∀ i ∈ stages, i < j →
      a (i + 1) - jacD F (G i x) (a i) ≤ b (i + 1) - jacD F (G i x) (b i)) :
    a j ≤ b j := by
  let z i := a i - b i
  have nz := na.sub nb
  let p i := max 0 (max (z i).1 (z i).2)
  have test i (b) : p i ≤ b ↔ 0 ≤ b ∧ z i ≤ (b, b) := by
    unfold p; rw [max_le_iff, max_le_iff]; rfl
  have np : NearlyInternalOn p stages := (NearlyInternalOn.const 0).max (nz.fst.max nz.snd)
  have zero : p 0 = 0 := le_antisymm ((test ..).mpr ⟨le_rfl, sub_nonpos.mpr hz⟩) (le_max_left ..)
  refine sub_nonpos.mp (((test j 0).mp ?_).2)
  refine (growth limited_κ np stage₀ hj hj.1.2 ?_).trans (by rw [zero, zero_mul])
  intro i hi lt
  have h := g.sun (G i x)
  obtain ⟨n, ub⟩ := (test i _).mp le_rfl
  rw [test, mul_comm]
  have r : z (i + 1) ≤ jacD F (G i x) (z i) := by
    unfold z
    rw [map_sub, ← sub_nonpos, sub_sub_sub_comm, sub_nonpos]
    exact step i hi lt
  refine ⟨mul_nonneg amp.pos.le n, (r.trans (mono h ub)).trans ?_⟩
  have norm := h.upper (p i, p i)
  simp only [cmag_prod, cmag_real, max_self, abs_of_nonneg n, max_le_iff] at norm
  exact ⟨(le_abs_self _).trans norm.1, (le_abs_self _).trans norm.2⟩

local notation "w" => push G x s
local notation "u" t:max => diag (w t)

private lemma track_u : NearlyInternalOn (fun i => u i) stages := (g.track_d x (1, s)).clm diag

lemma push_zero : w 0 = (1, s) := by simp [push, g.zero]

private lemma step_u (hi : i ∈ stages) : u (i + 1) = jacD F (G i x) (u i) := by
  rw [jacD_diag, push, g.forward_step hi, fderiv_comp _ (g.diff_F _) (g.diff hi _)]
  rfl

private lemma step_xy (hi : i ∈ stages) :
    xy (u i) ≤ xy (u (i + 1)) ∧
    rsq (u (i + 1)) - rsq (u i) ≼ₐ xy (u (i + 1)) - xy (u i) := by
  rw [g.step_u x hi]
  exact pay (g.sun _) (det_jacD.trans (g.area _)) _

private lemma track_xy : NearlyInternalOn (fun i => xy (u i)) stages :=
  (g.track_u x).fst.mul (g.track_u x).snd

private lemma xy_mono : MonotoneOn (fun i => xy (u i)) stages :=
  fun _ hi _ hj h => increase (g.track_xy x) hi hj h (fun _ hi _ => (g.step_xy x hi).1)

include hs

private lemma initial : 0 ≤ u 0 ∧ 0 < xy (u 0) ∧ rsq (u 0) ≼ₐ xy (u 0) := by
  rw [g.push_zero, rsq_diag]
  obtain ⟨a, b⟩ := diag_inside (show |s| ≤ _ by ctrop [hs])
  have l {z} : 1 / 2 ≤ z → 0 < (z : 𝓡) := lt_of_lt_of_le (by norm_num : (0 : 𝓡) < 1 / 2)
  exact ⟨⟨(l a).le, (l b).le⟩, mul_pos (l a) (l b), by unfold xy; ptrop [a, b, hs]⟩

private lemma xy_pos (hi : i ∈ stages) : 0 < xy (u i) :=
  (g.initial x hs).2.1.trans_le (g.xy_mono x stage₀ hi hi.1.2)

private lemma paid_rsq (hi : i ∈ stages) : rsq (u i) ≼ₐ xy (u i) := by
  have n := g.track_u (s := s) x
  obtain ⟨-, p, e⟩ := g.initial x hs
  exact paid (P := fun i => xy (u i)) (Q := fun i => rsq (u i)) (g.track_xy x)
    ((n.fst.pow 2).add (n.snd.pow 2)) p e (fun _ => g.step_xy x) hi

/-- Both components stay strictly positive and comparable. -/
private lemma cone (hj : j ∈ stages) : Bright (u j) (cmag (u j)) := by
  have nn : 0 ≤ u j :=
    g.compare x hj (.const _) (g.track_u x) (g.initial x hs).1
      (fun i hi _ => by rw [g.step_u x hi, map_zero, sub_self, sub_self])
  have p := g.xy_pos x hs hj
  have h := g.paid_rsq x hs hj
  unfold xy at h
  exact ⟨pos_of_mul_pos_left p nn.2, pos_of_mul_pos_right p nn.1,
    by ptrop [h], by ptrop [h]⟩

local notation "d" i:max => (w i).1

lemma slope (hi : i ∈ stages) : 0 < d i ∧ |(w i).2| ≤ (3 / 2) * (d i) := by
  obtain ⟨p, q, -, -⟩ := g.cone x hs hi
  rw [← world_diag (w i)]
  exact ⟨lt_of_lt_of_le (mul_pos (by norm_num) (add_pos p q))
    (forward p.le q.le), slope_le p.le q.le⟩

private lemma size (hi : i ∈ stages) : Like (d i) (cmag (u i)) :=
  have e := rad_diag (w i)
  ⟨by ptrop [e], by ptrop [e, rad_le (w i), (g.slope x hs hi).2]⟩

/-- The expansion can decrease by at most a constant factor over
any stage interval. -/
lemma expand_lo (hi : i ∈ stages) (hj : j ∈ stages) (h : i ≤ j) :
    d i ≼ₐ d j := by
  have p := g.paid_rsq x hs hi
  have q : xy (u j) ≼ₐ rsq (u j) := by unfold xy; ptrop
  ptrop [p, q, g.xy_pos x hs hi, g.xy_mono (s := s) x hi hj h,
    (g.size x hs hi).1, (g.size x hs hj).2]

lemma expand_hi (hi : i ∈ stages) (hj : j ∈ stages) (h : i ≤ j) :
    d j ≼ₐ (d i) * advance (κ * (j - i)) := by
  have n := ni_cmag.after (g.track_u (s := s) x)
  have t k (hk : k ∈ stages) : cmag (u (k + 1)) ≤ cmag (u k) * advance κ := by
    rw [g.step_u x hk, mul_comm]
    exact (g.sun _).upper _
  ptrop [growth limited_κ n hi hj h (fun k hk _ => t k hk), (g.size x hs hj).1, (g.size x hs hi).2]

/-- Expansion is positive and bounded away from zero. -/
lemma gain (hi : i ∈ stages) : Above (d i) :=
  ⟨(g.slope x hs hi).1, by simpa [g.push_zero] using g.expand_lo x hs stage₀ hi hi.1.2⟩

/-! ## Adaptive linear barriers

We estimate an inhomogeneous cocycle with errors controlled in units
of the expanding vector. After scaling by a test factor `δ` with
`δ * q ≺ₚ 1`, the errors are bounded above, coordinatewise, by the
expanding vector (`tail`). Hence the barrier (i+1) times that vector
bounds the scaled solution itself (`propagate`). This is enough to
get the desired tropical estimate (`test`, via `dual`).
-/

private lemma test (hj : j ∈ stages) (q : 𝓡) (v)
    (h : ∀ δ : 𝓡, δ * q ≺ₚ 1 → δ • diag v ≤ (j + 1) • (u j)) :
    cmag v ≼ₚ q * (d j) := by
  obtain ⟨a, b, -, -⟩ := g.cone x hs hj
  have m := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left hj.1.2)
  have e := (g.size x hs hj).2
  have k : j + 1 ≼ₚ 1 := by ptrop [time hj]
  have c : (diag v).1 ≼ₚ q * (d j) :=
    dual (mul_pos m a) (by ptrop [k, e]) (fun _ h' => (h _ h').1)
  have f : (diag v).2 ≼ₚ q * (d j) :=
    dual (mul_pos m b) (by ptrop [k, e]) (fun _ h' => (h _ h').2)
  ptrop [c, f, rad_le (diag v), rad_diag v]

variable {q δ : 𝓡}

private lemma tail (hi : i ∈ stages) {v}
    (hδ : δ * q ≺ₚ 1) (cost : cmag v ≼ₚ q * (d i)) :
    δ • diag v ≤ (u i) := by
  obtain ⟨a, b, p, r⟩ := g.cone x hs hi
  have e := (g.size x hs hi).1
  have m : δ * (diag v).1 ≺ₚ (u i).1 := by ptrop [a, p, e, hδ, cost, rad_diag v]
  have n : δ * (diag v).2 ≺ₚ (u i).2 := by ptrop [b, r, e, hδ, cost, rad_diag v]
  exact ⟨show δ * (diag v).1 ≤ (u i).1 by ptrop [a, m],
    show δ * (diag v).2 ≤ (u i).2 by ptrop [b, n]⟩

private lemma propagate (hj : j ∈ stages) {v : 𝓡 → Plane} (nv : NearlyInternalOn v stages)
    (init : cmag (v 0) ≼ₚ q)
    (step : ∀ i ∈ stages, i < j →
      cmag (v (i + 1) - fderiv 𝓡 F (G i x) (v i)) ≼ₚ q * (d i)) :
    cmag (v j) ≼ₚ q * (d j) := by
  refine g.test x hs hj _ _ fun δ hδ => ?_
  refine g.compare x hj ((NearlyInternalOn.const δ).smul (nv.clm diag))
    ((NearlyInternalOn.id.add (.const 1)).smul (g.track_u x)) ?_ (fun i hi lt => ?_)
  · rw [zero_add, one_smul]
    exact g.tail x hs stage₀ hδ (by simpa [g.push_zero])
  · rw [map_smul, map_smul, ← g.step_u x hi,
      ← smul_sub, jacD_diag, ← map_sub, add_smul, one_smul, add_sub_cancel_left]
    refine g.tail x hs (tick hi) hδ ?_
    ptrop [step i hi lt, g.expand_lo x hs hi (tick hi) (lt_add_one i).le]

/-- Full jets of the iterate. At the reciprocal of the expansion
as input scale, all positive-order derivatives land in the polylog ball. -/
lemma jets (hj : j ∈ stages) :
    VJetOffset .poly (VScale.poly.ball (d j)⁻¹) (G j) x 1 := by
  let B := VScale.poly.ball (X := Plane)
  -- More generally, at smaller input radius q, they cost q times expansion.
  have main (q : 𝓡) {j} (hj : j ∈ stages) (cheap : q * (d j) ≼ₚ 1)
      (ds : List Plane) (hs' : ∀ z ∈ ds, z ∈ B q) (hne : ds ≠ []) :
      cds univ ds (G j) x ∈ B (q * (d j)) := by
    induction ds using (measure List.length).wf.induction generalizing j with
    | h ds ih =>
      let v i := cds univ ds (G i) x
      have nv : NearlyInternalOn v stages := (g.ni_cds ds).comp (f := fun i => (i, x))
        (NearlyInternalOn.id.prod (.const x)) (fun _ h => ⟨h, trivial⟩)
      refine g.propagate x hs hj (v := v) (q := q) nv ?_ (fun i ir lt => ?_)
      · have e : VJetOffset .poly (B q) (G 0) x q := by
          rw [g.zero]; exact .id Subset.rfl
        exact e.map.maps ds hs' hne
      · let r := q * (d i)
        have c : r ≼ₚ 1 := by
          unfold r
          ptrop [cheap, g.expand_lo x hs ir hj lt.le]
        have f : VJetOffset .poly (B r) F (G i x) r := by
          simpa using (g.poly (G i x)).shrink_ball (B := r) c
        have e := cds_comp_sub_mem ((g.slice ir).regAt (x := x) univ_mem) f.reg
          (P := B q) (Q := B r) (R := B r) (VScale.poly.czero _)
          (fun a ha b hb => VScale.le.cadd (x := a) (y := b) (A := r) (v := .poly) ha hb) ds hs' hne
          (fun us hu hu' h => ih us h ir c hu hu')
          (fun ws hw hw' _ => f.map.maps ws hw (by rintro rfl; cases hw'))
        rw [dirDerivWithin_univ] at e
        unfold v
        rw [g.forward_step ir]
        exact e
  refine CJetMap.vOffset ⟨(g.slice hj).regAt univ_mem, fun ds hs' hne => ?_⟩
  have pos := (g.slope x hs hj).1
  simpa only [inv_mul_cancel₀ pos.ne'] using
    main (d j)⁻¹ hj (by ptrop [pos]) ds hs' hne

end Motion

/-! ## Transport of the slope field -/

-- The slope derivative numerator is wedge L (DL v).
-- Use divergence to swap directions: need only know DL along L!
private lemma beta_lip {L : Plane → Plane} {x}
    (h : Regular L)
    (p : Above (L x).1) (b : (L x).2 ≼ₐ (L x).1)
    (div : div2 L x ≼ₚ 1)
    (accel : cmag (fderiv 𝓡 L x (L x)) ≼ₚ (L x).1^2)
    (v) :
    fderiv 𝓡 (fun y => (L y).2 / (L y).1) x v ≼ₚ rad v := by
  have c := (h.regAt (x := x) univ_mem).cdat v
  rw [← dirDerivWithin_univ, (c.snd.div c.fst p.1.ne').eqn, dirDerivWithin_univ, mul_comm _ (L x).1]
  change wedge (L x) (fderiv 𝓡 L x v) / _ ≼ₚ _
  rw [eq_sub_of_add_eq' (div2_wedge L x (L x) v).symm]
  unfold wedge
  ptrop [p.2, b, div, accel]

variable {w : 𝓡 → Plane} {b : Plane → 𝓡}

/-- Pushforward of the seed vector field under the iterate. -/
private def lift (G : 𝓡 → Plane → Plane) (b : Plane → 𝓡) (i : 𝓡) (y : Plane) :=
  push G (Function.invFun (G i) y) (b (Function.invFun (G i) y)) i

def vec (c : 𝓡) (b : Plane → 𝓡) (x : Plane) : Plane := (c, b x)

lemma vec_regular (c) (r : Regular b) : Regular (vec c b) := (RegularOn.const c).prod r

private lemma dvec (c) (r : Regular b) (x v) :
    fderiv 𝓡 (vec c b) x v = (0, fderiv 𝓡 b x v) := by
  rw [← dirDerivWithin_univ, ← dirDerivWithin_univ]
  exact ((HasRegularDerivAlongAt.const c).prod ((r.regAt univ_mem).cdat v)).eqn

lemma div_vec (c) (r : Regular b) (x) :
    div2 (vec c b) x = fderiv 𝓡 b x (0, 1) := by
  simp [div2, dvec c r]

namespace Motion

variable (g : Motion F G) (h : Seed w b) (hi : i ∈ stages)
local notation "L" => lift G b i
include g hi

/-- Divergence preserved under pullback. -/
lemma div_map {V W : Plane → Plane} (hw : Regular W)
    (h : ∀ x v, wedge v (V x) = wedge (fderiv 𝓡 (G i) x v) (W (G i x))) (x) :
    div2 V x = div2 W (G i x) := by
  have e : V = fun y => jacAdj (G i) y (W (G i y)) := by
    funext y
    rw [jacAdj, wedge_comm, ← h, ← h]
    simp [wedge]
  rw [e, Disk.div_adj_comp ((g.slice hi).regAt univ_mem) (hw.regAt univ_mem),
    g.area_G hi, mul_one]

lemma periodic_d : LatticePeriodic (fderiv 𝓡 (G i)) := by
  intro p hp x
  rw [← fderiv_comp_add_right]
  simp_rw [g.deck_G hi _ hp, fderiv_add_const]

private lemma lift_G (x) : L (G i x) = push G x (b x) i := by
  rw [lift, Function.leftInverse_invFun (g.bij hi).1]

include h

private lemma lift_regular : Regular L := by
  unfold lift push
  simp_rw [← dirDerivWithin_univ]
  exact ((g.slice hi).dir (vec_regular 1 h.field.reg) isOpen_univ).after (g.inv_regular hi)

private lemma lift_even (x) : L (-x) = L x := by
  obtain ⟨x, rfl⟩ := (g.bij hi).2 x
  have e : fderiv 𝓡 (G i) (-x) = fderiv 𝓡 (G i) x := by
    simpa [g.odd_G hi, fderiv_fun_neg] using (fderiv_comp_smul (-1 : 𝓡) (f := G i) (x := x)).symm
  simp only [← g.odd_G hi, g.lift_G hi, h.field.even, push, e]

private lemma lift_periodic : LatticePeriodic L := by
  intro d hd y
  obtain ⟨x, rfl⟩ := (g.bij hi).2 y
  rw [← cat_cat_neg d (time hi)]
  have he := cat_deck (Transit.clock_neg (time hi)) (neg_mem hi.2) hd
  rw [← g.deck_G hi x he, g.lift_G hi, g.lift_G hi, h.field.periodic _ he,
    push, push, g.periodic_d hi _ he]

private lemma lift_size (y) : Above (L y).1 ∧ |(L y).2| ≤ (3 / 2) * (L y).1 := by
  obtain ⟨x, rfl⟩ := (g.bij hi).2 y
  rw [g.lift_G hi]
  exact ⟨g.gain x (h.thin x) hi, (g.slope x (h.thin x) hi).2⟩

private lemma lift_div (y) : div2 L y ≼ₚ 1 := by
  have e (x v) : wedge v (vec 1 b x) = wedge (fderiv 𝓡 (G i) x v) (L (G i x)) := by
    rw [g.lift_G hi, push, wedge_fderiv, g.area_G hi, one_mul]
    rfl
  obtain ⟨x, rfl⟩ := (g.bij hi).2 y
  rw [← g.div_map hi (g.lift_regular h hi) e, div_vec _ h.field.reg]
  ptrop [h.field.deriv x (0, 1), rad_le ((0, 1) : Plane)]

-- Estimate self-acceleration by differentiating lift ∘ G along seed vector v.
-- (Dv)v is cheap by assumption. Iteration jet bound pays one power of
-- expansion per differentiation.
private lemma lift_accel (y) :
    cmag (fderiv 𝓡 L y (L y)) ≼ₚ (L y).1^2 := by
  obtain ⟨x, rfl⟩ := (g.bij hi).2 y
  let d := (push G x (b x) i).1
  let v := vec 1 b x
  let a := dirDerivWithin univ v (vec 1 b) x
  have p : Above d := g.gain x (h.thin x) hi
  have j : VJetOffset .poly (VScale.poly.ball d⁻¹) (G i) x 1 :=
    g.jets x (h.thin x) hi
  have span {z : Plane} (h : cmag z ≼ₚ 1) :
      VSpan .poly (VScale.poly.ball d⁻¹) d z := by
    rw [← smul_inv_smul₀ p.1.ne' z]
    exact .smul (VScale.poly.refl d) (show cmag _ ≼ₚ d⁻¹ by ptrop [h])
  have r : rad v ≼ₐ 1 := by unfold v vec; ptrop [h.thin x]
  have cv : cmag v ≼ₚ 1 := by ptrop [r]
  have ca : cmag a ≼ₚ 1 := by
    unfold a; rw [dirDerivWithin_univ, dvec _ h.field.reg]
    ptrop [h.field.deriv x v, r]
  have q₁ := (j.dirDerivWithin_span (span ca)).eval
  have q₂ := ((j.dirDerivWithin_span (span cv)).offset.dirDerivWithin_span (span cv)).eval
  have c (z) : L (G i z) = dirDerivWithin univ (vec 1 b z) (G i) z := by
    rw [g.lift_G hi, dirDerivWithin_univ]; rfl
  rw [g.lift_G hi]
  change _ ≼ₚ d^2
  rw [← dirDerivWithin_univ, show push G x (b x) i =
    dirDerivWithin univ v (G i) x by rw [dirDerivWithin_univ]; rfl]
  rw [← ((g.lift_regular h hi).regAt univ_mem).cdr.dirDerivWithin_after j.reg.cdr]
  simp_rw [c, j.reg.dirDerivWithin_field ((vec_regular 1 h.field.reg).regAt univ_mem)]
  change cmag (dirDerivWithin univ v (dirDerivWithin univ v (G i)) x +
    dirDerivWithin univ a (G i) x) ≼ₚ d^2
  ptrop [q₁, q₂, p.2]

lemma deriv_circuit (s) :
    deriv (G i ∘ w) s = speed w s • push G (w s) (b (w s)) i := by
  have e : deriv w s = speed w s • ((1, b (w s)) : Plane) := by
    exact Prod.ext (by simp [speed]) (by simp [h.field.tangent s, mul_comm])
  rw [fderiv_comp_deriv _ (g.diff hi _) (h.reg.regAt univ_mem).diff, e, map_smul, push]

lemma speed_circuit (s) :
    speed (G i ∘ w) s = speed w s * (push G (w s) (b (w s)) i).1 := by
  rw [speed, g.deriv_circuit h hi]; rfl

/-- A global slope field for the new circuit. -/
lemma slope_circuit : ∃ β, Slope β (G i ∘ w) := by
  have R := g.lift_regular h hi
  have p y := g.lift_size h hi y
  refine ⟨fun y => (L y).2 / (L y).1, ?_, R.snd.div R.fst (fun y _ => (p y).1.1.ne'), ?_, ?_, ?_, ?_⟩
  · intro s
    rw [g.speed_circuit h hi, g.deriv_circuit h hi, Function.comp_apply, ← g.lift_G hi]
    rw [mul_comm (speed w s), ← mul_assoc, div_mul_cancel₀ _ (p _).1.1.ne', mul_comm]
    rfl
  · intro d hd x; simp only [g.lift_periodic h hi d hd x]
  · intro x; rw [g.lift_even h hi]
  · intro y
    rw [abs_div, abs_of_pos (p y).1.1, div_le_iff₀ (p y).1.1]
    exact (p y).2
  · intro y v
    exact beta_lip R (p y).1 (by ptrop [(p y).2]) (g.lift_div h hi y)
      (g.lift_accel h hi y) v

end Motion

end HarmonicTransfer.Meridian.Long.Turns

end

end OAI.MathematicalPhysics.NavierStokes
