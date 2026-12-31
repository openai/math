module

public import OAI.Analysis.AsymptoticField.OscillatoryIntegral.RayFold.SpacetimeFrame
public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.IBP

open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
open Set Filter
open scoped Topology

namespace OscillatoryIntegral.RayFold
open scoped Fast

variable [Scale]

/-- Phase with a triple of directions `a` (row) and `b` (column);
also a shear parameter on each side, to specify minor directions. -/
structure Wing (P : ℝ) where
  cond : 1 < P
  φ : Point → 𝓡
  sym : CSymbol (radius P) φ P
  a : Triple →L[𝓡] Point
  b : Triple →L[𝓡] Point
  h : 𝓡
  k : 𝓡
  na u : ‖a u‖ ≤ ‖u‖
  nb v : ‖b v‖ ≤ ‖v‖
  nh : ‖h‖ ≤ P
  nk : ‖k‖ ≤ P

namespace Wing
variable {P : ℝ} (W : Wing P)

def E : Triple := (1, 0, 0)
def Y (h : 𝓡) : Triple := (h, 1, 0)
def F : Triple := (0, 0, 1)
/-- Coefficient of E in basis (E, Y h, F). -/
def pivot (h : 𝓡) (u : Triple) := u.1 - h * u.2.1

theorem basis :
    ‖E‖ ≤ P ∧ ‖F‖ ≤ P ∧ ‖Y W.h‖ ≤ P ∧ ‖Y W.k‖ ≤ P := by
  simp only [Y, Prod.norm_def, E, F]
  exact ⟨by trop [W.cond], by trop [W.cond], by trop [W.cond, W.nh], by trop [W.cond, W.nk]⟩

theorem pivot_bound (u) : ‖pivot W.h u‖ ≤ P * ‖u‖ := by
  unfold pivot; trop [W.cond, W.nh]

theorem decomp (h) (u : Triple) :
    pivot h u • E + u.2.1 • Y h + u.2.2 • F = u := by
  apply Prod.ext
  · simp [E, Y, F, pivot, mul_comm]
  · exact Prod.ext (by simp [E, Y, F]) (by simp [E, Y, F])

abbrev rev : Wing P :=
  ⟨W.cond, W.φ, W.sym, W.b, W.a, W.k, W.h, W.nb, W.na, W.nk, W.nh⟩

/-- Column gradient. -/
def G (v) := dirDerivWithin univ (W.b v) W.φ

/-- Mixed Hessian. -/
def M (u v) := dirDerivWithin univ (W.a u) (W.G v)

/-- The cubic. -/
def C (u v) := dirDerivWithin univ (W.a u) (W.M u v)

include W in
theorem pos : 0 < radius P := by trop [W.cond]

theorem symG (v) : CSymbol (radius P) (W.G v) (P ^ 3 * ‖v‖) :=
  (W.sym.cd' W.pos (W.b v)).mono (by trop [W.cond, W.nb v])

theorem symM (u v) : CSymbol (radius P) (W.M u v) (P ^ 5 * ‖u‖ * ‖v‖) :=
  ((W.symG v).cd' W.pos (W.a u)).mono (by trop [W.cond, W.na u])

theorem symC (u v) : CSymbol (radius P) (W.C u v) (P ^ 7 * ‖u‖ ^ 2 * ‖v‖) :=
  ((W.symM u v).cd' W.pos (W.a u)).mono (by trop [W.cond, W.na u])

theorem Mrev (u v p) : W.rev.M v u p = W.M u v p :=
  (W.sym.jetNorm p).reg.dirDerivWithin_comm _ _

theorem Cperm (u v p) :
    W.C u v p = cds univ [W.b v, W.a u, W.a u] W.φ p :=
  (W.sym.jetNorm p).reg.cds_perm
    (List.perm_append_comm (l₁ := [W.a u, W.a u]) (l₂ := [W.b v]))

theorem Csub (u v v' p) : W.C u (v - v') p = W.C u v p - W.C u v' p := by
  simp only [W.Cperm, map_sub, cds_cons]
  exact map_sub _ _ _

theorem Csmul (u v p) (t : 𝓡) : W.C u (t • v) p = t * W.C u v p := by
  simp only [W.Cperm, map_smul, cds_cons, dirDerivWithin_smul_dir, smul_eq_mul]

theorem Msub (u u' v p) : W.M (u - u') v p = W.M u v p - W.M u' v p := by
  unfold M
  rw [map_sub]
  exact map_sub _ _ _

theorem expand (u v p) :
    W.M u v p = pivot W.h u * W.M E v p +
      u.2.1 * W.M (Y W.h) v p + u.2.2 * W.M F v p := by
  conv => lhs; rw [← decomp W.h u]
  simp only [M, map_add, map_smul, dirDerivWithin_add_dir, dirDerivWithin_smul_dir, smul_eq_mul]

theorem Ms (u v p) (t : 𝓡) : W.M u (t • v) p = t * W.M u v p := by
  rw [← W.Mrev, ← W.Mrev u v]
  simp only [M, map_smul, dirDerivWithin_smul_dir, smul_eq_mul]

def minor (v w p) :=
  W.M (Y W.h) v p * W.M F w p - W.M (Y W.h) w p * W.M F v p

/-- Column triple given by cofactor expansion in the E row. -/
def cof (p) :=
  W.minor (Y W.k) F p • E + W.minor F E p • Y W.k + W.minor E (Y W.k) p • F

/-- Mixed determinant. -/
def det (p) := W.M E (W.cof p) p

theorem pivot_cof (p) : pivot W.k (W.cof p) = W.minor (Y W.k) F p := by
  simp [pivot, cof, E, Y, F, mul_comm]

theorem expand_cof (u p) :
    W.M u (W.cof p) p = W.minor (Y W.k) F p * W.M u E p +
      W.minor F E p * W.M u (Y W.k) p + W.minor E (Y W.k) p * W.M u F p := by
  rw [← W.Mrev, ← W.Mrev u E, ← W.Mrev u (Y _), ← W.Mrev u F]
  simp only [M, cof, map_add, map_smul, dirDerivWithin_add_dir, dirDerivWithin_smul_dir, smul_eq_mul]

theorem cofactor (u p) : W.M u (W.cof p) p = pivot W.h u * W.det p := by
  have y : W.M (Y W.h) (W.cof p) p = 0 := by rw [W.expand_cof]; unfold minor; ring
  have f : W.M F (W.cof p) p = 0 := by rw [W.expand_cof]; unfold minor; ring
  rw [W.expand, y, f, mul_zero, mul_zero, add_zero, add_zero]; rfl

theorem minor_rev (p) :
    W.rev.minor (Y W.h) F p = W.minor (Y W.k) F p := by
  simp only [minor, W.Mrev]
  rw [mul_comm (W.M F _ _)]

theorem det_rev (p) : W.rev.det p = W.det p := by
  simp only [det, expand_cof]
  simp only [minor, W.Mrev]
  ring

theorem entry {u v} (hu : ‖u‖ ≤ P) (hv : ‖v‖ ≤ P) :
    CSymbol (radius P) (W.M u v) (P ^ 7) :=
  (W.symM u v).mono (by trop [W.cond, hu, hv])

theorem minor_sym {v w} (hv : ‖v‖ ≤ P) (hw : ‖w‖ ≤ P) :
    CSymbol (radius P) (W.minor v w) (P ^ 14) := by
  obtain ⟨_, f, y, _⟩ := W.basis
  exact (((W.entry y hv).mul (W.entry f hw)).sub
    ((W.entry y hw).mul (W.entry f hv))).mono (by trop [W.cond])

theorem cof_sym : CSymbol (radius P) W.cof (P ^ 16) := by
  obtain ⟨e, f, _, y⟩ := W.basis
  exact ((((W.minor_sym y f).smul (.const E)).add
    ((W.minor_sym f e).smul (.const (Y _)))).add
    ((W.minor_sym e y).smul (.const F))).mono (by trop [W.cond, e, f, y])

theorem det_sym : CSymbol (radius P) W.det (P ^ 30) := by
  obtain ⟨e, f, _, y⟩ := W.basis
  exact (((((W.minor_sym y f).mul (W.entry e e)).add
    ((W.minor_sym f e).mul (W.entry e y))).add
    ((W.minor_sym e y).mul (W.entry e f))).mono (by trop [W.cond])).cong
    (fun p => (W.expand_cof E p).symm)

/-- One-sided fold hypothesis at zero, with choice of minor. -/
structure Valid : Prop where
  lo : P⁻¹ ≤ ‖W.minor (Y W.k) F 0‖
  cubic u v : ‖u‖ = 1 → ‖v‖ = 1 →
    (∀ w, ‖w‖ ≤ 1 → ‖W.M u w 0‖ ≤ P⁻¹) →
    (∀ w, ‖w‖ ≤ 1 → ‖W.M w v 0‖ ≤ P⁻¹) →
    P⁻¹ ≤ ‖W.C u v 0‖

variable {W}

theorem Valid.cof_lower (g : W.Valid) : (P ^ 2)⁻¹ ≤ ‖W.cof 0‖ := by
  have t : ‖pivot W.k (W.cof 0)‖ ≤ P * ‖W.cof 0‖ := W.rev.pivot_bound _
  rw [W.pivot_cof] at t
  trop [g.lo, t, W.cond]

theorem Valid.local_minor (g : W.Valid) {p} (hp : ‖p‖ ≤ crop P) :
    P⁻¹ ≤ ‖W.minor (Y W.k) F p‖ := by
  obtain ⟨_, f, _, y⟩ := W.basis
  have k := (W.minor_sym y f).lip W.pos p 0
  rw [sub_zero] at k
  trop [W.cond, hp, k, g.lo]

private theorem solve_two {a b c d x y : 𝓡} {N : ℝ} (hp : 1 < P)
    (ha : ‖a‖ ≤ P ^ 7) (hb : ‖b‖ ≤ P ^ 7)
    (hc : ‖c‖ ≤ P ^ 7) (hd : ‖d‖ ≤ P ^ 7)
    (lo : P⁻¹ ≤ ‖a * d - c * b‖)
    (u : ‖x * a + y * b‖ ≤ N)
    (v : ‖x * c + y * d‖ ≤ N) :
    ‖x‖ ≤ P ^ 8 * N ∧ ‖y‖ ≤ P ^ 8 * N := by
  constructor
  · have k : ‖x * (a * d - c * b)‖ ≤ P ^ 7 * N := by
      rw [show x * (a * d - c * b) = (x * a + y * b) * d - (x * c + y * d) * b by ring]
      trop [hp, u, v, hd, hb]
    trop [k, hp, lo, u]
  · have k : ‖y * (a * d - c * b)‖ ≤ P ^ 7 * N := by
      rw [show y * (a * d - c * b) = (x * c + y * d) * a - (x * a + y * b) * c by ring]
      trop [hp, u, v, ha, hc]
    trop [k, hp, lo, u]

/-- An inverse-function estimate from the minor bound. -/
theorem Valid.pivot (g : W.Valid) {p} (hp : ‖p‖ ≤ crop P) (u) :
    ‖u‖ ≤ P ^ 30 *
      max ‖Wing.pivot W.h u‖ (max ‖W.M u (Y W.k) p‖ ‖W.M u F p‖) := by
  obtain ⟨e, f, y, z⟩ := W.basis
  generalize hN : max ‖Wing.pivot W.h u‖ (max ‖W.M u (Y W.k) p‖ ‖W.M u F p‖) = N
  have nn : ‖Wing.pivot W.h u‖ ≤ N := (le_max_left _ _).trans hN.le
  have key v (hv : ‖v‖ ≤ P) (hm : ‖W.M u v p‖ ≤ N) :
      ‖u.2.1 * W.M (Y W.h) v p + u.2.2 * W.M F v p‖ ≤ P ^ 7 * N := by
    rw [W.expand, add_assoc] at hm
    trop [W.cond, hm, nn, (W.entry e hv).norm p]
  have s := solve_two W.cond ((W.entry y z).norm p) ((W.entry f z).norm p)
    ((W.entry y f).norm p) ((W.entry f f).norm p) (g.local_minor hp)
    (key _ z (by rw [← hN]; exact le_max_of_le_right (le_max_left ..)))
    (key _ f (by rw [← hN]; exact le_max_of_le_right (le_max_right ..)))
  rw [← decomp W.h u]
  trop [s, e, y, f, nn, W.cond]
end Wing

open ContinuousLinearMap in
def rowL : Triple →L[𝓡] Point :=
  ((fst ..).prod 0).prod (.prod 0 (snd ..))

open ContinuousLinearMap in
def colL : Triple →L[𝓡] Point :=
  .prod 0 (.prod ((fst ..).prod ((fst ..).comp (snd ..)))
    (.prod 0 ((snd ..).comp (snd ..))))

theorem of_mixed {P : ℝ} {φ : Point → 𝓡}
    (cond : 1 < P) (sym : CSymbol (radius P) φ P)
    (m : Mixed axisRow axisCol P φ 0) :
    ∃ W : Wing P, W.φ = φ ∧ W.a = rowL ∧ W.b = colL ∧ W.h = 0 ∧
      W.Valid ∧ W.rev.Valid := by
  obtain ⟨⟨k, hk, d⟩, c⟩ := m
  have row (u) : ‖axisRow u‖ ≤ ‖u‖ := by unfold axisRow; trop []
  have col (u) : ‖axisCol u‖ ≤ ‖u‖ := by unfold axisCol; trop []
  let W : Wing P := ⟨cond, φ, sym, rowL, colL, 0, k, row, col, by trop [cond], hk⟩
  refine ⟨W, rfl, rfl, rfl, rfl, ⟨d, fun u v hu hv r s => (c u v hu hv r s).1⟩, ⟨?_, ?_⟩⟩
  · change P⁻¹ ≤ ‖W.rev.minor (Wing.Y W.h) _ _‖
    rw [W.minor_rev]
    exact d
  intro v u hv hu r s
  simp only [W.Mrev] at r s
  rw [W.rev.Cperm]
  exact (c u v hu hv s r).2

/-!
## Geometric separation on one side of a fold

If two row-points in a patch have nearly equal column-gradient, their
displacement direction is nearly null at the center. So is the cofactor
vector there. The cubic test now prevents equality unless the mixed
determinant has opposite signs at the two points. We give the quantitative
version from Taylor expansion. This permits on-side diagonal localization
down to inverse cube-root frequency.
-/

namespace Wing
variable {P : ℝ}

/-- Taylor test setup: nearly equal column gradients at row-separated points. -/
structure Gap (W : Wing P) (p q : Point) (u : Triple) (t : 𝓡) : Prop where
  left : ‖p‖ ≤ crop P
  right : ‖q‖ ≤ crop P
  unit : ‖u‖ = 1
  pos : 0 < ‖t‖
  small : ‖t‖ ≤ crop P
  move : p + t • W.a u = q
  residual v : ‖W.G v q - W.G v p‖ ≤ ‖t‖ ^ 2 * ‖v‖ / P ^ 130

namespace Gap
variable {W : Wing P} {p q : Point} {u : Triple} {t : 𝓡}
  (s : Gap W p q u t)
include s

private theorem flip : Gap W q p u (-t) := by
  refine ⟨s.right, s.left, s.unit, by simpa using s.pos, by simpa using s.small,
    by rw [← s.move, neg_smul, add_neg_cancel_right], fun v => ?_⟩
  rw [norm_sub_rev, norm_neg]
  exact s.residual v

private theorem taylor (v) :
    ‖W.M u v p + (t / 2) * W.C u v p‖ ≤ ‖t‖ * ‖v‖ / P ^ 126 := by
  have h := (W.symG v).taylor_two W.pos p (W.a u) t
  rw [s.move] at h
  change ‖W.G v q - (W.G v p + t * W.M u v p + (t ^ 2 / 2) * W.C u v p)‖ ≤ _ at h
  rw [add_assoc, pow_two, mul_div_assoc, mul_assoc, ← mul_add, ← sub_sub] at h
  trop [W.cond, s.small, s.pos, s.unit, W.na u, s.residual v, h]

private theorem null (v) : ‖W.M u v 0‖ ≤ ‖v‖ / P ^ 150 := by
  have h := (W.symM u v).lip W.pos p 0
  rw [sub_zero] at h
  trop [W.cond, s.small, s.unit, s.taylor v, (W.symC u v).norm p, h, s.left]

private theorem pivot_lower (g : W.Valid) : (P ^ 30)⁻¹ ≤ ‖pivot W.h u‖ := by
  have h := g.pivot (p := 0) (by rw [norm_zero]; trop [W.cond]) u
  trop [W.cond, s.unit, s.null F, s.null (Y W.k), h, W.basis]

private theorem det_small (g : W.Valid) : ‖W.det 0‖ ≤ (P ^ 100)⁻¹ := by
  have h := s.null (W.cof 0)
  rw [W.cofactor] at h
  trop [W.cond, s.pivot_lower g, h, W.cof_sym.norm 0]

private theorem cubic (g : W.Valid) : (P ^ 3)⁻¹ ≤ ‖W.C u (W.cof 0) 0‖ := by
  let r := Spot.radius ‖W.cof 0‖
  have lo := g.cof_lower
  have n : ‖r‖ = ‖W.cof 0‖ := Spot.norm_radius (by trop [W.cond, lo])
  have high : P⁻¹ ≤ ‖W.C u (r⁻¹ • W.cof 0) 0‖ := by
    refine g.cubic _ _ s.unit (by trop [W.cond, n, lo])
      (fun w hw => by trop [W.cond, s.null w, hw]) (fun w hw => ?_)
    rw [W.Ms, W.cofactor]
    trop [W.cond, hw, W.pivot_bound w, n, lo, s.det_small g]
  rw [W.Csmul] at high
  trop [W.cond, n, lo, high]

private theorem cubic_change :
    ‖W.C u (W.cof 0) 0 - W.C u (W.cof p) p‖ ≤ (P ^ 150)⁻¹ := by
  have c := (W.symC u (W.cof 0)).lip W.pos 0 p
  have d := W.cof_sym.lip W.pos 0 p
  rw [zero_sub] at c d
  rw [← sub_add_sub_cancel (W.C _ _ 0) (W.C u (W.cof 0) p), ← W.Csub]
  trop [W.cond, c, d, W.cof_sym.norm 0,
    (W.symC u (W.cof 0 - W.cof p)).norm p, s.unit, s.left]

/-- The determinant at either end, times a common nonzero factor, is given
to high accuracy by ± t/2 times the cubic at the center. -/
private theorem endpoint :
    ‖pivot W.h u * W.det p + t / 2 * W.C u (W.cof 0) 0‖ ≤ ‖t‖ / P ^ 100 := by
  have h := s.taylor (W.cof p)
  rw [W.cofactor] at h
  rw [← add_sub_cancel (W.C u (W.cof p) p) (W.C u (W.cof 0) 0),
    mul_add, ← add_assoc]
  trop [W.cond, h, W.cof_sym.norm p, s.cubic_change]

private theorem opposed (g : W.Valid) :
    ‖W.det p + W.det q‖ ≤ ‖t‖ / P ^ 50 ∧ ‖t‖ / P ^ 5 ≤ ‖W.det p‖ := by
  constructor
  · have k : ‖pivot W.h u * (W.det p + W.det q)‖ ≤ ‖t‖ / P ^ 100 := by
      have h := s.flip.endpoint
      rw [neg_div, neg_mul, norm_neg] at h
      rw [mul_add]
      rw [← add_zero (_ * W.det p + _),
        ← add_neg_cancel (t / 2 * W.C u (W.cof 0) 0), add_add_add_comm]
      trop [s.endpoint, h]
    trop [W.cond, s.pivot_lower g, k]
  · trop [W.cond, s.unit, s.endpoint, s.cubic g, W.pivot_bound u]

end Gap

end Wing

/-- Localization width for the triple TT* argument. -/
abbrev loc (P δ : ℝ) := P ^ 200 * δ

/-- Gradient residual threshold at row separation D. -/
abbrev residual (P δ D : ℝ) := P ^ 70 * δ * max δ D

/-- Select the positive or negative side, allowing either where small. -/
def Side (plus : Bool) (δ : ℝ) (d : 𝓡) : Prop :=
  δ < ‖d‖ → if plus then 0 ≤ d else d ≤ 0

theorem Side.sum {plus δ} {a b} (ha : Side plus δ a) (hb : Side plus δ b) :
    ‖a‖ ≤ max δ ‖a + b‖ := by
  by_cases h : δ < ‖a‖
  · by_cases k : δ < ‖b‖
    · replace ha := ha h
      replace hb := hb k
      apply le_max_of_le_right
      cases plus
      · rw [← norm_neg (a + b), neg_add, norm_add_of_nonneg
          (neg_nonneg.mpr ha) (neg_nonneg.mpr hb), norm_neg]
        exact le_max_left ..
      · rw [norm_add_of_nonneg ha hb]; exact le_max_left ..
    · trop [h, k]
  · exact le_max_of_le_left (not_lt.mp h)

/-- If two endpoints on the same side have small gradient gap, they are close. -/
theorem Wing.Valid.separate {P δ : ℝ} {W : Wing P} (g : W.Valid)
    (pos : 0 < δ) {p q plus} (hp : ‖p‖ ≤ crop P) (hq : ‖q‖ ≤ crop P)
    (sp : Side plus δ (W.det p)) (sq : Side plus δ (W.det q))
    {x} (move : p + W.a x = q) (small : ‖x‖ ≤ crop P)
    (res : ∀ v, ‖W.G v q - W.G v p‖ ≤ residual P δ ‖x‖ * ‖v‖) :
    ‖x‖ < loc P δ := by
  by_contra! far
  let t := Spot.radius ‖x‖
  have n : ‖t‖ = ‖x‖ := Spot.norm_radius (by trop [far, pos, W.cond])
  have tp : 0 < ‖t‖ := by trop [n, far, pos, W.cond]
  have s : W.Gap p q (t⁻¹ • x) t := by
    refine ⟨hp, hq, by trop [n, tp], tp, n.le.trans small, ?_, ?_⟩
    · rw [map_smul, smul_inv_smul₀ (norm_pos_iff.mp tp), move]
    · intro v
      trop [res v, far, pos, n, W.cond]
  trop [n, tp, W.cond, s.opposed g, sp.sum sq, pos, far]

/-!
## Frequency regime and stationary phase tests

-/

/-- Inverse cube root of frequency. -/
def delta (L : 𝓡) := (max 1 ‖L‖) ^ (-1 / 3 : ℝ)

/-- Inner symbol width for the triple argument. -/
abbrev fine (P : ℝ) (L : 𝓡) := delta L / P ^ 50

/-- Width for nonstationary phase experiments. -/
abbrev beat (P : ℝ) (L : 𝓡) := P ^ 20 / ‖L‖

structure High (P : ℝ) (L : 𝓡) : Prop where
  cond : 1 < P
  big : P ^ 3000 < ‖L‖

variable {P : ℝ} {L : 𝓡}

theorem delta_pos (L : 𝓡) : 0 < delta L := by unfold delta; positivity

omit [Scale] in
theorem cpos (h : 1 < P) : 0 < crop P := by trop [h]

namespace High
variable (h : High P L)
include h

theorem facts :
    1 < P ∧ P ^ 3000 < ‖L‖ ∧ 0 < delta L ∧ (delta L) ^ 3 = ‖L‖⁻¹ := by
  unfold delta
  exact ⟨h.cond, h.big, by trop [h.cond, h.big], by trop [h.cond, h.big]⟩

theorem dpos : 0 < delta L := h.facts.2.2.1

theorem fpos : 0 < fine P L := by trop [h.facts]

theorem lpos : 0 < loc P (delta L) := by trop [h.facts]

theorem bpos : 0 < beat P L := by trop [h.facts]

theorem cert : P ^ 1000 < ‖L‖ := by trop [h.facts]

end High

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- If an oscillatory integral doesn't vanish, phase derivatives are
small at a point. Here both amplitude and phase are symbols; the `higher`
hypothesis makes higher phase derivatives acceptable. -/
theorem stationary {ι : Type} [Fintype ι] {μ : CMeasure X}
    {r σ A B D : ℝ} {a : X → 𝓒} {φ : X → 𝓡}
    (hr : 0 < r) (small : r ≤ σ) (hi : 1 < D)
    (amp : CSymbol r a A) (phase : CSymbol σ φ B)
    (higher : r ^ 2 * B / σ ^ 2 ≤ D) {S : Set X} (closed : IsClosed S)
    (supp : Function.support a ⊆ S)
    {v : ι → X} (free : ∀ i, μ.FreeDir S (v i)) (size : ∀ i, ‖v i‖ ≤ r)
    (ne : μ.intC (fun x => a x * wave (φ x)) ≠ 0) :
    ∃ x, a x ≠ 0 ∧ ∀ i, ‖dirDerivWithin univ (v i) φ x‖ < D := by
  have pos := hr.trans_le small
  have sub : range v ⊆ {x | ‖x‖ ≤ r} := by rintro _ ⟨i, rfl⟩; exact size i
  refine CMeasure.stationary phase.reg amp.reg closed free supp
    (fun x _ => (amp.jetNorm x).mono_set sub) hi (fun x _ i j => ?_) ne
  exact (((((phase.cd' pos (v j)).cd' pos (v i)).shrink small).jetNorm x).mono_set sub).mono
    (by trop [higher, size i, size j, pos, phase.nn])

end

/-- Vanishing on a line through the crop, with support padded inside I. -/
theorem line_vanish (high : High P L)
    {φ : Point → 𝓡} (phase : CSymbol (radius P) φ P)
    {A} {a : 𝓡 → 𝓒} (amp : CSymbol (beat P L) a A)
    {v : Point} (size : ‖v‖ ≤ 1)
    (big : P⁻¹ ≤ ‖dirDerivWithin univ v φ 0‖)
    (p : Point)
    (crop' : ∀ t, a t ≠ 0 → ‖p + t • v‖ ≤ crop P)
    {I : CIvl} {c s} (pad : I.Pads c s)
    (supp : ∀ t, a t ≠ 0 → ‖t - c‖ ≤ s) :
    I.vol.intC (fun t => a t * wave (L * φ (p + t • v))) = 0 := by
  let m := (ContinuousLinearMap.id 𝓡 𝓡).smulRight v
  have km := phase.affine p m (fun t => show ‖t • v‖ ≤ _ by trop [size])
  let r := Spot.radius (beat P L)
  have nr : ‖r‖ = beat P L := Spot.norm_radius high.bpos
  have k : IsClosed {t | ‖t - c‖ ≤ s} :=
    isClosed_le (continuous_id'.sub continuous_const).norm continuous_const
  by_contra ne
  obtain ⟨t, ht, d⟩ := stationary high.bpos (by trop [high.facts]) high.cond amp
    ((CSymbol.const L).mul km) (by trop [high.facts]) k (fun _ h => supp _ h)
    (v := fun _ : Unit => r)
    (fun _ => .interval (not_le.mpr pad.2.1) (not_le.mpr pad.2.2)) (fun _ => nr.le) ne
  specialize d ()
  rw [km.reg.gcdr.dirDerivWithin_const_mul, ← cds_singleton, phase.reg.gcdr.cds_comp_affine] at d
  change ‖L * dirDerivWithin univ (r • v) φ (p + t • v)‖ < _ at d
  rw [dirDerivWithin_smul_dir] at d
  have pos : 0 < radius P := by trop [high.cond]
  have lip := (phase.cd' pos v).lip pos (p + t • v) 0
  rw [sub_zero] at lip
  trop [high.facts, size, big, lip, crop' t ht, d, nr]

/-- An integration domain having no boundary terms within the crop. -/
structure Cube (P : ℝ) where
  I : CIvl
  J : CIvl
  K : CIvl
  i : I.Pads 0 (crop P)
  j : J.Pads 0 (crop P)
  k : K.Pads 0 (crop P)

namespace Cube
variable (H : Cube P)

abbrev vol := H.I.vol.prod (H.J.vol.prod H.K.vol)

private def dirs (r : 𝓡) : Fin 3 → Triple
  | 0 => (r, 0, 0)
  | 1 => (0, r, 0)
  | 2 => (0, 0, r)

private theorem size (r) (i) : ‖dirs r i‖ ≤ ‖r‖ := by
  fin_cases i <;> simp [dirs, Prod.norm_def]

private theorem axis {I : CIvl} (h : I.Pads 0 (crop P)) (r) :
    I.vol.FreeDir {x | ‖x‖ ≤ crop P} r :=
  .interval (by simpa using h.2.1) (by simpa using h.2.2)

private theorem free (r i) : H.vol.FreeDir {x | ‖x‖ ≤ crop P} (dirs r i) := by
  have f (x : Triple) (hx : x ∈ {x | ‖x‖ ≤ crop P}) : x.2 ∈ {y | ‖y‖ ≤ crop P} :=
    (norm_snd_le x).trans hx
  fin_cases i
  · exact (axis H.i r).left (fun x hx => (norm_fst_le x).trans hx)
  · exact ((axis H.j r).left (fun x hx => (norm_fst_le x).trans hx)).right f
  · exact ((axis H.k r).right (fun x hx => (norm_snd_le x).trans hx)).right f

private theorem extend {D : ℝ} {r : 𝓡} {φ : Triple → 𝓡} {x}
    (d : ∀ i, ‖dirDerivWithin univ (dirs r i) φ x‖ < D) (v) :
    ‖r‖ * ‖dirDerivWithin univ v φ x‖ ≤ D * ‖v‖ := by
  have eq : r • v = v.1 • dirs r 0 + v.2.1 • dirs r 1 + v.2.2 • dirs r 2 := by
    ext <;> simp [dirs, mul_comm]
  rw [← norm_smul, ← dirDerivWithin_smul_dir, eq, dirDerivWithin_add_dir, dirDerivWithin_add_dir,
    dirDerivWithin_smul_dir, dirDerivWithin_smul_dir, dirDerivWithin_smul_dir]
  trop [d 0, d 1, d 2]

/-- Stationarity test for a phase difference of symbol size `P^3 D`
(D will be the displacement of one triple). -/
theorem critical (high : High P L) {D : ℝ} {φ : Triple → 𝓡}
    (phase : CSymbol (radius P) φ (P ^ 3 * D)) {A} {a : Triple → 𝓒}
    (amp : CSymbol (fine P L) a A)
    (supp : ∀ x, a x ≠ 0 → ‖x‖ ≤ crop P)
    (ne : H.vol.intC (fun x => a x * wave (L * φ x)) ≠ 0) :
    ∃ x, a x ≠ 0 ∧ ∀ v, ‖dirDerivWithin univ v φ x‖ ≤ residual P (delta L) D * ‖v‖ := by
  let r := Spot.radius (fine P L)
  have n : ‖r‖ = fine P L := Spot.norm_radius high.fpos
  have dm : 1 < P ^ 10 * max (delta L) D / delta L := by trop [high.facts, phase.nn]
  obtain ⟨x, hx, s⟩ := stationary high.fpos (by trop [high.facts]) dm amp
    ((CSymbol.const L).mul phase) (by trop [high.facts, phase.nn])
    (isClosed_le continuous_norm continuous_const)
    (fun _ h => supp _ h) (H.free r) (fun i => (size r i).trans n.le) ne
  refine ⟨x, hx, fun v => ?_⟩
  have w := extend s v
  rw [phase.reg.gcdr.dirDerivWithin_const_mul] at w
  trop [w, n, high.facts, phase.nn]

end Cube

end OscillatoryIntegral.RayFold

end

end OAI.Analysis.AsymptoticField
