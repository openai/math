module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Four.Sampling
public import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Four

open Set Ul
open scoped Gauge Superscripts

@[expose] public section

/-- Masses of an ordered triple (first two as a pair). -/
structure Three where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c

variable [World]

/-- Plane vectors. -/
abbrev E := Ul (V 2)

namespace Three

variable (M : Three)

@[ultra] def m : R := std (M.a + M.b)
@[ultra] def α : R := std (M.a / (M.a + M.b))
@[ultra] def β : R := std (M.b / (M.a + M.b))
@[ultra] def total : R := std (M.a + M.b + M.c)
@[ultra] def μ : R := std (M.a * M.b / (M.a + M.b))
@[ultra] def ν : R := std ((M.a + M.b) * M.c / (M.a + M.b + M.c))

end Three

/-- State of the two Jacobi modes. -/
structure Modes (M : Three) where
  q : E
  p : E
  x : E
  y : E

attribute [ultra] Modes.q Modes.p Modes.x Modes.y

variable {M : Three}

@[ultra] def field {d : ℕ} (x : Ul (V d)) : Ul (V d) := std grav x

lemma field_def {d : ℕ} (x : Ul (V d)) : field x = ((un x)³)⁻¹ • x := by
  transfer
  rfl

namespace Modes

variable (z : Modes M)

/-- Pair distance. -/
@[ultra] def b : R := un z.q

@[ultra] def x₁ := z.x - M.β • z.q
@[ultra] def x₂ := z.x + M.α • z.q

/-- Diameter. -/
@[ultra] def ρ := max z.b (max (un z.x₁) (un z.x₂))

@[ultra] def Nearest : Prop := z.b ≤ un z.x₁ ∧ z.b ≤ un z.x₂

/-- Virial of pair displacement. -/
@[ultra] def vir := inn z.q z.p

/-- Regular velocity q'. -/
@[ultra] def v := z.b • z.p

/-- Pair specific energy. -/
@[ultra] def e := (un z.p)² / 2 - M.m / z.b

/-- Eccentricity vector with mass factor and sign convention giving
q'' = 2 e q + k (for the isolated pair). -/
@[ultra] def k := z.vir • z.p - ((un z.p)² - M.m / z.b) • z.q

/-- Isolated triple internal energy. -/
@[ultra] def H := M.μ * z.e + M.ν * (un z.y)² / 2 -
  (std M.a * std M.c / un z.x₁ + std M.b * std M.c / un z.x₂)

/-- Internal angular momentum. -/
@[ultra] def J := M.μ • uwedge z.q z.p + M.ν • uwedge z.x z.y

/-- Pair differential acceleration from the third body. -/
@[ultra] def tide := std M.c • (field z.x₁ - field z.x₂)

/-- Isolated outer acceleration. -/
@[ultra] def force := (-M.total) • (M.α • field z.x₁ + M.β • field z.x₂)

/-- Regularized discrepancy, dimensionless in units U, with weights
depending on exterior size S (in those units). -/
@[ultra] def gap (w : Modes M) (U S : R) : R :=
  max (max (U² * un (z.q - w.q) / S) (U * un (z.v - w.v) / S))
    (max (max (U² * un (z.x - w.x) / S²) (un (z.y - w.y) / (U * S)))
      (max (|z.e - w.e| / U²) (un (z.k - w.k))))

/-! Regular-time derivatives of some quantities; P is the
contribution to acceleration of q besides the central force. -/

@[ultra] def e' (P : E) := inn z.v P
@[ultra] def k' (P : E) := inn z.q P • z.v + inn z.q z.v • P - (2 * z.e' P) • z.q
@[ultra] def vir' (P : E) := M.m + z.b * (2 * z.e + inn z.q P)
@[ultra] def kick (P : E) := z.b² • P
@[ultra] def v' (P : E) := (2 * z.e) • z.q + z.k + z.kick P

end Modes

/-! ### Constants -/

private lemma unit_std {x : ℝ} (hx : 0 < x) : 0 < std x ∧ std x ≍₀ 1 := by
  have p : 0 < std x := by transfer; exact hx
  exact ⟨p, by trop [p]⟩

open Trop

@[scoped trop_rule] lemma m_rule (M : Three) : Rule M.m (0 < M.m ∧ M.m ≍₀ 1) :=
  unit_std (add_pos M.ha M.hb)

@[scoped trop_rule] lemma a_rule (M : Three) :
    Rule (std M.a) (0 < std M.a ∧ std M.a ≍₀ 1) :=
  unit_std M.ha

@[scoped trop_rule] lemma b_rule (M : Three) :
    Rule (std M.b) (0 < std M.b ∧ std M.b ≍₀ 1) :=
  unit_std M.hb

@[scoped trop_rule] lemma c_rule (M : Three) :
    Rule (std M.c) (0 < std M.c ∧ std M.c ≍₀ 1) :=
  unit_std M.hc

@[scoped trop_rule] lemma total_rule (M : Three) :
    Rule M.total (0 < M.total ∧ M.total ≍₀ 1) :=
  unit_std (add_pos (add_pos M.ha M.hb) M.hc)

@[scoped trop_rule] lemma α_rule (M : Three) :
    Rule M.α (0 < M.α ∧ M.α ≍₀ 1) :=
  unit_std (div_pos M.ha (add_pos M.ha M.hb))

@[scoped trop_rule] lemma β_rule (M : Three) :
    Rule M.β (0 < M.β ∧ M.β ≍₀ 1) :=
  unit_std (div_pos M.hb (add_pos M.ha M.hb))

@[scoped trop_rule] lemma μ_rule (M : Three) :
    Rule M.μ (0 < M.μ ∧ M.μ ≍₀ 1) :=
  unit_std (div_pos (mul_pos M.ha M.hb) (add_pos M.ha M.hb))

@[scoped trop_rule] lemma ν_rule (M : Three) :
    Rule M.ν (0 < M.ν ∧ M.ν ≍₀ 1) :=
  unit_std (div_pos (mul_pos (add_pos M.ha M.hb) M.hc) (add_pos (add_pos M.ha M.hb) M.hc))

@[scoped trop_rule] lemma distance_rule (z : Modes M) : Rule z.b (z.b = un z.q) :=
  Eq.refl _

/-! ### Clock and regularized equations -/

/-- Leg of motion on [0,hi] in physical time. Perturbations allowed:
`P - z.tide` in the pair, `F - z.force` in the exterior mode. -/
structure Leg (z : R → Modes M) (hi : R) where
  nonneg : 0 ≤ hi
  P : R → E
  F : R → E
  b_pos ⦃t⦄ : t ∈ Icc 0 hi → 0 < (z t).b
  dq ⦃t⦄ : t ∈ Icc 0 hi → UDeriv (fun s => (z s).q) (z t).p t
  dp ⦃t⦄ : t ∈ Icc 0 hi →
    UDeriv (fun s => (z s).p) ((-M.m) • field (z t).q + P t) t
  dx ⦃t⦄ : t ∈ Icc 0 hi → UDeriv (fun s => (z s).x) (z t).y t
  dy ⦃t⦄ : t ∈ Icc 0 hi → UDeriv (fun s => (z s).y) (F t) t

namespace Leg
variable {z₀ : R → Modes M} {r a : R} (L : Leg z₀ r)

include L in
lemma zero_mem : 0 ∈ Icc 0 r := ⟨le_rfl, L.nonneg⟩

include L in
lemma end_mem : r ∈ Icc 0 r := ⟨L.nonneg, le_rfl⟩

/-- Parametrize part of a leg (starting at a) by regular time. -/
structure Clock (L : Leg z₀ r) (a : R) where
  start : 0 ≤ a
  last : R
  nonneg : 0 ≤ last
  t : R → R
  zero : t 0 = a
  final : t last = r
  mono : Monotone t
  deriv ⦃τ⦄ : τ ∈ Icc 0 last → UDeriv t (z₀ (t τ)).b τ

omit [World] in
private lemma clockReal {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℝ}
    (hp : ∀ t ∈ Icc a b, 0 < u t) (hc : ContinuousOn u (Icc a b)) :
    ∃ l, 0 ≤ l ∧ ∃ t : ℝ → ℝ, t 0 = a ∧ t l = b ∧ Monotone t ∧
      ∀ x ∈ Icc 0 l, HasDerivAt t (u (t x)) x := by
  have ci : ContinuousOn (fun x => (u x)⁻¹) (Icc a b) :=
    hc.inv₀ fun x hx => (hp x hx).ne'
  let w (x : ℝ) := (u (projIcc a b hab x))⁻¹
  have cw : Continuous w :=
    ci.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (projIcc a b hab x).property)
  obtain ⟨c, hc0, lower⟩ : ∃ c, 0 < c ∧ ∀ x, c ≤ w x := by
    obtain ⟨x, hx, he⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) ci
    exact ⟨_, inv_pos.mpr (hp x hx), fun y => he (projIcc a b hab y).property⟩
  let f (x : ℝ) := ∫ s in a..x, w s
  have fa : f a = 0 := intervalIntegral.integral_same
  have d (x) : HasDerivAt f (w x) x := (cw.integral_hasStrictDerivAt a x).hasDerivAt
  have pos x := hc0.trans_le (lower x)
  have mono := strictMono_of_hasDerivAt_pos d pos
  have df : Differentiable ℝ f := fun x => (d x).differentiableAt
  have inc {x y} (h : x ≤ y) : c * (y - x) ≤ f y - f x :=
    mul_sub_le_image_sub_of_le_deriv df (fun x => (lower x).trans_eq (d x).deriv.symm) h
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨d, hd, e⟩ : ∃ d, 0 ≤ d ∧ c * d = |y| :=
      ⟨_, div_nonneg (abs_nonneg _) hc0.le, mul_div_cancel₀ _ hc0.ne'⟩
    have h₁ := inc (sub_le_self a hd)
    have h₂ := inc (le_add_of_nonneg_right (a := a) hd)
    rw [sub_sub_cancel, e, fa, zero_sub] at h₁
    rw [add_sub_cancel_left, e, fa, sub_zero] at h₂
    exact intermediate_value_univ (a - d) (a + d) df.continuous
      ⟨le_of_neg_le_neg ((neg_le_abs _).trans h₁), (le_abs_self _).trans h₂⟩
  let e := mono.orderIsoOfSurjective f surj
  have ez : e.symm 0 = a := e.symm_apply_eq.mpr fa.symm
  have eb : e.symm (f b) = b := e.symm_apply_apply _
  refine ⟨f b, fa ▸ mono.monotone hab, e.symm, ez, eb, e.symm.monotone, ?_⟩
  intro x hx
  have h : e.symm x ∈ Icc a b :=
    ⟨ez ▸ e.symm.monotone hx.1, eb ▸ e.symm.monotone hx.2⟩
  have hw : (w (e.symm x))⁻¹ = u (e.symm x) := by
    unfold w; rw [inv_inv, projIcc_of_mem _ h]
  rw [← hw]
  exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (d _)
    (pos _).ne' (Filter.Eventually.of_forall e.apply_symm_apply)

private lemma clockUltra {a b : R} (hab : a ≤ b) {u : R → R}
    (hp : ∀ t ∈ Icc a b, 0 < u t) (hc : ∀ t ∈ Icc a b, UContinuousAt u t) :
    ∃ l, 0 ≤ l ∧ ∃ t : Ul (ℝ → ℝ), t 0 = a ∧ t l = b ∧
      (∀ x y, x ≤ y → t x ≤ t y) ∧
      ∀ x ∈ Icc 0 l, UDeriv t (u (t x)) x := by
  obtain ⟨u, rfl⟩ := (hc _ (left_mem_Icc.mpr hab)).1
  transfer [hab, hp, hc]
  intro hab hp hc
  obtain ⟨l, h, t, a, b, m, d⟩ := clockReal hab hp fun x hx =>
    (hc x hx).2.continuousWithinAt
  exact ⟨l, h, t, a, b, fun _ _ h => m h, fun x hx => ⟨trivial, d x hx⟩⟩

lemma clock (ha : a ∈ Icc 0 r) : Nonempty (L.Clock a) := by
  have i : Icc a r ⊆ Icc 0 r := Icc_subset_Icc_left ha.1
  obtain ⟨l, h, t, x, y, m, d⟩ := clockUltra ha.2
    (fun _ ht => L.b_pos (i ht)) (fun _ ht => (L.dq (i ht)).continuous.un)
  exact ⟨ha.1, l, h, t, x, y, fun _ _ g => m _ _ g, fun {_} => d _⟩

namespace Clock
variable {L} (c : L.Clock a)

abbrev I := Icc 0 c.last

lemma zero_mem : 0 ∈ c.I := ⟨le_rfl, c.nonneg⟩

lemma last_mem : c.last ∈ c.I := ⟨c.nonneg, le_rfl⟩

lemma maps {τ} (h : τ ∈ c.I) : c.t τ ∈ Icc 0 r :=
  ⟨c.start.trans (c.zero.ge.trans (c.mono h.1)), (c.mono h.2).trans c.final.le⟩

abbrev z (τ : R) := z₀ (c.t τ)
abbrev P (τ : R) := L.P (c.t τ)
abbrev F (τ : R) := L.F (c.t τ)

variable {τ : R}

lemma dt (h : τ ∈ c.I) : UDeriv c.t (c.z τ).b τ := c.deriv h

lemma dq (h : τ ∈ c.I) : UDeriv (fun s => (c.z s).q) (c.z τ).v τ :=
  (L.dq (c.maps h)).comp (c.dt h)

lemma dp (h : τ ∈ c.I) :
    UDeriv (fun s => (c.z s).p)
      ((c.z τ).b • ((-M.m) • field (c.z τ).q + c.P τ)) τ :=
  (L.dp (c.maps h)).comp (c.dt h)

lemma dx (h : τ ∈ c.I) : UDeriv (fun s => (c.z s).x) ((c.z τ).b • (c.z τ).y) τ :=
  (L.dx (c.maps h)).comp (c.dt h)

lemma dy (h : τ ∈ c.I) : UDeriv (fun s => (c.z s).y) ((c.z τ).b • c.F τ) τ :=
  (L.dy (c.maps h)).comp (c.dt h)

lemma b_pos (h : τ ∈ c.I) : 0 < (c.z τ).b := L.b_pos (c.maps h)

lemma db (h : τ ∈ c.I) : UDeriv (fun s => (c.z s).b) (c.z τ).vir τ := by
  refine ((c.dq h).un (un_pos_iff.mp (c.b_pos h))).congr ?_
  transfer [c.b_pos h]
  intro hp
  rw [real_inner_smul_right, mul_div_cancel_left₀ _ hp.ne']

lemma de (h : τ ∈ c.I) :
    UDeriv (fun s => (c.z s).e) ((c.z τ).e' (c.P τ)) τ := by
  refine (((c.dp h).un_sq.div (.const 2) (by trop)).sub
    ((UDeriv.const M.m).div (c.db h) (c.b_pos h).ne')).congr ?_
  rw [field_def]
  transfer [c.b_pos h]
  intro hp
  vector [hp.ne']

lemma dvir (h : τ ∈ c.I) :
    UDeriv (fun s => (c.z s).vir) ((c.z τ).vir' (c.P τ)) τ := by
  refine ((c.dq h).inn (c.dp h)).congr ?_
  rw [field_def]
  transfer [c.b_pos h]
  intro hp
  rename_i i
  vector [hp.ne', real_inner_self_eq_norm_sq (rep (c.z τ).q i),
    real_inner_self_eq_norm_sq (rep (c.z τ).p i)]

lemma dv (h : τ ∈ c.I) :
    UDeriv (fun s => (c.z s).v) ((c.z τ).v' (c.P τ)) τ := by
  refine ((c.db h).smul (c.dp h)).congr ?_
  rw [field_def]
  transfer [c.b_pos h]
  intro hp
  vector [hp.ne']

lemma dk (h : τ ∈ c.I) :
    UDeriv (fun s => (c.z s).k) ((c.z τ).k' (c.P τ)) τ := by
  have po := (UDeriv.const M.m).div (c.db h) (c.b_pos h).ne'
  refine (((c.dvir h).smul (c.dp h)).sub (((c.dp h).un_sq.sub po).smul (c.dq h))).congr ?_
  rw [field_def]
  transfer [c.b_pos h]
  intro hp
  vector [hp.ne']

end Clock
end Leg

/-! ### Comparing ordinary and regular durations -/

/-- Bounds for the binary at speed scale U. -/
structure Pair (z : Modes M) (U : R) : Prop where
  u : 0 < U
  bp : 0 < z.b
  b : z.b ≼₀ 1 / U²
  e : z.e ≼₀ U²

namespace Pair

variable {z : Modes M} {U : R} (g : Pair z U)
include g

lemma p : (un z.p)² ≼₀ z.b⁻¹ := by
  have h := g.e
  unfold Modes.e at h
  trop [h, g.bp, g.b]

lemma vir : z.vir² ≼₀ z.b := by
  unfold Modes.vir
  trop [g.p, g.bp]

lemma v : un z.v ≼₀ 1 / U := by
  unfold Modes.v
  trop [g.p, g.bp, g.b]

end Pair

namespace Leg.Clock

variable {z₀ : R → Modes M} {r a : R} {L : Leg z₀ r} (c : L.Clock a) {U τ : R}

/-- Easy half: ordinary span is controlled by regular span. -/
lemma forward (h : τ ∈ c.I) (g : ∀ x ∈ Icc 0 τ, Pair (c.z x) U) :
    c.t τ - c.t 0 ≼₀ τ / U² := by
  obtain ⟨x, hx, m⟩ := umvt_real c.t h.1
  rw [m (c.dt ⟨hx.1, hx.2.trans h.2⟩), sub_zero]
  trop [(g x hx).b]

/-- Lower bound too, cubic for short spans. Sample in first and last thirds.
Between samples, virial grows linearly up to error controlled by ordinary span. -/
lemma backward (h : τ ∈ c.I) (g : ∀ x ∈ Icc 0 τ, Pair (c.z x) U)
    (p : ∀ x ∈ Icc 0 τ, un (c.P x) ≼₀ U⁴) :
    τ * min (τ²) (1 / U²) ≼₀ c.t τ - c.t 0 := by
  have inc : Icc 0 τ ⊆ c.I := Icc_subset_Icc_right h.2
  have span {x y} (hx : 0 ≤ x) (hy : y ≤ τ) (l : x ≤ y) :
      c.t y - c.t x ≼₀ c.t τ - c.t 0 := by
    trop [sub_le_sub (c.mono hy) (c.mono hx), sub_nonneg.mpr (c.mono l)]
  have sample {a b} (ha : 0 ≤ a) (hb : b ≤ τ) (e : b - a = τ / 3) :
      ∃ x ∈ Icc a b, τ * (c.z x).vir² ≼₀ c.t τ - c.t 0 := by
    have l : a ≤ b := sub_nonneg.mp (by rw [e]; trop [h.1])
    obtain ⟨x, hx, m⟩ := umvt_real c.t l
    have ix := Icc_subset_Icc ha hb hx
    exact ⟨x, hx, by trop [e, m (c.dt (inc ix)), (g x ix).vir, span ha hb l]⟩
  have l₁ : τ / 3 ≤ τ := div_le_self h.1 (by norm_num)
  obtain ⟨x, hx, vx⟩ := sample le_rfl l₁ (sub_zero _)
  obtain ⟨y, hy, vy⟩ := sample (sub_nonneg.mpr l₁) le_rfl (sub_sub_cancel ..)
  have sep : τ / 3 ≤ y - x := by
    refine le_trans ?_ (sub_le_sub hy.1 hx.2)
    exact le_of_eq (by transfer; vector)
  have l : x ≤ y := sub_nonneg.mp (le_trans (by trop [h.1]) sep)
  obtain ⟨z, hz, m⟩ := umvt_real_ratio (fun s => (c.z s).vir - s * M.m) c.t l
  have iz := Icc_subset_Icc hx.1 hy.2 hz
  have hz' := inc iz
  have d : UDeriv (fun s => s * M.m) M.m z :=
    (UDeriv.id.smul_const M.m).congr (one_smul ..)
  specialize m ((c.dvir hz').sub d) (c.dt hz')
  rw [sub_sub_sub_comm, ← sub_mul, Modes.vir', add_sub_cancel_left] at m
  have gz := g z iz
  have err : 2 * (c.z z).e + inn (c.z z).q (c.P z) ≼₀ U² := by
    trop [gz.e, gz.b, p z iz]
  have diff : ((c.z y).vir - (c.z x).vir) - (y - x) * M.m ≼₀ (c.t τ - c.t 0) * U² := by
    trop [err, m, gz.bp, span hx.1 hy.2 l]
  trop [diff, vx, vy, sep, h.1]

end Leg.Clock

/-!
### Two-point estimates

`Twin` records the size of a (scalar or vector) quantity at two
points and controls the change. This minor bookkeeping device will
help difference the triple equations. In particular we get a
two-point estimate for tidal terms, algebraically.
-/

section
variable {F : Type*} [NormedAddCommGroup F]

private lemma smul_diff [NormedSpace ℝ F] (a b : R) (x y : Ul F) :
    a • x - b • y = (a - b) • x + b • (x - y) := by
  transfer; vector

/-- Quantities `x,y` with size `s` and discrepancy of size `ε*s`. -/
structure Twin (ε s : R) (x y : Ul F) : Prop where
  left : un x ≼₀ s
  right : un y ≼₀ s
  delta : un (x - y) ≼₀ ε * s

namespace Twin

variable {ε s t : R} {x y x' y' : Ul F} {a b : R}

lemma resize (h : Twin ε s x y) (hst : s ≼₀ t) : Twin ε t x y :=
  ⟨h.left.trans hst, h.right.trans hst, h.delta.trans ((Gauge.LE.refl ..).mul hst)⟩

lemma fixed (hx : un x ≼₀ s) : Twin ε s x x :=
  ⟨hx, hx, by rw [sub_self, un_zero]; exact Gauge.zero_le ..⟩

lemma add (h : Twin ε s x y) (h' : Twin ε s x' y') :
    Twin ε s (x + x') (y + y') := by
  refine ⟨by trop [h.left, h'.left], by trop [h.right, h'.right], ?_⟩
  rw [add_sub_add_comm]
  trop [h.delta, h'.delta]

lemma neg (h : Twin ε s x y) : Twin ε s (-x) (-y) := by
  constructor
  · rw [un_neg]; exact h.left
  · rw [un_neg]; exact h.right
  · rw [← neg_sub', un_neg]
    exact h.delta

lemma sub (h : Twin ε s x y) (h' : Twin ε s x' y') :
    Twin ε s (x - x') (y - y') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma smul [NormedSpace ℝ F] (h : Twin ε s a b) (h' : Twin ε t x y) :
    Twin ε (s * t) (a • x) (b • y) := by
  refine ⟨by trop [h.left, h'.left], by trop [h.right, h'.right], ?_⟩
  rw [smul_diff]
  trop [h.delta, h'.left, h.right, h'.delta]

lemma mul {c d : R} (h : Twin ε s a b) (h' : Twin ε t c d) :
    Twin ε (s * t) (a * c) (b * d) :=
  h.smul h'

lemma sq (h : Twin ε s a b) : Twin ε (s²) (a²) (b²) := by
  simp only [pow_two]; exact h.mul h

lemma cube (h : Twin ε s a b) : Twin ε (s³) (a³) (b³) := by
  simp only [pow_succ _ 2]; exact h.sq.mul h

lemma inv (h : Twin ε s a b) (ha : s ≼₀ a) (hb : s ≼₀ b) :
    Twin ε s⁻¹ a⁻¹ b⁻¹ := by
  by_cases hs : s = 0
  · have za : a = 0 := by trop [h.left, hs]
    have zb : b = 0 := by trop [h.right, hs]
    rw [za, zb, inv_zero]
    exact fixed (by trop)
  refine ⟨by trop [ha, hs], by trop [hb, hs], ?_⟩
  rw [inv_sub_inv' (ha.ne_zero hs) (hb.ne_zero hs), ← neg_sub a]
  trop [hs, h.delta, ha, hb]

lemma norm (h : Twin ε s x y) : Twin ε s (un x) (un y) := by
  exact ⟨by trop [h.left], by trop [h.right], by trop [h.delta, un_abs_sub_le x y]⟩

lemma inner [InnerProductSpace ℝ F] (h : Twin ε s x y) (h' : Twin ε t x' y') :
    Twin ε (s * t) (inn x x') (inn y y') := by
  refine ⟨by trop [h.left, h'.left], by trop [h.right, h'.right], ?_⟩
  have e : inn x x' - inn y y' = inn (x - y) x' + inn y (x' - y') := by
    transfer
    rw [inner_sub_left, inner_sub_right, sub_add_sub_cancel]
  rw [e]
  trop [h.delta, h'.left, h.right, h'.delta]

lemma fixed_scalar (ha : a ≼₀ s) : Twin ε s a a := fixed (by trop [ha])

lemma csmul [NormedSpace ℝ F] (h : Twin ε s x y) (a : R) (ha : a ≼₀ 1) :
    Twin ε s (a • x) (a • y) := by
  simpa only [one_mul] using (fixed_scalar ha).smul h

lemma cmul (h : Twin ε s a b) (c : R) (hc : c ≼₀ 1) :
    Twin ε s (c * a) (c * b) :=
  h.csmul c hc

end Twin

/-! ### Newtonian field and tide -/

variable {d : ℕ} {x y x' y' : Ul (V d)} {ε s : R}

lemma Twin.gravity (h : Twin ε s x y) (hx : s ≼₀ un x) (hy : s ≼₀ un y) :
    Twin ε (1 / s²) (field x) (field y) := by
  rw [field_def, field_def]
  exact ((h.norm.cube.inv (by trop [hx]) (by trop [hy])).smul h).resize (by trop)

private lemma field_diff {x y : Ul (V d)} (hx : 0 < un x) (hy : 0 < un y) :
    field x - field y =
      ((un x)³)⁻¹ • (x - y) -
        (((un x)³)⁻¹ *
          (inn (x - y) (x + y) * (un x + un y)⁻¹ *
            ((un x)² + un x * un y + (un y)²))) • field y := by
  rw [field_def, field_def]
  transfer [hx, hy]
  intro hx hy
  rename_i i
  vector [hx, hy, add_pos hx hy, real_inner_self_eq_norm_sq (rep x i),
    real_inner_self_eq_norm_sq (rep y i)]

/-- Double-difference estimate. -/
lemma Twin.tidal {r : R} (h : Twin ε s x x') (k : Twin ε s y y')
    (diff : Twin ε r (x - y) (x' - y')) (hs : s ≠ 0)
    (hx : s ≼₀ un x) (hy : s ≼₀ un y) (hx' : s ≼₀ un x') (hy' : s ≼₀ un y') :
    Twin ε (r / s³) (field x - field y) (field x' - field y') := by
  rw [field_diff (by trop [hs, hx]) (by trop [hs, hy]),
    field_diff (by trop [hs, hx']) (by trop [hs, hy'])]
  have u := h.norm.cube.inv (by trop [hx]) (by trop [hx'])
  have d := (h.norm.add k.norm).inv (by trop [hx]) (by trop [hx'])
  have p := (h.norm.sq.add ((h.norm.mul k.norm).resize (by trop))).add k.norm.sq
  exact ((u.smul diff).resize (by trop)).sub
    (((u.mul (((diff.inner (h.add k)).mul d).mul p)).smul (k.gravity hy hy')).resize (by trop))

lemma Modes.x₁_sub_x₂ (z : Modes M) : z.x₁ - z.x₂ = -z.q := by
  transfer
  vector [add_pos M.ha M.hb]

private lemma twin_fields {z z' : Modes M} {r : R}
    (q : Twin ε r z.q z'.q) (x : Twin ε s z.x z'.x) (rs : r ≼₀ s) (hs : s ≠ 0)
    (hz₁ : s ≼₀ un z.x₁) (hz₂ : s ≼₀ un z.x₂)
    (hz₁' : s ≼₀ un z'.x₁) (hz₂' : s ≼₀ un z'.x₂) :
    Twin ε (r / s³) z.tide z'.tide ∧ Twin ε (1 / s²) z.force z'.force := by
  have x₁ : Twin ε s z.x₁ z'.x₁ := x.sub ((q.csmul _ (by trop)).resize rs)
  have x₂ : Twin ε s z.x₂ z'.x₂ := x.add ((q.csmul _ (by trop)).resize rs)
  have dx : Twin ε r (z.x₁ - z.x₂) (z'.x₁ - z'.x₂) := by
    rw [Modes.x₁_sub_x₂, Modes.x₁_sub_x₂]
    exact q.neg
  constructor
  · exact (x₁.tidal x₂ dx hs hz₁ hz₂ hz₁' hz₂').csmul _ (by trop)
  · have t := ((x₁.gravity hz₁ hz₁').csmul M.α (by trop)).add
      ((x₂.gravity hz₂ hz₂').csmul M.β (by trop))
    exact t.csmul _ (by trop)

private lemma fields (z : Modes M) {r : R}
    (q : z.b ≼₀ r) (x : un z.x ≼₀ s) (rs : r ≼₀ s) (hs : s ≠ 0)
    (hz₁ : s ≼₀ un z.x₁) (hz₂ : s ≼₀ un z.x₂) :
    un z.tide ≼₀ r / s³ ∧ un z.force ≼₀ 1 / s² := by
  have h := twin_fields (ε := 0) (z := z) (z' := z) (.fixed q) (.fixed x) rs hs hz₁ hz₂ hz₁ hz₂
  exact ⟨h.1.left, h.2.left⟩

end

/-! ### Discrepancy bounds -/

/-- Componentwise bounds coming from `gap ≼₀ A`. -/
structure Close (z w : Modes M) (U S A : R) : Prop where
  q : un (z.q - w.q) ≼₀ A * S / U²
  v : un (z.v - w.v) ≼₀ A * S / U
  x : un (z.x - w.x) ≼₀ A * S² / U²
  y : un (z.y - w.y) ≼₀ A * S * U
  e : z.e - w.e ≼₀ A * U²
  k : un (z.k - w.k) ≼₀ A

variable {z w : Modes M} {U S A : R}

lemma Modes.gap_nonneg (z w : Modes M) (U S : R) : 0 ≤ z.gap w U S :=
  ((un_nonneg _).trans (le_max_right ..)).trans
    ((le_max_right ..).trans (le_max_right ..))

lemma Modes.gap_self (z : Modes M) (U S : R) : z.gap z U S = 0 := by
  simp only [gap, sub_self, un_zero, mul_zero, zero_div, abs_zero, max_self]

lemma close_of_gap (u : 0 < U) (s : 0 < S) (h : z.gap w U S ≼₀ A) : Close z w U S A := by
  unfold Modes.gap at h
  constructor <;> trop [u, s, h]

lemma Close.gap (c : Close z w U S A) : z.gap w U S ≼₀ A := by
  obtain ⟨q, v, x, y, e, k⟩ := c
  unfold Modes.gap
  trop [q, v, x, y, e, k]

/-! ### Size assumptions for regular comparison -/

/-- Distances from third body are of order d. -/
structure Far (z : Modes M) (d : R) : Prop where
  pos : 0 < d
  fst : un z.x₁ ≍₀ d
  snd : un z.x₂ ≍₀ d

/-- Perturbation corresponding to a fourth body at distance ≳ r. -/
structure Remote (z : Modes M) (P F : E) (r : R) : Prop where
  tide : un (P - z.tide) ≼₀ z.b / r³
  force : un (F - z.force) ≼₀ 1 / r²

/-- U speed scale, S exterior size in U-units. -/
structure Tame (z : Modes M) (U S : R) : Prop extends Pair z U, Far z (S / U²) where
  big : 1 ≼₀ S
  y : un z.y ≼₀ U
  neg : 1 ≺₀ S → z.e < 0 ∧ U² ≼₀ z.e

/-- Plus control of perturbation at distance L in U-units. -/
structure Safe (z : Modes M) (P F : E) (U S L : R) : Prop extends Tame z U S where
  ell : 0 < L
  size : S ≼₀ L
  remote : Remote z P F (L / U²)

variable {d r L : R} {P F : E}

lemma Remote.shrink (g : Remote z P F r) {r' : R} (p : r' ≠ 0) (h : r' ≼₀ r) :
    Remote z P F r' :=
  ⟨by trop [g.tide, p, h], by trop [g.force, p, h]⟩

namespace Far
variable (g : Far z d)
include g

lemma binary : z.b ≼₀ d := by
  trop [congrArg un z.x₁_sub_x₂, g.fst, g.snd]

lemma x : un z.x ≼₀ d := by
  have h := g.fst
  unfold Modes.x₁ at h
  trop [h, g.binary]

lemma diam : z.ρ ≍₀ d := by
  unfold Modes.ρ
  trop [g.fst, g.snd, g.binary]

lemma gravity (rem : Remote z P F r) (size : d ≼₀ r) :
    un P ≼₀ z.b / d³ ∧ un F ≼₀ 1 / d² := by
  have p := g.pos.ne'
  have h := fields z (Gauge.LE.refl ..) g.x g.binary p g.fst.2 g.snd.2
  exact ⟨by trop [h.1, rem.tide, p, size], by trop [h.2, rem.force, p, size]⟩

lemma resize {d' : R} (p : 0 < d') (h : d ≍₀ d') : Far z d' :=
  ⟨p, g.fst.trans h, g.snd.trans h⟩

end Far

lemma Tame.s (g : Tame z U S) : 0 < S := by trop [g.pos]

lemma Tame.params (g : Tame z U S) : 0 < U ∧ 0 < S ∧ 1 ≼₀ S := ⟨g.u, g.s, g.big⟩

namespace Safe

variable (g : Safe z P F U S L)
include g

lemma fields : un P ≼₀ U⁴ / S³ ∧ un F ≼₀ U⁴ / S² := by
  have h := g.gravity g.remote (by trop [g.size])
  exact ⟨by trop [h.1, g.b, g.u], by trop [h.2]⟩

private lemma tide : un (P - z.tide) ≼₀ U⁴ / L³ := by
  trop [g.remote.tide, g.b]

private lemma force : un (F - z.force) ≼₀ U⁴ / L² := by
  trop [g.remote.force]

private lemma e' : z.e' P ≼₀ U³ / S³ := by
  unfold Modes.e'
  trop [g.v, g.fields.1]

end Safe

end -- public section

variable [World] {M : Three} {z w : Modes M}
variable {U S L A : R} {P F : E}

/-! ### Pointwise estimates -/

/-- A pair of states with controlled discrepancy. -/
structure Frame (z w : Modes M) (P P' F F' : E) (U S L A : R) : Prop where
  l : Safe z P F U S L
  r : Safe w P' F' U S L
  a : 0 < A
  close : Close z w U S A

namespace Frame

variable {P' F' : E} {δ : R} (g : Frame z w P P' F F' U S L A)
include g

lemma q (h : A * S ≼₀ δ) : Twin δ (1 / U²) z.q w.q :=
  ⟨g.l.b, g.r.b, by trop [g.close.q, h]⟩

lemma v (h : A * S ≼₀ δ) : Twin δ (1 / U) z.v w.v :=
  ⟨g.l.v, g.r.v, by trop [g.close.v, h]⟩

lemma fields (h : A * S ≼₀ δ) :
    Twin δ ((1 / U²) / (S / U²)³) z.tide w.tide ∧ Twin δ (1 / (S / U²)²) z.force w.force := by
  have x : Twin δ (S / U²) z.x w.x := ⟨g.l.x, g.r.x, by trop [g.close.x, h]⟩
  exact twin_fields (g.q h) x (by trop [g.l.big]) g.l.pos.ne'
    g.l.fst.2 g.l.snd.2 g.r.fst.2 g.r.snd.2

lemma binary (h : A * S ≼₀ δ) (j : (S / L)³ ≼₀ δ) : Twin δ (U⁴ / S³) P P' := by
  refine ⟨g.l.fields.1, g.r.fields.1, ?_⟩
  rw [← sub_add_sub_cancel P z.tide P', ← sub_sub_sub_cancel_right z.tide P' w.tide]
  trop [g.l.tide, g.r.tide, (fields g h).1.delta, j, g.l.s]

lemma outer (h : A * S ≼₀ δ) (j : (S / L)² ≼₀ δ) : Twin δ (U⁴ / S²) F F' := by
  refine ⟨g.l.fields.2, g.r.fields.2, ?_⟩
  rw [← sub_add_sub_cancel F z.force F', ← sub_sub_sub_cancel_right z.force F' w.force]
  trop [g.l.force, g.r.force, (fields g h).2.delta, j, g.l.s]

lemma y' : un (z.b • F - w.b • F') ≼₀ U² * (A / S + 1 / L²) := by
  have h : A * S ≼₀ A * S + (S / L)² := by trop [g.a, g.l.s]
  have b : Twin _ _ z.b w.b := (g.q h).norm
  have d := (b.smul (g.outer h (by trop [g.a, g.l.s]))).delta
  trop [d, g.l.s, g.a]

lemma regular :
    un (z.kick P - w.kick P') ≼₀ A / S² + 1 / L³ ∧
    un (z.e' P - w.e' P') ≼₀ U³ * (A / S² + 1 / L³) ∧
    un (z.k' P - w.k' P') ≼₀ U * (A / S² + 1 / L³) := by
  have h : A * S ≼₀ S³ * (A / S² + 1 / L³) := by trop [g.l.s, g.l.ell, g.a]
  have q := g.q h
  have v := g.v h
  have p := g.binary h (by trop [g.l.s, g.l.ell, g.a])
  have kick : Twin _ _ (z.kick P) (w.kick P') := q.norm.sq.smul p
  have e : Twin _ _ (z.e' P) (w.e' P') := v.inner p
  have k : Twin _ _ (z.k' P) (w.k' P') :=
    (((q.inner p).smul v).add (((q.inner v).smul p).resize (by trop))).sub
      (((e.cmul 2 (by trop)).smul q).resize (by trop))
  exact ⟨kick.delta.trans (by trop), e.delta.trans (by trop), k.delta.trans (by trop)⟩

end Frame

/-- Energy form for the oscillator difference. -/
def osc (z w : Modes M) := (un (z.v - w.v))² - (2 * z.e) * (un (z.q - w.q))²

def osc' (z w : Modes M) (P P' : E) :=
  2 * inn (z.v - w.v)
      ((2 * (z.e - w.e)) • w.q + (z.k - w.k) + (z.kick P - w.kick P')) -
    (2 * z.e' P) * (un (z.q - w.q))²

variable {z₁ z₂ : R → Modes M} {r₁ r₂ t₁ t₂ : R}
variable {B : Leg z₁ r₁} {C : Leg z₂ r₂} {a : B.Clock t₁} {b : C.Clock t₂} {τ : R}

lemma dosc (h : τ ∈ a.I) (j : τ ∈ b.I) :
    UDeriv (fun s => osc (a.z s) (b.z s))
      (osc' (a.z τ) (b.z τ) (a.P τ) (b.P τ)) τ := by
  have aux (e f g : R) (p q v k l m n : E) :
      2 * inn v ((2 * e) • p + k + m - ((2 * f) • q + l + n)) -
        ((2 * g) * (un (p - q))² + (2 * e) * (2 * inn (p - q) v)) =
      2 * inn v ((2 * (e - f)) • q + (k - l) + (m - n)) - (2 * g) * (un (p - q))² := by
    transfer
    vector
  exact ((((a.dv h).sub (b.dv j)).un_sq).sub
    (((a.de h).const_smul 2).mul ((a.dq h).sub (b.dq j)).un_sq)).congr (aux ..)

/-! ### Comparison in regular time

For exterior size S = H + U τ (in U units), compare two safe
legs up to τ. We want the initial discrepancy plus `1/L²`
to control final discrepancy. Assume H is large or total regular
time is tiny in U units. (In particular one can use this on a block
of essentially constant S for regular time `≺₀ H/U`.)

Here is the bootstrap improvement at τ: suppose a bound A holds up
to now, the initial discrepancy is small compared with A, as is `1/L²`.
First use the regular equations for e and k to gain smallness
there; then the oscillator energy for q and v (coercive if S is large).
Also use the y equation, and finally x. This will show discrepancy
small compared with A, so one can argue by maximum discrepancy. -/

structure Boot (a : B.Clock t₁) (b : C.Clock t₂) (U L A : R) (s : R → R) (τ : R) : Prop where
  left : τ ∈ a.I
  right : τ ∈ b.I
  scale (t) : s t = s 0 + U * t
  span : 1 ≺₀ s 0 ∨ U * τ ≺₀ 1
  tiny : (a.z 0).gap (b.z 0) U (s 0) ≺₀ A
  slack : 1 / L² ≺₀ A
  control ⦃t⦄ : t ∈ Icc 0 τ →
    Frame (a.z t) (b.z t) (a.P t) (b.P t) (a.F t) (b.F t) U (s t) L A

namespace Boot

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma small (f : R → Ul X) {r : R} (h : 0 ≤ τ) (ini : un (f 0) ≺₀ r)
    (d : ∀ t ∈ Icc 0 τ, ∃ v, UDeriv f v t ∧ τ * un v ≺₀ r) : un (f τ) ≺₀ r := by
  obtain ⟨t, ht, m⟩ := umvt_id f h
  obtain ⟨v, dv, hg⟩ := d t ht
  trop [ini, m dv, hg]

variable {s : R → R} {t : R} (g : Boot a b U L A s τ)
include g

lemma frame :
    Frame (a.z τ) (b.z τ) (a.P τ) (b.P τ) (a.F τ) (b.F τ) U (s τ) L A :=
  g.control ⟨g.left.1, le_rfl⟩

lemma cut (h : t ∈ Icc 0 τ) : Boot a b U L A s t := {g with
  left := ⟨h.1, h.2.trans g.left.2⟩
  right := ⟨h.1, h.2.trans g.right.2⟩
  span := by trop [g.span, h.1, h.2]
  control := fun _ ht => g.control ⟨ht.1, ht.2.trans h.2⟩
}

lemma start : Boot a b U L A s 0 := g.cut ⟨le_rfl, g.left.1⟩

lemma ini : Close (a.z 0) (b.z 0) U (s 0) ((a.z 0).gap (b.z 0) U (s 0)) :=
  close_of_gap g.start.frame.l.u g.start.frame.l.s (Gauge.LE.refl ..)

lemma span' :
    0 < U ∧ s 0 ≼₀ s τ ∧ U * τ ≼₀ s τ ∧ U * τ ≺₀ s 0 * s τ := by
  trop [g.scale τ, g.span, g.left.1, g.start.frame.l.params]

lemma scales (h : t ∈ Icc 0 τ) :
    1 ≼₀ s t ∧ s t ≼₀ s τ ∧ U * τ ≺₀ s t * s τ := by
  trop [g.scale t, g.span', h.1, h.2, g.start.frame.l.params]

/-- Integrate the e and k discrepancy estimates using
`∫ U/(H+Ut)² dt = -1/(H+Ut)` and the span assumption. -/
lemma weighted (f : R → Ul X) {r : R} (ini : un (f 0) ≺₀ A * r)
    (d : ∀ t ∈ Icc 0 τ, ∃ v, UDeriv f v t ∧ un v ≼₀ r * U * (A / (s t)² + 1 / L³)) :
    un (f τ) ≺₀ A * r := by
  obtain ⟨t, ht, m⟩ := umvt f (fun t => (U / L³) * t - A / s t) g.left.1
  obtain ⟨v, dv, vb⟩ := d t ht
  have lin (c : R) : UDeriv (fun t => c * t) c t :=
    (UDeriv.id.const_smul c).congr (mul_one _)
  have ds : UDeriv s U t := by
    rw [funext g.scale]
    exact ((UDeriv.const _).add (lin U)).congr (zero_add _)
  specialize m dv ((lin _).sub ((UDeriv.const A).div ds (g.cut ht).frame.l.s.ne'))
  rw [zero_mul, zero_sub, neg_div, sub_neg_eq_add] at m
  have der : U / L³ + A * U / (s t)² = U * (A / (s t)² + 1 / L³) := by
    rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one, mul_comm A, add_comm]
  rw [der, sub_sub_sub_comm, mul_zero, sub_zero] at m
  have step : A / s τ - A / s 0 ≺₀ A := by
    rw [div_sub_div _ _ g.frame.l.s.ne' g.start.frame.l.s.ne', mul_comm (s τ) A, ← mul_sub]
    have : s 0 - s τ = -(U * τ) := by rw [g.scale τ, ← sub_sub, sub_self, zero_sub]
    trop [this, g.span', g.frame.a]
  have delta : (U / L³) * τ - (A / s τ - A / s 0) ≺₀ A := by
    trop [step, g.span', g.slack, g.frame.l.size]
  have pos : 0 < U * (A / (s t)² + 1 / L³) := by trop [g.frame.l.ell, g.frame.a, g.frame.l.u]
  trop [ini, m, vb, delta, pos]

lemma e : un ((a.z τ).e - (b.z τ).e) ≺₀ A * U² := by
  refine g.weighted (fun t => (a.z t).e - (b.z t).e) ?_ ?_
  · trop [g.ini.e, g.tiny, g.frame.l.u]
  intro t ht
  have f := g.cut ht
  exact ⟨_, (a.de f.left).sub (b.de f.right), f.frame.regular.2.1.trans (by trop)⟩

lemma k : un ((a.z τ).k - (b.z τ).k) ≺₀ A := by
  rw [← mul_one A]
  refine g.weighted (fun t => (a.z t).k - (b.z t).k) ?_ ?_
  · trop [g.ini.k, g.tiny]
  intro t ht
  have f := g.cut ht
  rw [one_mul]
  exact ⟨_, (a.dk f.left).sub (b.dk f.right), f.frame.regular.2.2⟩

lemma y : un ((a.z τ).y - (b.z τ).y) ≺₀ A * s τ * U := by
  refine small (fun t => (a.z t).y - (b.z t).y) g.left.1 ?_ ?_
  · trop [g.ini.y, g.tiny, g.span']
  intro t ht
  have f := g.cut ht
  exact ⟨_, (a.dy f.left).sub (b.dy f.right), by
    trop [f.frame.y', g.span', g.scales ht, g.slack]⟩

lemma energy : un (osc (a.z τ) (b.z τ)) ≺₀ (A * s τ / U)² := by
  refine small (fun t => osc (a.z t) (b.z t)) g.left.1 ?_ ?_
  · unfold osc
    trop [g.ini.v, g.ini.q, g.start.frame.l.e, g.span', g.tiny]
  intro t ht
  have f := g.cut ht
  refine ⟨_, dosc f.left f.right, ?_⟩
  have kick : un ((a.z t).kick (a.P t) - (b.z t).kick (b.P t)) * (τ * U) ≺₀ A * s τ := by
    trop [f.frame.regular.1, g.slack, g.scales ht, f.frame.l.size]
  unfold osc'
  trop [kick, f.e, f.k, f.frame.l.e', f.frame.r.b, f.frame.close.v, f.frame.close.q,
    g.span', g.scales ht]

lemma q : un ((a.z τ).q - (b.z τ).q) ≺₀ A * s τ / U² := by
  by_cases big : 1 ≺₀ s τ
  · have h := g.energy
    unfold osc at h
    trop [h, g.frame.l.neg big]
  refine small (fun t => (a.z t).q - (b.z t).q) g.left.1 ?_ ?_
  · trop [g.ini.q, g.span', g.tiny]
  intro t ht
  have f := g.cut ht
  refine ⟨_, (a.dq f.left).sub (b.dq f.right), ?_⟩
  trop [f.frame.close.v, g.scales ht, big, g.span', g.frame.a]

lemma v : un ((a.z τ).v - (b.z τ).v) ≺₀ A * s τ / U := by
  have h := g.energy
  unfold osc at h
  trop [h, g.q, g.frame.l.e]

lemma x : un ((a.z τ).x - (b.z τ).x) ≺₀ A * (s τ)² / U² := by
  refine small (fun t => (a.z t).x - (b.z t).x) g.left.1 ?_ ?_
  · trop [g.ini.x, g.span', g.tiny]
  intro t ht
  have f := g.cut ht
  refine ⟨_, (a.dx f.left).sub (b.dx f.right), ?_⟩
  rw [smul_diff]
  have db : |(a.z t).b - (b.z t).b| ≤ un ((a.z t).q - (b.z t).q) := un_abs_sub_le ..
  trop [f.q, db, f.frame.l.y, f.frame.r.b, f.y, g.scales ht, g.span']

lemma improve : (a.z τ).gap (b.z τ) U (s τ) ≺₀ A := by
  unfold Modes.gap
  trop [g.q, g.v, g.e, g.k, g.y, g.x]

end Boot

lemma continuity_gap {s : R → R} (h : τ ∈ a.I) (j : τ ∈ b.I)
    (u : U ≠ 0) (cs : UContinuousAt s τ) (ne : s τ ≠ 0) :
    UContinuousAt (fun t => (a.z t).gap (b.z t) U (s t)) τ := by
  have mx {f g : R → R} (hf : UContinuousAt f τ) (hg : UContinuousAt g τ) :
      UContinuousAt (fun t => max (f t) (g t)) τ := by
    obtain ⟨_, rfl⟩ := hf.1
    obtain ⟨_, rfl⟩ := hg.1
    transfer [hf.2, hg.2]
    exact fun hf hg => ⟨trivial, hf.max hg⟩
  have q := ((a.dq h).sub (b.dq j)).continuous.un
  have v := ((a.dv h).sub (b.dv j)).continuous.un
  have x := ((a.dx h).sub (b.dx j)).continuous.un
  have y := ((a.dy h).sub (b.dy j)).continuous.un
  have e := ((a.de h).sub (b.de j)).continuous.un
  simp only [un_real] at e
  have k := ((a.dk h).sub (b.dk j)).continuous.un
  have c : UContinuousAt (fun _ => U) τ := .const _
  exact mx (mx (((c.pow 2).mul q).div cs ne) ((c.mul v).div cs ne))
    (mx (mx (((c.pow 2).mul x).div (cs.pow 2) (pow_ne_zero _ ne))
      (y.div (c.mul cs) (mul_ne_zero u ne)))
      (mx (e.div (c.pow 2) (pow_ne_zero _ u)) k))

/-- Stability estimate in regular time. Exterior size in U-units must be
comparable to `H + U*t`. -/
public lemma stability {H : R} (h : τ ∈ a.I) (j : τ ∈ b.I)
    (l : ∀ t ∈ Icc 0 τ, Safe (a.z t) (a.P t) (a.F t) U (H + U * t) L)
    (r : ∀ t ∈ Icc 0 τ, Safe (b.z t) (b.P t) (b.F t) U (H + U * t) L)
    (span : 1 ≺₀ H ∨ U * τ ≺₀ 1) :
    (a.z τ).gap (b.z τ) U (H + U * τ) ≼₀ (a.z 0).gap (b.z 0) U H + 1 / L² := by
  let s t := H + U * t
  have sz : s 0 = H := by simp only [s, mul_zero, add_zero]
  let f t := (a.z t).gap (b.z t) U (s t)
  have nn t : 0 ≤ f t := Modes.gap_nonneg ..
  have ia : Icc 0 τ ⊆ a.I := Icc_subset_Icc_right h.2
  have ib : Icc 0 τ ⊆ b.I := Icc_subset_Icc_right j.2
  have c t (ht : t ∈ Icc 0 τ) : UContinuousAt f t := continuity_gap
    (ia ht) (ib ht) (l t ht).u.ne'
    ((UContinuousAt.const H).add ((UContinuousAt.const U).mul .id))
    (l t ht).s.ne'
  obtain ⟨t, ht, mx⟩ := umaxOn h.1 c
  have bd x (hx : x ∈ Icc 0 τ) : f x ≼₀ f t := by trop [mx x hx, nn x]
  conv_rhs => rw [← sz]
  change f τ ≼₀ f 0 + 1 / L²
  refine (bd _ ⟨h.1, le_rfl⟩).trans (Gauge.not_lt.mp fun large => ?_)
  have pos : 0 < f t := by trop [large, nn t]
  have tiny : f 0 ≺₀ f t := by trop [large, nn 0]
  have g : Boot a b U L (f t) s τ := {
    left := h
    right := j
    scale := fun x => by rw [sz]
    span := by rwa [sz]
    tiny := tiny
    slack := by trop [large, nn 0]
    control := fun {x} hx => ⟨l x hx, r x hx, pos,
      close_of_gap (l x hx).u (l x hx).s (bd x hx)⟩
  }
  have : f t ≺₀ f t := (g.cut ht).improve
  trop [this]

end OAI.MathematicalPhysics.NewtonianGravity.One.Four
