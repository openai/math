module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup.Increment

/-!
# Predictor loss and cross-scale comparison

At probe targets T and scale c the loss is a quadratic on a shadow
predictor S, minus the Lovász payment net of tax. The constant term
uses the **blended targets** (shrink endpoints towards root). Common
budget and Young give nonnegativity.

The key maneuver compares losses after blending: one can take the same
scale, or step to the neighboring larger scale. Both comparisons use
the same blend. Thus consecutive predictors of low loss become close
after blending, by strong convexity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal

open BSD.P2 BSD.P2.SimpleScore
open Filter hiding map_inf map_sup map_top map_bot
open scoped Topology

namespace Setup

variable (s : Setup)

section
variable {L : Type*} [Lattice L] [BoundedOrder L]

def Box (z) (X : SimpleScore L) := 0 ≤ X ∧ X ≤ const z

def blend (X Y : SimpleScore L) := X.scale s.r + Y.scale s.θ

lemma scale_nonneg {X : SimpleScore L} (h : 0 ≤ X) (z) : 0 ≤ X.scale z := by
  simpa using scale_mono z h

lemma affine_nonneg {X Y : SimpleScore L} (h : 0 ≤ X) (h' : 0 ≤ Y) (u v) :
    0 ≤ X.scale u + Y.scale v := by
  simpa using add_mono (scale_nonneg h u) (scale_nonneg h' v)

lemma blend_mono {X Y X' Y' : SimpleScore L} (h : X ≤ X') (k : Y ≤ Y') :
    s.blend X Y ≤ s.blend X' Y' :=
  add_mono (scale_mono _ h) (scale_mono _ k)

variable [IsModularLattice L]

lemma blend_self (X : SimpleScore L) : s.blend X X = X := by
  rw [blend, ←scale_add_scalar _ s.r_pos.le s.θ_pos.le, s.rθ, SimpleScore.scale_one]

lemma blend_box {X Y : SimpleScore L} {z} (h : Box z X) (k : Box z Y) :
    Box z (s.blend X Y) :=
  ⟨affine_nonneg h.1 k.1 _ _, (s.blend_mono h.2 k.2).trans (s.blend_self _).le⟩
end

abbrev Targets := Option s.I → SimpleScore s.probe.L

def Bounded (T : s.Targets) := ∀ l, Box s.M (T l)

def W (T : s.Targets) : s.Targets :=
  fun l => s.blend (T l) (T none)

@[simp] lemma W_root (T) : s.W T none = T none := s.blend_self _

lemma boundedG : s.Bounded s.G := fun l => ⟨s.G_nonneg l, s.G_hi l⟩

variable {s}

lemma boundedW {T} (h : s.Bounded T) : s.Bounded (s.W T) :=
  fun l => s.blend_box (h l) (h none)

namespace Trial

variable {p : s.Path} (e : Trial p)

def shrink (T : s.Targets) (S) :=
  s.blend S (e.lift (T none))

lemma shrink_box {T} (h : s.Bounded T) {S} (hS : Box (2*s.M) S) :
    Box (2*s.M) (e.shrink T S) :=
  s.blend_box hS ⟨e.lift_nonneg (h _).1, (e.lift_le (h _).2).trans
    (const_mono (by linarith only [s.M_pos]))⟩

def Q (S : SimpleScore e.q.Shadow) :=
  S.sq (e.q.ν none)

/-- Squares summed at endpoints. -/
def R' (T : s.Targets) :=
  ∑ i, (e.lift (T (some i))).sq (e.q.ν (some i))

/-- Pairings summed at endpoints. -/
def P (T : s.Targets) (S) :=
  ∑ i, e.dot (some i) (T (some i)) S

/-- Credits summed at endpoints. -/
def C (c) (T : s.Targets) (S) :=
  ∑ i, e.credit (some i) c (T (some i)) S

/-- Loss. -/
def E (c T S) :=
  (e.Q S + e.R' (s.W T))/2 - e.B c T S

lemma B_mix (c T S) :
    e.B c T S = s.r * e.C c T S + s.θ * e.credit none c (T none) S - S.lovasz e.q.tax / c := by
  rw [B_eq, s.mix, C, add_comm]

variable {T : s.Targets} {S : SimpleScore e.q.Shadow} {c d : ℝ}

lemma C_young (hc : 0 < c) (h : s.Bounded T) (hS : 0 ≤ S) :
    e.C c T S ≤ (e.Q S + e.R' T)/2 := by
  unfold C Q R'
  rw [←e.q.sq_sum S, ←Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_le_sum fun _ _ => e.credit_young _ hc hS (h _).1

lemma P_le_C (hc : 0 < c) (T) (hS : 0 ≤ S) :
    e.P T S ≤ e.C c T S :=
  Finset.sum_le_sum fun _ _ => e.dot_le _ hc hS _

lemma B_le (hc : 0 < c) (T) (hS : 0 ≤ S) :
    e.B c T S ≤ s.r*e.C c T S + s.θ*e.dot none (T none) S := by
  have hd := e.discrepancy none hc hS (T none)
  rw [v] at hd
  rw [B_mix]
  linear_combination hd

lemma credit_W (hd : 0 < d) (step : c = d ∨ c = d*s.r)
    (h : s.Bounded T) (hS : 0 ≤ S) (l) :
    s.r*e.credit l c (T l) S + s.θ*e.dot l (T none) S ≤ e.credit l d (s.W T l) S := by
  rw [W]
  refine le_trans ?_ (e.credit_add l hd hS ((T l).scale s.r) ((T none).scale s.θ))
  rw [e.dot_scale _ s.θ_pos.le]
  refine add_le_add ?_ le_rfl
  rcases step with rfl|rfl
  · exact e.credit_radial l hd hS s.r_pos s.r_lt.le (h l).1
  · rw [e.credit_scale _ hd s.r_pos]

lemma C_W (hd : 0 < d) (step : c = d ∨ c = d*s.r)
    (h : s.Bounded T) (hS : 0 ≤ S) :
    s.r*e.C c T S + s.θ*e.dot none (T none) S ≤ e.C d (s.W T) S := by
  unfold C
  rw [←e.dot_sum, Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => e.credit_W hd step h hS _

lemma B_le_C (hc : 0 < c) (h : s.Bounded T) (hS : 0 ≤ S) :
    e.B c T S ≤ e.C c (s.W T) S :=
  (e.B_le hc T hS).trans (e.C_W hc (.inl rfl) h hS)

lemma E_nonneg (hc : 0 < c) (h : s.Bounded T) (hS : 0 ≤ S) :
    0 ≤ e.E c T S :=
  sub_nonneg.mpr ((e.B_le_C hc h hS).trans (e.C_young hc (boundedW h) hS))

lemma B_W (hd : 0 < d) (step : c = d ∨ c = d*s.r) (h : s.Bounded T) (hS : 0 ≤ S) :
    s.r * e.B c T S + s.θ * (e.dot none (T none) S - e.E c T S) ≤ e.B d (s.W T) S := by
  have ht := s.θ_pos
  have hr := s.r_pos
  have hC := e.C_W hd step h hS
  rcases step with step|step
  · subst c
    rw [E]
    have h1 : e.B d (s.W T) S =
        e.B d T S + s.r * (e.C d (s.W T) S - e.C d T S) := by
      rw [B_mix, B_mix, W_root]; ring
    rw [h1]
    linear_combination hC + s.θ*e.C_young hd (boundedW h) hS +
      (e.B d T S - e.C d (s.W T) S)*s.rθ
  · have hc : 0 < c := step ▸ mul_pos hd hr
    have he : S.lovasz e.q.tax / d = s.r * (S.lovasz e.q.tax / c) := by rw [step]; field_simp
    rw [B_mix, B_mix, he]
    linear_combination s.r*hC + s.θ*e.credit_W hd (.inr step) h hS none +
      s.θ*e.E_nonneg hc h hS - (s.θ*e.dot none (T none) S)*s.rθ

lemma tax_probe_le (hc : s.Scale c) {X : SimpleScore s.probe.L} (hx : X ≤ const s.M) :
    (e.lift X).lovasz e.q.tax / c ≤ s.δ := by
  have h : X.lovasz s.probe.vol ≤ s.M := by
    simpa [s.probe.unit, s.probe.full.vol.bot] using lovasz_mono s.probe.full.vol.mono hx
  apply (div_le_iff₀ hc.pos).mpr
  rw [tax_lift, mul_comm]
  exact le_trans (mul_le_mul h e.q.tax_top (e.q.tax_nonneg _) s.M_pos.le) hc.step

lemma B_root (hc : s.Scale c) (h : s.Bounded T) :
    s.r * e.P T (e.lift (T none)) + s.θ * e.Q (e.lift (T none)) - s.δ ≤
      e.B c T (e.lift (T none)) := by
  rw [B_mix, Q, ←inner_self]
  have hn := e.lift_nonneg (h none).1
  exact sub_le_sub
    (add_le_add (mul_le_mul_of_nonneg_left (e.P_le_C hc.pos T hn) s.r_pos.le)
      (mul_le_mul_of_nonneg_left (e.dot_le none hc.pos hn _) s.θ_pos.le))
    (e.tax_probe_le hc (h none).2)

lemma Q_shrink (T S) :
    e.Q (e.shrink T S) = s.r^2*e.Q S + s.θ^2*e.Q (e.lift (T none)) +
      2*s.r*s.θ*e.dot none (T none) S :=
  sq_linear _ _ (e.q.ν_mod none) s.r_pos.le s.θ_pos.le

lemma lift_W (T l) :
    e.lift (s.W T l) = (e.lift (T l)).scale s.r + (e.lift (T none)).scale s.θ := by
  simp only [W, blend, lift_add, lift_scale]

lemma R'_W (T) :
    e.R' (s.W T) = s.r^2*e.R' T + s.θ^2*e.Q (e.lift (T none)) +
      2*s.r*s.θ*e.P T (e.lift (T none)) := by
  unfold R' Q P dot
  rw [← e.q.sq_sum]
  simp only [Finset.mul_sum, ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_comm, lift_W, sq_linear _ _ (e.q.ν_mod _) s.r_pos.le s.θ_pos.le]

/-- Shrink comparison for either lag. -/
lemma E_shrink (hd : s.Scale d) (step : c = d ∨ c = d*s.r)
    (h : s.Bounded T) (hS : 0 ≤ S) :
    e.E d (s.W T) (e.shrink T S) ≤ s.r * e.E c T S + s.θ * s.δ := by
  have hr := s.r_pos
  have ht := s.θ_pos
  have hw := e.B_W hd.pos step h hS
  have hb := e.B_root hd (boundedW h)
  have hl : s.r*e.B d (s.W T) S + s.θ*e.B d (s.W T) (e.lift (T none)) ≤
      e.B d (s.W T) (e.shrink T S) :=
    e.B_linear hd.pos _ _ _ hr.le ht.le
  rw [W_root] at hb
  rw [E, Q_shrink, R'_W, W_root]
  have he : e.E c T S = (e.Q S + e.R' (s.W T))/2 - e.B c T S := rfl
  linear_combination hl + s.r*hw + s.θ*hb + (s.r*e.E c T S)*s.rθ - (s.r^2)*he

/-- Strong convexity bound. -/
lemma dsq_le (hc : 0 < c) (h : s.Bounded T)
    {S S'} (hS : 0 ≤ S) (hS' : 0 ≤ S') :
    S.dsq S' (e.q.ν none) ≤ 4 * (e.E c T S + e.E c T S') := by
  have h0 : (0 : ℝ) ≤ 1/2 := by norm_num
  have hm := e.E_nonneg hc h (affine_nonneg hS hS' (1/2) (1/2))
  unfold E Q at *
  rw [sq_affine _ _ (e.q.ν_mod _) h0 h0 (by norm_num)] at hm
  linear_combination 8*hm + 8*e.B_linear hc T S S' h0 h0

/-! ### Square identities -/

def residual (T : s.Targets) (S : SimpleScore e.q.Shadow) :=
  ∑ i, S.dsq (e.lift (T (some i))) (e.q.ν (some i))

def spread (T : s.Targets) := e.residual T (e.lift (T none))

def meanSq (T : s.Targets) :=
  ∑ l, s.v l * (e.lift (T l)).sq (e.q.ν l)

lemma residual_expand (T S) :
    e.residual T S = e.Q S + e.R' T - 2 * e.P T S := by
  simp only [residual, dsq_expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, e.q.sq_sum, Q, R', P, dot]

lemma meanSq_eq (T) :
    e.meanSq T = e.R' (s.W T) + s.r*s.θ*e.spread T := by
  rw [meanSq, s.mix]
  change s.θ * e.Q _ + s.r * e.R' T = _
  rw [R'_W, spread, residual_expand]
  linear_combination -(s.θ*e.Q (e.lift (T none)) + s.r*e.R' T)*s.rθ

lemma tax_le (hc : 0 < c) (h : s.Bounded T) (hS : 0 ≤ S) :
    S.lovasz e.q.tax / c ≤ e.E c T S + s.r*s.θ*e.spread T / 2 := by
  have ht := e.credit_young none hc hS (h none).1
  change _ ≤ (e.Q S + e.Q (e.lift (T none))) / 2 at ht
  have hm := e.meanSq_eq T
  rw [meanSq, s.mix] at hm
  change s.θ * e.Q _ + s.r * e.R' T = _ at hm
  have := s.θ_pos
  have := s.r_pos
  rw [E, B_mix]
  linear_combination s.r*e.C_young hc h hS + s.θ*ht + hm/2 + (e.Q S / 2)*s.rθ

lemma residual_back (T S) :
    e.residual T S ≤ 2 * (e.residual (s.W T) S + s.θ^2*e.spread T) := by
  simp only [spread, residual]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (dsq_triangle S (e.lift (s.W T (some i))) _ (e.q.ν_vol (some i))).trans ?_
  rw [dsq_comm (e.lift (s.W T _)), lift_W,
    dsq_affine _ _ (e.q.ν_mod _) s.r_pos.le s.θ_pos.le s.rθ, dsq_comm (e.lift (T none))]

lemma spread_W (T) : e.spread (s.W T) = s.r^2 * e.spread T := by
  unfold spread residual
  rw [W_root, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [lift_W, add_comm, dsq_affine _ _ (e.q.ν_mod _) s.θ_pos.le s.r_pos.le
    ((add_comm ..).trans s.rθ)]

lemma dsq_lift (l X Y) :
    (e.lift X).dsq (e.lift Y) (e.q.ν l) = e.q.ν l ⊤ * X.dsq Y s.probe.vol := by
  simp [dsq, lift, pair_pushL, ν_fresh, pair_mul_fn]

lemma spread_G : e.spread s.G ∈ Set.Icc (1-s.δ) 2 := by
  have hi (i) : (s.G none).dsq (s.G (some i)) s.probe.vol ∈ Set.Icc (1-s.δ) 2 := by
    rw [dsq_comm]
    exact ⟨s.dsq_lo _, s.dsq_hi _⟩
  simp only [spread, residual, dsq_lift]
  have he (x) : x = ∑ i, e.q.ν (some i) ⊤ * x := by
    rw [←Finset.sum_mul, e.q.ν_sum, e.q.ν_unit, one_mul]
  rw [he (1-s.δ), he 2]
  exact ⟨Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i).1 (e.q.ν_nonneg _ _)),
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i).2 (e.q.ν_nonneg _ _))⟩

lemma spread_WG : e.spread (s.W s.G) ≤ 2 := by
  rw [spread_W]
  exact (mul_le_mul_of_nonneg_left e.spread_G.2 (sq_nonneg _)).trans
    (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ s.r_pos.le s.r_lt.le))

end Trial
end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
