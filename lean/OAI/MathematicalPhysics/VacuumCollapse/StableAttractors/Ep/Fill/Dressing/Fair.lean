module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Channel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Screen

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid

/-!
# Depth and span prices for X

At any queried timestamp, depth has magnitude 0, and the costs
are compared here to simple powers of H.
In particular this file takes the test `Bounds` and gives common
simplified prices for individual field estimates. It will be used
both during the `Screen` construction (to prove stability etc.)
and during field assembly.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance VDom
open Kit Ribbon Set
variable [Epoch]

/-- X ribbon span and macro depth. -/
structure Fair {ι : Type} (T : Test ι) (x : ℋ (X 4)) : Prop where
  cap : Ev (RI ≤ T.R ∧ T.R ≤ RX)
  valid : T.Valid
  depth : K.Mag 0 (T.s.d (x 3))
  dt_mag : H.Mag 0 (T.s.dt (x 3))
  ℓ_bd : H.Bd (-0.8) T.s.ℓ
  ℓ_lo : H.Lo (-0.98) T.s.ℓ
  R0_mag : H.Mag σ0 T.s.R0
  B_mag : H.Mag dB T.s.B
  r_mag : H.Mag (-dr) T.s.r

namespace Fair
open scoped Price
variable {ι : Type} {T : Test ι} {x : ℋ (X 4)} (h : Fair T x)
include h

lemma d_mag : H.Mag 0 (T.s.d (x 3)) := by dominance only [h.depth]

lemma R_pos : Ev (1 < T.R) :=
  h.valid.good.pos.mono fun h => h.2.2.2.1

lemma ℓ_pos : Ev (0 < T.s.ℓ) :=
  h.valid.ℓ_pos

lemma r_pos : Ev (0 < T.s.r) :=
  h.valid.r_pos

lemma R_bd : H.Bd σX T.R := by
  have p : Ev (0 < T.R) := h.R_pos.mono fun h => zero_lt_one.trans h
  dominance only [p, h.cap.mono fun h => h.2]

lemma R_lo : H.Lo σI T.R := by
  dominance only [h.cap.mono fun h => h.1]

lemma R0_pos : Ev (1 < T.s.R0) := h.valid.good.pos.mono fun h => h.2.2.1

lemma width_pos : Ev (0 < T.s.width) := h.valid.width_pos

lemma width_mag : H.Mag (-0.1 * σ0) T.s.width := by
  have p : Ev (0 < T.s.R0) := h.R0_pos.mono fun h => zero_lt_one.trans h
  unfold Span.width
  dominance only [p, h.R0_mag]

lemma taper_bd : H.Bd 0 (T.taper (x 0)) := by
  have hp : Ev (0 ≤ T.taper (x 0)) := by
    evt [h.valid.taper_mag, h.ℓ_pos] with g p
    exact le_trans (by positivity) (g _).1
  dominance only [hp, h.valid.taper_mag.mono fun g => (g (x 0)).2]

variable [Ladder]

lemma phase_bd : H.Bd 1.961 T.s.lam⁻¹ := by
  unfold Span.lam
  dominance only [h.B_mag, h.ℓ_lo]

private lemma loss : H.Bd 0.001 (T.R ^ (10^30 : ℝ)) := by
  have p : Ev (0 < T.R) := h.R_pos.mono fun h => zero_lt_one.trans h
  dominance only [h.R_bd, p]

lemma hRad : H.Bd (-1.199) (T.hRad 1.5 x) := by
  unfold Test.hRad
  dominance! only [h.dt_mag, h.ℓ_bd, h.ℓ_pos, h.taper_bd, h.loss]

lemma pRad : H.Bd (-0.799) (T.pRad x) := by
  unfold Test.pRad
  have d : Ev (0 < T.s.dt (x 3)) := Ev.all (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  dominance! only [h.dt_mag, d, h.ℓ_bd, h.taper_bd, h.loss]

section
omit [Ladder]
variable (hK : T.K = K)
include hK

/-- All slow costs are just the cap R up to subpowers. -/
lemma slow (hx : T.In x) (i : Fin 4) :
    K.g.Dom (T.s.slow T.R x i) T.R ∧ K.g.Dom T.R (T.s.slow T.R x i) := by
  have c := h.valid.caps hx.2 i
  have p := h.valid.par hx.2 i
  -- slow * par ≤ R, and par dominates depth, all up to subpowers.
  rw [hK] at c p
  exact ⟨by dominance only [c.2.2.2.2.2.1, p.2.2, h.depth], c.2.2.1⟩

lemma core (i : Fin 4) : H.Bd 1 (T.s.core T.R i) := by
  have e := (h.valid.core i).2.2
  rw [hK] at e
  dominance only [e, h.ℓ_lo]

lemma edge (hx : T.In x) (i : Fin 4) : H.Bd 1 (T.s.edge T.R x i) := by
  have e := (h.valid.caps hx.2 i).2.2.2.2.1
  rw [hK] at e
  dominance only [e, h.core hK i]

end

/-- The decay factor is power-small outside the narrow region. -/
lemma rc_small (hx : T.In x) {c : ℋ Case} (hc : Ev (T.s = c.s)) (hn : Ev (¬ c.Narrow x)) :
    H.Bd (-0.1 * σ0) (T.s.rc x) := by
  have wr : Ev (T.s.width ≤ T.s.r) := by
    dominance only [h.width_mag, h.r_mag, h.r_pos]
  have pr : Ev (0 < T.s.R0) := h.R0_pos.mono fun h => zero_lt_one.trans h
  have e : Ev (T.s.rc x ≤ (T.s.R0 ^ (0.25 : ℝ) * (T.s.width / 2))⁻¹) := by
    evt [hc, hn, wr, h.width_pos, pr] with hc hn wr wp pr
    have hlow : T.s.width / 2 ≤ max (|x 0| - T.s.r) 0 + ‖xx x‖ := by
      by_contra! hg
      apply hn
      unfold Case.Narrow
      rw [← hc]
      constructor <;> price! only [hg, wr, wp, norm_nonneg (xx x),
        le_max_left (|x 0| - T.s.r) 0, le_max_right (|x 0| - T.s.r) 0]
    exact inv_anti₀ (by positivity)
      ((mul_le_mul_of_nonneg_left hlow (by positivity)).trans (le_add_of_nonneg_left zero_le_one))
  dominance! only [h.width_mag, h.R0_mag, pr, e, (h.valid.rc hx).1]

end Fair

lemma width_pos [Tide] {l : ℋ Kit.Lens} (hl : Ev l.Ok) :
    Ev (0 < (xAlbum l).s.width) := by
  evt [hl, Tide.shop.xLegit] with hl h
  exact h.width l hl

omit [Epoch] in
lemma box_case {c : ℋ Case} {x : ℋ (X 4)} (hx : Ev (x ∈ c.box)) : InTube c.s c.hi x := by
  refine ⟨hx.mono fun h => h.1, 0, ?_⟩
  evt [hx]
  simpa only [Nat.cast_zero, zero_add, div_one] using hx.2

lemma tick_of_box [Tide] {l : ℋ Kit.Lens} {x : ℋ (X 4)}
    (hl : Ev l.Ok) (hx : Ev (x ∈ (xAlbum l).box)) :
    Tick l (x 3) := by
  refine ⟨hl, ?_⟩
  evt [hx, width_pos hl] with hx p
  exact ⟨hx.2.1, hx.2.2.trans (sub_le_self _ p.le)⟩

namespace Screen.Ticket
variable {l : ℋ Kit.Lens} {x : ℋ (X 4)}

lemma tick [Tide] (hx : Ticket l x) : Tick l (x 3) :=
  tick_of_box hx.ok hx.box

lemma test {n : ℕ} (hx : Ticket l x) (D : Reed n) : (D.test (xRail l)).In x :=
  box_case hx.box

lemma fair [Tide] (hx : Ticket l x) {ι : Type} {T : Test ι}
    (hs : Ev (T.s = (xAlbum l).s))
    (cap : Ev (RI ≤ T.R ∧ T.R ≤ RX)) (v : T.Valid) : Fair T x := by
  have pull (f : ℋ (Span → ℝ)) : Ev (f (xAlbum l).s = f T.s) := by
    evt [hs]; rw [hs]
  have d := (hx.tick.depth hx.pos).congr (pull fun s => s.d (x 3))
  have m : Ev (T.s.dt (x 3) = T.s.d (x 3) ^ Source.m rates) := by
    evt [hs]; rw [hs]; rfl
  have p : Ev (0 < T.s.d (x 3)) := .all (Real.exp_pos _)
  have q := Tariff.lens l.track
  exact ⟨cap, v, d, by dominance only [d, m, p],
    (Tariff.waist_bd q).congr (pull Span.ℓ),
    (Tariff.waist_lo q).congr (pull Span.ℓ),
    (H.pow_mag _).congr (pull Span.R0),
    (H.pow_mag _).congr (pull Span.B),
    (H.pow_mag _).congr (pull Span.r)⟩

end Screen.Ticket

lemma width_small (l : ℋ Kit.Lens) : Fleck (xAlbum l).s.width 0 :=
  Tariff.width

lemma Gap.width {t u : ℋ ℝ} (h : Gap t u) (l : ℋ Kit.Lens) :
    Ev (t ≤ u - (xAlbum l).s.width) := by
  vdom [h.lo, h.lt, Fleck.zero_iff.mp (width_small l)]

lemma Gap.two_width {t u : ℋ ℝ} (h : Gap t u) (l : ℋ Kit.Lens) :
    Ev (t ≤ u - 2 * (xAlbum l).s.width) := by
  vdom [h.lo, h.lt, Fleck.zero_iff.mp (width_small l)]

/-! ## Reading ribbon bounds at a ticket -/

namespace Fair
variable [Ladder] {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {T : Test ι} {x : ℋ (X 4)} {p : ℋ P} {Q : ℋ (P → Fields)} {z : ℋ ℝ}
  (h : Fair T x) (hK : T.K = K)

/-- Coarse common size bound with the decay factor. For the carrier
field we also get `H^{-0.4}` times this. -/
def score (T : Test ι) (x : ℋ (X 4)) (z : ℋ ℝ) (j : ℕ) : ℋ ℝ :=
  z * H.val ^ (-0.799 : ℝ) * T.s.rc x ^ j

include h hK

lemma high_est (b : T.Bounds p Q z) (hx : T.In x) (ψ : ℋ ℝ) (j : ℕ) :
    T.J p (fun q => (Q q).h) (x, ψ) (x 3) (Test.ang (T.s.core T.R))
      (score T x z j * H.val ^ (-0.4 : ℝ)) := by
  refine (b.h x hx ψ j).mono ?_
  have r := (h.valid.rh hx).2.1
  rw [hK] at r ⊢
  unfold score
  dominance! only [h.hRad, r]

lemma h_est (b : T.Bounds p Q z) (hx : T.In x) (ψ : ℋ ℝ) (j : ℕ) :
    T.J p (fun q => (Q q).h) (x, ψ) (x 3)
      (Test.ang (T.s.core T.R)) (score T x z j) :=
  (h.high_est hK b hx ψ j).mono (by rw [hK]; dominance only)

lemma p_est (b : T.Bounds p Q z) (hx : T.In x) (j : ℕ) :
    T.J p (fun q => (Q q).p) x (x 3)
      (fun _ => H.val ^ (1 : ℝ)) (score T x z j) := by
  apply Gauge.Sym.pi
  intro i
  have f := b.p i x hx j
  refine (f.mono ?_).cost ?_
  · rw [hK]
    unfold score
    have e := (h.valid.W x).2.1
    rw [hK] at e
    have w : H.Lo 0 (T.s.W T.R x) := by dominance only [e, h.R_lo]
    dominance! only [h.pRad, w]
  · rintro (k | k)
    · exact .refl
    · rw [hK]
      change K.g.Dom (T.s.edge T.R x k) (H.val ^ (1 : ℝ))
      dominance only [h.edge hK hx k]

lemma noise_est (b : T.Bounds p Q z) (hx : T.In x) (j : ℕ) :
    T.J p (fun q => (Q q).η) x (x 3) (fun _ => T.R) (score T x z j) := by
  have f := b.η x hx j
  refine (f.mono ?_).cost ?_
  · rw [hK]
    unfold score
    dominance! only [h.pRad]
  · rintro (k | k)
    · exact .refl
    · rw [hK]
      exact (h.slow hK hx k).1

end Fair

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
