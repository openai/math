module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Fuel
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.TrajectoryEstimates

/-!
# Meridian passage through the second-averaged cap

First, computations at a point of a path (after both averaging changes).
Set up the triangular frame `loss`, `lag`, `load` for variations.
Next, estimates along the path. Integrate in the axial clock using
a budget adapted to the profile of `fuel`; strict improvement in the
frame coordinates feeds into strict improvement of the full variation.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set
open Filter
open scoped Topology

variable [Scale]

/-- Width (in valuation) and errors on the cap portion. -/
abbrev arc := je 0.00002
abbrev spray := je 0.002

/-- Extra gain for rate (before integration). -/
abbrev shave := je (-0.001)

abbrev Trip.da (p : Trip) (t) := dArea (p.x t) (p.y t)
abbrev Trip.dz (p : Trip) (t) := p.y t 2
abbrev Trip.energy (p : Trip) (t) := area (p.y t)
abbrev Trip.clock (p : Trip) (t) := p.x.d t 2

variable [Cap.Modulation]

open Cap.Modulation (f)
open Design

/-- Motion assumptions at a point. -/
structure Pulse (d : Design) (p : Trip) (I : Set 𝓡) (t : 𝓡) : Prop where
  place : p.pt t ∈ region
  rim : d.bar ≤ ‖p.x t‖
  cold : d.cold (p.x t)
  follow : p.Follows d.second.new t spray
  path : HasDerivWithinAt p.x (p.x.d t) I t
  tangent : HasDerivWithinAt p.y (p.y.d t) I t

namespace Design

/-- Linearized stream. The other two key frame quantities are
the axial slip-time variation and a weighted energy. -/
def loss (d : Design) (p : Trip) (t) :=
  d.V (p.pt t) * p.da t - d.P (p.pt t) * p.dz t

def lag (d : Design) (p : Trip) (t) := p.dz t / d.V (p.pt t)
def load (d : Design) (p : Trip) (t) := d.F (p.pt t) * p.energy t

end Design

section Algebra
omit [Cap.Modulation]

@[scoped trop_rule]
theorem norm_dot (x y : AsymptoticVector3) : ‖dArea x y‖ ≤ tradius x * tradius y := by
  rw [dArea]; trop

private theorem dot_add (x y z : AsymptoticVector3) :
    dArea x (y + z) = dArea x y + dArea x z := by
  rw [← dirDerivWithin_area, dirDerivWithin_add_dir, dirDerivWithin_area, dirDerivWithin_area]

private theorem dot_smul (x : AsymptoticVector3) (a : 𝓡) (y : AsymptoticVector3) :
    dArea x (a • y) = a * dArea x y := by
  rw [← dirDerivWithin_area, dirDerivWithin_smul_dir, dirDerivWithin_area, smul_eq_mul]

private theorem dot_spin (x y : AsymptoticVector3) (A S W : 𝓡) :
    dArea y (polarVec x A S W) + dArea x (polarVec y 0 S W) = 2 * W * dArea x y := by
  simp only [dArea, polarVec_zero, polarVec_one]; ring

private theorem polar_side (x : AsymptoticVector3) (A S W : 𝓡) :
    tradius (polarVec x A S W) ≤ tradius x * max ‖S‖ ‖W‖ := by
  rw [tradius, polarVec_zero, polarVec_one]; trop

variable {I : Set 𝓡} {t : 𝓡}

private theorem dot_deriv {x y : 𝓡 → AsymptoticVector3} {v w}
    (hx : HasDerivWithinAt x v I t) (hy : HasDerivWithinAt y w I t) :
    HasDerivWithinAt (fun t => dArea (x t) (y t))
      (dArea (y t) v + dArea (x t) w) I t := by
  unfold dArea
  have dx := hasDerivWithinAt_pi.mp hx
  have dy := hasDerivWithinAt_pi.mp hy
  refine (((dx 0).mul (dy 0)).add ((dx 1).mul (dy 1))).congr_deriv ?_
  ring

end Algebra

/-! ## Triangular frame differentiated

`ψ_deriv` and `loss_deriv` exhibit derivatives of the meridian
streamfunction and linearized meridian streamfunction consisting only
of remainder terms (explicit time derivatives or motion errors).
`lag_deriv` charges also the linearized streamfunction itself, `loss`.
Between them `loss` and `lag` control both meridian variation components.
Finally `load_deriv` measures a weighted *energy* of horizontal
variation: unaffected by pure rotation, while the stream weight
compensates for isotropic expansion, leaving a forcing depending on
meridian variation plus remainders.
-/

namespace Pulse

variable {d : Design} {p : Trip} {I : Set 𝓡} {t : 𝓡} (h : Pulse d p I t)

-- Definitions below parametrized by the Pulse proof; using `h` keeps
-- long differential expressions compact in this local calculation.
private def ex (_ : Pulse d p I t) := p.x.d t - d.second.new (p.pt t)
private def ey (_ : Pulse d p I t) := p.y.d t - pd d.second.new (p.pt t) (p.y t)
private def ea := dArea (p.x t) h.ex
private def eda := dArea (p.y t) h.ex + dArea (p.x t) h.ey
private abbrev ez := h.ex 2
private abbrev edz := h.ey 2

local notation "pt" => p.pt t

include h

private theorem path_eq : p.x.d t = d.field pt + h.ex := by
  rw [ex, d.second_new h.place, add_sub_cancel]

private theorem tangent_eq :
    p.y.d t = f t • (d.tilt pt (p.da t) (p.dz t) +
      polarVec (p.y t) 0 (d.spin pt) (-d.B pt / 2)) + h.ey := by
  rw [ey, d.second_new_pd h.place]
  exact (add_sub_cancel ..).symm

private theorem z_eq : p.x.d t 2 = f t * d.V pt + h.ez := by
  rw [h.path_eq, field, Pi.add_apply, Pi.smul_apply, polarVec_two]
  rfl

private theorem a_eq : dArea (p.x t) (p.x.d t) = f t * d.P pt + h.ea := by
  rw [h.path_eq, dot_add, field, dot_smul]
  have e : dArea (p.x t) (polarVec (p.x t) (d.V pt) (d.spin pt) (-d.B pt / 2)) =
      d.P pt := by
    rw [dArea_polarVec, Design.P]
    dsimp only [Trip.pt]
    ring
  exact congrArg (fun v => f t * v + h.ea) e

private theorem dz_deriv : HasDerivWithinAt p.dz
    (f t * (d.Va pt * p.da t - d.Pa pt * p.dz t) + h.edz) I t := by
  refine (hasDerivWithinAt_pi.mp h.tangent 2).congr_deriv ?_
  rw [h.tangent_eq, Pi.add_apply, Pi.smul_apply, tilt, Pi.add_apply, polarVec_two,
    polarVec_two, add_zero]
  rfl

private theorem da_deriv : HasDerivWithinAt p.da
    (f t * (d.Pa pt * p.da t + d.Pz pt * p.dz t) + h.eda) I t := by
  refine (dot_deriv h.path h.tangent).congr_deriv ?_
  rw [h.path_eq, h.tangent_eq, dot_add, dot_add, field, dot_smul, dot_smul, dot_add]
  dsimp only [Trip.pt, tilt, eda, Pa, Pz, Trip.da]
  rw [dArea_polarVec, eq_sub_iff_add_eq.mpr (dot_spin ..)]
  ring

private def remF := d.Ft pt + d.Fa pt * h.ea + d.B pt * h.ez
private def remP := d.Pa pt * h.ea + d.Pz pt * h.ez
private def remV := d.Vt pt + d.Va pt * h.ea - d.Pa pt * h.ez

private theorem P_deriv : HasDerivWithinAt (fun t => d.P (p.pt t))
    (f t * (d.Pa pt * d.P pt + d.Pz pt * d.V pt) + h.remP) I t := by
  refine HasRegularDerivAlongAt.onPath ((d.P_cd h.place _).of_eq ?_) h.path
  dsimp only [Trip.pt]
  rw [h.a_eq, h.z_eq]
  unfold remP Trip.pt
  ring

private theorem V_deriv : HasDerivWithinAt (fun t => d.V (p.pt t))
    (f t * (d.Va pt * d.P pt - d.Pa pt * d.V pt) + h.remV) I t := by
  refine HasRegularDerivAlongAt.onPath ((d.V_cd h.place _).of_eq ?_) h.path
  dsimp only [Trip.pt]
  rw [h.a_eq, h.z_eq]
  unfold remV Trip.pt
  ring

private theorem F_deriv : HasDerivWithinAt (fun t => d.F (p.pt t))
    (f t * d.B pt * d.F pt + h.remF) I t := by
  refine HasRegularDerivAlongAt.onPath ((d.F_cd h.place _).of_eq ?_) h.path
  dsimp only [Trip.pt]
  rw [h.a_eq, h.z_eq]
  unfold remF Design.P Design.V Trip.pt
  ring

private theorem ψ_deriv : HasDerivWithinAt (fun t => d.ψ (p.pt t))
    (h.ea * d.F pt + area (p.x t) * h.remF) I t := by
  refine (((Asymptotic.CDAt.area HasRegularDerivAlongAt.id).along h.path).mul
    h.F_deriv).congr_deriv ?_
  rw [h.a_eq, Design.P]
  dsimp only [Trip.pt]
  ring

private theorem loss_deriv : HasDerivWithinAt (d.loss p)
    (h.remV * p.da t + d.V pt * h.eda - h.remP * p.dz t - d.P pt * h.edz) I t := by
  refine ((h.V_deriv.mul h.da_deriv).sub (h.P_deriv.mul h.dz_deriv)).congr_deriv ?_
  ring

private theorem lag_deriv (hv : d.V pt ≠ 0) : HasDerivWithinAt (d.lag p)
    ((f t * d.Va pt * d.loss p t + h.edz * d.V pt - p.dz t * h.remV) / d.V pt ^ 2) I t := by
  refine (h.dz_deriv.div h.V_deriv hv).congr_deriv ?_
  unfold loss
  ring

private def torque :=
  f t * dArea (p.y t) (d.tilt pt (p.da t) (p.dz t)) + dArea (p.y t) h.ey

private theorem load_deriv : HasDerivWithinAt (d.load p)
    (h.remF * p.energy t + d.F pt * h.torque) I t := by
  refine (h.F_deriv.mul
    ((Asymptotic.CDAt.area HasRegularDerivAlongAt.id).along h.tangent)).congr_deriv ?_
  rw [h.tangent_eq, dot_add, dot_smul, dot_add, dArea_polarVec]
  unfold torque Trip.energy
  ring

/-! ## Pointwise bounds -/

local notation "φ" => d.fuel pt
local notation "γ" => ‖p.clock t‖

theorem fuel_bounds : je 0.06 ≤ φ ∧ φ ≤ je 2 :=
  ⟨d.fuel_min h.place h.rim, d.fuel_max h.place h.cold⟩

theorem V_pos : 0 < d.V pt :=
  (d.V_nn h.place).lt_of_ne
    (norm_pos_iff.mp (by trop [h.fuel_bounds, d.V_bounds h.place])).symm

private theorem side : tradius (p.x t) ≤ 1 := bore_tradius h.place.2

private theorem errors : ‖h.ez‖ ≤ spray ∧ ‖h.ea‖ ≤ spray := by
  have ex : ‖h.ex‖ ≤ spray := h.follow.1
  exact ⟨by trop [ex, norm3 h.ex], by unfold ea; trop [ex, norm3 h.ex, h.side]⟩

private theorem errors_var :
    ‖h.edz‖ ≤ spray * ‖p.y t‖ ∧ ‖h.eda‖ ≤ spray * ‖p.y t‖ := by
  have ex : ‖h.ex‖ ≤ spray := h.follow.1
  have ey : ‖h.ey‖ ≤ spray * ‖p.y t‖ := h.follow.2
  constructor
  · trop [ey, norm3 h.ey]
  · unfold eda
    trop [ex, ey, h.side, norm3 h.ex, norm3 h.ey, norm3 (p.y t)]

theorem clock_pos : 0 < p.clock t ∧ γ = ‖f t‖ * ‖d.V pt‖ := by
  have hp := mul_pos (Cap.Modulation.pos t) h.V_pos
  have he : ‖h.ez‖ < ‖f t * d.V pt‖ := by
    trop [h.errors, h.fuel_bounds, d.V_bounds h.place]
  rw [Trip.clock, h.z_eq]
  have he' : -h.ez < f t * d.V pt :=
    col_lt hp.le (by rwa [norm_neg])
  exact ⟨neg_lt_iff_pos_add.mp he', by trop [he]⟩

private theorem stats :
    je 0.06 ≤ φ ∧ φ ≤ ‖d.V pt‖ ∧ ‖d.V pt‖ ≤ bead * φ ∧
    je (-0.005) * φ ≤ γ ∧ ‖f t‖ * φ ≤ γ := by
  have c := h.clock_pos.2
  obtain ⟨a, b⟩ := d.V_bounds h.place
  exact ⟨h.fuel_bounds.1, a, by trop [b], by trop [a, c], by trop [a, c]⟩

private theorem rates : Rates d pt := d.rates h.place h.rim

private theorem rem_bounds :
    ‖h.remF‖ ≤ je 0.021 * γ ∧ ‖h.remP‖ ≤ je 0.021 * γ ∧ ‖h.remV‖ ≤ je 0.021 * γ := by
  unfold remF remP remV
  exact ⟨by trop [h.errors, h.stats, h.rates.time, h.rates.stream],
    by trop [h.errors, h.stats, h.rates.field],
    by trop [h.errors, h.stats, h.rates.time, h.rates.field]⟩

theorem ψ_step : ∃ v, HasDerivWithinAt (fun t => d.ψ (p.pt t)) v I t ∧
    ‖v‖ ≤ γ * je 0.021 :=
  ⟨_, h.ψ_deriv, by trop [h.errors, h.rem_bounds, h.stats, h.side]⟩

private theorem rz_var : ‖p.da t‖ ≤ ‖p.y t‖ ∧ ‖p.dz t‖ ≤ ‖p.y t‖ := by
  unfold Trip.da Trip.dz
  constructor <;> trop [h.side, norm3 (p.y t)]

theorem loss_size : ‖d.loss p t‖ ≤ bead * φ * ‖p.y t‖ := by
  unfold loss
  trop [h.rz_var, h.stats, h.rates.flow]

variable {N : ℝ}

theorem loss_step (hy : ‖p.y t‖ ≤ N) :
    ∃ v, HasDerivWithinAt (d.loss p) v I t ∧ ‖v‖ ≤ γ * shave * je (-0.029) * (φ * N) :=
  ⟨_, h.loss_deriv, by
    trop [hy, h.rz_var, h.stats, h.rates.flow, h.rem_bounds, h.errors_var]⟩

theorem lag_size : ‖d.lag p t‖ ≤ ‖p.y t‖ / φ := by
  unfold lag
  trop [h.rz_var, h.stats]

theorem lag_step (hy : ‖p.y t‖ ≤ N) (hl : ‖d.loss p t‖ ≤ je (-0.029) * (φ * N)) :
    ∃ v, HasDerivWithinAt (d.lag p) v I t ∧ ‖v‖ ≤ γ * shave * je (-0.027) * (N / φ) :=
  ⟨_, h.lag_deriv h.V_pos.ne', by
    trop [hy, hl, h.rz_var, h.stats, h.rates.field, h.rem_bounds, h.errors_var]⟩

theorem rz_gain (hl : ‖d.loss p t‖ ≤ je (-0.029) * (φ * N))
    (hg : ‖d.lag p t‖ ≤ je (-0.027) * (N / φ)) (hn : 0 ≤ N) :
    ‖p.da t‖ ≤ je (-0.026) * N ∧ ‖p.dz t‖ ≤ je (-0.026) * N := by
  unfold loss at hl
  unfold lag at hg
  constructor <;> trop [hl, hg, hn, h.stats, h.rates.flow]

omit h in
theorem load_size :
    ‖d.load p t‖ = φ * tradius (p.y t) ^ 2 := by rw [load, norm_mul, Trip.energy, area_norm]

theorem load_step (hy : ‖p.y t‖ ≤ N) (ha : ‖p.da t‖ ≤ je (-0.026) * N)
    (hz : ‖p.dz t‖ ≤ je (-0.026) * N) :
    ∃ v, HasDerivWithinAt (d.load p) v I t ∧ ‖v‖ ≤ γ * shave * je (-0.024) * (φ * N ^ 2) := by
  have tilt : tradius (d.tilt pt (p.da t) (p.dz t)) ≤ je (-0.025) * φ * N :=
    (polar_side ..).trans (by trop [hy, ha, hz, h.rates.moment, h.side])
  have torque : ‖h.torque‖ ≤ γ * je (-0.025) * N ^ 2 := by
    have ey : ‖h.ey‖ ≤ spray * ‖p.y t‖ := h.follow.2
    unfold Pulse.torque
    trop [ey, hy, norm3 h.ey, norm3 (p.y t), tilt, h.stats]
  exact ⟨_, h.load_deriv, by trop [torque, hy, norm3 (p.y t), h.rem_bounds, h.stats]⟩

end Pulse

/-! ## Stream near-conservation -/

/-- Passage through cap portion in second coordinates. -/
structure Channel (d : Design) (p : Trip) (I : Set 𝓡) : Prop extends Smooth p I where
  place ⦃t : 𝓡⦄ : t ∈ I → p.pt t ∈ region
  rim ⦃t : 𝓡⦄ : t ∈ I → d.bar ≤ ‖p.x t‖
  cold ⦃t : 𝓡⦄ : t ∈ I → d.cold (p.x t)
  follow ⦃t : 𝓡⦄ : t ∈ I → p.Follows d.second.new t spray
  narrow ⦃t : 𝓡⦄ : t ∈ I → ‖p.z t‖ ≤ arc

namespace Channel

variable {d : Design} {p : Trip} {s t : 𝓡} {I J : Set 𝓡}
variable (h : Channel d p I)
include h

theorem on (j : Span J) (ji : J ⊆ I) : Channel d p J :=
  ⟨h.toSmooth.on j ji, fun _ ht => h.place (ji ht), fun _ ht => h.rim (ji ht),
    fun _ ht => h.cold (ji ht), fun _ ht => h.follow (ji ht), fun _ ht => h.narrow (ji ht)⟩

theorem pulse (ht : t ∈ I) : Pulse d p I t :=
  ⟨h.place ht, h.rim ht, h.cold ht, h.follow ht, h.rx.deriv t ht, h.ry.deriv t ht⟩

theorem pace : Pace I p.z p.clock :=
  h.toSmooth.pace fun _ ht => (h.pulse ht).clock_pos.1

private theorem F_ni : NearlyInternalOn (fun t => d.F (p.pt t)) I :=
  d.F_reg.ni.comp h.toSmooth.ni fun _ ht => h.place ht

private theorem V_ni : NearlyInternalOn (fun t => d.V (p.pt t)) I :=
  d.V_reg.ni.comp h.toSmooth.ni fun _ ht => h.place ht

private theorem loss_ni : NearlyInternalOn (d.loss p) I :=
  (h.V_ni.mul
    (((h.rx.ni.apply 0).mul (h.ry.ni.apply 0)).add
      ((h.rx.ni.apply 1).mul (h.ry.ni.apply 1)))).sub
    ((d.P_reg.ni.comp h.toSmooth.ni (fun _ ht => h.place ht)).mul (h.ry.ni.apply 2))

private theorem lag_ni : NearlyInternalOn (d.lag p) I :=
  (h.ry.ni.apply 2).div h.V_ni fun _ ht => (h.pulse ht).V_pos.ne'

private theorem load_ni : NearlyInternalOn (d.load p) I :=
  h.F_ni.mul ((Asymptotic.RegOn.area RegularOn.id).ni.after h.ry.ni)

theorem stream (hs : s ∈ I) (ht : t ∈ I) :
    ‖d.ψ (p.pt t) - d.ψ (p.pt s)‖ ≤ je 0.03 :=
  (h.pace.step h.span hs ht (h.toSmooth.ni_a.mul h.F_ni)
    _ (fun _ hu => (h.pulse hu).ψ_step)).trans (by trop [h.narrow hs, h.narrow ht])

theorem radial (hs : s ∈ I) (ht : t ∈ I) {r}
    (hb : d.bar ≤ r) (hr : r < 1) (hx : ‖p.x t‖ ≤ r) :
    ‖p.a s‖ ≤ r ^ 2 := by
  trop [d.radial_transfer (h.place hs) (h.place ht) (h.stream ht hs) hb hr hx]

local notation "Fₙ" => (fun τ => d.fuel (p.pt τ))

private theorem rise (hs : s ∈ I) (ht : t ∈ I) (hz : |p.z s| ≤ |p.z t|) :
    Fₙ s ≤ bead * Fₙ t :=
  d.fuel_growth (h.place hs) (h.rim hs) (h.place ht) (h.stream ht hs) hz

/-! ## Strict improvement of a weighted variation budget

Linearized streamfunction moves little on the scale (fuel * budget).
That buys small motion of lag on scale (budget / fuel), etc.
To integrate we ask that each of these price scales be essentially
nondecreasing along the pass.
-/

-- Integrate on the axial clock; shave absorbs both the possible
-- loss from monotonicity and the length.
private theorem bound (hs : s ∈ I) {u : 𝓡 → 𝓡}
    (hu : NearlyInternalOn u I) (a : ℝ) (R : 𝓡 → ℝ)
    (ratchet : ∀ t ∈ I, ∀ v ∈ uIcc s t, R v ≤ bead ^ 3 * R t)
    (hi : ‖u s‖ ≤ shave * je a * R s)
    (hd : ∀ t ∈ I, ∃ v, HasDerivWithinAt u v I t ∧
      ‖v‖ ≤ ‖p.clock t‖ * shave * je a * R t) :
    ∀ t ∈ I, ‖u t‖ ≤ je a * R t := by
  intro t ht
  have h₀ : 0 ≤ R s :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hi) (by trop)
  have hn {v} (hv : v ∈ I) : 0 ≤ R v :=
    nonneg_of_mul_nonneg_right (h₀.trans (ratchet _ hv _ left_mem_uIcc)) (by trop)
  have sub := h.span.sub hs ht
  have e := (h.pace.mono sub).step (span_uIcc s t)
    left_mem_uIcc right_mem_uIcc (hu.mono sub) (shave * je a * (bead ^ 3 * R t)) (by
      intro v hv
      obtain ⟨dv, hd, he⟩ := hd v (sub hv)
      exact ⟨_, hd.mono sub, by trop [he, ratchet _ ht _ hv, hn (sub hv), hn ht]⟩)
  trop [hi, hn hs, hn ht, ratchet _ ht _ left_mem_uIcc, e, h.narrow hs, h.narrow ht]

/-- Comparisons needed for three weighted estimates successively. -/
def Prices (fuel N : 𝓡 → ℝ) (v t : 𝓡) :=
  fuel v * N v ≤ bead ^ 3 * (fuel t * N t) ∧
  N v / fuel v ≤ bead ^ 3 * (N t / fuel t) ∧
  fuel v * N v ^ 2 ≤ bead ^ 3 * (fuel t * N t ^ 2)

private theorem improve (hs : s ∈ I) (N : 𝓡 → ℝ)
    (prices : ∀ t ∈ I, ∀ v ∈ uIcc s t, Prices Fₙ N v t)
    (budget : ∀ t ∈ I, ‖p.y t‖ ≤ N t)
    (init : ‖p.y s‖ ≤ je (-0.04) * N s)
    (ht : t ∈ I) : ‖p.y t‖ ≤ je (-0.01) * N t := by
  have l := h.bound hs h.loss_ni (-0.029) (fun v => Fₙ v * N v)
    (fun _ ht _ hv => (prices _ ht _ hv).1)
    (by trop [init, budget _ hs, (h.pulse hs).loss_size])
    (fun _ hv => (h.pulse hv).loss_step (budget _ hv))
  have g := h.bound hs h.lag_ni (-0.027) (fun v => N v / Fₙ v)
    (fun _ ht _ hv => (prices _ ht _ hv).2.1)
    (by trop [init, budget _ hs, (h.pulse hs).lag_size])
    (fun _ hv => (h.pulse hv).lag_step (budget _ hv) (l _ hv))
  have rz v (hv : v ∈ I) := (h.pulse hv).rz_gain (l _ hv) (g _ hv) (by trop [budget _ hv])
  have e := h.bound hs h.load_ni (-0.024) (fun v => Fₙ v * N v ^ 2)
    (fun _ ht _ hv => (prices _ ht _ hv).2.2)
    (by rw [Pulse.load_size]; trop [init, budget _ hs, norm3 (p.y s)])
    (fun _ hv => (h.pulse hv).load_step (budget _ hv) (rz _ hv).1 (rz _ hv).2) t ht
  rw [Pulse.load_size] at e
  trop [e, (rz t ht).2, budget _ ht, norm3 (p.y t), (h.pulse ht).fuel_bounds]

/-! ## Weight selection

Choose an NI weight and take the maximum relative to it.
Strict improvement says that the initial variation must be comparable
to this budget (or the maximum is zero).
Use `F` or its inverse as weight (`fuel` is the norm of `F`), according
to which way |z| is going; then `fuel_growth` gives all price comparisons.
-/

private theorem weighted (hs : s ∈ I) (ht : t ∈ I) {w : 𝓡 → 𝓡}
    (hw : NearlyInternalOn w I) (bounds : ∀ t ∈ I, je (-2) ≤ ‖w t‖ ∧ ‖w t‖ ≤ je 2)
    (prices : ∀ M : ℝ, 0 ≤ M → ∀ t ∈ I, ∀ v ∈ uIcc s t,
      Prices Fₙ (fun v => ‖w v‖ * M) v t) :
    ‖p.y t‖ ≤ ‖emissionTimescale‖ * ‖p.y s‖ := by
  have ne (v) (hv : v ∈ I) := norm_pos_iff.mp ((Real.exp_pos _).trans_le (bounds v hv).1)
  obtain ⟨u, hu, m⟩ := h.span.k.exists_max_norm h.span.nonempty
    ((hw.inv ne).smul h.ry.ni)
  let M := ‖(w u)⁻¹ • p.y u‖
  have budget (v) (hv : v ∈ I) : ‖p.y v‖ ≤ ‖w v‖ * M := by
    trop [m v hv, bounds v hv]
  by_cases init : ‖p.y s‖ ≤ je (-0.04) * (‖w s‖ * M)
  · have e := h.improve hs _ (prices M (norm_nonneg _)) budget init hu
    trop [e, budget _ ht, bounds u hu]
  · trop [lt_of_not_ge init, budget _ ht, bounds t ht, bounds s hs]

private theorem rising (hs : s ∈ I) (ht : t ∈ I)
    (up : ∀ t ∈ I, ∀ v ∈ uIcc s t, |p.z v| ≤ |p.z t|) :
    ‖p.y t‖ ≤ ‖emissionTimescale‖ * ‖p.y s‖ := by
  refine h.weighted hs ht h.F_ni ?_ ?_
  · intro v hv
    constructor <;> trop [(h.pulse hv).fuel_bounds]
  intro M hm t ht v hv
  have vi := h.span.sub hs ht hv
  have e := h.rise vi ht (up _ ht _ hv)
  refine ⟨?_, ?_, ?_⟩ <;> trop [e, hm, (h.pulse ht).fuel_bounds, (h.pulse vi).fuel_bounds]

private theorem falling (hs : s ∈ I) (ht : t ∈ I)
    (down : ∀ t ∈ I, ∀ v ∈ uIcc s t, |p.z t| ≤ |p.z v|) :
    ‖p.y t‖ ≤ ‖emissionTimescale‖ * ‖p.y s‖ := by
  have ne := fun v hv =>
    norm_pos_iff.mp ((Real.exp_pos _).trans_le (h.pulse (t := v) hv).fuel_bounds.1)
  refine h.weighted hs ht (h.F_ni.inv ne) ?_ ?_
  · intro v hv
    constructor <;> trop [(h.pulse hv).fuel_bounds]
  intro M hm t ht v hv
  have vi := h.span.sub hs ht hv
  have e := h.rise ht vi (down _ ht _ hv)
  refine ⟨?_, ?_, ?_⟩ <;> trop [e, hm, (h.pulse ht).fuel_bounds, (h.pulse vi).fuel_bounds]

private theorem one_side
    (between : ∀ s ∈ I, ∀ t ∈ I, ∀ v ∈ uIcc s t, |p.z v| ∈ uIcc |p.z s| |p.z t|) :
    Cost p.y I 1 := by
  refine fun s hs t ht => ⟨?_, by simp⟩
  rw [pow_one]
  have sub := h.span.sub hs ht
  have c := h.on (span_uIcc s t) sub
  rcases le_total |p.z s| |p.z t| with hst | hts
  · refine c.rising left_mem_uIcc right_mem_uIcc ?_
    intro u hu v hv
    exact (between s hs u (sub hu) v hv).2.trans (max_le
      ((le_min le_rfl hst).trans (between s hs t ht u hu).1) le_rfl)
  · refine c.falling left_mem_uIcc right_mem_uIcc ?_
    intro u hu v hv
    exact (le_min ((between s hs t ht u hu).2.trans (max_le le_rfl hts))
      le_rfl).trans (between s hs u (sub hu) v hv).1

theorem cost : Cost p.y I 2 := by
  have l := h.pace.level h.span
  refine Bill.cut h.span l 0 1 1 ?_ ?_
  · intro J j ji neg
    refine (h.on j ji).one_side ?_
    intro s hs t ht v hv
    rw [abs_of_nonpos (neg v (j.sub hs ht hv)), abs_of_nonpos (neg _ hs), abs_of_nonpos (neg _ ht)]
    have anti : Antitone (fun x : 𝓡 => -x) := fun _ _ => neg_le_neg
    exact anti.mapsTo_uIcc (l.maps h.span (ji hs) (ji ht) hv)
  · intro J j ji pos
    refine (h.on j ji).one_side ?_
    intro s hs t ht v hv
    rw [abs_of_nonneg (pos v (j.sub hs ht hv)), abs_of_nonneg (pos _ hs), abs_of_nonneg (pos _ ht)]
    exact l.maps h.span (ji hs) (ji ht) hv

end HarmonicTransfer.Bore.Channel

end

end OAI.MathematicalPhysics.NavierStokes
