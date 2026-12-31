module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symb
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ResonanceTuning.Score
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrozenBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pulse

/-!
# Spin signal at the core: specification
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Spin

open Analysis.AsymptoticField
open scoped FastPack FastCol

variable [Scale]


section

open Label ResonanceTuning

/-- Phase unwinding at any label. -/
def dechirp (s : Qpkt) (l : Label) (t z y q : 𝓡) : 𝓒 :=
  Frozen.dechirp (ω l * t) s l t y q z

/-- Small factor for elastic effects in pressure transmission on the spin bank. -/
abbrev bend : 𝓡 := cpowN (-Ex.e)
abbrev tolerance : ℝ := Real.exp (-0.1 * Ex.D)

/-- Wing out through the range used for spinning populations,
with a little margin. -/
def Wing (u : 𝓡) := ∃ v, |v| ≤ (2 : 𝓡) ∧ ‖C * u - v‖ < 1

variable [Capacity]

/-- Primary detuning at resonance with speed q. -/
def detune (i : trios.Idx) (q : 𝓡) :=
  ω (trios.primary i) / q - k (trios.primary i)

/-- An ideal complex amplitude (`top`) and depth slope (`kick`, expressed
in `bend` units), as functions of primary index, time and detuning.
We need the amplitude close both to an explicit profile (in `Clear`) and
to the appropriately normalized spin coefficient (in `At`).
The former comparison has more modest power saving but through
frequency jets on natural scales. -/
structure Signal where
  top : trios.Idx → 𝓡 → 𝓡 → 𝓒
  kick : trios.Idx → 𝓡 → 𝓡 → 𝓒

/-- On the spinning bank, a spinning primary `i` and observation time and speed
on the wing of that resonance. -/
structure Station where
  i : trios.Idx
  t : 𝓡
  q : 𝓡
  spin : trios.Spin i
  ht : t ∈ timeTile.dom
  hq : q ∈ qBand.dom
  wing : Wing (detune i q)

namespace Station

variable (p : Station)

abbrev L := trios.primary p.i
abbrev u := detune p.i p.q

abbrev gain : 𝓒 := -im p.L / p.q

end Station

abbrev dechirpError := tolerance * ‖bend‖

variable [Dispersion.Data]

/-- Signal size, including the charge ramp. -/
def size (t u : 𝓡) : ℝ := ‖amp t‖ * ‖X‖ / Dispersion.decay u

abbrev Station.level (p : Station) := size p.t p.u

namespace Signal

structure Clear (g : Signal) (i : trios.Idx) (t u : 𝓡) : Prop where
  regular : RegularOn (g.top i t) Dispersion.zone
  /-- Approximation, small through jets even in the wings. -/
  top : JetBound (Dispersion.dirs u) (fun v => g.top i t v - (amp t * X * Dispersion.model i v : 𝓡)) u
          (Real.exp (-0.01 * Ex.x) * size t u)
  /-- Radial variation signal (only values needed). -/
  kick : ‖g.kick i t u‖ ≤ size t u
  strong : ‖cre (g.kick i t u)‖ = size t u

/-- Signal through errors in torque (per-label), at a spinning station. -/
structure At (g : Signal) (s : Qpkt) (p : Station) : Prop where
  clear : g.Clear p.i p.t p.u
  base (y) (hy : y ∈ yBand.dom) :
    ‖dechirp s p.L p.t edge y p.q - p.gain * g.top p.i p.t p.u‖ ≤ tolerance * p.level
  depth (y) (hy : y ∈ yBand.dom) :
    ‖dechirp s p.L p.t edge y p.q - dechirp s p.L p.t edge 0 p.q -
      p.gain * (bend * y * g.kick p.i p.t p.u)‖ ≤ dechirpError * p.level
  high (n : ℤ) (hn : 2 ≤ n) (y) (hy : y ∈ yBand.dom) :
    ‖dechirp s (n • p.L) p.t edge y p.q‖ ≤ dechirpError * p.level

end Signal

/-- Signal at the edge cut. -/
def Sound (g : Signal) (s : Qpkt) : Prop := ∀ p : Station, g.At s p

end

/-!
## Signal and wing sizes
-/

section

open Set ResonanceTuning

variable {u : 𝓡}

lemma Wing.far (hu : Wing u) : |C * u| ≤ 3 := by
  obtain ⟨v, hv, hc⟩ := hu
  have h : |C * u - v| ≤ 1 := (col_abs_lt zero_le_one (by rwa [norm_one])).le
  rw [← sub_add_cancel (C * u) v]
  exact (abs_add_le ..).trans ((add_le_add h hv).trans (by norm_num))

lemma Wing.zone (hu : Wing u) : u ∈ Dispersion.zone := by
  change ‖u‖ ≤ ‖rho‖
  trop [norm_le_of_abs_le hu.far]

lemma Wing.of_small (hu : Wing u) {v} (h : ‖v - u‖ < ‖rho‖) : Wing v := by
  obtain ⟨a, h1, h2⟩ := hu
  refine ⟨a, h1, ?_⟩
  have e : C * v - a = C * (v - u) + (C * u - a) := by ring
  rw [e]
  trop [h, h2]

variable [Capacity] [Dispersion.Data]

lemma decay_pos (u : 𝓡) : 0 < Dispersion.decay u := by unfold Dispersion.decay; positivity

lemma crit_ne {i} (h : Dispersion.Shape i) (hu : u ∈ Dispersion.zone) :
    Dispersion.crit i u ≠ 0 :=
  norm_pos_iff.mp (by rw [h.norm_crit hu]; trop [decay_pos u])

lemma size_nonneg (t u : 𝓡) : 0 ≤ size t u := div_nonneg (by positivity) (decay_pos _).le

lemma size_eq {i} (h : Dispersion.Shape i) (t u : 𝓡) :
    ‖amp t * X * Dispersion.model i u‖ = size t u := by
  rw [norm_mul, h.norm_model, norm_mul, size, div_eq_mul_inv]

lemma Signal.Clear.top_jet {g : Signal} {i t} (hc : g.Clear i t u)
    (h : Dispersion.Shape i) : JetBound (Dispersion.dirs u) (g.top i t) u (size t u) := by
  have j := (JetBound.const (amp t * X)).mul (h.jet_model u)
  have ht := hc.top.add j.ofReal
  simp only [sub_add_cancel] at ht
  refine ht.mono ?_
  unfold size
  trop [decay_pos u]

end

/-!
## Resonance at a spinning station
-/

section

open Label

/-- Label near resonance, an invariant in transit. -/
def Near (q : 𝓡) (l : Label) : Prop := ‖k l * q - ω l‖ < 1

variable {q : 𝓡} {l : Label}

lemma near_of (hq : ‖q‖ = 1) (h : ‖ω l / q - k l‖ < 1) : Near q l := by
  rwa [div_sub' (norm_ne_zero_iff.mp (hq.symm ▸ one_ne_zero)), norm_div, hq,
    div_one, norm_sub_rev, mul_comm] at h

variable [Capacity]

omit [Scale] in
lemma primary_k (i) : isK (trios.primary i) := (trios.active_primary _).isK

namespace Station

variable (p : Station)

lemma qnorm : ‖p.q‖ = 1 := norm_of_mem_qBand p.hq
lemma qne : p.q ≠ 0 := norm_ne_zero_iff.mp (p.qnorm.symm ▸ one_ne_zero)
lemma label : isK p.L := primary_k _

lemma mode : m p.L ≠ 0 := by
  rw [trios.m_primary]
  unfold FrequencyGraph.m
  split
  · exact neg_ne_zero.mpr p.spin
  · exact p.spin

lemma charge : Label.charge p.L = 1 := trios.charge_primary _

lemma near : Near p.q p.L :=
  near_of p.qnorm ((show ‖p.u‖ ≤ ‖rho‖ from p.wing.zone).trans_lt (by trop))

lemma gain_norm : ‖p.gain‖ = 1 := by trop [norm_im_eq p.mode, p.qnorm]

lemma high_k {a : ℤ} (ha : a ≠ 0) : isK (a • p.L) := by
  by_contra h
  have e := charge_eq_zero h
  rw [map_zsmul, p.charge, smul_eq_mul, mul_one] at e
  exact ha e

variable [Dispersion.Data]

lemma floor : 0 ≤ p.level := size_nonneg ..

end Station

end

end HarmonicTransfer.Spin

end

end OAI.MathematicalPhysics.NavierStokes
