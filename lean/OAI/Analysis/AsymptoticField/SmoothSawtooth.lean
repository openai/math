module

public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Patches
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Glue

/-!
# Regularity of the centered residue and a smooth sawtooth

The branch cut of `cbar` causes no trouble under the absolute value,
or in composition with a smooth cutoff constant near both edges.

For positive period, `csaw` is a regular periodic function and agrees
with the centered residue on its central three quarters. With a
companion cutoff `cshade` it is useful for extending local functions
to periodic ones.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set Filter
open scoped Topology FastCol

variable [Scale] {p x : 𝓡}

/-! ## Floor branches -/

private theorem tile_edge (hp : 0 < p) (x : 𝓡) :
    x - (x + p / 2) / p * p = -(p / 2) := by
  rw [div_mul_cancel₀ _ hp.ne', sub_add_cancel_left]

theorem ni_abs_cbar (p : 𝓡) : NearlyInternal (fun x => |cbar p x|) := by
  rcases le_or_gt p 0 with h | h
  · simpa only [cbar_of_nonpos h] using ni_abs
  simp only [cbar, ite_eq_left h]
  refine NearlyInternalOn.floor_comp
    ((NearlyInternalOn.id.add (.const (p / 2))).div (.const p) (fun _ _ => h.ne'))
    ((NearlyInternalOn.id.fst.sub (NearlyInternalOn.id.snd.mul (.const p))).abs) ?_
  intro x _ _
  dsimp
  rw [sub_one_mul, ← sub_add, tile_edge h, neg_add_eq_sub, sub_half, abs_neg]

theorem regularOn_cbar (p : 𝓡) :
    RegularOn (cbar p) {x | |cbar p x| < p / 2} := by
  rcases le_or_gt p 0 with h | h
  · rw [funext (cbar_of_nonpos h)]
    exact RegularOn.id
  have he : cbar p = fun x => x - cfloor ((x + p / 2) / p) * p :=
    funext fun _ => ite_eq_left h
  nth_rw 1 [he]
  refine RegularOn.floor_comp ((RegularOn.id.add (.const (p / 2))).div (.const p) (fun _ _ => h.ne'))
    (RegularOn.id.fst.sub (RegularOn.id.snd.mul (.const p)))
    ((OpenRep.Iio _).preimage (ni_abs_cbar p)).isOpen isOpen_univ (subset_univ _) ?_
  intro x hx hk
  have hl := (abs_lt.mp hx).1
  rw [cbar, ite_eq_left h, cfloor_eq_self hk, tile_edge h] at hl
  exact (lt_irrefl _ hl).elim

/-! ## Folding a function -/

theorem norm_cbar_le_period (hp : 0 < p) (x : 𝓡) : ‖cbar p x‖ ≤ ‖p‖ := by
  rw [← norm_abs_eq_norm]
  exact norm_mono (abs_nonneg _) ((abs_cbar_le_half hp x).trans (half_le_self hp.le))

/-- Functions with constant tails (at both ends), suitable for folding
at period `p`. -/
def ToFold (p : 𝓡) (f : 𝓡 → 𝓡) : Prop :=
  ∃ r c, r < p / 2 ∧ ∀ y, r < |y| → f y = c

namespace ToFold

variable {f : 𝓡 → 𝓡}

theorem reg (h : ToFold p f) (hf : Regular f) : Regular (fun x => f (cbar p x)) := by
  obtain ⟨r, c, hr, hs⟩ := h
  have hu := (OpenRep.Iio (p / 2)).preimage (ni_abs_cbar p)
  have hv := (OpenRep.Ioi r).preimage (ni_abs_cbar p)
  exact ((hf.after (regularOn_cbar p)).union ((RegularOn.const c).congr (fun _ hy => hs _ hy))
    hu hv).mono fun x _ => (lt_or_ge |cbar p x| _).imp_right (lt_of_lt_of_le hr)

/-- Under a tail cutoff, even across the seam we can compute locally
as if the residue were translation. -/
theorem germ (h : ToFold p f) (x : 𝓡) :
    (fun y => f (cbar p y)) =ᶠ[𝓝 x] fun y => f (y + (cbar p x - x)) := by
  obtain ⟨r, c, hr, hs⟩ := h
  rcases lt_or_ge |cbar p x| (p / 2) with hx | hx
  · exact (cbar_local hx).mono fun _ hy => congrArg f hy
  have hx' : r < |x + (cbar p x - x)| := by rw [add_sub_cancel]; exact hr.trans_le hx
  have h₁ := ((OpenRep.Ioi r).preimage (ni_abs_cbar p)).isOpen
  have h₂ : ContinuousAt (fun y => |y + (cbar p x - x)|) x :=
    (continuousAt_id.add_const _).abs
  filter_upwards [h₁.mem_nhds (hr.trans_le hx), h₂ (Ioi_mem_nhds hx')] with y hy hy'
  exact (hs _ hy).trans (hs _ hy').symm

theorem jetNorm (h : ToFold p f) {P : Set 𝓡} {A : ℝ} (hj : JetBound P f (cbar p x) A) :
    JetBound P (fun y => f (cbar p y)) x A := by
  refine (JetBound.comp_affine (g := f) (cbar p x - x) (.id 𝓡 𝓡) ?_ (mapsTo_id P)).congr ?_
  · rwa [ContinuousLinearMap.id_apply, sub_add_cancel]
  · filter_upwards [h.germ x] with y hy
    rw [ContinuousLinearMap.id_apply, add_comm, hy]

end ToFold

namespace Saw

theorem fold_regular {p r : 𝓡} (hp : 0 < p) {f : 𝓡 → 𝓡} (hf : Regular f)
    (hr : r < p / 2) (hs : ∀ y, r < |y| → f y = 0)
    {P : Set 𝓡} {A : ℝ} (hj : ∀ y, ‖y‖ ≤ ‖p‖ → JetBound P f y A) :
    Regular (fun x => f (cbar p x)) ∧ ∀ x, JetBound P (fun y => f (cbar p y)) x A := by
  have h : ToFold p f := ⟨r, 0, hr, hs⟩
  exact ⟨h.reg hf, fun x => h.jetNorm (hj _ (norm_cbar_le_period hp x))⟩

end Saw

/-! ## Sawtooth -/

/-- Smooth periodic sawtooth (positive period), equal to the centered
residue on its central three quarters. -/
def csaw (p x : 𝓡) : 𝓡 :=
  cgate (-(7 * p / 16)) (7 * p / 16) (p / 16) (cbar p x) * cbar p x

/-- Companion cutoff (positive period), equal to 1 on the central half and 0 past
the central five eighths. -/
def cshade (p x : 𝓡) : 𝓡 :=
  cgate (-(5 * p / 16)) (5 * p / 16) (p / 16) (cbar p x)

theorem periodic_csaw (hp : 0 ≤ p) : Function.Periodic (csaw p) p := by
  intro x; simp only [csaw, cbar_periodic hp x]

theorem periodic_cshade (hp : 0 ≤ p) : Function.Periodic (cshade p) p := by
  intro x; simp only [cshade, cbar_periodic hp x]

private theorem width_pos (hp : 0 < p) : 0 < p / 16 := div_pos hp (by norm_num)

private theorem width_norm (p : 𝓡) : ‖p‖ ≤ ‖p / 16‖ := by
  rw [norm_div, norm_ofNat_col, div_one]

namespace Saw

private theorem off {r : 𝓡} (hp : 0 < p) (x : 𝓡) (hx : r < |x|) :
    cgate (-r) r (p / 16) x = 0 :=
  by_contra fun h => hx.not_gt (cgate.abs_lt (width_pos hp) h)

private theorem saw (hp : 0 < p) :
    Regular (csaw p) ∧ ∀ x, JetBound {v | ‖v‖ ≤ ‖p‖} (csaw p) x ‖p‖ := by
  refine fold_regular hp ((cgate.reg _ _ _).mul .id) (r := 7 * p / 16) (by linarith)
    (fun y hy => mul_eq_zero_of_left (off hp y hy) _) ?_
  exact fun y hy => ((cgate.jetNorm (width_norm p)).mul (.id hy fun _ h => h)).mono (one_mul _).le

private theorem shade (hp : 0 < p) :
    Regular (cshade p) ∧ ∀ x, JetBound {v | ‖v‖ ≤ ‖p‖} (cshade p) x 1 := by
  exact fold_regular hp (cgate.reg _ _ _) (r := 5 * p / 16) (by linarith)
    (off hp) (fun _ _ => cgate.jetNorm (width_norm p))

end Saw

theorem regular_csaw (hp : 0 < p) : Regular (csaw p) := (Saw.saw hp).1

theorem regular_cshade (hp : 0 < p) : Regular (cshade p) := (Saw.shade hp).1

theorem cjet_csaw (hp : 0 < p) (x : 𝓡) :
    JetBound {v | ‖v‖ ≤ ‖p‖} (csaw p) x ‖p‖ := (Saw.saw hp).2 _

theorem cjet_cshade (hp : 0 < p) (x : 𝓡) :
    JetBound {v | ‖v‖ ≤ ‖p‖} (cshade p) x 1 := (Saw.shade hp).2 _

theorem norm_dirDerivWithin_csaw (hp : 0 < p) (x : 𝓡) : ‖dirDerivWithin univ 1 (csaw p) x‖ ≤ 1 := by
  have h := ((cjet_csaw hp x).cd (show p • (1 : 𝓡) ∈ _ from by simp)).norm
  rw [dirDerivWithin, map_smul, norm_smul] at h
  exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) (norm_pos_iff.mpr hp.ne')

theorem cshade_mem (p x : 𝓡) : cshade p x ∈ Icc 0 1 := cgate.mem ..

theorem cshade_one (hp : 0 < p) (hx : |cbar p x| ≤ p / 4) : cshade p x = 1 :=
  cgate.one_of_abs_le (width_pos hp) (hx.trans_eq (by ring))

theorem cshade_support (hp : 0 < p) (h : cshade p x ≠ 0) : |cbar p x| < 5 * p / 16 :=
  cgate.abs_lt (width_pos hp) h

theorem abs_csaw_le_half (hp : 0 < p) (x : 𝓡) : |csaw p x| ≤ p / 2 := by
  rw [csaw, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cgate.abs_le ..)).trans (abs_cbar_le_half hp x)

theorem csaw_eq_cbar (hp : 0 < p) (hx : |cbar p x| ≤ 3 * p / 8) :
    csaw p x = cbar p x := by
  rw [csaw, cgate.one_of_abs_le (width_pos hp) (hx.trans_eq (by ring)), one_mul]

theorem csaw_eq (hp : 0 < p) (hx : |x| ≤ 3 * p / 8) : csaw p x = x := by
  have h := abs_lt.mp (hx.trans_lt (show _ < p / 2 by linarith))
  exact (csaw_eq_cbar hp ((abs_cbar_le ..).trans hx)).trans (cbar_of_mem ⟨h.1.le, h.2⟩)

/-! ### Two charts

On the support (nonvanishing set) of `cshade`, `csaw` gives a branch of the
identity mod `p`; on the support of `1 - cshade` use its half-period translate. -/

theorem csaw_left (hp : 0 < p) (hx : cshade p x ≠ 0) :
    ∃ k ∈ cInt, csaw p x = x + k * p := by
  rw [csaw_eq_cbar hp ((cshade_support hp hx).le.trans (by linarith))]
  exact cbar_eq_add ..

private theorem antipode (hp : 0 < p) (x : 𝓡) :
    |cbar p (x - p / 2)| ≤ p / 2 - |cbar p x| := by
  obtain ⟨lo, hi⟩ := cbar_mem hp x
  rcases le_total 0 (cbar p x) with h | h
  · rw [abs_of_nonneg h, sub_eq_add_neg, ← cbar_cbar_add, ← sub_eq_add_neg]
    exact (abs_cbar_le ..).trans_eq (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hi)])
  · rw [abs_of_nonpos h, sub_neg_eq_add, add_comm,
      ← cbar_periodic hp.le, show x - p / 2 + p = x + p / 2 by ring, ← cbar_cbar_add]
    exact (abs_cbar_le ..).trans_eq (abs_of_nonneg (neg_le_iff_add_nonneg.mp lo))

theorem csaw_right (hp : 0 < p) (hx : cshade p x ≠ 1) :
    ∃ k ∈ cInt, csaw p (x - p / 2) + p / 2 = x + k * p := by
  have h : p / 4 < |cbar p x| := lt_of_not_ge fun hh => hx (cshade_one hp hh)
  rw [csaw_eq_cbar hp ((antipode hp x).trans (by linarith))]
  obtain ⟨k, hk, e⟩ := cbar_eq_add p (x - p / 2)
  exact ⟨k, hk, by rw [e, add_right_comm, sub_add_cancel]⟩

end AsymptoticField

end

end OAI.Analysis
