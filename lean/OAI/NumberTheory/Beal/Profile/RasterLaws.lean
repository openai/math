module
public import OAI.NumberTheory.Beal.Profile.RasterComplete
public import OAI.NumberTheory.Beal.Cut

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
open G

abbrev layer (L : LocalModel B p) (D : Cut) (S : Shape) (a : ℝ) (f : ℝ → ℝ) : L.Screen D.I S :=
  (L.raster D.J S a f).focus D.I (up a)

variable {a b k s t : ℝ} {f g : ℝ → ℝ} {c : B} {D : Cut}
variable [Bose]

local notation "P" => L.raster I S
local notation "ν" => L.μShape I S 1
local notation "V" => L.layer D S

lemma raster_const : P a (fun _ => a) = Probe.tap (up a) :=
  L.raster_laws.const

lemma raster_line (hs : 0 < s) : P a (line a b s) = q L I S a b s :=
  L.raster_laws.hinge hs

lemma raster_defect (hf : Radial a f) (hg : Radial a g) :
    (P a f).defect (P a g) = Asymptotic.const (U B) (cost ν f g) :=
  L.raster_laws.defect hf hg

lemma raster_pull (hf : Radial a f) (hab : a ≤ b) (hc : Score L c k) :
    (P a f).pull (up b) (sc L S c) = P b (bend b k f) :=
  L.raster_laws.tilt hf hab hc.mem hc.av

lemma raster_raise (hf : Radial a f) (hab : a ≤ b) :
    P a f ⊔ Probe.tap (up b) = P b (fun r => max b (f r)) := by
  rw [← pull_one, raster_pull hf hab score_one]
  unfold bend
  simp

lemma raster_mono_ae (hf : Radial a f) (hg : Radial b g)
    (hab : a ≤ b) (h : ∀ᵐ r ∂ν, f r ≤ g r) :
    P a f ≤ P b g := by
  apply (le_sup_left (b := Probe.tap (up b))).trans
  rw [raster_raise hf hab, ← Probe.defect_eq_zero, raster_defect (hf.raise hab) hg,
    Asymptotic.const_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [h, Spectrum.positive] with r h hr
  exact max_eq_right (sub_nonpos.mpr (max_le (hg.le hr) h))

omit [Bose] in
lemma floor_le (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    a ≤ b := by
  obtain ⟨r, e, hr⟩ := (hg.near.and self_mem_nhdsWithin).exists
  exact (hf.le hr).trans ((h r hr).trans_eq e)

lemma raster_mono (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    P a f ≤ P b g :=
  raster_mono_ae hf hg (floor_le hf hg h) (Spectrum.positive.mono h)

lemma raster_congr (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r = g r) :
    P a f = P b g :=
  le_antisymm (raster_mono hf hg fun _ hr => (h _ hr).le)
    (raster_mono hg hf fun _ hr => (h _ hr).ge)

lemma tap_le_raster (hf : Radial a f) : Probe.tap (up a) ≤ P a f := by
  rw [← raster_const]
  exact raster_mono (.const _) hf (fun _ hr => hf.le hr)

lemma raster_le_tap (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ b) :
    P a f ≤ Probe.tap (up b) := by
  rw [← raster_const]
  exact raster_mono hf (.const _) h

lemma raster_cap' (hf : Radial a f) :
    (P a f).cap (up a) = Asymptotic.const (U B) (cost ν f (fun _ => a)) := by
  rw [← Probe.defect_tap_right (tap_le_raster hf), ← raster_const, raster_defect hf (.const _)]

lemma raster_cap (hf : Radial a f) :
    (P a f).cap (up a) = Asymptotic.const (U B) (∫ r, f r - a ∂ν) := by
  rw [raster_cap' hf, cost_base ν hf]

lemma raster_sup (hf : Radial a f) (hg : Radial a g) :
    P a f ⊔ P a g = P a (f ⊔ g) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  apply Probe.eq_of_len (sup_le
    (raster_mono hf hs fun _ _ => le_max_left ..)
    (raster_mono hg hs fun _ _ => le_max_right ..))
  apply sub_left_inj (a := (P a g).len) |>.mp
  rw [← Probe.defect, raster_defect hf hg, cost_eq_sub ν hf hg,
    map_sub, ← raster_cap' hs, ← raster_cap' hg, Probe.cap, Probe.cap, sub_sub_sub_cancel_right]

lemma raster_inf (hf : Radial a f) (hg : Radial a g) :
    P a f ⊓ P a g = P a (f ⊓ g) := by
  have hs : Radial a (f ⊓ g) := hf.inf hg
  have hl : P a (f ⊓ g) ≤ P a f := raster_mono hs hf fun _ _ => min_le_left ..
  symm
  apply Probe.eq_of_len (le_inf hl (raster_mono hs hg fun _ _ => min_le_right ..))
  apply (sub_right_inj (a := (P a f).len)).mp
  rw [← Probe.defect_of_ge hl, ← Probe.defect_eq_sub_inf, raster_defect hf hs, raster_defect hf hg]
  exact congrArg _ <| cost_congr _ fun _ _ => by
    rw [Pi.inf_apply, ← max_sub_sub_left, sub_self]
    rw [max_comm 0 _, max_assoc, max_self]

lemma layer_const : V a (fun _ => a) = Probe.tap (up a) := by
  rw [layer, raster_const, Probe.focus_tap _ D.le]

lemma layer_shift (hf : Radial a f) (t : ℝ) :
    (V a f).shift (up t) = V (a + t) (fun r => f r + t) := by
  rw [layer, Probe.shift_focus _ _ _ D.le, L.raster_laws.shift hf, ← up_add]

lemma layer_raise (hf : Radial a f) (hab : a ≤ b) :
    V a f ⊔ Probe.tap (up b) = V b (fun r => max b (f r)) := by
  rw [layer, Probe.focus_raise _ D.le (up_le hab), raster_raise hf hab]

lemma layer_mono (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    V a f ≤ V b g := by
  have hab := floor_le hf hg h
  apply (le_sup_left (b := Probe.tap (up b))).trans
  rw [layer_raise hf hab]
  exact Probe.focus_mono D.le (raster_mono (hf.raise hab) hg fun r hr => max_le (hg.le hr) (h r hr))

lemma layer_sup (hf : Radial a f) (hg : Radial a g) :
    V a f ⊔ V a g = V a (f ⊔ g) := by
  unfold layer
  rw [← Probe.focus_sup _ _ _ D.le, raster_sup hf hg]

lemma layer_defect (hf : Radial a f) (hg : Radial a g) :
    (V a f).defect (V a g) = Asymptotic.const (U B) (cost (L.μShape D.J S 1) f g) := by
  unfold layer
  rw [Probe.defect_focus _ _ _ D.le, raster_defect hf hg]

lemma layer_pull (hf : Radial a f) (hab : a ≤ b) (hc : Score L c k) :
    (V a f).pull (up b) (sc L S c) = V b (bend b k f) := by
  unfold layer
  rw [pull_sc_raise hab, Probe.pull_focus _ _ _ D.le, Probe.focus_raise _ D.le (up_le hab),
    ← pull_sc_raise hab, raster_pull hf hab hc]

end OAI.NumberTheory.Beal.LocalModel
