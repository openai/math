module
public import OAI.NumberTheory.RankCircuits.Torque.Toll.Gilt
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Archive
public import OAI.NumberTheory.RankCircuits.Torque.Probe.Tailored
public import OAI.NumberTheory.RankCircuits.Torque.Probe.CutTest


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
set_option synthInstance.maxSize 4096

namespace Prism.Rotor

variable {z : Archive} {s : Slot} {p : HPrime}
variable (hs : z.main.Live s) (hp : z.main.Has p)

open HX.Obj Stairs
local notation "b" => z.hawser.hot s p Mode.sep

abbrev thinTail (z : Archive) (s) (p) (a) :=
  z.main.paint s p Mode.sep (z.main.res s (z.main.notch s a)).ker

include hs hp

lemma thin_anti : Antitone (thinTail z s p) :=
  fun _ _ le => (z.main.home s .sep).red_mono hp
    (ker_le (z.main.res_comp hs (z.main.notch_le ..) (z.main.notch_mono s le)))

lemma thin_low (a) : thinTail z s p a ≤ z.main.tailY s p Mode.sep a := by
  have sp := z.main.home_spec_res hs (z.main.notch_le s a) hp z.main.valid_sep
  unfold Plates.tailY
  rw [← Hom.preimage_bot, ← Hom.image_le]
  apply (sp.red_image _).trans
  rw [show ∀ t, (z.main.res s t).image (z.main.res s t).ker = ⊥ from
      fun _ => eq_bot_iff.mpr (Hom.image_le.mpr le_rfl),
    Curve.Bundle.red_bot _ hp]

lemma thin_free (a) : (thinTail z s p a).Free z.main.B
    (z.main.unit * z.main.G.res s.mu - z.main.unit * z.main.G.res (z.main.notch s a).mu) := by
  have e := z.main.notch_le s a
  rw [← z.main.dim_X hs, ← z.main.dim_X (hs.mono e), z.main.unit_eq, one_mul, one_mul, ← ker_dim (z.main.res_surj hs e)]
  exact (z.main.home s .sep).free_red hp _

variable {d : ℝˢ} (hd : 0 < d) (md : z.main.G.Mod d)
local notation "ramp" => Flag.scale (z.main.rampY s p Mode.sep) d md

include hd

lemma ramp_thin (x) : (ramp).cut x = thinTail z s p (tooth z s (x/d)) := by
  rw [Flag.cut_scale hd,z.main.rampY_cut hs hp]; rfl

lemma ramp_mask (c : Pas.Swatch z.Spect) (x) :
    ((b).mask c).image ((ramp).cut x) ≤ (ramp).cut x := by
  have g := (z.hawser.cold_covers hs).ok_mask c
  rw [Flag.cut_scale hd,Square.Station.rampY,z.main.cut_dyHome _ hp]
  exact (z.hawser.home_spec_seat hs hp z.main.valid_sep g).red_maps
    (z.main.rampX_ver hs (z.hawser.cheap g) _)

lemma lowButton {Y} {f} (st : (b).Striped f Y)
    (x) (c : Pas.Swatch z.Spect) (a)
    (k : ∀ i, c i = std true → tooth z s ((x - f i) / d) ≤ a) :
    ((b).mask c).image (thinTail z s p a) ≤ (Y + ramp).cut x := by
  apply Flag.le_cut_add_test.mpr
  intro i j le
  by_cases h : ∀ l, c l = std true → i ≤ f l
  · apply le_sup_of_le_left
    rw [st]
    refine (Hom.image_mono _ le_top).trans ((z.hawser.hot_covers hs hp (by trop)).range_mask_le ?_)
    simpa only [patch_eq]
  push Not at h
  obtain ⟨l,e,lt⟩ := h

  apply le_sup_of_le_right
  refine (Hom.image_mono _ ?_).trans (ramp_mask hs hp hd md c j)
  rw [ramp_thin hs hp hd]
  apply thin_anti hs hp
  exact (tooth_mono s (div_le_div_of_nonneg_right (by linarith) hd.le)).trans (k l e)

lemma highButton {Y} {f} (st : (b).Striped f Y)
    (x) (c : Pas.Swatch z.Spect) (a)
    (k : ∀ i, c i = std true → a ≤ tooth z s ((x - f i) / d)) :
    ((b).mask c).image ((Y + ramp).cut x) ≤ z.main.tailY s p Mode.sep a := by
  rw [Hom.image_le, Flag.cut_add_le]
  intro i j le
  rw [← Hom.image_le]
  by_cases h : ∃ l, c l = std true ∧ i ≤ f l
  · obtain ⟨l,e,u⟩ := h
    refine ((Hom.image_mono _ inf_le_right).trans (ramp_mask hs hp hd md c j)).trans ?_
    rw [ramp_thin hs hp hd]
    exact (thin_anti hs hp ((k l e).trans
      (tooth_mono s (div_le_div_of_nonneg_right (by linarith) hd.le)))).trans (thin_low hs hp _)
  rw [st]
  have cc := z.hawser.hot_covers hs hp (m:=.sep) (by trop)
  refine (Hom.image_mono _ (inf_le_left.trans
    (cc.range_mask_le (d:=toggle c) ?_))).trans ?_
  · intro l v
    have n e := h ⟨l,e,(patch_eq ..).mp v⟩
    standardize with n; simp_all

  · rw [Hom.range, ← Hom.image_comp]
    change ((b).mask c * (b).mask (toggle c)).image ⊤ ≤ _
    rw [cc.mask_toggle]
    exact Hom.image_le.mpr fun _ _ _ => by simp
