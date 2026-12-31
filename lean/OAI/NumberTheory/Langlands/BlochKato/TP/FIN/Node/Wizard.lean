module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Fog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.ToneSpeed
public import OAI.NumberTheory.Langlands.BlochKato.TP.RCEnd

/-!
# Tone gaze on cap layers

Actions with layerwise speeds. After passing through the p-tower and
rationalizing we obtain an isometric climber meeting the depth requirements
for the near part of the vertical argument.

The `Wizard` condition is on scalar nodes (no patch decode):
a cap-cap action in the right axis, given by a speedy light at each layer.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Studio Local CMP
open scoped LiftChain Tower

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R]
namespace Node

lemma twist_zero (N : Node K R) : N.twist 0 = 0 := by simp [twist]

abbrev Magic (N : Node K R) (p : ℕ) [Fact p.Prime] (d : Holes) (x : ℕ) :=
  Light p →+* (N.cap d (tuner p) x ⟶l N.cap d (tuner p) x)

structure Wizard (N : Node K R) (p : ℕ) [Fact p.Prime] (d : Holes) (x : ℕ)
    (act : N.Magic p d x) : Prop where
  right (m) : ∃ l : Lit p (N.W.F m) (timer p (tack K x)),
    l.Speed ∧ ∀ r, (act r).f m = l.capOne N.cuts (N.twist d) r

variable {N : Node K R} {p : ℕ} [Fact p.Prime] {d : Holes} {x : ℕ}

abbrev sights (act : N.Magic p d x) :=
  (N.cap d (tuner p) x).sectionsActL p act

namespace Wizard

variable {act : N.Magic p d x} (w : N.Wizard p d x act)
    {T} (h : N.Handle p T)
    {t : Tone p} {a b : ℝ}
include w


lemma stable (r) (s) {x₀} (hx₀ : x₀ ∈ N.fog p d (tuner p) x s) :
    sights act r x₀ ∈ N.fog p d (tuner p) x s := by
  let op := (act r).cycles 0
  change ((N.look _ _ _ _).L p) (op.L p x₀) = 0
  rw [←LinearMap.comp_apply, ←Tower.Hom.comp_L]
  refine Tower.vanish_on_L (N.look d (tuner p) x s) _ (fun m y hy => Subtype.ext ?_) hx₀
  obtain ⟨l, _, e⟩ := w.right m
  let v := duration (tuner p) s
  let π := (N.W.F m).capEval [timer p (tack K x)] N.cuts (N.twist d) v (dnonneg ..)
  change π.f (((act r).f m).f y.1) = 0
  have hy' : π.f y.1 = 0 := congrArg Subtype.val hy
  rw [e r]
  exact (l.capOne_eval _ _ v _ r y.1).trans ((congrArg _ hy').trans (map_zero _))

lemma drop (ht : t.Pitch a b) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ a * Real.log p)
    (x₀) : sights act (Light.lift t) x₀ ∈ N.fog p d (tuner p) x s := by
  let op := (act (Light.lift t)).cycles 0
  change ((N.look _ _ _ _).L p) (op.L p x₀) = 0
  rw [←LinearMap.comp_apply, ←Tower.Hom.comp_L]
  refine Tower.vanish_L _ (fun m y => Subtype.ext ?_) x₀
  obtain ⟨l,hl,e⟩ := w.right m

  change ((N.W.F m).capEval _ _ _ _ (dnonneg (tuner p) s)).f
    (((act (Light.lift t)).f m).f y.1) = 0
  rw [e]
  have low : duration (tuner p) s ≤ a := by
    rw [dur _ hs]; exact (div_le_iff₀ (tuner p).pos).mpr hs'
  exact hl.cap_send_tone ht.ne _ (fun z => low.trans (ht.low z)) y.1

include h

lemma inj (ht : ∀ y, t y ≠ 0) (m) :
    Injective (((act (Light.lift t)).cycles 0).f m) := by
  refine cycles_inj (f := (act (Light.lift t)).f m) ?_ _
  obtain ⟨l,hl,e⟩ := w.right m
  rw [e]
  exact hl.cap_inj_tone (h.rad m (tuner p) x) ht

lemma rise (ht : t.Pitch a b) (s : ℝ) (hs' : b * Real.log p ≤ s) :
    N.fog p d (tuner p) x s ≤ LinearMap.range (sights act (Light.lift t)) := by
  intro x₀ hx₀
  refine Tower.lift_kernel_L _ (N.look d (tuner p) x s) (w.inj h ht.ne)
    (fun m y hy => ?_) hx₀
  change ∃ z, ((act (Light.lift t)).f m).cycles 0 z = y
  obtain ⟨l,hl,e⟩ := w.right m
  rw [e]
  have high : b ≤ duration (tuner p) s :=
    ((le_div_iff₀ (tuner p).pos).mpr hs').trans (le_max_right ..)
  exact hl.cap_image_cycles_tone (h.rad m (tuner p) x) ht.ne (dnonneg ..)
    (fun z => (ht.high z).trans high) 0 y (congrArg Subtype.val hy)


lemma climb (ht : t.Pitch a b) (ha : 0 < a) (hb : 0 ≤ b) :
    Climb (N.fog p d (tuner p) x) (sights act (Light.lift t))
      (a * Real.log p) (b * Real.log p) where
  pos := mul_pos ha (tuner p).pos
  nonneg := mul_nonneg hb (tuner p).pos.le
  send n s hs hs' := by
    rw [←map_pow, ←map_pow]
    exact w.drop (ht.pow n) s hs (by rwa [mul_assoc])
  got n s hs' := by
    rw [←map_pow, ←map_pow]
    exact w.rise h (ht.pow n) s (by rwa [mul_assoc])

lemma gaze (ht : t.Pitch a b) (ha : 0 < a) (hb : 0 ≤ b)
    (hx : x ∈ T) {D : ℝ} (hD : 0 < D) :
    ((N.Tail d (tuner p) x).gauge p).DepthZ
      (altimeter (N.fog p d (tuner p) x) D) (sights act (Light.lift t)) := by
  have bgt := (h.tail_flat d (tuner p) hx).budget
  exact (w.climb h ht ha hb).depthZ hD (h.fog_depth d (tuner p) hx hD)
    (Tower.Hom.iso_L _ bgt bgt (w.inj h ht.ne)) bgt.gauge_complete

end Wizard

lemma Wizard.cover {act : N.Magic p d N.x} (w : N.Wizard p d N.x act)
    {T} (h : N.Handle p T) {t : Tone p} {a b : ℝ}
    (ht : t.Pitch a b) (ha : 0 < a) (hb : 0 ≤ b) {e : Holes} (he : d ≤ e) :

    ∃ k : ℕ, ∀ v,
      (sights act (Light.lift t)^k) v ∈ LinearMap.range (((N.up he).tail (tuner p) N.x).L p) := by
  rw [←h.fog_eq_up (tuner p) he rfl]
  exact (w.climb h ht ha hb).deep (sub_nonneg.mpr (he _))

end Node

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
