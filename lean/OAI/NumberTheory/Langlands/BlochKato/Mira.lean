module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Price
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Hears
import OAI.NumberTheory.Langlands.BlochKato.Cal.ChannelTable

/-!
# Oriented circuits for SR

A screen has a fixed pattern. Calibration at flipped sites corresponds
to wiring the *same* pattern with inverted leg requests. Hence, if we
read this circuit on the oriented singleton kits (sides swapped and
colors negated), the wiring table again has the familiar form.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {I : Type}

def Cal.LegList.orient {C : Reel K} {k : I → ℕ} (L : LegList C k) (o : Bool) :=
  if o then L.check else L

namespace SR.Screen

open Analysis.Langlands

variable (T : Screen B S)

/-- Complex audio of a leg matrix. -/
def audio (T : Screen B S) (z : TimeGroup B.C.base.G) :=
  (Age.rt z)⁻¹ • T.music.U z.2

private theorem audio_eq (z) : T.audio z = blowUp n (B.τ.U z) := by
  rw [Reel.Tint.U, Reel.Tint.rep, T.cast.weight, blowUp_smul]
  simp only [audio, Age.rt, ← Real.exp_neg, Int.cast_one, one_mul, neg_div]
  rfl

variable (U : UFrame I) (π : I → T.I) (o : Bool)
  (L : LegList B.C (fun i => T.k (π i)))

/-- Oriented circuit. -/
def wires : Circuit U.f (fun i => T.Letter (π i)) (Blocks n T.top) :=
  T.pattern.circuit U (fun i => T.k (π i)) (fun i => T.pick (π i)) (L.orient o)

private theorem tunes :
    Tunes T.pattern U _ (fun i => T.pick (π i)) (L.orient o) (T.wires U π o L) :=
  T.pattern.tunes ..

theorem wire_fixed (b j s t) (a : B.D.R) :
    T.wires U π o L (kit n b j s).stack (kit n b j t).stack
      (fun i => B.D.red (T.k (π i)) a • 1) (B.D.active a • 1) := by
  cases b
  · exact (T.tunes U π o L).fixed (.d () j) s t a
  · exact (T.tunes U π o L).fixed (.c () j) s t a

theorem wire_level (b j s t) :
    T.wires U π o L (kit n b j s).stack (kit n b j t).stack 1 1 := by
  cases b
  · exact (T.tunes U π o L).level (.d () j) s t
  · exact (T.tunes U π o L).level (.c () j) s t

theorem wire_pick (b j s t) {u : I → ℂ} {z}
    (hu : Tendsto u U.f (𝓝 z)) :
    T.wires U π o L (kit n b j s).stack (kit n b j t).stack
      (fun i => T.pick (π i) (u i) • 1) (z • 1) := by
  cases b
  · exact (T.tunes U π o L).rounded (.d () j) _ _ hu
  · exact (T.tunes U π o L).rounded (.c () j) _ _ hu

section
variable {L} {g : ∀ i, T.Label (π i)} {z : TimeGroup B.C.base.G}
  (h : L g z)

include h

theorem chk : L.orient true (fun i => (g i)⁻¹) z⁻¹ := by
  simp [LegList.orient, LegList.check, h]

theorem wire_op (j s t) :
    T.wires U π o L (portKit n o false j s).stack (portKit n o true j t).stack
      (fun i => T.V (π i) (g i)) (T.audio z) := by
  rw [audio_eq]
  have w := T.tunes U π o L
  cases o
  · exact w.op h () j s t
  · have r := w.opInv (chk T π h) (T.cast.pattern_valid _)
      (.of_forall fun _ => T.cast.dye ..) (T.cast.paint _) () (j.turn true) s t
    simp only [inv_inv] at r
    exact r

theorem wire_inv (j s t) :
    T.wires U π o L (portKit n o true j s).stack (portKit n o false j t).stack
      (fun i => T.V (π i) (g i)⁻¹) (T.audio z⁻¹) := by
  rw [audio_eq]
  have w := T.tunes U π o L
  cases o
  · exact w.opInv h (T.cast.pattern_valid _)
      (.of_forall fun _ => T.cast.dye ..) (T.cast.paint _) () j s t
  · exact w.op (chk T π h) () (j.turn true) s t

omit h in
private theorem direct (b : Bool) (j j' : Shade T.top) (s t)
    (hL : L.orient o g z) :
    T.wires U π o L (kit n b j s).stack (kit n b j' t).stack
      (fun i => ((B.F.omega _ (g i)) ^ (j'.val-j.val)).val • 1)
      ((Real.exp (-((j'.val-j.val:ℤ) : ℝ)*z.1.toAdd) : ℂ) • 1) := by
  have e : T.pattern.e j' - T.pattern.e j = j'.val - j.val := by simp [Cast.pattern]
  rw [← e]
  have w := T.tunes U π o L
  cases b
  · exact w.dWire hL (T.cast.pattern_valid _)
      (.of_forall fun _ => T.cast.dye ..) (T.cast.paint _) () j j' s t
  · exact w.c hL () j j' s t

theorem wire_tate (b j j' s t) :
    T.wires U π o L (portKit n o b j s).stack (portKit n o b j' t).stack
      (fun i => ((B.F.omega _ (g i)) ^ (j'.val-j.val)).val • 1)
      ((Real.exp (-((j'.val-j.val:ℤ) : ℝ)*z.1.toAdd) : ℂ) • 1) := by
  cases o
  · exact T.direct U π false _ j j' s t h
  · have e : (j'.turn true).val - (j.turn true).val = -(j'.val-j.val) := by
      simp [Shade.turn]; omega
    have r := T.direct U π true (true ^^ b) s t (chk T π h)
      (j := j.turn true) (j' := j'.turn true)
    rw [e] at r
    simp only [map_inv, zpow_neg, inv_zpow, inv_inv, Prod.fst_inv, toAdd_inv,
      Int.cast_neg, neg_neg, mul_neg, neg_mul] at r ⊢
    exact r

end

/-- Aligned calibration premises for the oriented circuit. -/
abbrev Hears {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    (e : ∀ _i, _) (w : ∀ i, Ω i) :=
  Cal.Hears T.pattern U (fun i => T.k (π i)) (speed n) (fun i => T.pick (π i))
    (fun i => T.loom (π i)) e w (L.orient o)

namespace Running

variable {T U π} (h : T.Running)
include h

theorem fine (i) : (T.E i).Fine where
  toSound := h.sound false i
  split := h.split i
  law_rel := (h.rel false i).1
  law_axis b _ hp := (h.axis false i b _ hp).1
  law_ray hp _ ht := (h.ray false i _ _ hp ht).1
  prism_rel := (h.rel false i).2
  prism_axis b _ hp := (h.axis false i b _ hp).2
  prism_ray hp _ ht := (h.ray false i _ _ hp ht).2

theorem hears_rel (o : Bool) {w}
    (hw : Hits T.U (fun i => TimeGroup.kappa (T.Gr i)) U π w)
    (hb : ∃ L : ℝ, ∀ᶠ i in U.f, |(w i).1.toAdd| ≤ L) :
    T.Hears U π o (LegList.atPos U _ w) (fun i => (T.view o (π i)).rel) w := by
  cases o
  · exact h.pat.hears_rel h.fine hw hb
  · exact h.pat.hears_flip_rel h.fine hw hb

theorem hears_axis (o b : Bool) {p} (hp : p ∈ B.C.good) {w}
    (hw : Hits T.U (fun i => phaseMeasure (T.Gr i) p) U π w) :
    T.Hears U π o LegList.empty (fun i => (T.view o (π i)).axis b p) w := by
  cases o
  · exact h.pat.hears_axis h.fine b hp hw
  · exact h.pat.hears_flip_axis h.fine b hp hw

theorem hears_ray (o : Bool) {p} (hp : p ∈ B.C.good) {t} (ht : 0 < t) {w}
    (hw : Hits T.U (fun i => legMeasure (T.Gr i) p) U π w) :
    T.Hears U π o (LegList.around U _ w) (fun i => (T.view o (π i)).ray p t) w := by
  cases o
  · exact h.pat.hears_ray h.fine hp ht hw
  · exact h.pat.hears_flip_ray h.fine hp ht hw

end Running

end SR.Screen
end OAI.NumberTheory.Langlands.BlochKato
