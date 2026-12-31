module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Vault

/-!
# Axis windows

Expose a common API in either orientation of the venue.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)


structure Vista where
  e : ℝ →+o Paint K
  lit : ∀ n, Lit p (W.F n) e
  copy : Light p →+* Duet p
  speed (n) : (lit n).Speed
  reg (n) : (W.F n).RadReg e {V.cut}
  seen (i : V.Box) : (W.F i.n).Seen e i.s i.d
  view (n d) {t : ℝ} (ht : 0 ≤ t) : V.Over n {e t, V.cut} d
  run_copy (i : V.Box) (a) : g.run i (copy a) = (lit i.n).act (seen i) a

abbrev X : g.Vista where
  e := V.tx
  lit := V.lx
  copy := Duet.L
  speed := g.lxSpeed
  reg := g.lxReg
  seen i := i.over.left
  view n d _ ht :=
    ⟨(W.F n).guard_mem (by simp) (seam_nonneg g.nn),
      (W.F n).seen_insert _ ht, g.seenR n d _ ht⟩
  run_copy := g.run_L

abbrev Y : g.Vista where
  e := V.ty
  lit := V.ly
  copy := Duet.R
  speed := g.lySpeed
  reg := g.lyReg
  seen i := i.over.right
  view n d _ ht :=
    ⟨(W.F n).guard_mem (by simp) (seam_nonneg g.nn),
      (g.yx n).cap_seen d _ ht, (W.F n).seen_insert _ ht⟩
  run_copy := g.run_R

namespace Vista

variable {g} (v : g.Vista)

abbrev cuts (t : ℝ) : Set (Paint K) := {v.e t, V.cut}

abbrev win (n : ℕ) (d : Paint K) {t : ℝ} (ht : 0 ≤ t) : V.Box := (v.view n d ht).box

abbrev To (i : V.Box) (t : ℝ) : Prop :=
  (W.F i.n).To (v.cuts t) i.d i.s i.d

lemma to_exists (i : V.Box) : ∃ t, 0 ≤ t ∧ v.To i t := by
  obtain ⟨t,ht,h⟩ := v.seen i
  refine ⟨t,ht,le_rfl,(W.F _).den_le ?_⟩
  rintro c (rfl|rfl) hn
  · exact h
  · simpa using i.over.guard.le (i.d - V.cut)

lemma to_long (i : V.Box) (s : ℝ) : ∃ t, 0 ≤ t ∧ s ≤ t ∧ v.To i t := by
  obtain ⟨t,ht,h⟩ := v.to_exists i
  exact ⟨max t s, ht.trans (le_max_left ..), le_max_right ..,
    ((W.F _).shortenTo _ _ _ ht (le_max_left ..)).trans h⟩

lemma to_straight (i : V.Box) {t} (ht : 0 ≤ t) (k : v.To i t) :
    V.Straight (i := v.win i.n i.d ht) (j := i) k.map.f.toAddMonoidHom :=
  .move _ _ le_rfl k

end Vista
end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
