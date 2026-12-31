module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh.Stamps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds

/-!
# Sliding coins

Rises are the intended ones on coins at any source price,
including when a box width is negative (zero source).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh

open Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}
  {d v : ℕ →₀ Pole K}

private lemma subsingleton {m : ℕ} [NeZero m]
    (rect : (D.rect (.pair m)).Rect)
    (low : ¬ BoxHigh D.b d) : Subsingleton (D.X (.pair m) d) := by
  obtain ⟨i,h⟩ := not_forall.mp low
  have w : ((D.rect (.pair m)).weight d).w i ≤ 0 := le_of_lt (lt_of_not_ge h)
  refine (rect.stone d).subsingleton_of_length_eq_zero ?_
  rw [rect.length, RR.Weight.vol_one _ i, max_eq_right w, zero_mul, ENNReal.ofReal_zero]

lemma rise_mint
    (rect : ∀ (m) [NeZero m], (D.rect (.pair m)).Rect)
    (sound : B.strings.Sounds T)
    (le : d ≤ v) (x : Coins (D := D) T d) :
    (rim B.bass T).rise d v (mint B T x) =
      mint B T (T.extend (D.boost .elliptic d v) x) := by
  by_cases h : BoxHigh D.b d
  · exact sound.rise_lat h le x
  have hx : x = 0 := T.eq_of_eventually (.of_forall fun _ =>
    BellTower.ext _ fun m _ => (subsingleton (rect m) h).elim _ _)
  rw [hx]
  simp only [map_zero]

lemma ground
    (rect : ∀ (m) [NeZero m], (D.rect (.pair m)).Rect)
    (sound : B.strings.Sounds T)
    (m) [NeZero m] : Ground B T m where
  rect := rect m
  rise {d v} le x := by
    refine ⟨_, (rise_mint rect sound le x).symm, ?_⟩
    filter_upwards [T.rep_extend (D.boost .elliptic d v) x] with ω h
    rw [tag, h]
    exact sound.proj_boost le m _

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh
