module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Read

/-!
# Reading at a contact
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}

namespace Scene

variable (s) {e : Seam K} {t : ℝ}

/-- Cover duration in y. -/
def duration (t : ℝ) : ℝ := s.fee + exp s.h * t

lemma duration_nn (ht : 0 ≤ t) : 0 ≤ s.duration t :=
  add_nonneg (mul_nonneg (Real.exp_pos _).le s.thick)
    (mul_nonneg (Real.exp_pos _).le ht)

lemma here (he : s.zone e) (ht : 0 ≤ t) :
    View s (s.window e t) (⊤ : Spot p) ⊤ where
  left := Focus.mem ht (Set.mem_insert ..)
  right := ⟨_,s.duration_nn ht,(s.link he).guardY ht⟩

end Scene

namespace Music

variable (m : Music s)
  {e : Seam K} (he : s.zone e)
  {t : ℝ} (ht : 0 ≤ t)

lemma run_comm (d) {i : ℕ} {U : Spot p}
    (h : Focus F (tack K i) U (s.window e t)) (l a z) :
    Commute (m.stroke h d l a) (s.run he d ht z) := by
  induction z using Duet.induction with
  | hx b =>
    rw [Scene.run,Couple.act,← show beamX b = Duet.x b from rfl,Couple.duetX]
    exact m.sing_comm h d s.x _ l a b
  | hy b =>
    rw [Scene.run,Couple.act,← show beamY b = Duet.y b from rfl,Couple.duetY]
    exact m.sing_comm h d s.y _ l a b
  | add _ _ ih jh => rw [map_add]; exact ih.add_right jh
  | mul _ _ ih jh => rw [map_mul]; exact ih.mul_right jh

def now (he : s.zone e) (d) {t} (ht : 0 ≤ t) (r : Look) :
    Module.End E.R (s.V e d t) :=
  m.readAt (s.here he ht) d r

open LinearMap in
lemma refrain (r : Look) : Refrain s.lx (fun d _ h => m.now he d h r) where
  comm d _ h a := Commute.mul_left
    (m.sing_comm (s.here he h).left d s.x _ _ _ _)
    (m.sing_comm (s.here he h).right d s.x _ _ _ _)
  natural le _ _ hu hv i := by
    simp only [now, readAt, Module.End.mul_eq_comp]
    rw [comp_assoc, m.natural (s.here he hu).right _ le i,
      ← comp_assoc, m.natural (s.here he hu).left _ le i,comp_assoc]

end Music
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
