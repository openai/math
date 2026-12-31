module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky
public import OAI.NumberTheory.Langlands.BlochKato.SR.Tack.Fork
import OAI.NumberTheory.Langlands.BlochKato.SR.Positive
import OAI.NumberTheory.Langlands.BlochKato.Tone.Copies
import OAI.NumberTheory.Langlands.BlochKato.Shade.Interaction

/-!
# Carrying readings through a spectator
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

variable {Y Z W : Lab finiteKit}

namespace Tack

variable (j : Tack Y Z W)

def carry (t : Tone Y) : Tone W :=
  Tone.pull j.gate (t.product 0)

lemma carry_good {t} (h : t.Good) : (j.carry t).Good :=
  (h.product Tone.good_zero).pull _

lemma carry_zero : j.carry 0 = 0 := by
  rw [carry,Tone.product_zero_zero]
  rfl

lemma carry_proj {t} (h : t.Good) (hn : 0 ≤ t) : j.carry t = Tone.pull j.l t := by
  rw [carry,product_eq_proj h hn]; rfl

lemma carry_smul (t) {c : ℝ} (hc : 0 ≤ c) : j.carry (c • t) = c • j.carry t := by
  have h := Tone.product_smul t (0 : Tone Z) hc
  rw [smul_zero] at h
  rw [carry,h]; rfl

variable {X : Geo finiteKit}

lemma carry_state {t} (h : t.Good) :
    (j.carry t).state X = j.merge (t.state X) 0 := by
  rw [carry,Tone.state_pull _ _ (h.product Tone.good_zero),
    Tone.state_product _ h Tone.good_zero,Tone.state_zero]
  rfl

lemma carry_eye [IsCone X] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {e : Eye X Ω}
    (v : e.Law μ ∧ e.Prismatic) {t} (h : t.Good) (x z ω) :
    e.J (j.merge x z) (j.carry t) ω = e.J x t ω := by
  rw [v.1.J_eq,v.1.J_eq,j.carry_state h]
  exact ((v.1.law ω).j_gate _ _ _).trans ((v.1.law ω).j_prism_zero (v.2 ω) ..)

end Tack

variable (j : Tack Y Z W) {i : T.I} {t : T.Label i → Tone Y}

lemma Venue.Good.axis_carry {A : Venue T} (h : A.Good) (o) (g : ∀ l, (t l).Good) (x z) :
    A.axis o i (fun l => j.carry (t l)) (j.merge x z) = A.axis o i t x := by
  have : IsCone (T.view o i).X := (h.sound o i).cone
  unfold axis
  simp only [j.carry_eye (h.axis o i false _ h.good) (g _)]

lemma Screen.Running.rel_carry (h : T.Running) (o b) {f} (p : 0 ≤ f) (g : ∀ l, (t l).Good)
    (x z) :
    T.relative o i b f (fun l => j.carry (t l)) (j.merge x z) = T.relative o i b f t x := by
  have : IsCone (T.view o i).X := (h.sound o i).cone
  unfold relative
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  have pu : 0 ≤ f (T.blur i u) := p _
  rw [← j.carry_smul _ pu, j.carry_eye (h.rel o i) ((g _).smul pu)]

lemma Venue.Good.axis_silent {A : Venue T} (h : A.Good) (o i) (x : State (T.E i).X Y) :
    A.axis o i 0 x = 0 := by
  simp [axis,((h.sound o i).toCoreLaw.axis _ _).zero_right]

lemma Screen.Running.rel_silent (h : T.Running) (o i b f) (x : State (T.E i).X Y) :
    T.relative o i b f 0 x = 0 := by
  simp [relative,(h.sound o i).toCoreLaw.rel.zero_right]

end OAI.NumberTheory.Langlands.BlochKato.SR
