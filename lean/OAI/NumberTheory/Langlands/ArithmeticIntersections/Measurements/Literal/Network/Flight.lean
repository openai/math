module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Pass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Reader.Law.Control

/-!
# Costing a network with up to one tagged node

We use a single tag type throughout and a boolean flag to separate the pieces
exhibiting actual tag dependence from those reading an untagged constant.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network


open OC Filter
open Classical

variable {s : Scale}
variable {F : Type} [CommRing F] {p : Budget s F}
variable {A B A' B' C : Bundle s}
variable {N L : Type} {T U : Tag N}

def Fly (p : Budget s F) (M : Meter s F N) (A B : Bundle s)
    (T : Tag N) (P : Prop) (f : T.Val → Block F A B) (c : ℝ) : Prop :=
  if P then Pass p M A B T f c else ∃ g, f = (fun _ => g) ∧ Hop p M A B g c

namespace Fly

variable {M : Meter s F N} {c d : ℝ} {P Q : Prop}
variable {f : T.Val → Block F A B}

lemma active (h : Fly p M A B T P f c) (hp : P) : Pass p M A B T f c :=
  (ite_eq_left hp).mp h

lemma inactive (h : Fly p M A B T P f c) (hp : ¬P) :
    ∃ g, f = (fun _ => g) ∧ Hop p M A B g c :=
  (ite_eq_right hp).mp h

lemma runs (h : Fly p M A B T P f c) (t) : Runs p A B (f t) := by
  by_cases hp : P
  · exact (h.active hp).valid.runs () t
  obtain ⟨g,rfl,m⟩ := h.inactive hp
  exact m.valid.runs () ()

lemma on (hp : P) (m : Pass p M A B T f c) : Fly p M A B T P f c :=
  (ite_eq_left hp).mpr m

lemma off (hp : ¬ P) {g} (m : Hop p M A B g c) : Fly p M A B T P (fun _ => g) c :=
  (ite_eq_right hp).mpr ⟨_,rfl,m⟩

lemma tensor (h : Fly p M A B T P f c) {g} (i : Fly p M A' B' T Q g d) (disj : P → ¬ Q) :
    Fly p M (A ⊗ᵦ A') (B ⊗ᵦ B') T (P ∨ Q)
      (fun t k b a => f t k b.1 a.1 * g t k b.2 a.2) (c+d) := by
  by_cases hp : P
  · obtain ⟨g,rfl,m⟩ := i.inactive (disj hp)
    exact on (.inl hp) ((h.active hp).tensor m).right
  obtain ⟨f,rfl,m⟩ := h.inactive hp
  by_cases hq : Q
  · exact on (.inr hq) (m.tensor (i.active hq)).left
  obtain ⟨g,rfl,n⟩ := i.inactive hq
  exact off (not_or.mpr ⟨hp,hq⟩) (m.tensor n).right

lemma seq (h : Fly p M A B T P f c) {g} (i : Fly p M B.opp C T Q g d) (disj : P → ¬ Q) :
    Fly p M A C T (P ∨ Q) (fun t k c a => ∑ᶠ b, g t k c b * f t k b a) (c+d) := by
  by_cases hp : P
  · obtain ⟨g,rfl,m⟩ := i.inactive (disj hp)
    exact on (.inl hp) ((h.active hp).seq m).right
  obtain ⟨f,rfl,m⟩ := h.inactive hp
  by_cases hq : Q
  · exact on (.inr hq) (m.seq (i.active hq)).left
  obtain ⟨g,rfl,n⟩ := i.inactive hq
  exact off (not_or.mpr ⟨hp,hq⟩) (m.seq n).right

lemma quiet {g} (h : Hop p M A B g c) : Fly p M A B T False (fun _ => g) c :=
  off id h

lemma free {g} (h : Free p A B g) : Fly p M A B T False (fun _ => g) 0 :=
  quiet h.hop

lemma pull (h : Fly p M A B T P f c) (i : Iso A' A) (j : Iso B' B) :
    Fly p M A' B' T P (fun t k b a => f t k (j.row k b) (i.row k a)) c := by
  by_cases hp : P
  · exact on hp ((h.active hp).rewire i j fun _ _ _ _ => rfl)
  obtain ⟨f,rfl,m⟩ := h.inactive hp
  exact off hp (m.rewire i j fun _ _ _ _ => rfl)

lemma cong (h : Fly p M A B T P f c) (flag : P ↔ Q) (eq : c = d) {g}
    (val : ∀ t k b a, f t k b a = g t k b a) :
    Fly p M A B T Q g d := by
  rw [← propext flag, ← eq, ← show f = g by funext t k b a; exact val t k b a]
  exact h

lemma pad (h : Fly p M A B T P f c) (C : Bundle s) :
    Fly p M (A ⊗ᵦ C) (B ⊗ᵦ C.opp) T P
      (fun t k b a => if b.2 = a.2 then f t k b.1 a.1 else 0) c :=
  (h.tensor (free (Free.opp_delta C)) (by simp)).cong (by simp) (by simp)
    fun _ _ _ _ => by simp

lemma pad' (h : Fly p M A B T P f c) (C : Bundle s) :
    Fly p M (C.opp ⊗ᵦ A) (C ⊗ᵦ B) T P
      (fun t k b a => if b.1 = a.1 then f t k b.2 a.2 else 0) c :=
  ((free (Free.delta C)).tensor h (by simp)).cong (by simp) (by simp)
    fun _ _ _ _ => by simp

variable {X Y : Bundle s}

/-- Connect the last bundles by summing over that coordinate. -/
lemma connect {f} (h : Fly p M A (B ⊗ᵦ X.opp) T P f c)
    {g} (i : Fly p M (A' ⊗ᵦ X) B' T Q g d) (disj : P → ¬ Q) :
    Fly p M (A ⊗ᵦ A') (B ⊗ᵦ B') T (P ∨ Q)
      (fun t k b a => ∑ᶠ x, g t k b.2 (a.2,x) * f t k (b.1,x) a.1) (c+d) := by
  let e : Iso ((B ⊗ᵦ X.opp) ⊗ᵦ A'.opp).opp (B.opp ⊗ᵦ A' ⊗ᵦ X) :=
    (Iso.oppPair ..).trans <| (Iso.pair (.oppPair ..) (.oppOpp _)).trans <|
      (Iso.assoc ..).trans <| .pair (.refl _) <|
        (Iso.comm ..).trans (.pair (.refl _) (.oppOpp _))
  refine ((h.pad A').seq ((i.pad' B).pull e (.refl _)) disj).cong Iff.rfl rfl ?_
  intro t k b a
  symm
  refine Reader.Law.finsum_inj (fun x => ((b.1,x),a.2))
    (fun _ _ h => congrArg (fun v => v.1.2) h) ?_ ?_
  · rintro ⟨⟨v,x⟩,y⟩ hn
    split
    · rename_i e₁
      split
      · rename_i e₂; exact (hn ⟨x,Prod.ext (Prod.ext e₁ rfl) e₂.symm⟩).elim
      · exact mul_zero _
    · exact zero_mul _
  · intro x
    erw [ite_eq_left rfl, ite_eq_left rfl]
    rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma redirect {f} (h : Fly p M A (B ⊗ᵦ X) T P f c)
    (e : ∀ k, Y.Row k → X.Row k)
    (edge : Hop p M X.opp Y (fun k y x => if x = e k y then 1 else 0) d) :
    Fly p M A (B ⊗ᵦ Y) T P (fun t k b a => f t k (b.1, e k b.2) a) (c+d) := by
  refine (h.seq (((quiet edge).pad' B).pull (.oppPair ..) (.refl _)) (by simp)).cong
    (by simp) rfl fun t k b a => ?_
  simp only [Iso.oppPair,Iso.refl,Equiv.refl_apply]
  rw [finsum_eq_single _ (b.1,e k b.2)]
  · simp
  · intro x hx
    split
    · rename_i q₁
      split
      · rename_i q₂; exact (hx (Prod.ext q₁.symm q₂)).elim
      · exact zero_mul _
    · exact zero_mul _

end Fly

def mute : Meter s F Unit := fun _ _ => False

lemma quiet {g} (h : Runs p A B g) (c : ℝ) :
    Hop p mute A B g c :=
  ⟨⟨h.grade,fun _ _ => h⟩, fun _ h => h.elim⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network
