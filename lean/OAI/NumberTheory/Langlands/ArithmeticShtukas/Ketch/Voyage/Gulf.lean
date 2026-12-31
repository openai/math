module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Seasons
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Line
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj.Angle

/-!
# Vertical timing and its horizontal line
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
open VTraj

variable {I J A : Type} {U : UFrame I} {V : UFrame J}

namespace Voyage

variable (v : Voyage U V)

section

variable (p : ℕ) [Fact p.Prime] {B : Type} [Finite B] (x : B)
variable (Z : UFrame A)

abbrev sky : UFrame (Ix p B (AddAngle.Index J A)) :=
  VTraj.frame p x (AddAngle.frame V Z) (v.ν ∘ Sigma.fst)

abbrev leg := v.b.trans (AddAngle.path p x V Z (v.ν ∘ Sigma.fst))

variable {N : ℕ} {s : Stage N}

abbrev line (e : s.Packet → B) :
    Line s (AddAngle.frame V Z) (v.sky p x Z) where
  leg := VTraj.after p x _ (v.ν ∘ Sigma.fst)
  k j := VTraj.lag j ∘ e
  W := VTraj.W (v.ratio ∘ Sigma.fst)

lemma line_realizes (e : s.Packet → B) (he : Function.Injective e) :
    (v.line p x Z e).Realizes (v.ratio ∘ Sigma.fst) := by
  refine ⟨_, _, beforeDraw B (AddAngle.frame V Z), (fun j => j.2 ∘ e),
    pastDraw p x _ _, Lags.fresh_left _ (l := fun _ f => f ∘ e) ?_, rfl⟩
  have h := (jet B).escapes
  exact fun _ => ⟨fun y => h.high (e y), fun _ _ ne => h.sep (he.ne ne)⟩

end

abbrev morning (Z : UFrame A) := v.b.trans (AddAngle.branch V Z)

variable (p : ℕ) [Fact p.Prime] {N : ℕ} {s : Stage N} (x : s.Packet) (Z : UFrame A)

abbrev longLine : Line s U (v.sky p x Z) :=
  (v.line p x Z id).before (v.morning Z)

lemma Long.realizes {c : I → Multiplier} (h : v.Long c) :
    (v.longLine p x Z).Realizes c := by
  have e : c ∘ (v.morning Z).base = v.ratio ∘ Sigma.fst :=
    funext fun j => (h.ratio_eq j.1).symm
  apply Line.Realizes.before
  rw [e]
  exact v.line_realizes p x Z id Function.injective_id

end Voyage

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
