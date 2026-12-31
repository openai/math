module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Excision
import OAI.NumberTheory.Langlands.BlochKato.Drop

/-!
# Deleting a factor for one full axis entry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

variable {Y Z : ALab finiteKit}
variable {j : Tack X.lab Y.lab Z.lab} {q : T.Rig i X} {Q : T.Rig i Z}

namespace Venue.Good
variable {A : Venue T} (h : A.Good) (o : Bool)
include h

lemma axis_value (v : T.Label i → Tone X.lab) (s : Script (T.surface i).D X.lab)
    (r : ∀ z, s.rel z = 0)
    (a : ∀ z, s.axis o A.p z = v (T.mark i z))
    (b : ∀ p, p ≠ A.p → ∀ z, s.axis o p z = 0) (x) :
    (T.E i).value o s x = A.s.P * A.axis o i v x := by
  have e : (T.E i).CoreLaw := (h.sound false i).toCoreLaw
  rw [Engine.value, finsum_eq_single _ A.p]
  · simp only [Engine.Jrel,r,e.rel.zero_right,mul_zero,integral_zero,zero_add,Engine.Jaxis,a]
    rw [Venue.axis,mul_div_cancel₀ _ A.s.p_pos.ne']
    cases o <;> rfl
  · intro p ne
    simp only [Engine.Jaxis,b p ne,(e.axis o p).zero_right,integral_zero]

lemma axis_trim (g : QuietOn j q Q)
    (v : T.Label i → Tone X.lab) (V : T.Label i → Tone Z.lab)
    (good : ∀ l, (V l).Good)
    (veil : ∀ l, Tone.Veil Y X (Tone.pull j.swap.gate.symm (V l)))
    (agree : ∀ l, Tone.pull (A := X.lab) (fun z => j.gate.symm (z,(0:Y))) (V l) = v l)
    {x} (hx : x ∈ ((T.plain i Q).side o).dom) :
    (T.plain i Q).side o x + A.s.P * A.axis o i V x ≤
      (T.plain i q).side o (j.trim x) + A.s.P * A.axis o i v (j.trim x) := by
  let s := B.C.axisInk S (T.k i) o A.p V
  let f (z : X.lab) := j.gate.symm (z,(0:Y))
  have r (z) : s.rel z = 0 := by simp [s]
  have a (z) : s.axis o A.p z = _ := B.C.axisInk_axis S _ o _ _ h.good z
  have b (p) (ne : p ≠ A.p) (z) : s.axis o p z = 0 :=
    congrFun (B.C.axisInk_axis_of_ne S _ o _ V (.inr ne)) z
  rw [← h.axis_value o V s r a b, ← h.axis_value o v (s.pull f)]
  · refine (h.toRunning.quiet_drop (Y := Y) o g
      (B.C.axisInk_valid S _ o _ V h.good good) ?_ ?_ hx).2
    · intro z
      rw [r]; exact .zero ..
    · intro p z
      by_cases hp : p = A.p
      · subst p; rw [a]; exact veil _
      · rw [b p hp]; exact .zero ..
  · intro z; change Tone.pull f (s.rel z) = 0; rw [r]; rfl
  · intro z; change Tone.pull f (s.axis o A.p z) = _
    rw [a]; exact agree _
  · intro p ne z; change Tone.pull f (s.axis o p z) = 0; rw [b p ne]; rfl

end Venue.Good
end OAI.NumberTheory.Langlands.BlochKato.SR
