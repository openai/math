module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Screen.Current
public import OAI.NumberTheory.Langlands.BlochKato.SR.Tack.Trim
public import OAI.NumberTheory.Langlands.BlochKato.EngineSplit
import OAI.NumberTheory.Langlands.BlochKato.Drop
import OAI.NumberTheory.Langlands.BlochKato.SR.Decal
import OAI.NumberTheory.Langlands.BlochKato.AssaySplit
import OAI.NumberTheory.Langlands.BlochKato.Value
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic

/-!
# Through silent factors at words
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

/-- The large rig factors, mute on the second factor. -/
def QuietOn {a b c : Lab finiteKit} (j : Tack a b c)
    (q : (T.E i).remote.Refs a) (Q : (T.E i).remote.Refs c) :=
  ∀ o p, Q o p = j.merge (q o p) 0

variable {j : Tack X.lab Y.lab Z.lab} {q : T.Rig i X} {Q : T.Rig i Z}

lemma QuietOn.retain {a b c : Lab finiteKit} {j : Tack a b c}
    {q : (T.E i).remote.Refs a} {Q : (T.E i).remote.Refs c}
    (g : QuietOn j q Q) (d) :
    QuietOn (j.retain d) (T.extend i d q) (T.extend i d Q) := by
  intro o p
  change Q o p ⊗ₑ 0 = (j.retain d).merge (q o p ⊗ₑ 0) _
  rw [g, Tack.retain_merge]

namespace Screen.Running

variable (h : T.Running) (o : Bool)
include h

lemma quiet_insert {a b c : Lab finiteKit} {j : Tack a b c}
    {q : (T.E i).remote.Refs a} {Q : (T.E i).remote.Refs c}
    (g : QuietOn j q Q) {x y}
    (hx : x ∈ ((T.plain i q).side o).dom)
    (hy : y ∈ ((T.cold i b).side o).dom) :
    j.merge x y ∈ ((T.plain i Q).side o).dom ∧
      (T.plain i Q).side o (j.merge x y) =
        (T.plain i q).side o x + (T.cold i b).side o y := by
  obtain ⟨m,e⟩ := h.plain_tens _ o hx hy
  rw [plain_dom] at m ⊢
  have w := (h.sound false i).remote_only o
  refine ⟨(w.law.map_push _ m).1, Eq.trans ?_ e⟩
  simp only [plain,held_side]
  rw [show Q o = ((T.view false i).remote.test o).push j.gate.symm (T.extend i b q o)
    from funext (g o)]
  exact w.aug_push _ _ m

lemma quiet_drop (g : QuietOn j q Q)
    {s : Script (T.surface i).D Z.lab} (v : s.Valid)
    (hr : ∀ z, Tone.Veil Y X (Tone.pull j.swap.gate.symm (s.rel z)))
    (ha : ∀ p z, Tone.Veil Y X (Tone.pull j.swap.gate.symm (s.axis o p z)))
    {x} (hx : x ∈ ((T.plain i Q).side o).dom) :
    j.trim x ∈ ((T.plain i q).side o).dom ∧
      (T.plain i Q).side o x + (T.E i).value o s x ≤
        (T.plain i q).side o (j.trim x) +
          (T.E i).value o (s.pull (fun z : X.lab => j.gate.symm (z,(0:Y)))) (j.trim x) := by
  rw [plain_dom] at hx ⊢
  have w : (T.E i).Works := (h.sound false i).toWorks
  obtain ⟨a,b,e⟩ := w.drop o Y X j.swap.gate v (.of_forall hr)
    (fun p => .of_forall (ha p)) Q 0 q
    (fun p => by rw [g, Tack.push_swap_merge]; rfl) hx
  refine ⟨b, ?_⟩
  have hy (y : State (T.E i).X Y.lab) : (T.E i).remote.value o 0 y = 0 :=
    (w.remote_only o).testLaw.value_nil y
  rw [hy, add_zero] at e
  rw [h.plain_val,h.plain_val,add_assoc,add_assoc]
  exact e.trans (add_le_of_nonpos_left ((w.remote_only o).law.nonpos a))

lemma quiet_trim (g : QuietOn j q Q)
    {x} (hx : x ∈ ((T.plain i Q).side o).dom) :
    j.trim x ∈ ((T.plain i q).side o).dom ∧
      (T.plain i Q).side o x ≤ (T.plain i q).side o (j.trim x) := by
  obtain ⟨m,e⟩ := h.quiet_drop (X := X) (Y := Y) (Z := Z) o g .zero
    (fun z => by rw [← Script.see_readRel,Script.see_zero]; exact .zero ..)
    (fun p z => by rw [← Script.see_readAxis,Script.see_zero]; exact .zero ..)
    hx
  have w : (T.E i).CoreLaw := (h.sound false i).toCoreLaw
  change _ ≤ _ + (T.E i).value o 0 (j.trim x) at e
  rw [w.value_zero, w.value_zero] at e
  exact ⟨m,le_of_add_le_add_right e⟩

end Screen.Running
end OAI.NumberTheory.Langlands.BlochKato.SR
