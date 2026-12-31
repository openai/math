module

public import OAI.NumberTheory.Langlands.BlochKato.Least.Bridge.Trim
public import OAI.NumberTheory.Langlands.BlochKato.ShellCaps

/-!
# Grade traces through a bridge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN ALab

namespace Least

variable {G H : Geo finiteKit} [EmCore G] [EmCore H]
  {A B : ALab finiteKit} {k : ℕ} {u u' : ℝ}

theorem Bridge.shell (b : Bridge G H) {x : Em G A} (x0 : 0 ≤ x)
    {r : Em H A} (h : b.up.em x ≤ r)
    (hr : ShellCaps k u A r.state) (hu : u ≤ u') :
    ShellCaps k u' A x.state := by
  intro Z z g
  obtain ⟨y,r',rfl,g',z0,le⟩ :
      ∃ (y : Em G Z) (r' : Em H Z), y.state = z ∧
        HasGrade A r.state Z r'.state ∧ 0 ≤ y ∧ b.up.em y ≤ r' := by
    induction g with
    | here => exact ⟨x,r,rfl,.here,x0,h⟩
    | ker _ f ih =>
      obtain ⟨y,r',rfl,g',z0,le⟩ := ih
      refine ⟨y.ker f,r'.ker f,rfl,.ker g' f,?_,?_⟩
      · rw [← Em.c_zero, ← Em.ker_c f]
        exact Em.ker_mono _ (by simpa using z0)
      · rw [← (b.like.grade ..).1]
        exact Em.ker_mono _ le
    | quot _ f ih =>
      obtain ⟨y,r',rfl,g',z0,le⟩ := ih
      refine ⟨y.quot f,r'.quot f,rfl,.quot g' f,?_,?_⟩
      · rw [← Em.c_zero, ← Em.quot_c f]
        exact Em.quot_mono _ (by simpa using z0)
      · rw [← (b.like.grade ..).2]
        exact Em.quot_mono _ le
  intro kZ
  obtain ⟨p,_,q⟩ := (r'.caps_iff ..).mp (hr g' kZ)
  rw [Em.caps_iff,Em.c_zero]
  refine ⟨p.trans hu,z0,?_⟩
  rw [← b.em_down_up y, ← b.down.em_c]
  exact b.down.mono (le.trans (q.trans (Em.c_le_c _ _ hu)))

end Least

end OAI.NumberTheory.Langlands.BlochKato
