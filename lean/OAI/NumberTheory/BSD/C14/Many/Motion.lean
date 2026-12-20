module

public import OAI.NumberTheory.BSD.C14.Many.Curtain
public import OAI.NumberTheory.BSD.C04.Packet.Relabel
public import OAI.NumberTheory.BSD.C14.Separate.Spec
import OAI.NumberTheory.BSD.C04.Packet.Frob

/-!
# Motion and raw span for the many-word comparison

In an arithmetic system, we get the sector motion by Frobenius grid
relabeling of labels from `u.Γ`. Also unpack the raw family from the
separating cut.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Many
open ShaFiniteness RankCircuits RankCircuits.EC

variable (S : ArithSys) (E : Geo) (u : Param)

theorem motion : (tags u).Motion (zone u) (S.relabel E) := by
  have grid g : g ∈ Set.range u.asDyad ↔ u.D • g = 0 := by
    refine ⟨?_, fun h => u.exists_asDyad ((Dyad.grid_iff_smul ..).mpr h)⟩
    rintro ⟨x, rfl⟩
    exact u.asDyad_killed x
  intro q
  obtain ⟨ι, _, x, splits, rel⟩ :=
    S.exists_splits_frobTest (show E.Good q.val from q.property) (NeZero.ne u.D)
      u.asDyad_injective grid
  refine ⟨ι, inferInstance, x, splits, ?_⟩
  intro i k
  obtain ⟨e, he⟩ := rel i 1
  exact ⟨fun a => e (k a), (zone_twins ⟨e, fun _ => rfl⟩).symm, fun _ => he _⟩

def literal (c : ℚ) : S.A.Bundle := C07.horizObj S.coord (fun _ : Fin u.d => c)

def raw (c : ℚ) (i : Fin u.d) (g : Dyad) (v : ℝ) : (literal S u c).DCut :=
  C07.horizPkt S.coord E (fun _ => c) i g v

variable {S E u} {w : Word S.A} {F : Frames w} {s : Separator u F.B}

lemma span (h : Separate.Many S E s) (c : ℚ)
    (hc₀ : (u.wid : ℝ) ≤ (c : ℝ)) (hc₁ : (c : ℝ) ≤ 2 * u.wid) :
    s.Many (literal S u c) (raw S E u c) :=
  h c ((by money : u.X ^ 1000000000 ≤ (u.wid : ℝ)).trans hc₀) (hc₁.trans (by money))

end OAI.NumberTheory.BSD.C14.Many
