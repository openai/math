module

public import OAI.NumberTheory.Langlands.Low.Dock
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.Wires.Free

/-!
# Empty-support cuts with spectator of rank one
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open scoped Ac

variable {A : Cloud} [Wires.ExtensionKit.{0,0}]
variable {X Y Z : A.N}

private theorem left_iso {t : ℝ} {x : Sb (A.W.eval t X)} (hx : A.R.SupportsSb ⊥ x)
    (i : IsoA (A.W.eval t Y) (A.W.eval t Z)) :
    ((A.R.activeAt t).wl X i.hom).push (A.R.cyl Y x) = A.R.cyl Z x := by
  apply le_antisymm
  · exact A.R.cyl_disjoint hx ((A.R.storedAt t).supports_top _) disjoint_bot_left
  · have le := A.R.cyl_disjoint hx ((A.R.storedAt t).supports_top i.inv) disjoint_bot_left
    refine le_trans ?_ (Mor.push_mono _ le)
    rw [← Mor.seq_push, ← Active.wl_seq, i.inv_hom, Active.wl_aid, Mor.aid_push]

theorem mute (X : A.N) (hy : A.W.rank Y = 1) :
    ∃ i : IsoA (A.W.wire (X ⊗ₒ Y)) (A.W.wire X),
      ∀ t (x : Sb (A.W.eval t X)), A.R.SupportsSb ⊥ x →
      (A.W.coeff i.hom t).push (A.R.cyl Y x) = x := by
  obtain ⟨i⟩ := A.W.iso_of_rank_eq (hy.trans A.R.rank_unit.symm)
  refine ⟨(A.R.active.wlIso X i).trans (A.W.wire.iso (tRUnit X)), fun t x hx => ?_⟩
  change (A.W.coeff (A.R.active.wl X i.hom ≫ₐ A.W.wire.map (tRUnit X).hom) t).push _ = _
  rw [A.W.coeff_seq, Mor.seq_push, A.W.coeff_wire, A.R.coeff_wl]
  erw [left_iso hx ((A.W.win t).iso i), A.R.cyl_unit]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
