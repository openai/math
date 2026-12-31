module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Beacon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Due
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridView
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridReindex
import OAI.NumberTheory.Langlands.AF.SubVia

/-!
# The swap fee invariant

`Twin` for two grids (already sliced down to unary contexts), and spectator rules.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join
noncomputable section

open Twist Script

variable {P : Type} [AddCommGroup P] [Lattice P]
  {C : Ac.{0}} [Abel C] [Measured C] [Tensor C]
  {A : Anch} {μ : Type}

section

variable {Q : Type} [Nonempty Q] [SemilatticeSup Q] {H : Type}

/-- Wire traces inside the root cell. -/
def tracks (g : Grid C Q) {p : Node H → Q} (h : ∀ i, p i ≤ p .root) (i : Node H) :
    Sb (g.obj (p .root)) :=
  (g.inc (h i)).range

end

/-- Marker grid sliced to fixed pencil band. -/
@[instance_reducible] def window (B : Grid C (Context A μ)) (I : Band μ) :
    Grid C (WPin A) :=
  B.reindex (fun p => (p,I)) (fun _ _ h => ⟨h,le_rfl⟩)

/-- The corner swap inequality against a second grid. Each wire may have a spectator
factor, read at unit width. -/
def Twin (b : Piers P) (k : Beacon P A) (W : Grid C P) (Z : Grid C (WPin A)) : Prop :=
  ∀ n g, 0 < Pin.width g →
  ∀ le : ∀ i, k.pole b n g i ≤ k.pole b n g .root,
    due (tracks W le) (tracks Z (k.shore_le n g)) ≤
      k.fee n g * (len C (W.obj (b.pin Pin.H)) * len C (Z.obj (Pin.H,⊤)))

namespace Twin

variable {b : Piers P} {k : Beacon P A}
  [TensorMeasured C] {W : Grid C P} {Z : Grid C (WPin A)}
  {S : C}

section

variable {Q : Type} [Nonempty Q] [SemilatticeSup Q]
  {g g' : Grid C Q} (v : g.View g' id (tRight S))

include v

private theorem view_due {H : Type} [Fintype H] {p : Node H → Q}
    (le : ∀ i, p i ≤ p .root)
    {X : C} (x : Node H → Sb X) :
    due x (tracks g' le) = due x (tracks g le) * len C S := by
  have e : tracks g' le = fun i =>
      (v.frame _).hom.push ((tRight S).sub (tracks g le i)) :=
    funext fun i => ((v.natural (le i)).subVia_range v.exactF).symm
  exact (congrArg (due x) e).trans
    ((due_push x (fun i => (tRight S).sub (tracks g le i))
      (v.frame (p .root)).hom_monic).trans (due_right ..))

private theorem view_len (p) :
    len C (g'.obj p) = len C (g.obj p) * len C S :=
  ((len C).iso (v.frame p)).symm.trans (len_tObj ..)

end


theorem right (h : Twin b k W Z) {Z'} (v : Z.View Z' id (tRight S)) :
    Twin b k W Z' := by
  intro n g hg le
  rw [view_due v, view_len v, ← mul_assoc _ _ (len C S), ← mul_assoc _ _ (len C S)]
  exact mul_le_mul_of_nonneg_right (h n g hg le) ((len C).nonneg _)

theorem left (h : Twin b k W Z) {W'} (v : W.View W' id (tRight S)) :
    Twin b k W' Z := by
  intro n g hg le
  rw [due_comm, view_due v, view_len v, due_comm,
      mul_right_comm _ (len C S) (len C (Z.obj (Pin.H,⊤))), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n g hg le) ((len C).nonneg _)

end Twin

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
