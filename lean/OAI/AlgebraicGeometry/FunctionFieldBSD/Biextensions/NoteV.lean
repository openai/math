module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Note
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.NoteUnique
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.NoteTick
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Vtil

/-!
# Verschiebung adjunction on notes
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp DualNumber

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {X Y X' Y' : AGp (Sp k)}
  {s t : k →+* R} {s' t' : k →+* S}

variable {p : ℕ} [Fact p.Prime] {q : (p : Γ(Sp k, ⊤)) = 0}
  {h : (p : R) = 0} (f : (fro p h).comp s = t)
  {h' : (p : S) = 0} (f' : (fro p h').comp s' = t')
  (c : Cart ((Sp k).iterateFrobenius p q 1) X' X)
  (d : Cart ((Sp k).iterateFrobenius p q 1) Y' Y)

namespace PulseAux

variable (U : X.UVE)

/-- Lifted Verschiebung on points of X'. -/
def vc : X'.atPt s →+ U.E.atPt s :=
  (U.vtil p (char_at q s) rfl).comp
    (c.pt (gix q (h := char_at q s) rfl)).toAddMonoidHom

lemma vc_eq (x : X'.atPt s) : vc c U x = U.vtil p h f (c.pt (gix q f) x) := by subst t; rfl

lemma p_vc (x : X'.atPt s) :
    U.p.pt _ (vc c U x) = c.versch.pt _ x := by
  have F : (fro p (char_at q s)).comp s = _ := rfl
  rw [vc_eq F, U.p_vtil, c.versch_pt (gix q F)]
  rfl

lemma pc_vc (h : (p : R) = 0) (x : X'.atPt s) :
    U.pc p h s (vc c U x) = 0 := U.pc_vtil ..

lemma move_vc (φ : R →+* S) (hs : φ.comp s = s') (x : X'.atPt s) :
    U.E.mapPt φ hs (vc c U x) = vc c U (X'.mapPt φ hs x) := by
  have F : (fro p (char_at q s)).comp s = _ := rfl
  have F' : (fro p (char_at q s')).comp s' = _ := rfl
  rw [vc_eq F, vc_eq F', ← U.vtil_natural p _ F _ F' φ hs (tmap F F' hs)]
  exact congrArg _ (c.pt_map (gix q F) (gix q F') φ
    (spu hs) (spu (tmap F F' hs)) x).symm

end PulseAux

namespace LieNote

open PulseAux

variable {B : Biext X Y} {U : X.UVE} (n : LieNote B U)
  (σ : SBend (B.base c d) B c.versch d.fr)

private def deltaV (i : Fin U.n) : NoteUnique.LocalScalar X' where
  val x := n.val (vc c U x) (n.basis.basis _ i) - σ.tick x (n.basis.basis _ i)
  zero := by intros; simp
  move {R S _ _ _ _ s s'} φ hs x := by
    have m : Y.tanMapPt φ hs (n.basis.basis s i) = n.basis.basis s' i :=
      n.basis.tanMap_basis _ _ i
    rw [← m, ← move_vc, σ.move_tick, n.move, p_vc, cart_fr_tan,
        Tan.pt_zero, BiDraft.gap_zero_right, map_zero, sub_zero, map_sub]
    abel

lemma note_vc [IsLocallyNoetherian (Sp k)] [RigidTheory]
    [IsLocalRing R] (x : X'.atPt s) :
    n.val (vc c U x) = σ.tick x :=
  (n.basis.basis s).ext fun i => sub_eq_zero.mp (
    NoteUnique.zero (U.abVar.of_cart c) (deltaV c d n σ i) x)

end LieNote

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
