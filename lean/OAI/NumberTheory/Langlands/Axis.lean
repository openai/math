module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Delivery
public import OAI.NumberTheory.Langlands.LatticeModifications.Actor
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull

/-!
# A single-slot path

Core branch at a single slot pulled back to the raw atlas at an eon.
-/

@[expose] public section
noncomputable section
open CategoryTheory


namespace OAI.NumberTheory.Langlands.AG.GD.Action.Equivariant

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {f : Y ⟶ X} {g : Z ⟶ X}
  {P : G.Action f} {Q : G.Action g} {u : Y ⟶ Z} (h : P.Equivariant Q (refl G) u)

def relative : Q.gd.Action u where
  act a y e := P.act a.val.1 y (by
    rw [a.2]; change a.val.2 = u.app y at e
    rw [e, h.over]; rfl)
  app_act a y e := (h.act ..).trans (Q.act_congr rfl e.symm)
  act_map _ _ _ _ := P.act_map ..
  act_id _ _ _ := P.act_id ..
  act_comp a b y hab e := P.act_comp ..

lemma relative_eq : h.relative.Equivariant P Q.map (𝟙 _) where
  over y := (h.over y).symm
  act _ _ _ := rfl

end OAI.NumberTheory.Langlands.AG.GD.Action.Equivariant

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Eon.Valid
variable {R : Roster} {S : Shape R} {a : ℕ} {q q' q'' : Eon}
variable (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q') (i : R.I)

abbrev path (h : q.Valid S a) (i : R.I) :=
  S.run h.fits ≫ S.slot _ i

abbrev pathMap (h : q.Valid S a) (i : R.I) : (S.gd q.l).Map (S.turnAct _ i).gd (h.path i) :=
  (S.runMap h.fits).trans (S.slotMap _ i)

abbrev piece (h : q.Valid S a) (i : R.I) :=
  pb (uBranch.pieceProject R.p R.k R.σ (S.profile i).word a q.t q.m) (h.path i)


abbrev sideAct (h : q.Valid S a) (i : R.I) :=
  uBranch.pieceAction R.p R.k R.σ (h.safe i) (S.room q.m i)

def ppAct (h : q.Valid S a) (i : R.I) : (S.gd q.l).Action (pb.snd .. : h.piece i ⟶ _) :=
  (uBranch.equivariant_piece R.p R.k R.σ (h.safe i) (S.room _ i)).relative.pull (h.pathMap i)

lemma ppAct_side : (h.ppAct i).Equivariant (h.sideAct i)
    ((h.pathMap i).trans (S.turnAct _ i).map) (pb.fst ..) :=
  let e := uBranch.equivariant_piece R.p R.k R.σ (h.safe i) (S.room _ i)
  (e.relative.equivariant_pull (h.pathMap i)).trans e.relative_eq

abbrev sideMap (h : q.Valid S a) (i : R.I) := (h.ppAct_side i).map


lemma path_lower :
    h'.path i ≫ returnLeg.lower _ _ _ (m_le e) = S.forget (l_le e) ≫ h.path i :=
  congrArg (· ≫ S.slot _ i) (S.cross_run h.fits h'.fits (m_le e) (l_le e))

def lower (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q') (i : R.I) :
    h'.piece i ⟶ h.piece i :=
  pb.lift (pb.fst .. ≫ uBranch.lowerOver _ (t_le e) (m_le e))
    (pb.snd .. ≫ S.forget (l_le e)) (by
      rw [Category.assoc, uBranch.lowerOver_project]
      rw [← Category.assoc, pb.condition, Category.assoc, path_lower h h' e]
      rfl)

@[reassoc (attr := simp)] lemma lower_fst : h.lower h' e i ≫ pb.fst .. =
    pb.fst .. ≫ uBranch.lowerOver _ (t_le e) (m_le e) := rfl

@[reassoc (attr := simp)] lemma lower_snd : h.lower h' e i ≫ pb.snd .. =
    pb.snd .. ≫ S.forget (l_le e) := rfl

@[simp] lemma lower_refl : h.lower h le_rfl i = 𝟙 _ := by
  apply pb.hom_ext <;> simp
  ext; simp

@[reassoc] lemma lower_lower (h'' : q''.Valid S a) (e' : q' ≤ q'') :
    h'.lower h'' e' i ≫ h.lower h' e i = h.lower h'' (e.trans e') i := by
  apply pb.hom_ext <;> simp [uBranch.lowerOver_lowerOver]
  ext; simp [Shape.forget_forget]

abbrev chime (h : q.Valid S a) (i : R.I) :=
  ((h.pathMap i).trans (S.turnAct _ i).map)

lemma chime_lower :
    (h'.chime i).arr ≫ (isoJet.lowerMap (S.throttle_mono (m_le e))).arr =
    (S.forgetMap (l_le e)).arr ≫ (h.chime i).arr :=
  congrArg (· ≫ ((S.slotMap _ i).trans (S.turnAct _ i).map).arr)
    (S.cross_run_arr h.fits h'.fits (m_le e) (l_le e))

lemma lower_equivariant :
    (h'.ppAct i).Equivariant (h.ppAct i) (S.forgetMap (l_le e)) (h.lower h' e i) where
  over _ := rfl
  act a' d k := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · let e' := uBranch.equivariant_lower (h'.safe i)
        (marked.mapsBounded_piece (p := R.p) (k := R.k) (σ := R.σ))
        (S.room _ i) (h.safe i) (S.room _ i)
        (t_le e) (m_le e) (S.throttle_mono (m_le e))
      have g : (isoJet.gd ..).src.app ((h'.chime i).arr.app a') =
          _ := (h'.chime i).src a'
      rw [k] at g
      refine (e'.act ((h'.chime i).arr.app a') d.val.1 (g.trans ((h'.ppAct_side i).over d).symm)).trans ?_
      exact (h.sideAct i).act_congr (congrArg (·.app a') (h.chime_lower h' e i)) rfl
    · exact (S.forgetMap (l_le e)).tgt a' |>.symm

abbrev lowerMap := (h.lower_equivariant h' e i).map

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid
