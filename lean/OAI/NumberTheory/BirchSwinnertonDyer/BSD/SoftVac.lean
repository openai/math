module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WireBadge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone.Pose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Fuse

/-!
# Soft vacuum

Vacuum calibration for the Era. Same pose to be used in the endpoint
bell matching.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

/-! ### Some pin lemmas -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Txn

open _root_.CategoryTheory CategoryTheory SharedCat P4 Dawn

variable {I : Type*} [Finite I] [LinearOrder I]
  {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {P Q : Type*} [Category.{0} P] [Category.{0} Q] [Preadditive P] [Preadditive Q]
  {X : Sh I T (Obj P)} {t : T} {x x' : P} {b : Seal X t x}

section
variable {F : P ⥤ P} [F.Additive] {a : TMap T T} {S : Txn (Obj.change F) a X X}

lemma keeps (l : a t ≤ t) {f} (h : S.repMap b.rep b.rep l = f) :
    S.Keeps b (𝟙 _) f :=
  ⟨l, by rw [h,Category.comp_id,CategoryTheory.Functor.map_id,Category.id_comp]⟩

lemma Keeps.post (i : x ≅ x') {f} (h : S.Keeps b i.hom f) :
    S.Keeps (b.post i) (𝟙 _) f := by
  obtain ⟨l,h⟩ := h
  apply keeps l
  rw [← cancel_epi (F.map i.hom), ← h]
  exact S.repMap_post b.rep b.rep i i l

end

variable {F : P ⥤ Q} [F.Additive] {a : TMap T U} {Y : Sh I U (Obj Q)}
  {S : Txn (Obj.change F) a X Y} {u : U} {l : a t ≤ u}

lemma preview {r : RepAt Y u (F.obj x)} {pin : x ⟶ x'} {n}
    (h : S.repMap b.rep r l = 𝟙 _) (e : n = F.map pin) :
    S.Preview b pin l r n := by
  rw [Preview,h,e,Category.id_comp]

lemma Preview.post (i : x ≅ x') {y} {r : RepAt Y u y} {n}
    (h : S.Preview b i.hom l r n) :
    S.Preview (b.post i) (𝟙 _) l r n := by
  have g := ((b.rep.rel_post i).change F).comp (S.rel_repMap (b.rep.post i) r l)
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at g
  rw [Preview, ← cancel_epi (F.map i.hom), ← Category.assoc]
  erw [g.unique (S.rel_repMap b.rep r l),CategoryTheory.Functor.map_id,Category.comp_id]
  exact h

private lemma identity {e : a t = u} {p : RepAt X t x} {q : RepAt Y u (F.obj x)}
    (h : S.repIsoTo e p q = Iso.refl _) :
    S.repMap p q e.le = 𝟙 _ := by
  cases e
  rw [repIsoTo_rfl] at h
  rw [repMap_self,h]; rfl

end BSD.P2.Txn

namespace BSD.P6.Jazz

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Dawn Motion Cabinet

namespace Grid

abbrev dock : Grid → Docking :=
  fun i => Docking.plate i.1

variable {C : Context} {s : Finset ℝ} (hs : C.Zone s)

abbrev unit (_hs : C.Zone s) :=
  (_hs.wx u).unitTray

abbrev mark := hs.mark u dock

/-- Soft pose in Grid, at any marking twist. At `z = mark`
the representation is the lightened pose. -/
def faceAir {w} (e : w = mark hs) :
    Seal (canvasSlot (unit hs)) w (vacuum hs.air) := by
  subst w
  exact ⟨rail.lighten hs (hs.pose u dock),
    (rail.softTxn hs _ _).conc (hs.pose_conc u dock)⟩

variable {J : Type} {v : J → ℝ} {Q : Rail v} {r : J → Grid}

private lemma mark_eq (p : rail.Pass Q r) :
    (hs.step r p.param).tm (mark hs) = hs.mark v (dock ∘ r) :=
  hs.step_anchor ..

private lemma reach (p : rail.Pass Q r) :
    ((p.along hs).txn ((hs.wx u).blank_unit _) ((hs.wx v).blank_unit _)
      (hs.step r p.param).match_unit).repMap
      (faceAir hs rfl).rep (Q.lighten hs (hs.pose v (dock ∘ r))) (mark_eq hs p).le =
      𝟙 _ := by
  have x := p.lighten_pull ((hs.wx u).blank_unit _) ((hs.wx v).blank_unit _)
    (hs.step r p.param).match_unit (hs.pose u dock) (hs.pose v (dock ∘ r)) (mark_eq hs p).le
  erw [Txn.identity (hs.step_pose u dock p.param), (Q.soft C s).map_id] at x
  exact x

lemma face_turn (r : Beat.Turn) {w} (e : w = mark hs) :
    r.Progress (unit hs) (faceAir hs e) (𝟙 _) := by
  subst w
  intro _ _
  apply Txn.keeps (mark_eq hs r.change.pass).le
  have x := reach hs r.change.pass
  exact x


open Context.Covers
variable {R : Ray C.R.W.arch} (h : C.Covers R.G s)

private def cabin : Seal
    (shelf h (h.wx lamp).unitTray)
    (h.zone.mark (mag lamp R.t) (placeDock lamp R.t)) (h.fuseObj lamp) :=
  ⟨h.zone.pose _ _,h.zone.pose_conc _ _⟩

private lemma fuse_eq {a : R.Wire h.zone.air} (ha : R.Inside a) :
    ringOut h (cabin h) (h.tm_mark lamp) = h.meterSample.edge a := by
  have x : a = h.fuseWire :=
    (Bimod.Square.transfer_of_in ha (Log.Proj.inclusion_projection _)).symm.trans
      (Bimod.Square.transfer_of_in h.fuseWire_inside (Log.Proj.inclusion_projection _))
  rw [x]
  rfl


lemma face_rich {w} (e : w = mark h.zone)
    {a : R.Wire h.zone.air} (ha : R.Inside a) :
    Resounds h (unit h.zone) (h.wx lamp).unitTray (reference C.R lamp s)
      (faceAir h.zone e) (vacEntry h h.zone.air) (h.meterSample.edge a) := by
  subst w
  refine ⟨_,h.tm_mark lamp,mark_eq h.zone (pass R.toLens),_,cabin h,𝟙 _,?_,?_⟩
  · rw [Bimod.Equivar, Bimod.Square]
    erw [Bimod.post_id,Bimod.id_pre]
    exact fuse_eq h ha
  intro _ _ _
  refine Txn.preview ?_ ?_
  · have x := reach h.zone (pass R.toLens)
    exact x
  · erw [feed,vacEntry,Iso.refl_hom,Category.comp_id]
    exact ((steam h).map_id _).trans ((spy h).map_id (vacuum h.zone.air)).symm

end Grid

namespace Era

open P4.Snake

variable {e : Epoch} {T : Theme} {q : ℝ → ℝ}
  (E : Era e T q) (o : Voice)

lemma start : E.X.height .vac T.restore = Grid.mark (E.X.zone o) :=
  E.X.pitch_vac_restore (o.axes T)

/-- Vacuum seal at restored pitch. -/
@[instance_reducible]
def airSeal : (E.bank.player o).Vac (vacuum (E.X.zone o).air) :=
  Grid.faceAir _ (E.start o)

lemma air_turn (r : Beat.Turn) :
    E.VacAdvance r o _ (E.airSeal o) := by
  have := Grid.face_turn _ r (E.start o)
  exact this

variable {R : Ray e.R.W.arch} (h : e.Covers R.G (o.axes T))

lemma air_rich {a : R.Wire h.zone.air} (ha : R.Inside a) :
    E.VacRich o h _ (E.airSeal o) a := by
  have p : (E.tour R.toLens).noteHeight .vac T.restore = reference e.R lamp (o.axes T) := by
    change (E.song (visit R.toLens)).pitch (.vac : State T (o.axes T)) T.restore = _
    erw [Song.pitch_restore,show (E.song (visit R.toLens)).bias (.vac : State T (o.axes T)) = 0 from rfl,
      add_zero]
  have x := Grid.face_rich h (E.start o) ha
  rw [VacRich,Rich,p]
  exact x

end Era
end BSD.P6.Jazz

end OAI.NumberTheory.BirchSwinnertonDyer
