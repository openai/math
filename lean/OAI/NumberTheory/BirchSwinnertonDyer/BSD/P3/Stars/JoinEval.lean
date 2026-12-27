module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Join
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realized
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.ReadThread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Dominate

/-!
# Factoring evaluations through joins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]


open SharedCat
variable {D : Type u'} [Category.{v'} D]
variable {J : Finset ι}

namespace FaceLimit

variable {X : Subtype p ⥤ C} {U : C ⥤ D}
variable (F : FaceLimit (X ⋙ U))
variable {t : Thread p}

/-- Reading a formal face everywhere on a thread. -/
def threadSection (a : J ⊆ t.face) :
    Section (X ⋙ U) t.receivers (F.diagram.obj J) where
  proj A h := F.proj A (a.trans (Thread.Sends.face h))
  w f _ _ := F.proj_map f _

def thread (r : Reading X t) (h : (r.sec.post U).Represents)
    (a : J ⊆ t.face) : F.diagram.obj J ⟶ U.obj r.obj :=
  h.lift (F.threadSection a)

@[reassoc]
lemma thread_proj (r : Reading X t) (h : (r.sec.post U).Represents)
    (a : J ⊆ t.face) (A : Subtype p) (k : t.Sends A.val) :
    F.thread r h a ≫ U.map (r.proj A k) =
      F.proj A (a.trans k.face) :=
  h.lift_proj (F.threadSection a) A k

lemma thread_naturality {u : Thread p} (r : Reading X t) (s : Reading X u)
    (h : (r.sec.post U).Represents) (k : (s.sec.post U).Represents)
    {K : Finset ι} (f : J ⟶ K) (l : t ≤ u)
    (a : J ⊆ t.face) (c : K ⊆ u.face) :
    F.diagram.map f ≫ F.thread s k c =
      F.thread r h a ≫ U.map (r.res s l) := by
  refine k.hom_ext (fun A d => ?_)
  change _ ≫ U.map (s.proj _ d) = _ ≫ U.map (s.proj _ d)
  rw [Category.assoc,thread_proj,Category.assoc, ← U.map_comp,
    Reading.res_proj,thread_proj]
  exact F.map_proj f.le _ _

variable [LinearOrder ι] {A B : Sample p} {j : Join A B} (R : j.View X)
variable (hr : ∀ x, ((R.read x).sec.post U).Represents)
variable (a : A.block ⊆ J) (c : B.block ⊆ J)

def atJoin (hr : ∀ x, ((R.read x).sec.post U).Represents) (a : A.block ⊆ J)
    (c : B.block ⊆ J) :
    (Mix.foldMap a c).functor ⋙ faceIncl J ⋙ F.diagram ⟶ R.diagram ⋙ U where
  app x := F.thread (R.read x) (hr x) (j.face x).ge
  naturality x y f := F.thread_naturality (R.read x) (R.read y) (hr x) (hr y)
    (homOfLE (Mix.label_mono f.le)) (j.mono f.le) _ _

variable [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
variable [U.Additive] (d : ℤ)

include hr a c

/-- Evaluation at a realized join. -/
def realJoinFrom :
    (faceCochain d J).obj F.diagram ⟶
      (U.mapHomologicalComplex _).obj (R.cochain d) :=
  ((Mix.foldMap a c).offset d).resWith (X:=faceIncl J ⋙ F.diagram) (F.atJoin R hr a c) ≫
    (((Mix.cell _ _).offset d).cochainIso U R.diagram).inv


lemma realJoinFrom_source :
    F.realJoinFrom R hr a c d ≫ (U.mapHomologicalComplex _).map (R.source d) =
      F.realFrom d A a := by
  let s := (Mix.sourceMap A.block B.block).offset d
  let g := (Mix.foldMap a c).offset d
  let i := ((Mix.cell A.block B.block).offset d).cochainIso U R.diagram
  let P := (Sample.post d X U).app A
  have e : (U.mapHomologicalComplex _).map (R.source d) ≫ P.hom =
      i.hom ≫ s.resWith (X:=R.diagram ⋙ U)
        (Functor.whiskerRight R.sourceIso.hom U) :=
    s.compare_resWith U (X:=R.diagram) R.sourceIso.hom
  change (_ ≫ i.inv) ≫ _ = _ ≫ P.inv
  erw [← cancel_mono P.hom, Category.assoc _ P.inv, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, e,
    Category.assoc, Iso.inv_hom_id_assoc]
  exact s.comp_resWith g (X:=R.diagram ⋙ U) (Z:=faceIncl J ⋙ F.diagram)
    (Functor.whiskerRight R.sourceIso.hom U) (F.atJoin R hr a c)
    (F.atSample A)
    (fun t => F.thread_proj (R.read _) (hr _) (j.face _).ge _
      ((Thread.le_const ..).mp (j.art_source t).le))


lemma realJoinFrom_target :
    F.realJoinFrom R hr a c d ≫ (U.mapHomologicalComplex _).map (R.target d) =
      F.realFrom d B c := by
  let s := (Mix.targetMap A.block B.block).offset d
  let g := (Mix.foldMap a c).offset d
  let i := ((Mix.cell A.block B.block).offset d).cochainIso U R.diagram
  let P := (Sample.post d X U).app B
  have e : (U.mapHomologicalComplex _).map (R.target d) ≫ P.hom =
      i.hom ≫ s.resWith (X:=R.diagram ⋙ U)
        (Functor.whiskerRight R.targetIso.hom U) :=
    s.compare_resWith U (X:=R.diagram) R.targetIso.hom
  change (_ ≫ i.inv) ≫ _ = _ ≫ P.inv
  erw [← cancel_mono P.hom, Category.assoc _ P.inv, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, e,
    Category.assoc, Iso.inv_hom_id_assoc]
  exact s.comp_resWith g (X:=R.diagram ⋙ U) (Z:=faceIncl J ⋙ F.diagram)
    (Functor.whiskerRight R.targetIso.hom U) (F.atJoin R hr a c)
    (F.atSample B)
    (fun t => F.thread_proj (R.read _) (hr _) (j.face _).ge _
      ((Thread.le_const ..).mp (j.art_target t).le))

end FaceLimit

section abelian

variable {X : Subtype p ⥤ C}
variable [Abelian C] [Abelian D] {U : C ⥤ D} [U.Additive] [PreservesFiniteLimits U]
variable (hp : Habitat b p) (hx : Subdivision (X ⋙ U))

include hp hx in
lemma Reading.post_represents {t : Thread p} (r : Reading X t) :
    (r.sec.post U).Represents :=
  Thread.represents hp hx (r.core.post U)

namespace FaceLimit

variable [HasFiniteBiproducts C] [HasFiniteBiproducts D] [LinearOrder ι] (F : FaceLimit (X ⋙ U))
variable (d : ℤ) {A : Sample p} {j : Join A A} (R : j.View X)

def realJoin :
    (faceCochain d A.block).obj F.diagram ⟶
      (U.mapHomologicalComplex _).obj (R.cochain d) :=
  F.realJoinFrom R (fun x => (R.read x).post_represents hp hx)
    Finset.Subset.rfl Finset.Subset.rfl d

lemma realJoin_source :
    F.realJoin hp hx d R ≫ (U.mapHomologicalComplex _).map (R.source d) = F.real d A := by
  rw [realJoin,realJoinFrom_source,realFrom_refl]

lemma realJoin_target :
    F.realJoin hp hx d R ≫ (U.mapHomologicalComplex _).map (R.target d) = F.real d A := by
  rw [realJoin,realJoinFrom_target,realFrom_refl]

end FaceLimit
end abelian


namespace Join

variable [LinearOrder ι] {A B : Sample b.Valid} (j : Join A B)

open Filter

/-- Domination from a common mesh on any larger block. -/
lemma exists_fold (ax : (↑J : Set ι) ⊆ b.axes)
    (a : A.block ⊆ J) (c : B.block ⊆ J) :
    ∃ M : Tests b.Valid J, j.Fold M.sample := by
  have bd : ∀ᶠ R in atTop, ∀ x i, ((j.art x).piece i).val.Bounded R R :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      ((j.art _).piece _).property.eventually_bounded
  obtain ⟨R,r,u,v⟩ := (bd.and (A.eventually_bounded.and B.eventually_bounded)).exists
  obtain ⟨M,m⟩ := Tests.exists_dominant ax R R
  refine ⟨M,Sample.arrow (m.arrow u a),Sample.arrow (m.arrow v c),fun x =>
    (Thread.const_le ..).mpr (fun i => ?_)⟩
  exact m (Mix.fold a c x) _
    ((j.face x).ge.trans ((j.art x).weave.piece_face i).ge) (r x i)

lemma exists_fold_union :
    ∃ M : Tests b.Valid (A.block ∪ B.block), j.Fold M.sample :=
  j.exists_fold (by rw [Finset.coe_union]; exact Set.union_subset A.axes B.axes)
    Finset.subset_union_left Finset.subset_union_right

variable [Preadditive C] [HasFiniteBiproducts C] {X : Subtype b.Valid ⥤ C}
variable {j} (R : j.View X) (d : ℤ) (U : CochainComplex C ℤ ⥤ D)


lemma View.localIntertwines
    (f : U.obj ((A.cochain d).obj X) ⟶ U.obj ((B.cochain d).obj X))
    (e : U.map (R.source d) ≫ f = U.map (R.target d)) :
    LocalIntertwines (Sample.tower d X ⋙ U) (A:=A) (B:=B) f := by
  obtain ⟨M,m⟩ := j.exists_fold_union
  refine ⟨M.sample,homOfLE (Sample.ofArrow m.source),homOfLE (Sample.ofArrow m.target),
    ?_,fun _ hi => Finset.mem_union.mp hi⟩
  simp only [Functor.comp_map]
  erw [← R.fromFold_source d m,← R.fromFold_target d m,
    U.map_comp,U.map_comp _ (R.target d),Category.assoc,e]

end Join

namespace Join.View

variable [LinearOrder ι] [Preadditive C] [HasFiniteBiproducts C]
variable {X Y : Subtype p ⥤ C} {A B A' B' : Sample p}
variable {j : Join A B} {j' : Join A' B'}
variable (R : j.View X) (d : ℤ) (U : CochainComplex C ℤ ⥤ D)
variable (h : IsIso (U.map (R.source d)))

/-- Invert the source projection and project to the target. -/
def transfer (h : IsIso (U.map (R.source d))) :
    U.obj ((A.cochain d).obj X) ⟶ U.obj ((B.cochain d).obj X) :=
  inv (U.map (R.source d)) ≫ U.map (R.target d)

@[reassoc]
lemma source_transfer :
    U.map (R.source d) ≫ R.transfer d U h = U.map (R.target d) :=
  IsIso.hom_inv_id_assoc ..


lemma transfer_eq
    (f : U.obj ((A.cochain d).obj X) ⟶ U.obj ((B.cochain d).obj X))
    (e : U.map (R.source d) ≫ f = U.map (R.target d)) :
    R.transfer d U h = f := by rw [transfer, ← e, IsIso.inv_hom_id_assoc]

lemma transfer_res (S : j'.View X) (g : j.Arrow j') (k : IsIso (U.map (S.source d))) :
    R.transfer d U h ≫ U.map ((Sample.tower d X).map (homOfLE (Sample.ofArrow g.target))) =
      U.map ((Sample.tower d X).map (homOfLE (Sample.ofArrow g.source))) ≫
        S.transfer d U k := by
  erw [← cancel_epi (U.map (R.source d)), source_transfer_assoc, ← U.map_comp,
    ← R.res_target d S g, ← U.map_comp_assoc, ← R.res_source d S g,
    U.map_comp,U.map_comp _ (S.source d),Category.assoc,source_transfer]

lemma transfer_map (S : j.View Y) (η : X ⟶ Y) (k : IsIso (U.map (S.source d))) :
    R.transfer d U h ≫ U.map ((B.cochain d).map η) =
      U.map ((A.cochain d).map η) ≫ S.transfer d U k := by
  erw [← cancel_epi (U.map (R.source d)), source_transfer_assoc, ← U.map_comp,
    ← R.map_target d S η, ← U.map_comp_assoc, ← R.map_source d S η,
    U.map_comp,U.map_comp _ (S.source d),Category.assoc,source_transfer]


lemma transfer_target {j' : Join A B'} (S : j'.View X) (g : j.Arrow j')
    (k : IsIso (U.map (S.source d))) :
    R.transfer d U h ≫ (Sample.tower d X ⋙ U).map (homOfLE (Sample.ofArrow g.target)) =
      S.transfer d U k := by
  have e := R.transfer_res d U h S g k
  erw [show homOfLE (Sample.ofArrow g.source) = 𝟙 _ from rfl, (Sample.tower d X).map_id,
    U.map_id,Category.id_comp] at e
  exact e

lemma transfer_agree {j' : Join A B} (S : j'.View X) (g : j.Arrow j')
    (k : IsIso (U.map (S.source d))) :
    R.transfer d U h = S.transfer d U k := by
  erw [← R.transfer_target d U h S g k, show homOfLE (Sample.ofArrow g.target) = 𝟙 _ from rfl,
    (Sample.tower d X ⋙ U).map_id,Category.comp_id]

end Join.View

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
