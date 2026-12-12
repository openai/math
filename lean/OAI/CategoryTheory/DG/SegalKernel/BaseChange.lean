import OAI.CategoryTheory.DG.SegalKernel.RestrictionSystem

/-!
Graphs and cographs describe change of base and the universal cell extending a kernel.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BicategoryData

def BicategoryData.Icon.reindex {I J K : Type*} {C : BicategoryStruct I} {D : BicategoryStruct J}
    {f : I → J} {F G : LaxFunctor C D f} (e : Icon F G) (s : K → I) :
    Icon (F.reindex s) (G.reindex s) where
  app := e.app
  naturality := e.naturality
  unit k := e.unit (s k)
  cmp := e.cmp

namespace SegalKernel

open _root_.CategoryTheory BicategoryData

variable {V W : Type} {loose : Bool} {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {a : AlgebraDiagram.Map j A B}
  {X Y Z T : ModuleDiagram A loose} {X' Y' Z' T' : ModuleDiagram B loose}
  {u : ModuleDiagram.Map a X X'} {v : ModuleDiagram.Map a Y Y'}
  {w : ModuleDiagram.Map a Z Z'} {d : ModuleDiagram.Map a T T'}
  {P : SegalKernel X Y} {P' : SegalKernel X' Y'}
  {Q : SegalKernel Y Z} {Q' : SegalKernel Y' Z'}
  {R : SegalKernel Z T} {R' : SegalKernel Z' T'}

/-- Precompose with a cell. -/
def pre {M : SegalKernel X Y} (f : M ⟶ P) (t : MapOver u v P P') : MapOver u v M P' :=
  t.before f.hom

/-- Postcompose with a cell. -/
def post (t : MapOver u v P P') {N : SegalKernel X' Y'} (g : P' ⟶ N) : MapOver u v P N :=
  t.after g.hom

lemma post_id (t : MapOver u v P P') : post t (𝟙 P') = t :=
  t.after_id

lemma pre_comp {M N : SegalKernel X Y} (f : M ⟶ N) (g : N ⟶ P) (t : MapOver u v P P') :
    pre (f ≫ g) t = pre f (pre g t) :=
  t.before_comp f.hom g.hom

lemma post_comp (t : MapOver u v P P') {M N : SegalKernel X' Y'} (f : P' ⟶ M) (g : M ⟶ N) :
    post t (f ≫ g) = post (post t f) g :=
  t.after_comp f.hom g.hom

lemma exchange {M : SegalKernel X Y} {N : SegalKernel X' Y'}
    (f : M ⟶ P) (t : MapOver u v P P') (g : P' ⟶ N) :
    post (pre f t) g = pre f (post t g) :=
  t.exchange f.hom g.hom

/-- Unit cell over u. -/
abbrev unitCell (hx : X.Segal) (hx' : X'.Segal) (u : ModuleDiagram.Map a X X') :
    MapOver u u (identity hx) (identity hx') :=
  diagonalCell (segal_diagonal hx) (segal_diagonal hx') u

namespace BaseChange

structure DiagramMap (a : AlgebraDiagram.Map j A B) (loose : Bool) where
  source : ModuleDiagram A loose
  target : ModuleDiagram B loose
  map : ModuleDiagram.Map a source target

abbrev diagramMap (u : ModuleDiagram.Map a X X') : DiagramMap a loose := ⟨_, _, u⟩

section

variable (a) (loose : Bool)

abbrev Source : BicategoryData (DiagramMap a loose) :=
  (derivedBicategory A loose).reindex DiagramMap.source

abbrev Target : BicategoryData (DiagramMap a loose) :=
  (derivedBicategory B loose).reindex DiagramMap.target

abbrev PullbackBicategory := (inducedMonad a).derived loose

def changeCoeff :
    LaxFunctor (Source a loose) (PullbackBicategory a loose) (fun i :
        DiagramMap a loose => i.source) :=
  (ChangeCoefficients.derivedChange a loose).reindex DiagramMap.source

lemma strong : (changeCoeff a loose).Strong where
  unit i := (ChangeCoefficients.derivedChange_strong a loose).unit i.source
  cmp := (ChangeCoefficients.derivedChange_strong a loose).cmp

def restrict :
    LaxFunctor (Target a loose) (PullbackBicategory a loose) (fun i :
        DiagramMap a loose => i.source) :=
  (monadMapInc a).derive DiagramMap.map

end

section
variable (u v)

abbrev source (P : SegalKernel X Y) : (Source a loose).hom (diagramMap u) (diagramMap v) :=
  P.obj

abbrev target (P' : SegalKernel X' Y') : (Target a loose).hom (diagramMap u) (diagramMap v) :=
  P'.obj

end

def baseChangeHom (t : MapOver u v P P') :
    (changeCoeff a loose).obj (source u v P) ⟶ (BaseChange.restrict a loose).obj (target u v P') :=
  t.hom

def ofBaseChangeHom (p : (changeCoeff a loose).obj (source u v P) ⟶
      (BaseChange.restrict a loose).obj (target u v P')) :
    MapOver u v P P' :=
  ⟨p⟩

end BaseChange

open _root_.OAI.CategoryTheory.DG.SegalKernel.BaseChange

section

variable (hy : Y.Segal) (hy' : Y'.Segal)

/-- Horizontal composition across changes. -/
def join (t : MapOver u v P P') (s : MapOver v w Q Q') :
    MapOver u w (compose hy P Q) (compose hy' P' Q') :=
  ofBaseChangeHom (without_expected_type IconComposition.join (strong a loose)
      (BaseChange.restrict a loose) (baseChangeHom t) (baseChangeHom s))

lemma baseChangeHom_join (t : MapOver u v P P') (s : MapOver v w Q Q') :
    baseChangeHom (join hy hy' t s) =
      (without_expected_type IconComposition.join (strong a loose) (BaseChange.restrict a loose)
          (baseChangeHom t) (baseChangeHom s)) := rfl

end

/-! ## Comparison at a frame -/

abbrev componentFunctor (u : ModuleDiagram.Map a X X') (x : VertexString V) :=
  MoritaObj.Restriction.funOf (u.app x)

abbrev restrictBimodule (u : ModuleDiagram.Map a X X') (v : ModuleDiagram.Map a Y Y')
    (P' : SegalKernel X' Y') (x : VertexString V) :=
  (bimoduleAt P' (x.relabel j)).res (componentFunctor u x) (componentFunctor v x)

def restrictionComparison (u : ModuleDiagram.Map a X X') (v : ModuleDiagram.Map a Y Y')
    (P' : SegalKernel X' Y') (x : VertexString V) :
    DerivedHom (Kernel.bimodule (KernelPairings.restrict (u.app x) (v.app x)
          (derivedKernelAt P'.obj (x.relabel j))))
      (restrictBimodule u v P' x) :=
  ho (Kernel.Restriction.restrictIso (u.app x) (v.app x) (derivedKernelAt P'.obj (x.relabel j))).hom

instance (u : ModuleDiagram.Map a X X') (v : ModuleDiagram.Map a Y Y')
    (P' : SegalKernel X' Y') (x : VertexString V) : IsIso (restrictionComparison u v P' x) :=
  (WeakEq.iso (Kernel.Restriction.restrictIso _ _ (derivedKernelAt P'.obj (x.relabel j))).hom).isIso

/-- Frame an across cell. -/
def evalOver (t : MapOver u v P P') (x : VertexString V) :
    DerivedHom (bimoduleAt P x) (restrictBimodule u v P' x) :=
  (Kernel.toBimodules_homotopical (X.obj x) (Y.obj x)).map (t.app x) ≫
    restrictionComparison u v P' x

open DerivedHom in
lemma restrictionComparison_nat (u : ModuleDiagram.Map a X X') (v : ModuleDiagram.Map a Y Y')
    {N : SegalKernel X' Y'} (g : P' ⟶ N) (x : VertexString V) :
    (Kernel.toBimodules_homotopical (X.obj x) (Y.obj x)).map
      ((DGModule.homotopical_pull ((u.tensor v.op).app x)).map
        (ModuleRep.derivedEval _ _ (x.relabel j) g.hom)) ≫ restrictionComparison u v N x =
      restrictionComparison u v P' x ≫ DerivedHom.restrictBimodule (componentFunctor u x)
        (componentFunctor v x) (mapBimodule g (x.relabel j)) :=
  Kernel.Restriction.restrictIso_naturality (u.app x) (v.app x) (derivedComponent g.hom
      (x.relabel j))

lemma evalOver_pre {M : SegalKernel X Y} (f : M ⟶ P) (t : MapOver u v P P') (x : VertexString V) :
    evalOver (pre f t) x = mapBimodule f x ≫ evalOver t x := by
  unfold evalOver pre
  erw [t.before_app, Homotopical.map_comp, Category.assoc]
  rfl

lemma evalOver_post (t : MapOver u v P P') {N : SegalKernel X' Y'} (g : P' ⟶ N)
    (x : VertexString V) :
    evalOver (post t g) x = evalOver t x ≫
      DerivedHom.restrictBimodule (componentFunctor u x) (componentFunctor v x)
        (mapBimodule g (x.relabel j)) := by
  unfold evalOver post
  rewrite [t.after_app, Homotopical.map_comp, Category.assoc, Category.assoc]
  exact congrArg ((Kernel.toBimodules_homotopical (X.obj x) (Y.obj x)).map (t.app x) ≫ ·)
    (restrictionComparison_nat u v g x)

namespace BaseChange

section
variable (a) (loose : Bool) (x : VertexString V)

abbrev evalSource : LaxFunctor (Source a loose) MoritaObj.bicategory
    (fun i : DiagramMap a loose => i.source.obj x) :=
  ((diagonalMonad A).derivedEval loose x).reindex DiagramMap.source

abbrev evalPullback := (inducedMonad a).derivedEval loose x

def sourceIcon : Icon (evalSource a loose x)
    ((changeCoeff a loose).comp (evalPullback a loose x)) :=
  (ChangeCoefficients.icon a loose x).reindex DiagramMap.source

abbrev evalTarget :=
  MonadMap.derivedEval (diagonalMonad B) (fun i : DiagramMap a loose => i.target) (x.relabel j)

abbrev restrictComponent :=
  MonadMap.restrict (fun i : DiagramMap a loose => i.map) x

def targetIcon : Icon ((BaseChange.restrict a loose).comp (evalPullback a loose x))
    (without_expected_type (evalTarget a loose x).comp (restrictComponent a loose x)) :=
  (monadMapInc a).icon DiagramMap.map x

end
variable (x : VertexString V)

lemma targetIcon_target (u : ModuleDiagram.Map a X X') (v : ModuleDiagram.Map a Y Y')
    (P' : SegalKernel X' Y') :
    (targetIcon a loose x).app (target u v P') = restrictionComparison u v P' x :=
  (monadMapInc a).icon_app (fun i : DiagramMap a loose => i.map) x
    (i := diagramMap u) (k := diagramMap v) P'.obj

lemma eval_baseChange (t : MapOver u v P P') :
    IconComposition.route (sourceIcon a loose x) (targetIcon a loose x) (baseChangeHom t) =
      evalOver t x := by
  unfold IconComposition.route
  rw [targetIcon_target]
  exact Category.id_comp _

end BaseChange

lemma evalOver_join (hy : Y.Segal) (hy' : Y'.Segal)
    (t : MapOver u v P P') (s : MapOver v w Q Q') (x : VertexString V) :
    compComparison hy P Q x ≫ evalOver (join hy hy' t s) x =
      (MoritaObj.bicategory.map (evalOver t x) (evalOver s x) ≫
        ho (MoritaObj.Restriction.cmp (componentFunctor u x) (componentFunctor v x)
            (componentFunctor w x)
          (bimoduleAt P' (x.relabel j)) (bimoduleAt Q' (x.relabel j)))) ≫
        DerivedHom.restrictBimodule (componentFunctor u x) (componentFunctor w x)
          (compComparison hy' P' Q' (x.relabel j)) := by
  have r := eval_baseChange x (join hy hy' t s)
  rw [baseChangeHom_join] at r
  have d := IconComposition.diagram (strong a loose) (baseChangeHom t) (baseChangeHom s)
    (H := evalPullback a loose x) (U := evalSource a loose x)
    (sourceIcon a loose x) (targetIcon a loose x) (eval_baseChange x t) (eval_baseChange x s) r
  exact d

variable {C : Type*} [Category* C]

lemma post_nat {p : C ⥤ SegalKernel X Y} {p' : C ⥤ SegalKernel X' Y'}
    (t : NaturalMapOver u v p p') {i k : C} (f : i ⟶ k) :
    post (t.cell i) (p'.map f) = pre (p.map f) (t.cell k) :=
  t.natural f

end SegalKernel

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.SegalKernel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory BicategoryData

variable {V : Type} {loose : Bool} {A : AlgebraDiagram V DG.DGCat}
  {X Y X' Y' : ModuleDiagram A loose} {S T S' T' : SegalDiagram A loose}

lemma evalTransfer_app (x : VertexString V) (f : DiagramHom S S') (g : DiagramHom T T')
    (P : SegalKernel S'.1 T'.1) :
    (evalTransfer A loose x).app f g P = restrictionComparison f g P x :=
  (monadMapId (diagonalMonad A)).icon_app (RestrictionSystem.arrow A loose) x
    (i := postArrow f) (k := postArrow g) P.obj

namespace IdentityRestriction

lemma view_enter {A B : DG.DGCat} (P : Kernel A B)
    (f : P ⟶ KernelPairings.restrict (𝟙 A) (𝟙 B) P)
    (h : ∀ a, f.app a = 𝟙 (P.C a)) :
    ho (Kernel.bimoduleMap f) ≫ ho (Kernel.Restriction.restrictIso (𝟙 A) (𝟙 B) P).hom = 𝟙 _ := by
  rewrite [← ho_comp, ← ho_id]
  congr 1
  apply BigradedDG.Morita.Bimodule.app_ext
  intro a b p
  exact DFunLike.congr_fun (h (a, b)) p

lemma map_idIso (P : SegalKernel X Y) (x : VertexString V) :
    mapBimodule ((idIso X Y).hom.app P) x ≫ restrictionComparison X.refl Y.refl P x = 𝟙 _ := by
  let f := rawUnit (refl_both X Y) P.raw
  change (evalDerived A.diagonal X Y x).map (ho f) ≫ _ = _
  rewrite [evalDerived_ho]
  exact view_enter (derivedKernelAt P.obj x) (component f x)
    (fun a => eq_of_heq (rawUnit_app (refl_both X Y) P.raw x a))

end IdentityRestriction

section
variable (hx : X.Segal) (hy : Y.Segal) (hx' : X'.Segal) (hy' : Y'.Segal)
    (f : ModuleDiagram.Hom X X') (g : ModuleDiagram.Hom Y Y')

abbrev toDiagramHom (hx : X.Segal) (hx' : X'.Segal) (f : ModuleDiagram.Hom X X') :
    DiagramHom ⟨X, hx⟩ ⟨X', hx'⟩ := f

abbrev segalGraph (hx' : X'.Segal) (f : ModuleDiagram.Hom X X') : SegalKernel X X' :=
  graph f (segal_diagonal hx')

abbrev segalCograph (hx' : X'.Segal) (f : ModuleDiagram.Hom X X') : SegalKernel X' X :=
  cograph f (segal_diagonal hx')

def extend : SegalKernel X Y ⥤ SegalKernel X' Y' :=
  prepend hx (segalCograph hx' f) Y ⋙ append X' hy (segalGraph hy' g)

/-- Adjunction with restriction. -/
def extension : extend hx hy hx' hy' f g ⊣ restrict f g :=
  (restrictions A loose).extension (toDiagramHom hx hx' f) (toDiagramHom hy hy' g)

end

lemma evalTransfer_rise (x : VertexString V) (P : (bicategory A loose).hom S T) :
    (evalLax A loose x).map ((restrictions A loose).idResApp P).hom ≫
        (evalTransfer A loose x).app ((restrictions A loose).id S) ((restrictions A loose).id T) P =
      (MoritaObj.restrictions.idResApp ((evalLax A loose x).obj P)).hom := by
  rewrite [evalTransfer_app]
  exact IdentityRestriction.map_idIso P x

/-- Transfer the marks through a frame. -/
def restrictedMarks {L : DG.DGCat → Type*}
    {P : FiberPairings MoritaObj.bicategory.toBicategoryStruct L}
    (M : MoritaObj.restrictions.RestrictionOnFibers P)
    (A : AlgebraDiagram V DG.DGCat) (loose : Bool) (x : VertexString V) :
    (restrictions A loose).RestrictionOnFibers (P.pull (evalLax A loose x)) :=
  (evalTransfer A loose x).pullbackOnFibers M (fun a => M.refl a) (fun p => by
    rewrite [RestrictionSystem.RestrictionComparison.restrictEquiv_apply, ← P.comp, evalTransfer_rise]
    exact M.restrictEquiv_idResApp p)

lemma restrictedMarks_take {L : DG.DGCat → Type*}
    {P : FiberPairings MoritaObj.bicategory.toBicategoryStruct L}
    (M : MoritaObj.restrictions.RestrictionOnFibers P) (x : VertexString V)
    (f : DiagramHom S S') (g : DiagramHom T T') {a a' b b'}
    (s : M.MapsLabel (evalHom x f) a a') (t : M.MapsLabel (evalHom x g) b b')
    (N : SegalKernel S'.1 T'.1)
    (p : P.Values (Ho.of (bimoduleAt ((restrict f g).obj N) x)) a b) :
    (restrictedMarks (P := P) (L := L) M A loose x).restrictEquiv (f := f) (g := g) s t N p =
      M.restrictEquiv s t (Ho.of (bimoduleAt N x)) (P.map (i := S.1.obj x) (j := T.1.obj x)
          (restrictionComparison f g N x) p) := by
  rewrite [← evalTransfer_app x f g N]
  rfl

/-! ## Locality for frames -/

variable {Z : ModuleDiagram A loose}
  (hx : X.Segal) (hy : Y.Segal) (hx' : X'.Segal) (hy' : Y'.Segal)
  (f : ModuleDiagram.Hom X X') (g : ModuleDiagram.Hom Y Y')
  {P P' : SegalKernel X Y} {Q Q' : SegalKernel Y Z}

def horizCompIso (a : P ≅ P') (b : Q ≅ Q') :
    compose hy P Q ≅ compose hy P' Q' where
  hom := horizComp hy a.hom b.hom
  inv := horizComp hy a.inv b.inv
  hom_inv_id := by rw [← horizComp_comp, a.hom_inv_id, b.hom_inv_id, horizComp_id]
  inv_hom_id := by rw [← horizComp_comp, a.inv_hom_id, b.inv_hom_id, horizComp_id]

lemma horizComp_bimoduleAt_iso (a : P ⟶ P') (b : Q ⟶ Q')
    (x : VertexString V) (ha : IsIso (mapBimodule a x)) (hb : IsIso (mapBimodule b x)) :
    IsIso (mapBimodule (horizComp hy a b) x) := by
  rw [← isIso_comp_left_iff (compComparison hy P Q x), ← compComparison_naturality,
      isIso_comp_right_iff]
  exact inferInstanceAs (IsIso (MoritaObj.bicategory.mapIso
    (asIso (mapBimodule a x)) (asIso (mapBimodule b x))).hom)

lemma extend_bimoduleAt_iso (a : P ⟶ P')
    (x : VertexString V) (ha : IsIso (mapBimodule a x)) :
    IsIso (mapBimodule ((extend hx hy hx' hy' f g).map a) x) := by
  refine horizComp_bimoduleAt_iso hy _ (𝟙 (segalGraph hy' g)) x ?_ ?_
  · exact horizComp_bimoduleAt_iso hx (𝟙 (segalCograph hx' f)) a x (by rw [bimoduleAt_id]; infer_instance) ha
  · rw [bimoduleAt_id]
    infer_instance

abbrev graphComposite (hx : X.Segal) (hx' : X'.Segal) (hy' : Y'.Segal)
    (f : ModuleDiagram.Hom X X') (g : ModuleDiagram.Hom X Y') : SegalKernel X' Y' :=
  compose hx (segalCograph hx' f) (segalGraph hy' g)

def extendUnitIso (g : ModuleDiagram.Hom X Y') :
    (extend hx hx hx' hy' f g).obj (identity hx) ≅ graphComposite hx hx' hy' f g :=
  horizCompIso hx (rightIso hx (segalCograph hx' f)) (Iso.refl (segalGraph hy' g))

end

end OAI.CategoryTheory.DG.SegalKernel

/-! Universal cell for extending linear kernels. In particular, extending the diagonal gives a
ribbon. -/

namespace OAI.CategoryTheory.DG.SegalKernel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

variable {V : Type} {loose : Bool} {A : AlgebraDiagram V DG.DGCat}
  {X Y : ModuleDiagram A loose}

section
variable {W : Type} {j : V → W} {B : AlgebraDiagram W DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {X' Y' : ModuleDiagram B loose}
  {f : ModuleDiagram.Map a X X'} {g : ModuleDiagram.Map a Y Y'}
  {P : SegalKernel X Y} {N : SegalKernel X' Y'}

def Corepresents (t : MapOver f g P N) : Prop :=
  ∀ (Q : SegalKernel X' Y'), Function.Bijective (fun u : N ⟶ Q => post t u)

lemma Corepresents.post_iso {t : MapOver f g P N} (h : Corepresents t)
    {M : SegalKernel X' Y'} (e : N ≅ M) : Corepresents (post t e.hom) := by
  intro Q
  simp_rw [← post_comp]
  have d : Function.Bijective (fun u : M ⟶ Q => e.hom ≫ u) :=
    ⟨fun _ _ w => (cancel_epi e.hom).mp w, fun u => ⟨e.inv ≫ u, e.hom_inv_id_assoc _⟩⟩
  exact (h Q).comp d

end

variable {X' Y' : ModuleDiagram A loose}
  (f : ModuleDiagram.Hom X X') (g : ModuleDiagram.Hom Y Y')

/-- Turn a cell into restriction into an across cell. -/
def fromRestrictedHom {P : SegalKernel X Y} {Q : SegalKernel X' Y'}
    (u : P ⟶ (restrict f g).obj Q) : MapOver f g P Q :=
  pre u ((restrictNaturalMapOver f g).cell Q)

lemma fromRestrictedHom_bijective (P : SegalKernel X Y) (Q : SegalKernel X' Y') :
    Function.Bijective (fromRestrictedHom (P := P) (Q := Q) f g) :=
  restrictNaturalMapOver_represents f g Q P

lemma post_fromRestrictedHom {P : SegalKernel X Y} {Q R : SegalKernel X' Y'}
    (u : P ⟶ (restrict f g).obj Q) (b : Q ⟶ R) :
    post (fromRestrictedHom f g u) b = fromRestrictedHom f g (u ≫ (restrict f g).map b) := by
  unfold fromRestrictedHom
  rw [exchange, pre_comp]
  exact congrArg (pre u) (SegalKernel.post_nat (restrictNaturalMapOver f g) b)

lemma pre_fromRestrictedHom {P P' : SegalKernel X Y} {Q : SegalKernel X' Y'}
    (a : P ⟶ P') (u : P' ⟶ (restrict f g).obj Q) :
    pre a (fromRestrictedHom f g u) = fromRestrictedHom f g (a ≫ u) :=
  (pre_comp a u _).symm

lemma evalOver_restrictNaturalMapOver (Q : SegalKernel X' Y') (x : VertexString V) :
    evalOver ((restrictNaturalMapOver f g).cell Q) x = restrictionComparison f g Q x := by
  unfold evalOver
  rewrite [restrictNaturalMapOver_app, Homotopical.map_id]
  exact Category.id_comp (restrictionComparison f g Q x)

section

variable {F : SegalKernel X Y ⥤ SegalKernel X' Y'}
  (d : F ⊣ restrict f g)

/-- Universal cells from a left adjoint to restriction. -/
def adjunctionUnitOver : NaturalMapOver f g (𝟭 _) F where
  cell P := fromRestrictedHom f g (d.unit.app P)
  natural {P Q} a :=
    show post (fromRestrictedHom f g (d.unit.app P)) (F.map a) =
        pre a (fromRestrictedHom f g (d.unit.app Q))
    from by
      rw [post_fromRestrictedHom, pre_fromRestrictedHom]
      exact congrArg (fromRestrictedHom f g) (d.unit.naturality a).symm

lemma adjunctionUnitOver_post {P : SegalKernel X Y} {Q : SegalKernel X' Y'} (u : F.obj P ⟶ Q) :
    post ((adjunctionUnitOver f g d).cell P) u = fromRestrictedHom f g (d.homEquiv P Q u) := by
  rw [Adjunction.homEquiv_unit]
  exact post_fromRestrictedHom f g _ u

lemma adjunctionUnitOver_corepresents (P : SegalKernel X Y) :
    Corepresents ((adjunctionUnitOver f g d).cell P) := by
  intro Q
  simp_rw [adjunctionUnitOver_post]
  exact (fromRestrictedHom_bijective f g P Q).comp (d.homEquiv P Q).bijective

end

variable (hx : X.Segal) (hy : Y.Segal)
    (hx' : X'.Segal) (hy' : Y'.Segal)
    (F : ModuleDiagram.Hom X X') (G : ModuleDiagram.Hom Y Y')

def extensionUnit : NaturalMapOver F G (𝟭 _) (extend hx hy hx' hy' F G) :=
  adjunctionUnitOver F G (extension hx hy hx' hy' F G)

lemma extensionUnit_corepresents (P : SegalKernel X Y) :
    Corepresents ((extensionUnit hx hy hx' hy' F G).cell P) :=
  adjunctionUnitOver_corepresents F G (extension hx hy hx' hy' F G) P

variable (G : ModuleDiagram.Hom X Y')

/-- Universal cell extending the identity. -/
def graphCompositeCell : MapOver F G (identity hx) (graphComposite hx hx' hy' F G) :=
  post ((extensionUnit hx hx hx' hy' F G).cell (identity hx)) (extendUnitIso hx hx' hy' F G).hom

lemma graphCompositeCell_corepresents :
    Corepresents (graphCompositeCell hx hx' hy' F G) :=
  (extensionUnit_corepresents hx hx hx' hy' F G (identity hx)).post_iso
    (extendUnitIso hx hx' hy' F G)

end

end OAI.CategoryTheory.DG.SegalKernel
