import OAI.CategoryTheory.DG.CenteredLifts
import OAI.CategoryTheory.DG.SeamModules

/-!
A cocone on a cyclic bar diagram lifts to a module cocone on the associated centered strings.
-/

namespace OAI.CategoryTheory.DG.CenteredDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Functor
open RepLift RepLift.CenteredString

variable {V W : Type}

namespace AugmentedString

/-- Adjoin tip and its unique maps. -/
@[elab_as_elim]
def casesOn {motive : CenteredString true V → Sort*}
    (x : CenteredString true V)
    (path : ∀ c y, motive (path true c y))
    (tip : ∀ p, motive (tip p)) : motive x := by
  obtain ⟨_|n,p,c,h⟩ := x
  · have k := (h rfl).1
    cases k
    exact tip p
  · exact path c ⟨n, p⟩

variable {D : Type*} [Category* D] (F : VertexString V ⥤ D)
  {Z : D} (c : F ⟶ (const _).obj Z)

theorem impossible {p : Fin 0 → V} {b x} (f : tip p ⟶ path true b x) : False :=
  Fin.elim0 (f.idx ⟨0, Nat.succ_pos _⟩)

abbrev pathVertexString (b : Bool) (x : VertexString V) :=
  (path true b x).palindrome (Nat.succ_ne_zero _)

def obj (Z : D) (x : CenteredString true V) : D :=
  casesOn x (fun b y => F.obj (pathVertexString b y)) (fun _ => Z)

def send {x y} (f : x ⟶ y) : obj F Z x ⟶ obj F Z y := by
  cases x using casesOn <;> cases y using casesOn
  case path.path =>
    exact F.map (Palindrome.map (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) f)
  case path.tip b x p =>
    exact c.app (pathVertexString b x)
  case tip.path => exact (impossible f).elim
  case tip.tip => exact 𝟙 Z

def run : CenteredString true V ⥤ D where
  obj := obj F Z
  map := send F c
  map_id x := by
    cases x using casesOn
    case path b x =>
      exact (congrArg F.map (Palindrome.map_id (x := path true b x) (Nat.succ_ne_zero _))).trans
        (F.map_id _)
    case tip => rfl
  map_comp {x y z} f g := by
    cases x using casesOn <;> cases y using casesOn <;> cases z using casesOn
    case path.path.path =>
      exact (congrArg F.map (Palindrome.map_comp (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
        (Nat.succ_ne_zero _) f g)).trans (F.map_comp _ _)
    case path.path.tip =>
      exact ((c.naturality (Palindrome.map (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) f)).trans
        (comp_id _)).symm
    case path.tip.tip => exact (comp_id _).symm
    case tip.tip.tip => exact (comp_id _).symm
    case tip.path.path => exact (impossible f).elim
    case tip.path.tip => exact (impossible f).elim
    case path.tip.path => exact (impossible g).elim
    case tip.tip.path => exact (impossible g).elim

theorem path_of {x : CenteredString true V} (hx : x.size ≠ 0) :
    ∃ b y, x = path true b y := by
  cases x using casesOn with
  | path => exact ⟨_, _, rfl⟩
  | tip => exact (hx rfl).elim

end AugmentedString

variable {s t : Seam.{0}}
  {X : SplitDiagram (TermContext s.Color) DG.DGCat} {Y : SplitDiagram
      (TermContext t.Color) DG.DGCat}
  {Z Z' : DG.DGCat}

namespace CyclicModule

variable (c : X.barDiagram ⟶ (const _).obj Z)

def base : CenteredString true s.Node ⥤ DGCat :=
  AugmentedString.run X.barDiagram c

open VertexString (GapEmbedding barMap)
open DoubledAlgebra (indexing)

section

variable {x r : CenteredString true s.Node} {l : CenteredString false s.Node}

theorem cuts (p : Split x l r) : Cuts p.inner.toEdges (p.outer.toBar p.outerEnds) :=
  GapEmbedding.barContext_cuts _ _ p.split _

theorem algebra_active {a b : CenteredString false s.Node} (f : a ⟶ b) :
    Active ((PathColor.seam s).map ((indexing s.Node).row.map f)) :=
  (PathColor.seam_preservesSlots s).active ((indexing s.Node).active f)

theorem algebra_cuts {ab a b : CenteredString false s.Node} (q : Split ab a b) :
    Cuts ((PathColor.seam s).map q.inner.project) ((PathColor.seam s).map q.outer.project) :=
  (PathColor.seam_preservesSlots s).cuts ((indexing s.Node).cuts q)

def split (p : Split x l r) :
    (CyclicModule.base c).obj x ⟶ (DoubledAlgebra.base X.paths).obj l ⊗
      (CyclicModule.base c).obj r := by
  cases x using AugmentedString.casesOn
  case tip => exact (p.openSize rfl).elim
  cases r using AugmentedString.casesOn
  case tip => exact (p.suffixSize rfl).elim
  exact X.split (cuts p)

theorem natural
    {x' r' : CenteredString true s.Node} {l' : CenteredString false s.Node}
    {p : Split x l r} {p' : Split x' l' r'} {i f g} (e : p.Fits p' i f g) :
    (CyclicModule.base c).map i ≫ split c p' =
      split c p ≫ ((DoubledAlgebra.base X.paths).map f ⊗ₘ (CyclicModule.base c).map g) := by
  obtain ⟨_, _, rfl⟩ := AugmentedString.path_of p.openSize
  obtain ⟨_, _, rfl⟩ := AugmentedString.path_of p'.openSize
  obtain ⟨_, _, rfl⟩ := AugmentedString.path_of p.suffixSize
  obtain ⟨_, _, rfl⟩ := AugmentedString.path_of p'.suffixSize
  exact X.natural (cuts p) (cuts p')
    (barMap (Palindrome.map p.openSize p'.openSize i)).active
    (algebra_active f)
    (barMap (Palindrome.map p.suffixSize p'.suffixSize g)).active
    (GapEmbedding.toEdges_nat _ _ _ _ e.inner) (GapEmbedding.toBar_nat _ _ _ _ _ _ e.outer)

end

def splitData : SplitData (DoubledAlgebra.base X.paths) (CyclicModule.base c) where
  split := split c
  nat e := natural c e

theorem start : (splitData c).Start (DoubledAlgebra.algebraData X.paths).unitData := by
  intro x v p
  obtain ⟨_, _, rfl⟩ := AugmentedString.path_of p.openSize
  exact X.cons (cuts p) (by rw [p.outer_start, GapEmbedding.toBar_refl])
    ((PathColor.seam_preservesSlots s).blank _ ((indexing s.Node).blank v))

theorem coassoc : (splitData c).Assoc (DoubledAlgebra.algebraData X.paths).splitData := by
  intro x ab a b d bd p q r i
  obtain ⟨_, _, rfl⟩ := AugmentedString.path_of p.openSize
  obtain ⟨_, _, rfl⟩ := AugmentedString.path_of p.suffixSize
  obtain ⟨_, _, rfl⟩ := AugmentedString.path_of r.suffixSize
  exact X.coassoc (algebra_cuts q) (cuts i) (cuts p) (cuts r)
    ((GapEmbedding.toEdges_project ..).trans (congrArg GapEmbedding.toEdges (p.assoc_inner q r i)))
    ((GapEmbedding.toEdges_project ..).trans ((congrArg GapEmbedding.toEdges (p.assoc_mid q r i)).trans
        (GapEmbedding.toBar_toEdges _ r.outerEnds _).symm))
    (by rw [GapEmbedding.toBar_toBar, p.assoc_outer q r i])

def moduleData : ModuleData (DoubledAlgebra.algebraData X.paths) (CyclicModule.base c) where
  splitData := splitData c
  start := CyclicModule.start c
  assoc := coassoc c

theorem segalWithCenterCofibrations (h : X.SegalCof) :
    (moduleData c).splitData.SegalWithCenterCofibrations := by
  constructor
  · intro x l r p
    obtain ⟨_, _, rfl⟩ := AugmentedString.path_of p.openSize
    obtain ⟨_, _, rfl⟩ := AugmentedString.path_of p.suffixSize
    exact h.segal (cuts p)
  · intro x hx
    obtain ⟨_, _, rfl⟩ := AugmentedString.path_of hx.2
    obtain ⟨g, hg⟩ := retract_e hx
    apply h.preservesSectionsCof (barMap (Palindrome.map (x := src hx) hx.2 hx.2
          (pushStep hx))).active (barMap g).underlying
    exact congrArg ActiveCat.Hom.underlying
      (((VertexString.cyclicBar s).map_comp _ _).symm.trans ((congrArg (VertexString.cyclicBar s).map hg).trans ((VertexString.cyclicBar s).map_id _)))

variable {c} {c' : Y.barDiagram ⟶ (const _).obj Z'}
  {j : s.Change t} {f : SplitDiagram.BoundaryMap j X Y} {u : Z ⟶ Z'}

/-- Change seam, preserving closing cocone. -/
def track (h : f.CompatibleLegs c c' u) :
    CyclicModule.base c ⟶ CenteredString.relabel true j.node ⋙ CyclicModule.base c' where
  app x := by
    cases x using AugmentedString.casesOn
    case path b x => exact f.barApp (AugmentedString.pathVertexString b x)
    case tip => exact u
  naturality x y i := by
    cases x using AugmentedString.casesOn <;> cases y using AugmentedString.casesOn
    case path.path => exact f.barApp_natural (Palindrome.map (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) i)
    case path.tip b x _ => exact h.all (AugmentedString.pathVertexString b x)
    case tip.path => exact (AugmentedString.impossible i).elim
    case tip.tip => exact (id_comp u).trans (comp_id u).symm

theorem preserves (h : f.CompatibleLegs c c' u) :
    (moduleData c).splitData.Preserves (moduleData c').splitData (DoubledAlgebra.move f.paths)
      (track h) := by
  intro x l r p
  obtain ⟨_, _, rfl⟩ := AugmentedString.path_of p.openSize
  obtain ⟨_, _, rfl⟩ := AugmentedString.path_of p.suffixSize
  exact f.appAt_split _ _ _ (cuts p) (cuts (p.relabel j.node))
    (j.toEdges_shift p.inner) (j.toBar_shift p.outer p.outerEnds (p.relabel j.node).outerEnds)

open Edge
variable (c) (a : PathColor.SingleEdge s.Node) (q : s.Node)

theorem map_contract : (CyclicModule.base c).map (contract true a) = X.mergeAt a :=
  congrArg X.barDiagram.map (contract_palindrome true a)

theorem map_insertCenter : (CyclicModule.base c).map (insertCenter true q) = X.insertUnit q :=
  congrArg X.barDiagram.map (insertCenter_palindrome true q)

theorem splitCenter :
    (moduleData c).splitData.split (centerObj_finish true q) = X.loopSplit q := by
  let p := centerObj_finish true q
  have e : p.inner = .refl _ := GapEmbedding.ext fun _ => rfl
  have f : p.outer = .empty _ q := GapEmbedding.ext fun i => Fin.elim0 i
  exact X.cuts_arg (c := cuts p) (c' := GapEmbedding.cuts_edges_end p.outerEnds)
    (congrArg GapEmbedding.toEdges e) (congrArg (fun g => GapEmbedding.toBar g p.outerEnds) f)

abbrev toInitial : edgeObj true a ⟶ vertexObj true a.src :=
  Path.plainHom (.toInitial a.vertexString)

end CyclicModule

open TotalRepOver (forgetRep)
open DGModule (restrict pull)

variable {M : CenteredString true V ⥤ DG.DGCat} {A : CenteredString false V ⥤ DG.DGCat}
  {F : AlgebraData A} {H : AlgebraLift F} {S : ModuleData F M}
  {M' : CenteredString true W ⥤ DG.DGCat} {A' : CenteredString false W ⥤ DG.DGCat}
  {F' : AlgebraData A'} {H' : AlgebraLift F'} {S' : ModuleData F' M'}

abbrev apex (M : CenteredString true V ⥤ DG.DGCat) := M.obj (tip Fin.elim0)

abbrev leg (M : CenteredString true V ⥤ DG.DGCat) (x) : M.obj x ⟶ apex M :=
  M.map (endHom x _)

theorem map_leg {x y} (i : x ⟶ y) : M.map i ≫ leg M y = leg M x := by
  unfold leg
  rw [← M.map_comp]
  exact congrArg M.map (Subsingleton.elim _ _)

theorem iso_leg {x} (h : (recursion true V).Base x) : IsIso (leg M x) := by
  obtain rfl := tip_eq h Fin.elim0
  unfold leg
  rw [Subsingleton.elim (endHom _ _) (𝟙 (tip (V := V) Fin.elim0)), M.map_id]
  infer_instance

structure CoconeLift (H : AlgebraLift F) (S : ModuleData F M) (E : DGModule (apex M)) where
  moduleLift : ModuleLift H S
  component (x) : HomOver (moduleLift.bicartesianLift.lift.rep x) E (leg M x)
  nat {x y} (i : x ⟶ y) :
    moduleLift.bicartesianLift.total.map i ≫ mkHomOver _ _ (leg M y) (component y) = mkHomOver _ _ _ (component x)
  iso {x} (h : (recursion true V).Base x) : IsIso (mkHomOver _ _ (leg M x) (component x))

namespace CoconeLift

theorem nonempty (H : AlgebraLift F) (S : ModuleData F M) (E : DGModule (apex M)) :
    Nonempty (CoconeLift H S E) := by
  obtain ⟨X, cart, co, ⟨anchor⟩⟩ :=
    DiagramLift.exists_bicartesian_lift M (uniqueRules true V) (ofRep E) (fun {x} _ => leg M x)
    iso_leg (fun _ _ => map_leg)
  let z : CenteredString true V := tip Fin.elim0
  have hz : (recursion true V).Base z := module_base.mpr rfl
  choose sew eq using fun x => exists_mkHomOver (X.rep x) E (leg M x)
    (X.map (endHom x _) ≫ anchor.app hz) (map_leg _)
  obtain ⟨⟨toss, ribbon, start⟩, h⟩ := ModuleLift.exists_lift H S ⟨X, cart, co⟩
  change toss = _ at h
  cases h
  refine ⟨⟨⟨_, ribbon, start⟩, sew, ?_, ?_⟩⟩
  · intro x y i
    change X.map i ≫ mkHomOver _ _ _ (sew y) = mkHomOver _ _ _ (sew x)
    rw [eq, eq, ← Category.assoc, ← X.map_comp, Subsingleton.elim (i ≫ _) (endHom x _)]
  · intro x hx
    change IsIso (mkHomOver _ _ _ (sew x))
    rw [eq, anchor.natural hx hz]
    infer_instance

def on (H : AlgebraLift F) (S : ModuleData F M) (E : DGModule (apex M)) : CoconeLift H S E :=
  (nonempty H S E).some

variable {E D : DGModule (apex M)} {E' D' : DGModule (apex M')}
  (N : CoconeLift H S E)

abbrev totalLeg (x) : N.moduleLift.bicartesianLift.total.obj x ⟶ ofRep E :=
  mkHomOver _ _ _ (N.component x)

theorem totalLeg_nat {x y} (i : x ⟶ y) :
    N.moduleLift.bicartesianLift.total.map i ≫ N.totalLeg y = N.totalLeg x :=
  N.nat i

def anchor : N.moduleLift.bicartesianLift.lift.Anchor (recursion true V) (ofRep E)
    (fun {x} _ => leg M x) where
  repr _ := N.component _
  iso_repr := N.iso
  natural_repr _ _ i := N.nat i

theorem cartesian_totalLeg (v : V) : Cartesian forgetRep (N.totalLeg (Edge.vertexObj true v)) := by
  have h : CanPull (Edge.vertexObj true v) := ⟨rfl, fun _ => rfl⟩
  have : IsIso (N.totalLeg (tail h)) := N.iso (module_base.mpr rfl)
  rw [← N.totalLeg_nat (pullStep h)]
  exact (N.moduleLift.bicartesianLift.cartesian_c h).comp (Cartesian.ofIso _)

theorem component_iso (v : V) : IsIso (N.component (Edge.vertexObj true v)) :=
  (TotalRepOver.cartesian_iff _).mp (N.cartesian_totalLeg v)

variable {j : V → W} (N' : CoconeLift H' S' E')

abbrev Change (n : M ⟶ relabel true j ⋙ M') := N.moduleLift.Change N'.moduleLift n

variable {N N'} {n : M ⟶ relabel true j ⋙ M'}

/-- Base change carries legs to legs. -/
def RespectsCocone (n : M ⟶ relabel true j ⋙ M') (u : apex M ⟶ apex M') : Prop :=
  ∀ x, n.app x ≫ leg M' ((relabel true j).obj x) = leg M x ≫ u

/-- Transformation sends links to links. -/
def CommutesOver (g : N.Change N' n) (t : ofRep E ⟶ ofRep E') : Prop :=
  ∀ x, g.app x ≫ N'.totalLeg ((relabel true j).obj x) = N.totalLeg x ≫ t

theorem CommutesOver.unique {t : ofRep E ⟶ ofRep E'} {g g' : N.Change N' n}
    (p : CommutesOver g t) (q : CommutesOver g' t) : g = g' :=
  DiagramLift.RespectsAnchor.unique (a := N.anchor) (b := N'.anchor.reindex (relabel true j)
      (relabel_base j))
    (t := t) N.moduleLift.bicartesianLift.cocartesian (N'.moduleLift.bicartesianLift.across
        j).cartesian
    (fun _ => p _) (fun _ => q _)

variable (N N')

theorem exists_change (t : ofRep E ⟶ ofRep E') (h : RespectsCocone n t.base) :
    ∃ g : N.Change N' n, CommutesOver g t := by
  obtain ⟨g, p⟩ := DiagramLift.exists_respectsAnchor N.anchor
    (N'.anchor.reindex (relabel true j) (relabel_base j)) (rules true V)
    N.moduleLift.bicartesianLift.cocartesian (N'.moduleLift.bicartesianLift.across j).cartesian t n (fun _ => h _)
  refine ⟨g, ?_⟩
  intro x
  let z : CenteredString true V := tip Fin.elim0
  let i : x ⟶ z := endHom _ _
  have hz : g.app z ≫ N'.totalLeg ((relabel true j).obj z) = N.totalLeg z ≫ t :=
    p (module_base.mpr rfl)
  erw [← N'.totalLeg_nat ((relabel true j).map i), ← Category.assoc, ← g.naturality i,
    Category.assoc, hz, ← Category.assoc, N.totalLeg_nat]

def inducedChange (t : ofRep E ⟶ ofRep E') (h : RespectsCocone n t.base) : N.Change N' n :=
  (N.exists_change N' t h).choose

theorem commutesOver (t : ofRep E ⟶ ofRep E') (h : RespectsCocone n t.base) :
    CommutesOver (N.inducedChange N' t h) t :=
  (N.exists_change N' t h).choose_spec

section

variable {U : Type} {M'' : CenteredString true U ⥤ DG.DGCat}
  {A'' : CenteredString false U ⥤ DG.DGCat}
  {F'' : AlgebraData A''} {S'' : ModuleData F'' M''} {H'' : AlgebraLift F''}
  {E'' : DGModule (apex M'')} {N'' : CoconeLift H'' S'' E''}
  {j' : W → U} {n' : M' ⟶ relabel true j' ⋙ M''}

/-- Composition of changes across colors. -/
abbrev joint {N : CoconeLift H S E} {N' : CoconeLift H' S' E'}
    (g : N.Change N' n) (g' : N'.Change N'' n') :
    N.Change N'' (j := j' ∘ j) (n ≫ whiskerLeft (relabel true j) n') :=
  g.comp (g'.reindex (relabel true j))

variable {N N'}

theorem CommutesOver.joint {t : ofRep E ⟶ ofRep E'} {t' : ofRep E' ⟶ ofRep E''}
    {g : N.Change N' n} {g' : N'.Change N'' n'}
    (p : CommutesOver g t) (q : CommutesOver g' t') :
    CommutesOver (joint g g') (t ≫ t') := by
  intro x
  let y := (relabel true j).obj x
  change (g.app x ≫ g'.app y) ≫ N''.totalLeg ((relabel true j').obj y) = _
  erw [Category.assoc, q y, ← Category.assoc, p x, Category.assoc]

end

theorem respectsCocone_id (M : CenteredString true V ⥤ DG.DGCat) :
    RespectsCocone (j := id) (𝟙 M) (𝟙 _) :=
  fun x => (id_comp (leg M x)).trans (comp_id _).symm

section

variable (H S)

/-- Vertical action on solutions. -/
def vertical (f : D ⟶ E) : (on H S D).Change (on H S E) (j := id) (𝟙 M) :=
  inducedChange _ _ (mkHomOver _ _ (𝟙 _) f) (respectsCocone_id M)

theorem vertical_commutesOver (f : D ⟶ E) :
    CommutesOver (vertical H S f) (mkHomOver _ _ (𝟙 _) f) :=
  commutesOver _ _ _ (respectsCocone_id _)

theorem vertical_id :
    vertical H S (𝟙 E) = DiagramLift.Change.id (on H S E).moduleLift.bicartesianLift.lift :=
  (vertical_commutesOver H S (𝟙 E)).unique (fun x => (id_comp _).trans
    (comp_id ((on H S E).totalLeg x)).symm)

theorem vertical_comp {D₀ : DGModule (apex M)} (f : D₀ ⟶ D) (g : D ⟶ E) :
    vertical H S (f ≫ g) = joint (vertical H S f) (vertical H S g) :=
  (vertical_commutesOver H S _).unique ((vertical_commutesOver H S f).joint
      (vertical_commutesOver H S g))

def raw : DGModule (apex M) ⥤ ModuleRep H.algebraRep S.moduleDiagram where
  obj E := (on H S E).moduleLift.moduleRep
  map f := ModuleLift.vertical (vertical H S f)
  map_id E := by rw [vertical_id]; rfl
  map_comp f g := by rw [vertical_comp]; rfl

def atVertex (v : V) :
    raw H S ⋙ ModuleRep.ev _ _ (.one v) ≅ pull (leg M (Edge.vertexObj true v)) :=
  NatIso.ofComponents
    (fun E => @asIso _ _ _ _ _ ((on H S E).component_iso v))
    (fun {D E} f =>
      mkHomOver_injective ((on H S D).moduleLift.bicartesianLift.lift.rep (Edge.vertexObj true v)) E
        (leg M (Edge.vertexObj true v)) (vertical_commutesOver H S f (Edge.vertexObj true v)))

def cocone : ModuleCocone H.algebraRep S.moduleDiagram (apex M) where
  leg v := leg M (Edge.vertexObj true v)
  raw := raw H S
  evalIso := atVertex H S

end

variable {u : apex M ⟶ apex M'} (H S H' S')

abbrev pullLeg (u : apex M ⟶ apex M') (E' : DGModule (apex M')) :
    ofRep (restrict u E') ⟶ ofRep E' :=
  mkHomOver _ _ u (𝟙 _)

def horizontal (h : RespectsCocone n u) (E' : DGModule (apex M')) :
    (on H S (restrict u E')).Change (on H' S' E') n :=
  inducedChange _ _ (pullLeg u E') h

theorem horizontal_commutesOver (h : RespectsCocone n u) (E' : DGModule (apex M')) :
    CommutesOver (horizontal H S H' S' h E') (pullLeg u E') :=
  commutesOver _ _ _ h

theorem horizontal_nat (h : RespectsCocone n u) (i : D' ⟶ E') :
    joint (vertical H S ((pull u).map i)) (horizontal H S H' S' h E') =
    joint (horizontal H S H' S' h D') (vertical H' S' i) :=
  ((vertical_commutesOver H S _).joint (horizontal_commutesOver H S H' S' h E')).unique
    ((horizontal_commutesOver H S H' S' h D').joint (vertical_commutesOver H' S' i))

theorem swap {P Q : DG.DGCat} {a b : P ⟶ Q} {G : DGModule P} {J : DGModule Q}
    {i : HomOver G J a} {k : HomOver G J b}
    (e : b = a) (h : mkHomOver G J a i = mkHomOver G J b k) :
    i = k ≫ DGModule.restrictCast e J := by
  subst e
  rw [DGModule.restrictCast_rfl, comp_id]
  exact mkHomOver_injective _ _ _ h

theorem horizontal_component (h : RespectsCocone n u) (E' : DGModule (apex M')) (x) :
    (horizontal H S H' S' h E').repr x ≫ (pull (n.app x)).map
      ((on H' S' E').component ((relabel true j).obj x)) =
    (on H S (restrict u E')).component x ≫ DGModule.restrictCast (h x).symm E' :=
  CoconeLift.swap (h x).symm (horizontal_commutesOver H S H' S' h E' x)

variable {a : A ⟶ relabel false j ⋙ A'}

def change (d : F.Preserves F' a) (r : S.splitData.Preserves S'.splitData a n)
    (h : RespectsCocone n u) :
    ModuleCocone.Change (H.map H' d) (ModuleData.map d r) u (cocone H S) (cocone H' S') where
  leg v := ⟨(h (Edge.vertexObj true v)).symm⟩
  app E' := ModuleLift.map d r (horizontal H S H' S' h E')
  natural i := congrArg (ModuleLift.map d r) (horizontal_nat H S H' S' h i)
  atVertex v E' := horizontal_component H S H' S' h E' (Edge.vertexObj true v)

end CoconeLift

namespace CyclicModule

variable (c : X.barDiagram ⟶ (const _).obj Z)

abbrev coconeLift (E : DGModule Z) :
    CoconeLift (DoubledAlgebra.algebraLift X.paths) (moduleData c) E :=
  CoconeLift.on ..

def cocone : ModuleCocone (DoubledAlgebra.algebraRep X.paths) X.moduleDiagram Z :=
  CoconeLift.cocone (DoubledAlgebra.algebraLift X.paths) (moduleData c)

variable {c} {c' : Y.barDiagram ⟶ (const _).obj Z'}
  {j : s.Change t} {f : SplitDiagram.BoundaryMap j X Y} {u : Z ⟶ Z'}

theorem respectsCocone (h : f.CompatibleLegs c c' u) : CoconeLift.RespectsCocone (track h) u := by
  intro x
  cases x using AugmentedString.casesOn
  case path b y => exact (h.all (AugmentedString.pathVertexString b y)).symm
  case tip => exact (comp_id u).trans (id_comp u).symm

def change (h : f.CompatibleLegs c c' u) :
    ModuleCocone.Change (DoubledAlgebra.map f.paths) f.moduleDiagram u (cocone c) (cocone c') :=
  CoconeLift.change (DoubledAlgebra.algebraLift X.paths) (moduleData c)
    (DoubledAlgebra.algebraLift Y.paths) (moduleData c')
    (DoubledAlgebra.preserves f.paths) (preserves h) (respectsCocone h)

end CyclicModule

end

end OAI.CategoryTheory.DG.CenteredDiagram
