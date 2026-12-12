import OAI.CategoryTheory.DG.CenteredDiagram
import OAI.CategoryTheory.DG.RepresentationLifts

/-!
Unit and splitting maps on centered strings lift to algebra and module representations compatibly
with change of diagram.
-/

namespace OAI.CategoryTheory.DG.CenteredDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Functor
open RepLift RepLift.CenteredString

open TotalRepOver (forgetRep)

variable {m : Bool} {V W U : Type}
  {A : CenteredString false V ⥤ DG.DGCat} {M : CenteredString m V ⥤ DG.DGCat}
  {A' : CenteredString false W ⥤ DG.DGCat} {M' : CenteredString m W ⥤ DG.DGCat}
  {A'' : CenteredString false U ⥤ DG.DGCat}
  {F : AlgebraData A} {F' : AlgebraData A'} {S : ModuleData F M} {S' : ModuleData F' M'}

/-- Lift over a recursion. -/
structure BicartesianLift (M : CenteredString m V ⥤ DG.DGCat) where
  lift : DiagramLift M
  cartesian : lift.PullCartesian (recursion m V)
  cocartesian : lift.PushCocartesian (recursion m V)

abbrev BicartesianLift.total (T : BicartesianLift M) := T.lift.total

lemma BicartesianLift.cartesian_c (T : BicartesianLift M) {x : CenteredString m V} (h : CanPull x) :
    Cartesian forgetRep (T.total.map (pullStep h)) := T.cartesian h

lemma BicartesianLift.cocartesian_e (T : BicartesianLift M) {x : CenteredString m V}
    (h : CanPush x) :
    Cocartesian forgetRep (T.total.map (pushStep h)) := T.cocartesian h

lemma BicartesianLift.whisk_cartesian (T : BicartesianLift M) {x : CenteredString m V}
    (h : CanPull x) (N : TotalRep) :
    Cartesian forgetRep (T.total.map (pullStep h) ▷ N) := by
  simpa using TotalRepOver.cartesian_tensor (T.cartesian_c h) (Cartesian.ofIso (𝟙 N))

abbrev BicartesianLift.across (T : BicartesianLift M') (j : V → W) :
    BicartesianLift (relabel m j ⋙ M') where
  lift := T.lift.reindex (relabel m j)
  cartesian := fun {x} h => T.cartesian (x := (relabel m j).obj x) h
  cocartesian := fun {x} h => T.cocartesian (x := (relabel m j).obj x) h

/-- Lift of a pole. -/
structure UnitLift (P : UnitData A) (L : BicartesianLift A) where
  unit (v) : HomOver (L.lift.rep (start v)) DGModule.scalar (P.unit v)
  iso (v) : IsIso (TotalRep.unitArrow (P.unit v) (unit v))

def UnitLift.total {P : UnitData A} {L : BicartesianLift A} (p : UnitLift P L) :
    UnitData L.total where
  unit v := TotalRep.unitArrow (P.unit v) (p.unit v)
  iso_unit := p.iso

/-- Lift of a ribbon. -/
structure SplitLift (R : SplitData A M) (L : BicartesianLift A) (T : BicartesianLift M) where
  split {x l r} (p : Split x l r) :
    HomOver (T.lift.rep x) ((L.lift.rep l).externalTensor (T.lift.rep r)) (R.split p)
  nat {x l r x' l' r'} {p : Split x l r} {p' : Split x' l' r'} {i f g}
    (e : p.Fits p' i f g) :
      T.total.map i ≫ TotalRep.tensorArrow (R.split p') (split p') =
      TotalRep.tensorArrow (R.split p) (split p) ≫ (L.total.map f ⊗ₘ T.total.map g)

def SplitLift.total {R : SplitData A M} {L : BicartesianLift A} {T : BicartesianLift M}
    (r : SplitLift R L T) : SplitData L.total T.total where
  split p := TotalRep.tensorArrow (R.split p) (r.split p)
  nat := r.nat

/-- Lift of a `AlgebraData`. -/
structure AlgebraLift (F : AlgebraData A) where
  bicartesianLift : BicartesianLift A
  unitData : UnitLift F.unitData bicartesianLift
  splitData : SplitLift F.splitData bicartesianLift bicartesianLift
  start : splitData.total.Start unitData.total

/-- Lift of a `ModuleData`. -/
structure ModuleLift (H : AlgebraLift F) (S : ModuleData F M) where
  bicartesianLift : BicartesianLift M
  splitData : SplitLift S.splitData H.bicartesianLift bicartesianLift
  start : splitData.total.Start H.unitData.total

def AlgebraLift.total (H : AlgebraLift F) : AlgebraData H.bicartesianLift.total where
  unitData := H.unitData.total
  splitData := H.splitData.total
  start := H.start
  finish := SplitData.finish_lift forgetRep _ H.start H.bicartesianLift.cocartesian H.bicartesianLift.whisk_cartesian
    (fun {_ _} p => F.finish p)
  assoc := SplitData.assoc_lift forgetRep _ _ H.start H.start H.bicartesianLift.cocartesian H.bicartesianLift.whisk_cartesian
    (fun {_ _ _ _ _ _} p q r s => F.assoc p q r s)

def AlgebraLift.algebraRep (H : AlgebraLift F) : AlgebraRep F.algebraDiagram :=
  H.total.algebraDiagram.algebraRep

def ModuleLift.total {H : AlgebraLift F} (N : ModuleLift H S) :
    ModuleData H.total N.bicartesianLift.total where
  splitData := N.splitData.total
  start := N.start
  assoc := SplitData.assoc_lift forgetRep _ _ N.start H.start N.bicartesianLift.cocartesian H.bicartesianLift.whisk_cartesian
    (fun {_ _ _ _ _ _} p q r s => S.assoc p q r s)

def ModuleLift.moduleRep {H : AlgebraLift F} (N : ModuleLift H S) :
    ModuleRep H.algebraRep S.moduleDiagram :=
  N.total.moduleDiagram.moduleRep

theorem UnitLift.exists_lift (P : UnitData A) :
    ∃ L : BicartesianLift A, Nonempty (UnitLift P L) := by
  have nat :
      ∀ {x y} (hx : (recursion false V).Base x) (hy : (recursion false V).Base y) (f : x ⟶ y),
      A.map f ≫ SplitExtension.baseUnit P hy = SplitExtension.baseUnit P hx := by
    intro x y hx hy f
    obtain ⟨e, rfl⟩ := base_discrete hx hy f
    cases e
    simp
  obtain ⟨X, h, k, ⟨a⟩⟩ :=
    DiagramLift.exists_bicartesian_lift A (uniqueRules false V) (𝟙_ TotalRep)
      (SplitExtension.baseUnit P)
    (fun _ => inferInstance) nat
  choose u hu using fun v => exists_mkHomOver (X.rep (start v)) DGModule.scalar (P.unit v)
    (a.app (CenteredString.start_base v)) (SplitExtension.baseUnit_start P v)
  refine ⟨⟨X, h, k⟩, ⟨⟨u, ?_⟩⟩⟩
  intro v
  change IsIso (mkHomOver (X.rep _) DGModule.scalar (P.unit v) (u v))
  rw [hu]
  infer_instance

theorem SplitLift.exists_lift {P : UnitData A} {L : BicartesianLift A}
    (R : SplitData A M) (s : R.Start P) (p : UnitLift P L) (T : BicartesianLift M) :
    ∃ r : SplitLift R L T, r.total.Start p.total := by
  have beginning {x v} (q : Split x (start v) x) :
      forgetRep.map (SplitExtension.insertUnit p.total v (T.total.obj x)) = R.split q := by
    apply (cancel_mono (P.unit v ▷ M.obj x)).mp
    exact (congrArg forgetRep.map (SplitExtension.insertUnit_start p.total v (T.total.obj x))).trans
      (s q).symm
  obtain ⟨r, over, st⟩ := SplitExtension.lift forgetRep p.total (M := T.total)
    R.split (fun {_ _ _ _ _ _ _ _ _ _ _} e => R.nat e)
    (fun {_ _} => beginning) T.cocartesian L.whisk_cartesian
  choose a ha using fun {x l t} (q : Split x l t) =>
    exists_mkHomOver (T.lift.rep x) ((L.lift.rep l).externalTensor (T.lift.rep t)) (R.split q)
      (r.split q) (over q)
  have eq {x l t} (q : Split x l t) :
      TotalRep.tensorArrow (R.split q) (a q) = r.split q := ha q
  refine ⟨⟨a, ?_⟩, ?_⟩
  · intros; rw [eq, eq]
    exact r.nat (by assumption)
  · intro x v q
    change TotalRep.tensorArrow (R.split q) (a q) ≫ _ = _
    rw [eq]
    exact st q

theorem AlgebraLift.nonempty (F : AlgebraData A) : Nonempty (AlgebraLift F) := by
  obtain ⟨L, ⟨p⟩⟩ := UnitLift.exists_lift F.unitData
  obtain ⟨r, h⟩ := SplitLift.exists_lift F.splitData F.start p L
  exact ⟨⟨L, p, r, h⟩⟩

def AlgebraLift.defaultOn (F : AlgebraData A) : AlgebraLift F := (AlgebraLift.nonempty F).some

theorem ModuleLift.exists_lift (H : AlgebraLift F) (S : ModuleData F M) (T : BicartesianLift M) :
    ∃ N : ModuleLift H S, N.bicartesianLift = T := by
  obtain ⟨r, h⟩ := SplitLift.exists_lift S.splitData S.start H.unitData T
  exact ⟨⟨T, r, h⟩, rfl⟩

variable {j : V → W} {d : A ⟶ relabel false j ⋙ A'}
  {morph : M ⟶ relabel m j ⋙ M'}

namespace AlgebraLift

abbrev Change (H : AlgebraLift F) (H' : AlgebraLift F') (d : A ⟶ relabel false j ⋙ A') :=
  H.bicartesianLift.lift.Change (H'.bicartesianLift.across j).lift d

theorem exists_change (H : AlgebraLift F) (H' : AlgebraLift F') (k : F.Preserves F' d) :
    ∃ f : H.Change H' d, H.total.unitData.Preserves H'.total.unitData f.total := by
  let b {x} (h : (recursion false V).Base x) :
      H.bicartesianLift.lift.obj x ⟶ (H'.bicartesianLift.across j).lift.obj x :=
    SplitExtension.baseUnit H.total.unitData h ≫
      inv (SplitExtension.baseUnit (A := H'.bicartesianLift.total) (x := (relabel false j).obj x) H'.total.unitData (relabel_base j h))
  have bu (v : V) :
      b (start_base v) ≫ H'.total.unitData.unit (j v) = H.total.unitData.unit v := by
    unfold b
    erw [SplitExtension.baseUnit_start H.total.unitData v,
      ← SplitExtension.baseUnit_start H'.total.unitData (j v),
      Category.assoc, IsIso.inv_hom_id, comp_id]
  have over {x} (h : (recursion false V).Base x) :
      (b h).base = d.app x := by
    obtain ⟨v, rfl⟩ := start_eq h
    apply (cancel_mono (F'.unitData.unit (j v))).mp
    exact (congrArg forgetRep.map (bu v)).trans (k.unit v).symm

  have nat {x y} (hx : (recursion false V).Base x) (hy : (recursion false V).Base y) (i : x ⟶ y) :
      H.bicartesianLift.lift.map i ≫ b hy = b hx ≫ (H'.bicartesianLift.across j).lift.map i := by
    obtain ⟨e, rfl⟩ := base_discrete hx hy i
    cases e
    rw [eqToHom_refl, DiagramLift.map_id, DiagramLift.map_id, id_comp, comp_id]
  obtain ⟨f, h⟩ := DiagramLift.exists_change (rules false V) H.bicartesianLift.cocartesian
    (H'.bicartesianLift.across j).cartesian d b over nat
  refine ⟨f, fun v => ?_⟩
  change f.app _ ≫ _ = _
  rw [h (start_base v)]
  exact bu v

variable (H : AlgebraLift F) (H' : AlgebraLift F')

/-- Canonical comparison, on the full diagram. -/
def send (k : F.Preserves F' d) : H.Change H' d :=
  (H.exists_change H' k).choose

theorem preserves (k : F.Preserves F' d) :
    H.total.Preserves H'.total (H.send H' k).total :=
  let kp := (H.exists_change H' k).choose_spec
  ⟨kp, SplitData.preserves_lift forgetRep H.start H'.start kp H.bicartesianLift.cocartesian
      H'.bicartesianLift.whisk_cartesian
    (fun {_ _ _} p => k.split p)⟩

theorem send_unique (k : F.Preserves F' d) (f : H.Change H' d)
    (hp : H.total.unitData.Preserves H'.total.unitData f.total) :
    H.send H' k = f := by
  apply DiagramLift.Change.base_ext H.bicartesianLift.cocartesian
    (H'.bicartesianLift.across j).cartesian
  intro x h
  obtain ⟨v, rfl⟩ := start_eq h
  exact (cancel_mono (H'.total.unitData.unit (j v))).mp
    (((H.preserves H' k).unit v).trans (hp v).symm)

theorem send_id (k : F.Preserves F (j := id) (𝟙 A)) :
    H.send H k = DiagramLift.Change.id H.bicartesianLift.lift :=
  H.send_unique H _ _ (fun _ => id_comp _)

variable {j' : W → U} {d' : A' ⟶ relabel false j' ⋙ A''}
  {F'' : AlgebraData A''} (H'' : AlgebraLift F'')

theorem send_comp (k : F.Preserves F' d) (k' : F'.Preserves F'' d')
    (kk : F.Preserves F'' (j := j' ∘ j) (d ≫ whiskerLeft _ d')) :
    H.send H'' kk = (H.send H' k).comp ((H'.send H'' k').reindex _) := by
  refine H.send_unique H'' kk _ ?_
  intro v
  change ((H.send H' k).total.app (CenteredString.start v) ≫
    (H'.send H'' k').total.app (CenteredString.start (j v))) ≫ H''.total.unitData.unit (j' (j v)) = _
  erw [Category.assoc, (H'.preserves H'' k').unit, (H.preserves H' k).unit]

def map (k : F.Preserves F' d) :
    AlgebraRep.Map k.algebraDiagram H.algebraRep H'.algebraRep :=
  (H.preserves H' k).algebraDiagram.algebraRep

theorem map_app (k : F.Preserves F' d) (x) :
    (H.map H' k).app x = (H.send H' k).repr (plain false x) := rfl

theorem map_id (k : F.Preserves F (j := id) (𝟙 A)) :
    H.map H k = H.algebraRep.refl := by
  apply AlgebraRep.Map.ext
  funext x
  rw [map_app, H.send_id]
  rfl

theorem map_comp (k : F.Preserves F' d) (k' : F'.Preserves F'' d')
    (kk : F.Preserves F'' (j := j' ∘ j) (d ≫ whiskerLeft _ d')) :
    H.map H'' kk = (H.map H' k).comp (H'.map H'' k') := by
  apply AlgebraRep.Map.ext
  funext x
  rw [map_app, H.send_comp H' H'' k k']
  rfl

end AlgebraLift

variable {H : AlgebraLift F} {H' : AlgebraLift F'}

namespace ModuleLift

abbrev Change (N : ModuleLift H S) (N' : ModuleLift H' S') (morph : M ⟶ relabel m j ⋙ M') :=
  N.bicartesianLift.lift.Change (N'.bicartesianLift.across j).lift morph

variable {N : ModuleLift H S} {N' : ModuleLift H' S'}

theorem preserves (k : S.splitData.Preserves S'.splitData d morph) (f : H.Change H' d)
    (hp : H.total.unitData.Preserves H'.total.unitData f.total)
    (g : N.Change N' morph) :
    N.total.splitData.Preserves N'.total.splitData f.total g.total :=
  SplitData.preserves_lift forgetRep N.start N'.start hp N.bicartesianLift.cocartesian
    H'.bicartesianLift.whisk_cartesian
    (fun {_ _ _} p => k p)

/-- Map across many changes. -/
def map (h : F.Preserves F' d) (k : S.splitData.Preserves S'.splitData d morph)
    (g : N.Change N' morph) :
    ModuleRep.Map (H.map H' h) (ModuleData.map h k) N.moduleRep N'.moduleRep :=
  (ModuleData.map (H.preserves H' h) (preserves k (H.send H' h) (H.preserves H' h).unit
        g)).moduleRep

def vertical {N' : ModuleLift H S} (g : N.Change N' (j := id) (𝟙 M)) :
    N.moduleRep ⟶ N'.moduleRep := by
  let d : A ⟶ relabel false id ⋙ A := 𝟙 A
  have k : S.splitData.Preserves S.splitData d (𝟙 M) := by
    intro x l r p
    change 𝟙 _ ≫ S.splitData.split p = _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simp
  let f : H.Change H d := .id _
  have h : H.total.Preserves H.total (j := id) f.total := by
    refine ⟨fun _ => id_comp _, ?_⟩
    intro x l r p
    change 𝟙 _ ≫ H.total.splitData.split p = _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simp
  exact (ModuleData.map h (preserves k f h.unit g)).moduleRep

end ModuleLift

namespace AlgebraData

variable {B : CenteredString false V ⥤ TotalRep}

def forgetRep (G : AlgebraData B) : AlgebraData (B ⋙ TotalRepOver.forgetRep) where
  unitData := {
    unit v := (G.unitData.unit v).base
    iso_unit v := inferInstanceAs (IsIso (TotalRepOver.forgetRep.map (G.unitData.unit v)))
  }
  splitData := {
    split p := (G.splitData.split p).base
    nat e := congrArg TotalRepOver.forgetRep.map (G.splitData.nat e)
  }
  start := fun {_ _} p => congrArg TotalRepOver.forgetRep.map (G.start p)
  finish := fun {_ _} p => congrArg TotalRepOver.forgetRep.map (G.finish p)
  assoc := fun {_ _ _ _ _ _} p q r s => congrArg TotalRepOver.forgetRep.map (G.assoc p q r s)

variable (G : AlgebraData B)
  (ct : (recursion false V).PullCartesian TotalRepOver.forgetRep B)
  (co : (recursion false V).PushCocartesian TotalRepOver.forgetRep B)

def algebraLift : AlgebraLift G.forgetRep where
  bicartesianLift := {
    lift := {
      rep x := (B.obj x).rep
      move f := (B.map f).hom
      move_id x := B.map_id x
      move_comp f g := B.map_comp f g
    }
    cartesian := ct
    cocartesian := co
  }
  unitData := {
    unit v := (G.unitData.unit v).hom
    iso v := G.unitData.iso_unit v
  }
  splitData := {
    split p := TotalRep.tensorHom (G.splitData.split p)
    nat e := G.splitData.nat e
  }
  start := G.start

end AlgebraData

theorem AlgebraData.preserves_id (F : AlgebraData A) : F.Preserves F (j := id) (𝟙 A) := by
  refine ⟨fun _ => id_comp _, ?_⟩
  intro x l r p
  change 𝟙 _ ≫ F.splitData.split p = _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
  simp

namespace AlgebraLift

variable (H : AlgebraLift F) (H' : AlgebraLift F') (G : AlgebraLift F) (G' : AlgebraLift F')

/-- Canonical comparison between solutions. -/
def bridge : H.algebraRep ⟶ G.algebraRep :=
  H.map G F.preserves_id

theorem bridge_comp_bridge : H.bridge G ≫ G.bridge H = 𝟙 _ :=
  (H.map_comp G H F.preserves_id F.preserves_id F.preserves_id).symm.trans (H.map_id F.preserves_id)

instance : IsIso (H.bridge G) := ⟨G.bridge H, H.bridge_comp_bridge G, G.bridge_comp_bridge H⟩

theorem bridge_natural (k : F.Preserves F' d) :
    (H.map H' k).comp (H'.bridge G') =
      (H.bridge G).comp (G.map G' k) :=
  (H.map_comp H' G' k F'.preserves_id k).symm.trans
    (H.map_comp G G' F.preserves_id k k)

end AlgebraLift

namespace DoubledAlgebra

abbrev AlgebraLift (X : PathColor.Diagram V) := CenteredDiagram.AlgebraLift (algebraData X)

def algebraLift (X : PathColor.Diagram V) : DoubledAlgebra.AlgebraLift X :=
  .defaultOn _

def algebraRep (X : PathColor.Diagram V) : AlgebraRep ((PathColor.double V).realize X) :=
  (algebraLift X).algebraRep

variable {X : PathColor.Diagram V} {Y : PathColor.Diagram W} {Z : PathColor.Diagram U} {k : W → U}

def map (u : PathColor.DiagramMap j X Y) :
    AlgebraRep.Map u.doubled (algebraRep X) (algebraRep Y) :=
  (algebraLift X).map (algebraLift Y) (preserves u)

theorem map_refl (X : PathColor.Diagram V) : map (.refl X) = (algebraRep X).refl :=
  (algebraLift X).map_id (preserves (.refl X))

theorem map_comp (u : PathColor.DiagramMap j X Y) (v : PathColor.DiagramMap k Y Z) :
    map (u.comp v) = (map u).comp (map v) :=
  (algebraLift X).map_comp (algebraLift Y) (algebraLift Z) (preserves u) (preserves v)
    (preserves (u.comp v))

end DoubledAlgebra

end

end OAI.CategoryTheory.DG.CenteredDiagram
