import OAI.CategoryTheory.DG.ActionOnCohomology
import OAI.CategoryTheory.DG.CocartesianModules
import OAI.CategoryTheory.DG.DGModule.Generators

/-!
Pointwise Morita equivalences transport zigzags of algebra representations compatibly with their
action on cohomology.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Function

universe v v' u u'

section

open VertexString MonoidalCategory RepLift TotalRepOver DGModule

namespace AlgebraRep

variable {V W : Type} {j : V → W}
  {A B : AlgebraDiagram V DG.DGCat} {D : AlgebraDiagram W DG.DGCat}
  {a : AlgebraDiagram.Hom A B} {b : AlgebraDiagram.Map j B D}
  {K K' : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}

def Map.Cocartesian (c : Map a K L) :=
  ∀ x, RepLift.Cocartesian forgetRep (c.total.app x)

structure PushforwardData (a : AlgebraDiagram.Hom A B) (K : AlgebraRep A) where
  value (x) : DGModule (B.obj x)
  app (x) : K.obj x ⟶ restrict (a.app x) (value x)
  cocartesian_app (x) : Cocartesian forgetRep (x := K.total.obj x) (y := ⟨_, value x⟩) ⟨a.app x, app x⟩

namespace PushforwardData

variable (S : PushforwardData a K)

def obj (x : VertexString V) : TotalRep := ⟨_, S.value x⟩

def slot (x) : K.total.obj x ⟶ S.obj x := ⟨a.app x, S.app x⟩

theorem cocartesian (x) : Cocartesian forgetRep (S.slot x) := S.cocartesian_app x

theorem findMap {x y} (f : VertexString.ActiveMap false x y) :
    TotalRep.HasLift (B.map f) (fun t => MapSquare (S.slot x) (S.slot y) (K.total.map f) t) :=
  TotalRep.hasLift_cocartesian _ _ _ (a.onMap f) (S.cocartesian x)

theorem findSplit {x l r} (p : CutAt x l r) :
    TotalRep.HasLift (B.split p) (fun t => MapSquare (S.slot x)
      (S.slot l ⊗ₘ S.slot r) (K.total.split p) t) :=
  TotalRep.hasLift_cocartesian _ _ _ (a.onSplit p) (S.cocartesian x)

theorem findUnit (v) :
    TotalRep.HasLift (B.unit v) (fun t => MapSquare (S.slot (VertexString.one v)) (𝟙 _)
        (K.total.unit v) t) :=
  TotalRep.hasLift_cocartesian _ _ _ (a.onUnit v) (S.cocartesian _)

def extend : AlgebraRep B where
  obj := S.value
  map f := (S.findMap f).out
  split p := (S.findSplit p).split
  unit v := (S.findUnit v).unit
  law := {
    map_id x :=
      (S.findMap (.id x)).spec.cocartesian (.id _) (S.cocartesian _)
        (K.total.law.map_id _) (B.law.map_id _)
    map_comp f g :=
      (S.findMap (f.comp g)).spec.cocartesian
        ((S.findMap f).spec.comp (S.findMap g).spec) (S.cocartesian _)
        (K.total.law.map_comp f g) (B.law.map_comp f g)
    nat {_ _ _ _ _ _ p q f g h} e :=
      ((S.findMap f).spec.comp (S.findSplit q).split_spec).cocartesian
        ((S.findSplit p).split_spec.comp ((S.findMap g).spec.tensor (S.findMap h).spec))
        (S.cocartesian _) (K.total.law.nat e) (B.law.nat e)
    coassoc p q r s :=
      ((S.findSplit p).split_spec.comp
        (((S.findSplit q).split_spec.right _).comp (.associator ..))).cocartesian
        ((S.findSplit r).split_spec.comp ((S.findSplit s).split_spec.left _))
        (S.cocartesian _) (K.total.law.coassoc p q r s) (B.law.coassoc p q r s)

    start x :=
      ((S.findSplit (.start x)).split_spec.comp ((S.findUnit _).unit_spec.right _)).cocartesian
        (.unitLeft _) (S.cocartesian _) (K.total.law.start x) (B.law.start x)
    finish x :=
      ((S.findSplit (.finish x)).split_spec.comp ((S.findUnit _).unit_spec.left _)).cocartesian
        (.unitRight _) (S.cocartesian _) (K.total.law.finish x) (B.law.finish x)
    normal v := by
      refine Cocartesian.isIso (π := forgetRep) ?_ (B.law.normal v)
      apply (S.cocartesian _).cancel
      rw [←(S.findUnit v).unit_spec.square]
      exact Cocartesian.ofIso _
  }

def arrow : Map a K S.extend where
  app := S.app
  maps := {
    nat f := (S.findMap f).spec.square
    split p := (S.findSplit p).split_spec.square.symm
    unit v := (S.findUnit v).unit_spec.square.symm.trans (comp_id _)
  }

end PushforwardData

def pushData (a : AlgebraDiagram.Hom A B) (K : AlgebraRep A) : PushforwardData a K where
  value x := (push (a.app x)).obj (K.obj x)
  app x := (pushPullAdj _).unit.app (K.obj x)
  cocartesian_app _ := TotalRep.cocartesian_push _ _

def pushforward (a : AlgebraDiagram.Hom A B) (K : AlgebraRep A) : AlgebraRep B :=
  (pushData a K).extend

def pushMap (a : AlgebraDiagram.Hom A B) (K : AlgebraRep A) : Map a K (pushforward a K) :=
  (pushData a K).arrow

theorem cocartesian_pushMap (a : AlgebraDiagram.Hom A B) (K : AlgebraRep A) :
    (K.pushMap a).Cocartesian :=
  (pushData a K).cocartesian

end AlgebraRep

namespace TotalRep

variable {X Y Z : TotalRep}

/-- Existence of arrow after a cocartesian. -/
theorem hasLift_desc {f : X ⟶ Y} (co : Cocartesian forgetRep f) {u : Y.base ⟶ Z.base}
    {g : X ⟶ Z} (e : f.base ≫ u = g.base) :
    HasLift u (fun d => f ≫ d = g) :=
  (co g u e).exists

end TotalRep

namespace AlgebraRep

variable {V W : Type} {j : V → W}
  {A B : AlgebraDiagram V DG.DGCat} {D : AlgebraDiagram W DG.DGCat}
  {a : AlgebraDiagram.Hom A B} {b : AlgebraDiagram.Map j B D}
  {K K' : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}

namespace Map.Cocartesian

variable {c : Map a K L} (h : c.Cocartesian)

theorem cancel (h : c.Cocartesian) {d d' : Map b L T}
    (e : (c.comp d).Same (c.comp d')) : d = d' :=
  Map.Agree.eq fun x => (h x).ext rfl (e.agree x)

variable (b : AlgebraDiagram.Map j B D) (g : Map (a.comp b) K T)

include h in
private theorem find (x) :
    TotalRep.HasLift (b.app x) (fun r => c.total.app x ≫ r = g.total.app x) :=
  TotalRep.hasLift_desc (h x) rfl

def factor : Map b L T where
  app x := (h.find b g x).out
  maps := {
    nat {x y} f := ((g.total.onMap f).past (c.total.onMap f)
      (h.find b g x).spec (h.find b g y).spec (h _) (b.onMap f)).square

    split {x l r} p := ((g.total.onSplit p).past (c.total.onSplit p)
      (h.find b g x).spec (tensor_comp_eq (h.find b g l).spec (h.find b g r).spec)
      (h _) (b.onSplit p)).square.symm
    unit v :=
      ((g.total.onUnit v).past (c.total.onUnit v)
        (h.find b g (VertexString.one v)).spec (id_comp (𝟙 _)) (h _) (b.onUnit v)).square.symm.trans
        (comp_id _)
  }

theorem factor_eq : c.comp (h.factor b g) = g :=
  Map.Agree.eq fun x => (h.find b g x).spec

end Map.Cocartesian

/-- Supply target arrow and factorization equality on bases. -/
def Map.descend (b : AlgebraDiagram.Map j B D) {i : V → W} {f : AlgebraDiagram.Map i A D}
    (g : Map f K T) (w : (a.comp b).Same f) :
    Map b (pushforward a K) T := by
  cases w
  exact (cocartesian_pushMap _ _).factor b g

theorem Map.descend_square (b : AlgebraDiagram.Map j B D) {i : V → W} {f : AlgebraDiagram.Map i A D}
    (g : Map f K T) (w : (a.comp b).Same f) :
    ((K.pushMap a).comp (g.descend b w)).Same g := by
  cases w
  exact .of_eq ((cocartesian_pushMap _ _).factor_eq b g)

end AlgebraRep
end

/-! ## Post across a square -/

section

namespace AlgebraRep

structure Resolution where
  obj {V : Type} {A : AlgebraDiagram V DG.DGCat} : AlgebraRep A → AlgebraRep A
  hp {V : Type} {A : AlgebraDiagram V DG.DGCat} (K : AlgebraRep A) (x) : DGModule.ProjectivelyCofibrant ((obj K).obj x)
  map {V W : Type} {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {j : V → W} {a : AlgebraDiagram.Map j A B}
    {K : AlgebraRep A} {L : AlgebraRep B} : Map a K L → Map a (obj K) (obj L)
  map_id {V : Type} {A : AlgebraDiagram V DG.DGCat} (K : AlgebraRep A) : map K.refl = (obj K).refl
  map_comp {V W U : Type} {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
    {j : V → W} {k : W → U} {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
    {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
    (c : Map a K L) (d : Map b L T) :
      map (c.comp d) = (map c).comp (map d)
  augmentation {V : Type} {A : AlgebraDiagram V DG.DGCat} (K : AlgebraRep A) : obj K ⟶ K
  weakEq {V : Type} {A : AlgebraDiagram V DG.DGCat} (K : AlgebraRep A) : WeakEq (augmentation K)

  natural {V W : Type} {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {j : V → W} {a : AlgebraDiagram.Map j A B}
    {K : AlgebraRep A} {L : AlgebraRep B} (c : Map a K L) :
      (map c).comp (augmentation L) = (augmentation K).comp c

namespace Resolution

variable (Q : Resolution)
  {V W U : Type} {j : V → W} {k : W → U}
  {A A' : AlgebraDiagram V DG.DGCat} {B B' : AlgebraDiagram W DG.DGCat}
    {D D' : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {a' : AlgebraDiagram.Map j A' B'} {b' : AlgebraDiagram.Map k B' D'}
  {s : AlgebraDiagram.Hom A A'} {t : AlgebraDiagram.Hom B B'}
  {K₀ K₁ : AlgebraRep A} {L₀ L₁ : AlgebraRep B}
  {K : AlgebraRep A} {L : AlgebraRep B} {K' : AlgebraRep A'} {L' : AlgebraRep B'}

theorem augmentation_same (c : Map a K L) :
    ((Q.map c).comp (Q.augmentation L)).Same ((Q.augmentation K).comp c) :=
  .of_eq (Q.natural c)

def resolution (A : AlgebraDiagram V DG.DGCat) : AlgebraRep A ⥤ AlgebraRep A where
  obj K := Q.obj K
  map f := Q.map f
  map_id := Q.map_id
  map_comp f g := Q.map_comp f g

theorem quasi_augmentation (K : AlgebraRep A) : (Q.augmentation K).Quasi := Q.weakEq K

theorem quasi_map {c : Map a K L} (h : c.Quasi) : (Q.map c).Quasi := by
  apply (Q.quasi_augmentation L).cancel
  rw [Q.natural]
  exact (Q.quasi_augmentation K).comp h

theorem homotopical_resolution (A : AlgebraDiagram V DG.DGCat) : Homotopical (Q.resolution A) :=
  fun _ _ _ h => Q.quasi_map h

abbrev derivedPushforward (s : AlgebraDiagram.Hom A A') (K : AlgebraRep A) : AlgebraRep A' :=
  (Q.obj K).pushforward s

abbrev pushUnit (s : AlgebraDiagram.Hom A A') (K : AlgebraRep A) :
    Map s (Q.obj K) (Q.derivedPushforward s K) :=
  (Q.obj K).pushMap s

theorem cocartesian_pushUnit (s : AlgebraDiagram.Hom A A') (K : AlgebraRep A) :
    (Q.pushUnit s K).Cocartesian :=
  cocartesian_pushMap _ _

def derivedPushMap (w : a.comp t = s.comp a') (c : Map a K L) :
    Map a' (Q.derivedPushforward s K) (Q.derivedPushforward t L) :=
  ((Q.map c).comp (Q.pushUnit t L)).descend a' (.of_eq w.symm)

theorem pushUnit_derivedPushMap (w : a.comp t = s.comp a') (c : Map a K L) :
    ((Q.pushUnit s K).comp (Q.derivedPushMap w c)).Same ((Q.map c).comp (Q.pushUnit t L)) :=
  Map.descend_square ..

def mate (u : Map s K K') : Q.derivedPushforward s K ⟶ K' :=
  ((Q.augmentation K).comp u).descend A'.refl .refl

theorem pushUnit_mate (u : Map s K K') :
    (Q.pushUnit s K).comp (Q.mate u) = (Q.augmentation K).comp u :=
  Map.Same.eq (Map.descend_square ..)

theorem derivedPushMap_comp {r : AlgebraDiagram.Hom D D'} {T : AlgebraRep D}
    (w : a.comp t = s.comp a') (w' : b.comp r = t.comp b')
    (v : (a.comp b).comp r = s.comp (a'.comp b'))
    (c : Map a K L) (d : Map b L T) :
    Q.derivedPushMap v (c.comp d) = (Q.derivedPushMap w c).comp (Q.derivedPushMap w' d) := by
  apply (Q.cocartesian_pushUnit s K).cancel
  refine (Q.pushUnit_derivedPushMap v (c.comp d)).trans ?_
  rw [Q.map_comp]
  exact (((Q.pushUnit_derivedPushMap w c).post (Q.derivedPushMap w' d)).trans
    ((Q.pushUnit_derivedPushMap w' d).pre (Q.map c))).symm

def post (s : AlgebraDiagram.Hom A A') : AlgebraRep A ⥤ AlgebraRep A' where
  obj := Q.derivedPushforward s
  map f := Q.derivedPushMap (s := s) (t := s) (a' := A'.refl) rfl f
  map_id K := by
    apply (Q.cocartesian_pushUnit s K).cancel
    refine (Q.pushUnit_derivedPushMap (s := s) (t := s) (a' := A'.refl) rfl K.refl).trans ?_
    rw [Q.map_id]
    exact .refl
  map_comp f g := Q.derivedPushMap_comp
    (s := s) (t := s) (r := s) (a' := A'.refl) (b' := A'.refl) rfl rfl rfl f g

theorem pushUnit_post (s : AlgebraDiagram.Hom A A') (f : K₀ ⟶ K₁) :
    (Q.map f).comp (Q.pushUnit s K₁) = (Q.pushUnit s K₀).comp ((Q.post s).map f) :=
  Map.Same.eq (Q.pushUnit_derivedPushMap (s := s) (t := s) (a' := A'.refl) rfl f).symm

theorem mate_derivedPushMap (w : a.comp t = s.comp a')
    {c : Map a K L} {d : Map a' K' L'}
    {u : Map s K K'} {v : Map t L L'}
    (e : (c.comp v).Same (u.comp d)) :
    (Q.derivedPushMap w c).comp (Q.mate v) = (Q.mate u).comp d := by
  apply (Q.cocartesian_pushUnit s K).cancel
  exact ((Q.pushUnit_derivedPushMap w c).post (Q.mate v)).trans <|
    ((Map.Same.of_eq (Q.pushUnit_mate v)).pre (Q.map c)).trans <|
    ((Q.augmentation_same c).post v).trans <|
    (e.pre (Q.augmentation K)).trans <|
    ((Map.Same.of_eq (Q.pushUnit_mate u)).post d).symm

theorem zigzagSquare_post (hs : Homotopical (Q.post s)) (ht : Homotopical (Q.post t))
    (w : a.comp t = s.comp a')
    {c₀ : Map a K₀ L₀} {c₁ : Map a K₁ L₁}
    {p : WeakZigzag K₀ K₁} {q : WeakZigzag L₀ L₁}
    (h : ZigzagSquare c₀ c₁ p q) :
    ZigzagSquare (Q.derivedPushMap w c₀) (Q.derivedPushMap w c₁) (p.map hs) (q.map ht) := by
  refine h.map hs ht (fun c => Q.derivedPushMap w c) ?_ ?_
  · intro _ _ _ f c
    exact Q.derivedPushMap_comp (s := s) (t := s) (r := t) (a' := A'.refl) (b' := a')
      (a := A.refl) rfl w w f c
  · intro _ _ _ c f
    exact Q.derivedPushMap_comp (s := s) (t := t) (r := t) (a' := a') (b' := B'.refl)
      (b := B.refl) w rfl w c f

theorem zigzagSquare_pushUnit (hs : Homotopical (Q.post s)) (p : WeakZigzag K₀ K₁) :
    ZigzagSquare (Q.pushUnit s K₀) (Q.pushUnit s K₁)
      (p.map (Q.homotopical_resolution A)) (p.map hs) :=
  ZigzagSquare.along (Q.homotopical_resolution A) hs (Q.pushUnit s)
    (fun f => (Map.Same.of_eq (Q.pushUnit_post s f)).agree) p

theorem zigzagSquare_augmentation (p : WeakZigzag K₀ K₁) :
    ZigzagSquare (Q.augmentation K₀) (Q.augmentation K₁) (p.map (Q.homotopical_resolution A))
      p := by
  induction p with
  | refl => exact .nil
  | fwd _ w h => exact h.fwd (Q.homotopical_resolution A w) w _ (Q.augmentation_same _).agree
  | bwd _ w h => exact h.bwd (Q.homotopical_resolution A w) w _ (Q.augmentation_same _).agree

end Resolution
end AlgebraRep
end

/-! ## Channels transfer along Morita maps -/

namespace TotalRepOver.FiberQuasi

open TotalRepOver

theorem right_fills {X Y Z : TotalRep} {f : X ⟶ Y} (h : FiberQuasi f)
    (d : DGCat.SplitGenerates f.base) (g : Y ⟶ Z) :
    FiberQuasi (f ≫ g) ↔ FiberQuasi g :=
  ⟨fun w => (DGCat.splitGenerates_weakEq_iff _).mp d g.hom
      ((WeakEq.right h).mp ((fiberQuasi_comp_iff ..).mp w)),
    h.comp⟩

end TotalRepOver.FiberQuasi

namespace AlgebraRep.Resolution
open AlgebraRep

variable (Q : Resolution)
  {V W U : Type} {j : V → W} {k : W → U}
  {A A' : AlgebraDiagram V DG.DGCat} {B B' : AlgebraDiagram W DG.DGCat}
    {D D' : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {a' : AlgebraDiagram.Map j A' B'} {b' : AlgebraDiagram.Map k B' D'}
  {s : AlgebraDiagram.Hom A A'} {t : AlgebraDiagram.Hom B B'}
  {K₀ K₁ : AlgebraRep A} {L₀ L₁ : AlgebraRep B}
  {K : AlgebraRep A} {L : AlgebraRep B} {K' : AlgebraRep A'} {L' : AlgebraRep B'}

theorem pushUnit_quasi (hs : ∀ x, DGCat.MoritaEquivalence (s.app x)) (K : AlgebraRep A) :
    (Q.pushUnit s K).Quasi :=
  fun x => DGModule.ProjectivelyCofibrant.weakEq_unit _ (hs x).1 (Q.hp _ x)

private theorem quasi_of_pushUnit_comp (hs : ∀ x, DGCat.MoritaEquivalence (s.app x))
    (d : Map a' (Q.derivedPushforward s K) L') :
    ((Q.pushUnit s K).comp d).Quasi → d.Quasi :=
  fun h => (Map.quasi_iff d).mpr fun x =>
    (TotalRepOver.FiberQuasi.right_fills
      ((Map.quasi_iff _).mp (Q.pushUnit_quasi hs K) x)
      (hs x).2 (d.total.app x)).mp ((Map.quasi_iff _).mp h x)

theorem homotopical_post (hs : ∀ x, DGCat.MoritaEquivalence (s.app x)) :
    Homotopical (Q.post s) := by
  intro _ _ f h
  apply Q.quasi_of_pushUnit_comp hs ((Q.post s).map f)
  rw [← Q.pushUnit_post]
  exact (Q.quasi_map h).comp (Q.pushUnit_quasi hs _)

theorem mate_weakEq (hs : ∀ x, DGCat.MoritaEquivalence (s.app x))
    {c : Map s K K'} (hc : c.Quasi) : WeakEq (Q.mate c) := by
  apply Q.quasi_of_pushUnit_comp hs (Q.mate c)
  rw [Q.pushUnit_mate]
  exact (Q.quasi_augmentation _).comp hc

variable {K₀' K₁' : AlgebraRep A'} {L₀' L₁' : AlgebraRep B'}
  {u₀ : Map s K₀ K₀'} {u₁ : Map s K₁ K₁'}
  {v₀ : Map t L₀ L₀'} {v₁ : Map t L₁ L₁'}

/-- Transfer a path. -/
def transfer (hs : ∀ x, DGCat.MoritaEquivalence (s.app x))
    (h₀ : u₀.Quasi) (h₁ : u₁.Quasi) (p : WeakZigzag K₀ K₁) : WeakZigzag K₀' K₁' :=
  ((WeakZigzag.backward (Q.mate_weakEq hs h₀)).append (p.map (Q.homotopical_post hs))).fwd
    (Q.mate_weakEq hs h₁)

theorem vertical (hs : ∀ x, DGCat.MoritaEquivalence (s.app x))
    (h₀ : u₀.Quasi) (h₁ : u₁.Quasi) (p : WeakZigzag K₀ K₁) :
    ZigzagSquare ((Q.augmentation K₀).comp u₀) ((Q.augmentation K₁).comp u₁)
      (p.map (Q.homotopical_resolution A)) (Q.transfer hs h₀ h₁ p) := by
  rw [← Q.pushUnit_mate, ← Q.pushUnit_mate]
  apply ZigzagSquare.rightF
  have f := (ZigzagSquare.rightB (Q.pushUnit s K₀) (Q.mate_weakEq hs h₀) .nil).append
    (Q.zigzagSquare_pushUnit (Q.homotopical_post hs) p)
  rwa [WeakZigzag.refl_append] at f

theorem commutesOnH (hs : ∀ x, DGCat.MoritaEquivalence (s.app x))
    (h₀ : u₀.Quasi) (h₁ : u₁.Quasi) (p : WeakZigzag K₀ K₁) :
    CommutesOnH u₀ u₁ p (Q.transfer hs h₀ h₁ p) := by
  intro x i z
  obtain ⟨z, rfl⟩ := (Q.quasi_augmentation K₀).mapH_bijective (x := x) (i := i) |>.surjective z
  rw [←(Q.zigzagSquare_augmentation p).commutesOnH z, ←Map.mapH_comp, ←Map.mapH_comp]
  exact (Q.vertical hs h₀ h₁ p).commutesOnH z

theorem horizontal
    (hs : ∀ x, DGCat.MoritaEquivalence (s.app x))
    (ht : ∀ x, DGCat.MoritaEquivalence (t.app x))
    (h₀ : u₀.Quasi) (h₁ : u₁.Quasi)
    (k₀ : v₀.Quasi) (k₁ : v₁.Quasi)
    {c₀ : Map a K₀ L₀} {c₁ : Map a K₁ L₁}
    {d₀ : Map a' K₀' L₀'} {d₁ : Map a' K₁' L₁'}
    (e₀ : (c₀.comp v₀).Same (u₀.comp d₀))
    (e₁ : (c₁.comp v₁).Same (u₁.comp d₁))
    {p : WeakZigzag K₀ K₁} {q : WeakZigzag L₀ L₁}
    (h : ZigzagSquare c₀ c₁ p q) :
    ZigzagSquare d₀ d₁ (Q.transfer hs h₀ h₁ p) (Q.transfer ht k₀ k₁ q) := by
  have w : a.comp t = s.comp a' := e₀.base.eq
  have hstart := ZigzagSquare.bwd .nil (Q.mate_weakEq hs h₀) (Q.mate_weakEq ht k₀)
    _ (Map.Same.of_eq (Q.mate_derivedPushMap w e₀)).symm.agree
  have hmid := Q.zigzagSquare_post (Q.homotopical_post hs) (Q.homotopical_post ht) w h
  exact (hstart.append hmid).fwd _ _ _
    (Map.Same.of_eq (Q.mate_derivedPushMap w e₁)).symm.agree

end AlgebraRep.Resolution

namespace RepZigzag

variable (Q : AlgebraRep.Resolution)
  {D : ColorQuiver} {A B : AlgebraFamily D} {a : A.Hom B}
  {K K' : AlgebraRepFamily A} {L L' : AlgebraRepFamily B}
  {c : K.Map a L} {c' : K'.Map a L'}
  (p : RepZigzag K K') (ha : ∀ i x, DGCat.MoritaEquivalence ((a.app i).app x))
  (hc : c.Quasi) (hc' : c'.Quasi)

def push : RepZigzag L L' where
  path i := Q.transfer (ha i) (hc i) (hc' i) (p.path i)
  natural f := Q.horizontal _ _ _ _ _ _ (c.natural f) (c'.natural f) (p.natural f)

theorem commutesOnH_push (i) :
    AlgebraRep.CommutesOnH (c.app i) (c'.app i) (p.path i) ((p.push Q ha hc hc').path i) :=
  Q.commutesOnH (ha i) (hc i) (hc' i) (p.path i)

end RepZigzag

end

end OAI.CategoryTheory.DG
