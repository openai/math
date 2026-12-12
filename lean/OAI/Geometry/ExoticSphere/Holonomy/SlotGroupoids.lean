import Mathlib.CategoryTheory.Sigma.Basic
import OAI.Geometry.ExoticSphere.Holonomy.BasedVanKampen
import OAI.Geometry.ExoticSphere.Holonomy.MappingGroupoids
import OAI.RepresentationTheory.Graded.Slots

/-!
The disjoint union of the path groupoids over the slots is functorial in placements and projects to
the discrete slot set.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory _root_.CategoryTheory.Sigma
open Function OAI.CategoryTheory.GroupoidCoefficients

namespace SumGroupoid
set_option backward.isDefEq.respectTransparency false

variable {I : Type} {X : I → Type} [∀ i, Groupoid.{0} (X i)]
         {Y : Type} [Groupoid.{0} Y]

abbrev sig (X : I → Type) := Σ i, X i

scoped instance : Groupoid (sig X) where
  inv {s t} f := match s, t, f with
    | _, _, ⟨g⟩ => ⟨Groupoid.inv g⟩
  inv_comp {s t} f := by change SigmaHom s t at f; cases f; exact congrArg SigmaHom.mk (Groupoid.inv_comp _)
  comp_inv {s t} f := by change SigmaHom s t at f; cases f; exact congrArg SigmaHom.mk (Groupoid.comp_inv _)

abbrev slot (X : I → Type) [∀ i, Groupoid.{0} (X i)] (i : I) :
    X i ⥤ sig X := incl i

lemma equal {x y : sig X} (f : x ⟶ y) : x.1 = y.1 := by change SigmaHom x y at f; cases f; rfl

lemma tame (h : ∀ i, LocallyFree (X i)) : LocallyFree (sig X) := by
  rintro ⟨i, x⟩
  exact (h i x).equiv (mapEndEquiv (slot X i) x)

lemma ext {F G : sig X ⥤ Y}
    (e : ∀ i, slot X i ⋙ F = slot X i ⋙ G) : F = G := by
  have m (x : sig X) : F.obj x = G.obj x := (Functor.congr_obj (e x.1) x.2)
  refine _root_.CategoryTheory.Functor.ext m ?_
  rintro ⟨i, _⟩ _ ⟨f⟩
  exact Functor.congr_hom (e i) f

lemma full (F : sig X ⥤ Y) (hf : ∀ i, (slot X i ⋙ F).Full)
    (apart : ∀ (x y : sig X), (F.obj x ⟶ F.obj y) → x.1 = y.1) :
    F.Full := by
  constructor
  rintro ⟨i, x⟩ ⟨j, y⟩ g
  cases apart _ _ g
  obtain ⟨f, e⟩ := (slot X i ⋙ F).map_surjective (X := x) (Y := y) g
  exact ⟨.mk f, e⟩

lemma faithful (F : sig X ⥤ Y) (hf : ∀ i, (slot X i ⋙ F).Faithful) :
    F.Faithful := by
  constructor
  rintro ⟨i, x⟩ _ ⟨f⟩ ⟨g⟩ e
  exact congrArg SigmaHom.mk ((slot X i ⋙ F).map_injective e)

omit [∀ i, Groupoid.{0} (X i)] in
lemma slot_empty [IsEmpty I] : IsEmpty (sig X) := ⟨fun x => isEmptyElim x.1⟩

lemma slot_unique [Subsingleton I] (i : I) :
    Bijective (slot X i).obj := by
  constructor
  · intro x y e; cases e; rfl
  · rintro ⟨j, x⟩; cases Subsingleton.elim i j; exact ⟨x, rfl⟩

lemma slot_equiv [Subsingleton I] (i : I) :
    (slot X i).IsEquivalence := by
  refine {essSurj := ⟨?_⟩}
  intro y
  obtain ⟨x, rfl⟩ := (slot_unique i).2 y
  exact ⟨x, ⟨Iso.refl _⟩⟩

variable {K : Type} {Z : K → Type} [∀ k, Groupoid.{0} (Z k)]

def sumFunctor (r : I → K) (F : ∀ i, X i ⥤ Z (r i)) : sig X ⥤ sig Z :=
  desc fun i => F i ⋙ slot Z _

lemma sumFunctor_faithful (r : I → K) (F : ∀ i, X i ⥤ Z (r i))
    [∀ i, (F i).Faithful] :
    (sumFunctor r F).Faithful :=
  faithful _ fun i => inferInstanceAs (F i ⋙ slot Z _).Faithful

lemma sumFunctor_full (r : I → K) (F : ∀ i, X i ⥤ Z (r i))
    (hi : Injective r) [∀ i, (F i).Full] :
    (sumFunctor r F).Full :=
  full _ (fun i => inferInstanceAs (F i ⋙ slot Z _).Full)
    (fun _ _ g => hi (equal g))

lemma sumFunctor_isEquivalence (r : I → K) (F : ∀ i, X i ⥤ Z (r i))
    (hb : Bijective r) [∀ i, (F i).IsEquivalence] :
    (sumFunctor r F).IsEquivalence := by
  refine ⟨sumFunctor_faithful .., sumFunctor_full _ _ hb.1, ⟨?_⟩⟩
  rintro ⟨k, z⟩
  obtain ⟨i, rfl⟩ := hb.2 k
  exact ⟨⟨i, (F i).objPreimage z⟩,
    ⟨(slot Z _).mapIso ((F i).objObjPreimageIso z)⟩⟩

end SumGroupoid

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory
open OAI.CategoryTheory.DG OAI.CategoryTheory.GroupoidCoefficients OAI.RepresentationTheory.Graded
open Function SumGroupoid

set_option backward.isDefEq.respectTransparency false
open scoped Classical

universe u v

def Reversible {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] (F : X ⥤ Y) : Prop :=
  ∃ G : Y ⥤ X, F ⋙ G = 𝟭 X ∧ G ⋙ F = 𝟭 Y

structure SlotGroupoids (J : Type u) [Category.{v} J] [HasProjections J] where
  fiber (x : J) (i : Slot x) : Type
  [groupoid (x : J) (i : Slot x) : Groupoid.{0} (fiber x i)]
  tame (x i) : LocallyFree (fiber x i)
  send {x y : J} (f : x ⟶ y) {i j} (r : slotMap f i = some j) :
    fiber x i ⥤ fiber y j
  send_id {x} (i) : send (𝟙 x) (slotMap_id i) = 𝟭 _
  send_comp {x y z} {f : x ⟶ y} {g : y ⟶ z} {i j k}
    (r : slotMap f i = some j) (s : slotMap g j = some k) :
    send (f ≫ g) (i := i) (j := k) (by rw [slotMap_comp, r]; exact s) = send f r ⋙ send g s
  reversal {x y} {p : x ⟶ y} (h : Projects p) {i j} (r : slotMap p i = some j) :
    Reversible (send p r)

attribute [instance] SlotGroupoids.groupoid

namespace SlotGroupoids
variable {J : Type u} [Category.{v} J] [HasProjections J] (S : SlotGroupoids J)

abbrev SumGroupoid (x : J) := sig (S.fiber x)

abbrev inclusion {x : J} (i : Slot x) := slot (S.fiber x) i

abbrev sumFiber (x : J) : PresentedGroupoid :=
  (SumGroupoid.tame (S.tame x)).freelyPresentable.presentedGroupoid

variable {x y z : J} {p : x ⟶ y}

def receive (hp : Projects p) {i j} (r : slotMap p i = some j) :
    S.fiber y j ⥤ S.fiber x i :=
  (S.reversal hp r).choose

lemma send_receive (hp : Projects p) {i j} (r : slotMap p i = some j) :
    S.send p r ⋙ S.receive hp r = 𝟭 _ :=
  (S.reversal hp r).choose_spec.1

lemma receive_send (hp : Projects p) {i j} (r : slotMap p i = some j) :
    S.receive hp r ⋙ S.send p r = 𝟭 _ :=
  (S.reversal hp r).choose_spec.2

instance (hp : Projects p) {i j} (r : slotMap p i = some j) :
    (S.receive hp r).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (S.receive hp r) (S.send p r)
    (eqToIso (S.receive_send hp r).symm)
    (eqToIso (S.send_receive hp r))).isEquivalence_functor

lemma recv_id (i : Slot x) :
    S.receive (Projects.id_mem x) (slotMap_id i) = 𝟭 _ := by
  simpa only [S.send_id, Functor.id_comp] using S.send_receive (Projects.id_mem x) (slotMap_id i)

lemma recv_comp {q : y ⟶ z}
    (hp : Projects p) (hq : Projects q)
    {i j k} (r : slotMap p i = some j) (s : slotMap q j = some k) :
    S.receive (Projects.comp_mem _ _ hp hq)
      (i := i) (j := k) (by rw [slotMap_comp, r]; exact s)
        = S.receive hq s ⋙ S.receive hp r := by
  conv =>
    rhs
    rw [← Functor.id_comp (_ ⋙ _), ← S.receive_send (Projects.comp_mem _ _ hp hq)
      (i:=i) (j:=k) (by rw [slotMap_comp,r]; exact s)]
  rw [S.send_comp r s, Functor.assoc, Functor.assoc (S.send p _),
    ← Functor.assoc (S.send q _), S.send_receive, Functor.id_comp,
    S.send_receive, Functor.comp_id]

/-- Forward along active arrows. -/
def activeTransport {f : x ⟶ y} (hf : Active f) : S.SumGroupoid x ⥤ S.SumGroupoid y :=
  sumFunctor ((SlotSystem.slots J).targetSlot hf)
    (fun i => S.send f ((SlotSystem.slots J).loc_active hf i))

lemma activeTransport_input {f : x ⟶ y} (hf : Active f)
    {i j} (r : slotMap f i = some j) :
    S.inclusion i ⋙ S.activeTransport hf = S.send f r ⋙ S.inclusion j := by
  cases Option.some.inj (((SlotSystem.slots J).loc_active hf i).symm.trans r)
  rfl

lemma activeTransport_id (x : J) :
    S.activeTransport (Active.id x) = 𝟭 _ :=
  SumGroupoid.ext fun i => by rw [S.activeTransport_input _ (slotMap_id i), S.send_id]; rfl

lemma activeTransport_comp {f : x ⟶ y} {g : y ⟶ z} (hf : Active f) (hg : Active g) :
    S.activeTransport (hf.comp hg) = S.activeTransport hf ⋙ S.activeTransport hg := by
  refine SumGroupoid.ext fun i => ?_
  obtain ⟨j, r⟩ := hf i
  obtain ⟨k, s⟩ := hg j
  rw [S.activeTransport_input (hf.comp hg) (i := i) (j := k) (by rw [slotMap_comp, r]; exact s),
    S.send_comp r s, ← Functor.assoc _ (S.activeTransport _), S.activeTransport_input hf r,
    Functor.assoc (S.send f _) (S.inclusion _), S.activeTransport_input hg s, Functor.assoc]

/-- Backward along projections. -/
def inertTransport (hp : Projects p) : S.SumGroupoid y ⥤ S.SumGroupoid x :=
  sumFunctor ((SlotSystem.slots J).sourceSlot hp)
    (fun j => S.receive hp ((SlotSystem.slots J).loc_sourceSlot hp j))

lemma inertTransport_input (hp : Projects p)
    {i j} (r : slotMap p i = some j) :
    S.inclusion j ⋙ S.inertTransport hp = S.receive hp r ⋙ S.inclusion i := by
  cases (((SlotSystem.slots J).loc_projects hp i j).mp r).symm
  rfl

lemma inertTransport_id (x : J) :
    S.inertTransport (Projects.id_mem x) = 𝟭 _ :=
  SumGroupoid.ext fun i => by rw [S.inertTransport_input _ (slotMap_id i), S.recv_id]; rfl

lemma inertTransport_comp {q : y ⟶ z} (hp : Projects p) (hq : Projects q) :
    S.inertTransport (Projects.comp_mem _ _ hp hq) = S.inertTransport hq ⋙ S.inertTransport hp := by
  refine SumGroupoid.ext fun k => ?_
  obtain ⟨j, s⟩ := (HasProjections.proj_inert hq k).exists
  obtain ⟨i, r⟩ := (HasProjections.proj_inert hp j).exists
  rw [S.inertTransport_input (Projects.comp_mem _ _ hp hq)
      (i := i) (j := k) (by rw [slotMap_comp, r]; exact s),
    S.recv_comp hp hq r s, ← Functor.assoc _ (S.inertTransport _), S.inertTransport_input hq s,
    Functor.assoc (S.receive hq _) (S.inclusion _), S.inertTransport_input hp r, Functor.assoc]

instance (hp : Projects p) : (S.inertTransport hp).Faithful :=
  sumFunctor_faithful ..

instance (hp : Projects p) : (S.inertTransport hp).Full :=
  sumFunctor_full _ _ ((SlotSystem.slots J).sourceSlot_injective hp)

lemma cosieve (hp : Projects p) (s : S.SumGroupoid y) (t : S.SumGroupoid x)
    (f : (S.inertTransport hp).obj s ⟶ t) : t ∈ Set.range (S.inertTransport hp).obj := by
  rcases s with ⟨j, s⟩
  obtain ⟨i, r⟩ := (HasProjections.proj_inert hp j).exists
  change ((S.inclusion j ⋙ S.inertTransport hp).obj s ⟶ t) at f
  rw [S.inertTransport_input hp r] at f
  rcases t with ⟨k, t⟩
  cases SumGroupoid.equal f
  refine ⟨⟨j, (S.send p r).obj t⟩, ?_⟩
  exact (Functor.congr_obj (S.inertTransport_input hp r) _).trans
    (congrArg (S.inclusion i).obj (Functor.congr_obj (S.send_receive hp r) t))

lemma square {w : J} {q : z ⟶ w} {f : x ⟶ z} {g : y ⟶ w}
    (hf : Active f) (hg : Active g) (hp : Projects p) (hq : Projects q)
    (e : f ≫ q = p ≫ g) :
    S.inertTransport hp ⋙ S.activeTransport hf = S.activeTransport hg ⋙ S.inertTransport hq := by
  refine SumGroupoid.ext fun j => ?_
  obtain ⟨i, ri⟩ := (HasProjections.proj_inert hp j).exists
  obtain ⟨k, rk⟩ := hf i
  obtain ⟨l, rl⟩ := hg j
  have rq : slotMap q k = some l := by
    simpa only [slotMap_comp, ri, rk, Option.bind_some, rl] using congrArg (fun a => slotMap a i) e
  rw [← Functor.assoc, S.inertTransport_input hp ri, Functor.assoc, S.activeTransport_input hf rk,
    ← Functor.assoc _ (S.activeTransport _), S.activeTransport_input hg rl,
    Functor.assoc (S.send g _), S.inertTransport_input hq rq,
    ← Functor.assoc, ← Functor.assoc (S.send g _)]
  congr 1
  conv =>
    rhs
    rw [← Functor.id_comp (_ ⋙ _), ← S.receive_send hp ri]
  rw [Functor.assoc (S.receive hp _) (S.send p _), ← Functor.assoc (S.send p _),
    ← S.send_comp ri rl]
  have c : S.send (p ≫ g) (i := i) (j := l) (by rw [slotMap_comp, ri]; exact rl) =
      S.send (f ≫ q) (i:=i) (j:=l) (by rw [slotMap_comp,rk]; exact rq) := by simp only [e]
  rw [c, S.send_comp rk rq, Functor.assoc (S.send f _), S.send_receive, Functor.comp_id]

def partialTransport (f : x ⟶ y) (s : S.SumGroupoid x) : Option (S.SumGroupoid y) :=
  if h : ∃ j, slotMap f s.1 = some j then
    some ⟨h.choose, (S.send f h.choose_spec).obj s.2⟩ else none

lemma partialTransport_some {f : x ⟶ y} {i j} (r : slotMap f i = some j)
    (s : S.fiber x i) :
    S.partialTransport f ⟨i, s⟩ = some ⟨j, (S.send f r).obj s⟩ := by
  have h : ∃ j, slotMap f i = some j := ⟨j, r⟩
  cases Option.some.inj (h.choose_spec.symm.trans r)
  exact dite_eq_left h

lemma partialTransport_none {f : x ⟶ y} {i} (r : slotMap f i = none) (s : S.fiber x i) :
    S.partialTransport f ⟨i, s⟩ = none :=
  dite_eq_right (by simp [r])

lemma partialTransport_diskLabel (f : x ⟶ y) (s : S.SumGroupoid x) :
    S.partialTransport f s = none ↔ s.1 ∉ live f := by
  unfold partialTransport
  split
  · exact iff_of_false (by simp) (not_not.mpr ‹_›)
  · exact iff_of_true rfl ‹_›

lemma partialTransport_activeTransport {f : x ⟶ y} (hf : Active f) (s : S.SumGroupoid x) :
    S.partialTransport f s = some ((S.activeTransport hf).obj s) :=
  S.partialTransport_some ((SlotSystem.slots J).loc_active hf s.1) _

lemma partialTransport_inertTransport (hp : Projects p) (t : S.SumGroupoid y) :
    S.partialTransport p ((S.inertTransport hp).obj t) = some t := by
  rcases t with ⟨j, t⟩
  obtain ⟨i, r⟩ := (HasProjections.proj_inert hp j).exists
  change S.partialTransport p ((S.inclusion j ⋙ S.inertTransport hp).obj t) = _
  rw [S.inertTransport_input hp r]
  exact (S.partialTransport_some r _).trans
    (congrArg (fun t' => some ((S.inclusion j).obj t'))
      (Functor.congr_obj (S.receive_send hp r) t))

lemma inertTransport_unique (hp : Projects p) (s : S.SumGroupoid x) (t : S.SumGroupoid y)
    (e : S.partialTransport p s = some t) :
    s = (S.inertTransport hp).obj t := by
  rcases s with ⟨i, s⟩
  cases r : slotMap p i with
  | none => rw [S.partialTransport_none r] at e; cases e
  | some j =>
    rw [S.partialTransport_some r] at e
    cases e
    change _ = (S.inclusion j ⋙ S.inertTransport hp).obj _
    rw [S.inertTransport_input hp r]
    exact congrArg (S.inclusion i).obj (Functor.congr_obj (S.send_receive hp r).symm s)

lemma partialTransport_comp (f : x ⟶ y) (g : y ⟶ z) (s : S.SumGroupoid x) :
    S.partialTransport (f ≫ g) s = (S.partialTransport f s).bind (S.partialTransport g) := by
  rcases s with ⟨i, s⟩
  cases r : slotMap f i with
  | none =>
    rw [S.partialTransport_none r]
    exact S.partialTransport_none (by rw [slotMap_comp, r]; rfl) _
  | some j =>
    rw [S.partialTransport_some r, Option.bind_some]
    cases r' : slotMap g j with
    | none =>
      rw [S.partialTransport_none r']
      exact S.partialTransport_none (by rw [slotMap_comp, r]; exact r') _
    | some k =>
      rw [S.partialTransport_some r',
        S.partialTransport_some (f := f ≫ g) (i := i) (j := k) (by rw [slotMap_comp, r]; exact r'),
        S.send_comp r r']
      rfl

def locations : SlotSystem J where
  slotsAt := S.SumGroupoid
  loc := S.partialTransport
  loc_id s := by rw [S.partialTransport_activeTransport (Active.id _), S.activeTransport_id]; rfl
  loc_comp := S.partialTransport_comp
  active hf s := ⟨_, S.partialTransport_activeTransport hf s⟩
  projects hp t := ⟨_, S.partialTransport_inertTransport hp t, fun s => S.inertTransport_unique hp s t⟩
  cuts h s := by
    rw [Ne, S.partialTransport_diskLabel, S.partialTransport_diskLabel, h.compl]
    simp
  empty_of_empty h := slot_empty

end SlotGroupoids

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory
open Skein.Cylinder OAI.CategoryTheory.DG
open Set Function
open OAI.CategoryTheory.GroupoidCoefficients SumGroupoid

set_option backward.isDefEq.respectTransparency false

abbrev ProductChart.Paths (F : ProductChart) := FundamentalGroupoid F.surface.X

variable {F : ProductChart}

lemma ProductChart.Decomposable.tame (h : F.Decomposable) : LocallyFree F.Paths := by
  obtain ⟨b⟩ := h
  let pt (i) := (b.middle i).f (0, 0)
  have pt_mid (i) : pt i ∈ b.M i := ⟨_, rfl⟩
  let o := (⟨0, b.pos⟩ : b.Seam)
  refine LocallyFree.ofConnected ⟨_, _, (b.free pt pt_mid o).freely_generates⟩ ?_
  rintro ⟨y⟩
  by_cases hy : b.height y < 1
  · exact ⟨diskPath b.left (b.ml o (pt_mid o)) (by rw [b.left_range]; exact hy)⟩
  · exact ⟨diskPath b.right (b.mr o (pt_mid o))
      (by rw [b.right_range]; change -1 < b.height y; linarith)⟩

namespace AtlasContexts
variable {A : Atlas} {g : Bool}

def slotGroupoids (gust : Bool) (s : A.Decomposable) : SlotGroupoids (AtlasContexts A gust) where
  fiber x i := x.surfacePathGroupoid i
  tame x i := ((s (x.label i)).tame).equivalence (MappingGroupoid.constantFunctor _ _)
  send {_ _} f {_ _} r := pushPath f ((wire_eq_some_iff_hits ..).mp r)
  send_id := pushPath_id
  send_comp := fun r s =>
    (pushPath_comp ((wire_eq_some_iff_hits ..).mp r) ((wire_eq_some_iff_hits ..).mp s)).symm
  reversal := by
    intro x y f hf
    induction hf using projections with
    | pick r hr =>
      intro i j e
      have k : i = r j := (wire_eq_some_iff_hits ..).mp e
      subst i
      rw [pushPath_pick]
      exact ⟨𝟭 _, rfl, rfl⟩

abbrev PathGroupoid (x : AtlasContexts A g) := sig x.surfacePathGroupoid

abbrev includePath (x : AtlasContexts A g) (i) := slot x.surfacePathGroupoid i

abbrev includeConstant (x : AtlasContexts A g) (i : x.Pos) :
    (x.productChart i).Paths ⥤ x.PathGroupoid :=
  MappingGroupoid.constantFunctor _ _ ⋙ x.includePath i

variable {x y : AtlasContexts A g}

lemma along (s : A.Decomposable) {f : x ⟶ y} (hf : Active f)
    {i j} (h : hits f i j) :
    x.includePath i ⋙ (slotGroupoids g s).activeTransport hf = pushPath f h ⋙ y.includePath j :=
  (slotGroupoids g s).activeTransport_input hf ((wire_eq_some_iff_hits ..).mpr h)

lemma along_step (s : A.Decomposable) (x : AtlasContexts A g) {P : Topology.Prism}
    (r : P ⟶ x.prism) (i : x.Pos) :
    x.includePath i ⋙ (slotGroupoids g s).activeTransport (active_step x r)
      = MappingGroupoid.reparametrize (x.productChart i).surface.X r ⋙ (x.atP P).includePath i :=
  along s _ rfl

lemma along_step_equiv (s : A.Decomposable) (x : AtlasContexts A g) {P : Topology.Prism}
    (r : P ⟶ x.prism) :
    ((slotGroupoids g s).activeTransport (active_step x r)).IsEquivalence := by
  let B (i : x.Pos) : x.surfacePathGroupoid i ⥤ (x.atP P).surfacePathGroupoid i :=
    MappingGroupoid.reparametrize _ r
  have hb (i : x.Pos) : (B i).IsEquivalence :=
    inferInstanceAs (MappingGroupoid.reparametrize _ r).IsEquivalence
  have e : (slotGroupoids g s).activeTransport (active_step x r) = sumFunctor (fun i => i) B :=
    SumGroupoid.ext (along_step s x r)
  rw [e]
  exact sumFunctor_isEquivalence _ B bijective_id

lemma includeConstant_along_hold (s : A.Decomposable) {f : x ⟶ y} (hf : Active f)
    {i j} (h : hits f i j)
    (u : FiberEmbedding (x.productChart i).surface (y.productChart j).surface)
      (e : embeddingFamily f h = .constFamily _ u) :
    x.includeConstant i ⋙ (slotGroupoids g s).activeTransport hf =
      FundamentalGroupoid.map ⟨_, u.cont⟩ ⋙ y.includeConstant j := by
  unfold includeConstant
  rw [Functor.assoc, along s hf h, ← Functor.assoc,
      ← Functor.assoc (FundamentalGroupoid.map _)]
  congr 1
  unfold pushPath
  rw [e]
  unfold EmbeddingFamily.groupoidMap MappingGroupoid.constantFunctor
  rw [← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp]
  rfl

abbrev EndpointGroupoid (x : AtlasContexts A g) := sig (fun i => (x.productChart i).Paths)

abbrev includeEndpoint (x : AtlasContexts A g) (i) := slot (fun i => (x.productChart i).Paths) i

def constantPaths (x : AtlasContexts A g) : x.EndpointGroupoid ⥤ x.PathGroupoid :=
  sumFunctor id (fun _ => MappingGroupoid.constantFunctor _ _)

lemma includeEndpoint_constantPaths (x : AtlasContexts A g) (i : x.Pos) :
    x.includeEndpoint i ⋙ x.constantPaths = x.includeConstant i := rfl

instance (x : AtlasContexts A g) : x.constantPaths.IsEquivalence :=
  sumFunctor_isEquivalence (Z := x.surfacePathGroupoid) (X := fun i => (x.productChart i).Paths) id
    (fun i => MappingGroupoid.constantFunctor x.prism (x.productChart i).surface.X) bijective_id

def atPoint (x : AtlasContexts A g) (p : x.prism) : x.PathGroupoid ⥤ x.EndpointGroupoid :=
  sumFunctor id (fun _ => MappingGroupoid.evaluation _ p)

lemma includePath_atPoint (x : AtlasContexts A g) (i) (p : x.prism) :
    x.includePath i ⋙ x.atPoint p = MappingGroupoid.evaluation _ p ⋙ x.includeEndpoint i := rfl

lemma includeConstant_atPoint (x : AtlasContexts A g) (i) (p : x.prism) :
    x.includeConstant i ⋙ x.atPoint p = x.includeEndpoint i := by
  rw [includeConstant, Functor.assoc, includePath_atPoint, ← Functor.assoc,
      MappingGroupoid.constantFunctor_evaluation, Functor.id_comp]

lemma constantPaths_atPoint (x : AtlasContexts A g) (p : x.prism) :
    x.constantPaths ⋙ x.atPoint p = 𝟭 _ := by
  refine SumGroupoid.ext fun i => ?_
  rw [← Functor.assoc, includeEndpoint_constantPaths, includeConstant_atPoint]
  rfl

lemma unit_atPoint_constantPaths (x : AtlasContexts A g) (hp : x.prism = Topology.Prism.unit)
    (p : x.prism) :
    x.atPoint p ⋙ x.constantPaths = 𝟭 _ := by
  refine SumGroupoid.ext fun i => ?_
  rw [← Functor.assoc, includePath_atPoint, Functor.assoc, includeEndpoint_constantPaths]
  have l (P) (p : (P : Topology.Prism)) (hp : P = Topology.Prism.unit) :
      MappingGroupoid.evaluation (x.productChart i).surface.X p ⋙ MappingGroupoid.constantFunctor _ _ = 𝟭 _ := by
    subst P; exact MappingGroupoid.point_evaluation _ _
  rw [includeConstant, ← Functor.assoc, l _ _ hp]
  rfl

/-- Collapse to slot locations (also used when identifying the disk formulas). -/
def slotProjection (x : AtlasContexts A g) : x.PathGroupoid ⥤ (discretePresentation x.Pos).V where
  obj v := v.1
  map f := eqToHom (SumGroupoid.equal f)
  map_id _ := rfl
  map_comp _ _ := (eqToHom_trans _ _).symm

lemma slotProjection_diskAtlas (x : AtlasContexts diskAtlas g) :
    x.slotProjection.IsEquivalence := by
  let := simplyConnected_disk
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · rintro ⟨i, _⟩ _ ⟨f⟩ ⟨g⟩ -
    apply congrArg _
    apply (MappingGroupoid.evaluation Disk.X x.prism.point).map_injective
    exact Subsingleton.elim (α := Path.Homotopic.Quotient (X := Disk.X) _ _) ..
  · rintro ⟨i, a⟩ ⟨j, b⟩ f
    obtain ⟨e, h⟩ := discretePresentation_discrete f
    cases (show i = j from e)
    let F := MappingGroupoid.evaluation Disk.X x.prism.point
    let k : F.obj a ⟶ F.obj b := ⟦PathConnectedSpace.somePath _ _⟧
    exact ⟨.mk (F.preimage k), h.symm⟩
  · intro i
    exact ⟨(x.includeConstant i).obj ⟨(0, 0)⟩, ⟨Iso.refl _⟩⟩

end AtlasContexts

end Holonomy

end

end OAI.Geometry.ExoticSphere
