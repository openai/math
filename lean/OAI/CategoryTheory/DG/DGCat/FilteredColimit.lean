import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Monoidal.Limits.Colimits
import OAI.CategoryTheory.DG.DGCat.Limits

/-!
Hom complexes in a filtered colimit are computed over stages representing the two endpoints.
-/

/-!
## Representative stages

For a filtered diagram and finite tuple of colimit objects, a stage is a simultaneous lift
of all the objects. Stages form a filtered category, with final projection.
-/

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

variable {I J K : Type} [SmallCategory J] [SmallCategory K]

namespace Stage

/-- Simultaneous representatives. -/
lemma representatives [Finite I] [IsFiltered J]
    (F : I → J ⥤ Type) {c : ∀ i, Cocone (F i)}
    (hc : ∀ i, IsColimit (c i)) (x : ∀ i, (c i).pt) :
    ∃ (j : J) (a : ∀ i, (F i).obj j), ∀ i, (c i).ι.app j (a i) = x i := by
  choose j a ha using fun i => Types.jointly_surjective_of_isColimit (hc i) (x i)
  let := Fintype.ofFinite I
  obtain ⟨c'⟩ := IsFiltered.cocone_nonempty (Discrete.functor j)
  let p (i : I) : j i ⟶ c'.pt := c'.ι.app ⟨i⟩
  exact ⟨_, fun i => (F i).map (p i) (a i),
    fun i => (ConcreteCategory.congr_hom ((c i).w (p i)) _).trans (ha i)⟩

lemma equalize [Finite I] [IsFiltered J] {F : J ⥤ Type} {c : Cocone F} (hc : IsColimit c)
    {j : J} (a b : I → F.obj j) (h : ∀ i, c.ι.app j (a i) = c.ι.app j (b i)) :
    ∃ (k : J) (f : j ⟶ k), ∀ i, F.map f (a i) = F.map f (b i) := by
  choose k g hg using fun i => (Types.FilteredColimit.isColimit_eq_iff' hc _ _).mp (h i)
  obtain ⟨k', f, p, hp⟩ := IsFiltered.wideSpan g
  refine ⟨k', f, fun i => ?_⟩
  rw [← hp i, F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hg i]

end Stage

variable {F : J ⥤ DG.DGCat} {c : Cocone (F ⋙ objs)}

structure Stage (_hc : IsColimit c) (x : I → c.pt) where
  index : J
  obj : I → (F.obj index).Obj
  obj_eq : ∀ i, c.ι.app index (obj i) = x i

namespace Stage

variable {hc : IsColimit c} {x : I → c.pt}

structure Map (s t : Stage hc x) where
  f : s.index ⟶ t.index
  w : ∀ i, (F.map f).obj (s.obj i) = t.obj i

lemma Map.ext {s t : Stage hc x} {p q : Map s t} (e : p.f = q.f) : p = q := by
  cases p; cases q; cases e; rfl

instance : SmallCategory (Stage hc x) where
  Hom := Map
  id s := ⟨𝟙 s.index, fun _ => obj_congr (F.map_id _) _⟩
  comp p q := ⟨p.f ≫ q.f, fun i =>
    (obj_congr (F.map_comp _ _) _).trans
      ((congrArg (F.map q.f).obj (p.w i)).trans (q.w i))⟩
  id_comp _ := Map.ext (Category.id_comp _)
  comp_id _ := Map.ext (Category.comp_id _)
  assoc _ _ _ := Map.ext (Category.assoc ..)

abbrev π (hc : IsColimit c) (x : I → c.pt) : Stage hc x ⥤ J where
  obj s := s.index
  map p := p.f
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev move (s : Stage hc x) {k : J} (f : s.index ⟶ k) : Stage hc x where
  index := k
  obj i := (F.map f).obj (s.obj i)
  obj_eq i := (ConcreteCategory.congr_hom (c.w f) _).trans (s.obj_eq i)

abbrev toMove (s : Stage hc x) {k : J} (f : s.index ⟶ k) : s ⟶ s.move f :=
  ⟨f, fun _ => rfl⟩

abbrev sect (hc : IsColimit c) (x : I → c.pt) (i : I) :
    Section (π hc x ⋙ F) where
  obj s := s.obj i
  map p := p.w i

variable [Finite I] [IsFiltered J]

instance : IsFiltered (Stage hc x) where
  nonempty := by
    obtain ⟨j, a, w⟩ := representatives (fun _ => F ⋙ objs) (fun _ => hc) x
    exact ⟨⟨j, a, w⟩⟩
  cocone_maps _ _ p q := by
    obtain ⟨k, f, e⟩ := IsFilteredOrEmpty.cocone_maps p.f q.f
    exact ⟨_, toMove _ f, Map.ext e⟩
  cocone_objs s t := by
    obtain ⟨k, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs s.index t.index
    obtain ⟨l, p, hp⟩ := equalize hc (s.move f).obj (t.move g).obj
      (fun i => ((s.move f).obj_eq i).trans ((t.move g).obj_eq i).symm)
    exact ⟨(s.move f).move p, s.toMove _ ≫ toMove _ p,
      t.toMove _ ≫ ⟨p, fun i => (hp i).symm⟩, trivial⟩

instance : (π hc x).Final := by
  refine Functor.final_of_exists_of_isFiltered _ ?_ ?_
  · intro j
    obtain ⟨s⟩ : Nonempty (Stage hc x) := IsFiltered.nonempty
    obtain ⟨k, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs j s.index
    exact ⟨s.move g, ⟨f⟩⟩
  · intro j s f g
    obtain ⟨k, p, e⟩ := IsFilteredOrEmpty.cocone_maps f g
    exact ⟨_, s.toMove p, e⟩

omit [IsFiltered J] in
lemma final [IsFiltered K] (G : K ⥤ Stage hc x) (h : (G ⋙ π hc x).Final) :
    G.Final := by
  let P := G ⋙ π hc x
  have ⟨hr, he⟩ := P.final_iff_of_isFiltered.mp h
  refine Functor.final_of_exists_of_isFiltered _ ?_ ?_
  · intro s
    obtain ⟨k, ⟨f⟩⟩ := hr s.index
    let h' := (Functor.Final.isColimitWhiskerEquiv P _).symm hc
    obtain ⟨l, p, hp⟩ := equalize h' (j := k) (s.move f).obj (G.obj k).obj
      (fun i => ((s.move f).obj_eq i).trans ((G.obj k).obj_eq i).symm)
    exact ⟨l, ⟨s.toMove f ≫ ⟨(G.map p).f, fun i => (hp i).trans ((G.map p).w i)⟩⟩⟩
  · intro s k p q
    obtain ⟨l, g, e⟩ := he (c := k) p.f q.f
    exact ⟨l, g, Map.ext e⟩

end Stage

end

end OAI.CategoryTheory.DG.DGCat

/-!
## Filtered colimit model

Explicit construction for a filtered diagram of dg categories.
-/

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

abbrev elements : Cochain ⥤ Type := Chains.vectors ⋙ forget _

variable {J : Type} [SmallCategory J] [IsFiltered J]

namespace PairDesc
local instance sifted : IsSifted J where
  nonempty := IsFiltered.nonempty

open MonoidalCategory

lemma tensorExt {A B C : Cochain} {f g : A ⊗ B ⟶ C}
    (h : ∀ x y, f ((product A B).e x y) = g ((product A B).e x y)) : f = g := by
  apply DFunLike.ext
  refine Tensor.induction _ _ _ ?_ h ?_
  · exact (map_zero f).trans (map_zero g).symm
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

variable {X Y : J ⥤ Cochain} {c : Cocone X} {d : Cocone Y} {T : Cochain}
  (hc : IsColimit c) (hd : IsColimit d)
  (p : ∀ j, Pairing (X.obj j) (Y.obj j) T)
  (hp : ∀ {j k : J} (f : j ⟶ k) x y, (p k).e (X.map f x) (Y.map f y) = (p j).e x y)

include hp

abbrev target : Cocone (X ⊗ Y) where
  pt := T
  ι := {
    app := fun j => Tensor.lift (p j)
    naturality := by
      intro j k f
      refine tensorExt fun x y => ?_
      exact hp f x y }

include hc hd

def desc : Pairing c.pt d.pt T :=
  (product _ _).post ((hc.tensor hd).desc (target p hp))

lemma fac (j x y) :
    (desc hc hd p hp).e (c.ι.app j x) (d.ι.app j y) = (p j).e x y :=
  DFunLike.congr_fun ((hc.tensor hd).fac (target p hp) j)
    ((product _ _).e x y)

end PairDesc

lemma exists_simultaneous_representatives {X Y Z : J ⥤ Cochain} {c : Cocone X} {d : Cocone Y}
    {e : Cocone Z}
    (hc : IsColimit c) (hd : IsColimit d) (he : IsColimit e)
    (x : c.pt) (y : d.pt) (z : e.pt) :
    ∃ j a b t, c.ι.app j a = x ∧ d.ι.app j b = y ∧ e.ι.app j t = z := by
  obtain ⟨i, a, rfl⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves elements hc) x
  obtain ⟨j, b, rfl⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves elements hd) y
  obtain ⟨k, t, rfl⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves elements he) z
  obtain ⟨l, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs i j
  obtain ⟨m, p, h, _⟩ := IsFilteredOrEmpty.cocone_objs l k
  exact ⟨m, X.map (f ≫ p) a, Y.map (g ≫ p) b, Z.map h t,
    DFunLike.congr_fun (c.w (f ≫ p)) a, DFunLike.congr_fun (d.w (g ≫ p)) b,
    DFunLike.congr_fun (e.w h) t⟩

namespace FilteredColimit

variable {F : J ⥤ DG.DGCat} {c : Cocone (F ⋙ objs)} (hc : IsColimit c)

abbrev two {T : Type} (x y : T) : Bool → T
  | false => x
  | true => y

abbrev pairFiber (x y : c.pt) : Stage hc (two x y) ⥤ Cochain :=
  fiber (Stage.sect hc _ false) (Stage.sect hc _ true)

def homComplex (x y : c.pt) : Cochain := colimit (pairFiber hc x y)

abbrev stage {j : J} {a b : (F.obj j).Obj} {x y : c.pt}
    (ha : c.ι.app j a = x) (hb : c.ι.app j b = y) : Stage hc (two x y) :=
  ⟨j,two a b, by rintro (_|_) <;> assumption⟩

def leg {j : J} {a b : (F.obj j).Obj} {x y : c.pt}
    (ha : c.ι.app j a = x) (hb : c.ι.app j b = y) :
    (F.obj j).homComplex a b ⟶ homComplex hc x y :=
  colimit.ι (pairFiber hc x y) (stage hc ha hb)

lemma w {j k : J} (p : j ⟶ k) {a b : (F.obj j).Obj} {a' b' : (F.obj k).Obj}
    (ea : (F.map p).obj a = a') (eb : (F.map p).obj b = b') {x y : c.pt}
    (ha : c.ι.app j a = x) (hb : c.ι.app j b = y)
    (ha' : c.ι.app k a' = x) (hb' : c.ι.app k b' = y) :
    on (F.map p) ea eb ≫ leg hc ha' hb' = leg hc ha hb :=
  colimit.w (pairFiber hc x y)
    (show stage hc ha hb ⟶ stage hc ha' hb' from ⟨p,by rintro (_|_) <;> assumption⟩)

section
variable {K : Type} [SmallCategory K] (G : K ⥤ J)
  (a b : Section (G ⋙ F)) {x y : c.pt}
  (ha : ∀ k, c.ι.app (G.obj k) (a.obj k) = x) (hb : ∀ k, c.ι.app (G.obj k) (b.obj k) = y)

abbrev choosePair : K ⥤ Stage hc (two x y) where
  obj k := stage hc (ha k) (hb k)
  map p := ⟨G.map p, by rintro (_|_); exact a.map p; exact b.map p⟩
  map_id _ := Stage.Map.ext (G.map_id _)
  map_comp _ _ := Stage.Map.ext (G.map_comp ..)

abbrev coc : Cocone (fiber a b) where
  pt := homComplex hc x y
  ι := {
    app := fun k => leg hc (ha k) (hb k)
    naturality := fun _ _ p =>
      (w hc (G.map p) (a.map p) (b.map p) _ _ _ _).trans (Category.comp_id _).symm }

def col [IsFiltered K] [G.Final] : IsColimit (coc hc G a b ha hb) :=
  have : (choosePair hc G a b ha hb).Final := Stage.final _ (inferInstanceAs G.Final)
  (Functor.Final.isColimitWhiskerEquiv (choosePair hc G a b ha hb) _).symm
    (colimit.isColimit (pairFiber hc x y))

end

def multiCol {I : Type} [Finite I] (x : I → c.pt) (i i' : I) :=
  col hc (Stage.π hc x) (Stage.sect hc x i) (Stage.sect hc x i')
    (fun s => s.obj_eq i) (fun s => s.obj_eq i')

section
variable {I : Type} (x : I → c.pt) (i j k : I)

abbrev compPair (s : Stage hc x) :
    Pairing ((F.obj s.index).homComplex (s.obj j) (s.obj k)) ((F.obj s.index).homComplex (s.obj i)
        (s.obj j))
      (homComplex hc (x i) (x k)) :=
  ((F.obj s.index).comp ..).post (leg hc (s.obj_eq i) (s.obj_eq k))

lemma compPair_nat {s t : Stage hc x} (p : s ⟶ t) (m n) :
    (compPair hc x i j k t).e
      (on (F.map p.f) (p.w j) (p.w k) m) (on (F.map p.f) (p.w i) (p.w j) n) =
      (compPair hc x i j k s).e m n := by
  change (leg _ _ _).map ((Pairing.e _) ((on (F.map p.f) (p.w j) (p.w k)).map m)
    ((on (F.map p.f) (p.w i) (p.w j)).map n)) = _
  rw [← on_mul]
  exact DFunLike.congr_fun (w hc p.f (p.w i) (p.w k)
    (s.obj_eq i) (s.obj_eq k) (t.obj_eq i) (t.obj_eq k)) _

end

abbrev three {T : Type} (x y z : T) : Option Bool → T
  | none => x
  | some i => two y z i

abbrev four {T : Type} (x y z u : T) : Option (Option Bool) → T
  | none => x
  | some i => three y z u i

def comp (x y z : c.pt) : Pairing (homComplex hc y z) (homComplex hc x y) (homComplex hc x z) :=
  PairDesc.desc (multiCol hc (three x y z) (some false) (some true))
    (multiCol hc _ none (some false)) (compPair hc _ none (some false) (some true))
    (compPair_nat hc _ _ _ _)

lemma comp_leg {j : J} {x y z : c.pt} {a b d : (F.obj j).Obj}
    (ha : c.ι.app j a = x) (hb : c.ι.app j b = y) (hd : c.ι.app j d = z) (m n) :
    (comp hc x y z).e (leg hc hb hd m) (leg hc ha hb n) =
      leg hc ha hd (((F.obj j).comp ..).e m n) :=
  PairDesc.fac (multiCol hc (three x y z) (some false) (some true))
    (multiCol hc _ none (some false)) (compPair hc _ none (some false) (some true))
    (compPair_nat hc _ _ _ _)
    ⟨j,three a b d,by rintro (_|(_|_)) <;> assumption⟩ m n

lemma representatives_triple {x y z u : c.pt} (m : homComplex hc z u) (n : homComplex hc y z)
    (p : homComplex hc x y) :
    ∃ (j : J) (a b d e : (F.obj j).Obj)
      (ha : c.ι.app j a = x) (hb : c.ι.app j b = y)
      (hd : c.ι.app j d = z) (he : c.ι.app j e = u)
      (m' : (F.obj j).homComplex d e) (n' : (F.obj j).homComplex b d)
        (p' : (F.obj j).homComplex a b),
      leg hc hd he m' = m ∧ leg hc hb hd n' = n ∧ leg hc ha hb p' = p := by
  obtain ⟨s, m', n', p', em, en, ep⟩ := exists_simultaneous_representatives
    (multiCol hc (four x y z u) (some (some false)) (some (some true)))
    (multiCol hc _ (some none) (some (some false))) (multiCol hc _ none (some none)) m n p
  exact ⟨_, _, _, _, _, s.obj_eq none, s.obj_eq (some none), s.obj_eq (some (some false)),
    s.obj_eq (some (some true)), m', n', p', em, en, ep⟩

lemma assoc {x y z u : c.pt} (m : homComplex hc z u) (n : homComplex hc y z)
    (p : homComplex hc x y) :
    (comp hc _ _ _).e m ((comp hc _ _ _).e n p) =
      (comp hc _ _ _).e ((comp hc _ _ _).e m n) p := by
  obtain ⟨j, a, b, d, e, ha, hb, hd, he, m', n', p', rfl, rfl, rfl⟩ :=
    representatives_triple hc m n p
  rw [comp_leg, comp_leg, comp_leg, comp_leg, (F.obj j).assoc']

lemma unit_ex (x : c.pt) :
    ∃ u : homComplex hc x x, u ∈ (homComplex hc x x).cx.cycles 0 ∧
      ∀ ⦃j : J⦄ ⦃a : (F.obj j).Obj⦄ (ha : c.ι.app j a = x),
        leg hc ha ha ((F.obj j).unit a) = u := by
  obtain ⟨i, b, hb⟩ := Types.jointly_surjective_of_isColimit hc x
  refine ⟨leg hc hb hb ((F.obj i).unit b),
    (leg hc hb hb).maps_cycles ⟨(F.obj i).unit_deg, (F.obj i).unit_closed _⟩, ?_⟩
  intro j a ha
  obtain ⟨k, p, q, e⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff _ hc (i := j) (j := i)).mp (ha.trans hb.symm)
  let d := (F.map q).obj b
  have hd : c.ι.app k d = x := (ConcreteCategory.congr_hom (c.w q) b).trans hb
  rw [← w hc p e e ha ha hd hd, ← w hc q rfl rfl hb hb hd hd,
    Chains.comp_apply, Chains.comp_apply]
  exact congrArg (leg hc hd hd) ((on_unit ..).trans (on_unit ..).symm)

def unit (x : c.pt) : homComplex hc x x := (unit_ex hc x).choose

lemma unit_leg {x : c.pt} {j : J} {a : (F.obj j).Obj} (ha : c.ι.app j a = x) :
    unit hc x = leg hc ha ha ((F.obj j).unit a) :=
  ((unit_ex hc x).choose_spec.2 ha).symm

lemma representative {x y : c.pt} (m : homComplex hc x y) :
    ∃ (j : J) (a b : (F.obj j).Obj) (ha : c.ι.app j a = x) (hb : c.ι.app j b = y)
      (m' : (F.obj j).homComplex a b), leg hc ha hb m' = m := by
  obtain ⟨j, a, b, _, _, ha, hb, _, _, _, _, m', _, _, e⟩ :=
    representatives_triple hc (unit hc y) (unit hc y) m
  exact ⟨j, a, b, ha, hb, m', e⟩

lemma representatives_pair {x y z : c.pt} (m : homComplex hc y z) (n : homComplex hc x y) :
    ∃ (j : J) (a b d : (F.obj j).Obj)
      (ha : c.ι.app j a = x) (hb : c.ι.app j b = y) (hd : c.ι.app j d = z)
      (m' : (F.obj j).homComplex b d) (n' : (F.obj j).homComplex a b),
      leg hc hb hd m' = m ∧ leg hc ha hb n' = n := by
  obtain ⟨j, a, b, d, _, ha, hb, hd, _, _, m', n', _, e⟩ :=
    representatives_triple hc (unit hc z) m n
  exact ⟨j, a, b, d, ha, hb, hd, m', n', e⟩

abbrev model : DG.DGCat where
  Obj := c.pt
  homComplex := homComplex hc
  comp := comp hc
  assoc' := assoc hc
  units := {
    u := unit hc
    deg x := (unit_ex hc x).choose_spec.1.1
    d x := (unit_ex hc x).choose_spec.1.2
    before := by
      intro x y m
      obtain ⟨j, a, b, ha, hb, m', rfl⟩ := representative hc m
      rw [unit_leg hc ha, comp_leg, (F.obj j).id_comp]
    after := by
      intro x y m
      obtain ⟨j, a, b, ha, hb, m', rfl⟩ := representative hc m
      rw [unit_leg hc hb, comp_leg, (F.obj j).comp_id] }

abbrev ι (j : J) : F.obj j ⟶ model hc where
  obj := c.ι.app j
  map a b := leg hc (a := a) (b := b) rfl rfl
  map_comp := fun m n => (comp_leg hc rfl rfl rfl m n).symm
  map_unit _ := (unit_leg hc rfl).symm

lemma on_ι {j : J} {a b : (F.obj j).Obj} {x y : c.pt}
    (ha : c.ι.app j a = x) (hb : c.ι.app j b = y) :
    on (ι hc j) ha hb = leg hc ha hb := by cases ha; cases hb; rfl

abbrev cocone : Cocone F where
  pt := model hc
  ι := {
    app := ι hc
    naturality := by
      intro i j p
      change F.map p ≫ ι hc j = ι hc i ≫ 𝟙 _
      rw [Category.comp_id]
      let e := ConcreteCategory.congr_hom (c.w p)
      refine hom_ext e fun a b => ?_
      refine (on_comp _ _ rfl rfl (e a) (e b)).symm.trans ?_
      rw [on_ι hc (e a) (e b)]
      exact w hc p rfl rfl rfl rfl (e a) (e b) }

variable (s : Cocone F)

abbrev descObj : c.pt → s.pt.Obj := hc.desc (objs.mapCocone s)

omit [IsFiltered J] in
lemma desc_obj {j : J} {a : (F.obj j).Obj} {x : c.pt}
    (ha : c.ι.app j a = x) :
    (s.ι.app j).obj a = descObj hc s x := by
  cases ha
  exact (ConcreteCategory.congr_hom (hc.fac (objs.mapCocone s) j) a).symm

abbrev descCoc (x y : c.pt) : Cocone (pairFiber hc x y) where
  pt := s.pt.homComplex (descObj hc s x) (descObj hc s y)
  ι := {
    app := fun t => on _ (desc_obj hc s (t.obj_eq false)) (desc_obj hc s (t.obj_eq true))
    naturality := by
      intro t t' p
      change on (F.map p.f) (p.w false) (p.w true) ≫ on _ _ _ = on _ _ _ ≫ 𝟙 _
      rw [on_comp, Category.comp_id]
      exact on_congr (s.w p.f) .. }

def descMap (x y : c.pt) :
    homComplex hc x y ⟶ s.pt.homComplex (descObj hc s x) (descObj hc s y) :=
  colimit.desc _ (descCoc hc s x y)

lemma desc_leg {j : J} {a b : (F.obj j).Obj} {x y : c.pt}
    (ha : c.ι.app j a = x) (hb : c.ι.app j b = y) (m) :
    descMap hc s x y (leg hc ha hb m) =
      (on (s.ι.app j) (desc_obj hc s ha) (desc_obj hc s hb)).map m :=
  DFunLike.congr_fun (colimit.ι_desc (descCoc hc s x y) (stage hc ha hb)) _

abbrev desc : model hc ⟶ s.pt where
  obj := descObj hc s
  map := descMap hc s
  map_comp := by
    intro x y z m n
    obtain ⟨j, a, b, d, ha, hb, hd, m', n', rfl, rfl⟩ := representatives_pair hc m n
    change descMap hc s x z ((comp hc _ _ _).e (leg _ _ _ m') (leg _ _ _ n')) =
      (s.pt.comp _ _ _).e (descMap hc s y z (leg _ _ _ m')) (descMap hc s x y (leg _ _ _ n'))
    rw [comp_leg, desc_leg, desc_leg, desc_leg]
    exact on_mul _ _ _ _ _ _
  map_unit := by
    intro x
    obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit hc x
    change descMap hc s _ _ (unit hc x) = _
    rw [unit_leg hc ha, desc_leg]
    exact on_unit ..

def isColimit : IsColimit (cocone hc) where
  desc := desc hc
  fac s j := by
    symm
    refine hom_ext (fun a => desc_obj hc s (a := a) rfl) fun a b => ?_
    exact DFunLike.ext _ _ fun m => (desc_leg hc s rfl rfl m).symm
  uniq s f e := by
    have hf (x : c.pt) : f.obj x = descObj hc s x := by
      obtain ⟨j, a, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
      exact (obj_congr (e j) a).trans (desc_obj hc s rfl)
    refine hom_ext hf fun x y => DFunLike.ext _ _ fun m => ?_
    obtain ⟨j, a, b, ha, hb, m, rfl⟩ := representative hc m
    refine Eq.trans ?_ (desc_leg hc s ha hb m).symm
    rw [← on_ι hc ha hb]
    exact DFunLike.congr_fun ((on_comp _ f ha hb (hf x) (hf y)).trans
      (on_congr (e j) ..)) _

end FilteredColimit

end

end OAI.CategoryTheory.DG.DGCat

/-!
## Filtered colimits in `DG.DGCat`

A filtered colimit is computed on objects and fibers.
-/

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

variable {J : Type} [SmallCategory J] {F : J ⥤ DG.DGCat}

abbrev fiberCocone (c : Cocone F) (x y : Section F) {a b : c.pt.Obj}
    (ha : ∀ j, (c.ι.app j).obj (x.obj j) = a)
    (hb : ∀ j, (c.ι.app j).obj (y.obj j) = b) : Cocone (fiber x y) where
  pt := c.pt.homComplex a b
  ι := {
    app := fun j => on _ (ha j) (hb j)
    naturality := fun j k p => by
      change on _ _ _ ≫ on _ _ _ = on _ _ _ ≫ 𝟙 _
      rw [on_comp, Category.comp_id]
      exact on_congr (c.w p) .. }

lemma lift_obj {c : Cocone F} (hc : IsColimit c) (a : c.pt.Obj) :
    ∃ (j : J) (x : (F.obj j).Obj), (c.ι.app j).obj x = a :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves objs hc) a

variable [IsFiltered J]

lemma lift_pair {c : Cocone F} (hc : IsColimit c) (a b : c.pt.Obj) :
    ∃ (j : J) (x y : (F.obj j).Obj), (c.ι.app j).obj x = a ∧ (c.ι.app j).obj y = b :=
  Types.FilteredColimit.jointly_surjective_of_isColimit₂ (isColimitOfPreserves objs hc) a b

lemma equal_obj {c : Cocone F} (hc : IsColimit c)
    {j : J} {x y : (F.obj j).Obj} (e : (c.ι.app j).obj x = (c.ι.app j).obj y) :
    ∃ (k : J) (p : j ⟶ k), (F.map p).obj x = (F.map p).obj y :=
  (Types.FilteredColimit.isColimit_eq_iff' (isColimitOfPreserves objs hc) x y).mp e

/-- Fiber formula for filtered colimits. -/
def fiberColimit {c : Cocone F} (hc : IsColimit c) (x y : Section F)
    {a b : c.pt.Obj} (ha : ∀ j, (c.ι.app j).obj (x.obj j) = a)
    (hb : ∀ j, (c.ι.app j).obj (y.obj j) = b) :
    IsColimit (fiberCocone c x y ha hb) := by
  let ho := isColimitOfPreserves objs hc
  let h := FilteredColimit.isColimit ho
  let f := h.coconePointUniqueUpToIso hc
  have e (z : c.pt.Obj) : f.hom.obj z = z := by
    obtain ⟨j, t, rfl⟩ := lift_obj hc z
    exact obj_congr (h.comp_coconePointUniqueUpToIso_hom hc j) t
  refine (FilteredColimit.col ho (𝟭 J) x y ha hb).ofIsoColimit
    (Cocone.ext (asIso (on f.hom (e a) (e b))) ?_)
  intro j
  change FilteredColimit.leg ho (ha j) (hb j) ≫ on f.hom (e a) (e b) = on _ (ha j) (hb j)
  rw [← FilteredColimit.on_ι, on_comp]
  exact on_congr (h.comp_coconePointUniqueUpToIso_hom hc j) ..

variable {j : J}

abbrev tailSection (x : (F.obj j).Obj) : Section (Under.forget j ⋙ F) where
  obj u := (F.map u.hom).obj x
  map {u _} p := obj_congr ((F.map_comp u.hom p.right).symm.trans
    (congrArg F.map (Under.w p))) x

omit [IsFiltered J] in
lemma tail_eq (c : Cocone F) {x : (F.obj j).Obj} {a : c.pt.Obj}
    (ha : (c.ι.app j).obj x = a) (u : Under j) :
    (c.ι.app u.right).obj ((tailSection x).obj u) = a :=
  (obj_congr (c.w u.hom) x).trans ha

abbrev tailCocone (c : Cocone F) {x y : (F.obj j).Obj} {a b : c.pt.Obj}
    (ha : (c.ι.app j).obj x = a) (hb : (c.ι.app j).obj y = b) :=
  fiberCocone (c.whisker (Under.forget j)) (tailSection x) (tailSection y)
    (tail_eq c ha) (tail_eq c hb)

def tailColimit {c : Cocone F} (hc : IsColimit c)
    {x y : (F.obj j).Obj} {a b : c.pt.Obj}
    (ha : (c.ι.app j).obj x = a) (hb : (c.ι.app j).obj y = b) :
    IsColimit (tailCocone c ha hb) :=
  fiberColimit ((Functor.Final.isColimitWhiskerEquiv _ _).symm hc) ..

/-- Conversely detect filtered colimits by objects and fibers (on tails). -/
def colimitOfFiber [HasColimit F] (c : Cocone F)
    (ho : IsColimit (objs.mapCocone c))
    (hf : ∀ {j : J} {x y : (F.obj j).Obj} {a b : c.pt.Obj}
      (ha : (c.ι.app j).obj x = a) (hb : (c.ι.app j).obj y = b),
      IsColimit (tailCocone c ha hb)) : IsColimit c := by
  let d := colimit.cocone F
  let h : IsColimit d := colimit.isColimit F
  let f := h.desc c
  have eo : objs.map f =
      ((isColimitOfPreserves objs h).coconePointUniqueUpToIso ho).hom := by
    refine (isColimitOfPreserves objs h).uniq (objs.mapCocone c) (objs.map f) ?_
    intro j
    exact congrArg (fun g => objs.map g) (h.fac _ j)
  haveI : IsIso (objs.map f) := by rw [eo]; infer_instance
  haveI iso : IsIso f := by
    refine iso_of f ((isIso_iff_bijective (objs.map f)).mp inferInstance) ?_
    intro a b r s hr hs
    obtain ⟨j, x, y, rfl, rfl⟩ := lift_pair h a b
    let L := tailColimit h (j := j) (x := x) (y := y) rfl rfl
    let R := hf ((obj_congr (h.fac c j).symm x).trans hr)
      ((obj_congr (h.fac c j).symm y).trans hs)

    have e : on f hr hs = (L.coconePointUniqueUpToIso R).hom := by
      refine L.uniq (tailCocone c _ _) (on f hr hs) ?_
      intro u
      refine (on_comp _ f (tail_eq d rfl u) (tail_eq d rfl u) hr hs).trans ?_
      exact on_congr (h.fac c _) ..
    rw [e]
    infer_instance
  exact h.ofPointIso

lemma lift_cycle_chain {X : J ⥤ Cochain} {c : Cocone X} (hc : IsColimit c)
    {i : Degree} {x : c.pt} (hx : x ∈ c.pt.cx.cycles i) :
    ∃ (k : J) (y : X.obj k), y ∈ (X.obj k).cx.cycles i ∧ c.ι.app k y = x := by
  let h := isColimitOfPreserves elements hc
  obtain ⟨j, z, rfl⟩ := Types.jointly_surjective_of_isColimit h x
  let t := (X.obj j).cx.proj i z
  have ht : t ∈ (X.obj j).G i := ⟨z, rfl⟩
  have e : c.ι.app j t = c.ι.app j z :=
    (hom_proj _ _ _).trans (c.pt.cx.mem_component.mp hx.1)
  have e' : c.ι.app j ((X.obj j).d t) = c.ι.app j 0 := by
    rw [map_zero]
    refine ((c.ι.app j).comm t).trans ?_
    exact (congrArg c.pt.d e).trans hx.2
  obtain ⟨k, p, hp⟩ := (Types.FilteredColimit.isColimit_eq_iff' h
    (i := j) ((X.obj j).d t) (0 : X.obj j)).mp e'
  refine ⟨k, X.map p t, ⟨(X.map p).preservesDegree ht, ?_⟩,
    (DFunLike.congr_fun (c.w p) t).trans e⟩
  exact ((X.map p).comm t).symm.trans (hp.trans (map_zero (X.map p)))

lemma lift_cycle {c : Cocone F} (hc : IsColimit c)
    {a b : c.pt.Obj} {m : c.pt.homComplex a b} {i : Degree} (hm : m ∈
        (c.pt.homComplex a b).cx.cycles i) :
    ∃ (j : J) (x y : (F.obj j).Obj) (ha : (c.ι.app j).obj x = a) (hb : (c.ι.app j).obj y = b)
      (n : (F.obj j).homComplex x y), n ∈ ((F.obj j).homComplex x y).cx.cycles i ∧
        on (c.ι.app j) ha hb n = m := by
  obtain ⟨j, x, y, ha, hb⟩ := lift_pair hc a b
  obtain ⟨u, n, hn, e⟩ := lift_cycle_chain (tailColimit hc ha hb) hm
  exact ⟨_, _, _, tail_eq c ha u, tail_eq c hb u, n, hn, e⟩

end

end OAI.CategoryTheory.DG.DGCat
