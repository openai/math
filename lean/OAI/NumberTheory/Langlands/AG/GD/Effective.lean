module

public import OAI.NumberTheory.Langlands.AG.GD.Cone
public import OAI.NumberTheory.Langlands.AG.CylinderAPI.Cylinder
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-! # Effectivity of descent over perfect affines -/

public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD
open Space

variable {k : Type} [CommRing k] {X U V S T : Space k} {G : GD X}
  {c : U ⟶ T} {f : U ⟶ X} {A B : CommAlgCat.{0} k}

structure Hub (M : Map (pair c) G f) (y : T ⟶ X) where
  arr : U ⟶ G.arr
  edge {A : _} (u : U A) : G.Edge (arr.app u) (f.app u) (y.app (c.app u))
  comp {A : _} (u v : U A) (e) :
    G.comp (M.cross u v e) (arr.app v) ((M.cross_edge ..).link (edge v)) = arr.app u

@[expose] def Cone.hub {M : Map (pair c) G f} {y : T ⟶ X}
    (z : Cone M (𝟙 _) y) : Hub M y where
  arr := pb.lift (𝟙 _) c (by simp) ≫ z.mor
  edge u := z.edge ..
  comp u v e := by
    refine (z.comp u v (c.app v) e rfl).trans ?_
    simp only [← e]; rfl

variable (M : Map (pair c) G f)

lemma Map.cross_comp (u v w : U A) (e e') :
    G.comp (M.cross u v e) (M.cross v w e')
      ((M.cross_edge ..).link (M.cross_edge ..)) = M.cross u w (e.trans e') :=
  (M.comp ⟨_,e⟩ ⟨_,e'⟩ rfl).symm

lemma Map.map_cross (φ : A ⟶ B) (u v : U A) (e) :
    G.arr.map φ (M.cross u v e) = M.cross (U.map φ u) (U.map φ v) (by simp [e]) :=
  (M.arr.naturality φ ⟨_,e⟩).symm


lemma assoc_rev (G : GD X) (a b d : G.arr A) (h i) :
    G.comp a (G.comp b d h) i =
    G.comp (G.comp a b (by simpa using i)) d (by simpa using h) := (G.assoc ..).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma cone_refine [ZariskiSep X] [Zariski G.arr] {d : V ⟶ S} (hd : ZarSurj d)
    {p : S ⟶ T} {w : V ⟶ U} (sq : w ≫ c = d ≫ p) {y : S ⟶ X}
    (z : Hub ((pairMap sq).trans M) y) : Nonempty (Cone M p y) := by
  have cr {A} (u : U A) (v : V A) {s} (h : c.app u = p.app s) (e : d.app v = s) :
      c.app u = c.app (w.app v) := by rw [← comp_app,sq,comp_app,h,e]
  have cz {A} (v v' : V A) (e : d.app v = d.app v') :
      G.comp (M.cross (w.app v) (w.app v')
        (by rw [← comp_app,← comp_app,sq]; simp [e])) (z.arr.app v')
        ((M.cross_edge ..).link (z.edge v')) = z.arr.app v :=
    z.comp v v' e
  obtain ⟨a,ha⟩ := Zariski.exists_hom (X := pb c p) (Y := G.arr)
      (fun x b => ∃ (v : V _) (e : d.app v = x.val.2),
        b = G.comp (M.cross _ _ (cr _ _ x.property e)) (z.arr.app v)
          ((M.cross_edge ..).link (z.edge v)))
      (by
        rintro A B φ x _ ⟨v,e,rfl⟩
        refine ⟨V.map φ v, (d.naturality ..).trans (congrArg _ e),?_⟩
        simp only [map_comp,Map.map_cross,Hom.naturality]
        rfl)
      (by
        rintro A x _ _ ⟨v,e,rfl⟩ ⟨v',e',rfl⟩
        simp only [← cz v v' (e.trans e'.symm), assoc_rev, Map.cross_comp])
      (fun x => (hd x.val.2).mono (by rintro _ _ ⟨v,e⟩; exact ⟨_,v,e,rfl⟩))
  have he {A} (x : pb c p A) (v : V A) (e : d.app v = x.val.2) :
      a.app x = G.comp (M.cross _ _ (cr _ _ x.property e)) (z.arr.app v)
          ((M.cross_edge ..).link (z.edge v)) := ha _ _ ⟨v,e,rfl⟩
  refine ⟨{
    leg := fun u s h => a.app ⟨(u,s),h⟩
    edge := ?_
    natural := fun _ _ _ _ => (a.naturality ..).symm
    comp := ?_ }⟩
  · intro A u s h; constructor
    · apply LocEq.eq; apply (hd s).mono; rintro _ φ ⟨v,e⟩
      rw [← G.src.naturality, ← a.naturality, he _ v e, src_comp,
        (M.cross_edge ..).src]
      exact f.naturality φ u
    · apply LocEq.eq; apply (hd s).mono; rintro _ φ ⟨v,e⟩
      rw [← G.tgt.naturality, ← a.naturality, he _ v e, tgt_comp, (z.edge v).tgt,e]
      exact y.naturality φ s
  · intro A u u' s h i
    apply LocEq.eq; apply (hd s).mono; rintro _ φ ⟨v,e⟩
    simp only [map_comp, Map.map_cross, ← a.naturality]
    simp only [he ((pb c p).map φ ⟨(u',s),i⟩) v e,
      he ((pb c p).map φ ⟨(u,s),h.trans i⟩) v e,assoc_rev]
    exact G.comp_congr (M.cross_comp ..) rfl

lemma hub_refine [ZariskiSep X] [Zariski G.arr] (w : V ⟶ U) (hd : ZarSurj (w ≫ c))
    {y : T ⟶ X}
    (z : Hub ((pairMap (u := w) (Category.comp_id (w ≫ c)).symm).trans M) y) : Nonempty (Hub M y) := by
  obtain ⟨z'⟩ := cone_refine M hd _ z
  exact ⟨z'.hub⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

/-- Effective descent over perfect affine tests. -/
@[expose] def Effective (G : GD X) : Prop :=
  ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] {U : Space k} [PerfectLocal p U]
    {c : U ⟶ Spec A} (_ : ZarSurj c) {f : U ⟶ X} (M : Map (pair c) G f),
    ∃ y, Nonempty (Hub M y)

lemma coverPerfect {d : V ⟶ S} (hd : ZarSurj d) [PerfectLocal p S] :
    ZarSurj (V.coreProj p ≫ d) := by
  rw [show V.coreProj p ≫ d = d.onCore p ≫ S.coreProj p from hom_ext fun _ v => d.naturality _ v]
  refine ZarSurj.comp ?_ (PerfectLocal.zarEquiv (p := p)).surj
  intro A x q
  exact Near.coreMap p (hd x _)

lemma Effective.acyclic [BM (Space k)] [Biv (Space k)] [CylinderAPI k p]
    [Zariski X] [Zariski G.arr] (e : Effective p G) (src : BAcyclic G.src) :
    Acyclic G where
  obj := inferInstance
  arr := inferInstance
  src := src
  lift := by
    intro U T c f hc M S hS s
    obtain ⟨A,hA,a,-,ha⟩ := CylinderAPI.basis (p := p) S
    let b := a ≫ s
    let w := (pb c b).coreProj p
    have sq : (w ≫ pb.fst ..) ≫ c = (w ≫ pb.snd ..) ≫ b := by
      rw [Category.assoc, pb.condition, Category.assoc]
    have hd := coverPerfect p (Cone.cover hc b)
    obtain ⟨y,⟨z⟩⟩ := e hd ((pairMap sq).trans M)
    exact ⟨_,a,y,ha,cone_refine M hd sq z⟩


lemma Hub.ofPerfect [PerfectLocal p U] [PerfectLocal p T] [ZariskiSep X] [Zariski G.arr]
    {y : T ⟶ X}
    (a : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p], U A → G.arr A)
    (e : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (u : U A),
      G.Edge (a u) (f.app u) (y.app (c.app u)))
    (hn : ∀ {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
      (φ : A ⟶ B) (u : U A), a (U.map φ u) = G.arr.map φ (a u))
    (hc : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (u v : U A) (i),
      G.comp (M.cross u v i) (a v) ((M.cross_edge ..).link (e _)) = a u) :
    Nonempty (Hub M y) := by
  let b := PerfectLocal.lift p a hn
  have hb {A} (u : U A) : G.Edge (b.app u) (f.app u) (y.app (c.app u)) := by
    have hs : b ≫ G.src = f := PerfectLocal.hom_ext p fun _ _ u => by
      rw [comp_app, PerfectLocal.lift_app]
      exact (e u).src
    have ht : b ≫ G.tgt = c ≫ y := PerfectLocal.hom_ext p fun _ _ u => by
      rw [comp_app, PerfectLocal.lift_app]
      exact (e u).tgt
    exact ⟨by rw [← comp_app,hs], by rw [← comp_app,ht]; rfl⟩
  let r : pb c c ⟶ G.arr := {
    app := fun x => G.comp (M.arr.app x) (b.app x.val.2)
      ((M.cross_edge _ _ x.property).link (hb _))
    naturality := fun φ x => by
      erw [map_comp]
      exact G.comp_congr (M.arr.naturality ..) (b.naturality ..) }
  have hr : r = pb.fst .. ≫ b := PerfectLocal.hom_ext p fun _ _ x => by
    change G.comp (M.arr.app x) (b.app x.val.2) _ = b.app x.val.1
    simp only [b, PerfectLocal.lift_app]
    exact hc _ _ x.property
  exact ⟨⟨b,hb,fun u v i => congrArg (·.app ⟨(u,v),i⟩) hr⟩⟩

end OAI.NumberTheory.Langlands.AG.GD
