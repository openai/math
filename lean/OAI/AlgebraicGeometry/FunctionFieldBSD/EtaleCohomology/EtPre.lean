module

public import OAI.NumberTheory.Transcendence.Deep.Et.EtO
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbArrow
public import OAI.NumberTheory.Transcendence.Geo.Topos.GermMap

/-!
# Building étale sheaves from affine chart data with prescribed stalks

In the spirit of `Sheets.Basis`, but testing everything on affine charts.

* `EtPre X`: chart values `obj`, `stalk`s and `germ` maps.
* `.Restricts` asks that sections restrict compatibly with germs.
* `.Valid` adds enough conditions for a sheaf with precisely
  these stalks and affine-chart values. Result: `.ab`.
* Validity is stable under extensions (`valid_ext`).
* `.hom`, `.arrow` build morphisms from stalk maps compatible with germs.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OverPoint

universe u

structure EtAff (X : Scheme.{0}) where
  R : Type
  [commRing : CommRing R]
  pt : X.pt R
  [etale : Etale pt.hom]

attribute [instance] EtAff.commRing EtAff.etale

variable {X Y : Scheme.{0}}

namespace EtAff

abbrev of {R : Type} [CommRing R] (x : X.pt R) [Etale x.hom] : EtAff X :=
  ⟨R,x⟩

variable (U : EtAff X)

abbrev chart : X.EtChart := Scheme.EtChart.of U.pt.hom

lemma dense {W : X.EtChart} {x : X.GeomPt} (t : x.Lift W.hom) :
    ∃ (U : EtAff X) (v : x.Lift U.pt.hom) (f : U.chart ⟶ W), v.res f = t := by
  obtain ⟨i,g,h,e⟩ := x.basis.exists_factor t
  exact ⟨@EtAff.mk X _ _ ⟨x.basis.map i⟩ (x.basis.et i), x.basis.pt i, ⟨g,h⟩, Lift.ext e⟩

end EtAff

structure EtPre (X : Scheme.{0}) where
  obj : EtAff X → AddCommGrpCat.{u}
  stalk : X.GeomPt → AddCommGrpCat.{u}
  germ {U : EtAff X} {x : X.GeomPt} : x.Lift U.pt.hom → (obj U →+ stalk x)

namespace EtPre

variable (A : EtPre X) {U V : EtAff X} {x : X.GeomPt}

abbrev Fam (W : X.EtChart) := (EtSite X).Fam (fun x => A.stalk x) W

def showOn (U : EtAff X) : A.obj U →+ A.Fam U.chart :=
  AddMonoidHom.pi fun _ => AddMonoidHom.pi fun t => A.germ t

def Restricts : Prop :=
  ∀ {U V : EtAff X} (f : V.chart ⟶ U.chart) (a : A.obj U),
    ∃ b : A.obj V, ∀ x t, A.germ (x := x) t b = A.germ (t.res f) a

structure Stalks : Prop where
  restricts : A.Restricts
  lift {x : X.GeomPt} (a : A.stalk x) :
    ∃ (U : EtAff X) (t : x.Lift U.pt.hom) (b : A.obj U), A.germ t b = a
  zero {U : EtAff X} {x : X.GeomPt} (t : x.Lift U.pt.hom) {a : A.obj U}
    (e : A.germ t a = 0) :
    ∃ (V : EtAff X) (u : x.Lift V.pt.hom) (f : V.chart ⟶ U.chart),
      u.res f = t ∧ ∀ y (v : (y : X.GeomPt).Lift V.pt.hom), A.germ (v.res f) a = 0

def Basic {W : X.EtChart} (s : A.Fam W) : Prop :=
  ∀ (U : EtAff X) (f : U.chart ⟶ W),
    ∃ a : A.obj U, ∀ x (t : (x : X.GeomPt).Lift U.pt.hom), A.germ t a = s x (t.res f)

variable {A}

private lemma comp_res {W V U : X.EtChart}
    (f : V ⟶ W) (g : U ⟶ V) (u : x.Lift U.hom) :
    u.res (g ≫ f) = (u.res g).res f := (EtSite X).map_comp ..

def basis (h : A.Stalks) : Sheets.Basis (S := EtSite X) (fun x => A.stalk x) where
  Basic := A.Basic
  res f s hs U g := by
    obtain ⟨a,e⟩ := hs U (g ≫ f)
    exact ⟨a, fun x t => (e x t).trans (congrArg (s x) (comp_res f g t))⟩
  exists_basic a := by
    obtain ⟨U,t,b,e⟩ := h.lift a
    exact ⟨U.chart,t,A.showOn _ b,fun _ f => h.restricts f b,e⟩
  local_eq hs hr x t e := by
    obtain ⟨U,u,f,rfl⟩ := EtAff.dense t
    obtain ⟨a,ha⟩ := hs U f
    obtain ⟨b,hb⟩ := hr U f
    obtain ⟨V,v,g,rfl,k⟩ := h.zero u (a := a-b) (by rw [map_sub,ha,hb,e,sub_self])
    refine ⟨V.chart,v,g ≫ f,comp_res f g v,fun y w => ?_⟩
    rw [(EtSite X).map_comp]
    have q := k y w
    rw [map_sub,ha,hb] at q
    exact sub_eq_zero.mp q

abbrev sheets (h : A.Stalks) := (basis h).generate

lemma good_showOn (h : A.Stalks) (a : A.obj U) : (sheets h).Good (A.showOn U a) :=
  (basis h).good fun _ f => h.restricts f a

instance (h : A.Stalks) : (sheets h).Additive where
  zero _ := (basis h).good fun _ _ => ⟨0,fun _ _ => map_zero _⟩
  add := (basis h).map₂ (basis h) (fun _ _ _ hs hr => (basis h).good fun U f => by
    obtain ⟨a,ha⟩ := hs U f
    obtain ⟨b,hb⟩ := hr U f
    exact ⟨a+b,fun x t => by rw [map_add,ha,hb]⟩)
  neg := (basis h).map (fun _ _ hs => (basis h).good fun U f => by
    obtain ⟨a,ha⟩ := hs U f
    exact ⟨-a,fun x t => by rw [map_neg,ha]⟩)

abbrev assoc (h : A.Stalks) : AbSh (EtSite X) :=
  ⟨A.stalk,sheets h,by exact inferInstanceAs (sheets h).Additive⟩

def sectionMap (h : A.Stalks) (U : EtAff X) : A.obj U →+ (assoc h).Sec U.chart where
  toFun a := (sheets h).mkSec _ (good_showOn h a)
  map_zero' := Sheets.Hom.ext (map_zero _)
  map_add' _ _ := Sheets.Hom.ext (map_add ..)

lemma sectionMap_app (h : A.Stalks) (a : A.obj U) (t : x.Lift U.pt.hom) :
    (sectionMap h U a).app x t = A.germ t a := rfl

structure Valid (A : EtPre X) : Prop extends A.Stalks where
  bij (U : EtAff X) : Function.Bijective (sectionMap toStalks U)

variable (A)

abbrev ab (h : A.Valid) := assoc h.toStalks

def sec (h : A.Valid) (U : EtAff X) : A.obj U ≃+ (A.ab h).Sec U.chart :=
  AddEquiv.ofBijective _ (h.bij U)

lemma sec_app (h : A.Valid) (a : A.obj U) (t : x.Lift U.pt.hom) :
    (A.sec h U a).app x t = A.germ t a := rfl

variable {A}

lemma Valid.good_iff (h : A.Valid) (s : A.Fam U.chart) :
    (A.ab h).sheets.Good s ↔ ∃ a : A.obj U, ∀ x t, A.germ (x := x) t a = s x t := by
  constructor
  · intro hs
    obtain ⟨a,e⟩ := (A.sec h U).surjective ((A.ab h).sheets.mkSec _ hs)
    exact ⟨a,fun x t => congrArg (·.app x t) e⟩
  · rintro ⟨a,e⟩
    exact (good_showOn h.toStalks a).congr e

def Compatible (A B : EtPre X) (u : ∀ x, A.stalk x →+ B.stalk x) : Prop :=
  ∀ (U : EtAff X) (a : A.obj U),
    ∃ b : B.obj U, ∀ x t, B.germ t b = u x (A.germ t a)

def assocHom {B : EtPre X} (ha : A.Stalks) (hb : B.Stalks)
    (u : ∀ x, A.stalk x →+ B.stalk x)
    (h : Compatible A B u) :
    (assoc ha).Hom (assoc hb) where
  app := u
  map := by
    apply Sheets.map_of_enough_germs
    intro x r
    obtain ⟨U,t,a,e⟩ := ha.lift r
    obtain ⟨b,hb'⟩ := h U a
    exact ⟨U.chart,t,A.showOn _ a,e,good_showOn ha a,(good_showOn hb b).congr hb'⟩

abbrev hom {B : EtPre X} (ha : A.Valid) (hb : B.Valid)
    (u : ∀ x, A.stalk x →+ B.stalk x)
    (h : Compatible A B u) :
    (A.ab ha).Hom (B.ab hb) :=
  assocHom ha.toStalks hb.toStalks u h

def CompatibleOver (A : EtPre X) (B : EtPre Y) (f : Y ⟶ X)
    (u : ∀ y, A.stalk (y.push f) →+ B.stalk y) : Prop :=
  ∀ (U : EtAff X) (V : EtAff Y) (g : Sp V.R ⟶ Sp U.R) (w : CommSq g V.pt.hom U.pt.hom f)
    (a : A.obj U), ∃ b : B.obj V, ∀ y t, B.germ t b = u y (A.germ (t.map w) a)

@[implicit_reducible]
def arrow {B : EtPre Y} (ha : A.Valid) (hb : B.Valid)
    (f : Y ⟶ X) (u : ∀ y, A.stalk (y.push f) →+ B.stalk y)
    (h : CompatibleOver A B f u) :
    (A.ab ha).Arrow (B.ab hb) where
  base := EtSite.map f
  app := u
  map := by
    apply Geom.from_pull_enough_germs
    intro y r
    obtain ⟨U,t,a,e⟩ := ha.lift r
    refine ⟨U.chart,t,A.showOn _ a,e,good_showOn ha.toStalks a, ?_⟩
    apply Sheets.map_of_enough_germs
    intro z t'
    obtain ⟨W,v,s,hs,rfl⟩ := ((EtSite.map f).over U.chart).exists_good t'
    obtain ⟨V,v,i,rfl⟩ := EtAff.dense v
    refine ⟨V.chart,v,_,rfl,hs.res i,?_⟩
    obtain ⟨g,w,k⟩ := (EtSite.over_good_iff _).mp (hs.res i)
    obtain ⟨b,l⟩ := h U V g w a
    exact (good_showOn hb.toStalks b).congr fun z t =>
      (l z t).trans (congrArg (u z) (congrArg (A.showOn _ a _) (k z t).symm))

lemma Valid.ext (h : A.Valid) {a b : A.obj U}
    (e : ∀ x t, A.germ (x := x) t a = A.germ t b) : a = b :=
  (h.bij U).1 (Sheets.Hom.ext (funext fun x => funext (e x)))

open Function in
/-- Stability under extensions. We need a germ-compatible exact sequence
both on stalks and on affine charts, injective at left on stalks
and surjective at right on affine charts. -/
lemma valid_ext {B C : EtPre X}
    (ha : A.Valid) (hc : C.Valid) (hr : B.Restricts)
    (f : ∀ U, A.obj U →+ B.obj U)
    (g : ∀ U, B.obj U →+ C.obj U)
    (i : ∀ x, A.stalk x →+ B.stalk x)
    (j : ∀ x, B.stalk x →+ C.stalk x)
    (hf : ∀ U a x t, B.germ t (f U a) = i x (A.germ t a))
    (hg : ∀ U a x t, C.germ t (g U a) = j x (B.germ t a))
    (ex : ∀ U, Exact (f U) (g U))
    (exs : ∀ x, Exact (i x) (j x))
    (hi : ∀ x, Injective (i x))
    (surj : ∀ U, Surjective (g U)) :
    B.Valid := by
  have hs : B.Stalks := by
    refine ⟨hr, ?_, ?_⟩
    · intro x b
      obtain ⟨U,t,c,e⟩ := hc.lift (j x b)
      obtain ⟨d,rfl⟩ := surj U c
      rw [hg] at e
      obtain ⟨a,k⟩ := ((exs x) (b - B.germ t d)).mp (by rw [map_sub,e,sub_self])
      obtain ⟨D,u,h,rfl⟩ := ha.lift a
      obtain ⟨W,v,p,q,rfl,rfl⟩ := (EtSite X).refine_pair (U := U.chart) (V := D.chart) t u
      obtain ⟨V,w,r,rfl⟩ := EtAff.dense v
      obtain ⟨d',he⟩ := hr (V := V) (r ≫ p) d
      obtain ⟨a',he'⟩ := ha.restricts (V := V) (r ≫ q) h
      refine ⟨V,w,f V a' + d', ?_⟩
      rw [map_add, hf, he, he', comp_res, comp_res]
      exact (eq_sub_iff_add_eq.mp k)

    · intro U x t b e
      obtain ⟨V,v,p,rfl,d⟩ := hc.zero t (a := g U b) (by rw [hg,e,map_zero])
      obtain ⟨b',eb⟩ := hr p b
      obtain ⟨a,rfl⟩ := (ex V b').mp (hc.ext (fun y u => by rw [hg,eb,map_zero,← hg,d]))
      rw [← eb,hf] at e
      obtain ⟨D,w,q,rfl,s⟩ := ha.zero v ((hi x) (e.trans (map_zero _).symm))
      exact ⟨D,w,q ≫ p,comp_res p q w,fun y u => by rw [comp_res,← eb,hf,s,map_zero]⟩

  let F := assocHom ha.toStalks hs i (fun U a => ⟨_,hf U a⟩)
  let G := assocHom hs hc.toStalks j (fun U b => ⟨_,hg U b⟩)
  refine ⟨hs,fun U => ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro b e
    have k (x : X.GeomPt) (t : x.Lift U.pt.hom) : B.germ t b = 0 :=
      congrArg (·.app x t) e
    obtain ⟨a,rfl⟩ := (ex _ b).mp (hc.ext (fun x t => by rw [hg,k,map_zero,map_zero]))
    have : a = 0 := ha.ext fun x t => hi x (by rw [← hf,k,map_zero,map_zero])
    rw [this,map_zero]
  · intro s
    obtain ⟨c,e⟩ := (hc.good_iff (fun x t => j x (s.app x t))).mp (G.map s.good)
    obtain ⟨b,rfl⟩ := surj U c
    choose a ha' using (fun (x : X.GeomPt) (t : x.Lift U.pt.hom) =>
      (exs x (s.app x t - B.germ t b)).mp (by rw [map_sub,← e,hg,sub_self]))
    obtain ⟨r,er⟩ := (ha.good_iff a).mp (F.map.reflect hi
      ((s.good.sub (good_showOn hs b)).congr fun x t => (ha' x t).symm))
    refine ⟨f U r + b,Sheets.Hom.ext (funext fun x => funext fun t => ?_)⟩
    rw [sectionMap_app,map_add,hf,er,ha',sub_add_cancel]

/-- Validity and the associated sheaf, given an existing candidate model. -/
lemma valid_of_equiv (B : AbSh (EtSite X)) (e : ∀ x, A.stalk x ≃+ B.stalk x)
    (f : ∀ U : EtAff X, A.obj U ≃+ B.Sec U.chart)
    (h : ∀ U a x t, (f U a).app x t = e x (A.germ t a)) :
    ∃ ha : A.Valid, (A.ab ha).sheets.Map B.sheets (fun x => e x) := by
  have hs : A.Stalks := by
    constructor
    · intro U V i a
      obtain ⟨b,k⟩ := (f V).surjective ((f U a).res i)
      exact ⟨b, fun x t => (e x).injective (by rw [← h,← h,k]; rfl)⟩
    · intro x r
      obtain ⟨W,t,s,hs,k⟩ := B.sheets.exists_good (e x r)
      obtain ⟨U,v,i,rfl⟩ := EtAff.dense t
      obtain ⟨a,l⟩ := (f U).surjective (B.sheets.mkSec _ (hs.res i))
      exact ⟨U,v,a,(e x).injective (by rw [← h,l]; exact k)⟩
    · intro U x t a k
      obtain ⟨W,w,i,rfl,d⟩ := B.sheets.local_eq (f U a).good (B.sheets.good_zero _) t
        (by rw [h,k,map_zero]; rfl)
      obtain ⟨V,v,j,rfl⟩ := EtAff.dense w
      exact ⟨V,v,j ≫ i,comp_res i j v,fun y u => (e y).injective (by
        rw [map_zero,← h,comp_res i j u]; exact d y (OverPoint.Lift.res (U := V.chart) u j))⟩
  have hm : (sheets hs).Map B.sheets (fun x => e x) := by
    apply Sheets.map_of_enough_germs
    intro x r
    obtain ⟨U,t,a,k⟩ := hs.lift r
    exact ⟨U.chart,t,A.showOn _ a,k,good_showOn hs a,(f U a).good.congr (h U a)⟩
  refine ⟨⟨hs,fun U => ⟨?_, ?_⟩⟩,hm⟩
  · intro a b k
    refine (f U).injective (Sheets.Hom.ext (funext fun x => funext fun t => ?_))
    rw [h,h, ←sectionMap_app hs, ←sectionMap_app hs,k]
  · intro s
    obtain ⟨a,k⟩ := (f U).surjective (B.sheets.mkSec _ (hm s.good))
    refine ⟨a,Sheets.Hom.ext (funext fun x => funext fun t => (e x).injective ?_)⟩
    rw [sectionMap_app, ← h,k]
    rfl

end EtPre
end OAI.AlgebraicGeometry.FunctionFieldBSD
