module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Pro
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Contraction

/-!
Observables on the bounded topos at a full test of one side.
Transformations between such observables and their traces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Opposite Ambient Limits Function

abbrev Baff (s : Size) (k : Type) [CommRing k] :=
  ObjectProperty.FullSubcategory (fun A : Aff k => s.ok A)

variable {s : Size} {k l : Type} [Field k] [Field l] {C : Type 2} [Category.{1} C]

def retag (s : Size) (e : Retag l k) : Baff s l ⥤ Baff s k where
  obj A := ⟨e.obj A.obj, A.property⟩
  map f := ⟨e.map f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev foot {D : Display l} (e : Retag l k) (A : (small s D).Test) : Baff s k :=
  ⟨e.obj A.base, A.data.property⟩

abbrev footMap {D : Display l} (e : Retag l k)
    {A B : (small s D).Test} (f : A ⟶ B) : foot e A ⟶ foot e B :=
  ⟨e.map (baseMap f)⟩

/-- A side of a comparison: a small-site lens and common affine coordinates.
The site presentation comes with the refinement and dilation axioms. -/
structure Side (F : Baff s k ⥤ C) where
  field : Type
  [inst : Field field]
  D : Display field
  [site : IsSite D]
  [refines : Refines s D]
  d : Dilates s D
  e : Retag field k
  L : Lens (small s D) C
  port (A) : L.obj A ⟶ F.obj (foot e A)
  nat {A B} (f : A ⟶ B) :
    L.map f ≫ port B = port A ≫ F.map (footMap e f)
  coord {A T} : Bijective (fun p : foot e A ⟶ T => port A ≫ F.map p)
  square {A B} {f : A ⟶ B} (h : Cartesian (valMap f)) :
    IsPullback (L.map f) (port A) (port B) (F.map (footMap e f))

attribute [instance] Side.inst Side.site Side.refines

variable {F : Baff s k ⥤ C}

/-- Coordinates of an observable. -/
structure Grid (F : Baff s k ⥤ C) where
  base : Aff k
  H : C ⥤ Type 1
  [lex : PreservesFiniteLimits H]
  read {T} : H.obj (F.obj T) → (base ⟶ T.obj)
  bij {T} : Bijective (@read T)
  nat {T U} (f : T ⟶ U) (x) : read (H.map (F.map f) x) = read x ≫ f.hom

attribute [instance] Grid.lex

/-- A pro-arrow respecting coordinates. -/
@[ext]
structure Wire (G K : Grid F) where
  path : G.base ⟶ K.base
  push : K.H ⟶ G.H
  over {T} (x : K.H.obj (F.obj T)) :
    G.read (push.app _ x) = path ≫ K.read x

def Wire.id (G : Grid F) : Wire G G where
  path := 𝟙 _
  push := 𝟙 _
  over _ := (Category.id_comp _).symm

def Wire.comp {G K M : Grid F} (a : Wire G K) (b : Wire K M) : Wire G M where
  path := a.path ≫ b.path
  push := b.push ≫ a.push
  over x := by
    change G.read (a.push.app _ (b.push.app _ x)) = _
    rw [a.over,b.over,Category.assoc]

namespace Side

variable (r : Side F)

abbrev base (X : r.D.Test) := r.e.obj X.base

abbrev path {X Y : r.D.Test} (f : X ⟶ Y) : r.base X ⟶ r.base Y :=
  r.e.map (baseMap f)

abbrev H := Scope.atTest r.L

variable {X Y : r.D.Test} {A B : (small s r.D).Test} {T : Baff s k}

@[simp] lemma path_id (X) : r.path (𝟙 X) = 𝟙 _ := by simp [path]

@[simp] lemma path_comp {Z} (f : X ⟶ Y) (g : Y ⟶ Z) :
    r.path (f ≫ g) = r.path f ≫ r.path g := by simp [path]

def index : (foot r.e A ⟶ T) ≃ (r.L.obj A ⟶ F.obj T) :=
  Equiv.ofBijective _ r.coord

lemma index_pull (b : A ⟶ B) (p : foot r.e B ⟶ T) :
    r.index (footMap r.e b ≫ p) = r.L.map b ≫ r.index p := by
  change r.port _ ≫ F.map _ = _ ≫ r.port _ ≫ F.map _
  rw [Functor.map_comp, ← Category.assoc, ← r.nat,Category.assoc]

lemma affine_rep (x : (r.H X).obj (F.obj T)) :
    ∃ (A : (small s r.D).Test) (a : X ⟶ val A) (p : foot r.e A ⟶ T),
      Scope.mk r.L a (r.index p) = x := by
  obtain ⟨A,a,u,rfl⟩ := Scope.rep r.L x
  obtain ⟨p,rfl⟩ := r.index.surjective u
  exact ⟨_,_,_,rfl⟩

lemma read_exists (X : r.D.Test) (T : Baff s k) :
    ∃ R : (r.H X).obj (F.obj T) → (r.base X ⟶ T.obj), ∀ ⦃A⦄ (a : X ⟶ val A) x,
      R (Scope.mk r.L a x) = r.path a ≫ (r.index.symm x).hom := by
  refine germ_desc (r.L.test _) _ ?_
  intro A B a b x
  obtain ⟨p,rfl⟩ := r.index.surjective x
  change _ = r.path a ≫ (r.index.symm (r.L.map b ≫ r.index p)).hom
  rw [← index_pull,Equiv.symm_apply_apply,Equiv.symm_apply_apply,path_comp,Category.assoc]; rfl

def read := (r.read_exists X T).choose

lemma read_mk (a : X ⟶ val A) (p : foot r.e A ⟶ T) :
    r.read (Scope.mk r.L a (r.index p)) = r.path a ≫ p.hom := by
  rw [read,(r.read_exists X T).choose_spec,Equiv.symm_apply_apply]

lemma read_inj : Injective (r.read (X := X) (T := T)) := by
  intro x y h
  obtain ⟨A,a,p,rfl⟩ := r.affine_rep x
  obtain ⟨B,b,q,rfl⟩ := r.affine_rep y
  obtain ⟨_,c,i,j,_,t,rfl,rfl⟩ := r.d.pair a b
  rw [Scope.mk_move,Scope.mk_move, ← r.index_pull,← r.index_pull] at h ⊢
  rw [read_mk,read_mk] at h
  have : Epi (r.path c) := Size.epi t.injective
  rw [cancel_epi] at h
  rw [ObjectProperty.hom_ext _ h]

lemma read_surj : Surjective (r.read (X := X) (T := T)) := by
  obtain ⟨T,h⟩ := T
  obtain ⟨T,rfl⟩ := r.e.obj_bijective.2 T
  intro p
  obtain ⟨_,g,_⟩ := r.d.hit X
  obtain ⟨_,a,_,q,_,_,_,e⟩ := r.d.reach _ g (r.e.pull p) h
  exact ⟨_, (r.read_mk (T := ⟨_,h⟩) a ⟨r.e.map q⟩).trans (congrArg r.e.map e)⟩

def grid (X : r.D.Test) : Grid F where
  base := r.base X
  H := r.H X
  read := r.read
  bij := ⟨r.read_inj, r.read_surj⟩
  nat f x := by
    obtain ⟨A,a,p,rfl⟩ := r.affine_rep x
    have w : r.index p ≫ F.map f = r.index (p ≫ f) := by
      change (r.port _ ≫ _) ≫ _ = r.port _ ≫ F.map _
      rw [Category.assoc,Functor.map_comp]
    rw [Scope.mk_map,w,read_mk,read_mk,Category.assoc]; rfl

def wire (f : X ⟶ Y) : Wire (r.grid X) (r.grid Y) where
  path := r.path f
  push := Functor.whiskerLeft _ ((evaluation _ _).map f.op)
  over x := by
    obtain ⟨A,a,p,rfl⟩ := r.affine_rep x
    have w := germ_comp (r.L.test _) f a (r.index p)
    exact (congrArg r.read w).symm.trans (by
      change r.read (Scope.mk _ _ _) = _ ≫ r.read _
      rw [read_mk,read_mk,path_comp,Category.assoc])

lemma wire_id (X) : r.wire (𝟙 X) = Wire.id _ := by
  apply Wire.ext (r.path_id X)
  ext U x
  exact Functor.map_id_apply ((Scope.pre r.L).obj U) _ x

lemma wire_comp {Z} (f : X ⟶ Y) (g : Y ⟶ Z) :
    r.wire (f ≫ g) = (r.wire f).comp (r.wire g) := by
  apply Wire.ext (r.path_comp f g)
  ext U x
  exact Functor.map_comp_apply ((Scope.pre r.L).obj U) g.op f.op x

variable {G : Grid F}

def trace (u : Wire G (r.grid X)) (a : X ⟶ val A) : G.H.obj (r.L.obj A) :=
  u.push.app _ (Scope.root r.L a)

lemma trace_over (u : Wire G (r.grid X)) (a : X ⟶ val A) :
    G.read (G.H.map (r.port A) (r.trace u a)) = u.path ≫ r.path a := by
  erw [trace, ← NatTrans.naturality_apply, u.over]
  change _ ≫ r.read ((Scope.atTest _ _).map _ _) = _
  have e : r.port A = r.index (𝟙 _) := by
    change r.port A = _ ≫ F.map (𝟙 _); simp
  rw [Scope.root_map,e,read_mk]
  simp
  rfl

lemma trace_move (u : Wire G (r.grid X)) (a : X ⟶ val A) (b : A ⟶ B) :
    G.H.map (r.L.map b) (r.trace u a) = r.trace u (a ≫ valMap b) := by
  erw [trace,trace,← NatTrans.naturality_apply,Scope.root_move]; rfl

lemma trace_comp {K : Grid F} (v : Wire K G) (u : Wire G (r.grid X)) (a : X ⟶ val A) :
    r.trace (v.comp u) a = v.push.app _ (r.trace u a) := rfl

lemma trace_wire (f : X ⟶ Y) (a : Y ⟶ val A) :
    r.trace (r.wire f) a = Scope.root r.L (f ≫ a) :=
  (germ_comp _ _ _ _).symm

lemma trace_wire_comp (u : Wire G (r.grid X)) (f : X ⟶ Y) (a : Y ⟶ val A) :
    r.trace (u.comp (r.wire f)) a = r.trace u (f ≫ a) := by
  rw [trace_comp,trace_wire]; rfl

/-- A wire is determined by path and trace at any one good arrow.
Every trace over that path is possible. -/
lemma trace_spec {u : X ⟶ val A} (hu : r.d.good u) (p : G.base ⟶ r.base X)
    (y : G.H.obj (r.L.obj A))
    (hy : G.read (G.H.map (r.port A) y) = p ≫ r.path u) :
    ∃! w : Wire G (r.grid X), w.path = p ∧ r.trace w u = y := by
  let P {B} (a : X ⟶ val B) (x) := G.read (G.H.map (r.port B) x) = p ≫ r.path a
  have push {B Z} {a : X ⟶ val B} (b : B ⟶ Z) {x} (h : P a x) :
      P (a ≫ valMap b) (G.H.map (r.L.map b) x) := by
    unfold P at *
    rw [← G.H.map_comp_apply, r.nat, G.H.map_comp_apply,G.nat,h,path_comp,
      Category.assoc]; rfl
  have pull {B Z} (a : X ⟶ val B) (b : B ⟶ Z) (h : r.d.good (valMap b))
      {x} (hx : P (a ≫ valMap b) x) :
      ∃! t, P a t ∧ G.H.map (r.L.map b) t = x := by
    have sq := (r.square (r.d.cartesian h)).map G.H
    obtain ⟨q,e⟩ := (G.bij (T := foot r.e B)).2 (p ≫ r.path a)
    unfold P at *
    obtain ⟨t,f,g⟩ := Types.exists_of_isPullback sq x q
      (G.bij.1 (by rw [hx,path_comp,G.nat,e,Category.assoc]; rfl))
    have j : G.read (G.H.map (r.port B) t) = p ≫ r.path a := by rw [g,e]
    exact ⟨t,⟨j,f⟩, fun _ h => Types.ext_of_isPullback sq
      (h.2.trans f.symm) (G.bij.1 (h.1.trans j.symm))⟩
  obtain ⟨z,⟨zp,zn,zu⟩,uniq⟩ :=
    r.d.cone (r.L.toFunctor ⋙ G.H) (@P) @push @pull u hu y hy
  obtain ⟨v,hv⟩ := Scope.desc r.L (H := G.H) z zn
  have over {T} (x : (r.H X).obj (F.obj T)) :
      G.read (v.app _ x) = p ≫ r.read x := by
    obtain ⟨B,a,b,rfl⟩ := r.affine_rep x
    rw [Scope.app_mk,hv,read_mk]
    change G.read (G.H.map (r.port B ≫ F.map b) _) = _
    rw [Functor.map_comp_apply,G.nat,zp a,Category.assoc]
  refine ⟨⟨p,v,over⟩,⟨rfl,(hv u).trans zu⟩, ?_⟩
  rintro w ⟨hw,t⟩
  have eq := uniq (fun _ a => r.trace w a)
    ⟨fun _ a => (r.trace_over w a).trans (by rw [hw]; rfl), fun _ _ a b => r.trace_move w a b,t⟩
  apply Wire.ext hw
  exact Scope.ext r.L (fun _ a => show r.trace w a = v.app _ _ by rw [hv]; exact congrFun (congrFun eq _) a)

lemma trace_ext {u : X ⟶ val A} (hu : r.d.good u)
    {w v : Wire G (r.grid X)} (hp : w.path = v.path) (t : r.trace w u = r.trace v u) :
    w = v :=
  (r.trace_spec hu _ _ (r.trace_over v u)).unique ⟨hp,t⟩ ⟨rfl,rfl⟩

instance small_wire (G : Grid F) (X) : Small.{1} (Wire G (r.grid X)) := by
  obtain ⟨_,u,h,_⟩ := r.d.hit X
  exact small_of_injective (f := fun w => (w.path, r.trace w u)) (by
    intro w v e; exact r.trace_ext h (congrArg Prod.fst e) (congrArg Prod.snd e))

end Side
end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
