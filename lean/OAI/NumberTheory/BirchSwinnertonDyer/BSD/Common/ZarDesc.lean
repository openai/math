module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-!
## Zariski descent for functors of points

We use partial families: compatible choices of at most one value on each
ring, given on a Zariski cover.
-/

open AlgebraicGeometry CategoryTheory

variable {R : Type} [CommRing R] {S T U : Test R}

namespace Test

abbrev sp (S : Test R) := Spec (CommRingCat.of S)
abbrev Hom.sp (i : S ⟶ T) : T.sp ⟶ S.sp := spMap i.φ

lemma comp_sp (i : S ⟶ T) (j : T ⟶ U) : (i ≫ j).sp = j.sp ≫ i.sp := spMap_comp ..

def Hom.Around (i : S ⟶ T) (p : S.sp) : Prop :=
  IsOpenImmersion i.sp ∧ p ∈ Set.range i.sp

end Test

namespace TestFun

variable (X : TestFun R)

structure Family (S : Test R) where
  rel {T : Test R} : (S ⟶ T) → X.pt T → Prop
  unique {T : Test R} {i : S ⟶ T} {x y} : rel i x → rel i y → x = y
  map {T U : Test R} {i : S ⟶ T} {x} : rel i x → ∀ j : T ⟶ U, rel (i ≫ j) (X.map j x)
  cover (p : S.sp) : ∃ (T : Test R) (i : S ⟶ T), i.Around p ∧ ∃ x, rel i x

def Family.Glues {X : TestFun R} (F : X.Family S) (x : X.pt S) : Prop :=
  ∀ {T : Test R} {i : S ⟶ T} {y}, F.rel i y → X.map i x = y

structure IsSheaf : Prop where
  sep {S : Test R} {x y : X.pt S} :
    (∀ p : S.sp, ∃ (T : Test R) (i : S ⟶ T), i.Around p ∧ X.map i x = X.map i y) → x = y
  glue {S : Test R} (F : X.Family S) : ∃ x, F.Glues x

/-- Local equivalence: a partial bijection effective Zariski-locally. -/
structure LocalEquiv (Y : TestFun R) where
  rel {S : Test R} : X.pt S → Y.pt S → Prop
  map {S T : Test R} {x y} : rel x y → ∀ i : S ⟶ T, rel (X.map i x) (Y.map i y)
  unique {S : Test R} {x : X.pt S} {y z} : rel x y → rel x z → y = z
  unique' {S : Test R} {x z : X.pt S} {y} : rel x y → rel z y → x = z
  cover {S : Test R} (x : X.pt S) (p : S.sp) :
    ∃ (T : Test R) (i : S ⟶ T), i.Around p ∧ ∃ y, rel (X.map i x) y
  cover' {S : Test R} (y : Y.pt S) (p : S.sp) :
    ∃ (T : Test R) (i : S ⟶ T), i.Around p ∧ ∃ x, rel x (Y.map i y)

namespace LocalEquiv

variable {X Y : TestFun R} (e : X.LocalEquiv Y)

def symm : Y.LocalEquiv X where
  rel x y := e.rel y x
  map := e.map
  unique := e.unique'
  unique' := e.unique
  cover := e.cover'
  cover' := e.cover

def family (x : X.pt S) : Y.Family S where
  rel i y := e.rel (X.map i x) y
  unique := e.unique
  map h j := X.map_map _ _ _ ▸ e.map h j
  cover := e.cover x

variable (h : Y.IsSheaf)

def val (x : X.pt S) : Y.pt S := (h.glue (e.family x)).choose

lemma map_val {x : X.pt S} {i : S ⟶ T} {y} (hr : e.rel (X.map i x) y) :
    Y.map i (e.val h x) = y := (h.glue (e.family x)).choose_spec hr

lemma val_rel {x : X.pt S} {y} (hr : e.rel x y) : e.val h x = y := by
  rw [← Y.map_id (e.val h x)]
  exact e.map_val h (by simpa)

lemma naturality (x : X.pt S) (i : S ⟶ T) :
    e.val h (X.map i x) = Y.map i (e.val h x) := by
  refine h.sep fun p => ?_
  obtain ⟨_,j,hj,y,r⟩ := e.cover (X.map i x) p
  refine ⟨_,j,hj,?_⟩
  rw [e.map_val h r, Y.map_map]
  rw [X.map_map] at r
  exact (e.map_val h r).symm

lemma left_inv (hx : X.IsSheaf) (x : X.pt S) :
    e.symm.val hx (e.val h x) = x := by
  refine hx.sep fun p => ?_
  obtain ⟨_,i,hi,y,r⟩ := e.cover x p
  refine ⟨_,i,hi,?_⟩
  rw [← naturality, e.map_val h r]
  exact e.symm.val_rel hx r

def equiv (hx : X.IsSheaf) (S : Test R) : X.pt S ≃ Y.pt S where
  toFun := e.val h
  invFun := e.symm.val hx
  left_inv := e.left_inv h hx
  right_inv := e.symm.left_inv hx h

end LocalEquiv
end TestFun

open Limits Test

namespace Test

lemma sp_over (i : S ⟶ T) : i.sp ≫ spMap S.ι = spMap T.ι := by
  rw [Hom.sp, ← spMap_comp, i.w]

lemma fork {A : Type} [CommRing A] (i : S ⟶ T) (j : S ⟶ U)
    (a : Spec (.of A) ⟶ T.sp) (b : Spec (.of A) ⟶ U.sp)
    (w : a ≫ i.sp = b ≫ j.sp) :
    ∃ (f : R →+* A) (k : T ⟶ of f) (l : U ⟶ of f),
      k.sp = a ∧ l.sp = b ∧ i ≫ k = j ≫ l := by
  obtain ⟨a,rfl⟩ : ∃ k, spMap k = a := ⟨_,spMap_spPreimage _⟩
  obtain ⟨b,rfl⟩ : ∃ l, spMap l = b := ⟨_,spMap_spPreimage _⟩
  have e : a.comp i.φ = b.comp j.φ := spMap_injective (by rw [spMap_comp,spMap_comp]; exact w)
  refine ⟨a.comp T.ι, ⟨a,rfl⟩, ⟨b,?_⟩, rfl, rfl, hom_ext e⟩
  change b.comp _ = a.comp _
  rw [← i.w, ← j.w]
  exact congrArg (·.comp S.ι) e.symm

def aroundCover {T : S.sp → Test R} (i : ∀ p, S ⟶ T p) (h : ∀ p, (i p).Around p) :
    S.sp.OpenCover :=
  Scheme.Cover.mkOfCovers S.sp (fun p => (T p).sp) (fun p => (i p).sp)
    (fun p => ⟨p,(h p).2⟩) (fun p => (h p).1)

end Test

namespace Sch

variable {X : Sch R}

lemma probe_mapT (i : S ⟶ T) (x : X.pt S.ι) :
    X.probe (X.mapT i x) = i.sp ≫ X.probe x := probe_map i.φ i.w x

lemma family_overlap (F : X.testFun.Family S)
    {i : S ⟶ T} {j : S ⟶ U} {x y}
    (hx : F.rel i x) (hy : F.rel j y) :
    pullback.fst i.sp j.sp ≫ X.probe x = pullback.snd i.sp j.sp ≫ X.probe y := by
  refine AffineDensity.ext fun z => ?_
  obtain ⟨f,k,l,hk,hl,w⟩ := Test.fork i j (z ≫ pullback.fst _ _) (z ≫ pullback.snd _ _)
    (by rw [Category.assoc,Category.assoc,pullback.condition])
  rw [← Category.assoc, ← Category.assoc, ← hk, ← hl, ← probe_mapT, ← probe_mapT]
  have h := F.map hx k
  rw [w] at h
  exact congrArg X.probe (F.unique h (F.map hy l))

theorem testFun_isSheaf (X : Sch R) : X.testFun.IsSheaf where
  sep := by
    intro S x y h
    choose T i hi e using h
    apply X.probe_injective
    refine (aroundCover i hi).hom_ext _ _ fun p => ?_
    change (i p).sp ≫ _ = (i p).sp ≫ _
    rw [← probe_mapT, ← probe_mapT]
    exact congrArg X.probe (e p)
  glue := by
    intro S F
    choose T i hi h using F.cover
    choose x hx using h
    let C := aroundCover i hi
    let g := C.glueMorphisms (fun p => X.probe (x p)) (fun p q => family_overlap F (hx p) (hx q))
    have hg (p) : (i p).sp ≫ g = X.probe (x p) := C.ι_glueMorphisms _ _ p
    have over : g ≫ X.scheme.hom = spMap S.ι := by
      refine C.hom_ext _ _ fun p => ?_
      change (i p).sp ≫ _ = (i p).sp ≫ _
      rw [← Category.assoc, hg, probe_over, sp_over]
    obtain ⟨y,e⟩ := X.exists_probe_of_over g over
    refine ⟨y,?_⟩
    intro U j z hz
    apply X.probe_injective
    change X.probe (X.mapT j y) = _
    rw [probe_mapT,e]
    refine Scheme.Cover.hom_ext (C.pullback₁ j.sp) _ _ fun p => ?_
    change pullback.fst j.sp (i p).sp ≫ _ = pullback.fst j.sp (i p).sp ≫ _
    rw [← Category.assoc,pullback.condition, Category.assoc,hg]
    exact (family_overlap F hz (hx p)).symm

end Sch

namespace Test

lemma exists_around {p : S.sp} {V : S.sp.Opens} (h : p ∈ V) :
    ∃ (T : Test R) (i : S ⟶ T), i.Around p ∧ Set.range i.sp ⊆ V := by
  obtain ⟨W,hW,hp,h⟩ := exists_isAffineOpen_mem_and_subset h
  let A := of (spPreimage hW.fromSpec)
  have e : (S.to A).sp = hW.fromSpec := spMap_spPreimage _
  have r : Set.range (S.to A).sp = W := by rw [e]; exact hW.range_fromSpec
  refine ⟨_, S.to A, ⟨?_,r.symm ▸ hp⟩, ?_⟩
  · rw [e]; exact inferInstanceAs (IsOpenImmersion hW.fromSpec)
  · rwa [r]

end Test

lemma Sch.probe_around {X : Sch R} {x : X.pt S.ι}
    {p : S.sp} {V : X.scheme.left.Opens} (h : X.probe x p ∈ V) :
    ∃ (T : Test R) (i : S ⟶ T), i.Around p ∧ Set.range (X.probe (X.mapT i x)) ⊆ V := by
  obtain ⟨_,i,hi,e⟩ := exists_around (V := X.probe x ⁻¹ᵁ V) (p := p) h
  refine ⟨_,i,hi,?_⟩
  rw [probe_mapT]
  rintro _ ⟨q,rfl⟩
  exact e ⟨q,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
