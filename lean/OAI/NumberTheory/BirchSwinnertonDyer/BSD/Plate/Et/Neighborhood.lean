module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Flood

/-!
Étale neighborhoods
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory
namespace BSD.Plate.Et

variable {R K : Type} [CommRing R] [CommRing K]
variable {X Y Z W : QP R} {σ : R →+* K}
variable {x : X.space.pt σ} {y : Y.space.pt σ} {z : Z.space.pt σ}

/-- Pointed étale neighborhood. -/
structure NB (x : X.space.pt σ) where
  dom : QP R
  π : dom ⟶ X
  pt : dom.space.pt σ
  maps : π.hom.app σ pt = x
  et : Etale π.hom.scheme.left

namespace NB

attribute [instance] et

abbrev ET (f : X ⟶ Y) := Etale f.hom.scheme.left

lemma et_id (X : QP R) : ET (𝟙 X) := inferInstance

lemma et_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : ET f) (hg : ET g) : ET (f ≫ g) := by
  rw [ET, QP.comp_hom, Sch.scheme_comp, Over.comp_left]
  infer_instance

lemma et_of_comp {f : X ⟶ Y} {g : Y ⟶ Z} (h : ET (f ≫ g)) (hg : ET g) : ET f := by
  rw [ET, QP.comp_hom, Sch.scheme_comp, Over.comp_left] at h
  exact Etale.of_comp _ g.hom.scheme.left

@[instance_reducible]
def top (x : X.space.pt σ) : NB x := ⟨X, 𝟙 X, x, rfl, et_id X⟩

@[ext]
structure Hom (i j : NB x) where
  arrow : i.dom ⟶ j.dom
  comm : arrow ≫ j.π = i.π
  maps : arrow.hom.app σ i.pt = j.pt

instance : Category (NB x) where
  Hom := Hom
  id _ := ⟨𝟙 _, rfl, rfl⟩
  comp f g := ⟨f.arrow ≫ g.arrow, by rw [Category.assoc, g.comm, f.comm],
    by rw [QP.comp_hom, Sch.comp_app, f.maps, g.maps]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {i j : NB x}

instance (f : i ⟶ j) : Etale f.arrow.hom.scheme.left :=
  et_of_comp (by rw [f.comm]; exact i.et) j.et

@[instance_reducible]
def forget (x : X.space.pt σ) : NB x ⥤ QP R where
  obj := dom
  map := Hom.arrow


@[instance_reducible]
def join (i : NB x) (k : NB i.pt) : NB x :=
  ⟨k.dom, k.π ≫ i.π, k.pt, by rw [QP.comp_hom, Sch.comp_app, k.maps, i.maps], et_comp k.et i.et⟩

@[instance_reducible]
def drop (i : NB x) (k : NB i.pt) : i.join k ⟶ i := ⟨k.π, rfl, k.maps⟩

lemma exists_lift (f : X ⟶ Y) (h : f.hom.app σ x = y) (i : NB y) :
    ∃ (j : NB x) (a : j.dom ⟶ i.dom), a ≫ i.π = j.π ≫ f ∧ a.hom.app σ j.pt = i.pt := by
  have s := QP.fiberSmooth i.π f inferInstance
  have pb := QP.fiberSquare s
  let j : NB x := ⟨_, QP.fiberSnd s, ⟨(i.pt,x), i.maps.trans h.symm⟩, rfl,
    pb.prop @Etale i.et⟩
  exact ⟨j, QP.fiberFst s, pb.comm, rfl⟩


lemma exists_equalize (p : Y ⟶ Z) (hp : ET p) (a b : X ⟶ Y)
    (h : a ≫ p = b ≫ p) (h' : a.hom.app σ x = b.hom.app σ x) :
    ∃ i : NB x, i.π ≫ a = i.π ≫ b := by
  have s := QP.fiberSmooth p p inferInstance
  have pb := QP.fiberSquare s
  let d := QP.fiberLift s (𝟙 Y) (𝟙 Y) (by rfl)
  have ed : ET d :=
    et_of_comp (et_id Y) (pb.prop @Etale hp)
  let f := QP.fiberLift s a b h
  let i : NB (f.hom.app σ x) :=
    ⟨Y,d,a.hom.app σ x,Subtype.ext <| Prod.ext rfl h',ed⟩
  obtain ⟨j,c,hc,-⟩ := exists_lift f rfl i
  refine ⟨j, Eq.trans (b := c) ?_ ?_⟩
  · exact congrArg (· ≫ QP.fiberFst s) hc.symm
  · exact congrArg (· ≫ QP.fiberSnd s) hc

lemma common (i j : NB x) : ∃ (k : NB x) (_ : k ⟶ i), Nonempty (k ⟶ j) := by
  obtain ⟨k,a,h₁,h₂⟩ := exists_lift i.π i.maps j
  exact ⟨i.join k, i.drop k, ⟨a,h₁,h₂⟩⟩


instance : IsCofiltered (NB x) where
  cone_objs i j := by obtain ⟨k,f,⟨g⟩⟩ := common i j; exact ⟨k,f,g,trivial⟩
  cone_maps {i j} f g := by
    obtain ⟨k,h⟩ := exists_equalize j.π j.et f.arrow g.arrow
      (f.comm.trans g.comm.symm) (f.maps.trans g.maps.symm)
    exact ⟨i.join k, i.drop k, Hom.ext h⟩
  nonempty := ⟨top x⟩


structure Code (R : Type) [CommRing R] where
  n : ℕ
  I : Ideal (MvPolynomial (Fin n) R)
  smooth : (algebraMap R (MvPolynomial (Fin n) R ⧸ I)).Smooth

@[instance_reducible]
def model (c : Code R) := QP.spec _ c.smooth

private theorem isoSpec {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (s : (algebraMap R A).Smooth) (t : (algebraMap R B).Smooth) :
    Nonempty (QP.spec _ t ≅ QP.spec _ s) := by
  refine ⟨QP.isoMk ⟨Sch.specMap e (by ext r; exact e.commutes r),
    Sch.specMap e.symm (by ext r; exact e.symm.commutes r), ?_, ?_⟩⟩
  · ext S _ f x
    exact Subtype.ext (RingHom.ext fun b => congrArg x.val (e.apply_symm_apply b))
  · ext S _ f x
    exact Subtype.ext (RingHom.ext fun a => congrArg x.val (e.symm_apply_apply a))


theorem model_iso {A : Type} [CommRing A] (a : R →+* A) (s : a.Smooth) :
    ∃ c : Code R, Nonempty (model c ≅ QP.spec a s) := by
  let := a.toAlgebra
  have : Algebra.Smooth R A := s
  obtain ⟨n,f,h⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial''
    (R := R) (S := A)).mp inferInstance
  let e := (Ideal.quotientKerAlgEquivOfSurjective h).symm
  have t : (algebraMap R (MvPolynomial (Fin n) R ⧸ RingHom.ker f)).Smooth :=
    RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_equiv e)
  exact ⟨⟨n,_,t⟩, isoSpec e s t⟩


variable [IsLocalRing K]

theorem exists_model (x : X.space.pt σ) :
    ∃ (c : Code R) (p : model c ⟶ X), ET p ∧ ∃ t, p.hom.app σ t = x := by
  obtain ⟨v,hv⟩ := X.space.exists_affChart_contains x
  obtain ⟨y,hy⟩ := (v.contains_iff_range x).mp hv
  obtain ⟨c,⟨e⟩⟩ := model_iso _ v.smooth
  refine ⟨c,e.hom ≫ X.chartι v, et_comp inferInstance inferInstance, e.inv.hom.app σ y, ?_⟩
  rw [QP.comp_hom, Sch.comp_app, ← Sch.comp_app _ _ _ y, ← QP.comp_hom, e.inv_hom_id]
  exact hy

theorem exists_sink (T : Theory (NB x)) : Nonempty T.Sink := by
  let I := Σ c : Code R, Σ p : model c ⟶ X, {t // p.hom.app σ t = x ∧ ET p}
  let src : I → NB x := fun ⟨c,p,t,h,s⟩ => ⟨model c, p, t, h, s⟩
  apply T.nonempty_sink src
  intro j
  obtain ⟨c,p,s,t,h⟩ := exists_model j.pt
  have ht : (p ≫ j.π).hom.app σ t = x := by rw [QP.comp_hom, Sch.comp_app,h,j.maps]
  exact ⟨⟨c,p ≫ j.π,t,ht,et_comp s j.et⟩, ⟨p,rfl,h⟩⟩

end NB

open NB

variable [IsLocalRing K]
variable (T : Theory (QP R))

def sink (x : X.space.pt σ) : (T.pre (forget x)).Sink :=
  (NB.exists_sink _).some

/-- Stalk of T in the étale topology. -/
@[instance_reducible]
def stalk (x : X.space.pt σ) : DG := (sink T x).obj

@[instance_reducible]
def germ (i : NB x) : (T.obj i.dom).Hom (stalk T x) :=
  (sink T x).ι i

theorem germ_surj (t : stalk T x) : ∃ i a, germ T i a = t :=
  (sink T x).surj t

theorem germ_pull {i j : NB x} (f : i ⟶ j) (a) :
    germ T i (T.pull f.arrow a) = germ T j a :=
  (sink T x).ι_pull f a

private theorem germ_eq_same (f : X ⟶ Y)
    (i : NB x) (k : NB y) (a b : i.dom ⟶ k.dom)
    (ha : a ≫ k.π = i.π ≫ f) (hb : b ≫ k.π = i.π ≫ f)
    (ha' : a.hom.app σ i.pt = k.pt) (hb' : b.hom.app σ i.pt = k.pt) (t) :
    germ T i (T.pull a t) = germ T i (T.pull b t) := by
  obtain ⟨j,e⟩ := exists_equalize k.π k.et a b (ha.trans hb.symm) (ha'.trans hb'.symm)
  rw [← germ_pull T (i.drop j), ← germ_pull T (i.drop j) (T.pull b t),
    ← T.pull_comp, ← T.pull_comp]
  exact congrArg (fun u => germ T (i.join j) (T.pull u t)) e


private theorem germ_eq (f : X ⟶ Y)
    (i j : NB x) (k : NB y) (a : i.dom ⟶ k.dom) (b : j.dom ⟶ k.dom)
    (ha : a ≫ k.π = i.π ≫ f) (hb : b ≫ k.π = j.π ≫ f)
    (ha' : a.hom.app σ i.pt = k.pt) (hb' : b.hom.app σ j.pt = k.pt) (t) :
    germ T i (T.pull a t) = germ T j (T.pull b t) := by
  obtain ⟨l,u,⟨v⟩⟩ := common i j
  rw [← germ_pull T u, ← germ_pull T v, ← T.pull_comp, ← T.pull_comp]
  exact germ_eq_same T f _ _ _ _
    (by rw [Category.assoc,ha,← Category.assoc,u.comm])
    (by rw [Category.assoc,hb,← Category.assoc,v.comm])
    (by rw [QP.comp_hom,Sch.comp_app,u.maps,ha'])
    (by rw [QP.comp_hom,Sch.comp_app,v.maps,hb']) t

theorem exists_map (f : X ⟶ Y) (h : f.hom.app σ x = y) :
    ∃ φ : (stalk T y).Hom (stalk T x),
      ∀ (i : NB x) (j : NB y) (u : i.dom ⟶ j.dom),
      u ≫ j.π = i.π ≫ f → u.hom.app σ i.pt = j.pt →
      ∀ t, φ (germ T j t) = germ T i (T.pull u t) := by
  choose k a ha ha' using exists_lift f h
  let p (j) := (germ T (k j)).comp (T.pull (a j))
  have hp {i j : NB y} (b : i ⟶ j) (t) : p i (T.pull b.arrow t) = p j t := by
    change germ T (k i) (T.pull (a i) _) = _
    rw [← T.pull_comp]
    exact germ_eq T f _ _ j _ _
      (by rw [Category.assoc,b.comm,ha]) (ha j)
      (by rw [QP.comp_hom,Sch.comp_app,ha',b.maps]) (ha' j) t
  refine ⟨(sink T y).desc p hp, fun i j u hu hu' t => ?_⟩
  exact ((sink T y).desc_apply p hp j t).trans
    (germ_eq T f (k j) i j _ _ (ha j) hu (ha' j) hu' t)

/-- Pullback of stalks along a pointed morphism. -/
def stalkPull (f : X ⟶ Y) (h : f.hom.app σ x = y) :
    (stalk T y).Hom (stalk T x) :=
  (exists_map T f h).choose

theorem pull_germ (f : X ⟶ Y) (h : f.hom.app σ x = y)
    (i : NB x) (j : NB y) (u : i.dom ⟶ j.dom)
    (hu : u ≫ j.π = i.π ≫ f) (hu' : u.hom.app σ i.pt = j.pt) (t) :
    stalkPull T f h (germ T j t) = germ T i (T.pull u t) :=
  (exists_map T f h).choose_spec i j u hu hu' t

theorem pull_id (a : stalk T x) :
    stalkPull T (𝟙 X) rfl a = a := by
  obtain ⟨i,t,rfl⟩ := germ_surj T a
  exact (pull_germ T (𝟙 X) rfl i i (𝟙 _) rfl rfl t).trans
    (congrArg (germ T i) (T.pull_id i.dom t))


theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : f.hom.app σ x = y) (hg : g.hom.app σ y = z)
    (h : (f ≫ g).hom.app σ x = z) (a) :
    stalkPull T (f ≫ g) h a = stalkPull T f hf (stalkPull T g hg a) := by
  obtain ⟨k,t,rfl⟩ := germ_surj T a
  obtain ⟨j,v,hv,hv'⟩ := exists_lift g hg k
  obtain ⟨i,u,hu,hu'⟩ := exists_lift f hf j
  rw [pull_germ T g _ _ _ _ hv hv', pull_germ T f _ _ _ _ hu hu', ← T.pull_comp]
  exact pull_germ T _ _ _ _ _
    (by rw [Category.assoc,hv,← Category.assoc,hu,Category.assoc])
    (by rw [QP.comp_hom,Sch.comp_app,hu',hv']) t

theorem pull_bijective (f : X ⟶ Y) (h : f.hom.app σ x = y) (e : ET f) :
    Function.Bijective (stalkPull T f h) := by
  let i : NB y := ⟨X,f,x,h,e⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨j,t,rfl⟩ := germ_surj T a
    obtain ⟨k,u,hu,hu'⟩ := exists_lift f h j
    rw [pull_germ T _ _ _ _ _ hu hu'] at ha
    obtain ⟨l,v,hv⟩ := (sink T x).detect _ ha
    change T.pull v.arrow (T.pull u t) = 0 at hv
    rw [← T.pull_comp] at hv
    let w : i.join l ⟶ j := ⟨v.arrow ≫ u,
      by rw [Category.assoc,hu,← Category.assoc,v.comm]; rfl,
      by rw [QP.comp_hom,Sch.comp_app]; exact (congrArg _ v.maps).trans hu'⟩
    change T.pull w.arrow t = 0 at hv
    rw [← germ_pull T w, hv, map_zero]
  · intro a
    obtain ⟨j,t,rfl⟩ := germ_surj T a
    refine ⟨germ T (i.join j) t, ?_⟩
    exact (pull_germ T f h j (i.join j) (𝟙 _) rfl rfl t).trans
      (congrArg (germ T j) (T.pull_id j.dom t))

/-- Restriction from T(X) to stalk. -/
@[instance_reducible]
def res (x : X.space.pt σ) : (T.obj X).Hom (stalk T x) :=
  germ T (NB.top x)

theorem pull_res (f : X ⟶ Y) (h : f.hom.app σ x = y) (a) :
    stalkPull T f h (res T y a) = res T x (T.pull f a) :=
  pull_germ T f h (NB.top x) (NB.top y) f rfl h a

theorem pull_germ_self (i : NB x) (a) :
    stalkPull T i.π i.maps (germ T i a) = res T i.pt a :=
  (pull_germ T i.π i.maps (NB.top i.pt) i (𝟙 _) rfl rfl a).trans
    (congrArg (res T i.pt) (T.pull_id i.dom a))


variable {T} {U V : Theory (QP R)} {n : ℤ}

@[instance_reducible]
def stalkMap (u : T.Hom U n) (x : X.space.pt σ) :
    (stalk T x).Hom (stalk U x) n :=
  (sink T x).map (sink U x) (u.pre _)

theorem map_germ (u : T.Hom U n) (i : NB x) (t) :
    stalkMap u x (germ T i t) = germ U i (u.app _ t) :=
  (sink T x).map_apply (sink U x) (u.pre _) i t

theorem map_res (u : T.Hom U n) (x : X.space.pt σ) (t) :
    stalkMap u x (res T x t) = res U x (u.app _ t) :=
  map_germ u (top x) t

theorem map_pull (u : T.Hom U n) (f : X ⟶ Y) (h : f.hom.app σ x = y) (t) :
    stalkMap u x (stalkPull T f h t) = stalkPull U f h (stalkMap u y t) := by
  obtain ⟨j,a,rfl⟩ := germ_surj T t
  obtain ⟨i,g,hg,hg'⟩ := exists_lift f h j
  rw [pull_germ T _ _ _ _ _ hg hg', map_germ, map_germ,
    pull_germ U _ _ _ _ _ hg hg', u.natural]

@[instance_reducible]
def stalkPair (p : T.Pair U V) (x : X.space.pt σ) :
    (stalk T x).Pair (stalk U x) (stalk V x) :=
  (sink T x).pair (sink U x) (sink V x) (p.pre _)


theorem pair_germ (p : T.Pair U V) (i : NB x) (t s) :
    stalkPair p x (germ T i t) (germ U i s) = germ V i (p.app _ t s) :=
  (sink T x).pair_apply (sink U x) (sink V x) (p.pre _) i t s

theorem pair_res (p : T.Pair U V) (x : X.space.pt σ) (t s) :
    stalkPair p x (res T x t) (res U x s) = res V x (p.app _ t s) :=
  pair_germ p (top x) t s

theorem germ_surj₂ (t : stalk T x) (s : stalk U x) :
    ∃ i a b, germ T i a = t ∧ germ U i b = s :=
  (sink T x).surj₂ (sink U x) t s

theorem pair_pull (p : T.Pair U V) (f : X ⟶ Y) (h : f.hom.app σ x = y) (t s) :
    stalkPair p x (stalkPull T f h t) (stalkPull U f h s) =
    stalkPull V f h (stalkPair p y t s) := by
  obtain ⟨j,a,b,rfl,rfl⟩ := germ_surj₂ t s
  obtain ⟨i,g,hg,hg'⟩ := exists_lift f h j
  rw [pull_germ T _ _ _ _ _ hg hg', pull_germ U _ _ _ _ _ hg hg',
    pair_germ, pair_germ, pull_germ V _ _ _ _ _ hg hg', p.natural]

end BSD.Plate.Et

end OAI.NumberTheory.BirchSwinnertonDyer
