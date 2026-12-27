module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Schemes, group schemes and abelian varieties

Here `Sch R` denotes schemes over a ring R, `GS R` **commutative** group schemes over R,
and `AV K` abelian varieties over a field K.
To have strictly functorial base change (in particular avoiding transports on points,
morphisms and group structures), we work with representable functors of points on R-algebras.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

/-- Spec on a ring map. -/
def spMap (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

@[simp] lemma spMap_id : spMap (.id R) = 𝟙 _ :=
  Spec.map_id _

lemma spMap_comp (f : R →+* S) (g : S →+* T) :
    spMap (g.comp f) = spMap g ≫ spMap f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

/-- Spec S as an affine R-scheme. -/
@[instance_reducible]
def spOver (f : R →+* S) : Over (Spec (.of R)) :=
  Over.mk (spMap f)

@[instance_reducible]
def spOverMap {f : R →+* S} {g : R →+* T} (i : S →+* T)
    (h : i.comp f = g) : spOver g ⟶ spOver f :=
  Over.homMk (spMap i) ((spMap_comp f i).symm.trans (congrArg spMap h))

/-- A representation of functor-of-points data by a scheme over R.
Functoriality follows automatically from naturality. -/
structure SchemeModel
    (pt : {S : Type} → [CommRing S] → (R →+* S) → Type)
    (map : {S T : Type} → [CommRing S] → [CommRing T] → {f : R →+* S} → {g : R →+* T} →
      (i : S →+* T) → i.comp f = g → pt f → pt g) where
  obj : Over (Spec (.of R))
  equiv {S : Type} [CommRing S] (f : R →+* S) : pt f ≃ (spOver f ⟶ obj)
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (h : i.comp f = g) (x : pt f) :
    equiv g (map i h x) = spOverMap i h ≫ equiv f x

/-- Schemes over R (in functor-of-points form). -/
structure Sch (R : Type) [CommRing R] where
  pt {S : Type} [CommRing S] : (R →+* S) → Type
  map {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T} :
    (i : S →+* T) → i.comp f = g → pt f → pt g
  representable : Nonempty (SchemeModel (@pt) (@map))

/-- Commutative group schemes over R. -/
structure GS (R : Type) [CommRing R] where
  pt {S : Type} [CommRing S] : (R →+* S) → Type
  [group {S : Type} [CommRing S] (f : R →+* S) : AddCommGroup (pt f)]
  map {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T} :
    (i : S →+* T) → i.comp f = g → pt f →+ pt g
  representable : Nonempty (SchemeModel (@pt) (fun i h => map i h))

attribute [instance] GS.group

@[instance_reducible]
def GS.space (G : GS R) : Sch R where
  pt := G.pt
  map i h := G.map i h
  representable := G.representable

abbrev Sch.Model (X : Sch R) := SchemeModel (@X.pt) (@X.map)
abbrev GS.Model (G : GS R) := G.space.Model

def Sch.model (X : Sch R) : X.Model := X.representable.some
abbrev GS.model (G : GS R) := G.space.model
abbrev Sch.scheme (X : Sch R) := X.model.obj
abbrev GS.scheme (G : GS R) := G.space.scheme

def Sch.dim (X : Sch R) : ℕ := (topologicalKrullDim X.scheme.left).unbotD 0 |>.toNat
abbrev GS.dim (G : GS R) := G.space.dim

abbrev Sch.pts (X : Sch R) (S : Type) [CommRing S] [Algebra R S] := X.pt (algebraMap R S)
abbrev GS.pts (G : GS R) (S : Type) [CommRing S] [Algebra R S] := G.pt (algebraMap R S)

variable {K L : Type} [Field K] [Field L]

/-- The usual conditions on a group scheme over K to be an abelian variety. -/
class GS.IsAV (G : GS K) : Prop where
  exists_model : ∃ m : G.Model,
    Smooth m.obj.hom ∧ IsProper m.obj.hom ∧ GeometricallyIntegral m.obj.hom

/-- An abelian variety over a field. -/
structure AV (K : Type) [Field K] extends GS K where
  isAV : toGS.IsAV

attribute [instance] AV.isAV
instance : Coe (AV K) (GS K) := ⟨AV.toGS⟩

lemma Sch.map_id (X : Sch R) {f : R →+* S} (x : X.pt f) :
    X.map (.id S) (show (RingHom.id _).comp f = f from rfl) x = x := by
  apply (X.model.equiv f).injective
  rw [X.model.naturality]
  have : spOverMap (f := f) (g := f) (.id S) rfl = 𝟙 _ := by
    ext1
    exact spMap_id
  rw [this, Category.id_comp]

lemma GS.map_id (G : GS R) {f : R →+* S} (x : G.pt f) :
    G.map (g := f) (.id S) rfl x = x := G.space.map_id x

attribute [simp] Sch.map_id GS.map_id

variable {f : R →+* S} {g : R →+* T} {k : R →+* U}

lemma ringHom_triangle {i : S →+* T} {j : T →+* U}
    (hi : i.comp f = g) (hj : j.comp g = k) : (j.comp i).comp f = k := by
  subst g k
  rfl

lemma Sch.map_map (X : Sch R) (i : S →+* T) (hi : i.comp f = g)
    (j : T →+* U) (hj : j.comp g = k) (x : X.pt f) :
    X.map j hj (X.map i hi x) = X.map (j.comp i) (ringHom_triangle hi hj) x := by
  apply (X.model.equiv k).injective
  rw [X.model.naturality, X.model.naturality, X.model.naturality, ← Category.assoc]
  congr 1
  ext1
  exact (spMap_comp i j).symm

lemma GS.map_map (G : GS R) (i : S →+* T) (hi : i.comp f = g)
    (j : T →+* U) (hj : j.comp g = k) (x : G.pt f) :
    G.map j hj (G.map i hi x) = G.map (j.comp i) (ringHom_triangle hi hj) x :=
  G.space.map_map i hi j hj x

lemma right_whisker (a : R →+* S) {b : S →+* T} {c : S →+* U} {i : T →+* U}
    (h : i.comp b = c) : i.comp (b.comp a) = c.comp a := by subst c; rfl

section
set_option backward.isDefEq.respectTransparency false

def spPullEquiv (X : Over (Spec (.of R))) (a : R →+* S) (b : S →+* T) :
    (spOver (b.comp a) ⟶ X) ≃ (spOver b ⟶ (Over.pullback (spMap a)).obj X) where
  toFun u := Over.homMk (pullback.lift u.left (spMap b) ((Over.w u).trans (spMap_comp a b)))
    (pullback.lift_snd _ _ _)
  invFun u := Over.homMk (u.left ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ spMap a) (Over.w u)).trans (spMap_comp a b).symm)
  left_inv u := by ext1; exact pullback.lift_fst _ _ _
  right_inv u := by
    ext1
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w u).symm

def SchemeModel.bc
    {pt : {S : Type} → [CommRing S] → (R →+* S) → Type}
    {map : {S T : Type} → [CommRing S] → [CommRing T] → {f : R →+* S} → {g : R →+* T} →
      (i : S →+* T) → i.comp f = g → pt f → pt g}
    (m : SchemeModel (@pt) (@map)) (a : R →+* S) :
    SchemeModel (fun b => pt (b.comp a)) (fun i h => map i (right_whisker a h)) where
  obj := (Over.pullback (spMap a)).obj m.obj
  equiv b := (m.equiv (b.comp a)).trans (spPullEquiv _ a b)
  naturality {T U} _ _ {b c} i h x := by
    apply (spPullEquiv m.obj a c).symm.injective
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [m.naturality]
    ext1
    simp [spPullEquiv, spOverMap]

end

/-- Strict base change. -/
@[instance_reducible]
def Sch.bc (X : Sch R) (a : R →+* S) : Sch S where
  pt b := X.pt (b.comp a)
  map i h := X.map i (right_whisker a h)
  representable := ⟨X.model.bc a⟩

@[instance_reducible]
def GS.bc (G : GS R) (a : R →+* S) : GS S where
  pt b := G.pt (b.comp a)
  group _ := G.group _
  map i h := G.map i (right_whisker a h)
  representable := (G.space.bc a).representable

instance (G : GS K) [h : G.IsAV] (a : K →+* L) : (G.bc a).IsAV where
  exists_model := by
    obtain ⟨m, h₁, h₂, h₃⟩ := h.exists_model
    refine ⟨m.bc a, ?_⟩
    change Smooth (pullback.snd m.obj.hom (spMap a)) ∧
      IsProper (pullback.snd m.obj.hom (spMap a)) ∧
      GeometricallyIntegral (pullback.snd m.obj.hom (spMap a))
    exact ⟨by infer_instance, by infer_instance, by infer_instance⟩

@[instance_reducible]
def AV.bc (A : AV K) (a : K →+* L) : AV L where
  toGS := A.toGS.bc a
  isAV := inferInstance

namespace Sch

structure NatHom (X Y : Sch R) where
  app {S : Type} [CommRing S] (f : R →+* S) : X.pt f → Y.pt f
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (h : i.comp f = g) (x : X.pt f) :
    app g (X.map i h x) = Y.map i h (app f x)

instance : Category (Sch R) where
  Hom := NatHom
  id X := ⟨fun _ x => x, fun _ _ _ => rfl⟩
  comp u v := ⟨fun f x => v.app f (u.app f x),
    fun i h x => by rw [u.naturality, v.naturality]⟩

variable {X Y Z : Sch R}

abbrev Hom (X Y : Sch R) := X ⟶ Y

@[ext] lemma hom_ext {u v : X ⟶ Y}
    (h : ∀ {S} [CommRing S] (f : R →+* S) (x : X.pt f), u.app f x = v.app f x) : u = v := by
  cases u; cases v
  congr
  funext S _ f x
  exact h f x

@[simp] lemma id_app (X : Sch R) (f : R →+* S) (x : X.pt f) : (𝟙 X : X ⟶ X).app f x = x := rfl

@[simp] lemma comp_app (u : X ⟶ Y) (v : Y ⟶ Z) (f : R →+* S) (x : X.pt f) :
    (u ≫ v).app f x = v.app f (u.app f x) := rfl

@[instance_reducible]
def NatHom.bc (u : X ⟶ Y) (a : R →+* S) : X.bc a ⟶ Y.bc a where
  app b := u.app (b.comp a)
  naturality i h x := u.naturality i (right_whisker a h) x

@[instance_reducible]
def baseChange (a : R →+* S) : Sch R ⥤ Sch S where
  obj X := X.bc a
  map u := u.bc a

@[instance_reducible]
def ofOver (X : Over (Spec (.of R))) : Sch R where
  pt f := spOver f ⟶ X
  map i h x := spOverMap i h ≫ x
  representable := ⟨⟨X, fun _ => Equiv.refl _, fun _ _ _ => rfl⟩⟩

end Sch

namespace GS

structure NatHom (X Y : GS R) where
  app {S : Type} [CommRing S] (f : R →+* S) : X.pt f →+ Y.pt f
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (h : i.comp f = g) (x : X.pt f) :
    app g (X.map i h x) = Y.map i h (app f x)

instance : Category (GS R) where
  Hom := NatHom
  id X := ⟨fun _ => .id _, fun _ _ _ => rfl⟩
  comp u v := ⟨fun f => (v.app f).comp (u.app f),
    fun i h x => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply]
      rw [u.naturality, v.naturality]⟩

variable {X Y Z : GS R}

abbrev Hom (X Y : GS R) := X ⟶ Y

@[ext] lemma hom_ext {u v : X ⟶ Y}
    (h : ∀ {S} [CommRing S] (f : R →+* S) (x : X.pt f), u.app f x = v.app f x) : u = v := by
  cases u; cases v
  congr
  funext S _ f
  ext x
  exact h f x

@[simp] lemma id_app (X : GS R) (f : R →+* S) (x : X.pt f) : (𝟙 X : X ⟶ X).app f x = x := rfl

@[simp] lemma comp_app (u : X ⟶ Y) (v : Y ⟶ Z) (f : R →+* S) (x : X.pt f) :
    (u ≫ v).app f x = v.app f (u.app f x) := rfl

@[instance_reducible]
def NatHom.bc (u : X ⟶ Y) (a : R →+* S) : X.bc a ⟶ Y.bc a where
  app b := u.app (b.comp a)
  naturality i h x := u.naturality i (right_whisker a h) x

@[instance_reducible]
def baseChange (a : R →+* S) : GS R ⥤ GS S where
  obj X := X.bc a
  map u := u.bc a

@[instance_reducible]
def NatHom.space (u : X ⟶ Y) : X.space ⟶ Y.space where
  app f := u.app f
  naturality i h x := u.naturality i h x

@[instance_reducible] def homGroup (X Y : GS R) : AddCommGroup (X ⟶ Y) :=
  letI : Zero (X ⟶ Y) := ⟨⟨fun _ => 0, by intros; simp⟩⟩
  letI : Add (X ⟶ Y) := ⟨fun u v => ⟨fun f => u.app f + v.app f,
    by intros; simp [NatHom.naturality]⟩⟩
  letI : Neg (X ⟶ Y) := ⟨fun u => ⟨fun f => -u.app f,
    by intros; simp [NatHom.naturality]⟩⟩
  letI : Sub (X ⟶ Y) := ⟨fun u v => ⟨fun f => u.app f - v.app f,
    by intros; simp [NatHom.naturality]⟩⟩
  letI : SMul ℕ (X ⟶ Y) := ⟨fun n u => ⟨fun f => n • u.app f,
    by intros; simp [NatHom.naturality]⟩⟩
  letI : SMul ℤ (X ⟶ Y) := ⟨fun n u => ⟨fun f => n • u.app f,
    by intros; simp [NatHom.naturality]⟩⟩
  Function.Injective.addCommGroup
    (fun u S _ f => u.app f : (X ⟶ Y) → ∀ (S : Type) [CommRing S] (f : R →+* S),
      X.pt f →+ Y.pt f)
    (by intro u v h; ext S _ f x; exact congr($(h) S _ f x))
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Preadditive (GS R) where
  homGroup := homGroup
  add_comp X Y Z u v w := by
    ext S _ f x
    exact (w.app f).map_add _ _
  comp_add _ _ _ _ _ _ := rfl

@[simp] lemma zero_app (f : R →+* S) (x : X.pt f) :
    (0 : X ⟶ Y).app f x = 0 := rfl

@[simp] lemma add_app (u v : X ⟶ Y) (f : R →+* S) (x : X.pt f) :
    (u + v).app f x = u.app f x + v.app f x := rfl

@[simp] lemma neg_app (u : X ⟶ Y) (f : R →+* S) (x : X.pt f) :
    (-u).app f x = -u.app f x := rfl

@[simp] lemma sub_app (u v : X ⟶ Y) (f : R →+* S) (x : X.pt f) :
    (u - v).app f x = u.app f x - v.app f x := rfl

@[simp] lemma nsmul_app (n : ℕ) (u : X ⟶ Y) (f : R →+* S) (x : X.pt f) :
    (n • u).app f x = n • u.app f x := rfl

@[simp] lemma zsmul_app (n : ℤ) (u : X ⟶ Y) (f : R →+* S) (x : X.pt f) :
    (n • u).app f x = n • u.app f x := rfl

end GS

abbrev AV.Hom (A B : AV K) := A.toGS ⟶ B.toGS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
