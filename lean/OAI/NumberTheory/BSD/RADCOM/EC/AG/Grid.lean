module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Bundle
public import Mathlib.RingTheory.LocalRing.Basic

/-! # Grid calculus and finite covers

A grid factors through any piece of the index set whose idempotent
maps to a unit. Given a finite cover, some piece qualifies. Hence tests
on sections, bundle maps, etc. localize to any finite covering family,
not even required monic. -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {ι κ : Type} {R : ι → LR A} {S : LR A}
  {m : Type} [Fintype m] [DecidableEq m]

namespace Grid

/-- Inflate along a change of arity, projecting to a family of indices. -/
def pre (R : ι → LR A) (a : κ → ι) (g : Grid (fun j => R (a j)) S) : Grid R S :=
  thenMap (fun j => proj R (a j)) g

@[simp] lemma pre_apply (a : κ → ι) (g : Grid (fun j => R (a j)) S) (x : ∀ i, R i) :
    pre R a g x = g (fun j => x (a j)) := rfl

end Grid

section reindex

variable (a : κ → ι) (g : Grid (fun j => R (a j)) S) (x : ∀ i, X (R i))

@[simp] lemma Space.map_pre :
    X.map (Grid.pre R a g) x = X.map g (fun j => x (a j)) := by
  simp [Grid.pre]

@[simp] lemma Bundle.act_pre (V : Bundle X m) :
    V.act ⟨Grid.pre R a g,x⟩ = V.act ⟨g,fun j => x (a j)⟩ := by
  simp [Grid.pre, V.comp, V.proj]

@[simp] lemma Line.act_pre (L : Line X) :
    L.act ⟨Grid.pre R a g,x⟩ = L.act ⟨g,fun j => x (a j)⟩ :=
  Units.ext (Matrix.ext_iff.mpr (L.bundle.act_pre a g x) () ())

end reindex

namespace Grid

/-- Index subset selected by the grid. -/
def Large (g : Grid R S) (p : ι → Prop) : Prop :=
  ∃ h : Grid (fun i : Subtype p => R i) S, g = Grid.pre R Subtype.val h

lemma large_of_unit (g : Grid R S) (p : ι → Prop) (x : ∀ i, R i)
    (h : IsUnit (g x)) (hx : ∀ i, ¬ p i → x i = 0) : g.Large p := by
  classical
  let z (y : ∀ i : Subtype p, R i) (i : ι) : R i :=
    if hi : p i then y ⟨i,hi⟩ else 0
  have e (y : ∀ i, R i) : g y = g (z (fun i => y i)) := by
    apply h.mul_left_cancel
    rw [← map_mul, ← map_mul]
    congr 1
    ext i
    by_cases hi : p i
    · simp [z, hi]
    · simp [hx _ hi]
  let f : Grid (fun i : Subtype p => R i) S := {
    toFun y := g (z y)
    map_zero' := (e 0).symm.trans (map_zero g)
    map_one' := (e 1).symm.trans (map_one g)
    commutes' a := (e _).symm.trans (g.commutes a)
    map_add' _ _ := by
      rw [← map_add]; congr 1; ext i; by_cases hi : p i <;> simp [z,hi]
    map_mul' _ _ := by
      rw [← map_mul]; congr 1; ext i; by_cases hi : p i <;> simp [z,hi]
  }
  exact ⟨f, AlgHom.ext e⟩

lemma exists_large {J : Type*} [Finite J] (g : Grid R S)
    (p : J → ι → Prop) (h : ∀ i, ∃ j, p j i) : ∃ j, g.Large (p j) := by
  classical
  choose a ha using h
  let := Fintype.ofFinite J
  let e (j : J) (i : ι) : R i := if a i = j then 1 else 0
  have : ∑ j, e j = (1 : ∀ i, R i) := by ext; simp [e]
  have : IsUnit (∑ j, g (e j)) := by rw [← map_sum, this, map_one]; exact isUnit_one
  obtain ⟨j,_,u⟩ := IsLocalRing.exists_of_isUnit_sum this
  refine ⟨j, g.large_of_unit _ _ u (fun i hi => ?_)⟩
  exact ite_eq_right (by rintro rfl; exact hi (ha i))

lemma arity_nonempty (g : Grid R S) : Nonempty ι := by
  by_contra! h
  exact zero_ne_one (α := S) (by rw [← map_zero g, ← map_one g, Subsingleton.elim 0 1])

end Grid

section covers

variable {J : Type*} [Finite J] {W : J → Space A}
  (u : ∀ j, W j ⟶ X)
  (cov : ∀ ⦃T⦄ (x : X T), ∃ j y, u j y = x)

include cov

/-- Reduce any tuple and grid to a lifted tuple after a change of arity. -/
lemma Space.exists_lift_grid (g : Grid R S) (x : ∀ i, X (R i)) :
    ∃ (j : J) (k : Type) (a : k → ι) (d : Grid (fun i => R (a i)) S)
      (y : ∀ i, W j (R (a i))),
      g = Grid.pre R a d ∧ (fun i => x (a i)) = fun i => u j (y i) := by
  let p (j : J) (i : ι) := ∃ y, u j y = x i
  obtain ⟨j,d,e⟩ := g.exists_large p (fun i => cov (x i))
  have : ∀ i : Subtype (p j), ∃ y, u j y = x i := fun i => i.2
  choose y hy using this
  exact ⟨j, _, Subtype.val, d, y, e, (funext hy).symm⟩

lemma Space.natural_of_cover (f : ∀ {T}, X T → Y T) (F : ∀ j, W j ⟶ Y)
    (h : ∀ j {T} (y : W j T), f (u j y) = F j y)
    (g : Grid R S) (x : ∀ i, X (R i)) :
    f (X.map g x) = Y.map g (fun i => f (x i)) := by
  obtain ⟨j,k,a,d,y,rfl,e⟩ := exists_lift_grid u cov g x
  rw [map_pre, map_pre, e, ← (u j).natural, h, (F j).natural]
  congr 1
  funext i
  exact (h j (y i)).symm.trans (congrArg f (congrFun e i).symm)

variable {n : Type} [Fintype n] [DecidableEq n] {V : Bundle X m} {P : Bundle X n}

lemma Bundle.mem_hom_of_family {f : Matrix n m X.Fn}
    (hf : ∀ j, f.map (u j).comap ∈ (V.pull (u j)).hom (P.pull (u j))) :
    f ∈ V.hom P := by
  rw [mem_hom_grid]
  intro ι R S g x
  obtain ⟨j,k,a,d,y,rfl,e⟩ := exists_lift_grid u cov g x
  rw [map_pre, act_pre, act_pre]
  suffices ∀ z : ∀ i, X (R (a i)), z = (fun i => u j (y i)) →
     f.map (Fn.eval (X.map d z)) * V.act ⟨d,z⟩ =
       P.act ⟨d,z⟩ * d.mat (fun i => f.map (Fn.eval (z i))) from this _ e
  rintro _ rfl
  rw [← (u j).natural]
  exact mem_hom_grid.mp (hf j) d y

lemma Line.mem_sects_of_family {L : Line X} {s : X.Fn}
    (hs : ∀ j, (u j).comap s ∈ (L.pull (u j)).sects) :
    s ∈ L.sects := by
  let f : Matrix Unit Unit X.Fn := Matrix.of fun _ _ => s
  apply (L.mem_bundle_sects (s := f)).mp
  exact Bundle.mem_hom_of_family u cov fun j => ((L.pull (u j)).mem_bundle_sects).mpr (hs j)

end covers

section

variable {n : Type} [Fintype n] [DecidableEq n] {V : Bundle X m} {P : Bundle X n}
  {f : Matrix n m X.Fn} {L : Line X} {s : X.Fn}

lemma Bundle.mem_hom_of_surjective (u : Y ⟶ X)
    (h : ∀ T, Function.Surjective (u (R := T)))
    (hf : f.map u.comap ∈ (V.pull u).hom (P.pull u)) : f ∈ V.hom P :=
  Bundle.mem_hom_of_family (W := fun _ : Unit => Y) (fun _ => u)
    (fun T x => ⟨(), h T x⟩) (fun _ => hf)

lemma Line.mem_sects_of_surjective (u : Y ⟶ X)
    (h : ∀ T, Function.Surjective (u (R := T)))
    (hs : u.comap s ∈ (L.pull u).sects) : s ∈ L.sects :=
  Line.mem_sects_of_family (W := fun _ : Unit => Y) (fun _ => u)
    (fun T x => ⟨(), h T x⟩) (fun _ => hs)

variable {J : Type*} (U : J → X.Sub)
  (cov : ∀ ⦃T⦄ (x : X T), ∃ j, U j x)
include cov

lemma Space.Sub.exists_lift ⦃T⦄ (x : X T) : ∃ j y, (U j).ι y = x := by
  obtain ⟨j,h⟩ := cov x
  exact ⟨j, ⟨x,h⟩, rfl⟩

variable [Finite J]

lemma Bundle.mem_hom_of_cover
    (hf : ∀ j, f.map (U j).ι.comap ∈ (V.pull (U j).ι).hom (P.pull (U j).ι)) :
    f ∈ V.hom P :=
  Bundle.mem_hom_of_family (fun j => (U j).ι) (Sub.exists_lift U cov) hf

lemma Line.mem_sects_of_cover
    (hs : ∀ j, (U j).ι.comap s ∈ (L.pull (U j).ι).sects) :
    s ∈ L.sects :=
  Line.mem_sects_of_family (fun j => (U j).ι) (Sub.exists_lift U cov) hs

lemma Space.mem_Reg_of_cover
    (hs : ∀ j, (U j).ι.comap s ∈ (U j).space.Reg) : s ∈ X.Reg :=
  Line.mem_zero.mp (Line.mem_sects_of_cover U cov (fun j => Line.mem_zero.mpr (hs j)))

end

namespace Space.Sub

/-- Pointwise image. -/
def image (u : Y ⟶ X) : X.Sub where
  mem x := ∃ y, u y = x
  map_mem g _ h := by
    choose y e using h
    exact ⟨Y.map g y, (u.natural g y).trans (congrArg _ (funext e))⟩

lemma image_apply (u : Y ⟶ X) {T} (x : X T) : image u x ↔ ∃ y, u y = x := Iff.rfl

/-- Equalizer. -/
def equalizer (u v : X ⟶ Y) : X.Sub where
  mem x := u x = v x
  map_mem g _ h := by rw [u.natural, v.natural]; exact congrArg _ (funext h)

@[simp] lemma equalizer_apply (u v : X ⟶ Y) {T} (x : X T) :
    equalizer u v x ↔ u x = v x := Iff.rfl

instance : OrderBot X.Sub where
  bot := ⟨fun _ => False, fun g _ h => h g.arity_nonempty.some⟩
  bot_le _ _ _ := False.elim

@[simp] lemma bot_apply {T} (x : X T) : ¬ (⊥ : X.Sub) x := id

lemma map_mem_of_large (U : X.Sub) (g : Grid R S) (x : ∀ i, X (R i))
    (h : g.Large (fun i => U (x i))) : U (X.map g x) := by
  obtain ⟨d,rfl⟩ := h
  rw [map_pre]
  exact U.map_mem d (fun i => i.2)

instance : SemilatticeSup X.Sub where
  sup U V := {
    mem x := U x ∨ V x
    map_mem g x h := by
      let W : Bool → X.Sub | false => U | true => V
      have : ∀ i, ∃ b, W b (x i) := fun i =>
        (h i).elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
      obtain ⟨b,hb⟩ := g.exists_large _ this
      cases b
      · exact .inl (U.map_mem_of_large g x hb)
      · exact .inr (V.map_mem_of_large g x hb)
  }
  le_sup_left _ _ _ _ := Or.inl
  le_sup_right _ _ _ _ := Or.inr
  sup_le _ _ _ h k _ x a := Or.elim a (h x) (k x)

@[simp] lemma sup_apply (U V : X.Sub) {T} (x : X T) :
    (U ⊔ V : X.Sub) x ↔ U x ∨ V x := Iff.rfl

instance : DistribLattice X.Sub where
  le_sup_inf U V W _ x := by simp [or_and_left]

instance : BoundedOrder X.Sub where

end Space.Sub

section unary

variable {T : LR A}

lemma Space.map_post (g : Grid R S) (f : S →ₐ[A] T) (x : ∀ i, X (R i)) :
    X.map (f.comp g) x = X.mapOne f (X.map g x) :=
  X.map_thenMap (fun _ => g) (.one f) x

variable {D : LR A}

lemma Space.mapOne_comp (f : D →ₐ[A] S) (g : S →ₐ[A] T) (x : X D) :
    X.mapOne (g.comp f) x = X.mapOne g (X.mapOne f x) :=
  X.map_post (.one f) g (fun _ => x)

namespace Space

def Test.one (f : D →ₐ[A] S) (x : X D) : X.Test S := ⟨.one f,fun _ => x⟩

lemma Test.src_one (f : D →ₐ[A] S) (x : X D) (s : X.Fn) :
    (Test.one f x).src s = f (s x) := rfl

lemma Test.tgt_one (f : D →ₐ[A] S) (x : X D) (s : X.Fn) :
    (Test.one f x).tgt s = s (X.mapOne f x) := rfl

end Space

namespace Bundle

variable (V : Bundle X m)

lemma act_post (g : Grid R S) (f : S →ₐ[A] T) (x : ∀ i, X (R i)) :
    V.act ⟨f.comp g,x⟩ = V.act (.one f (X.map g x)) * (V.act ⟨g,x⟩).map f :=
  V.comp (fun _ => g) (.one f) x

@[simp] lemma act_one_id (x : X D) : V.act (.one (.id A D) x) = 1 :=
  V.proj (fun _ : Unit => D) () _

lemma act_one_comp (f : D →ₐ[A] S) (g : S →ₐ[A] T) (x : X D) :
    V.act (.one (g.comp f) x) =
      V.act (.one g (X.mapOne f x)) * (V.act (.one f x)).map g :=
  V.act_post (.one f) g (fun _ => x)

lemma map_sect_one {s : Matrix m Unit X.Fn} (hs : s ∈ V.sects)
    (f : D →ₐ[A] S) (x : X D) :
    s.map (Fn.eval (X.mapOne f x)) =
      V.act (.one f x) * (s.map (Fn.eval x)).map f :=
  mem_sects.mp hs (.one f x)

end Bundle

namespace Line

variable (L : Line X)

lemma act_post (g : Grid R S) (f : S →ₐ[A] T) (x : ∀ i, X (R i)) :
    (L.act ⟨f.comp g,x⟩ : T) =
      (L.act (.one f (X.map g x)) : T) * f (L.act ⟨g,x⟩) :=
  L.comp (fun _ => g) (.one f) x

@[simp] lemma act_one_id (x : X D) : L.act (.one (.id A D) x) = 1 :=
  Units.ext (L.proj (fun _ : Unit => D) () _)

lemma act_one_comp (f : D →ₐ[A] S) (g : S →ₐ[A] T) (x : X D) :
    (L.act (.one (g.comp f) x) : T) =
      (L.act (.one g (X.mapOne f x)) : T) * g (L.act (.one f x)) :=
  L.act_post (.one f) g (fun _ => x)

lemma map_sect_one {s : X.Fn} (hs : s ∈ L.sects) (f : D →ₐ[A] S) (x : X D) :
    s (X.mapOne f x) = (L.act (.one f x) : S) * f (s x) :=
  hs (.one f x)

end Line

variable {P : ι → LR A}

def Grid.preOne (g : Grid P S) (f : ∀ i, R i →ₐ[A] P i) : Grid R S :=
  Grid.thenMap (fun i => (f i).comp (Grid.proj R i)) g

variable (g : Grid P S) (f : ∀ i, R i →ₐ[A] P i) (x : ∀ i, X (R i))

@[simp] lemma Grid.preOne_apply (z : ∀ i, R i) :
    g.preOne f z = g (fun i => f i (z i)) := rfl

lemma Space.map_preOne :
    X.map (g.preOne f) x = X.map g (fun i => X.mapOne (f i) (x i)) := by
  simp [Grid.preOne, map_post]

lemma Bundle.act_preOne (V : Bundle X m) :
    V.act ⟨g.preOne f,x⟩ =
      V.act ⟨g,fun i => X.mapOne (f i) (x i)⟩ *
        g.mat (fun i => V.act (.one (f i) (x i))) := by
  simp [Grid.preOne, V.comp, act_post, map_post, V.proj]

lemma Line.act_preOne (L : Line X) :
    (L.act ⟨g.preOne f,x⟩ : S) =
      (L.act ⟨g,fun i => X.mapOne (f i) (x i)⟩ : S) *
        g (fun i => L.act (.one (f i) (x i))) := by
  simp [Grid.preOne, L.comp, act_post, map_post, L.proj]

end unary

end OAI.NumberTheory.BSD.RADCOM.AG
