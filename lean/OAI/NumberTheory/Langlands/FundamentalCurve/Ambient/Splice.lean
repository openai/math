module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Catenation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
open CategoryTheory Sites

/-!
A splice displays how a unary calibration comparison is witnessed by a
cospan of dense views. `Image` below will allow working on the joint image,
so as to inspect testwise hypotheses (not all of which obviously pass
along dense site comparisons alone).
-/

variable {k l : Type} [CommRing k] [CommRing l]
variable {D : Display k} {E : Display l}

variable {G H : Ground}
variable {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E}

/-- Cospan displaying a unary comparison. -/
structure Splice (e : Retag k l) (w : UnaryWitness T S) where
  hub : Display l
  L : View e D hub
  R : View (Retag.refl l) E hub
  [isSite : IsSite hub]
  [denseL : IsDenseView L]
  [denseR : IsDenseView R]
  patch (U : hub.Patch) : w.patch (U.view L) = U.view R
  eqn (I : hub.Eqn) : w.eqn (I.view L) = I.view R
  jointly (g : G.Z) :
    ∃ V, Square L L (T g) V ∧ Square R R (S (w.motion g)) V

attribute [instance] Splice.isSite Splice.denseL Splice.denseR

namespace Full

variable {W : Display k} (P : W.Test → Prop)

/-- Full subdisplay on objects satisfying P. -/
def sub : Display k where
  Obj A := {X : W.Obj A // P ⟨_,X⟩}
  Arr X Y := W.Arr X.val Y.val
  id X := W.id X.val
  comp := W.comp
  id_comp := W.id_comp
  comp_id := W.comp_id
  assoc := W.assoc
  proj := W.proj
  proj_id X := W.proj_id X.val
  proj_comp := W.proj_comp

def incl : DisplayMap (sub P) W where
  data X := X.data.val
  map' f := f
  map_id' _ := rfl
  map_comp' _ _ := rfl
  base_map' _ := rfl

lemma injective : Function.Injective (incl P).obj := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
  cases h
  rfl

def into (F : DisplayMap D W) (h : ∀ X, P (F.obj X)) :
    DisplayMap D (sub P) where
  data X := ⟨_,h X⟩
  map' := F.map
  map_id' := F.map_id
  map_comp' := F.map_comp
  base_map' := F.base_map

variable {P} {X Y : (sub P).Test}

lemma cartesian {f : X ⟶ Y} (h : Cartesian ((incl P).map f)) : Cartesian f :=
  fun _ g p e => h ((incl P).map g) p e

def Closed (Y : (sub P).Test) : Prop :=
  ∀ ⦃A⦄ (p : A ⟶ Y.base), IsFlatMap p →
    ∃ (x : (sub P).Obj A) (f : ⟨_,x⟩ ⟶ Y), Cartesian ((incl P).map f) ∧ baseMap f = p

lemma closed_into [IsSite D] (F : DisplayMap D W) [IsSiteMap F]
    (h : ∀ X, P (F.obj X)) (X : D.Test) :
    Closed ((into P F h).obj X) := by
  intro A p hp
  obtain ⟨_,f,hf,e⟩ := IsSite.hasLift X p hp
  exact ⟨_,(into P F h).map f,IsSiteMap.cartesian (F := F) (e.symm ▸ hp) hf,
    ((into P F h).base_map _).trans e⟩

lemma isSite (h : ∀ Y : (sub P).Test, Closed Y) : IsSite (sub P) where
  hasLift Y _ p hp := by
    obtain ⟨_,f,hf,e⟩ := h Y p hp
    exact ⟨_,f,cartesian hf,e⟩

lemma dense (h : ∀ Y : (sub P).Test, Closed Y)
    (F : DisplayMap D W) [IsDense F] (u : ∀ X, P (F.obj X)) :
    IsDense (incl P) where
  cartesian {X Y f} hp hf := by
    obtain ⟨_,g,hg,e⟩ := h Y _ hp
    let i := hf.iso (cartesian hg) (.refl _) (by simp [e])
    have : IsIso ((incl P).map i.hom) := (incl P).functor.map_isIso i.hom
    have q := (Cartesian.of_iso ((incl P).map i.hom)).comp hg
    rwa [← DisplayMap.map_comp, Cartesian.iso_fac] at q
  cover Y := (F.hit Y).mono (by
    rintro _ _ ⟨X,g,h,rfl⟩
    exact ⟨(into P F u).obj X,g,h,rfl⟩)
  full f := Locally.all (fun _ g => ⟨(incl P).map g ≫ f,rfl⟩)
  faithful f g e := by
    obtain rfl : f = g := e
    exact Locally.all (fun _ _ => rfl)

lemma dense_into [IsSite W] [IsSite (sub P)] (F : DisplayMap D W) [IsDense F]
    (u : ∀ X, P (F.obj X)) : IsDense (into P F u) where
  cartesian hp hf := cartesian (IsSiteMap.cartesian (F := F) hp hf)
  cover Y := by
    refine ((incl P).view.comapLocally (F.hit _)).mono ?_
    rintro _ _ ⟨X,g,h,e⟩; exact ⟨X,g,h,e⟩
  full := IsDense.full (F := F)
  faithful := IsDense.faithful (F := F)

end Full

namespace Image

variable {D' W : Display k} (F : DisplayMap D W) (R : DisplayMap D' W)

def Hit (X : W.Test) : Prop :=
  (∃ Y, F.obj Y = X) ∨ (∃ Y, R.obj Y = X)

/-- Full image of a cospan. -/
abbrev site := Full.sub (Hit F R)

abbrev incl : DisplayMap (site F R) W :=
  Full.incl (Hit F R)

abbrev left : DisplayMap D (site F R) :=
  Full.into _ F (fun X => .inl ⟨X,rfl⟩)

abbrev right : DisplayMap D' (site F R) :=
  Full.into _ R (fun X => .inr ⟨X,rfl⟩)

lemma cases (Y : (site F R).Test) :
    (∃ X, (left F R).obj X = Y) ∨ (∃ X, (right F R).obj X = Y) := by
  rcases Y.data.property with ⟨X,e⟩|⟨X,e⟩
  · exact .inl ⟨X, Full.injective _ e⟩
  · exact .inr ⟨X, Full.injective _ e⟩

section
variable [IsSite D] [IsSite D'] [IsDense F] [IsDense R]

lemma closed (Y : (site F R).Test) : Full.Closed Y := by
  rcases cases F R Y with ⟨X,rfl⟩|⟨X,rfl⟩ <;> exact Full.closed_into _ _ _

instance : IsSite (site F R) := Full.isSite (closed F R)

instance : IsDense (incl F R) :=
  Full.dense (closed F R) F (fun X => .inl ⟨X,rfl⟩)

instance [IsSite W] : IsDense (left F R) := Full.dense_into ..

instance [IsSite W] : IsDense (right F R) := Full.dense_into ..

end

/-- Motion squares restrict to the image. -/
lemma square (a : DisplayMap D D) (b : DisplayMap D' D') (v : DisplayMap W W)
    (h : ∀ X, F.data (a.obj X) = v.data (F.obj X))
    (h' : ∀ X, R.data (b.obj X) = v.data (R.obj X)) :
    ∃ V : DisplayMap (site F R) (site F R),
      (∀ X, (left F R).data (a.obj X) = V.data ((left F R).obj X)) ∧
      (∀ X, (right F R).data (b.obj X) = V.data ((right F R).obj X)) := by
  have c (Y : (site F R).Test) : Hit F R (v.obj ((incl F R).obj Y)) := by
    rcases cases F R Y with ⟨X,rfl⟩|⟨X,rfl⟩
    · exact .inl ⟨a.obj X, congrArg (Display.Test.mk _) (h X)⟩
    · exact .inr ⟨b.obj X, congrArg (Display.Test.mk _) (h' X)⟩
  exact ⟨Full.into _ ((incl F R).comp v) c,
    fun X => Subtype.ext (h X), fun X => Subtype.ext (h' X)⟩

end Image
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
