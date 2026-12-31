module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Families of morphisms and multiple intersections -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG.Space

variable {S : Site} {X Y Z : Spc}

/-- A family of morphisms. -/
structure Family (X : Spc) where
  I : Type 1
  U : I → Spc
  u (i : I) : U i ⟶ X

lemma Site.chart_of_isIso (S : Site) (f : X ⟶ Y) [IsIso f] : S.Chart f :=
  S.base_change (IsPullback.of_horiz_isIso (show CommSq f f (𝟙 _) (𝟙 _) from ⟨rfl⟩)) (S.id Y)

namespace Family

variable (P : Family X)

/-- Cover in site S. -/
structure Cover (S : Site) : Prop where
  chart (i) : S.Chart (P.u i)
  lift (p : S.Probe) (x : S.space p ⟶ X) : ∃ i y, y ≫ P.u i = x

/-- Map of families over a morphism of bases. -/
structure Hom (Q : Family Y) (f : X ⟶ Y) where
  index : P.I → Q.I
  app (i) : P.U i ⟶ Q.U (index i)
  over (i) : app i ≫ Q.u _ = P.u i ≫ f

def id : P.Hom P (𝟙 X) where
  index i := i
  app _ := 𝟙 _
  over _ := rfl

def pull (f : Y ⟶ X) : Family Y :=
  ⟨P.I, fun i => pb f (P.u i), fun _ => pb.fst ..⟩

def pullHom (f : Y ⟶ X) : (P.pull f).Hom P f :=
  ⟨fun i => i, fun _ => pb.snd .., fun _ => (pb.condition ..).symm⟩

variable {P} {Q : Family Y}

lemma Cover.pull (h : P.Cover S) (f : Y ⟶ X) : (P.pull f).Cover S where
  chart i := S.fst _ (h.chart i)
  lift p y := by
    obtain ⟨i,z,e⟩ := h.lift p (y ≫ f)
    exact ⟨i, pb.lift y z e.symm, rfl⟩

def Hom.comp {R : Family Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (k : Q.Hom R g) (h : P.Hom Q f) : P.Hom R (f ≫ g) where
  index i := k.index (h.index i)
  app i := h.app i ≫ k.app _
  over i := by rw [Category.assoc, k.over, ← Category.assoc, h.over, Category.assoc]

variable (P) {m n : ℕ}

abbrev Word (n : ℕ) := Fin n → P.I

variable (w : P.Word n)

/-- Multiple intersection. -/
def meet : Spc where
  obj A := {z : X A × (∀ j, P.U (w j) A) // ∀ j, (P.u _).app (z.2 j) = z.1}
  map φ z := ⟨(X.map φ z.val.1, fun j => (P.U _).map φ (z.val.2 j)),
    fun j => by simp [z.property j]⟩
  map_id z := by simp
  map_comp _ _ _ := by simp

def base : P.meet w ⟶ X where
  app z := z.val.1
  naturality _ _ := rfl

def π (j) : P.meet w ⟶ P.U (w j) where
  app z := z.val.2 j
  naturality _ _ := rfl

lemma over (j) : P.π w j ≫ P.u _ = P.base w := hom_ext fun _ z => z.property j

def lift (x : Y ⟶ X) (y : ∀ j, Y ⟶ P.U (w j)) (e : ∀ j, y j ≫ P.u _ = x) :
    Y ⟶ P.meet w where
  app z := ⟨(x.app z, fun j => (y j).app z), fun j => congrArg (·.app z) (e j)⟩
  naturality _ _ := by simp [meet]

@[simp] lemma lift_base (x : Y ⟶ X) (y e) : P.lift w x y e ≫ P.base w = x := rfl

@[simp] lemma lift_π (x : Y ⟶ X) (y e j) : P.lift w x y e ≫ P.π w j = y j := rfl

lemma meet_ext {f g : Y ⟶ P.meet w}
    (h : f ≫ P.base w = g ≫ P.base w)
    (h' : ∀ j, f ≫ P.π w j = g ≫ P.π w j) : f = g :=
  hom_ext fun _ z => Subtype.ext (Prod.ext (congrArg (·.app z) h)
    (funext fun j => congrArg (·.app z) (h' j)))

def face (α : Fin m → Fin n) : P.meet w ⟶ P.meet (fun j => w (α j)) :=
  P.lift _ (P.base w) (fun j => P.π w (α j)) (fun _ => P.over ..)

@[simp] lemma face_base (α : Fin m → Fin n) :
    P.face w α ≫ P.base _ = P.base w := rfl

@[simp] lemma face_π (α : Fin m → Fin n) (j) :
    P.face w α ≫ P.π _ j = P.π w (α j) := rfl

instance (w : P.Word 0) : IsIso (P.base w) :=
  ⟨P.lift _ (𝟙 _) (fun j => j.elim0) (fun j => j.elim0),
    P.meet_ext _ rfl (fun j => j.elim0), rfl⟩

instance (w : P.Word 1) : IsIso (P.π w 0) := by
  let y (j : Fin 1) : P.U (w 0) ⟶ P.U (w j) := eqToHom (by rw [Subsingleton.elim j 0])
  have hy : y 0 = 𝟙 _ := rfl
  have e (j) : y j ≫ P.u _ = P.u (w 0) := by rw [Subsingleton.elim j 0]; rfl
  exact ⟨P.lift _ _ y e, P.meet_ext _ (P.over w 0) (fun j => by rw [Subsingleton.elim j 0]; rfl), hy⟩

lemma step (w : P.Word (n+1)) :
    IsPullback (P.π w 0) (P.face w Fin.succ) (P.u _) (P.base _) := by
  apply IsPullback.mk' (P.over w 0)
  · intro _ f g h h'
    apply meet_ext
    · exact congrArg (· ≫ P.base (fun j => w (Fin.succ j))) h'
    · intro j
      cases j using Fin.cases with
      | zero => exact h
      | succ j => exact congrArg (· ≫ P.π _ j) h'
  · intro D a b h
    let y (j) : D ⟶ P.U (w j) := Fin.cases a (fun j => b ≫ P.π _ j) j
    have e (j) : y j ≫ P.u _ = b ≫ P.base _ := by
      cases j using Fin.cases with
      | zero => exact h
      | succ j =>
        change (b ≫ P.π _ j) ≫ _ = _
        exact congrArg (b ≫ ·) (P.over _ j)
    exact ⟨P.lift _ _ y e, rfl, P.meet_ext _ rfl (fun _ => rfl)⟩

/-- If the family is a cover then multiple intersections are charts. -/
lemma Cover.base {P : Family X} (h : P.Cover S) (w : P.Word n) :
    S.Chart (P.base w) := by
  induction n with
  | zero => exact S.chart_of_isIso _
  | succ n ih => exact S.comp (S.base_change (P.step w).flip (h.chart _)) (ih _)

namespace Hom

variable {P} {f : X ⟶ Y} (h : P.Hom Q f)

def meet (w : P.Word n) : P.meet w ⟶ Q.meet (fun j => h.index (w j)) :=
  Q.lift _ (P.base w ≫ f) (fun j => P.π w j ≫ h.app _) (fun j => by
    rw [Category.assoc, h.over, ← Category.assoc, P.over])

@[simp] lemma meet_base (w : P.Word n) : h.meet w ≫ Q.base _ = P.base w ≫ f := rfl
@[simp] lemma meet_π (w : P.Word n) (j) : h.meet w ≫ Q.π _ j = P.π w j ≫ h.app _ := rfl

lemma meet_face (w : P.Word n) (α : Fin m → Fin n) :
    h.meet w ≫ Q.face _ α = P.face w α ≫ h.meet _ := rfl

lemma meet_isPullback (hp : ∀ i, IsPullback (h.app i) (P.u i) (Q.u _) f)
    (w : P.Word n) : IsPullback (h.meet w) (P.base w) (Q.base _) f := by
  refine IsPullback.mk' rfl ?_ ?_
  · intro D a b e e'
    refine P.meet_ext _ e' fun j => (hp _).hom_ext ?_ (by simpa only [Category.assoc, P.over] using e')
    exact congrArg (· ≫ Q.π _ j) e
  · intro D a b e
    have eq (j) : (a ≫ Q.π _ j) ≫ Q.u _ = b ≫ f := by rw [Category.assoc, Q.over, e]
    let y (j) := (hp (w j)).lift _ _ (eq j)
    exact ⟨P.lift _ b y (fun j => (hp (w j)).lift_snd ..),
      Q.meet_ext _ e.symm (fun j => (hp (w j)).lift_fst ..), rfl⟩

end Hom

lemma pull_isPullback (f : Y ⟶ X) (w : (P.pull f).Word n) :
    IsPullback ((P.pullHom f).meet w) ((P.pull f).base w) (P.base w) f :=
  (P.pullHom f).meet_isPullback (fun _ => (pb.isPullback ..).flip) w

end Family
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
