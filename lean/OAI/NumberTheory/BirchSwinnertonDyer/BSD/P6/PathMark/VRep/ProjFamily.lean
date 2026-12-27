module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Operations

/-! # Families of projectivizations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory
namespace BSD.P6.PathMark

universe v u v' u'

namespace VRep
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {X Y Z : C ⥤ QP ℚ} {E  : VRep X}
variable {π : Y ⟶ X} {H : VRep Y} {p : E.pull π ⟶ H}

def Classifies (E : VRep X) (π : Y ⟶ X) {H : VRep Y} (p : E.pull π ⟶ H) : Prop :=
  ∀ i, VB.Classifies (E.obj i) (π.app i) (p.app i)

/-- v exhibits this quotient. -/
def Shows (E : VRep X) (π : Y ⟶ X) {H : VRep Y} (p : E.pull π ⟶ H)
    (u : Z ⟶ X) {L : VRep Z} (q : E.pull u ⟶ L) (v : Z ⟶ Y) : Prop :=
  ∀ i, VB.Shows (E.obj i) (π.app i) (p.app i) (u.app i) (q.app i) (v.app i)

theorem Hom.carries {A B : VRep X} (p : A ⟶ B) {i j T}
    (f : i ⟶ j) (s : T ⟶ X.obj i) (t : T ⟶ X.obj j) (w) :
    VB.Carries ((p.app i).pull s) (A.map f s t w) ((p.app j).pull t) :=
  ⟨asIso (B.map f s t w),(p.naturality f s t w).symm⟩

theorem map_move (E : VRep X) {i j T} (f : i ⟶ j)
    {s s' : T ⟶ X.obj i} {t t' : T ⟶ X.obj j}
    (h : s = s') (k : t = t') (w w') :
    E.map f s t w ≫ (E.obj j).move k = (E.obj i).move h ≫ E.map f s' t' w' := by
  cases h; cases k; rfl

theorem map_move_right (E : VRep X) {i j T} (f : i ⟶ j)
    {s : T ⟶ X.obj i} {t t' : T ⟶ X.obj j}
    (k : t = t') (w) :
    E.map f s t w ≫ (E.obj j).move k = E.map f s t' (w.trans k) := by
  cases k; rfl

namespace Classifies

variable (P : Classifies E π p)
include P

theorem line : H.Rank 1 := fun i => (P i).line
theorem surj : Surj p := fun i => (P i).surj

theorem map_eq {i j T}
    (f : i ⟶ j) (s : T ⟶ Y.obj i) (t : T ⟶ Y.obj j) :
    s ≫ Y.map f = t ↔
    ∃ w, VB.Carries ((p.app i).pull s)
      (E.map f (s ≫ π.app i) (t ≫ π.app j) w) ((p.app j).pull t) := by
  constructor
  · intro e
    exact ⟨post π e,p.carries f s t e⟩
  · rintro ⟨w,k⟩
    have w' : (s ≫ π.app i) ≫ X.map f = (s ≫ Y.map f) ≫ π.app j := post π rfl
    refine (P j).ext (w'.symm.trans w) ?_
    refine VB.Carries.cancel (a := E.map f _ _ w') (p.carries f s _ rfl) ?_
    rw [map_move_right]
    exact k

theorem lift (u : Z ⟶ X) {L : VRep Z} (q : E.pull u ⟶ L)
    (line : L.Rank 1) (surj : Surj q) :
    ∃ v, Shows E π p u q v := by
  choose v h using fun i => (P i).lift (u.app i) (q.app i) (line i) (surj i)
  refine ⟨⟨v, ?_⟩, h⟩
  intro i j f
  symm
  rw [P.map_eq]
  have kj := (h j).pull (Z.map f)
  have w : u.app i ≫ X.map f = Z.map f ≫ u.app j := (u.naturality f).symm
  refine ⟨(congrArg (· ≫ X.map f) (h i).base).trans (w.trans kj.base.symm), ?_⟩
  refine (h i).carries.cancel ?_
  erw [← E.map_move f (h i).base.symm kj.base.symm w]
  exact (q.carries f (𝟙 _) _ rfl).trans kj.carries

end Classifies

namespace Shows

variable {u : Z ⟶ X} {L : VRep Z} {q : E.pull u ⟶ L} {v : Z ⟶ Y}

theorem base (h : Shows E π p u q v) : v ≫ π = u :=
  NatTrans.ext (funext fun i => (h i).base)

theorem pull (h : Shows E π p u q v) {W} (t : W ⟶ Z) :
    Shows E π p (t ≫ u) (q.pull t) (t ≫ v) :=
  fun i => (h i).pull _

theorem unique (h : Shows E π p u q v) (P : Classifies E π p)
    {v'} (k : Shows E π p u q v') : v = v' :=
  NatTrans.ext (funext fun i => (h i).unique (P i) (k i))

theorem ofIso (w : v ≫ π = u) (e : L ≅ H.pull v)
    (he : q ≫ e.hom = E.move w.symm ≫ p.pull v) :
    Shows E π p u q v := by
  subst u
  exact fun i => ⟨rfl,appIso e i,congrArg (fun m => Hom.app m i) he⟩

end Shows

/-- Isomorphism natural by surjectivity. -/
def ofSurj {A B D : VRep X} (a : A ⟶ B) (b : A ⟶ D)
    (s : Surj a) (e : ∀ i, B.obj i ≅ D.obj i)
    (h : ∀ i, a.app i ≫ (e i).hom = b.app i) :
    B ≅ D :=
  mkIso e (by
    intro i j T f u v w
    have := ((s i).pull u).epi
    apply (cancel_epi ((a.app i).pull u)).mp
    have hp {k} (t : T ⟶ X.obj k) :
        (a.app k).pull t ≫ (e k).hom.pull t = (b.app k).pull t :=
      congrArg (VB.Hom.pull · t) (h k)
    rw [← a.naturality_assoc, hp, b.naturality, ← Category.assoc, hp])

namespace Shows

variable {u : Z ⟶ X} {L : VRep Z} {q : E.pull u ⟶ L} {v : Z ⟶ Y}
  (h : Shows E π p u q v)

theorem comm (i) :
    q.app i ≫ (h i).iso.hom = (E.move h.base.symm ≫ p.pull v).app i := by
  rw [comp_app,move_app]
  exact (h i).iso_comm

def iso (s : Surj q) : L ≅ H.pull v :=
  ofSurj q (E.move h.base.symm ≫ p.pull v) s (fun i => (h i).iso) h.comm

theorem iso_comm (s : Surj q) :
    q ≫ (h.iso s).hom = E.move h.base.symm ≫ p.pull v :=
  hom_ext h.comm
end Shows

open Functor

theorem Classifies.pre (P : Classifies E π p) (K : D ⥤ C) :
    Classifies (E.pre K) (whiskerLeft K π) (p.pre K) :=
  fun i => P (K.obj i)

theorem Shows.pre {u : Z ⟶ X} {L : VRep Z} {q : E.pull u ⟶ L} {v : Z ⟶ Y}
    (h : Shows E π p u q v) (K : D ⥤ C) :
    Shows (E.pre K) (whiskerLeft K π) (p.pre K)
      (whiskerLeft K u) (q.pre K) (whiskerLeft K v) :=
  fun i => h (K.obj i)

variable {W : C ⥤ QP ℚ} {F : VRep Z} {ρ : W ⟶ Z} {L : VRep W} {q : F.pull ρ ⟶ L}

namespace Classifies
variable (P : Classifies E π p) (Q : Classifies F ρ q)

include P Q

theorem baseChange (u : X ⟶ Z) (e : E ≅ F.pull u) :
    ∃ v, Shows F ρ q (π ≫ u) (e.inv.pull π ≫ p) v :=
  Q.lift _ _ P.line (((VRep.surj _).pull _).comp P.surj)

theorem cartesian (u : X ⟶ Z) (e : E ≅ F.pull u) {v}
    (hv : Shows F ρ q (π ≫ u) (e.inv.pull π ≫ p) v) (i) :
    IsPullback (π.app i) (v.app i) (u.app i) (ρ.app i) := by
  apply (P i).cartesian (Q i) (appIso e i).hom
  obtain ⟨w,h⟩ := hv i
  have : VB.Carries (p.app i) ((appIso e i).hom.pull (π.app i)) ((e.inv.pull π ≫ p).app i) :=
    ⟨Iso.refl _, ((VB.pullIso (appIso e i) (π.app i)).hom_inv_id_assoc _).symm⟩
  exact ⟨w,this.trans h⟩
end Classifies

theorem Shows.isIso (P : Classifies E π p)
    {ρ : W ⟶ X} {q : E.pull ρ ⟶ L} (Q : Classifies E ρ q) {v}
    (hv : Shows E ρ q π p v) :
    IsIso v := by
  have h (i) : IsIso (v.app i) := (Q i).shows_iso (P i) (hv i)
  exact NatIso.isIso_of_isIso_app v

/-! ### Construction from objectwise models -/

namespace Proj
variable (M : ∀ i, VB.Proj (E.obj i))

def arrow {i j} (f : i ⟶ j) : (M i).space ⟶ (M j).space :=
  (M i).map (M j) (X.map f) (E.arrow f)

theorem arrow_π {i j} (f : i ⟶ j) :
    arrow M f ≫ (M j).π = (M i).π ≫ X.map f :=
  (M i).map_π ..

theorem arrow_eq {i j T} (f : i ⟶ j)
    (s : T ⟶ (M i).space) (t : T ⟶ (M j).space) :
    s ≫ arrow M f = t ↔
    ∃ w, VB.Carries ((M i).quotient.pull s)
      (E.map f (s ≫ (M i).π) (t ≫ (M j).π) w) ((M j).quotient.pull t) := by
  rw [arrow, VB.Proj.map_eq, VB.Via]
  exact exists_congr fun w => by erw [E.pull_arrow, E.map_move_right]

theorem arrow_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    arrow M (f ≫ g) = arrow M f ≫ arrow M g := by
  obtain ⟨w,h⟩ := (arrow_eq M f (𝟙 _) _).mp rfl
  obtain ⟨w',h'⟩ := (arrow_eq M g (arrow M f) _).mp rfl
  refine (arrow_eq M (f ≫ g) (𝟙 _) _).mpr ⟨?_,?_⟩
  · rw [X.map_comp, ← Category.assoc, w]; exact w'
  · erw [E.map_comp f g _ _ _ w w']
    exact h.trans h'

theorem arrow_id (i) : arrow M (𝟙 i) = 𝟙 _ :=
  (arrow_eq M (𝟙 i) (𝟙 _) _).mpr ⟨by simp, by rw [E.map_id]; exact VB.Carries.refl _⟩

@[instance_reducible]
def space : C ⥤ QP ℚ where
  obj i := (M i).space
  map := arrow M
  map_id := arrow_id M
  map_comp := arrow_comp M

def proj : space M ⟶ X :=
  ⟨fun i => (M i).π, fun _ _ f => arrow_π M f⟩

theorem carries {i j T} (f : i ⟶ j) (s : T ⟶ (space M).obj i) (t) (w) :
    VB.Carries ((M i).quotient.pull s)
      ((E.pull (proj M)).map f s t w) ((M j).quotient.pull t) :=
  ((arrow_eq M f s t).mp w).choose_spec

end Proj

/-- Transport a quotient carried by every transition. -/
@[instance_reducible]
def quotient (E : VRep X) {H : ∀ i, VB (X.obj i)}
    (p : ∀ i, E.obj i ⟶ H i)
    (surj : ∀ i, VB.Surj (p i))
    (k : ∀ {i j T} (f : i ⟶ j) (s : T ⟶ X.obj i) t w,
      VB.Carries ((p i).pull s) (E.map f s t w) ((p j).pull t)) :
    VRep X where
  obj := H
  map f s t w := (k f s t w).iso.hom
  iso_map _ _ _ _ := by infer_instance
  map_id i s := by
    have := ((surj i).pull s).epi
    rw [← cancel_epi ((p i).pull s), VB.Carries.iso_comm, E.map_id]
    rfl
  map_comp {i j _ _} f g r s t w w' := by
    have := ((surj i).pull r).epi
    rw [← cancel_epi ((p i).pull r),
      VB.Carries.iso_comm, VB.Carries.iso_comm_assoc, VB.Carries.iso_comm,
      E.map_comp f g r s t w w']
    rfl
  map_pull {i j _ _} f a s t w := by
    have := ((surj i).pull (a ≫ s)).epi
    erw [← cancel_epi ((p i).pull (a ≫ s)), VB.Carries.iso_comm, ← E.map_pull f a s t w]
    exact congrArg (VB.Hom.pull · a) (k f s t w).iso_comm

namespace Proj
variable (M : ∀ i, VB.Proj (E.obj i))

@[instance_reducible]
def hyper : VRep (space M) :=
  (E.pull (proj M)).quotient (fun i => (M i).quotient) (fun i => (M i).surj) (carries M)

def tautQuotient : E.pull (proj M) ⟶ hyper M :=
  ⟨fun i => (M i).quotient, fun f s t w => (carries M f s t w).iso_comm.symm⟩

theorem classifies : Classifies E (proj M) (tautQuotient M) :=
  fun i => (M i).universal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Proj
