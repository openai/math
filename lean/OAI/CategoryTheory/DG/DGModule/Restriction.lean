import OAI.CategoryTheory.DG.Denominators
import OAI.CategoryTheory.DG.DerivedBimodules

/-!
Covariant DG modules restrict along DG functors. Preservation of left extensions by restriction
defines the Beck–Chevalley condition.
-/

/-! Covariant dg modules. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

structure DGModule (A : DG.DGCat) extends LeftModule A where
  unit : toLeftModule.Unital A.units

namespace DGModule

variable {A B D : DG.DGCat}

structure Hom (M N : DGModule A) where
  app (a) : BigradedDG.Hom (M.C a) (N.C a)
  linear {a b} (x : A.homComplex a b) (m) :
    app b ((M.act a b).e x m) = (N.act a b).e x (app a m)

variable {M N P : DGModule A}

@[ext]
lemma Hom.ext {f g : DGModule.Hom M N}
    (h : ∀ a, f.app a = g.app a) : f = g := by
  cases f; cases g; cases funext h; rfl

instance : Category (DGModule A) where
  Hom := DGModule.Hom
  id M := ⟨fun a => (M.C a).id, by intros; rfl⟩
  comp f g := ⟨fun a => (g.app a).comp (f.app a), by
    intros; simp only [CochainMap.comp_apply, f.linear, g.linear]⟩
  id_comp _ := Hom.ext fun _ => rfl
  comp_id _ := Hom.ext fun _ => rfl
  assoc _ _ _ := Hom.ext fun _ => rfl

lemma hom_ext {f g : M ⟶ N} (h : ∀ a m, f.app a m = g.app a m) : f = g :=
  Hom.ext fun a => CochainMap.eq_of_apply_eq (h a)

def ev (a : A.Obj) : DGModule A ⥤ Cochain where
  obj M := M.C a
  map f := f.app a
  map_id _ := rfl
  map_comp _ _ := rfl

instance : Relative (DGModule A) := Relative.detect ev

lemma weakEq_iff (f : M ⟶ N) :
    WeakEq f ↔ ∀ a, (f.app a).QuasiIso := .rfl

def TrivialFibration (f : M ⟶ N) : Prop :=
  ∀ a, Function.Surjective (f.app a) ∧ (f.app a).QuasiIso

def ProjectivelyCofibrant (M : DGModule A) : Prop :=
  ∀ {X Y : DGModule A} (p : X ⟶ Y), TrivialFibration p → ∀ f : M ⟶ Y, ∃ g : M ⟶ X, g ≫ p = f

abbrev restrict (f : A ⟶ B) (Y : DGModule B) : DGModule A where
  C a := Y.C (f.obj a)
  act a b := (Y.act (f.obj a) (f.obj b)).arg₁ (f.map a b)
  assoc' := by intros; simp only [Pairing.e_arg₁,f.map_comp,Y.assoc']
  unit := fun _ m => by
    simp only [Pairing.e_arg₁, f.map_unit]
    exact Y.unit _ m

/-- Restriction of dg modules. -/
def pull (f : A ⟶ B) : DGModule B ⥤ DGModule A where
  obj := restrict f
  map h := ⟨fun a => h.app (f.obj a), fun _ _ => h.linear _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma restrict_comp (f : A ⟶ B) (g : B ⟶ D) (Z : DGModule D) :
    restrict (f ≫ g) Z = restrict f (restrict g Z) := rfl

lemma homotopical_pull (f : A ⟶ B) : Homotopical (pull f) :=
  fun _ _ _ h a => h (f.obj a)

lemma TrivialFibration.pull (f : A ⟶ B) {X Y : DGModule B} {g : X ⟶ Y} (hg : TrivialFibration g) :
    TrivialFibration ((DGModule.pull f).map g) := fun a => hg (f.obj a)

variable {f g : A ⟶ B} {Y : DGModule B} {Z : DGModule D}

abbrev overCast (e : f = g) (h : M ⟶ restrict f Y) : M ⟶ restrict g Y :=
  e ▸ h

lemma overCast_heq (e : f = g) (h : M ⟶ restrict f Y) :
    HEq (overCast e h) h :=
  by subst e; rfl

lemma overCast_weakEq (e : f = g) (h : M ⟶ restrict f Y) :
    WeakEq (overCast e h) ↔ WeakEq h := by subst e; rfl

abbrev overComp {k : B ⟶ D}
    (h : M ⟶ restrict f Y) (j : Y ⟶ restrict k Z) :
    M ⟶ restrict (f ≫ k) Z :=
  h ≫ (pull f).map j

lemma overComp_congr {k k' : B ⟶ D}
    {h : M ⟶ restrict f Y} {h' : M ⟶ restrict g Y}
    {j : Y ⟶ restrict k Z} {j' : Y ⟶ restrict k' Z}
    (e : f = g) (e' : k = k') (hh : HEq h h') (hj : HEq j j') :
    HEq (overComp h j) (overComp h' j') := by
  cases e; cases e'; cases hh; cases hj; rfl

lemma overComp_assoc {E : DG.DGCat} {T : DGModule E} {k : B ⟶ D} {l : D ⟶ E}
    (h : M ⟶ restrict f Y) (j : Y ⟶ restrict k Z)
    (p : Z ⟶ restrict l T) :
    HEq (overComp (overComp h j) p) (overComp h (overComp j p)) := by
  rfl

lemma over_ext (e : f = g)
    {h : M ⟶ restrict f Y} {j : M ⟶ restrict g Y}
    (he : ∀ a, HEq (h.app a) (j.app a)) :
    HEq h j := by
  cases e
  exact heq_of_eq (Hom.ext fun a => eq_of_heq (he a))

lemma over_fac_ext (e : f = g)
    {h : M ⟶ restrict f Y} {j : M ⟶ restrict g Y}
    (he : ∀ a m, HEq (h.app a m) (j.app a m)) :
    HEq h j := by
  cases e
  exact heq_of_eq (hom_ext fun a m => eq_of_heq (he a m))

end DGModule

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! Definition of Beck–Chevalley for a strict square, by preservation of left extension on
modules under restriction. -/

open Category

variable {A B C : DG.DGCat}
variable {f g h : A ⟶ B}

namespace DGModule

/-- Derived restriction. -/
def derivedRestrict (f : A ⟶ B) : HoAction (restrict f) := (homotopical_pull f).hoAction

theorem derivedRestrict_ho (f : A ⟶ B) {M N : DGModule B} (k : M ⟶ N) :
    derivedRestrict f (ho k) = ho ((pull f).map k) :=
  (homotopical_pull f).map_ho k

theorem derivedRestrict_id {M N : DGModule A} (k : DerivedHom M N) :
    derivedRestrict (𝟙 A) k = k :=
  (derivedRestrict (𝟙 A)).same .refl (by intros; rw [derivedRestrict_ho]; rfl) k

theorem derivedRestrict_comp (f : A ⟶ B) (g : B ⟶ C) {M N : DGModule C} (k : DerivedHom M N) :
    derivedRestrict (f ≫ g) k = derivedRestrict f (derivedRestrict g k) :=
  (derivedRestrict (f ≫ g)).same ((derivedRestrict g).trans (derivedRestrict f)) (by
    intros
    rw [HoAction.trans_apply, derivedRestrict_ho, derivedRestrict_ho, derivedRestrict_ho]
    rfl) k

/-- Strict change-of-name. -/
def restrictCast (e : f = g) (M : DGModule B) : restrict f M ⟶ restrict g M :=
  e ▸ 𝟙 (restrict f M)

theorem restrictCast_rfl (M : DGModule B) : restrictCast (rfl : f = f) M = 𝟙 _ := rfl

def derivedCast (e : f = g) (M : DGModule B) : DerivedHom (restrict f M) (restrict g M) :=
  ho (restrictCast e M)

theorem derivedCast_rfl (M : DGModule B) : derivedCast (rfl : f = f) M = 𝟙 _ := ho_id _

theorem derivedCast_trans (e : f = g) (d : g = h) (M : DGModule B) :
    derivedCast (e.trans d) M = derivedCast e M ≫ derivedCast d M := by
  cases e; cases d; simp [derivedCast_rfl]

theorem derivedCast_natural (e : f = g) {M N : DGModule B} (k : DerivedHom M N) :
    derivedCast e M ≫ derivedRestrict g k = derivedRestrict f k ≫ derivedCast e N := by
  cases e; simp [derivedCast_rfl]

instance (e : f = g) (M : DGModule B) : IsIso (derivedCast e M) := by
  cases e; rw [derivedCast_rfl]; infer_instance

theorem derivedCast_left (p : C ⟶ A) (e : f = g) (M : DGModule B) :
    derivedCast (congrArg (p ≫ ·) e) M = derivedRestrict p (derivedCast e M) := by
  cases e
  rw [derivedCast_rfl, derivedCast_rfl, HoAction.id]; rfl

theorem derivedCast_right (p : B ⟶ C) (e : f = g) (M : DGModule C) :
    derivedCast (congrArg (· ≫ p) e) M = derivedCast e (restrict p M) := by
  cases e; rw [derivedCast_rfl, derivedCast_rfl]; rfl

variable {X Y Z : DG.DGCat} {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
variable {M : DGModule X} {N : DGModule Z}

def square (w : CommSq s t u v) (k : DerivedHom M (restrict u N)) :
    DerivedHom (restrict s M) (restrict t (restrict v N)) :=
  derivedRestrict s k ≫ derivedCast w.w N

theorem square_pre (w : CommSq s t u v) {L : DGModule X} (j : DerivedHom L M)
    (k : DerivedHom M (restrict u N)) :
    square w (j ≫ k) = derivedRestrict s j ≫ square w k := by
  unfold square; rw [HoAction.comp, assoc]

theorem square_post (w : CommSq s t u v) (k : DerivedHom M (restrict u N)) {P : DGModule Z}
    (j : DerivedHom N P) :
    square w (k ≫ derivedRestrict u j) = square w k ≫ derivedRestrict t (derivedRestrict v j) := by
  unfold square
  rw [HoAction.comp, assoc, assoc]
  congr 1
  exact ((congrArg (· ≫ derivedCast _ P) (derivedRestrict_comp s u j)).symm.trans
    (derivedCast_natural _ j).symm).trans (congrArg (derivedCast _ N ≫ ·) (derivedRestrict_comp t v j))

theorem square_ho (w : CommSq s t u v) (k : M ⟶ restrict u N) :
    square w (ho k) = ho ((pull s).map k ≫ restrictCast w.w N) := by
  unfold square derivedCast; rw [derivedRestrict_ho, ho_comp]

theorem square_horiz {s' : X ⟶ B} {u' : B ⟶ C} {v' : Z ⟶ C}
    (w : CommSq s t u v) (w' : CommSq s' u u' v')
    {L : DGModule B} {P : DGModule C} (k : DerivedHom L (restrict u' P)) :
    square (w.horiz_comp w') k = square w (square w' k) := by
  unfold square
  erw [derivedRestrict_comp, HoAction.comp, assoc (derivedRestrict s _)]
  congr 1
  exact (derivedCast_trans (congrArg (s ≫ ·) w'.w) (congrArg (· ≫ v') w.w) P).trans (by
    erw [derivedCast_left s w'.w, derivedCast_right v' w.w])

theorem square_vert {t' : Y ⟶ B} {u' : Z ⟶ C} {v' : B ⟶ C}
    (w : CommSq s t u v) (w' : CommSq v t' u' v')
    (k : DerivedHom M (restrict u N)) {P : DGModule C} (j : DerivedHom N (restrict u' P)) :
    square (w.vert_comp w') (k ≫ derivedRestrict u j) =
      square w k ≫ derivedRestrict t (square w' j) := by
  have ha := derivedCast_trans (congrArg (· ≫ u') w.w) (congrArg (t ≫ ·) w'.w) P
  erw [derivedCast_right u' w.w, derivedCast_left t w'.w] at ha
  unfold square
  erw [ha, ← assoc]
  change square w (N := restrict u' P) (k ≫ derivedRestrict u j) ≫ derivedRestrict t
    (derivedCast w'.w P) =
    square w k ≫ derivedRestrict t (derivedRestrict v j ≫ derivedCast w'.w P)
  erw [square_post, HoAction.comp, assoc]

end DGModule

open DGModule

variable {X Y Z : DG.DGCat}

structure BeckChevalley (s : A ⟶ X) (t : A ⟶ Y) (u : X ⟶ Z) (v : Y ⟶ Z) : Prop where
  sq : CommSq s t u v
  exact {M : DGModule X} {N : DGModule Z} {k : DerivedHom M (restrict u N)} :
    UniversalArrow (derivedRestrict u) k → UniversalArrow (derivedRestrict t) (square sq k)

namespace BeckChevalley

variable {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

/-- One simultaneous universal arrow per input suffices. -/
theorem of_arrows (w : CommSq s t u v)
    (h : ∀ M : DGModule X, ∃ (N : DGModule Z) (k : DerivedHom M (restrict u N)),
      UniversalArrow (derivedRestrict u) k ∧ UniversalArrow (derivedRestrict t) (square w k)) :
    BeckChevalley s t u v where
  sq := w
  exact := by
    intro M N k hk
    obtain ⟨N', k', hk', e'⟩ := h M
    have := hk'.isIso_desc hk
    rw [← hk'.fac k, square_post]
    exact e'.post _

theorem horiz {s' : X ⟶ B} {u' : B ⟶ C} {v' : Z ⟶ C}
    (w : BeckChevalley s t u v) (w' : BeckChevalley s' u u' v') :
    BeckChevalley (s ≫ s') t u' (v ≫ v') where
  sq := w.sq.horiz_comp w'.sq
  exact := by
    intro M N k hk
    rw [square_horiz w.sq w'.sq]
    exact w.exact (w'.exact hk)

end BeckChevalley

end

end OAI.CategoryTheory.DG

/-! Module localization criterion. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

variable {A B C : DG.DGCat}

/-- Inverting module. -/
def DGModule.InvertsDenominators (S : Denominators A) (M : DGModule A) : Prop :=
  ∀ s ∈ S, Function.Bijective ((M.act s.src s.tgt).H.e s.cls)

/-- Restriction functor identifies derived categories with local modules. -/
structure LocalizesModules (S : Denominators A) (f : A ⟶ B) : Prop where
  faithful : (DGModule.homotopical_pull f).lift.Faithful
  full : (DGModule.homotopical_pull f).lift.Full
  ess (M : DGModule A) :
    (DGModule.homotopical_pull f).lift.essImage (.of M) ↔ M.InvertsDenominators S

end

end OAI.CategoryTheory.DG

/-! Elementary inverting-module facts. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

namespace DGModule

variable {A B : DG.DGCat} {M N : DGModule A} {S T : Denominators A}

theorem InvertsDenominators.mono (h : M.InvertsDenominators S) (hs : T ⊆ S) :
    M.InvertsDenominators T :=
  fun _ hs' => h _ (hs hs')

private theorem action_natural (f : M ⟶ N) (a b : A.Obj)
    (x : (A.homComplex a b).coh) (m : (M.C a).coh) :
    mapH (f.app b) ((M.act a b).H.e x m) =
      (N.act a b).H.e x (mapH (f.app a) m) := by
  obtain ⟨x, hx, rfl⟩ := (A.homComplex a b).surj x
  obtain ⟨m, hm, rfl⟩ := (M.C a).surj m
  rw [Pairing.H_cl, mapH_cl, mapH_cl, Pairing.H_cl]
  exact Cochain.cl_congr _ (f.linear x m)

theorem invertsDenominators_iff_weakEq {f : M ⟶ N} (hf : WeakEq f) :
    M.InvertsDenominators S ↔ N.InvertsDenominators S := by
  have h a := (quasi_iff_total _).mp ((weakEq_iff _).mp hf a)
  apply forall_congr' fun s => forall_congr' fun _ => ?_
  rw [← (h s.tgt).of_comp_iff', ← (h s.src).of_comp_iff (⇑((N.act _ _).H.e s.cls))]
  exact iff_of_eq (congrArg Function.Bijective (funext (action_natural f _ _ _)))

private theorem action_restrict (f : A ⟶ B) (P : DGModule B) (a b : A.Obj)
    (x : (A.homComplex a b).coh) (m : (P.C (f.obj a)).coh) :
    ((restrict f P).act a b).H.e x m =
      (P.act (f.obj a) (f.obj b)).H.e (mapH (f.map a b) x) m := by
  obtain ⟨x, hx, rfl⟩ := (A.homComplex a b).surj x
  obtain ⟨m, hm, rfl⟩ := (P.C (f.obj a)).surj m
  rw [Pairing.H_cl, mapH_cl, Pairing.H_cl]
  rfl

theorem invertsDenominators_restrict_iff_image (f : A ⟶ B) (P : DGModule B) :
    (restrict f P).InvertsDenominators S ↔ P.InvertsDenominators (S.image f) := by
  simp only [InvertsDenominators, Denominators.image, Set.forall_mem_image]
  refine forall_congr' fun s => forall_congr' fun _ =>
    iff_of_eq (congrArg Function.Bijective ?_)
  exact funext (action_restrict f P _ _ _)

end DGModule

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

namespace DGLocalization

variable {C D E : Type*} [Category C] [Category D] [Category E]

theorem same_image_iff (F : C ⥤ D) (G : D ⥤ E)
    [G.Faithful] [G.Full] :
    (F ⋙ G).Faithful ∧ (F ⋙ G).Full ∧
      (∀ Z, (F ⋙ G).essImage Z ↔ G.essImage Z) ↔
        F.IsEquivalence := by
  constructor
  · rintro ⟨_, _, h⟩
    have := Functor.Faithful.of_comp F G
    refine { full := ⟨?_⟩, essSurj := ⟨?_⟩ }
    · intro X Y f
      obtain ⟨g, hg⟩ := (F ⋙ G).map_surjective (G.map f)
      exact ⟨g, G.map_injective hg⟩
    · intro Y
      obtain ⟨X, ⟨e⟩⟩ := (h (G.obj Y)).mpr ⟨Y, ⟨Iso.refl _⟩⟩
      exact ⟨X, ⟨G.preimageIso e⟩⟩
  · intro _
    refine ⟨inferInstance, inferInstance, fun Z => ⟨?_, ?_⟩⟩
    · rintro ⟨X, e⟩
      exact ⟨F.obj X, e⟩
    · rintro ⟨Y, ⟨e⟩⟩
      obtain ⟨X, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage F Y
      exact ⟨X, ⟨G.mapIso i ≪≫ e⟩⟩

end DGLocalization

end

end OAI.CategoryTheory.DG
