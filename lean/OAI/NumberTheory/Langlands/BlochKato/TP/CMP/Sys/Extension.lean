module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Palm

/-!
# Extending from short fans

Families on short fans as in Synthetic II Lemma 12.3.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function

namespace Sys
variable {R : Type} [Ring R] {h : ℝ}

/-- Sections of the extension to an area are matching families on
contained short fans. -/
def families (G : Germ R h) (A : Area) :
    Submodule R (∀ D : ShortFan h, PLift (D.1.area ≤ A) → G.val D) where
  carrier := {x | ∀ {D E : ShortFan h} (p : D ≤ E) (ed : D.1.area ≤ A)
    (ee : E.1.area ≤ A), G.res p (x E ⟨ee⟩) = x D ⟨ed⟩}
  zero_mem' := fun p _ _ ↦ map_zero (G.res p)
  add_mem' hx hy := by
    intro D E p d e
    exact (map_add (G.res p) _ _).trans (congrArg₂ (· + ·) (hx p d e) (hy p d e))
  smul_mem' a _ hx := by
    intro D E p d e
    exact (map_smul (G.res p) a _).trans (congrArg (a • ·) (hx p d e))

def dropFamilies (G : Germ R h) {A B} (p : A ≤ B) :
    G.families B →ₗ[R] G.families A where
  toFun x := ⟨fun D d ↦ x.val D ⟨d.down.trans p⟩,
    fun e a b ↦ x.property e (a.trans p) (b.trans p)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extend (G : Germ R h) : Sys R Area where
  val A := Ob.of R (G.families A)
  res p := G.dropFamilies p
  res_self _ := rfl
  res_res _ _ _ := rfl

/-- Read on a contained short fan. -/
def evalShort (G : Germ R h) {A : Area} (D : ShortFan h) (d : D.1.area ≤ A) :
    G.extend.val A →ₗ[R] G.val D where
  toFun x := x.val D ⟨d⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalShort_res (G : Germ R h) {A B} (p : A ≤ B)
    (D) (d : D.1.area ≤ A) (x) :
    G.evalShort D d (G.extend.res p x) = G.evalShort D (d.trans p) x := rfl

lemma res_evalShort (G : Germ R h) {A D E} (p : D ≤ E) (e : E.1.area ≤ A) (x) :
    G.res p (G.evalShort E e x) = G.evalShort D ((Fan.area_mono p).trans e) x :=
  x.property p _ e

lemma ext_evalShort (G : Germ R h) {A} (x y : G.extend.val A)
    (hyp : ∀ D d, G.evalShort D d x = G.evalShort D d y) : x = y :=
  Subtype.ext <| funext fun D ↦ funext fun d ↦ hyp D d.down

def counit (G : Germ R h) : (G.extend.germ h).Hom G where
  app D := G.evalShort D le_rfl
  map_res p x := (G.res_evalShort p le_rfl x).symm

variable {X : Sys R Area} {G : Germ R h}

lemma counit_bijective (G : Germ R h) (D) : Bijective (G.counit.app D) := by
  constructor
  · intro x y eq
    have e : G.evalShort D le_rfl x = G.evalShort D le_rfl y := eq
    apply G.ext_evalShort
    intro E p
    have ed : E ≤ D := Fan.area_le_area.mp p
    rw [← G.res_evalShort ed le_rfl, ← G.res_evalShort ed le_rfl, e]
  · intro x
    refine ⟨⟨fun _ p ↦ G.res (Fan.area_le_area.mp p.down) x, ?_⟩, G.res_self x⟩
    exact fun p _ _ ↦ G.res_res p _ x

/-- Map into the extension by restriction and then the given germ map. -/
def Hom.lift (f : (X.germ h).Hom G) : X.Hom G.extend where
  app A := {
    toFun x := ⟨fun D d ↦ f.app D (X.res d.down x), by
      intro D E p d e
      rw [← f.map_res]
      change f.app D (X.res _ (X.res e x)) = _
      rw [X.res_res]⟩
    map_add' x y := Subtype.ext <| funext fun D ↦ funext fun d ↦
      map_add ((f.app D).comp (X.res d.down)) x y
    map_smul' a x := Subtype.ext <| funext fun D ↦ funext fun d ↦
      map_smul ((f.app D).comp (X.res d.down)) a x }
  map_res {A B} p x := Subtype.ext <| funext fun D ↦ funext fun d ↦
    congrArg (f.app D) (X.res_res _ _ _)

lemma evalShort_lift (f : (X.germ h).Hom G) (A) (x) (D) (d) :
    G.evalShort D d (f.lift.app A x) = f.app D (X.res d x) := rfl

lemma counit_lift (f : (X.germ h).Hom G) (D) (x : (X.germ h).val D) :
    G.counit.app D ((f.lift.germ h).app D x) = f.app D x :=
  congrArg (f.app D) (X.res_self _)

def unit (X : Sys R Area) (h) : X.Hom (X.germ h).extend :=
  (Hom.id (X.germ h)).lift

def Hom.extend {G' : Germ R h} (f : G.Hom G') : G.extend.Hom G'.extend :=
  (f.comp G.counit).lift
lemma counit_extend {G' : Germ R h} (f : G.Hom G') (D) (x) :
    G'.counit.app D ((f.extend.germ h).app D x) = f.app D (G.counit.app D x) :=
  counit_lift _ _ _

lemma counit_unit (X : Sys R Area) (D : ShortFan h) (x) :
    (X.germ h).counit.app D (((X.unit h).germ h).app D x) = x :=
  counit_lift _ _ _

/-- If the target is a sheaf and h > 0, promotes a map on short fans to
one on the entire area presheaf. -/
def Hom.promote {Y : Sys R Area} (f : (X.germ h).Hom (Y.germ h)) : X.Hom Y :=
  (Y.unit h).symm?.comp f.lift

variable {A B C D : Area}

lemma Sheaf.bot (xs : X.Sheaf) : Subsingleton (X.val ⊥) where
  allEq x y := xs.unique (ι := Empty) (B := Empty.elim)
    (fun i ↦ i.elim) bot_le x y (fun i ↦ i.elim)

/-- Gluing on the union of two areas. -/
lemma Sheaf.pulls (xs : X.Sheaf) (b : B ≤ A) (c : C ≤ A)
    (p : D ≤ B) (q : D ≤ C) (cover : A ≤ B ⊔ C) (overlap : B ⊓ C ≤ D) :
    X.Pulls b c p q := by
  intro x y compat
  let U : Bool → Area | false => B | true => C
  let u (i) : U i ≤ A := by cases i; exact b; exact c
  have v : A ≤ ⨆ i, U i := cover.trans <|
    sup_le (le_iSup U false) (le_iSup U true)
  let z : ∀ i, X.val (U i) | false => x | true => y
  have m : X.Matches z := by
    rintro (_|_) (_|_)
    · rfl
    · simpa only [res_res] using congrArg (X.res overlap) compat
    · simpa only [res_res] using
        congrArg (X.res ((inf_comm C B).le.trans overlap)) compat.symm
    · rfl
  obtain ⟨w,hw⟩ := xs.glue u v z m
  refine ⟨w, ⟨hw false, hw true⟩, ?_⟩
  rintro w' ⟨e, f⟩
  apply xs.unique u v
  intro i
  rw [hw]
  cases i
  · exact e
  · exact f

end Sys

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
