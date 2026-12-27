module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Shoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Round
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Descending the roll to a joint quotient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

open SharedCat Subobject
open Local

variable {C : Type*} [Category* C]
variable {I : Type*} [Fintype I]

/-- An object presented as a retract of a finite sum. -/
structure Retinue [Preadditive C] (X : I → C) (Y : C) where
  u (i : I) : X i ⟶ Y
  v (i : I) : Y ⟶ X i
  total : ∑ i, v i ≫ u i = 𝟙 _

namespace Retinue
variable {X : I → C} {Y : C}

open Preadditive

section
variable [Preadditive C] (r : Retinue X Y)

lemma ext_left {Z : C} {f g : Y ⟶ Z} (h : ∀ i, r.u i ≫ f = r.u i ≫ g) :
    f = g := by
  rw [← id_comp f, ← id_comp g, ← r.total, sum_comp, sum_comp]
  simp only [assoc, h]

def act (x : ∀ i, X i ⟶ X i) : Y ⟶ Y := ∑ i, r.v i ≫ x i ≫ r.u i

/-- Action on each component descends. -/
def Desc (x : ∀ i, X i ⟶ X i) : Prop :=
  ∀ i, x i ≫ r.u i = r.u i ≫ r.act x

lemma desc_diagonal {x : ∀ i, X i ⟶ X i} (off : ∀ i j, i ≠ j → r.u i ≫ r.v j = 0)
    (h : ∀ i, (r.u i ≫ r.v i) ≫ x i ≫ r.u i = x i ≫ r.u i) :
    r.Desc x := by
  intro i
  rw [act, comp_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← assoc, h]
  · intro j _ e
    rw [← assoc, off i j e.symm, zero_comp]

lemma act_id {x : ∀ i, X i ⟶ X i} (h : ∀ i, x i = 𝟙 _) : r.act x = 𝟙 _ := by
  simp only [act, h, id_comp, r.total]

variable {r}

lemma act_comp {x y : ∀ i, X i ⟶ X i} (h : r.Desc y) :
    r.act (fun i => x i ≫ y i) = r.act x ≫ r.act y := by
  rw [act, act, sum_comp]
  simp only [assoc, h _]

lemma Desc.iso {x : ∀ i, X i ⟶ X i} [∀ i, IsIso (x i)]
    (h : r.Desc x) (k : r.Desc (fun i => inv (x i))) :
    IsIso (r.act x) := by
  refine ⟨r.act (fun i => inv (x i)), ?_, ?_⟩
  · rw [← act_comp k]; exact r.act_id (fun _ => IsIso.hom_inv_id _)
  · rw [← act_comp h]; exact r.act_id (fun _ => IsIso.inv_hom_id _)

variable (r)

def image {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Retinue (fun i => F.obj (X i)) (F.obj Y) where
  u i := F.map (r.u i)
  v i := F.map (r.v i)
  total := by simp only [← F.map_comp, ← F.map_sum, r.total, F.map_id]

end

variable [Abelian C] (r : Retinue X Y)
variable {U : ∀ i, Subobject (X i)} {V : Subobject Y}

omit [Fintype I] in
private lemma sum_mapsTo {A B : C} {S : Subobject A} {T : Subobject B}
    {f : I → (A ⟶ B)} (h : ∀ i, MapsTo (f i) S T) (s : Finset I) :
    MapsTo (∑ i ∈ s, f i) S T := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero ..
  | insert i s e ih => rw [Finset.sum_insert e]; exact (h i).add ih

lemma mapsTo {A : C} {T : Subobject A} {f : Y ⟶ A}
    (in_ : ∀ i, MapsTo (r.v i) V (U i))
    (test : ∀ i, MapsTo (r.u i ≫ f) (U i) T) :
    MapsTo f V T := by
  rw [← id_comp f, ← r.total, sum_comp]
  refine sum_mapsTo (fun i => ?_) _
  rw [assoc]
  exact (in_ i).comp (test i)


structure Fits (U : ∀ i, Subobject (X i)) (V : Subobject Y) : Prop where
  u (i) : MapsTo (r.u i) (U i) V
  v (i) : MapsTo (r.v i) V (U i)

variable {r}

def Fits.restrict (h : r.Fits U V) : Retinue (fun i => (U i : C)) (V : C) where
  u i := (h.u i).restrict
  v i := (h.v i).restrict
  total := by
    rw [← cancel_mono V.arrow, sum_comp, id_comp]
    simp only [assoc, MapsTo.restrict_arrow, MapsTo.restrict_arrow_assoc,
      ← comp_sum, r.total, comp_id]

lemma Fits.move (h : r.Fits U V) {U' V'} (k : r.Fits U' V')
    {x : ∀ i, X i ⟶ X i} {y : Y ⟶ Y}
    (e : ∀ i, x i ≫ r.u i = r.u i ≫ y)
    (hx : ∀ i, MapsTo (x i) (U i) (U' i)) : MapsTo y V V' := by
  refine r.mapsTo h.v (fun i => ?_)
  rw [← e]
  exact (hx i).comp (k.u i)

end Retinue

variable [Abelian C] {p : Nat.Primes}

namespace Retinue

section
variable {X : I → ℕᵒᵖ ⥤ C} {Y : ℕᵒᵖ ⥤ C}
  {U : ∀ i, ℝ → ℝ → Levels (X i)}
  {V : ℝ → ℝ → Levels Y}
  (r : Retinue X Y)

abbrev atLevel (m : ℕᵒᵖ) : Retinue (fun i => (X i).obj m) (Y.obj m) :=
  r.image ((evaluation _ _).obj m)

/-- Witness for descent of the shifts from a finite family of towers. -/
structure Tumbles (roll : ∀ i, Roll p (U i)) (V : ℝ → ℝ → Levels Y) (height : ℕ) : Prop where
  tall (i) : (roll i).height = height
  desc (n : ℕ) : r.Desc (fun i => (roll i).x n)
  back (n : ℕ) : r.Desc (fun i => inv ((roll i).x n))
  fits (s d : ℝ) (m) : (r.atLevel m).Fits (fun i => U i s d m) (V s d m)

namespace Tumbles
variable {r} {roll : ∀ i, Roll p (U i)}
variable {height : ℕ}
variable (h : r.Tumbles roll V height)

abbrev y (_h : r.Tumbles roll V height) (n : ℕ) := r.act (fun i => (roll i).x n)

lemma comm (n : ℕ) (m : ℕᵒᵖ) (i) :
    ((roll i).x n).app m ≫ (r.u i).app m = (r.u i).app m ≫ (h.y n).app m :=
  NatTrans.congr_app (h.desc n i) _

lemma iso (n : ℕ) (m : ℕᵒᵖ) : IsIso ((h.y n).app m) := by
  have : IsIso (h.y n) := (h.desc n).iso (h.back n)
  infer_instance

private lemma inv_test {A B : C} (f : A ⟶ B) [IsIso f] (S T) :
    T ≤ S.push f ↔ MapsTo (inv f) T S :=
  (iff_of_eq (congrArg (T ≤ ·) (push_iso (asIso f) S))).trans
    push_le_iff_le_pull.symm

open Preadditive

def carried : Roll p V where
  height := height
  x := h.y
  x_zero m := NatTrans.congr_app
    (r.act_id (fun i => NatTrans.ext (funext ((roll i).x_zero)))) m
  x_add a b m := NatTrans.congr_app (show h.y (a+b) = h.y a ≫ h.y b by
    rw [y,y,y, ← act_comp (h.desc b)]
    exact congrArg r.act (funext fun i =>
      NatTrans.ext (funext ((roll i).x_add a b)))) m
  x_iso := h.iso
  push_x_le n m s d := (h.fits s d m).move (h.fits _ _ _) (h.comm n m)
    (fun i => (roll i).push_x_le ..)
  le_push_x n m s d := by
    have := h.iso n m
    rw [inv_test]
    refine (h.fits _ _ _).move (h.fits s d m) ?_
      (fun i => (inv_test _ _ _).mp ((roll i).le_push_x n m s d))
    intro i
    rw [← cancel_mono ((h.y n).app m), assoc, assoc, IsIso.inv_hom_id, comp_id]
    change _ ≫ (r.u i).app m ≫ _ = _
    rw [← h.comm, IsIso.inv_hom_id_assoc]
    rfl
  step n m d :=
    (h.fits _ _ _).move (h.fits _ _ _) (fun i => by
      rw [h.tall]
      refine SharedCat.Adic.iter_sq ?_ _
      rw [sub_comp, comp_sub, comp_nsmul, nsmul_comp, id_comp, comp_id]
      exact congrArg₂ _ (h.comm ..) rfl)
      (fun i => (roll i).step ..)

end Tumbles

variable [HasLimitsOfShape ℕᵒᵖ C]

local instance : (lim (J := ℕᵒᵖ) (C := C)).Additive :=
  Functor.additive_of_preserves_binary_products _

abbrev atLimit : Retinue (fun i => limit (X i)) (limit Y) := r.image lim

variable [SubobjectComplete C]

lemma fits_bed {U : ∀ i, Levels (X i)} {V : Levels Y}
    (h : ∀ m, (r.atLevel m).Fits (fun i => U i m) (V m)) :
    r.atLimit.Fits (fun i => bed (U i)) (bed V) where
  u i := bed.map_lim (r.u i) (fun m => (h m).u i)
  v i := bed.map_lim (r.v i) (fun m => (h m).v i)

end

open Landing Ripple
variable [HasLimitsOfShape ℕᵒᵖ C]
variable {X : I → C} {Y : C}
variable {A : ∀ i, Slot p (X i)} {B : Slot p Y}

structure Plays (r : Retinue X Y) (A : ∀ i, Slot p (X i)) (B : Slot p Y) : Prop where
  fits (s d : ℝ) : r.Fits (fun i => (A i).U s d) (B.U s d)
  sync (i : I) (n : ℕ) : (A i).x n ≫ r.u i = r.u i ≫ B.x n

namespace Plays
variable {r : Retinue X Y} (h : r.Plays A B)

include h

lemma path (i : I) : Paths (A i) B (r.u i) :=
  fun s => ⟨s,(h.fits s 0).u i⟩

lemma kills {D : C} {x : Ripple B D} {b dly : ℕ}
    (k : ∀ i, (x.pre (h.path i)).Kills b dly) : x.Kills b dly := by
  intro s
  apply (h.fits s 0).restrict.ext_left
  intro i
  rw [comp_zero]
  exact (k i).test (h.sync i) ((h.fits s 0).u i)

end Plays

section
variable {Z : I → ℕᵒᵖ ⥤ C} {W : ℕᵒᵖ ⥤ C}
  {U : ∀ i, ℝ → ℝ → Levels (Z i)}
  {V : ℝ → ℝ → Levels W}
  {r : Retinue Z W}
  [Replete C] [SubobjectComplete C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  {roll : ∀ i, Roll p (U i)}

lemma Tumbles.plays {height : ℕ} (h : r.Tumbles roll V height)
    (a : ∀ i, Shoal p (U i)) (b : Shoal p V) (β : ℝ) :
    r.atLimit.Plays (fun i => (a i).slot (roll i) β) (b.slot h.carried β) where
  fits s d := r.fits_bed (h.fits s (depth p β d))
  sync i n := by
    change lim.map _ ≫ lim.map _ = lim.map _ ≫ lim.map _
    rw [← lim.map_comp, ← lim.map_comp]
    exact congrArg lim.map (h.desc n i)

end

end Retinue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice
