module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Bed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.HomologicalComplex.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Reactor
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Weights on paired stacks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat FM Local
open Subobject CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

open Rec

section Span
variable (K : CochainComplex C ℤ)
  (U : ∀ i, Subobject (K.X i))

/-- Generated subcomplex. -/
def shoal (i : ℤ) : Subobject (K.X i) :=
  U i ⊔ (U (i-1)).push (K.d (i-1) i)

lemma le_shoal (i : ℤ) : U i ≤ shoal K U i := le_sup_left

lemma shoal_add_one (i : ℤ) :
    shoal K U (i+1) = U (i+1) ⊔ (U i).push (K.d i (i+1)) := by
  unfold shoal; rw [add_sub_cancel_right]

lemma shoal_sub : K.IsSub (shoal K U) := by
  refine .mkUp (fun i => MapsTo.sup_left_iff.mpr ⟨?_, ?_⟩)
  · rw [shoal_add_one]
    exact le_sup_right
  · rw [← MapsTo.comp_push, HomologicalComplex.d_comp_d]
    exact .zero ..

lemma shoal_le (V : ∀ i, Subobject (K.X i))
    (h : ∀ i, U i ≤ V i)
    (g : ∀ i, MapsTo (K.d i (i+1)) (U i) (V (i+1)))
    (i : ℤ) : shoal K U i ≤ V i := by
  obtain ⟨i,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨_,(sub_add_cancel ..).symm⟩
  rw [shoal_add_one]
  exact sup_le (h _) (g i)

end Span

variable {R : Stack C} {r : Reactor R}

@[instance_reducible]
def spool (r : Reactor R) (c : ℝ) : CochainComplex C ℤ :=
  of (R.slot c).term (r.d c) (r.sq c)

@[reassoc]
lemma spool_d (r : Reactor R) (c : ℝ) (i : ℤ) :
    (spool r c).d i (i+1) = r.d c i :=
  of_d _ _ _

/-- High projection killing a low residue stage. -/
def spill (R : Stack C) (a c : ℝ) (i : ℤ) :=
  𝟙 ((R.slot c).term i) - R.slide c a i ≫ R.slide a c i

end BSD.P4.Landing

namespace BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat FM Local
open Subobject CochainComplex

variable {C : Type*} [Category* C] [Abelian C] [HasColimitsOfShape ℕ C] [HasLimitsOfShape ℕᵒᵖ C]

open Rec Adic _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

lemma bill_sub (n : ℤ := 1) : Poly bill (fun i => bill (i - n)) :=
  ((Poly.refl bill).sub (.const _ n)).congr fun _ => (Int.cast_sub _ _).symm

lemma bill_add (n : ℤ := 1) : Poly bill (fun i => bill (i+n)) :=
  ((Poly.refl bill).add (.const _ n)).congr fun _ => (Int.cast_add _ _).symm

variable {D : Type*} [Category* D] [Preadditive D]

namespace Keel
variable {p : ℕ} (K : Keel C D p)

section
variable {α : Type*} {u : α → ℝ} {X Y : α → D}

lemma Safe.zero : K.Safe u (fun i => (0 : X i ⟶ Y i)) :=
  Safe.of_int (fun _ => K.int_zero _ _)

variable {K}

lemma Safe.add {f g : ∀ i, X i ⟶ Y i} (a : K.Safe u f) (b : K.Safe u g) :
    K.Safe u (fun i => f i + g i) :=
  (a.bounded.add b.bounded).congr fun _ => (K.rev.map_add ..).symm

variable {Z W : α → D}

lemma Safe.lift {f : ∀ i, X i ⟶ Y i} {g : ∀ i, X i ⟶ Z i}
    (hf : K.Safe u f) (hg : K.Safe u g) (s : ∀ i, BinSum (Y i) (Z i))
    (h : ∀ i, K.Sober (s i).fixed) :
    K.Safe u (fun i => (s i).lift (f i) (g i)) :=
  (hf.comp (.of_int fun i => (h i).inl)).add (hg.comp (.of_int fun i => (h i).inr))

lemma Safe.desc {f : ∀ i, Y i ⟶ X i} {g : ∀ i, Z i ⟶ X i}
    (hf : K.Safe u f) (hg : K.Safe u g) (s : ∀ i, BinSum (Y i) (Z i))
    (h : ∀ i, K.Sober (s i).fixed) :
    K.Safe u (fun i => (s i).desc (f i) (g i)) :=
  ((Safe.of_int fun i => (h i).fst).comp hf).add ((Safe.of_int fun i => (h i).snd).comp hg)

lemma Safe.map {f : ∀ i, X i ⟶ Z i} {g : ∀ i, Y i ⟶ W i}
    (hf : K.Safe u f) (hg : K.Safe u g)
    (s : ∀ i, BinSum (X i) (Y i)) (t : ∀ i, BinSum (Z i) (W i))
    (hs : ∀ i, K.Sober (s i).fixed) (ht : ∀ i, K.Sober (t i).fixed) :
    K.Safe u (fun i => (s i).map (t i) (f i) (g i)) :=
  (hf.desc (.zero K) s hs).lift ((Safe.zero K).desc hg s hs) t ht

end

variable {R : Stack D}

/-- Weights move between any fixed stages at polynomial cost.
Lane and slot weights match. -/
structure Weighs (r : Reactor R) : Prop where
  sober (s : ℝ) (i : ℤ) : K.Sober ((R.slot s).sum i).fixed
  move (s t : ℝ) : K.Safe bill (R.move s t)
  d (s : ℝ) : K.Safe bill (r.d s)

abbrev bunk (R : Stack D) (s : ℝ) := K.wtVec (R.slot s).term

variable {K} {r : Reactor R}

namespace Weighs

lemma slide (w : K.Weighs r) (s t : ℝ) : K.Safe bill (R.slide s t) :=
  ((w.move s t).reindex (fun i => i-1) (bill_sub 1)).map (w.move s t)
    (R.slot s).sum (R.slot t).sum (w.sober s) (w.sober t)

lemma slide_bound (w : K.Weighs r) (s t : ℝ) :
    Bounded p bill (K.bunk R s) (K.bunk R t) ((R.image K.rev).slide s t) :=
  (w.slide s t).bounded_vec.congr (R.map_slide _ s t)

lemma d_bound (w : K.Weighs r) (s : ℝ) :
    Bounded p bill (K.bunk R s) (fun i => K.bunk R s (i+1))
      (fun i => (spool (r.image K.rev) s).d i (i+1)) := by
  have step := ((w.d s).bounded.mono (.of_le (K.wtVec_le _)) (.refl ..))
  refine step.lighter.big.mono (fun i n g => ?_)
  dsimp only
  rw [spool_d]
  by_cases e : i+1=0
  · rw [show (r.image K.rev).d s i = 0 from
      ((R.image K.rev).term_neg s (show i < 0 by omega)).eq_of_src _ _]
    simp [scale_nat]
  · unfold bunk
    erw [K.wtVec_of_ne _ e]
    exact g

end Weighs

omit [HasColimitsOfShape ℕ C] [HasLimitsOfShape ℕᵒᵖ C] in
lemma shoal_lighter {X : CochainComplex C ℤ} {U V : ∀ i, Subobject (X.X i)}
    (e : Bounded p bill V (fun i => V (i+1)) (fun i => X.d i (i+1)))
    (h : Lighter p bill U V) :
    Lighter p bill (shoal X U) V := by
  have e' := (e.mono h (.refl ..)).lighter.big
  refine h.of_join ((e'.reindex (fun i => i-1) (bill_sub 1)).mono (fun i n g => ?_))
  dsimp only at g ⊢
  rw [sub_add_cancel] at g
  exact g

lemma blank_of_lighter {X : ℤ → D} {L : K.Floor X}
    (g : Lighter p bill L (K.wtVec X)) : L 0 = ⊥ := by
  obtain ⟨d,-,e⟩ := g.big.choose_poly
  have h := e 0
  rw [wtVec_zero, le_bot_iff] at h
  let f : Subobject (K.rev.obj (X 0)) → _ := scale p (d 0)
  have i : Function.Injective f :=
    Function.LeftInverse.injective ((K.tf _).scale_neg_nat_cancel _)
  apply i; rw [show f _ = _ from h]; simp [f,scale_nat]

lemma bed_of_close {X : ℤ → D} {L : K.Floor X}
    (g : Close p bill L (K.wtVec X)) : K.Bed X L :=
  ⟨blank_of_lighter g.1,g⟩

end Keel

end BSD.P4.Landing

end OAI.NumberTheory.BirchSwinnertonDyer
