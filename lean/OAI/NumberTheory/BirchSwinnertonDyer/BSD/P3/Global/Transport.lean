module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

open Subobject

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {ι : Type} [Fintype ι]

section
variable {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma Rows.fmap_part (r : Rows ι X Y) (U : Subobject X) (i) :
    (r.part i U).fmap F = (r.fmap F).part i (U.fmap F) := by
  simp only [part, fmap_push, fmap_inf, vanish, fmap_finset_inf, fmap_kernel, fmap_π]

omit [PreservesFiniteColimits F] in
lemma maps_fmap_iff (U : Subobject X) (V : Subobject Y) (g : F.obj X ⟶ F.obj Y) :
    MapsTo g (U.fmap F) (V.fmap F) ↔ F.map U.arrow ≫ g ≫ F.map V.proj = 0 := by
  have e : V.fmap F = kernelSubobject (F.map V.proj) := by rw [← fmap_kernel, kernel_proj]
  rw [MapsTo, e, fmap_def, ← Subobject.image_comp, image_le_kernel_iff, Category.assoc]

end

/-- Relation of sending a cut into another, on all arrays. -/
structure Crossing (X Y : C) where
  sends (c : Tray C) : Subobject (c.obj X) → Subobject (c.obj Y) → Prop
  bot {c} : sends c ⊥ ⊥
  top {c} : sends c ⊤ ⊤
  sup {c U V U' V'} : sends c U V → sends c U' V' → sends c (U ⊔ U') (V ⊔ V')
  inf {c U V U' V'} : sends c U V → sends c U' V' → sends c (U ⊓ U') (V ⊓ V')
  next {c U V} : sends c U V → ∀ (ι : Type) [Fintype ι],
    sends (c.next ι) ((std _ ι).cut U) ((std _ ι).cut V)
  cols {ι : Type} [Fintype ι] {U V} : sends (.of ι) U V → ∀ c : Tray C,
    sends (c.next ι) (((c.rows X).cols ι).cut U) (((c.rows Y).cols ι).cut V)

def straight (q : X ⟶ Y) : Crossing X Y where
  sends c := MapsTo (c.map q)
  bot := .bot ..
  top := .top ..
  sup := MapsTo.sup
  inf := MapsTo.inf
  next h _ _ := (matches_amap ..).maps h
  cols h c := ((c.uniform q).fmap _).maps h

namespace Action

variable (a : Action X)

/-- Action along a tray. -/
def along (c : Tray C) := ((c.rows X).fmap a.F).diag ((c.rows X).fmap a.F) a.f

lemma matches_along (c : Tray C) :
    ((c.rows X).fmap a.F).Matches ((c.rows X).fmap a.F) (a.along c) a.f :=
  Rows.matches_diag ..

lemma along_of (ι : Type) [Fintype ι] : a.along (.of ι) = a.diag ι := by
  simp only [along, Rows.diag, Rows.lift, Category.assoc]; rfl

lemma copy {c d : Tray C} {r : Rows ι (d.obj X) (c.obj X)}
    (hr : r.Refines (d.rows X) (c.rows X))
    {U V} (h : MapsTo (a.along c) (fmap a.F U) (fmap a.F V)) :
    MapsTo (a.along d) ((r.cut U).fmap a.F) ((r.cut V).fmap a.F) := by
  rw [Rows.fmap_cut, Rows.fmap_cut]
  exact ((hr.fmap a.F).matches (a.matches_along d) (a.matches_along c)).maps h

def diagonal : Crossing X X where
  sends c U V := MapsTo (a.along c) (U.fmap a.F) (V.fmap a.F)
  bot {c} := by rw [fmap_bot]; exact .bot ..
  top {c} := by rw [fmap_top]; exact .top ..
  sup h k := by rw [fmap_sup,fmap_sup]; exact h.sup k
  inf h k := by rw [fmap_inf,fmap_inf]; exact h.inf k
  next {c} _ _ h ι _ := a.copy (c.refines_left (.of ι) _) h
  cols {ι} _ _ _ h c := a.copy (c.refines_right (.of ι) _) h

lemma sends_many {κ : Type} [Fintype κ] (U : κ → Subobject (arr X ι)) (V)
    (h : ∀ i, ∃ W, a.SendsArray (U i) W ∧ W ≤ V) :
    a.diagonal.sends (.of ι) (Finset.univ.sup U) V := by
  change MapsTo (a.along (.of ι)) (fmap _ (Finset.univ.sup U)) (fmap _ V)
  rw [along_of, MapsTo, fmap_finset_sup, push_finset_sup]
  refine Finset.sup_le (fun i _ => ?_)
  obtain ⟨W,g,e⟩ := h i
  exact le_trans ((maps_fmap_iff a.F (U i) W _).mpr g) (fmap_mono _ e)

lemma sends_part {c : Tray C} {U V} (h : a.diagonal.sends c U V) (i)
    {W} (hw : (c.rows X).part i V ≤ W) : a.Sends ((c.rows X).part i U) W := by
  apply (maps_fmap_iff ..).mp
  refine MapsTo.mono_right ?_ (fmap_mono _ hw)
  rw [Rows.fmap_part, Rows.fmap_part]
  exact (a.matches_along c).part h i

end Action

def Stair.Same (c : Tray C) {n : ℕ} (q : Crossing X Y)
    (F : Stair n (c.obj X)) (G : Stair n (c.obj Y)) :=
  ∀ i, q.sends c (F i) (G i)

lemma Stair.Same.advance {c : Tray C} {n : ℕ} {q : Crossing X Y} {F G}
    (h : Stair.Same (n := n) c q F G) {U V} (e : q.sends (.of ι) U V) :
    Stair.Same (c.next ι) q (F.advance c U) (G.advance c V)
  | 0 => q.top
  | i+1 => q.sup (q.next (h (i+1)) ι) (q.inf (q.next (h i) ι) (q.cols e c))

universe d v

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {t : Stats C} {T : RTests σ} {n : ℕ}

lemma Crossing.stairs {L : T.Tape n} (q : Crossing X Y)
    {U : L.Tests X} {V : L.Tests Y}
    (h : ∀ i, q.sends (.of _) (U i) (V i)) :
    Stair.Same (L.tray C) q (L.run U) (L.run V) := by
  induction n with
  | zero =>
    intro i
    simp only [RTests.Tape.run, Stair.start_apply]
    split
    · exact q.top
    · exact q.bot
  | succ n ih =>
    exact (ih (L := L.tail) (fun i => h i.succ)).advance (h 0)

namespace Clash

variable {D : Clash.{d,v} σ t} {a : ℝ} {L : D.T.Tape n}

lemma Selected.projects (h : D.Selected a L) (P) :
    Stair.Same (L.tray C) (straight D.U.proj) (L.stairs D.src P) (L.stairs D.tgt P) :=
  Crossing.stairs _ (fun i => (RTests.patch_push (h.fit i).eqv _).le)

end Clash

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
