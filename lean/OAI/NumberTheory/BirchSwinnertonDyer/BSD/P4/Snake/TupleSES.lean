module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.RegularSES
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore

/-!
# Short exact sequences of tuples

`PosSys.TermSES f g` and `NegSys.TermSES f g`: termwise short
exact. Then `.tuple`.

`slotSES` lemma. Also assembly of a kernel system (negative)
or cokernel system (positive) from specified vertex SES.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {K L : Finset ι} {i j : ι}  {F G : List (Edge ι)}

variable {X H Y : Bundle S C}

/-- A short exact sequence of bundles stays so on a forest. -/
lemma slotSES (f : On [] X H) (g : On [] H Y) (h : IsSES f.hom g.hom) (w : Forest F) :
    IsSES (f.ar F .nil) (g.ar F .nil) := by
  rw [f.ar_eq, g.ar_eq]
  exact (Y.regular w).ses h

lemma twSES {X H Y : T ⥤ C} {f : X ⟶ H} {g : H ⟶ Y}
    (h : IsSES f g) (d : T) :
    IsSES (twMap f d) (twMap g d) :=
  .of_app fun t => h.app (t + d)

private lemma zero_ses {X Y Z : C} (x : IsZero X) (y : IsZero Y) (z : IsZero Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) : IsSES f g :=
  ⟨⟨x.eq_of_src _ _, by exact ShortComplex.exact_of_isZero_X₂ _ y⟩,
    ⟨fun _ _ _ => x.eq_of_tgt _ _⟩, ⟨fun _ _ _ => z.eq_of_src _ _⟩⟩

variable [LinearOrder ι]

namespace NegSys

variable {X Y Z : NegSys S C K}

def TermSES (f : Hom [] X Y) (g : Hom [] Y Z) : Prop :=
  ∀ ⦃i⦄ (hi : i ∈ K), IsSES (f.v hi).hom (g.v hi).hom

section
variable {f : Hom [] X Y} {g : Hom [] Y Z} (h : TermSES f g)
include h

lemma TermSES.sub (s : L ⊆ K) : TermSES (f.sub s) (g.sub s) :=
  fun _ hi => h (s hi)

lemma TermSES.slot (hi : i ∈ K) (w : Forest F) :
    IsSES ((f.v hi).ar F .nil) ((g.v hi).ar F .nil) :=
  slotSES _ _ (h hi) w

@[reassoc]
lemma TermSES.zero : (f.map .nil).hom ≫ (g.map .nil).hom = 0 := by
  apply X.hom_ext
  intro i hi
  rw [f.map_leg_hom_assoc, g.map_leg_hom, (h hi).zero_assoc, zero_comp, comp_zero]

lemma TermSES.tuple :
    IsSES (f.map .nil).hom (g.map .nil).hom := by
  induction K using Snoc.induction with
  | empty => exact zero_ses X.isZero Y.isZero Z.isZero _ _
  | step L K j w ih =>
    exact (X.step w).ses.nine_mid (Y.step w).ses (Z.step w).ses
      (ih (h.sub w.sub)) (twSES (h w.mem) _) h.zero
      (f.map_res_hom w.sub) (f.gr w).symm
      (g.map_res_hom w.sub) (g.gr w).symm

end

/-- Data to build a kernel system. -/
structure Kernel (p : Hom [] Y Z) where
  v {i : ι} (hi : i ∈ K) : Bundle S C
  u {i : ι} (hi : i ∈ K) : On [] (v hi) (Y.v hi)
  ses {i : ι} (hi : i ∈ K) : IsSES (u hi).hom (p.v hi).hom

namespace Kernel

variable {p : Hom [] Y Z} (E : Kernel p)

lemma slot (hi : i ∈ K) (w : Forest F) :
    IsSES ((E.u hi).ar F .nil) ((p.v hi).ar F .nil) :=
  slotSES _ _ (E.ses hi) w

lemma exists_t (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) :
    ∃ f : On [(i,j)] (E.v hj) (E.v hi),
      f.ar _ .refl ≫ (E.u hi).ar [(i,j)] .nil =
      (E.u hj).ar [(i,j)] .nil ≫ (Y.t hi hj lt).ar _ .refl := by
  have w : Forest [(i,j)] := by simp
  let b := (E.u hj).ar [(i,j)] .nil ≫ (Y.t hi hj lt).ar _ .refl
  have hb : b ≫ (p.v hi).ar [(i,j)] .nil = 0 := by
    dsimp only [b]
    rw [Category.assoc, ← p.sq, (E.slot hj w).zero_assoc, zero_comp]
  refine ⟨.of ((E.slot hi w).lift b hb), ?_⟩
  rw [On.of_ar]
  exact (E.slot hi w).lift_f b hb

def t (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) :
    On [(i,j)] (E.v hj) (E.v hi) :=
  (E.exists_t hi hj lt).choose

@[reassoc]
lemma t_comm (hi : i ∈ K) (hj : j ∈ K) (lt : i < j)
    (e : S.Covers F [(i,j)]) :
    (E.t hi hj lt).ar F e ≫ (E.u hi).ar F .nil =
    (E.u hj).ar F .nil ≫ (Y.t hi hj lt).ar F e :=
  On.square e .refl .nil .nil .refl (E.exists_t hi hj lt).choose_spec

abbrev sys : NegSys S C K where
  v := E.v
  t := E.t
  guard := Y.guard
  tri {i j k} hi hj hk ij jk _ _ b c := by
    have w : Forest [(i,k),(j,k)] := by simp [ij.ne']
    have a := Scene.Covers.guard (Y.guard hi hj hk ij jk) .head .tail
    apply On.tri (c.cons b) .tail a .head
    have := (E.slot hi w).mono
    rw [← cancel_mono ((E.u hi).ar _ .nil), Category.assoc, E.t_comm, E.t_comm_assoc,
      E.t_comm, Y.tri]

abbrev hom : Hom [] E.sys Y where
  v := E.u
  sq hi hj lt _ _ e := (E.t_comm hi hj lt e).symm

lemma exact : TermSES E.hom p :=
  fun _ hi => E.ses hi

end Kernel

section
variable {X' Y' Z' : NegSys S C K}
  {f : Hom [] X Y} {g : Hom [] Y Z}
  {f' : Hom [] X' Y'} {g' : Hom [] Y' Z'}

/-- If the square commutes vertexwise for a putative map of kernel terms,
it is automatically a system map. -/
lemma TermSES.square
    (s : TermSES f' g') (b : Hom [] Y Y')
    (a : ∀ ⦃i⦄ (hi : i ∈ K), On [] (X.v hi) (X'.v hi))
    (h : ∀ ⦃i⦄ (hi : i ∈ K),
      (a hi).hom ≫ (f'.v hi).hom = (f.v hi).hom ≫ (b.v hi).hom)
    (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) (e : S.Covers F [(i,j)]) :
    (a hj).ar F .nil ≫ (X'.t hi hj lt).ar F e =
    (X.t hi hj lt).ar F e ≫ (a hi).ar F .nil := by
  have c (k : ι) (hk : k ∈ K) :
      (a hk).ar [(i,j)] .nil ≫ (f'.v hk).ar _ .nil =
      (f.v hk).ar [(i,j)] .nil ≫ (b.v hk).ar _ .nil :=
    On.square .nil .nil .nil .nil .nil (h hk)
  apply On.square e .nil .refl .refl .nil
  have := (s.slot hi (F := [(i,j)]) (by simp)).mono
  rw [← cancel_mono ((f'.v hi).ar _ .nil)]
  rw [Category.assoc, Category.assoc, ← f'.sq, c,
    ← Category.assoc, c, Category.assoc, b.sq, f.sq_assoc]

end

end NegSys

namespace PosSys

variable {X Y Z : PosSys S C K}

def TermSES (f : Hom [] X Y) (g : Hom [] Y Z) : Prop :=
  ∀ ⦃i⦄ (hi : i ∈ K), IsSES (f.v hi).hom (g.v hi).hom

section
variable {f : Hom [] X Y} {g : Hom [] Y Z} (h : TermSES f g)
include h

lemma TermSES.sub (s : L ⊆ K) : TermSES (f.sub s) (g.sub s) :=
  fun _ hi => h (s hi)

lemma TermSES.slot (hi : i ∈ K) (w : Forest F) :
    IsSES ((f.v hi).ar F .nil) ((g.v hi).ar F .nil) :=
  slotSES _ _ (h hi) w

@[reassoc]
lemma TermSES.zero : (f.map .nil).hom ≫ (g.map .nil).hom = 0 := by
  apply Z.hom_ext
  intro i hi
  rw [Category.assoc, g.map_leg_hom, f.map_leg_hom_assoc, (h hi).zero, zero_comp, comp_zero]

lemma TermSES.tuple :
    IsSES (f.map .nil).hom (g.map .nil).hom := by
  induction K using Snoc.induction with
  | empty => exact zero_ses X.isZero Y.isZero Z.isZero _ _
  | step L K j w ih =>
    exact (X.step w).ses.nine_mid (Y.step w).ses (Z.step w).ses
      (twSES (h w.mem) _) (ih (h.sub w.sub)) h.zero
      (f.gr w) (f.map_res_hom w.sub).symm
      (g.gr w) (g.map_res_hom w.sub).symm

end

/-- Data to build a cokernel system. -/
structure Cokernel (p : Hom [] Z Y) where
  v {i : ι} (hi : i ∈ K) : Bundle S C
  u {i : ι} (hi : i ∈ K) : On [] (Y.v hi) (v hi)
  ses {i : ι} (hi : i ∈ K) : IsSES (p.v hi).hom (u hi).hom

namespace Cokernel

variable {p : Hom [] Z Y} (E : Cokernel p)

lemma slot (hi : i ∈ K) (w : Forest F) :
    IsSES ((p.v hi).ar F .nil) ((E.u hi).ar F .nil) :=
  slotSES _ _ (E.ses hi) w

lemma exists_t (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) :
    ∃ f : On [(i,j)] (E.v hi) (E.v hj),
      (E.u hi).ar [(i,j)] .nil ≫ f.ar _ .refl =
      (Y.t hi hj lt).ar _ .refl ≫ (E.u hj).ar [(i,j)] .nil := by
  have w : Forest [(i,j)] := by simp
  let b := (Y.t hi hj lt).ar _ .refl ≫ (E.u hj).ar [(i,j)] .nil
  have hb : (p.v hi).ar [(i,j)] .nil ≫ b = 0 := by
    dsimp only [b]
    rw [p.sq_assoc, (E.slot hj w).zero, comp_zero]
  refine ⟨.of ((E.slot hi w).desc b hb), ?_⟩
  rw [On.of_ar]
  exact (E.slot hi w).g_desc b hb

def t (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) :
    On [(i,j)] (E.v hi) (E.v hj) :=
  (E.exists_t hi hj lt).choose

@[reassoc]
lemma t_comm (hi : i ∈ K) (hj : j ∈ K) (lt : i < j)
    (e : S.Covers F [(i,j)]) :
    (E.u hi).ar F .nil ≫ (E.t hi hj lt).ar F e =
    (Y.t hi hj lt).ar F e ≫ (E.u hj).ar F .nil :=
  On.square e .nil .refl .refl .nil (E.exists_t hi hj lt).choose_spec

abbrev sys : PosSys S C K where
  v := E.v
  t := E.t
  guard := Y.guard
  tri {i j k} hi hj hk ij jk _ _ b c := by
    have w : Forest [(i,k),(j,k)] := by simp [ij.ne']
    have a := Scene.Covers.guard (Y.guard hi hj hk ij jk) .head .tail
    apply On.tri (c.cons b) a .tail .head
    have := (E.slot hi w).epi
    rw [← cancel_epi ((E.u hi).ar _ .nil), E.t_comm_assoc, E.t_comm, E.t_comm, Y.tri_assoc]

abbrev hom : Hom [] Y E.sys where
  v := E.u
  sq hi hj lt _ _ e := (E.t_comm hi hj lt e)

lemma exact : TermSES p E.hom :=
  fun _ hi => E.ses hi

end Cokernel

section
variable {X' Y' Z' : PosSys S C K}
  {f : Hom [] Y X} {g : Hom [] Z Y}
  {f' : Hom [] Y' X'} {g' : Hom [] Z' Y'}

/-- If the square commutes vertexwise for a putative map of cokernel terms,
it is automatically a system map. -/
lemma TermSES.square
    (s : TermSES g' f') (b : Hom [] Y' Y)
    (a : ∀ ⦃i⦄ (hi : i ∈ K), On [] (X'.v hi) (X.v hi))
    (h : ∀ ⦃i⦄ (hi : i ∈ K),
      (f'.v hi).hom ≫ (a hi).hom = (b.v hi).hom ≫ (f.v hi).hom)
    (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) (e : S.Covers F [(i,j)]) :
    (X'.t hi hj lt).ar F e ≫ (a hj).ar F .nil =
    (a hi).ar F .nil ≫ (X.t hi hj lt).ar F e := by
  have c (k : ι) (hk : k ∈ K) :
      (f'.v hk).ar _ .nil ≫ (a hk).ar [(i,j)] .nil =
      (b.v hk).ar _ .nil ≫ (f.v hk).ar [(i,j)] .nil :=
    On.square .nil .nil .nil .nil .nil (h hk)
  apply On.square e .refl .nil .nil .refl
  have := (s.slot hi (F := [(i,j)]) (by simp)).epi
  rw [← cancel_epi ((f'.v hi).ar _ .nil)]
  rw [f'.sq_assoc, c, ← Category.assoc ((f'.v hi).ar _ .nil), c, Category.assoc,
    ← b.sq_assoc, f.sq]

end

end PosSys

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
