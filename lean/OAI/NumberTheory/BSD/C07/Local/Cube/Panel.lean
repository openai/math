module

public import OAI.NumberTheory.BSD.C07.Local.Sheet.Tens
public import OAI.NumberTheory.BSD.C07.Local.Sheet.Fee
public import OAI.NumberTheory.BSD.C07.Local.Cube.Link
public import OAI.NumberTheory.BSD.Prob.Label.Proj
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Inputs on the three-axis cube

A pole is vertical (parameter on axis y); it acts by reindexing
on other steps. Tensor it with a raw sheet (the roof; horizontally
charged on axes x,z), to give an ambient sheet.

One concrete cut in ambient will carry two descriptions: a lower
and an upper `Panel`, on slices yx and yz respectively. Each one
gives validity of ambient and cut there, together with phase
projectors on the pole, preserving the cut after tensoring.
The charge they pay satisfies the marginal anchor condition.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj Sheet

variable {C : Stage}

def slide {α : Type*} (V : α → C.Obj) (a b : α) : V a ⟶ₒ V b := by
  classical exact if h : a = b then (reindex V h).hom else 0

@[simp] theorem slide_refl {α : Type*} (V : α → C.Obj) (a : α) :
    slide V a a = (V a).id := by rw [slide, dite_eq_left rfl]; rfl

structure Pole (C : Stage) where
  obj : ℚ → C.Obj
  op (a b : ℚ) (s : MarkVal) : obj a ⟶ₒ obj b

variable {E : Geo} {g : Grid E}
variable (y : Axis) (Y : Pole C) (Z : Sheet C)

@[implicit_reducible] def tall : Sheet C where
  obj a := Y.obj (a y)
  op i a b s := if i = y then Y.op (a y) (b y) s else slide Y.obj (a y) (b y)

theorem tall_y (a b : Addr) (s : MarkVal) :
    (tall y Y).op y a b s = Y.op (a y) (b y) s := ite_eq_left rfl

theorem tall_off {i : Axis} (hi : i ≠ y) (a b : Addr) (s : MarkVal) :
    (tall y Y).op i a b s = slide Y.obj (a y) (b y) := ite_eq_right hi

variable [C.Tensor]

@[implicit_reducible] def hall : Sheet C where
  obj a := Y.obj (a y) ⊗ₒ Z.obj a
  op i a b s := (tall y Y).op i a b s ⊗ₕ Z.op i a b s

theorem hall_op (i a b s) :
    (hall y Y Z).op i a b s = (tall y Y).op i a b s ⊗ₕ Z.op i a b s := rfl

section Frozen

def frozen {q : ℚ} (hy : y ∉ g.J) (e : q = g.o y) :
    IsoOn g (Z.tens (Y.obj q)) (hall y Y Z) where
  iso ha := (reindex Y.obj (e.trans (ha.off hy).symm)).tens (.refl _)
  sq {i a b s} m := Sq.tens (by
    have u {r t} (h : q = r) (k : q = t) :
        Sq (reindex Y.obj h).hom (reindex Y.obj k).hom
          (Y.obj q).id (slide Y.obj r t) := by
      subst r t; rw [slide_refl]; exact .vid _
    rw [tall_off y Y (show i ≠ y from fun h => hy (h ▸ m.mem))]
    exact u ..) (.vid _)

theorem valid_hall [C.TensorFlat] [ChorusAPI] [MarkAPI]
    {k : C.KLin Kalg} (hy : y ∉ g.J) (h : Z.Valid g k.toScalars) :
    (hall y Y Z).Valid g k.toScalars :=
  (h.tens _).iso (frozen y Y Z hy rfl)

/-- Insert a vertical object. -/
def deposit {q : ℚ} (hy : y ∉ g.J) (e : q = g.o y)
    {D : C.Obj} (f : D ⟶ₒ Y.obj q) : MapOn g (Z.tens D) (hall y Y Z) :=
  (frozen y Y Z hy e).map.comp
    { hom := fun _ => f ⊗ₕ Obj.id _
      sq := fun _ => Sq.tens (.hid _) (.vid _) }

theorem deposit_mono [C.TensorFlat] {q : ℚ} (hy : y ∉ g.J) (e : q = g.o y)
    {D : C.Obj} {f : D ⟶ₒ Y.obj q} (h : Function.Injective f) :
    (deposit y Y Z hy e f).Mono :=
  fun _ ha => ((frozen y Y Z hy e).mono ha).comp (Hom.tens_id_injective h (Obj.flat _))

theorem deposit_fix {q : ℚ} (hy : y ∉ g.J) (e : q = g.o y)
    {D : C.Obj} {f : D ⟶ₒ Y.obj q} {p : ∀ r, Y.obj r ⟶ₒ Y.obj r} (h : p q ∘ₒ f = f)
    {a} (ha : g.Live a) :
    (p (a y) ⊗ₕ (Z.obj a).id) ∘ₒ (deposit y Y Z hy e f).hom ha =
      (deposit y Y Z hy e f).hom ha := by
  have w {r} (hr : q = r) :
      p r ∘ₒ (reindex Y.obj hr).hom ∘ₒ f = (reindex Y.obj hr).hom ∘ₒ f := by
    subst r; exact h
  let t := (reindex Y.obj (e.trans (ha.off hy).symm)).hom
  let k := (Z.obj a).id
  change (_ ⊗ₕ k) ∘ₒ (t ⊗ₕ k) ∘ₒ (f ⊗ₕ k) = (t ⊗ₕ k) ∘ₒ (f ⊗ₕ k)
  rw [Hom.tens_comp_tens, Hom.tens_comp_tens, w]
  rfl

end Frozen

variable [C.Full]

abbrev Lamp := ∀ q, Label (Y.obj q).Cut Phase
variable {Y}

def prism (L : Lamp Y) (s : Set Phase) : (hall y Y Z).End :=
  fun a => (L (a y)).proj s ⊗ₕ (Z.obj a).id

structure Shines (L : Lamp Y) (g : Grid E) : Prop where
  inter {a b : Addr} {s : MarkVal} (m : g.Move y a b s) :
    (L (a y)).Intertwines (Y.op (a y) (b y) s) (L (b y))

structure Panel (x : Axis) (d : Gauge E C) (U : (hall y Y Z).Part)
    (L : Lamp Y) (g : Grid E) : Prop where
  valid : (hall y Y Z).Valid g d.r
  cut : (hall y Y Z).GoodCut g d.r U
  stable {s : Set Phase} (hs : MeasurableSet s) {a : Addr} (ha : g.Live a) :
    (prism y Z L s a).map (U a) ≤ U a
  margin : Marginal y x (fun s => (hall y Y Z).pay d g U (prism y Z L s))

abbrev Panels (x : Axis) (d : Gauge E C) (U : (hall y Y Z).Part)
    (L : Lamp Y) (g : Grid E) :=
  g.On {y,x} (Panel y Z x d U L)

variable {y Z} {L : Lamp Y}

omit [C.Tensor] in
theorem Shines.step (h : Shines y L g)
    {i : Axis} {a b : Addr} {s : MarkVal} (m : g.Move i a b s) :
    (L (a y)).Intertwines ((tall y Y).op i a b s) (L (b y)) := by
  by_cases hi : i = y
  · subst i; rw [tall_y]; exact h.inter m
  · rw [tall_off _ _ hi, m.axis y (Ne.symm hi), slide_refl]
    exact Label.intertwines_id _

variable {x : Axis} {d : Gauge E C} {U : (hall y Y Z).Part}

theorem Panels.gate (h : Panels y Z x d U L g) (sh : Shines y L g)
    {s} (hs : MeasurableSet s) :
    (hall y Y Z).Gate g U (prism y Z L s) where
  sq m := Sq.tens ⟨((sh.step m).square s).symm⟩ (.vid _)
  idem {a} _ v := by
    have : prism y Z L s a ∘ₒ prism y Z L s a = prism y Z L s a := by
      unfold prism
      rw [Hom.tens_comp_tens, show (L (a y)).proj s ∘ₒ (L (a y)).proj s =
        (L (a y)).proj s from Cell.proj_sq _, Hom.comp_id]
    exact DFunLike.congr_fun this v
  mem ha _ hv := by
    obtain ⟨_,sl,e,ha'⟩ := Grid.exists_slice h.subset ha
    exact (h.proof sl e).stable hs ha' ((prism y Z L s _).map_mem hv)

open scoped Quaternion

theorem supp_two (a b : ℍ) (i j : Axis) :
    (a • i.qrow - b • j.qrow).support ⊆ {i,j} := by
  intro t ht
  by_contra hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  apply Finsupp.mem_support_iff.mp ht
  simp [Axis.qrow, Ne.symm hn.1, Ne.symm hn.2]

theorem supp_err (a : Phase) (y x : Axis) :
    (err y x a).support ⊆ {y,x} := by
  simpa [err] using supp_two 1 a.mark y x

variable [C.TensorFlat] [C.TensorVol] [ChorusAPI] [MarkAPI] [Probes.API] [Probes.ShortAPI]
  [AG.stage.GradeAPI] [AG.EncodeAPI] [Probes.SubstAPI]

theorem Panels.margin (h : Panels y Z x d U L g) (sh : Shines y L g)
    (hv : (hall y Y Z).Valid g d.r) (hu : (hall y Y Z).GoodCut g d.r U) :
    Marginal y x (fun s => (hall y Y Z).pay d g U (prism y Z L s)) := by
  obtain ⟨_,f,e⟩ := Grid.exists_face h.subset
  refine (h.proof f.slice e).margin.congr (fun _ hs a => ?_)
  exact (pay_face hv hu (h.gate sh hs) f).symm.diag (e.symm ▸ supp_err a y x)

end OAI.NumberTheory.BSD.C07.Local
