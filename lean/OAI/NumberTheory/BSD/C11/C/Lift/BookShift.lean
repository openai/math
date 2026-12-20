module

public import OAI.NumberTheory.BSD.C11.C.Lift.PrintTag
public import OAI.NumberTheory.BSD.C11.C.Lift.LabelTensor
public import OAI.NumberTheory.BSD.C11.C.Lift.Charge
public import OAI.NumberTheory.BSD.C11.Script.Grading
public import OAI.NumberTheory.BSD.C11.C.Lift.QShift
import OAI.NumberTheory.BSD.C11.C.Lift.GradeShift
import OAI.NumberTheory.BSD.C11.Script.BookTensor
import OAI.NumberTheory.BSD.C11.GradeColumn.Sheet
import OAI.NumberTheory.BSD.Cat.DiagTensor
import OAI.NumberTheory.BSD.Cat.ScaleDefs

/-!
# The stage tags on words
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR MeasureTheory

variable {C : Stage} [C.Full]

section Columns

variable {I κ : Type} [Fintype I] [PartialOrder I] [Fintype κ]
variable {X Y : C.Obj} {m : Mural I X Y} {α : Type*} [MeasurableSpace α]

lemma Mural.Columns.diag_label {s : Sheet X} {t : Sheet Y} {e : s.idx ≃ t.idx}
    {n : Mural I s.obj t.obj} (h : m.Columns s t e n) (f : I → α) :
    n.diag.label f = (m.diag.label f).sheet t := by
  apply Label.eq_sheet
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  apply Diag.label_intertwines
  intro k
  exact ((h.tracks i).pin_comm Function.injective_id k).symm

lemma QColumn.Grades.uncenters [MeasurableSingletonClass α]
    {D : QColumn κ X} {E E' : QColumn κ Y} {q q' : I → QHerm κ}
    (h : D.Grades E m q) (h' : D.Grades E' m q')
    {f : I → α} {g : α → QHerm κ} (hg : ∀ i, g (f i) = q i - q' i) :
    E.Uncenters E' (m.diag.label f) g := by
  intro t
  have hc := m.columns_sheet (.copies X t.idx) t (.refl _)
  rw [← hc.diag_label f]
  exact (h.columns hc).uncenters (h'.columns hc) hg

end Columns

private lemma eq_label_pi {Y : C.Obj} {J : Type*} [Finite J]
    {α : Type*} [MeasurableSpace α] (x y : Label Y.Cut (J → α))
    (h : ∀ s : J → Set α, (∀ i, MeasurableSet (s i)) →
      x.proj (Set.univ.pi s) = y.proj (Set.univ.pi s)) : x = y := by
  classical
  refine Label.ext_pi fun i => Label.ext fun t ht => ?_
  let s (j : J) : Set α := if j = i then t else Set.univ
  have he : (fun a : J → α => a i) ⁻¹' t = Set.univ.pi s := by
    ext a
    constructor
    · intro ha j _
      by_cases hj : j = i
      · simpa [s,hj] using ha
      · simp [s,hj]
    · intro ha
      simpa [s] using ha i (Set.mem_univ i)
  rw [Label.ev_map _ (measurable_pi_apply i) ht, Label.ev_map _ (measurable_pi_apply i) ht,
    he, ← Label.range_proj, ← Label.range_proj, h s (fun j => by by_cases hj : j = i <;> simp [s,hj,ht])]

variable [C.Tensor] [C.TensorVol]

lemma diag_tensor_label {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    {X : J → C.Obj} {e : ∀ j, I → (X j).End} (d : ∀ j, Diag (e j))
    {g : (J → I) → (Obj.tensor X).End} (hg : Diag g)
    (h : ∀ l, g l = Hom.tensor (fun j => e j (l j))) (f : I → α) :
    hg.label (fun l => f ∘ l) = Label.tensor (fun j => (d j).label f) := by
  have eg := funext h
  subst g
  apply eq_label_pi
  intro s hs
  rw [hg.label_proj _ (.pi (Set.to_countable _) (fun i _ => hs i)),
    Label.proj_tensor_pi _ s hs]
  simp_rw [fun i => (d i).label_proj f (hs i)]
  rw [Diag.tensor_mask]
  congr 1
  ext
  simp [Set.mem_pi]

attribute [local instance] Stage.tensorFlat_of_vol

namespace C11

lemma Book.diag_label {I ι : Type} [Fintype I] [PartialOrder I]
    {X Y : C.Obj} {m : Mural I X Y} (b : Book m)
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] (f : I → α)
    (s : Shape ι) :
    (b.mur (s.duo X Y)).diag.label (fun l => f ∘ l) =
      Label.tensor (fun _ : s.idx => m.diag.label f) := by
  refine diag_tensor_label _ _ (fun l => ?_) f
  exact b.pin (s.duo X Y) l

end C11
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.C11.RawW
open ShaFiniteness ShaFiniteness.Stage

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full] {R : RawW C}

lemma Grades.uncenters [∀ n, (C n).TensorVol]
    (g : R.Grades) (n : ℕ)
    (h : (R.P n).initial.Grading (g.ctr n) (g.book n) (R.P n).shift)
    (h' : (R.P n).initial.Grading (g.raw n) (g.book n) 0)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    ((g.ctr n).col (.of _ _ J)).Uncenters ((g.raw n).col (.of _ _ J))
      (Label.tensor (fun _ : J => R.label n)) (Tag.charge J) := by
  have he := (g.book n).diag_label (R.tag n) (.of (Fin 2) J)
  unfold label
  rw [← he]
  let w := Duo.of (R.P n).X (R.P n).Y (Fin 2) J
  refine (h.col w).uncenters (h'.col_zero w) (fun l => ?_)
  rw [Pi.zero_apply, sub_zero]
  rfl

end OAI.NumberTheory.BSD.C11.RawW
