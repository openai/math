module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Scrap.Crop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Extraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Certificate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Advance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Covariance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Face

/-! # Writing recurrence words through short stars -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec.Ports
open scoped ENNReal

namespace BSD.P4.Spec
open Depth P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


variable {R : Context}

namespace Scrap

abbrev Static {X Z : (dock R).Obj} (f : X ⟶ Z) :=
  (Certificate.freeze R).map f = f

section

variable {Y : BSDSpec.Ports.Test ⥤ (dock R).Obj} {X Z T : (dock R).Obj} {d : ℝ}

lemma left {f : X ⟶ Z} {g : Z ⟶ T} (h : Static f) (k : Written Y d g) :
    Written Y d (f ≫ g) :=
  (Written.comp (Y := Y) (f := f) (.static h) k).mono (zero_add _).ge

lemma right {f : X ⟶ Z} {g : Z ⟶ T} (h : Written Y d f) (k : Static g) :
    Written Y d (f ≫ g) :=
  (h.comp (.static k)).mono (add_zero _).ge

lemma neg {f : X ⟶ Z} (h : Written Y d f) : Written Y d (-f) := by
  simpa using! right h (g := -𝟙 _) (by simp [Static]; rfl)

lemma total {ι : Type*} [Fintype ι] {f : ι → (X ⟶ Z)} (h : ∀ i, Written Y d (f i)) :
    Written Y d (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Written.add) (.zero ..) (fun _ _ => h _)

end

open Rope

variable {P : Config} {X : Sys P (dock R).Obj} (l : X.Laws)
variable {a b : Rope.Test P}

abbrev stars := (flash_mono P).functor ⋙ l.toLaws.system

def Still (X : Sys P (dock R).Obj) : Prop :=
  ∀ ⦃a b : Rope.Test P⦄ (e : Step P a b), a.center = b.center → Static (X.step e)

lemma gain (h : a ≤ b) (k : Key b) :
    BSDSpec.Ports.Advance (forward k a) (glass k) (Step.arr h).lo := by
  change if a.center = b.center then _ else _
  split
  · next eq => exact ((Step.arr h).lo_eq_zero eq).le
  · next ne =>
      intro t ht
      have p : 0 < b.wind a.center t :=
        ht.trans_le ((glaze k).toShrink.wind ⟨h.1 a.mem,ne⟩ t)
      refine ((Step.arr h).advances_subset ?_).1
      simp only [Step.advances, ite_eq_right ne]
      exact p.ne'

variable (s : Still X)
include s

lemma step (e : Step P a b) : Written (stars l) e.lo (X.step e) := by
  by_cases eq : a.center = b.center
  · rw [e.lo_eq_zero eq]
    exact .static (s e eq)
  cases e with
  | arr h =>
    dsimp only [Sys.step]
    rw [sum_restrict h X l]
    refine total fun k =>
      left (s (.arr (first k).le) rfl)
        (right ?_ (s (.inv _ (glaze k)) rfl))
    exact Written.restrict (Y := stars l) (homOfLE (leads h k)) (gain h k)
  | cut => exact (eq rfl).elim
  | inv _ h => exact (eq h.center.symm).elim
  | direct _ h => exact (eq h.center).elim
  | branch _ _ _ h => exact (eq h.center).elim

lemma runWord (w : Word (Step P) a b) :
    Written (stars l) (w.weight Step.lo) (w.eval X.val) := by
  induction w with
  | nil =>
    have : Static (𝟙 (X.obj a)) := (Certificate.freeze R).map_id _
    exact Written.static this
  | snoc _ e ih => exact ih.comp (step l s e)

lemma runExpr (r : Expr (Step P) a b) (d : ℝ) (h : r.All fun w => d ≤ w.weight Step.lo) :
    Written (stars l) d (r.eval X.val) := by
  induction r using Multiset.induction with
  | empty => rw [Expr.eval_zero]; exact .zero ..
  | cons x r ih =>
    rw [Expr.all_cons] at h
    rw [Expr.eval_cons]
    have u := (runWord l s x.2).mono h.1
    exact Written.add (by unfold Expr.sign; split; exact u; exact neg u) (ih h.2)

lemma runGrid {S c n q d e k u m v} {f : Grid P k u m v}
    (h : Grid.Fine S c n q d e f) (i j) :
    Written (stars l) d (X.run f i j) :=
  runExpr l s (f i j) d (fun _ hx => ((h i j).all _ hx).lo)

end Scrap

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
