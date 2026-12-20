module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairData
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Frame

/-!
# Cell systems

Index by an extra width parameter I, valid as a grade.
Marker action shifts I as well as the width, otherwise
this resembles the final extension. We allow a common
length multiplier for averaging later.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.PairData

open Sheet

variable (a : PairData)
variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] [C.Linear KB]

abbrev volume (s : Finset ℕ) (A : HMat ℕ) := (A.restr (a.output s)).detP

theorem frame : Padded.Frame a.finalDom WallDom.rat (fun _ => a.grade) :=
  .extension _

structure Cells (V : HMat ℕ → Padded T C) (Y : TensorWalls C) (r : ℝ) : Prop where
  wall {I s} :
    a.grade I → s ⊆ a.pad → ((V I).wall s).Laws (a.finalDom s)
  len {I s A} :
    a.grade I → s ⊆ a.pad → (a.finalDom s).Valid A →
    ((V I).X s A).rk = r * a.volume s A
  cover {I s A} {p q : Wall ℤ} :
    a.grade I → s ⊆ a.pad → (a.finalDom s).Valid A →
    (a.finalDom s).Step p → (a.finalDom s).Step q → p.Alt q → a.volume s A ≠ 0 →
    ((V I).d s q (A + p.wt)).im ⊔ ((V I).d s p (A + q.wt)).im =
      ((V I).X s (A + p.wt + q.wt)).full
  action {I} : a.grade I →
    (V I).toTensorWalls.RightAction a.pad a.finalDom WallDom.rat Y
  mark {I s A H x} :
    a.grade I → s ⊆ a.pad → (a.finalDom s).Valid A → a.grade H → x ∈ T.H H →
    (V I).mark s H A x :ₒ (V I).X s A ⟶ (V (I + H)).X s (A + H)
  one {I s A} :
    a.grade I → s ⊆ a.pad → (a.finalDom s).Valid A →
    (V I).mark s 0 A 1 = ((V I).X s A).id
  add {I s A H x y} :
    a.grade I → s ⊆ a.pad → (a.finalDom s).Valid A → a.grade H → x ∈ T.H H → y ∈ T.H H →
    (V I).mark s H A (x + y) = (V I).mark s H A x + (V I).mark s H A y
  lin {I s A} :
    a.grade I → s ⊆ a.pad → (a.finalDom s).Valid A →
    ∀ b : KB, (V I).mark s 0 A (algebraMap KB T.A b) = ((V I).X s A).sca b
  mul {I s A H K x y} :
    a.grade I → s ⊆ a.pad → (a.finalDom s).Valid A → a.grade H → a.grade K →
    x ∈ T.H H → y ∈ T.H K →
    (V I).mark s (H + K) A (y * x) =
      (V (I + H)).mark s K (A + H) y ⊚ (V I).mark s H A x
  comm {I s A H x} {p : Wall ℤ} :
    a.grade I → s ⊆ a.pad → (a.finalDom s).Valid A → a.grade H → x ∈ T.H H →
    (a.finalDom s).Step p →
    (V I).mark s H (A + p.wt) x ⊚ (V I).d s p A =
      (V (I + H)).d s p (A + H) ⊚ (V I).mark s H A x
  compat {I s t A B H x} :
    a.grade I → s ⊆ a.pad → t ⊆ a.pad → Disjoint s t →
    (a.finalDom s).Valid A → (WallDom.rat t).Valid B → a.grade H → x ∈ T.H H →
    (V (I + H)).mul s t (A + H) B ⊚ (V I).mark s H A x * (Y.X t B).id =
      (V I).mark (s ∪ t) H (A + B) x ⊚ (V I).mul s t A B
  pencil {I s A H x y} :
    a.grade I → s ⊆ a.pad → (a.finalDom s).Valid A → a.grade H →
    H.Step → T.Pencil H x y → a.volume s A ≠ 0 →
    ((V (I + H)).mark s H (A + H) y).im ⊔ ((V (I + H)).mark s H (A + H) x).im =
      ((V (I + H + H)).X s (A + H + H)).full

end OAI.NumberTheory.BSD.RADCOM.C05.PairData
