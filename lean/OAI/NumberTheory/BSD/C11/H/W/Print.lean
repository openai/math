module

public import OAI.NumberTheory.BSD.C11.H.W.Pick
public import OAI.NumberTheory.BSD.C11.Script.Book
public import OAI.NumberTheory.BSD.Cat.Ultra.Defs
public import OAI.NumberTheory.BSD.C11.Mural.Spans
public import OAI.NumberTheory.BSD.Cat.DiagOps
import OAI.NumberTheory.BSD.Cat.Ultra.Link

/-!
# Raw and centered scripts in a chosen rank limit

Data structures (and color projectors); the limit specification is in `OAI.NumberTheory.BSD.C11.H.W.Limit`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.RawW

open ShaFiniteness ShaFiniteness.Stage

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
variable {B : Stage} [B.Tensor] [B.Full]

/-- The pair of stage-script sequences (graded without/with centering).
The scripts live over the *same* Book at each stage. -/
structure Grades (R : RawW C) where
  book (n : ℕ) : Book (R.P n).mural
  raw (n : ℕ) : Script (R.P n).Y (Fin 2)
  ctr (n : ℕ) : Script (R.P n).Y (Fin 2)

/-- Data in W: the stage scripts, a limit carrier with its transport link,
and the two limit scripts, both on this carrier. -/
structure Print (R : RawW C) (tr : Transport C B) where
  gr : R.Grades
  Y : B.Obj
  link : tr.Link (fun n => (R.P n).Y) Y
  raw : Script Y (Fin 2)
  ctr : Script Y (Fin 2)

/-! ## Color projectors -/

lemma diag_ultra {ι J : Type*} [Finite J]
    {A : ι → Stage} {D : Stage} {T : Transport A D}
    {X : ∀ i, (A i).Obj} {x : D.Obj} (l : T.Link X x)
    {f : ∀ i, J → (X i ⟶ₒ X i)} {g : J → (x ⟶ₒ x)}
    (h : ∀ j, l.relHom l (fun i => f i j) (g j)) (d : ∀ i, Diag (f i)) :
    Diag g where
  idem j := ((h j).comp (h j)).congr_eq (h j) fun i => (d i).idem j
  orth _ _ e := ((h _).comp (h _)).congr_eq (l.rel_zero l) fun i => (d i).orth e
  sum := by
    let := Fintype.ofFinite J
    rw [finsum_eq_sum_of_fintype]
    refine (Transport.Link.relHom.sum (fun j _ => h j)).congr_eq l.rel_id fun i => ?_
    rw [← finsum_eq_sum_of_fintype]
    exact (d i).sum

variable (R : RawW C)

def color (n : ℕ) : R.ℓ → ((R.P n).Y ⟶ₒ (R.P n).Y) :=
  (R.P n).mural.diag.cluster (R.P n).color

lemma diag_color (n : ℕ) : Diag (R.color n) :=
  (R.P n).mural.diag.coarsen _

namespace Print

variable {R} {tr : Transport C B} (p : R.Print tr)

def color (j : R.ℓ) : p.Y ⟶ₒ p.Y :=
  p.link.map p.link (fun n => R.color n j)

lemma rel_color (j : R.ℓ) :
    p.link.relHom p.link (fun n => R.color n j) (p.color j) := rfl

lemma diag_color : Diag p.color :=
  diag_ultra p.link p.rel_color R.diag_color

end Print

end OAI.NumberTheory.BSD.C11.RawW
