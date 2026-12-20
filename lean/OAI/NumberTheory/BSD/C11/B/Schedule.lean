module
public import OAI.NumberTheory.StrongArtin.Mark.LawMore

/-!
# Pairing schedule

Shared C10/C11 numeric interface. `S : Schedule pos row` describes a finite mixture of
bipartite matchings of sites in two pots, each indexed by `pos`; `false`=left, `true`=right.
The matching indexed by `r : row` pairs sites `(p,false)` to `(S.mate r p, true)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

structure Schedule (pos row : Type) where
  /-- Mate of a left site. -/
  mate : row → Equiv.Perm pos
  /-- Weights. (Usually will assume positive on each row.) -/
  wt : StrongArtin.Marked.Law row

namespace Schedule

variable {pos row axis idx : Type}
variable (S : Schedule pos row)

/-- Fixed pairing (identity); useful in particular if `pos=Unit`. -/
def single (pos : Type) : Schedule pos Unit where
  mate _ := .refl _
  wt := .point ()

@[simp] lemma single_mate (r : Unit) : (single pos).mate r = .refl _ := rfl

@[simp] lemma single_wt : (single pos).wt = .point () := rfl

/-- From matched order, to original. -/
def reordering (r : row) : Equiv.Perm (pos × Bool) where
  toFun t := ((if t.2 then S.mate r else .refl _) t.1, t.2)
  invFun t := ((if t.2 then S.mate r else .refl _).symm t.1, t.2)
  left_inv _ := by simp
  right_inv _ := by simp

@[simp] lemma reordering_false (r : row) (p : pos) :
    S.reordering r (p, false) = (p, false) := rfl

@[simp] lemma reordering_true (r : row) (p : pos) :
    S.reordering r (p, true) = (S.mate r p, true) := rfl

@[simp] lemma reordering_symm_false (r : row) (p : pos) :
    (S.reordering r).symm (p, false) = (p, false) := rfl

@[simp] lemma reordering_symm_true (r : row) (p : pos) :
    (S.reordering r).symm (p, true) = ((S.mate r).symm p, true) := rfl

@[simp] lemma single_reordering (r : Unit) : (single pos).reordering r = .refl _ := by
  apply Equiv.ext
  rintro ⟨p, _|_⟩ <;> rfl

variable (coord : axis ≃ idx × pos × Bool) (α : idx → row)

/-- Coordinates on words, from matched order to original. -/
def matched : (idx × pos) × Bool ≃ axis where
  toFun t := coord.symm (t.1.1, S.reordering (α t.1.1) (t.1.2, t.2))
  invFun a :=
    let i := (coord a).1
    let t := (S.reordering (α i)).symm (coord a).2
    ((i,t.1),t.2)
  left_inv _ := by simp
  right_inv _ := by simp

lemma matched_apply (t : (idx × pos) × Bool) :
    S.matched coord α t = coord.symm (t.1.1, S.reordering (α t.1.1) (t.1.2, t.2)) := rfl

@[simp] lemma matched_mk (i : idx) (p : pos) (b : Bool) :
    S.matched coord α ((i,p),b) = coord.symm (i, S.reordering (α i) (p,b)) := rfl

lemma matched_symm_apply (a : axis) :
    (S.matched coord α).symm a =
      let i := (coord a).1
      let t := (S.reordering (α i)).symm (coord a).2
      ((i,t.1),t.2) := rfl

/-- Product weights for words. -/
def law (idx : Type) [Fintype idx] : StrongArtin.Marked.Law (idx → row) :=
  .pi fun _ => S.wt

variable [Fintype idx]

lemma law_weight :
    (S.law idx).weight α = ∏ i, S.wt.weight (α i) :=
  StrongArtin.Marked.Law.weight_pi _ α

lemma mem_support_law :
    α ∈ (S.law idx).support ↔ ∀ i, α i ∈ S.wt.support :=
  StrongArtin.Marked.Law.mem_support_pi _

lemma law_avg_eval {R : Type*} [AddCommGroup R] [Module ℝ R]
    (i : idx) (f : row → R) :
    (S.law idx).avg (fun a => f (a i)) = S.wt.avg f :=
  StrongArtin.Marked.Law.avg_pi_eval (A := fun _ => row) (fun _ => S.wt) i f

end Schedule
end OAI.NumberTheory.BSD.C10
