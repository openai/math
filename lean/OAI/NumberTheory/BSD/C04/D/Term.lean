module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Lattice expressions in profiles etc.

We use computations with arbitrary *finite* meets and joins, excluding the
empty meet (thus not requiring an identification of top cuts when working
with the representation of a box inside a tape).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

inductive TapeTerm (Γ : Type*) where
| gen : Γ → TapeTerm Γ
| bot : TapeTerm Γ
| sup : TapeTerm Γ → TapeTerm Γ → TapeTerm Γ
| inf : TapeTerm Γ → TapeTerm Γ → TapeTerm Γ

namespace TapeTerm

variable {Γ Δ L : Type*}

@[simp]
def eval [Lattice L] [OrderBot L] (g : Γ → L) : TapeTerm Γ → L
  | .gen s => g s
  | .bot => ⊥
  | .sup t u => eval g t ⊔ eval g u
  | .inf t u => eval g t ⊓ eval g u

def bind (f : Γ → TapeTerm Δ) : TapeTerm Γ → TapeTerm Δ
  | .gen s => f s
  | .bot => .bot
  | .sup t u => .sup (bind f t) (bind f u)
  | .inf t u => .inf (bind f t) (bind f u)

def map (f : Γ → Δ) : TapeTerm Γ → TapeTerm Δ :=
  bind (fun s => .gen (f s))

@[simp]
theorem eval_bind [Lattice L] [OrderBot L] (g : Δ → L) (f : Γ → TapeTerm Δ)
    (t : TapeTerm Γ) :
    (t.bind f).eval g = t.eval (fun s => (f s).eval g) := by
  induction t <;> simp_all [bind]

@[simp]
theorem eval_map [Lattice L] [OrderBot L] (g : Δ → L) (f : Γ → Δ) (t : TapeTerm Γ) :
    (t.map f).eval g = t.eval (fun s => g (f s)) := by
  simp [map]

/-! Big operations. -/

variable {α : Type*} (f : α → TapeTerm Γ)

def joinAll [Finite α] : TapeTerm Γ :=
  letI := Fintype.ofFinite α
  (Finset.univ : Finset α).toList.foldr (fun i => sup (f i)) bot

def meetAllCons [Finite α] (t : TapeTerm Γ) : TapeTerm Γ :=
  letI := Fintype.ofFinite α
  (Finset.univ : Finset α).toList.foldr (fun i => inf (f i)) t

def meetAll [Finite α] [Nonempty α] : TapeTerm Γ :=
  meetAllCons f (f (Classical.ofNonempty : α))

section
variable [CompleteLattice L] (g : Γ → L)

@[simp]
theorem eval_joinAll [Finite α] :
    (joinAll f).eval g = ⨆ i, (f i).eval g := by
  have aux (l : List α) :
      (l.foldr (fun i => sup (f i)) bot).eval g = ⨆ i ∈ l, (f i).eval g := by
    induction l with
    | nil => simp
    | cons _ _ ih => simp [ih, iSup_or, iSup_sup_eq]
  let := Fintype.ofFinite α
  simpa [joinAll] using aux Finset.univ.toList

@[simp]
theorem eval_meetAllCons [Finite α] (t : TapeTerm Γ) :
    (meetAllCons f t).eval g = t.eval g ⊓ ⨅ i, (f i).eval g := by
  have aux (l : List α) :
      (l.foldr (fun i => inf (f i)) t).eval g = t.eval g ⊓ ⨅ i ∈ l, (f i).eval g := by
    induction l with
    | nil => simp
    | cons _ _ ih => simp [ih, iInf_or, iInf_inf_eq, inf_left_comm]
  let := Fintype.ofFinite α
  simpa [meetAllCons] using aux Finset.univ.toList

@[simp]
theorem eval_meetAll [Finite α] [Nonempty α] :
    (meetAll f).eval g = ⨅ i, (f i).eval g := by
  rw [meetAll, eval_meetAllCons, inf_eq_right]
  exact iInf_le (fun i => (f i).eval g) _

end

/-! Predicates on all generators occurring. -/

@[simp]
def All (p : Γ → Prop) : TapeTerm Γ → Prop
  | .gen s => p s
  | .bot => True
  | .sup t u => t.All p ∧ u.All p
  | .inf t u => t.All p ∧ u.All p

theorem All.mono {p q : Γ → Prop} {t : TapeTerm Γ}
    (h : t.All p) (hp : ∀ s, p s → q s) : t.All q := by
  induction t with
  | gen => exact hp _ h
  | bot => trivial
  | sup _ _ a b | inf _ _ a b => exact ⟨a h.1, b h.2⟩

theorem all_of_forall {p : Γ → Prop} (hp : ∀ s, p s) (t : TapeTerm Γ) :
    t.All p := by
  induction t <;> simp [*]

theorem All.eval_congr [Lattice L] [OrderBot L] {p : Γ → Prop} {t : TapeTerm Γ}
    (h : t.All p) {g g' : Γ → L} (hg : ∀ s, p s → g s = g' s) :
    t.eval g = t.eval g' := by
  induction t with
  | gen => exact hg _ h
  | bot => rfl
  | sup _ _ a b | inf _ _ a b => rw [eval, eval, a h.1, b h.2]

@[simp]
theorem all_bind (q : Δ → Prop) (g : Γ → TapeTerm Δ) (t : TapeTerm Γ) :
    (t.bind g).All q ↔ t.All (fun s => (g s).All q) := by
  induction t <;> simp [bind, *]

@[simp]
theorem all_map (q : Δ → Prop) (g : Γ → Δ) (t : TapeTerm Γ) :
    (t.map g).All q ↔ t.All (fun s => q (g s)) := by
  simp [map]

variable [Finite α] (p : Γ → Prop)

@[simp]
theorem all_joinAll :
    (joinAll f).All p ↔ ∀ i, (f i).All p := by
  have aux (l : List α) :
      (l.foldr (fun i => sup (f i)) bot).All p ↔ ∀ i ∈ l, (f i).All p := by
    induction l <;> simp [*]
  let := Fintype.ofFinite α
  simpa [joinAll] using aux Finset.univ.toList

@[simp]
theorem all_meetAllCons (t : TapeTerm Γ) :
    (meetAllCons f t).All p ↔ t.All p ∧ ∀ i, (f i).All p := by
  have aux (l : List α) :
      (l.foldr (fun i => inf (f i)) t).All p ↔ t.All p ∧ ∀ i ∈ l, (f i).All p := by
    induction l <;> simp [*, and_left_comm]
  let := Fintype.ofFinite α
  simpa [meetAllCons] using aux Finset.univ.toList

@[simp]
theorem all_meetAll [Nonempty α] :
    (meetAll f).All p ↔ ∀ i, (f i).All p := by
  rw [meetAll, all_meetAllCons]
  exact and_iff_right_of_imp fun h => h _

end TapeTerm

end OAI.NumberTheory.BSD.C04
