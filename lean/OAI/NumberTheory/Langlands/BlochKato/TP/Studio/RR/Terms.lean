module

public import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Tactic.Linarith

/-!
# Finite lattice expressions for rectangular rank symmetry

We compare rectangular systems by ranks on all finite expressions.
SI =
Synthetic arithmetic cohomology I, especially 3600–3680; simplifying to
pure lattice terms and using the project's Ranked lattice API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

universe u

/-- A term in two binary operations only (bot is not primitive). -/
inductive Term (ι : Type u) : Type u where
  | gen : ι → Term ι
  | cup : Term ι → Term ι → Term ι
  | cap : Term ι → Term ι → Term ι

namespace Term

variable {ι κ L L' : Type*}

def eval [Lattice L] (w : ι → L) : Term ι → L
  | gen i => w i
  | cup p q => eval w p ⊔ eval w q
  | cap p q => eval w p ⊓ eval w q

def vars : Term ι → Set ι
  | gen i => {i}
  | cup p q => p.vars ∪ q.vars
  | cap p q => p.vars ∪ q.vars

/-- Charge counting each variable occurrence at the indicated real price. -/
def charge (c : ι → ℝ) : Term ι → ℝ
  | gen i => c i
  | cup p q => p.charge c + q.charge c
  | cap p q => p.charge c + q.charge c

theorem finite (p : Term ι) : p.vars.Finite := by
  induction p with
  | gen i => exact Set.finite_singleton _
  | cup _ _ h g | cap _ _ h g => exact h.union g

theorem charge_mul (p : Term ι) (c : ι → ℝ) (a : ℝ) :
    p.charge (fun i => a * c i) = a * p.charge c := by
  induction p with
  | gen => rfl
  | cup _ _ h g | cap _ _ h g => rw [charge, h, g, charge, mul_add]

def bind (k : ι → Term κ) : Term ι → Term κ
  | gen i => k i
  | cup p q => cup (p.bind k) (q.bind k)
  | cap p q => cap (p.bind k) (q.bind k)

section Order
variable [Lattice L] [Lattice L']

theorem eval_bind (p : Term ι) (k : ι → Term κ) (v : κ → L) :
    (p.bind k).eval v = p.eval (fun i => (k i).eval v) := by
  induction p with
  | gen i => rfl
  | cup _ _ h g | cap _ _ h g => rw [bind, eval, h, g, eval]

variable {u v : ι → L} {u' : ι → L'}

theorem related {R : L → L' → Prop}
    (rs : ∀ ⦃x x' y y'⦄, R x x' → R y y' → R (x ⊔ y) (x' ⊔ y'))
    (ri : ∀ ⦃x x' y y'⦄, R x x' → R y y' → R (x ⊓ y) (x' ⊓ y'))
    (p : Term ι) (h : ∀ i ∈ p.vars, R (u i) (u' i)) :
    R (p.eval u) (p.eval u') := by
  induction p with
  | gen i => exact h i rfl
  | cup _ _ f g =>
    exact rs (f fun i hi => h i (.inl hi)) (g fun i hi => h i (.inr hi))
  | cap _ _ f g =>
    exact ri (f fun i hi => h i (.inl hi)) (g fun i hi => h i (.inr hi))

theorem mono (p : Term ι) (h : ∀ i ∈ p.vars, u i ≤ v i) :
    p.eval u ≤ p.eval v :=
  p.related (R := (· ≤ ·)) (fun _ _ _ _ => sup_le_sup) (fun _ _ _ _ => inf_le_inf) h

theorem congr (p : Term ι) (h : ∀ i ∈ p.vars, u i = v i) : p.eval u = p.eval v :=
  le_antisymm (p.mono fun i hi => (h i hi).le) (p.mono fun i hi => (h i hi).ge)

theorem const (p : Term ι) (x : L) : p.eval (fun _ => x) = x := by
  induction p with
  | gen => rfl
  | cup _ _ h g => rw [eval, h, g, sup_idem]
  | cap _ _ h g => rw [eval, h, g, inf_idem]

theorem le (p : Term ι) {x : L} (h : ∀ i ∈ p.vars, u i ≤ x) : p.eval u ≤ x :=
  (p.const x) ▸ p.mono (v := fun _ => x) h

variable [Ranked L]

theorem lip_gap (p : Term ι) {c : ι → ℝ}
    (h : ∀ i ∈ p.vars, gap (u i) (v i) ≤ c i) :
    gap (p.eval u) (p.eval v) ≤ p.charge c := by
  induction p with
  | gen i => exact h i rfl
  | cup _ _ f g =>
    rw [eval, eval]
    exact le_trans (le_add_of_nonneg_right (gap_nonneg _ _))
      ((gap_sup_add_gap_inf ..).trans (add_le_add
        (f fun i hi => h i (.inl hi)) (g fun i hi => h i (.inr hi))))
  | cap _ _ f g =>
    rw [eval, eval]
    exact le_trans (le_add_of_nonneg_left (gap_nonneg _ _))
      ((gap_sup_add_gap_inf ..).trans (add_le_add
        (f fun i hi => h i (.inl hi)) (g fun i hi => h i (.inr hi))))

end Order

end Term

section Pairing
variable {L L' ι : Type*} [Lattice L] [Lattice L'] [Ranked L] [Ranked L']

/-- Finite rank equivalence. -/
def Twin (w : ι → L) (w' : ι → L') : Prop :=
  ∀ p : Term ι, rk (p.eval w) = rk (p.eval w')

/-- Paired closure of terms; used to compare infinite expressions once all
finite term lengths agree. -/
def Match (w : ι → L) (w' : ι → L') (x : L) (x' : L') : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : Term ι,
    rdist (p.eval w) x < ε ∧ rdist (p.eval w') x' < ε

variable {w : ι → L} {w' : ι → L'} {x y : L} {x' y' : L'}

theorem Match.term (p : Term ι) : Match w w' (p.eval w) (p.eval w') :=
  fun _ e => ⟨p, by rwa [rdist_self], by rwa [rdist_self]⟩

theorem Match.atom (i : ι) : Match w w' (w i) (w' i) := Match.term (.gen i)

theorem Match.close
    (h : ∀ ε : ℝ, 0 < ε → ∃ y y', Match w w' y y' ∧ rdist y x < ε ∧ rdist y' x' < ε) :
    Match w w' x x' := by
  intro ε he
  obtain ⟨y,y',hm,e,e'⟩ := h _ (half_pos he)
  obtain ⟨p,g,g'⟩ := hm _ (half_pos he)
  exact ⟨p,
    lt_of_le_of_lt (rdist_triangle _ y _) (by simpa using add_lt_add g e),
    lt_of_le_of_lt (rdist_triangle _ y' _) (by simpa using add_lt_add g' e')⟩

private theorem sum2 {ε : ℝ} {a b : ℝ} (hx : a < ε / 2) (hy : b < ε / 2) :
    a+b < ε := by
  simpa using add_lt_add hx hy

theorem Match.sup (hx : Match w w' x x') (hy : Match w w' y y') :
    Match w w' (x ⊔ y) (x' ⊔ y') := by
  intro ε he
  obtain ⟨p,h,h'⟩ := hx _ (half_pos he)
  obtain ⟨q,g,g'⟩ := hy _ (half_pos he)
  exact ⟨.cup p q,
    lt_of_le_of_lt (le_add_of_nonneg_right (rdist_nonneg _ _))
      (lt_of_le_of_lt (rdist_sup_add_rdist_inf ..) (sum2 h g)),
    lt_of_le_of_lt (le_add_of_nonneg_right (rdist_nonneg _ _))
      (lt_of_le_of_lt (rdist_sup_add_rdist_inf ..) (sum2 h' g'))⟩

theorem Match.inf (hx : Match w w' x x') (hy : Match w w' y y') :
    Match w w' (x ⊓ y) (x' ⊓ y') := by
  intro ε he
  obtain ⟨p,h,h'⟩ := hx _ (half_pos he)
  obtain ⟨q,g,g'⟩ := hy _ (half_pos he)
  exact ⟨.cap p q,
    lt_of_le_of_lt (le_add_of_nonneg_left (rdist_nonneg _ _))
      (lt_of_le_of_lt (rdist_sup_add_rdist_inf ..) (sum2 h g)),
    lt_of_le_of_lt (le_add_of_nonneg_left (rdist_nonneg _ _))
      (lt_of_le_of_lt (rdist_sup_add_rdist_inf ..) (sum2 h' g'))⟩

theorem Twin.rk_eq (h : Twin w w') (hx : Match w w' x x') : rk x = rk x' := by
  by_contra hne
  have z := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨p,g,g'⟩ := hx _ (half_pos z)
  have a := abs_le.mp (abs_rk_sub_le_rdist (p.eval w) x)
  have b := abs_le.mp (abs_rk_sub_le_rdist (p.eval w') x')
  rcases abs_cases (rk x - rk x') with hh | hh <;> linarith [h p]

theorem Twin.gap_eq (h : Twin w w') (hx : Match w w' x x') (hy : Match w w' y y') :
    gap x y = gap x' y' := by
  rw [gap, h.rk_eq hx, h.rk_eq (hx.inf hy), gap]

theorem Twin.le_iff (h : Twin w w') (hx : Match w w' x x') (hy : Match w w' y y') :
    x ≤ y ↔ x' ≤ y' := by
  rw [← gap_eq_zero, h.gap_eq hx hy, gap_eq_zero]

theorem Twin.more (h : Twin w w')
    {κ : Type*} {v : κ → L} {v' : κ → L'} (m : ∀ i, Match w w' (v i) (v' i)) :
    Twin v v' :=
  fun p => h.rk_eq (p.related (fun _ _ _ _ => Match.sup) (fun _ _ _ _ => Match.inf)
    fun i _ => m i)

end Pairing

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
