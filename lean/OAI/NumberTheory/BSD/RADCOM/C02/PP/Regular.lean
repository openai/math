module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Obj

/-! # Graded valuations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Obj


open Layout Filter
open scoped Topology

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]


/-- A putative valuation on the valid forms. -/
abbrev Value (E : Env X) := ∀ ⦃A L⦄, Obj E A L → ℝ

/-- Regular valuations (here including the atomic values and product rule). -/
structure Regular (v : Value E) : Prop where
  mono {A : Rows ι} {L : Layout τ} {P Q : Obj E A L} (h : P ≤ Q) : v P ≤ v Q
  move_eq {A B : Rows ι} {L M : Layout τ}
    (e : Iso A B) (r : L.Hom M) (P : Obj E A L) : v (move e r P) = v P
  lift_eq {A : Rows ι} {L : Layout τ} (P : Obj E A L) (t) : v (P.lift t) = v P + t
  grade {S A B : Rows ι} {L : Layout τ} {p : Mat S A} {i : Mat B S}
    (g : Grade p i) (P : Obj E S L) :
    mass S * v P = mass A * v (proj g.proj P) + mass B * v (ker g P)
  zero (A : Rows ι) (L : Layout τ) : v (0 : Obj E A L) = 0
  atom_eq {A : Rows ι} {L : Layout τ} {x : X A L} (hx : E.Gen x) : v (atom hx) = E.v x
  tail {A B : Rows ι} {L M : Layout τ}
    (P : Obj E A L) {y : X B M} (hy : E.Gen y) :
    v (ten P (Obj.atom hy)) = v P + E.v y

/-- Directed gap. -/
def δ (v : Value E) (P Q : Obj E A L) : ℝ := v (P ⊔ Q) - v P

variable {p : Mat S A} {i : Mat B S} {v : Value E}

namespace Regular
variable (h : Regular v)
include h

lemma gate_eq (g : A.Gate B) (r : L.Hom M) (P : Obj E A L) :
    v (gate g r P) = v P := h.move_eq (.gate g) r P

lemma iso_eq (e : Iso A B) (P : Obj E A L) : v (iso e P) = v P := by
  rw [← move_refl_right, h.move_eq]

lemma sum_eq (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) :
    mass (A.sum B) * v (sum b P Q) = mass A * v P + mass B * v Q := by
  rw [h.grade (.std b), proj_sum, ker_sum]

lemma modular (P Q : Obj E A L) : v (P ⊔ Q) + v (P ⊓ Q) = v P + v Q := by
  apply mul_left_cancel₀ (mass_ne A)
  rw [mul_add, mul_add, ← h.sum_eq .rfl P Q, h.grade (.shear A),
    sup_via_sum, inf_via_sum]

lemma head {x : X A L} (hx : E.Gen x) (Q : Obj E B M) :
    v (ten (atom hx) Q) = E.v x + v Q := by
  rw [← swap_atom, h.gate_eq, h.tail, add_comm]

lemma δ_nonneg (P Q : Obj E A L) : 0 ≤ δ v P Q :=
  sub_nonneg.mpr (h.mono le_sup_left)

lemma le_δ (P Q : Obj E A L) : v Q - v P ≤ δ v P Q :=
  sub_le_sub (h.mono le_sup_right) le_rfl

lemma δ_move (e : Iso A B) (r : L.Hom M) (P Q : Obj E A L) :
    δ v (move e r P) (move e r Q) = δ v P Q := by
  rw [δ, ← move_sup, h.move_eq, h.move_eq, δ]

lemma δ_lift (P Q : Obj E A L) (t) : δ v (P.lift t) (Q.lift t) = δ v P Q := by
  rw [δ, ← lift_sup, h.lift_eq, h.lift_eq, add_sub_add_right_eq_sub, δ]

lemma δ_tail (P Q : Obj E A L) {y : X B M} (hy : E.Gen y) :
    δ v (ten P (atom hy)) (ten Q (atom hy)) = δ v P Q := by
  rw [δ, ← sup_ten_atom, h.tail, h.tail, add_sub_add_right_eq_sub, δ]

lemma δ_grade (g : Grade p i) (P Q : Obj E S L) :
    mass A * δ v (proj g.proj P) (proj g.proj Q) +
    mass B * δ v (ker g P) (ker g Q) ≤ mass S * δ v P Q := by
  simp only [δ, mul_sub, h.grade g, add_sub_add_comm]
  exact add_le_add
    (sub_le_sub (mul_le_mul_of_nonneg_left (h.mono (sup_le
      (proj_mono g.proj le_sup_left) (proj_mono g.proj le_sup_right))) (mass_pos A).le) le_rfl)
    (sub_le_sub (mul_le_mul_of_nonneg_left (h.mono (sup_le
      (ker_mono g le_sup_left) (ker_mono g le_sup_right))) (mass_pos B).le) le_rfl)

lemma δ_proj (gp : Proj p) (P Q : Obj E S L) :
    mass A * δ v (proj gp P) (proj gp Q) ≤ mass S * δ v P Q := by
  obtain ⟨_, _, g⟩ := gp
  exact (le_add_of_nonneg_right
    (mul_nonneg (mass_pos _).le (h.δ_nonneg _ _))).trans (h.δ_grade g P Q)

lemma δ_ker (g : Grade p i) (P Q : Obj E S L) :
    mass B * δ v (ker g P) (ker g Q) ≤ mass S * δ v P Q :=
  (le_add_of_nonneg_left
    (mul_nonneg (mass_pos _).le (h.δ_nonneg _ _))).trans (h.δ_grade g P Q)

lemma δ_sum (b : Bal A B) (P P' : Obj E A L) (Q Q' : Obj E B L) :
    mass (A.sum B) * δ v (sum b P Q) (sum b P' Q') =
      mass A * δ v P P' + mass B * δ v Q Q' := by
  simp only [δ, ← sum_sup, mul_sub, h.sum_eq, add_sub_add_comm]

end Regular

/-! ## Catalysts -/

/-- Prepending a catalyst to define a new valuation. -/
def spin (P : Obj E A L) (v : Value E) : Value E :=
  fun _ _ Q => v (ten P Q) - v P

lemma spin_apply (P : Obj E A L) (v : Value E) (Q : Obj E B M) :
    spin P v Q = v (ten P Q) - v P := rfl

lemma δ_spin (P : Obj E A L) (v : Value E) (Q R : Obj E B M) :
    δ (spin P v) Q R = δ v (ten P Q) (ten P R) := by
  rw [δ, spin_apply, spin_apply, ten_sup, sub_sub_sub_cancel_right, δ]

omit [E.Laws] in
lemma Value.ext {w : Value E} (e : ∀ ⦃A L⦄ (P : Obj E A L), v P = w P) : v = w := by
  funext _ _ P; exact e P

namespace Regular
variable (h : Regular v)
include h

lemma spin_atom {x : X A L} (hx : E.Gen x) : spin (atom hx) v = v := by
  exact Value.ext fun _ _ Q => by rw [spin_apply, h.head, h.atom_eq, add_sub_cancel_left]

lemma spin_spin (P : Obj E A L) (Q : Obj E B M) :
    spin Q (spin P v) = spin (ten P Q) v :=
  Value.ext fun _ _ R => by
    rw [spin_apply, spin_apply, spin_apply, spin_apply, ← ten_assoc, h.gate_eq,
      sub_sub_sub_cancel_right]

/-- Scale a grading identity down across a spectator factor on the left. -/
lemma grade_left (g : Grade p i) (Z : Rows ι) (R : Obj E (Z.prod S) L) :
    mass S * v R =
      mass A * v (proj (g.prod_left Z).proj R) + mass B * v (ker (g.prod_left Z) R) := by
  apply mul_left_cancel₀ (mass_ne Z)
  simpa only [mass_prod, mul_assoc, mul_add] using h.grade (g.prod_left Z) R

lemma grade_right (g : Grade p i) (Z : Rows ι) (R : Obj E (S.prod Z) L) :
    mass S * v R =
      mass A * v (proj (g.prod_right Z).proj R) + mass B * v (ker (g.prod_right Z) R) := by
  apply mul_left_cancel₀ (mass_ne Z)
  simpa only [mass_prod, mul_assoc, mul_add, mul_left_comm (mass Z)]
    using h.grade (g.prod_right Z) R

lemma regular_spin (P : Obj E C L) : Regular (spin P v) where
  mono k := sub_le_sub (h.mono (ten_mono le_rfl k)) le_rfl
  move_eq e r Q := by rw [spin_apply, ten_move_right, h.move_eq, spin_apply]
  lift_eq Q t := by rw [spin_apply, ten_lift, h.lift_eq, spin_apply, add_sub_right_comm]
  grade g Q := by
    rw [spin_apply, spin_apply, spin_apply, ten_proj, ten_ker, mul_sub, mul_sub, mul_sub,
      h.grade_left g, g.mass_eq, add_mul, add_sub_add_comm]
  zero A L := by
    rw [spin_apply, ← origin, h.tail, ← h.atom_eq (Env.Laws.gen_o A L), origin,
      h.zero, add_zero, sub_self]
  atom_eq hx := by rw [spin_apply, h.tail, add_sub_cancel_left]
  tail Q _ hy := by
    rw [spin_apply, ← ten_assoc, h.gate_eq, h.tail, spin_apply, add_sub_right_comm]

lemma spin_ge (g : Grade p i) (P : Obj E S L) {Q : Obj E C M} (s : Spot Q) :
    mass A * spin (proj g.proj P) v Q + mass B * spin (ker g P) v Q ≤ mass S * spin P v Q := by
  rw [spin_apply, spin_apply, spin_apply, proj_ten_spot _ _ s, mul_sub, mul_sub, mul_sub,
    h.grade g P, h.grade_right g, add_sub_add_comm]
  exact add_le_add le_rfl (sub_le_sub (mul_le_mul_of_nonneg_left
    (h.mono (ker_ten_le g P Q)) (mass_pos B).le) le_rfl)

/-- Regular valuations are determined by values on projected atoms. -/
lemma unique {w : Value E} (k : Regular w)
    (e : ∀ ⦃A L⦄ ⦃P : Obj E A L⦄, Spot P → v P = w P) :
    v = w := by
  refine Value.ext fun A L P => ?_
  obtain ⟨_, b, Y, s, rfl⟩ := P.restrict
  have a := h.grade (.std b) Y
  rw [e s, k.grade (.std b), e (s.project _)] at a
  exact mul_left_cancel₀ (mass_ne A) (add_left_cancel a.symm)

end Regular

/-! ## Closure -/

omit [E.Laws] in
lemma continuous_value (P : Obj E A L) : Continuous (fun v : Value E => v P) :=
  (continuous_apply P).comp ((continuous_apply L).comp (continuous_apply A))

lemma continuous_δ (P Q : Obj E A L) : Continuous (fun v : Value E => δ v P Q) :=
  (continuous_value _).sub (continuous_value _)

lemma continuous_spin (P : Obj E A L) : Continuous (spin P) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_pi fun _ =>
    (continuous_value _).sub (continuous_value _)

lemma closed_regular : IsClosed {v : Value E | Regular v} := by
  rw [← closure_subset_iff_isClosed]
  intro v hv
  have eq : ∀ {f g : Value E → ℝ}, Continuous f → Continuous g →
      (∀ w, Regular w → f w = g w) → f v = g v :=
    fun hf hg k => (isClosed_eq hf hg).closure_subset (closure_mono (fun _ => k _) hv)
  exact
    { mono := fun h => (isClosed_le (continuous_value _) (continuous_value _)).closure_subset
        (closure_mono (fun _ k => Regular.mono k h) hv)
      move_eq := fun e r P => eq (continuous_value _) (continuous_value _)
        fun _ k => k.move_eq e r P
      lift_eq := fun P t => eq (continuous_value _) ((continuous_value _).add continuous_const)
        fun _ k => k.lift_eq P t
      grade := fun g P => eq (continuous_const.mul (continuous_value _))
        ((continuous_const.mul (continuous_value _)).add
          (continuous_const.mul (continuous_value _)))
        fun _ k => k.grade g P
      zero := fun A L => eq (continuous_value _) continuous_const fun _ k => k.zero A L
      atom_eq := fun hx => eq (continuous_value _) continuous_const fun _ k => k.atom_eq hx
      tail := fun P _ hy => eq (continuous_value _) ((continuous_value _).add continuous_const)
        fun _ k => k.tail P hy }

end OAI.NumberTheory.BSD.RADCOM.PP
