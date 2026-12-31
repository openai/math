module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Raw

/-!
# Literal tests: rectangular support, coefficient field, finite jets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter MPoly Stage
open MvPolynomial (C X mem_support_iff)

variable {μ : Type} {u : Ultrafilter ℕ}

def rectAt (n : ℕ) (l h : μ → ℝ) (f : Poly μ) : Prop :=
  ∀ e ∈ f.support, ∀ i, ↑n.factorial * l i ≤ e i ∧ (e i : ℝ) < ↑n.factorial * h i

def overAt (F : GField) (f : Poly μ) : Prop := ∀ e, f.coeff e ∈ F.subfield

def jetAt (n : ℕ) (i : μ) (x : K) (r : ℝ) (f : Poly μ) : Prop :=
  (X i - C x)^⌊(n.factorial : ℝ) * r⌋₊ ∣ f

variable {n : ℕ} {F : GField} {l h l' h' : μ → ℝ} {f g : Poly μ}

lemma overAt_zero : overAt F (0 : Poly μ) := fun e => by
  rw [AddMonoidAlgebra.coeff_zero]; exact F.subfield.zero_mem
lemma overAt.add (hf : overAt F f) (hg : overAt F g) : overAt F (f + g) := fun e => by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact F.subfield.add_mem (hf e) (hg e)
lemma overAt.neg (hf : overAt F f) : overAt F (-f) := fun e => by
  rw [MvPolynomial.coeff_neg]; exact F.subfield.neg_mem (hf e)
lemma overAt.mul (hf : overAt F f) (hg : overAt F g) : overAt F (f * g) := fun e => by
  classical
  rw [MvPolynomial.coeff_mul]
  exact F.subfield.sum_mem (fun _ _ => F.subfield.mul_mem (hf _) (hg _))

lemma overAt_monomial (e : μ →₀ ℕ) {a : K} (ha : a ∈ F.subfield) :
    overAt F (MvPolynomial.monomial e a) := fun _ => by
  classical
  rw [MvPolynomial.coeff_monomial]
  split
  · exact ha
  · exact F.subfield.zero_mem

lemma overAt_C {a : K} (ha : a ∈ F.subfield) : overAt F (C a : Poly μ) :=
  overAt_monomial 0 ha

lemma overAt_one : overAt F (1 : Poly μ) := overAt_C F.subfield.one_mem

lemma overAt.pow (hf : overAt F f) (k : ℕ) : overAt F (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact overAt_one
  | succ _ ih => rw [pow_succ]; exact ih.mul hf

lemma overAt.up (hf : overAt F f) {E : GField} (h : F ≤ E) : overAt E f :=
  fun e => h (hf e)

lemma rectAt_zero : rectAt n l h 0 := by simp [rectAt]

lemma rectAt.add (hf : rectAt n l h f) (hg : rectAt n l h g) :
    rectAt n l h (f + g) := by
  classical
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h'|h'
  · exact hf e h'
  · exact hg e h'

lemma rectAt.neg (hf : rectAt n l h f) : rectAt n l h (-f) := by
  unfold rectAt
  rw [MvPolynomial.support_neg]
  exact hf


lemma rectAt.mul (hf : rectAt n l h f) (hg : rectAt n l' h' g) :
    rectAt n (l+l') (h+h') (f*g) := by
  classical
  intro e he i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g he)
  rw [Pi.add_apply, Pi.add_apply, mul_add, mul_add, Finsupp.add_apply, Nat.cast_add]
  exact ⟨add_le_add (hf a ha i).1 (hg b hb i).1, add_lt_add (hf a ha i).2 (hg b hb i).2⟩

lemma rectAt.mono (hf : rectAt n l h f) (hl : l' ≤ l) (hh : h ≤ h') :
    rectAt n l' h' f := fun e he i =>
  ⟨(mul_le_mul_of_nonneg_left (hl i) (Nat.cast_nonneg _)).trans (hf e he i).1,
    (hf e he i).2.trans_le (mul_le_mul_of_nonneg_left (hh i) (Nat.cast_nonneg _))⟩

lemma rectAt.meet (hf : rectAt n l h f) (hf' : rectAt n l' h' f) :
    rectAt n (l⊔l') (h⊓h') f := by
  intro e he i
  constructor
  · rcases max_choice (l i) (l' i) with em|em
    · rw [Pi.sup_apply, em]; exact (hf e he i).1
    · rw [Pi.sup_apply, em]; exact (hf' e he i).1
  · rcases min_choice (h i) (h' i) with em|em
    · rw [Pi.inf_apply, em]; exact (hf e he i).2
    · rw [Pi.inf_apply, em]; exact (hf' e he i).2

lemma rectAt.C_mul (hf : rectAt n l h f) (a : K) : rectAt n l h (C a * f) := by
  intro e he
  apply hf
  rw [mem_support_iff, MvPolynomial.coeff_C_mul] at he
  exact mem_support_iff.mpr (right_ne_zero_of_mul he)

/-- Internal word constructor. -/
def row (u : Ultrafilter ℕ) (R : ℕ → Poly μ → Prop)
    (zero : ∀ n, R n 0)
    (add : ∀ {n f g}, R n f → R n g → R n (f + g))
    (neg : ∀ {n f}, R n f → R n (-f)) : Word μ u where
  carrier := sheet u (fun n => { f | R n f })
  zero_mem' := mem_sheet (f := 0) |>.2 (Eventually.of_forall zero)
  add_mem' := by
    intro x y
    refine Germ.inductionOn₂ x y ?_
    intro f g hf hg
    exact mem_sheet (f := f+g) |>.2 (((mem_sheet.1 hf).and (mem_sheet.1 hg)).mono
      fun _ h => add h.1 h.2)
  neg_mem' := by
    intro x
    induction x using Germ.inductionOn with
    | _ f =>
      exact fun hf => mem_sheet (f := -f) |>.2 ((mem_sheet.1 hf).mono fun _ h => neg h)

def rect (u : Ultrafilter ℕ) (l h : μ → ℝ) : Word μ u :=
  row u (fun n => rectAt n l h) (fun _ => rectAt_zero) rectAt.add rectAt.neg

def over (u : Ultrafilter ℕ) (F : GField) : Word μ u :=
  row u (fun _ => overAt F) (fun _ => overAt_zero) overAt.add overAt.neg

def jet (u : Ultrafilter ℕ) (i : μ) (x : K) (r : ℝ) : Word μ u :=
  row u (fun n => jetAt n i x r) (fun _ => dvd_zero _) (fun a b => dvd_add a b)
    (fun a => dvd_neg.mpr a)

variable {i : μ} {x : K} {r : ℝ} {z w : Raw μ u}

lemma tame_rect : Tame (rect u l h) := nested_sheet _
lemma tame_over : Tame (over u F : Word μ u) := nested_sheet _
lemma tame_jet : Tame (jet u i x r) := nested_sheet _

lemma mem_rect {f : ℕ → Poly μ} :
    (↑f : Raw μ u) ∈ rect u l h ↔ ∀ᶠ n in u, rectAt n l h (f n) := Iff.rfl

lemma mem_over {f : ℕ → Poly μ} :
    (↑f : Raw μ u) ∈ over u F ↔ ∀ᶠ n in u, overAt F (f n) := Iff.rfl

lemma mem_jet {f : ℕ → Poly μ} :
    (↑f : Raw μ u) ∈ jet u i x r ↔ ∀ᶠ n in u, jetAt n i x r (f n) := Iff.rfl

lemma mem_rect_film : z ∈ rect u l h ↔ ∀ᶠ n in u, rectAt n l h (film z n) := by
  rw [← mem_rect, film_ok]

lemma mem_over_film : z ∈ over u F ↔ ∀ᶠ n in u, overAt F (film z n) := by
  rw [← mem_over, film_ok]

lemma mem_jet_film : z ∈ jet u i x r ↔ ∀ᶠ n in u, jetAt n i x r (film z n) := by
  rw [← mem_jet, film_ok]

lemma over_mono {E : GField} (fe : F ≤ E) : over u F ≤ (over u E : Word μ u) :=
  fun _ hz => mem_over_film.2 ((mem_over_film.1 hz).mono fun _ hn => hn.up fe)

lemma over_mul (hz : z ∈ over u F) (hw : w ∈ over u F) : z*w ∈ over u F := by
  rw [← film_ok z, ← film_ok w, ← Germ.coe_mul, mem_over]
  exact ((mem_over_film.1 hz).and (mem_over_film.1 hw)).mono fun _ hn => hn.1.mul hn.2

lemma rect_mono (hl : l' ≤ l) (hh : h ≤ h') : rect u l h ≤ rect u l' h' :=
  fun _ hz => mem_rect_film.2 ((mem_rect_film.1 hz).mono fun _ hn => hn.mono hl hh)

lemma rect_inf : rect u l h ⊓ rect u l' h' = rect u (l ⊔ l') (h ⊓ h') := by
  refine le_antisymm ?_ (le_inf (rect_mono le_sup_left inf_le_left)
    (rect_mono le_sup_right inf_le_right))
  rintro z ⟨hz, hz'⟩
  exact mem_rect_film.2 (((mem_rect_film.1 hz).and (mem_rect_film.1 hz')).mono
    fun _ hn => hn.1.meet hn.2)

lemma rect_mul (hz : z ∈ rect u l h) (hw : w ∈ rect u l' h') :
    z*w ∈ rect u (l+l') (h+h') := by
  rw [← film_ok z, ← film_ok w, ← Germ.coe_mul, mem_rect]
  exact ((mem_rect_film.1 hz).and (mem_rect_film.1 hw)).mono fun _ hn => hn.1.mul hn.2

lemma jet_anti {s} (h : r ≤ s) : jet u i x s ≤ jet u i x r := by
  intro z hz
  refine mem_jet_film.2 ((mem_jet_film.1 hz).mono fun n hn => ?_)
  exact dvd_trans (pow_dvd_pow _ (Nat.floor_mono
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))) hn

lemma jet_nonpos (h : r ≤ 0) : jet u i x r = ⊤ := by
  apply top_unique
  intro z _
  refine mem_jet_film.2 (Eventually.of_forall fun n => ?_)
  unfold jetAt
  rw [Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h),
    pow_zero]
  exact one_dvd _

lemma jet_mul_left (hz : z ∈ jet u i x r) (w : Raw μ u) : w*z ∈ jet u i x r := by
  rw [← film_ok z, ← film_ok w, ← Germ.coe_mul, mem_jet]
  exact (mem_jet_film.1 hz).mono fun _ hn => dvd_mul_of_dvd_right hn _

/-- Order at least k; at infinity, relative to degree cap D. -/
def snipAt (i : μ) (x : Option MPoly.K) (D k : ℕ) (f : MPoly.Poly μ) : Prop :=
  match x with
  | none => ∀ z ∈ f.support, z i + k ≤ D
  | some x => (MvPolynomial.X i - MvPolynomial.C x)^k ∣ f

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
