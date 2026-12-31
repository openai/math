module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cap

/-!
# Coefficient-bounded words and basic books
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter MPoly Stage MvPolynomial

variable {μ : Type} {u : Ultrafilter ℕ} {p q : Pin} {l h : μ → ℝ}
variable {f g : ℕ → Poly μ}

/-- Word of bounded coefficients at every place (trivialized if u isn't free). -/
def bound (u : Ultrafilter ℕ) (p : Pin) : Word μ u where
  carrier := {z | (u : Filter ℕ) ≤ atTop → ∀ ε : ℝ, 0 < ε →
    z ∈ sheet u (fun n => {f | boundAt n p ε f})}
  zero_mem' := fun _ _ _ => mem_sheet (f := 0) |>.2 (Eventually.of_forall (fun _ => boundAt_zero))
  neg_mem' := by
    intro z
    induction z using Germ.inductionOn with
    | _ f =>
      intro hf hu ε hε
      exact mem_sheet (f := -f) |>.2 ((mem_sheet.1 (hf hu ε hε)).mono
        fun _ h => boundAt.neg h)
  add_mem' := by
    intro z w
    refine Germ.inductionOn₂ z w ?_
    intro f g hf hg hu δ hδ
    obtain ⟨ε,hε,he⟩ := exists_between hδ
    refine mem_sheet (f := f+g) |>.2 ?_
    filter_upwards [mem_sheet.1 (hf hu ε hε), mem_sheet.1 (hg hu ε hε),
      (exp_late (sub_pos.mpr he) 2).filter_mono hu] with _ h₁ h₂ hn
    exact boundAt.add h₁ h₂ he.le hn

variable {z w : Raw μ u}

lemma mem_bound' :
    (↑f : Raw μ u) ∈ bound u p ↔
    ((u : Filter ℕ) ≤ atTop → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in u, boundAt n p ε (f n)) := Iff.rfl

lemma mem_bound (hu : (u : Filter ℕ) ≤ atTop) :
    (↑f : Raw μ u) ∈ bound u p ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in u, boundAt n p ε (f n) :=
  mem_bound'.trans (imp_iff_right hu)

lemma mem_bound_film (hu : (u : Filter ℕ) ≤ atTop) :
    z ∈ bound u p ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in u, boundAt n p ε (film z n) := by
  rw [← mem_bound hu, film_ok]

lemma bound_mono (hp : p ≤ q) : bound u p ≤ (bound u q : Word μ u) := by
  intro z
  induction z using Germ.inductionOn
  rw [mem_bound', mem_bound']
  exact fun hz hu ε hε => (hz hu ε hε).mono fun _ h => h.mono hp le_rfl

lemma bound_inf : bound u p ⊓ bound u q = (bound u (p ⊓ q) : Word μ u) := by
  refine le_antisymm ?_ (le_inf (bound_mono inf_le_left) (bound_mono inf_le_right))
  intro z
  induction z using Germ.inductionOn
  rintro ⟨hp, hq⟩
  refine mem_bound'.mpr fun hu ε hε => ?_
  filter_upwards [(mem_bound hu).1 hp ε hε, (mem_bound hu).1 hq ε hε]
    with _ h h' using h.meet h'


lemma bound_mul [Finite μ] (hz : z ∈ bound u p) (hr : z ∈ rect u l h) (hw : w ∈ bound u q) :
    z*w ∈ bound u (p+q) := by
  rw [← film_ok z, ← film_ok w, ← Germ.coe_mul]
  refine mem_bound'.mpr fun hu δ hδ => ?_
  let ε := δ/3
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε+ε < δ := by unfold ε; linarith
  filter_upwards [(mem_bound_film hu).1 hz ε hε, (mem_bound_film hu).1 hw ε hε,
    mem_rect_film.1 hr, (grid_exp l h (sub_pos.mpr he)).filter_mono hu]
    with _ hz hw hr hn
  exact hz.mul hw he.le
    ((Nat.cast_le.mpr (Finset.card_le_card (rectAt_iff_grid.1 hr))).trans hn)

lemma tame_bound : Tame (bound u p : Word μ u) := by
  by_cases hu : (u : Filter ℕ) ≤ atTop
  · let e := fun n : ℕ => 1 / (n+1:ℝ)
    have he (n) : 0 < e n := by unfold e; positivity
    have eq : ground (bound u p : Word μ u) =
        ⋂ k : ℕ, sheet u (fun n => {f | boundAt n p (e k) f}) := by
      ext z
      induction z using Germ.inductionOn with | _ f =>
      change ((↑f : Raw μ u) ∈ bound u p ↔ _)
      simp only [mem_bound hu, Set.mem_iInter, mem_sheet, Set.mem_ofPred_eq]
      constructor
      · exact fun h k => h _ (he k)
      · intro h ε hε
        obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
        exact (h k).mono fun _ hn => hn.mono le_rfl hk.le
    rw [Tame, eq]
    exact nested_iInter (fun _ => nested_sheet _)

  · have eq : (bound u p : Word μ u) = ⊤ :=
      top_unique fun _ _ hh => (hu hh).elim
    rw [eq]; exact tame_top

/-- Rectangular basic book. -/
def book (u : Ultrafilter ℕ) (F : GField) (p : Pin) (l h : μ → ℝ) : Word μ u :=
  over u F ⊓ bound u p ⊓ rect u l h

def deck (u : Ultrafilter ℕ) (F : GField) (p : Pin) (a : μ → ℝ) : Word μ u :=
  book u F p 0 a

variable {F : GField} {a l' h' : μ → ℝ}

lemma mem_book :
    z ∈ book u F p l h ↔ z ∈ over u F ∧ z ∈ bound u p ∧ z ∈ rect u l h :=
  and_assoc

lemma book_over : book u F p l h ≤ over u F := inf_le_left.trans inf_le_left
lemma book_bound : book u F p l h ≤ bound u p := inf_le_left.trans inf_le_right
lemma book_rect : book u F p l h ≤ rect u l h := inf_le_right

lemma mem_deck :
    z ∈ deck u F p a ↔ z ∈ over u F ∧ z ∈ bound u p ∧ z ∈ rect u 0 a := mem_book

lemma deck_over : deck u F p a ≤ over u F := book_over
lemma deck_bound : deck u F p a ≤ bound u p := book_bound
lemma deck_rect : deck u F p a ≤ rect u 0 a := book_rect

lemma tame_book : Tame (book u F p l h) := (tame_over.inf tame_bound).inf tame_rect
lemma tame_deck : Tame (deck u F p a) := tame_book


lemma book_mono (hp : p ≤ q) (hl : l' ≤ l) (hh : h ≤ h') :
    book u F p l h ≤ book u F q l' h' :=
  inf_le_inf (inf_le_inf le_rfl (bound_mono hp)) (rect_mono hl hh)
lemma deck_mono (hp : p ≤ q) : deck u F p a ≤ deck u F q a := book_mono hp le_rfl le_rfl

lemma book_up {E : GField} (hF : F ≤ E) :
    book u F p l h ≤ book u E p l h :=
  inf_le_inf (inf_le_inf (over_mono hF) le_rfl) le_rfl

lemma book_inf :
    book u F p l h ⊓ book u F q l' h' = book u F (p⊓q) (l⊔l') (h⊓h') := by
  unfold book
  rw [← bound_inf, ← rect_inf]
  rw [inf_inf_inf_comm, inf_inf_inf_comm (over _ _) (bound _ _), inf_idem]

lemma deck_inf : deck u F p a ⊓ deck u F q a = deck u F (p⊓q) a := by
  unfold deck
  rw [book_inf, sup_idem, inf_idem]

lemma book_mul [Finite μ] (hz : z ∈ book u F p l h) (hw : w ∈ book u F q l' h') :
    z*w ∈ book u F (p+q) (l+l') (h+h') :=
  mem_book.mpr ⟨over_mul (book_over hz) (book_over hw),
    bound_mul (book_bound hz) (book_rect hz) (book_bound hw),
    rect_mul (book_rect hz) (book_rect hw)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
