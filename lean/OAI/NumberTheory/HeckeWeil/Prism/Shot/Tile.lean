module

public import OAI.NumberTheory.HeckeWeil.Prism.Root.Tap

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open MeasureTheory Insertion
open T Bell MvPolynomial

variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [SaleAPI]
variable {P : Price Site T}
variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {Y : Type} [Fintype Y]

namespace Insertion.Bare

variable {x : Bell P A} {y : A} {f : PL Site}

lemma zero : Bare x 0 f := by
  induction f using PL.induction with
  | pair _ => exact .tap Has.zero
  | sup _ _ h k => exact h.sup k
  | inf _ _ h _ => exact h.mono inf_le_left

omit [Quiet T] [SaleAPI] in
lemma add_same {z} (h : Bare x y f) (k : Bare x z f) : Bare x (y + z) f :=
  (h.add k).mono (le_inf le_rfl le_rfl)

lemma stay (h : Bare x y f) (w : Bell P A) : Bare (x * w) y f := by
  induction h with
  | tap h => exact .tap (h.stay w)
  | add _ _ h k => exact h.add k
  | sup _ _ h k => exact h.sup k
  | mono _ le h => exact h.mono le

lemma right (h : Bare x y f) (w : Bell P A) : Bare (w * x) y f := by rw [mul_comm]; exact h.stay w

lemma send (h : Bare x y f) (g : A →ₐ[K] B) : Bare (x.send g) (g y) f := by
  induction h with
  | tap h => exact .tap (h.send g)
  | add _ _ h k => rw [map_add]; exact h.add k
  | sup _ _ h k => exact h.sup k
  | mono _ le h => exact h.mono le

lemma sum {I : Type*} (s : Finset I) (z : I → A) (h : ∀ i ∈ s, Bare x (z i) f) :
    Bare x (∑ i ∈ s, z i) f :=
  Finset.sum_induction z (Bare x · f) (fun _ _ => add_same) zero h

lemma neg (h : Bare x y f) : Bare x (-y) f := by
  induction h with
  | tap h => exact .tap h.neg
  | add _ _ h k => rw [neg_add]; exact h.add k
  | sup _ _ h k => exact h.sup k
  | mono _ le h => exact h.mono le

lemma sub_same {z} (h : Bare x y f) (k : Bare x z f) : Bare x (y - z) f := by
  rw [sub_eq_add_neg]; exact h.add_same k.neg

lemma smul (h : Bare x y f) {c : K} {d : ℝ} (hc : ValGE (shade T) c d) :
    Bare x (c • y) (f + PL.const d) := by
  induction h with
  | tap h =>
    refine Bare.mono (.tap (h.smul hc)) fun p => ?_
    simp [Pair.apply_def, add_assoc]
  | add _ _ h k =>
    rw [smul_add]
    refine (h.add k).mono (le_inf (add_le_add inf_le_left le_rfl)
      (add_le_add inf_le_right le_rfl))
  | sup _ _ h k => exact (h.sup k).mono (fun p => (max_add_add_right ..).ge)
  | mono _ le h => exact h.mono (add_le_add le le_rfl)

end Insertion.Bare

omit [Quiet T] [SaleAPI] in
lemma Bell.Tapped.bare {x : Bell P A} {y f} (h : x.Tapped y f) : Bare x y f := by
  obtain ⟨⟨s, hs, rfl⟩, ht⟩ := h
  exact Finset.sup'_induction hs _ (fun _ h _ k => h.sup k)
    (fun a ha => Bare.tap (ht a (Finset.le_sup' _ ha)))

lemma Bell.Tapped.stay {x : Bell P A} {y f} (h : x.Tapped y f) (w : Bell P A) :
    (x * w).Tapped y f := ⟨h.1, fun a ha => (h.2 a ha).stay w⟩

lemma Bell.Tapped.right {x : Bell P A} {y f} (h : x.Tapped y f) (w : Bell P A) :
    (w * x).Tapped y f := by rw [mul_comm]; exact h.stay w

lemma Bell.Tapped.neg {x : Bell P A} {y f} (h : x.Tapped y f) :
    x.Tapped (-y) f := ⟨h.1, fun a ha => (h.2 a ha).neg⟩

/-- Endpoints of one clause. -/
structure Tile where
  /-- Index. -/
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  /-- Tile's taps. -/
  pairs : I → Pair Site

attribute [instance] Tile.finite Tile.nonempty

namespace Tile

variable (t : Tile)

section

omit [SaleAPI]

/-- Tile profile. -/
def page : PL Site := env t.pairs

/-- Single endpoint. -/
def one (a : Pair Site) : Tile := ⟨Unit, fun _ => a⟩

/-- Merge endpoints. -/
def join (s : Tile) : Tile := ⟨_, Sum.elim t.pairs s.pairs⟩

@[simp] lemma page_one (a : Pair Site) : (one a).page = a.pl := env_const _

@[simp] lemma page_join (s : Tile) : (t.join s).page = t.page ⊔ s.page := env_join _ _

/-- Highest endpoint at zero, strict modulo duplicates. -/
def Top (a : Pair Site) : Prop := TopTap t.pairs a

lemma top_one (a) : (one a).Top a := ⟨⟨(), rfl⟩, fun _ => .refl _⟩

/-- Tile price at top root. -/
def rate (a : Pair Site) : ℝ := ∫ p, t.page p - a p ∂bose 0

variable {t} {a : Pair Site}

lemma Top.zero (h : t.Top a) : t.page 0 = a.b := by
  simpa [page, sub_eq_zero] using (TopTap.near h).self_of_nhds

lemma Top.join (h : t.Top a) {s : Tile} (lt : s.page 0 < t.page 0) : (t.join s).Top a := by
  rw [h.zero] at lt
  exact TopTap.join h (fun i => .inr (lt_of_le_of_lt
    (by simpa [page] using le_env s.pairs i 0) lt))

lemma Top.rate_join [KernelAPI] (h : t.Top a) {s : Tile} (lt : s.page 0 < t.page 0) :
    (t.join s).rate a = t.rate a + excess s.page t.page := by
  have eqn : (fun p => (t.join s).page p - a p) =
      fun p => t.page p - a p + (s.page p - t.page p)⁺ := by
    funext p; rw [page_join, PL.sup_apply]
    rw [show (s.page p - t.page p)⁺ = max (t.page p) (s.page p) - t.page p by
      rw [← max_sub_sub_right, sub_self, max_comm]; rfl]
    abel
  rw [rate, eqn]
  exact integral_add (TopTap.integrable h _) (PL.integrable_excess lt _)

end

/-- Tile play. -/
def play (P : Price Site T) (y : A) := pipe P t.pairs (fun _ => y)

lemma play_one (a : Pair Site) (y : A) :
    (one a).play P y = tap P y a := Fintype.prod_unique (fun _ : Unit => tap P y a)

lemma play_join (s : Tile) (y : A) :
    (t.join s).play P y = t.play P y * s.play P y := by
  unfold play join pipe; exact Fintype.prod_sum_type _

lemma play_send (y : A) (g : A →ₐ[K] B) :
    (t.play P y).send g = t.play P (g y) := pipe_send _ _ _

lemma ge (y : A) : 1 ≤ t.play P y := pipe_ge _ _

lemma tapped (y : A) : (t.play P y).Tapped y t.page :=
  Tapped.finSup fun i => (pipe_has t.pairs (fun _ => y) i).tapped

variable [WidthRules] [Price.ScoreRules] [KernelAPI]

lemma add {x : Bell P A} {y f} (h : Bare x y f) (h0 : t.page 0 < f 0) :
    x * t.play P y ≤ x * cash (excess t.page f) := by
  apply le_def.mpr; intro w; rw [eval_cash]
  exact taps P x w t.pairs h h0

variable {t} {a : Pair Site}

lemma Top.bill (h : t.Top a) :
    bill (fun _ : Unit => a) (t.play P (X (R := A) ())) = cash (t.rate a) := by
  have e := model_cash (A := A) (fun _ : Unit => a) t.pairs (fun _ _ => 1)
    (scalar_eq P h)
  simp_rw [model, lin_unit] at e
  exact e

lemma bill_many {t : Y → Tile} {a : Y → Pair Site} (h : ∀ i, (t i).Top (a i)) :
    bill a (∏ i, (t i).play P (X (R := A) i)) = cash (∑ i, (t i).rate (a i)) := by
  have e := bill_diagonal a (fun i => (t i).play P (X (R := A) ()))
  simp_rw [play_send, plant_X] at e
  rw [e, cash_sum]
  exact Finset.prod_congr rfl fun i _ => (h i).bill

end Tile

end OAI.NumberTheory.HeckeWeil.Prism
