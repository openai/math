module

public import OAI.NumberTheory.BSD.C02.Rot.Core.Fold

/-! Rate estimates for general price books. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rot

open HeckeWeil.T Transcendence Tensor
open ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} {d : E → E → ℝ} [Field K] {C : Tariff K} {p : Book E K}

lemma Perfect.crude (h : Perfect d C p) {s : Finset E} (hs : s.Nonempty) :
    Crude p s (p.rate s + s.card * C.c) :=
  h.toGeneral.split_crude (h.split hs) hs

lemma ghzView_insert [DecidableEq E] (a : E) (s : Finset E) (X : Type) :
    ghzView (insert a s) X = View.atom a X ⊔ ghzView s X := by
  ext
  simp [ghzView, or_imp]

namespace General

variable (h : General d C p)

include h

lemma ghz_pair [DecidableEq E] (a b : E) (X : Type) [Finite X] :
    p.ghz {a, b} X = p.val (Layout.wire a b X) (wire X K) := by
  let := Fintype.ofFinite X
  have e : wire X K = View.push (fun x => (x, x)) 1 := by
    funext ⟨x, y⟩
    rw [View.push_apply, Finset.sum_eq_single x]
    · simp [wire]
    · intro z _ hz; simp [hz]
    · simp
  rw [e]
  apply h.vval_encode
  intro t x y
  simp [ghzView, Layout.wire, or_imp]

lemma val_wire [DecidableEq E] (a b : E) (X : Type) [Finite X] [Nonempty X] :
    p.val (Layout.wire a b X) (wire X K) = ↑(p.rate {a, b} * Real.log (Nat.card X)) := by
  rw [← h.ghz_pair, h.ghz_eq (by simp)]

private lemma ghz_bool_le {s : Finset E} (hs : s.Nonempty) {x : ℝ}
    (hx : p.ghz s Bool ≤ ↑(x * Real.log (Nat.card Bool))) : p.rate s ≤ x := by
  rw [h.ghz_eq hs, WithBot.coe_le_coe] at hx
  exact le_of_mul_le_mul_right hx (Real.log_pos (by norm_num))

lemma rate_singleton_le (a : E) : p.rate {a} ≤ C.c := by
  refine h.ghz_bool_le (by simp) ?_
  rw [Book.ghz, ghzView, View.copies_singleton]
  change p.vval (Layout.atom a Bool).view _ ≤ _
  rw [h.vval_view]
  exact (h.atom_upper a 1).trans C.mass_one_bound

lemma rate_insert [DecidableEq E] (s : Finset E) (a b : E) :
    p.rate (insert b s) ≤ p.rate (insert a s) + d a b := by
  refine h.ghz_bool_le (by simp) ?_
  rw [add_mul, WithBot.coe_add, ← h.ghz_eq (by simp)]
  simp only [Book.ghz, ghzView_insert]
  exact h.change_copy a b (id : Bool → Bool) _ _

lemma rate_pair_le [DecidableEq E] (a b : E) : p.rate {a, b} ≤ d a b + C.c := by
  rw [Finset.pair_comm, add_comm]
  apply (h.rate_insert _ a b).trans
  simpa using add_le_add (h.rate_singleton_le a) (le_refl (d a b))

lemma rate_move [DecidableEq E] {I : Type} {s : Finset I} (hs : s.Nonempty) (a b : I → E) :
    p.rate (s.image b) ≤ p.rate (s.image a) + ∑ i ∈ s, d (a i) (b i) := by
  refine h.ghz_bool_le (hs.image b) ?_
  rw [add_mul, WithBot.coe_add, ← h.ghz_eq (hs.image a)]
  simp only [Book.ghz, ghzView, View.copies_eq_sup, Finset.sup_image, Finset.sum_mul]
  exact (Change.finset_sup s _ _ _ (fun i _ => h.change_copy (a i) (b i) id)).bound _

lemma rate_le (o : E) {s : Finset E} (hs : s.Nonempty) :
    p.rate s ≤ C.c + ∑ i ∈ s, d o i := by
  apply le_trans _ (add_le_add (h.rate_singleton_le o) le_rfl)
  simpa [Finset.image_const hs] using h.rate_move hs (fun _ => o) id

end General

end OAI.NumberTheory.BSD.C02.Rot
