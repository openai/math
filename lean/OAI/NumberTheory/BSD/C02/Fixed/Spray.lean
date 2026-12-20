module

public import OAI.NumberTheory.BSD.C02.Fixed.Ops
public import OAI.NumberTheory.BSD.C02.Spray.Read

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open Filter
open scoped Classical

universe u
variable {I : Type u} {A B : Slot}

namespace Card

@[implicit_reducible] def spray (x : Card A B) (K : Type) [Field K] : Spray K B A :=
  .core x.C x.score (fun j b a => (x.coef (a,b) j : K))

@[implicit_reducible] def mist (x : Card A B) (K : Type) [Field K] (U : Ultrafilter I) :
    Mist U K B (fun _ => A) :=
  .core U (fun _ => x.C) (fun _ => x.score) (fun _ j b a => (x.coef (a,b) j : K))

variable (K : Type) [Field K] (U : Ultrafilter I)

theorem mist_apply (x : Card A B) (i : I) :
    x.mist K U i = x.spray K := rfl

theorem mist_centered (x : Card A B) : (x.mist K U).Centered :=
  Eventually.of_forall (fun _ => Format.supp_atom 0 x.C x.score)

theorem spray_origin :
    (origin A B).spray K = .origin K B A := by
  unfold spray Spray.origin origin
  apply congrArg (Spray.core (A*B) 0)
  funext j b a
  change ((1 : Matrix (A × B) (A × B) ℚ) (a,b) j : K) =
    if j = (a,b) then 1 else 0
  rw [Matrix.one_apply]
  by_cases h : j = (a,b)
  · rw [ite_eq_left h.symm, ite_eq_left h, Rat.cast_one]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Rat.cast_zero]

omit [Field K] in
private theorem mist_ext {x y : Mist U K B (fun _ => A)} (h : ∀ i, x i = y i) : x = y := by
  cases x; cases y
  congr
  exact funext h

theorem mist_origin :
    (origin A B).mist K U = .origin U K B (fun _ => A) :=
  mist_ext K U fun _ => spray_origin K

variable {K} [CharZero K] {x y : Card A B}

theorem gets_of_le_shift (a : Atmos I K) [a.Air] {b : ℝ} (h : x ≤ y.shift b) :
    (x.mist K a.U).Gets a (y.mist K a.U) b := by
  obtain ⟨M : Matrix y.C x.C ℚ, hM, low⟩ := h
  change y.coef * M = x.coef at hM
  intro r hr
  have scal : ∀ᶠ i in a.U, ∀ k j, (a.tariff i).scalar (M k j) ≤ ↑(r - b) := by
    simp only [eventually_all]
    exact fun k j => Atmos.Air.rat (a:=a) (M k j) (r-b) (sub_pos.mpr hr)
  filter_upwards [scal] with i hi
  refine ⟨Matrix.of (fun j k => (M k j : K)), ?_, ?_⟩
  · intro j d r
    change (x.coef (r,d) j : K) = ∑ k, (M k j : K) * (y.coef (r,d) k : K)
    rw [← hM, Matrix.mul_apply]
    push_cast
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro j k
    change (a.tariff i).scalar (M k j : K) ≤ ↑(r + y.score k - x.score j)
    by_cases e : M k j = 0
    · simp [e]
    refine (hi k j).trans (WithBot.coe_le_coe.mpr ?_)
    have : x.score j ≤ y.score k + b := low k j e
    linarith

theorem compare_of_le (a : Atmos I K) [a.Air] {b : ℝ}
    (hl : (origin A B).shift (-b) ≤ x) (hr : x ≤ (origin A B).shift b) :
    (x.mist K a.U).Compare a b := by
  have hl' : origin A B ≤ x.shift b := by
    simpa [shift_shift] using shift_mono hl (le_refl b)
  constructor
  · exact x.mist_centered K _
  · rw [← mist_origin]
    exact ⟨gets_of_le_shift a hr, gets_of_le_shift a hl'⟩

theorem exists_abs_score_le (x : Card A B) : ∃ b : ℝ, 0 ≤ b ∧ ∀ i, |x.score i| ≤ b := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |x.score j|)
    Finset.univ_nonempty
  exact ⟨_, abs_nonneg (x.score i), fun j => hi j (Finset.mem_univ _)⟩

end Card

namespace CT

variable {K : Type} [Field K] [CharZero K]

theorem compare (x : CT A B) (a : Atmos I K) [a.Air] (b : ℝ)
    (h : ∀ i, |x.score i| ≤ b) :
    (x.mist K a.U).Compare a b :=
  Card.compare_of_le a
    (Card.origin_shift_le x.full (fun i => (abs_le.mp (h i)).1))
    (Card.le_origin_shift (fun i => (abs_le.mp (h i)).2))

theorem exists_compare (x : CT A B) (a : Atmos I K) [a.Air] :
    ∃ b : ℝ, (x.mist K a.U).Compare a b := by
  obtain ⟨b, -, hb⟩ := x.exists_abs_score_le
  exact ⟨b, x.compare a b hb⟩

end CT

/-! ## Image in the row poset

On rational `Card`s (not necessarily full), all the elementary operations
are respected here; in particular center switch is exactly join. Contrast
with passage to final points, where the latter needn't hold.
-/

namespace Card

variable {A' : Slot}

set_option backward.isDefEq.respectTransparency false in
/-- Rational matrix coefficient formula for action on the rows. -/
theorem coef_act (x : Card A B) (M : Matrix A' A ℚ) (a : A') (b : B) (j : x.C) :
    (x.act M).coef (a,b) j = ∑ i, M a i * x.coef (i,b) j := by
  simp [act, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

set_option backward.isDefEq.respectTransparency false in
theorem sum_eq_act_switch (x : Card A B) (y : Card A' B) :
    x.sum y = (x.act (A' := A + A') (Matrix.fromRows 1 0)).switch
      (y.act (Matrix.fromRows 0 1)) := by
  apply ext_mk _ rfl
  ext ⟨a,b⟩ (j|j)
  · change (x.sum y).coef (a,b) (.inl j) = (x.act _).coef (a,b) j
    rw [coef_act]
    cases a <;> simp [Matrix.one_apply] <;> rfl
  · change (x.sum y).coef (a,b) (.inr j) = (y.act _).coef (a,b) j
    rw [coef_act]
    cases a <;> simp [Matrix.one_apply] <;> rfl

private theorem rel_center {F : Format Arena2} (h : F.supp ⊆ {0}) (s i j) :
    F.rel s i j ↔ (s = 0 → i = j) := by
  have h' (z : Arena2) (hz : z ≠ 0) : F.rel z i j := by
    by_contra hn
    exact hz (h ⟨i,j,hn⟩)
  constructor
  · rintro h rfl
    apply F.sep
    intro z
    by_cases e : z = 0
    · exact e ▸ h
    exact h' z e
  · intro k
    by_cases e : s = 0
    · rw [k e]
    exact h' s e

variable (K : Type) [Field K]

private theorem spray_match (x : Card A B) (y : Spray K B A) (h : y.fmt.supp ⊆ {0})
    (e : x.C ≃ y.fmt)
    (hs : ∀ i, y.fmt.score (e i) = x.score i)
    (hc : ∀ i b a, y.val (e i) b a = x.coef (a,b) i) :
    (x.spray K).Match y := by
  apply Format.Match.of_equiv e _ hs
  · exact fun i => funext fun b => funext fun a => hc i b a
  · intro s i j
    rw [rel_center h]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rfl

private theorem supp_spray (x : Card A B) : (x.spray K).fmt.supp ⊆ {0} :=
  Format.supp_atom ..

theorem spray_switch (x y : Card A B) :
    ((x.switch y).spray K).Match
      (.merge {0} (Finset.singleton_nonempty _) (x.spray K) (y.spray K)) := by
  refine spray_match K _ _ ?_ (Equiv.refl _) ?_ ?_
  · rw [show (Spray.merge _ _ _ _).fmt = (x.spray K).fmt.direct (y.spray K).fmt
      {0} (Finset.singleton_nonempty _) from rfl, Format.supp_direct]
    refine Set.union_subset (by simp) (Set.union_subset (x.supp_spray K) (y.supp_spray K))
  · rintro (_|_) <;> rfl
  · rintro (_|_) b a <;> rfl

variable [CharZero K]

set_option backward.isDefEq.respectTransparency false in
theorem spray_act (x : Card A B) (M : Matrix A' A ℚ)
    (N : Matrix A' A K) (h : ∀ i j, N i j = (M i j : K)) :
    ((x.act M).spray K).Match ((x.spray K).post N) := by
  refine spray_match K _ _ (x.supp_spray K) (Equiv.refl _) (fun _ => rfl) ?_
  intro i b a
  change ∑ j, N a j * (x.coef (j,b) i : K) = _
  simp [coef_act, h]

theorem spray_prod {B' : Slot} (x : Card A B) (y : Card A' B') :
    ((x.prod y).spray K).Match ((x.spray K).kron (y.spray K)) := by
  refine spray_match K _ _ ?_ (Equiv.refl _) (fun _ => rfl) ?_
  · change ((x.spray K).fmt * (y.spray K).fmt).supp ⊆ _
    rw [Format.supp_mul]
    exact Set.union_subset (x.supp_spray K) (y.supp_spray K)
  · intro i b a
    exact (Rat.cast_mul (x.coef (a.1,b.1) i.1) (y.coef (a.2,b.2) i.2)).symm

end Card

namespace Read

variable {K S : Type} [Field K] [CharZero K]
variable {a : Atmos I K} [a.Air] {C : Catalog S}
variable (r : Read a C) (R T : Rack C)

def card (x : Card A R.slot) : r.P.T R (fun _ => A) := r.emit R (x.mist K a.U)

theorem card_origin : r.card R (.origin A R.slot) = r.P.o R (fun _ => A) := by
  rw [card, Card.mist_origin, r.emit_origin]

theorem card_shift (x : Card A R.slot) (s : ℝ) :
    r.card R (x.shift s) = r.P.shift (r.card R x) s :=
  r.emit_shift R (x.mist K a.U) tendsto_const_nhds

theorem card_mono {x y : Card A R.slot} (h : x ≤ y) :
    r.card R x ≤ r.card R y := by
  rw [← y.shift_zero, card_shift]
  refine r.emit_center_le R (x.mist_centered K _) (y.mist_centered K _) ?_
  exact Card.gets_of_le_shift a (by rw [y.shift_zero]; exact h)

theorem card_switch (x y : Card A R.slot) :
    r.card R (x.switch y) = r.card R x ⊔ r.card R y := by
  unfold card
  rw [← r.emit_merge R 0]
  exact r.emit_match R (Eventually.of_forall fun _ => x.spray_switch K y)

variable {A' : Slot}

theorem card_act (x : Card A R.slot) (M : Matrix A' A ℚ)
    (m : Mat a (fun _ => A') (fun _ => A)) (h : ∀ i j k, m i j k = (M j k : K)) :
    r.card R (x.act M) = r.P.post m (r.card R x) := by
  unfold card
  rw [← r.emit_post R m]
  exact r.emit_match R (Eventually.of_forall fun i => x.spray_act K M _ (h i))

theorem card_sum (x : Card A R.slot) (y : Card A' R.slot) :
    r.card R (x.sum y) = r.P.sum (r.card R x) (r.card R y) := by
  rw [Card.sum_eq_act_switch, card_switch]
  unfold Panel.sum
  apply congrArg₂ (· ⊔ ·)
  · apply card_act
    rintro i (j|j) k <;> simp [Mat.inl, Mat.pair_apply, Matrix.one_apply]
    split <;> simp
  · apply card_act
    rintro i (j|j) k <;> simp [Mat.inr, Mat.pair_apply, Matrix.one_apply]
    split <;> simp

theorem card_prod (x : Card A R.slot) (y : Card A' T.slot) :
    r.card (R*T) (x.prod y) = r.P.ten (r.card R x) (r.card T y) := by
  unfold card
  rw [← r.emit_kron R T]
  exact r.emit_match _ (Eventually.of_forall fun _ => x.spray_prod K y)

theorem card_reix (x : Card A R.slot) (e : A ≃ A') (f : Rack.Iso R T) :
    r.card T (x.reix e f.perm) =
      r.P.post (Mat.perm a (fun _ => e)) (r.P.via f (r.card R x)) := by
  unfold card
  rw [← r.emit_remap, ← r.emit_reindex]
  rfl

end Read

end OAI.NumberTheory.BSD.C02
