module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Test

/-!
## Mask decomposition for tests

The clopens of Gp act by idempotents. This gets used in two modes:

* patch finite mask bounds, sum over finite filtrations,
* simplify algebraic identities by localization over one color
  (test identities via all ring maps under which the masks
  act as if evaluated at a single given g).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open TopologicalSpace

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

namespace Test

def Color (T : Test p R) {A : Type*} [CommRing A] (f : T.S →+* A) (g : Gp p) :=
  ∀ U : Clopens (Gp p), g ∈ U → f (T.mask U) = 1

namespace Sound

variable {T : Test p R} (h : T.Sound)
include h

lemma color_zero {A : Type*} [CommRing A] {f : T.S →+* A} {g : Gp p} (hc : T.Color f g)
    {U : Clopens (Gp p)} (hu : g ∉ U) : f (T.mask U) = 0 := by
  have := hc Uᶜ hu
  simpa [h.mask_compl] using this

lemma mask_mul {U V : Clopens (Gp p)} (le : U ≤ V) :
    T.mask U * T.mask V = T.mask U := by rw [← h.mask_inf, inf_eq_left.mpr le]

lemma idempotent (U) : IsIdempotentElem (T.mask U) := h.mask_mul le_rfl

lemma mask_sup (U V) : T.mask (U ⊔ V) =
    T.mask U + T.mask V - T.mask U * T.mask V := by
  rw [← compl_compl (U ⊔ V), compl_sup, h.mask_compl, h.mask_inf,
    h.mask_compl, h.mask_compl]
  ring

omit h in
lemma clopen_induction (P : Clopens (Gp p) → Prop) (bot : P ⊥)
    (sup : ∀ U V, P U → P V → P (U ⊔ V))
    (pt : ∀ g, ∃ U, g ∈ U ∧ P U) : P ⊤ := by
  choose U hg hu using pt
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i => (U i : Set (Gp p))) (fun _ => (U _).isOpen) (by intro g _; exact Set.mem_iUnion.mpr ⟨g, hg g⟩)
  have : ⊤ = t.sup U := top_unique (fun g _ => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ g))
    obtain ⟨hi, hm⟩ := Set.mem_iUnion.mp hi
    exact (Finset.le_sup hi : U i ≤ t.sup U) hm) |>.symm
  rw [this]
  clear this ht
  classical
  induction t using Finset.induction with
  | empty => simpa using bot
  | insert _ _ _ ih => rw [Finset.sup_insert]; exact sup _ _ (hu _) ih

universe u
variable {A : Type u} [CommRing A] (f : T.S →+* A)

private def germIdeal (g : Gp p) : Ideal A where
  carrier := {a | ∃ U : Clopens (Gp p), g ∈ U ∧ f (T.mask U) * a = 0}
  zero_mem' := ⟨⊤, trivial, mul_zero _⟩
  add_mem' := by
    rintro a b ⟨U, u, ha⟩ ⟨V, v, hb⟩
    refine ⟨U ⊓ V, ⟨u, v⟩, ?_⟩
    rw [h.mask_inf, map_mul, mul_add, mul_assoc, mul_left_comm, ha, mul_assoc, hb]
    simp
  smul_mem' := by
    rintro a b ⟨U, u, hb⟩
    exact ⟨U, u, by rw [smul_eq_mul, mul_left_comm, hb, mul_zero]⟩

/-- Color verification principle. -/
lemma check {a b : A}
    (hc : ∀ {B : Type u} [CommRing B] (l : A →+* B) g, T.Color (l.comp f) g → l a = l b) :
    a = b := by
  have : f (T.mask ⊤) * (a - b) = 0 := by
    refine clopen_induction (fun U => f (T.mask U) * (a - b) = 0) (by simp [h.mask_bot]) ?_ ?_
    · intro U V hu hv
      rw [h.mask_sup, map_sub, map_add, map_mul, sub_mul, add_mul, hu, hv, mul_assoc, hv]
      ring
    intro g
    change (a - b) ∈ h.germIdeal f g
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    refine hc _ g fun U hu => ?_
    rw [RingHom.comp_apply, ← map_one (Ideal.Quotient.mk _), ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨U, hu, by rw [mul_sub, mul_one, ← map_mul, h.idempotent, sub_self]⟩
  simpa [h.mask_top, sub_eq_zero] using this

lemma checkMat {ι κ : Type*} {a b : Matrix ι κ A}
    (hc : ∀ {B : Type u} [CommRing B] (l : A →+* B) g, T.Color (l.comp f) g → a.map l = b.map l) :
    a = b := by
  ext i j
  exact h.check f fun l g h' => Matrix.ext_iff.mpr (hc l g h') i j

/-- Sum on a clopen partition. -/
lemma sum_mask {ι : Type*} [Fintype ι] (U : ι → Clopens (Gp p))
    (cover : ∀ g, ∃! i, g ∈ U i) : ∑ i, T.mask (U i) = 1 := by
  apply h.check (RingHom.id _)
  intro B _ l g hg
  obtain ⟨i, hi, hu⟩ := cover g
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), map_one]
  · exact hg _ hi
  · intro j _ ne
    exact h.color_zero hg (fun he => ne (hu _ he))

end Sound

lemma exists_maskBound (T : Test p R) (U : Finset (Clopens (Gp p))) :
    ∃ n : ℕ, T.MaskBound U (T.Z ^ n) := by
  choose d a ha using fun V => IsLocalization.Away.surj T.Z (T.mask V)
  refine ⟨U.sup d, ⟨_, dvd_rfl⟩, fun V hv => ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup hv : d V ≤ U.sup d)
  refine ⟨a V * T.Z ^ k, ?_⟩
  rw [map_mul, ← ha, hk, map_pow, map_pow, pow_add]
  ring

end Test
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
