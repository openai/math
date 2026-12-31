module

public import Mathlib.GroupTheory.Index
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Positivity

/-!
# Index ratios

For an abelian group hom, take the quotient of coker size by kernel
size, with infinite cardinals counted as zero (and division by zero
also zero). Multiplicativity needs a finiteness hypothesis, but
on one side suffices. For the p-th power hom, the invariant therefore
only changes along maps which have infinite kernel or cokernel; it
also behaves well in short exact sequences.
-/

@[expose] public section
noncomputable section

namespace OAI.GroupTheory.Langlands.Fredholm

open Function Subgroup

variable {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]

/-- Cokernel-size over kernel-size, zero if either is infinite. -/
def ratio (f : A →* B) : ℝ :=
  f.range.index / (Nat.card f.ker : ℝ)

theorem ratio_nonneg (f : A →* B) : 0 ≤ ratio f := by
  unfold ratio; positivity

theorem ratio_ne_zero (f : A →* B) :
    ratio f ≠ 0 ↔ f.range.index ≠ 0 ∧ Nat.card f.ker ≠ 0 := by
  simp [ratio]

theorem ratio_injective {f : A →* B} (hf : Injective f) : ratio f = f.range.index := by
  rw [ratio, (MonoidHom.ker_eq_bot_iff f).mpr hf]
  simp

theorem ratio_bijective {f : A →* B} (hf : Bijective f) : ratio f = 1 := by
  rw [ratio_injective hf.1, f.range_eq_top.mpr hf.2, index_top, Nat.cast_one]

theorem ratio_finite [Finite A] (f : A →* A) : ratio f = 1 := by
  rw [ratio, index_range, div_self]
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

theorem rel_card {H K : Subgroup A} (h : H ≤ K) :
    Nat.card K = Nat.card H * H.relIndex K := by
  rw [← relIndex_bot_left, ← relIndex_bot_left, relIndex_mul_relIndex _ _ _ bot_le h]

theorem inf_card (H K : Subgroup A) :
    Nat.card K = Nat.card ↥(H ⊓ K) * H.relIndex K := by
  rw [rel_card (inf_le_right (a := H) (b := K)), inf_relIndex_right]

theorem sup_index (H K : Subgroup A) :
    H.index = H.relIndex K * (H ⊔ K).index := by
  rw [← relIndex_mul_index (show H ≤ H ⊔ K from le_sup_left), relIndex_sup_left]

theorem card_ker_comp (f : A →* B) (g : B →* C) :
    Nat.card (g.comp f).ker =
      Nat.card f.ker * Nat.card ↥(f.range ⊓ g.ker) := by
  change Nat.card (g.ker.comap f) = _
  rw [rel_card (ker_le_comap f g.ker), relIndex_ker, map_comap_eq]

theorem ratio_comp {f : A →* B} {g : B →* C}
    (h : ratio f ≠ 0 ∨ ratio g ≠ 0) :
    ratio (g.comp f) = ratio f * ratio g := by
  have ht : (f.range.relIndex g.ker : ℝ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    rw [ratio_ne_zero, ratio_ne_zero, sup_index f.range g.ker, inf_card f.range g.ker] at h
    exact h.elim (fun h => left_ne_zero_of_mul h.1) (fun h => right_ne_zero_of_mul h.2)
  unfold ratio
  rw [MonoidHom.range_comp, index_map, card_ker_comp,
    sup_index f.range g.ker, inf_card f.range g.ker, ← mul_div_mul_comm]
  simp only [Nat.cast_mul]
  symm
  rw [mul_assoc, ← mul_assoc (Nat.card _ : ℝ),
    mul_comm _ (f.range.relIndex g.ker : ℝ), mul_div_mul_left _ _ ht]

theorem ratio_pow (f : Monoid.End A) (n : ℕ) : ratio (f ^ n) = ratio f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ratio_bijective bijective_id
  | succ n ih =>
    by_cases hf : ratio f = 0
    · rw [hf, zero_pow n.succ_ne_zero]
      refine not_ne_iff.mp (fun h => ?_)
      apply (show ¬ ratio f ≠ 0 from not_not.mpr hf)
      erw [ratio_ne_zero] at h ⊢
      constructor
      · have hh := h.1
        rw [pow_succ'] at hh
        change (f.comp (f ^ n)).range.index ≠ 0 at hh
        erw [MonoidHom.range_comp, index_map] at hh
        exact right_ne_zero_of_mul hh
      · have hh := h.2
        rw [pow_succ] at hh
        change Nat.card ((f ^ n).comp f).ker ≠ 0 at hh
        erw [card_ker_comp] at hh
        exact left_ne_zero_of_mul hh
    rw [pow_succ', pow_succ, ← ih]
    exact ratio_comp (.inr hf)

/-- Index ratio of the p-th power map. -/
def powQ (p : ℕ) (A : Type*) [CommGroup A] : ℝ :=
  ratio (powMonoidHom p : A →* A)

theorem powQ_nonneg (p : ℕ) (A : Type*) [CommGroup A] :
    0 ≤ powQ p A := ratio_nonneg _

theorem powQ_finite (p : ℕ) (A : Type*) [CommGroup A] [Finite A] :
    powQ p A = 1 := ratio_finite _

theorem powQ_isogeny (p : ℕ) (f : A →* B) (hf : ratio f ≠ 0) :
    powQ p A = powQ p B := by
  have h : f.comp (powMonoidHom p) = (powMonoidHom p).comp f :=
    MonoidHom.ext (fun x => map_pow f x p)
  unfold powQ
  apply mul_right_cancel₀ hf
  rw [← ratio_comp (.inr hf), h, ratio_comp (.inl hf), mul_comm]

theorem powQ_subgroup (p : ℕ) {H : Subgroup A} (h : H.index ≠ 0) :
    powQ p H = powQ p A :=
  powQ_isogeny p H.subtype <| by
    rw [ratio_injective H.subtype_injective, H.range_subtype]
    exact Nat.cast_ne_zero.mpr h

theorem powQ_iso (p : ℕ) (e : A ≃* B) :
    powQ p A = powQ p B :=
  powQ_isogeny p e.toMonoidHom <| by rw [ratio_bijective e.bijective]; exact one_ne_zero

section Sub

variable (i : A →* B) (hi : Injective i)
  (x : A →* A) (f : B →* B) (hu : f.comp i = i.comp x)
include hi hu

theorem index_of_sub :
    x.range.index = (map f i.range).relIndex i.range := by
  rw [← MonoidHom.range_comp, hu, MonoidHom.range_comp, ← index_comap,
    comap_map_eq_self_of_injective hi]

theorem card_ker_of_sub :
    Nat.card x.ker = Nat.card ↥(i.range ⊓ f.ker) := by
  have h := card_ker_comp i f
  rw [hu, card_ker_comp, (MonoidHom.ker_eq_bot_iff i).mpr hi] at h
  simpa using h

theorem ratio_of_sub :
    ratio x = (map f i.range).relIndex i.range / (Nat.card ↥(i.range ⊓ f.ker) : ℝ) := by
  rw [ratio, index_of_sub i hi x f hu, card_ker_of_sub i hi x f hu]

end Sub

section Quot

variable (j : B →* C) (hj : Surjective j)
  (f : B →* B) (y : C →* C) (hv : j.comp f = y.comp j)
include hj hv

theorem index_of_quot :
    y.range.index = (f.range ⊔ j.ker).index := by
  have h := index_map f.range j
  rw [← MonoidHom.range_comp, hv, MonoidHom.range_comp, j.range_eq_top.mpr hj,
    ← MonoidHom.range_eq_map] at h
  simpa using h

theorem card_ker_of_quot :
    Nat.card y.ker = j.ker.relIndex (comap f j.ker) := by
  have e : comap f j.ker = comap j y.ker :=
    show (j.comp f).ker = (y.comp j).ker by rw [hv]
  rw [e, relIndex_ker, map_comap_eq, j.range_eq_top.mpr hj, top_inf_eq]

end Quot

/-- Multiplicativity in a filtration, for a short exact sequence
`A → B → C` with compatible endomorphisms `x, f, y`. -/
theorem ratio_exact
    (i : A →* B) (j : B →* C) (hi : Injective i) (hj : Surjective j)
    (he : i.range = j.ker)
    (x : A →* A) (f : B →* B) (y : C →* C)
    (hu : f.comp i = i.comp x)
    (hv : j.comp f = y.comp j)
    (h : ratio x ≠ 0 ∨ ratio y ≠ 0) :
    ratio f = ratio x * ratio y := by
  have hf : map f j.ker ≤ j.ker := by
    rw [← he, ← MonoidHom.range_comp, hu, MonoidHom.range_comp]
    exact map_le_range ..
  -- Split both troublesome terms off by the same connecting index
  let t := (map f j.ker).relIndex (f.range ⊓ j.ker)
  have hx : x.range.index = t * f.range.relIndex j.ker := by
    rw [index_of_sub i hi x f hu, he]
    have h' := relIndex_mul_relIndex _ (f.range ⊓ j.ker) _
      (le_inf (map_le_range ..) hf) inf_le_right
    rw [inf_relIndex_right] at h'
    exact h'.symm
  have hy : Nat.card y.ker = j.ker.relIndex f.ker * t := by
    have ht : t = (j.ker ⊔ f.ker).relIndex (comap f j.ker) := by
      unfold t
      rw [← map_comap_eq, ← relIndex_comap, comap_map_eq]
    rw [card_ker_of_quot j hj f y hv, ht, ← relIndex_sup_left f.ker,
      relIndex_mul_relIndex _ _ _ le_sup_left
        (sup_le (map_le_iff_le_comap.mp hf) (ker_le_comap ..))]
  have ht : (t : ℝ) ≠ 0 := by
    rw [ratio_ne_zero, ratio_ne_zero, hx, hy] at h
    exact Nat.cast_ne_zero.mpr (h.elim
      (fun h => left_ne_zero_of_mul h.1)
      (fun h => right_ne_zero_of_mul h.2))
  unfold ratio
  rw [hx, hy, index_of_quot j hj f y hv, card_ker_of_sub i hi x f hu, he,
    sup_index f.range j.ker, inf_card j.ker f.ker, ← mul_div_mul_comm]
  simp only [Nat.cast_mul]
  symm
  rw [mul_assoc, ← mul_assoc (Nat.card _ : ℝ), mul_comm _ (t : ℝ),
    mul_div_mul_left _ _ ht]

theorem powQ_exact (p : ℕ) (i : A →* B) (j : B →* C)
    (hi : Injective i) (hj : Surjective j)
    (he : i.range = j.ker)
    (h : powQ p A ≠ 0 ∨ powQ p C ≠ 0) :
    powQ p B = powQ p A * powQ p C :=
  ratio_exact i j hi hj he (powMonoidHom p) (powMonoidHom p) (powMonoidHom p)
    (MonoidHom.ext fun a => (map_pow i a p).symm)
    (MonoidHom.ext fun b => map_pow j b p)
    h

variable (A B) in
theorem powQ_prod (p : ℕ) :
    powQ p (A × B) = powQ p A * powQ p B := by
  let f : A →* A := powMonoidHom p
  let g : B →* B := powMonoidHom p
  change ratio (f.prodMap g) = ratio f * ratio g
  rw [ratio, MonoidHom.range_prodMap, MonoidHom.ker_prodMap, index_prod,
    Nat.card_congr (prodEquiv f.ker g.ker).toEquiv, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_comm]
  rfl

theorem powQ_pi (p : ℕ) {ι : Type*} [Fintype ι] (D : ι → Type*) [∀ i, CommGroup (D i)] :
    powQ p (∀ i, D i) = ∏ i, powQ p (D i) := by
  revert D
  refine Fintype.induction_empty_option (P := fun α _ =>
    ∀ (D : α → Type _) [∀ i, CommGroup (D i)], powQ p (∀ i, D i) = ∏ i, powQ p (D i))
    ?_ ?_ ?_ ι
  · intro α β _ e ih D _
    let := Fintype.ofEquiv β e.symm
    let r : (∀ i, D i) ≃* (∀ i, D (e i)) :=
      ⟨(Equiv.piCongrLeft D e).symm, fun _ _ => rfl⟩
    rw [powQ_iso p r, ih]
    exact e.prod_comp (fun i => powQ p (D i))
  · intro D _; rw [powQ_finite]; simp
  · intro α _ ih D _
    let r : (∀ i, D i) ≃* D none × (∀ i, D (some i)) :=
      ⟨Equiv.piOptionEquivProd, fun _ _ => rfl⟩
    rw [powQ_iso p r, powQ_prod, ih, Fintype.prod_option]

theorem powQ_int {p : ℕ} (hp : p ≠ 0) : powQ p (Multiplicative ℤ) = p := by
  unfold powQ
  rw [ratio_injective]
  · congr 1
    change (nsmulAddMonoidHom (α := ℤ) p).range.index = p
    have h : (nsmulAddMonoidHom (α := ℤ) p).range = AddSubgroup.zmultiples (p : ℤ) := by
      ext x
      change (∃ y : ℤ, p • y = x) ↔ ∃ y : ℤ, y • (p : ℤ) = x
      simp [mul_comm]
    rw [h, Int.index_zmultiples, Int.natAbs_natCast]
  · change Injective (p • · : ℤ → ℤ)
    exact nsmul_right_injective hp

end OAI.GroupTheory.Langlands.Fredholm
