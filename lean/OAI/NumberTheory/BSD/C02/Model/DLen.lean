module
public import OAI.NumberTheory.BSD.C02.Model.Prism
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Rix

/-!
# Directed length (finite level)

Measured by relative index, in valuation units. `DFin U V` asks for
finiteness of U mod V. Write `P.dlen U V` for the length. The combined
predicate `P.DLen U V a` says U mod V is finite of length a.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open RankCircuits.WPrism

variable {R : Type} [CommRing R] {M N : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {U V W : Submodule R M} {U' V' : Submodule R N}

namespace DFin

lemma iff : DFin U V ↔ rix V U ≠ 0 := Iff.rfl

lemma of_le (h : U ≤ V) : DFin U V := by rw [iff, rix_of_le h]; exact one_ne_zero

lemma trans (f : DFin U V) (g : DFin V W) : DFin U W :=
  rix_ne_zero_trans g f

lemma mono {A B : Submodule R M} (f : DFin U V) (a : A ≤ U) (b : V ≤ B) : DFin A B :=
  rix_ne_zero f b a

lemma inf_right : DFin U (U ⊓ V) ↔ DFin U V := by rw [iff, inf_comm, rix_inf, ← iff]

lemma sup_left : DFin (U ⊔ V) V ↔ DFin U V := by rw [iff, sup_comm, rix_sup, ← iff]

lemma inf (f : DFin U V) (g : DFin U W) : DFin U (V ⊓ W) :=
  (inf_right.mpr f).trans <|
    (inf_right.mpr (g.mono inf_le_left le_rfl)).mono le_rfl (inf_le_inf_right _ inf_le_right)

lemma iInf {ι : Type} [Finite ι] {A : ι → Submodule R M} (f : ∀ i, DFin U (A i)) :
    DFin U (⨅ i, A i) := by
  let := Fintype.ofFinite ι
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (of_le le_top) (fun _ h _ => inf h) (fun i _ => f i)

lemma comap_right (φ : M →ₗ[R] N) : DFin U (V'.comap φ) ↔ DFin (U.map φ) V' := by
  rw [iff, rix_comap, ← iff]

lemma comap (f : DFin U' V') (φ : M →ₗ[R] N) : DFin (U'.comap φ) (V'.comap φ) :=
  (comap_right φ).mpr (f.mono (Submodule.map_comap_le ..) le_rfl)

end DFin

namespace RingPrism

variable {p : Nat.Primes} (P : RingPrism p)

lemma dlen_eq (U V : Submodule R M) :
    P.dlen U V = Real.log (rix V U) * P.μ / Real.log P.q := rfl

lemma log_q_pos : 0 < Real.log P.q := Real.log_pos (by exact_mod_cast P.q_gt)

lemma dlen_nonneg (U V : Submodule R M) : 0 ≤ P.dlen U V :=
  div_nonneg (mul_nonneg (Real.log_natCast_nonneg _) P.μ_pos.le) P.log_q_pos.le

lemma dlen_of_le (h : U ≤ V) : P.dlen U V = 0 := by simp [dlen_eq, rix_of_le h]

lemma dlen_mono {A B : Submodule R M} (f : DFin U V) (a : A ≤ U) (b : V ≤ B) :
    P.dlen A B ≤ P.dlen U V := by
  have pos : 0 < rix B A := Nat.pos_of_ne_zero (f.mono a b)
  rw [dlen_eq, dlen_eq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast rix_le f b a))
      P.μ_pos.le) P.log_q_pos.le

lemma dlen_add (f : DFin U W) (a : V ≤ U) (b : W ≤ V) :
    P.dlen U V + P.dlen V W = P.dlen U W := by
  rw [dlen_eq, dlen_eq, dlen_eq, ← rix_mul b a, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr (DFin.iff.mp (f.mono a le_rfl)))
      (Nat.cast_ne_zero.mpr (DFin.iff.mp (f.mono le_rfl b)))]
  ring

lemma dlen_inf_right (U V : Submodule R M) : P.dlen U (U ⊓ V) = P.dlen U V := by
  rw [dlen_eq, inf_comm, rix_inf, ← dlen_eq]

lemma dlen_sup_left (U V : Submodule R M) : P.dlen (U ⊔ V) V = P.dlen U V := by
  rw [dlen_eq, sup_comm, rix_sup, ← dlen_eq]

lemma dlen_eq_inf (f : DFin ⊤ U) (g : DFin ⊤ V) :
    P.dlen U V = P.dlen ⊤ (U ⊓ V) - P.dlen ⊤ U := by
  rw [← P.dlen_add (f.inf g) le_top inf_le_left, dlen_inf_right, add_sub_cancel_left]

lemma dlen_eq_sup (U : Submodule R M) (g : DFin ⊤ V) :
    P.dlen U V = P.dlen ⊤ V - P.dlen ⊤ (U ⊔ V) := by
  rw [← P.dlen_add g le_top (le_sup_right (a := U)), dlen_sup_left, add_sub_cancel_left]

lemma dlen_comap (φ : M →ₗ[R] N) (U : Submodule R M) (V' : Submodule R N) :
    P.dlen U (V'.comap φ) = P.dlen (U.map φ) V' := by
  rw [dlen_eq, rix_comap, ← dlen_eq]

lemma dlen_comap_le (f : DFin U' V') (φ : M →ₗ[R] N) :
    P.dlen (U'.comap φ) (V'.comap φ) ≤ P.dlen U' V' := by
  rw [dlen_comap]
  exact P.dlen_mono f (Submodule.map_comap_le ..) le_rfl

lemma dlen_inf_add (f : DFin U V) (g : DFin U W) :
    P.dlen U (V ⊓ W) = P.dlen U V + P.dlen (U ⊓ V) W := by
  have fg := DFin.inf_right.mpr (f.inf g)
  rw [← inf_assoc] at fg
  have h := (P.dlen_add fg inf_le_left inf_le_left).symm
  rwa [dlen_inf_right _ (U ⊓ V), dlen_inf_right, inf_assoc, dlen_inf_right] at h

lemma dlen_inf_le (f : DFin U V) (g : DFin U W) :
    P.dlen U (V ⊓ W) ≤ P.dlen U V + P.dlen U W := by
  rw [dlen_inf_add _ f g]
  exact add_le_add le_rfl (P.dlen_mono g inf_le_left le_rfl)

lemma dlen_triangle (f : DFin U V) (g : DFin V W) :
    P.dlen U W ≤ P.dlen U V + P.dlen V W := by
  have a := f.trans g
  calc
    _ ≤ P.dlen U (V ⊓ W) := P.dlen_mono (f.inf a) le_rfl inf_le_right
    _ = _ := P.dlen_inf_add f a
    _ ≤ _ := add_le_add le_rfl (P.dlen_mono g inf_le_right le_rfl)

lemma dlen_iInf_le {ι : Type} [Fintype ι] {A : ι → Submodule R M}
    (f : ∀ i, DFin U (A i)) :
    P.dlen U (⨅ i, A i) ≤ ∑ i, P.dlen U (A i) := by
  classical
  rw [← Finset.inf_univ_eq_iInf]
  suffices ∀ s : Finset ι, DFin U (s.inf A) ∧ P.dlen U (s.inf A) ≤ ∑ i ∈ s, P.dlen U (A i)
    from (this .univ).2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.sum_empty]
    exact ⟨.of_le le_top, (P.dlen_of_le le_top).le⟩
  | @insert i s hi ih =>
    rw [Finset.inf_insert, Finset.sum_insert hi]
    exact ⟨(f i).inf ih.1, (P.dlen_inf_le (f i) ih.1).trans (add_le_add le_rfl ih.2)⟩

/-! ## Combined finiteness and length -/

lemma dLen_of_le (h : U ≤ V) : P.DLen U V 0 := ⟨.of_le h, P.dlen_of_le h⟩

lemma dLen_of_q_pow {n : ℕ} (e : rix V U = P.q ^ n) : P.DLen U V (n * P.μ) := by
  refine ⟨DFin.iff.mpr (e.symm ▸ pow_ne_zero _ (one_pos.trans P.q_gt).ne'), ?_⟩
  rw [dlen_eq, e, Nat.cast_pow, Real.log_pow, div_eq_iff P.log_q_pos.ne']
  ring

lemma dLen_of_rix (e : rix V U = rix V' U') (a : ℝ) : P.DLen U V a ↔ P.DLen U' V' a := by
  simp only [DLen, dlen_eq, DFin.iff, e]

lemma dLen_comap (φ : M →ₗ[R] N) (U : Submodule R M) (V' : Submodule R N) (a : ℝ) :
    P.DLen U (V'.comap φ) a ↔ P.DLen (U.map φ) V' a :=
  P.dLen_of_rix (rix_comap ..) a

variable {P} {a b : ℝ}

lemma DLen.add (f : P.DLen U V a) (g : P.DLen V W b) (h : V ≤ U) (h' : W ≤ V) :
    P.DLen U W (a + b) :=
  ⟨f.1.trans g.1, by rw [← P.dlen_add (f.1.trans g.1) h h', f.2, g.2]⟩

lemma DLen.lanes (f : P.DLen U V a) (ι : Type) [Finite ι] :
    P.DLen (lanes ι U) (lanes ι V) (Nat.card ι * a) := by
  refine ⟨?_, ?_⟩
  · rw [DFin.iff, rix_lanes]
    exact pow_ne_zero _ f.1
  · rw [dlen_eq, rix_lanes, Nat.cast_pow, Real.log_pow, ← f.2, dlen_eq]
    ring

lemma DLen.lanes_top (f : P.DLen ⊤ V a) (ι : Type) [Finite ι] :
    P.DLen ⊤ (RankCircuits.WPrism.lanes ι V) (Nat.card ι * a) := by
  have e : RankCircuits.WPrism.lanes ι (⊤ : Submodule R M) = ⊤ :=
    top_unique (fun _ _ _ _ => trivial)
  rw [← e]
  exact f.lanes ι

lemma DLen.comap_top (f : P.DLen ⊤ V' a) (φ : M →ₗ[R] N) (h : Function.Surjective φ) :
    P.DLen ⊤ (V'.comap φ) a := by
  rwa [dLen_comap, Submodule.map_top, LinearMap.range_eq_top.mpr h]

end RingPrism
end OAI.NumberTheory.BSD.C02
