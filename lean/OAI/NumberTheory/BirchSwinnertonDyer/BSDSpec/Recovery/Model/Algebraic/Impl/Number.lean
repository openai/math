module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl.Algebra

/-!
# Number-field certificate

`NumberOK` checks that we have a Galois number field, integral basis,
complete list of automorphisms (`NumberOK.sound`, `number_complete`). Uses
the multiplication-table check for the initial ℚ-algebra and list of
endomorphisms, and implements the test via dual vectors (`Pass`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
open Module FP

abbrev Docket := List Element × ℕ × ℕ × ℕ

def scanOK (n : ℕ) (t : Table) (D K L : ℕ) : Prop :=
  AllIn (boxV n D K) fun x =>
    Imp (EqV n (mulV n t x x) x) (EqV n x [] ∨ EqV n x t.1) ∧
    Imp (AllLt L fun k => testScaled n D (powerV n t x k)) (testLattice n x)

def sizeOK (n : ℕ) (t : Table) (ws : List Element) (K : ℕ) : Prop :=
  AllLt n fun i => AllLt n fun j =>
    n * ∑ k ∈ Finset.range n, |atE (mulV n t (std n i) (ws.getD j [])) k| ≤ K

def dualOK (n : ℕ) (t : Table) (r : Rows) (ws : List Element) (D : ℕ) : Prop :=
  AllLt n fun i => AllLt n fun j => EqV n
    (sumV n fun k => row n r k (mulV n t (std n i) (ws.getD j [])))
    (constV n t (D * atE (std n i) j))

def PassOK (n : ℕ) (t : Table) (r : Rows) (d : Docket) : Prop :=
  let D := d.2.1
  let K := d.2.2.1
  (testLattice n t.1 ∧ (AllLt n fun i => AllLt n fun j =>
    testLattice n (mulV n t (std n i) (std n j)))) ∧
  0 < D ∧ D ≤ K ∧
  (AllLt n fun i => testLattice n (d.1.getD i [])) ∧
  dualOK n t r d.1 D ∧ sizeOK n t d.1 K ∧ scanOK n t D K d.2.2.2

def NumberOK (n : ℕ) (t : Table) (r : Rows) (d : Docket) : Prop :=
  0 < n ∧ AlgebraOK n t ∧ RowsOK n t r ∧ PassOK n t r d

section
variable {α : Type} [Code α]

@[fun_prop] theorem r_scanOK {n D K L : α → ℕ} {t : α → Table}
    (hn : R n) (ht : R t) (hD : R D) (hK : R K) (hL : R L) :
    R (fun s => scanOK (n s) (t s) (D s) (K s) (L s)) := by
  unfold scanOK; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_sizeOK {n K : α → ℕ} {t : α → Table} {ws : α → List Element}
    (hn : R n) (ht : R t) (hws : R ws) (hK : R K) :
    R (fun s => sizeOK (n s) (t s) (ws s) (K s)) := by
  unfold sizeOK; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_dualOK {n D : α → ℕ} {t : α → Table} {r : α → Rows} {ws : α → List Element}
    (hn : R n) (ht : R t) (hr : R r) (hws : R ws) (hD : R D) :
    R (fun s => dualOK (n s) (t s) (r s) (ws s) (D s)) := by
  unfold dualOK; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_PassOK {n : α → ℕ} {t : α → Table} {r : α → Rows} {d : α → Docket}
    (hn : R n) (ht : R t) (hr : R r) (hd : R d) : R (fun s => PassOK (n s) (t s) (r s) (d s)) := by
  unfold PassOK; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_NumberOK {n : α → ℕ} {t : α → Table} {r : α → Rows} {d : α → Docket}
    (hn : R n) (ht : R t) (hr : R r) (hd : R d) :
    R (fun s => NumberOK (n s) (t s) (r s) (d s)) := by
  unfold NumberOK; with_reducible_and_instances fun_prop

end

variable {n : ℕ} {t : Table} {r : Rows}

lemma passOK_iff {B : Type} [CommRing B] [Algebra ℚ B]
    {b : Basis (Fin n) ℚ B} {g : Fin n → B →ₐ[ℚ] B}
    (ht : Fits b t) (hr : RowFit b g r) (d : Docket) :
    PassOK n t r d ↔
      Pass b g (fun i => decode b (d.1.getD i [])) d.2.1 d.2.2.1 d.2.2.2 := by
  rw [pass_iff]
  by_cases hp : 0 < d.2.1
  · unfold RowFit at hr
    simp only [PassOK, dualOK, sizeOK, scanOK, lt_fin (n := n), box_iff b hp,
      testLattice_iff b, testScaled_iff b, eqV_iff b, ← Fin.sum_univ_eq_sum_range,
      atE_decode b, decode_sumV, hr, ht.one, ht.mul, ht.power, ht.const, decode_nil,
      decode_encode, decode_std]
    rfl
  · simp [PassOK, hp]

lemma number_complete (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    ∃ n t r d, NumberOK n t r d ∧
      ∃ (b : Basis (Fin n) ℚ F) (e : Fin n ≃ Gal(F/ℚ)),
        IntegralBasis b ∧ Fits b t ∧ RowFit b (fun i => (e i).toAlgHom) r := by
  obtain ⟨n, b, hb⟩ := exists_maximal F
  have hd : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis b
  have hn : 0 < n := hd ▸ Module.finrank_pos
  obtain ⟨e⟩ : Nonempty (Fin n ≃ Gal(F/ℚ)) := Finite.card_eq.mp (by
    rw [Nat.card_fin, IsGalois.card_aut_eq_finrank, hd])
  obtain ⟨t, ht⟩ := table_exists b
  obtain ⟨r, hr⟩ := rows_exists b (fun i => (e i).toAlgHom)
  obtain ⟨w, D, K, L, pass⟩ := hb.complete e
  refine ⟨n, t, r, (List.ofFn (fun i => encode b (w i)), D, K, L),
    ⟨hn, ht.algebraOK, hr.rowsOK ht ?_, (passOK_iff ht hr _).mpr ?_⟩, b, e, hb, ht, hr⟩
  · exact AlgEquiv.coe_toAlgHom_injective.comp e.injective
  · simpa using pass

variable {d : Docket}

private theorem NumberOK.over_field (ok : NumberOK n t r d) :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : CharZero F, ∃ _ : Algebra ℚ F,
      ∃ b : Basis (Fin n) ℚ F, Fits b t := by
  obtain ⟨B, hB, algebra, b, ht⟩ := ok.2.1.exists_basis
  obtain ⟨g, hr, _⟩ := ok.2.2.1.sound ht
  have : Nontrivial B := ⟨⟨_, _, b.ne_zero ⟨0, ok.1⟩⟩⟩
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap ℚ B).injective
  have pass := (passOK_iff ht hr d).mp ok.2.2.2
  exact ⟨B, pass.field.toField, ‹CharZero B›, algebra, b, ht⟩

theorem NumberOK.sound (ok : NumberOK n t r d) :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : NumberField F, IsGalois ℚ F ∧
      ∃ (b : Basis (Fin n) ℚ F) (e : Fin n ≃ Gal(F/ℚ)),
        IntegralBasis b ∧ Fits b t ∧ RowFit b (fun i => (e i).toAlgHom) r := by
  obtain ⟨F, f, hc, alg, b, ht⟩ := ok.over_field
  obtain rfl : alg = DivisionRing.toRatAlgebra := Subsingleton.elim ..
  have := Module.Finite.of_basis b
  have : NumberField F := {}
  obtain ⟨g, hr, hg⟩ := ok.2.2.1.sound ht
  have pass := (passOK_iff ht hr d).mp ok.2.2.2
  have hd : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis b
  have card : Nat.card (F →ₐ[ℚ] F) = n := by
    apply le_antisymm
    · rw [← hd]
      exact card_algHom_le_finrank ..
    · simpa using Nat.card_le_card_of_injective _ hg
  let e := (Equiv.ofBijective g ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hg, by rw [card, Nat.card_fin]⟩)).trans (algEquivEquivAlgHom ℚ F).symm.toEquiv
  have galois := IsGalois.of_card_aut_eq_finrank ℚ F (by
    rw [← Nat.card_congr e, Nat.card_fin, hd])
  exact ⟨F, f, ‹_›, galois, b, e, pass.maximal, ht, hr⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
