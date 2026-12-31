module

public import OAI.Geometry.Langlands.EF.Template.Cover
public import OAI.NumberTheory.Langlands.Tensor.Power

/-!
Reindexing tensor powers of cable tests and direct sums. Infrastructure
for deriving the template principle from modular coverage.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Template

namespace Unroll

open NumberTheory.Langlands.Tensor

abbrev Bits (n : ℕ) := Fin n → Bool

@[simp] theorem card_bits (n : ℕ) : Nat.card (Bits n) = 2 ^ n := by
  simp [Bits]

variable {V E : Type} {N : ℕ} {x : E → ℕ} {row : Fin N → E → ℕ}

theorem card_rows (t : Fin N → ℕ) :
    Nat.card (∀ j, Bits (t j)) = 2 ^ (∑ j, t j) := by
  simp [Finset.prod_pow_eq_pow_sum]

section
variable (φ : ∀ e, Bits (x e) → ∀ j, Bits (row j e))

def unroll (a : Pegs x) (j : Fin N) : Pegs (row j) :=
  fun e b => φ e (a e b) j

theorem eqAt_unroll [Finite E] {p : E → Bool → V} {v : V}
    {a a' : Pegs x} (h : Agree p v a a') (j) :
    (pegsFormat p (row j)).eqAt v (unroll φ a j) (unroll φ a' j) := by
  intro e b
  rw [Format.single_eqAt]
  rintro rfl
  exact congrArg (fun w => φ e w j) (h e b rfl)

theorem wire_unroll (hφ : ∀ e, Function.Injective (φ e)) (a : Pegs x) :
    (∏ᶠ j, (wireId (unroll φ a j) : ℚ)) = wireId a := by
  rw [finprod_eq_prod_of_fintype]
  by_cases h : ∀ e, a e false = a e true
  · simp [wireId, unroll, h]
  · obtain ⟨e, he⟩ := not_forall.mp h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ((hφ e).ne he)
    have hh : ¬∀ i, unroll φ a j i false = unroll φ a j i true := fun t => hj (t e)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [wireId, hh])]
    simp [wireId, h]

end

def unrollEquiv (φ : ∀ e, Bits (x e) ≃ ∀ j, Bits (row j e)) :
    Pegs x ≃ ∀ j, Pegs (row j) where
  toFun := unroll (fun e => φ e)
  invFun z e b := (φ e).symm (fun j => z j e b)
  left_inv a := by funext e b; exact Equiv.symm_apply_apply ..
  right_inv z := by
    funext j e b
    exact congrFun ((φ e).apply_symm_apply (fun j => z j e b)) j

def stretch (m : ℕ) (x : E → ℕ) (e : E) := m * x e

theorem demand [Finite E] (p : E → Bool → V)
    {m : ℕ} {x' : E → ℕ} (h : ∀ e, x' e ≤ m * N * x e) :
    ∃ d : Pegs x' → Fin N → Pegs (stretch m x),
      (∀ a, tpow (fun z => (wireId z : ℚ)) N (d a) = wireId a) ∧
      (∀ v a a', Agree p v a a' →
        ((pegsFormat p (stretch m x)).pow N).eqAt v (d a) (d a')) := by
  have aux (e : E) : Nonempty (Bits (x' e) ↪ (∀ _ : Fin N, Bits (stretch m x e))) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_bits, card_rows]
    apply Nat.pow_le_pow_right (by decide)
    simp only [stretch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← mul_assoc, mul_comm N m]
    exact h e
  let φ e := (aux e).some
  refine ⟨unroll (row := fun _ => stretch m x) (fun e => φ e), ?_, ?_⟩
  · exact wire_unroll _ (fun e => (φ e).injective)
  · exact fun _ _ _ h => eqAt_unroll _ h

variable {I : Type}

def tickets (m N : ℕ) : Fin (m * N) ≃ Fin N × Fin m :=
  Fintype.equivOfCardEq (by simp [mul_comm])

def repeatChoice (m : ℕ) (f : Fin N → I) (j : Fin (m * N)) : I :=
  f (tickets m N j).1

section
variable (m : ℕ) (y : I → E → ℕ)

abbrev Tags := Σ i, Pegs (stretch m (y i))

def width (f : Fin N → I) (e : E) := ∑ j, y (repeatChoice m f j) e

theorem width_rows (f : Fin N → I) (e : E) :
    width m y f e = ∑ j, stretch m (y (f j)) e := by
  refine ((tickets m N).sum_comp (fun p => y (f p.1) e)).trans ?_
  simp [Fintype.sum_prod_type, stretch]

def decomp (f : Fin N → I) (e : E) :
    Bits (width m y f e) ≃ ∀ j, Bits (stretch m (y (f j)) e) :=
  Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_bits, card_rows, width_rows])

def supply :
    (Σ f : Fin N → I, Pegs (width m y f)) ≃ (Fin N → Tags m y) :=
  (Equiv.sigmaCongrRight (fun f => unrollEquiv (row := fun j => stretch m (y (f j)))
    (decomp m y f))).trans {
      toFun := fun z j => ⟨z.1 j, z.2 j⟩
      invFun := fun z => ⟨fun j => (z j).1, fun j => (z j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }

def tagged (z : Tags m y) : ℚ := wireId z.2

theorem supply_pow (f : Fin N → I) (b : Pegs (width m y f)) :
    tpow (tagged m y) N (supply m y ⟨f, b⟩) = wireId b :=
  wire_unroll (fun e => decomp m y f e) (fun e => (decomp m y f e).injective) b

variable [Fintype V] [Nonempty V] [Finite E] (q : E → Bool → V)

def taggedFormat : Format V (Tags m y) :=
  Format.direct Finset.univ Finset.univ_nonempty
    (fun i => pegsFormat q (stretch m (y i)))
    (by simp [Format.On])

theorem sum_cable [Finite I] :
    (∑ᶠ i, cable q (stretch m (y i))) =
      Test.mk (taggedFormat m y q) (tagged m y) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact (Test.mk_direct Finset.univ Finset.univ_nonempty Finset.mem_univ
    (fun i => pegsFormat q (stretch m (y i))) (by simp [Format.On])
    (fun _ b => (wireId b : ℚ))).symm

theorem supply_eqAt (f : Fin N → I) {v} {b b' : Pegs (width m y f)} (h : Agree q v b b') :
    ((taggedFormat m y q).pow N).eqAt v (supply m y ⟨f, b⟩) (supply m y ⟨f, b'⟩) := by
  intro j
  exact (Format.direct_eqAt_same ..).mpr (eqAt_unroll (fun e => decomp m y f e) h j)

end

private theorem sum_wire [Finite E] (F : Pegs x → ℚ) :
    (∑ᶠ a, F a * (wireId a : ℚ)) = ∑ᶠ s, F (paired s) := by
  let := Fintype.ofFinite (Pegs x)
  let := Fintype.ofFinite (Strings x)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  symm
  apply Fintype.sum_of_injective paired
  · intro s t eq
    funext e
    exact congrFun (congrFun eq e) false
  · intro a ha
    have h : ¬∀ e, a e false = a e true := by
      intro h
      apply ha
      refine ⟨fun e => a e false, ?_⟩
      funext e b
      cases b
      · rfl
      · exact h e
    simp [wireId, h]
  · simp [wireId, paired]

theorem supply_sum [Finite E] [Finite I] (m : ℕ) (y : I → E → ℕ)
    (F : (Fin N → Tags m y) → ℚ) :
    (∑ᶠ z, F z * tpow (tagged m y) N z) =
      ∑ᶠ f, ∑ᶠ s, F (supply m y ⟨f, paired s⟩) := by
  let := Fintype.ofFinite (Fin N → I)
  let : ∀ f : Fin N → I, Fintype (Pegs (width m y f)) := fun _ => Fintype.ofFinite _
  rw [← finsum_comp_equiv (supply m y),
    finsum_eq_sum_of_fintype, Fintype.sum_sigma, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [supply_pow]
  rw [← finsum_eq_sum_of_fintype]
  exact sum_wire (fun b => F (supply m y ⟨f, b⟩))

end Unroll
end OAI.Geometry.Langlands.EF.Template
