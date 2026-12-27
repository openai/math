module
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.ZMod.QuotientGroup

/-! Chasing the indices in the log lattice argument. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Lot

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]

local notation "Sub" => Submodule ℤ_[p] V

abbrev co (H D : Sub) := D.toAddSubgroup.relIndex H.toAddSubgroup

open AddSubgroup

theorem co_mul {A B D : Sub} (h : D ≤ B) (k : B ≤ A) :
    co B D * co A B = co A D := relIndex_mul_relIndex _ _ _ h k

theorem co_sup (A B : Sub) : co (A ⊔ B) B = co A B := by
  unfold co
  rw [Submodule.sup_toAddSubgroup, relIndex_sup_right]

theorem co_mono {A B : Sub} (h : A ≤ B) (D : Sub) :
    co A D ∣ co B D := by
  rw [← co_sup A, ← co_sup B]
  exact dvd_of_mul_right_eq _ (co_mul le_sup_right (sup_le_sup_right h D))

private theorem co_step (A H B : Sub) (hb : B ≤ A) :
    co A B = co (A ⊓ H) (B ⊓ H) * co (A ⊔ H) (H ⊔ B) := by
  have h : co (A ⊓ H) (B ⊓ H) = co (A ⊓ H) B := by
    rw [show B ⊓ H = B ⊓ (A ⊓ H) from by rw [← inf_assoc, inf_of_le_left hb]]
    exact inf_relIndex_right B.toAddSubgroup (A ⊓ H).toAddSubgroup
  rw [h, ← co_sup (A ⊓ H), inf_sup_assoc_of_le H hb, show A ⊔ H = A ⊔ (H ⊔ B) from by
    rw [sup_comm H, ← sup_assoc, sup_of_le_left hb], co_sup, inf_comm]
  have h' : co ((H ⊔ B) ⊓ A) B * co A (H ⊔ B) = co A (B ⊓ (H ⊔ B)) :=
    relIndex_inf_mul_relIndex B.toAddSubgroup (H ⊔ B).toAddSubgroup A.toAddSubgroup
  simpa only [inf_of_le_left (le_sup_right : B ≤ H ⊔ B)] using h'.symm

theorem step (O R B H : Sub) (bo : B ≤ O) (br : B ≤ R)
    (he : O ⊔ H = R ⊔ H)
    (hi : co (O ⊓ H) (B ⊓ H) ∣ p * co (R ⊓ H) (B ⊓ H)) :
    co O B ∣ p * co R B := by
  rw [co_step O H B bo, co_step R H B br, he, ← mul_assoc]
  exact mul_dvd_mul_right hi _

/-- Chase the lattice indices for one level. -/
theorem chase (O L R B : Sub) {u ker : ℕ}
    (hb : B ≤ L) (hr : B ≤ R)
    (vol : p * ker * co L B = u * co O B) (fin : co O B ≠ 0)
    (thick : co O B ∣ p * co R B) (cyc : co R L ∣ u) :
    co L R * ker ∣ u^2 := by
  suffices co L R * ker * co O B ∣ u^2 * co O B from
    (mul_dvd_mul_iff_right fin).mp this
  calc
    _ ∣ co L R * ker * (p * co R B) := mul_dvd_mul_left _ thick
    _ = co R L * (p * ker * co L B) := by
      have h : co R B * co L R = co L B * co R L := by
        rw [← co_sup L, ← co_sup R L,
          co_mul hr le_sup_right, co_mul hb le_sup_right, sup_comm]
      linear_combination p * ker * h
    _ ∣ _ := by rw [vol, pow_two, mul_assoc]; exact mul_dvd_mul_right cyc _

theorem co_card (R L : Sub) :
    co R L = Nat.card (R.map L.mkQ) := by
  have hk : L.mkQ.toAddMonoidHom.ker = L.toAddSubgroup := by
    ext; exact Submodule.Quotient.mk_eq_zero _
  simpa only [hk] using! relIndex_ker R.toAddSubgroup L.mkQ.toAddMonoidHom

theorem dvd_power {a : ℤ_[p]} (ha : a ≠ 0) : ∃ n : ℕ, a ∣ p^n := by
  refine ⟨a.valuation, ?_⟩
  conv_lhs => rw [PadicInt.unitCoeff_spec ha]
  exact (PadicInt.unitCoeff ha).isUnit.dvd_mul_left.mp dvd_rfl

/-- Mod L, R is contained in a line whose generator is killed by u. -/
theorem cyclic (R L : Sub) (x : V) (u : ℕ) (hu : u ≠ 0) (hx : u • x ∈ L)
    (h : R ≤ L ⊔ Submodule.span ℤ_[p] {x}) : co R L ∣ u := by
  let f := L.mkQ
  have kill : u • f x = 0 := by
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero L).mpr hx
  have g : (R.map f).toAddSubgroup ≤ zmultiples (f x) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp (h hy)
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_add, show f z = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hz, zero_add, map_smul]
    obtain ⟨n,hn⟩ := dvd_power (show (u : ℤ_[p]) ≠ 0 by exact_mod_cast hu)
    obtain ⟨b,hb⟩ := hn.trans (Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a))
    rw [sub_eq_iff_eq_add.mp hb]
    rw [add_smul, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, kill, smul_zero, zero_add,
      Nat.cast_smul_eq_nsmul]
    exact nsmul_mem_zmultiples ..
  rw [co_card]
  exact (card_dvd_of_le g).trans (by rw [Nat.card_zmultiples]; exact addOrderOf_dvd_of_nsmul_eq_zero kill)

open Filter

theorem finite_bound {A : Type*} (s : Set A) (t : ℕ → Set A) (b : ℕ) (hb : b ≠ 0)
    (inc : ∀ x ∈ s, ∀ᶠ n in atTop, x ∈ t n)
    (bound : ∀ᶠ n in atTop, Nat.card (t n) ∣ b) : s.Finite := by
  by_contra hi
  have := Set.infinite_coe_iff.mpr hi
  let f : Fin (b+1) ↪ s := (⟨Fin.val,Fin.val_injective⟩ : Fin _ ↪ ℕ).trans (Infinite.natEmbedding s)
  obtain ⟨n,h,h'⟩ := (bound.and (eventually_all.mpr (fun i => inc _ (f i).property))).exists
  have := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero hb h)
  have le := Nat.card_le_card_of_injective (β := t n) (fun i => ⟨_,h' i⟩)
    (fun _ _ e => f.injective (Subtype.ext (congrArg (Subtype.val (p := fun x => x ∈ t n)) e)))
  simpa using le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) h)

private theorem sub_bound (S : Sub) (T : ℕ → Sub) (b : ℕ) (hb : b ≠ 0)
    (inc : ∀ x ∈ S, ∀ᶠ n in atTop, x ∈ T n)
    (h : ∀ᶠ n in atTop, Nat.card (T n) ∣ b) : Nat.card S ≠ 0 :=
  have : Finite S := finite_bound (S : Set V) (fun n => T n) b hb inc h
  Nat.card_pos.ne'

theorem union_bound (H : Sub) (L : ℕ → Sub) (ml : Monotone L) (b : ℕ) (hb : b ≠ 0)
    (h : ∀ᶠ n in atTop, co (L n) H ∣ b) : co (⨆ n, L n) H ≠ 0 := by
  rw [co_card]
  simp only [co_card] at h
  refine sub_bound _ (fun n => (L n).map H.mkQ) b hb ?_ h
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hn⟩ := (Submodule.mem_iSup_of_directed L ml.directed_le).mp hx
  exact (eventually_ge_atTop n).mono fun m hm => ⟨x,ml hm hn,rfl⟩

theorem unit_bound (H L : Sub) (h : IsUnit (co L H : ℤ_[p])) : L ≤ H := by
  intro x hx
  rw [← Submodule.Quotient.mk_eq_zero]
  apply h.smul_eq_zero.mp
  rw [Nat.cast_smul_eq_nsmul, co_card]
  have k := addOrderOf_dvd_natCard (⟨_,⟨x,hx,rfl⟩⟩ : L.map H.mkQ)
  exact congrArg (Subtype.val (α := V ⧸ H)) (addOrderOf_dvd_iff_nsmul_eq_zero.mp k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Lot
