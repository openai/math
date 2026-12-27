module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Covers

/-!
# View packings, and easy boxes

Packing: Fit-width payload packs by wiring in BitVec of corresponding
width and all actual signals recoverable by wiring. Stdlib bit wiring.

A box is a type fitting in a given width of which also the all-ones
kernel is easy at that cost.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

open scoped Classical

variable {Ω α β : Type} [View α] [View β] {n m k : ℕ}

lemma Wired.finVal : Wired (fun x : Fin n ↦ x.1) :=
  Wired.comap Fin.val Fin.val_injective

lemma Wired.bvNat : Wired (fun x : BitVec n ↦ x.toNat) :=
  Wired.comap BitVec.toNat fun _ _ h ↦ BitVec.eq_of_toNat_eq h

lemma Wired.of_finVal {f : α → Fin n} (h : Wired (fun a ↦ (f a).val)) :
    Wired f := Wired.of_comap Fin.val Fin.val_injective h

lemma Wired.of_bvNat {f : α → BitVec n} (h : Wired (fun a ↦ (f a).toNat)) :
    Wired f := Wired.of_comap BitVec.toNat (fun _ _ h ↦ BitVec.eq_of_toNat_eq h) h

lemma Wired.bvFin : Wired (fun x : BitVec n ↦ x.toFin) :=
  Wired.of_finVal Wired.bvNat

lemma Wired.finBv : Wired (fun x : Fin (2^n) ↦ (⟨x⟩ : BitVec n)) :=
  Wired.of_bvNat Wired.finVal

lemma Wired.natBits {f : α → ℕ} (h : ∀ i, Wired (fun a ↦ (f a).testBit i)) :
    Wired f := by
  rintro _ ⟨i,rfl⟩
  exact h i (fun x ↦ x) rfl

lemma Wired.div_pow_two (n : ℕ) : Wired (fun x : ℕ ↦ x / 2^n) := .natBits fun i ↦ by
  simp only [Nat.testBit_div_two_pow]; exact Wired.bit _

lemma Wired.mod_pow_two (n : ℕ) : Wired (fun x : ℕ ↦ x % 2^n) := .natBits fun i ↦ by
  by_cases hi : i < n
  · simpa [Nat.testBit_mod_two_pow, hi] using Wired.bit i
  · simpa [Nat.testBit_mod_two_pow, hi] using Wired.const (α := ℕ) false

private lemma finBits_zero (x : Fin (2^n)) {i} (h : n ≤ i) : x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) h))

noncomputable def finBits (n : ℕ) : Fin (2^n) ≃ (Fin n → Bool) :=
  Equiv.ofBijective (fun x i ↦ x.val.testBit i.val) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y e
      exact Fin.ext (Nat.eq_of_testBit_eq fun i ↦ by
        rcases Nat.lt_or_ge i n with h | h
        · exact congrFun e ⟨i,h⟩
        · rw [finBits_zero _ h, finBits_zero _ h]),
      by simp⟩

lemma finBits_apply (x : Fin (2^n)) (i : Fin n) :
    finBits n x i = x.val.testBit i.val := by rfl

lemma testBit_finBits_symm (x : Fin n → Bool) (i : Fin n) :
    ((finBits n).symm x).val.testBit i.val = x i := by
  rw [← finBits_apply, Equiv.apply_symm_apply]

lemma wired_finBits (n : ℕ) : Wired (finBits n) := by
  exact Wired.pi fun i ↦ (Wired.bit i.val).comp Wired.finVal

lemma wired_finBits_symm (n : ℕ) : Wired ((finBits n).symm) :=
  .of_finVal (.natBits fun i ↦ by
    rcases Nat.lt_or_ge i n with h | h
    · simp_rw [show ∀ x, ((finBits n).symm x).val.testBit i = x ⟨i,h⟩ from
        fun x ↦ testBit_finBits_symm x ⟨i,h⟩]
      exact Wired.id.app _
    · simp_rw [finBits_zero _ h]
      exact Wired.const _)

lemma Fits.packBits {x : Ω → α} (h : Fits n x) :
    ∃ e : α → Fin n → Bool, Wired e ∧
      ∀ s, Obs s → (∃ i, ∀ ω, s (x ω) = e (x ω) i) ∨ (∃ v, ∀ ω, s (x ω) = v) := by
  obtain ⟨e,w,c⟩ := h.encode
  refine ⟨e,w,fun s hs ↦ ?_⟩
  obtain ⟨t,wt,k⟩ := c s hs
  rcases wt id rfl with obs | ⟨v,l⟩
  · change Obs t at obs
    obtain ⟨i,u,hu,rfl⟩ := obs
    obtain rfl : u = id := hu
    exact .inl ⟨i,fun ω ↦ k _ (.actual _ ω)⟩
  · exact .inr ⟨v,fun ω ↦ (k _ (.actual _ ω)).trans (l _)⟩

lemma Fits.packBV {x : Ω → α} (h : Fits n x) :
    ∃ e : α → BitVec n, Wired e ∧
      ∀ s, Obs s → (∃ i : Fin n, ∀ ω, s (x ω) = (e (x ω)).toNat.testBit i.val)
        ∨ (∃ v, ∀ ω, s (x ω) = v) := by
  obtain ⟨b,w,hb⟩ := h.packBits
  refine ⟨_, Wired.finBv.comp ((wired_finBits_symm n).comp w), fun s hs ↦ ?_⟩
  rcases hb s hs with ⟨i,h⟩ | h
  · exact .inl ⟨i, fun ω ↦ (h ω).trans (testBit_finBits_symm _ _).symm⟩
  · exact .inr h

lemma Thin.pack (h : Thin n α) :
    ∃ e : α → BitVec n, Wired e ∧ Function.Injective e := by
  obtain ⟨e,w,he⟩ := Fits.packBV h
  refine ⟨e,w,fun x y h ↦ View.separate (fun s hs ↦ ?_)⟩
  simp only [id_eq] at he
  rcases he s hs with ⟨i,k⟩ | ⟨v,k⟩
  · rw [k,k,h]
  · rw [k,k]

lemma Thin.card [Fintype α] (h : Thin n α) : Fintype.card α ≤ 2^n := by
  obtain ⟨e,_,inj⟩ := h.pack
  simpa using Fintype.card_le_of_injective (fun x ↦ (e x).toFin)
    (fun _ _ h ↦ inj (BitVec.eq_of_toNat_eq (congr_arg Fin.val h)))

structure Box (n : ℕ) (α : Type) [View α] : Prop where
  thin : Thin n α
  easy : Easy n (fun _ : α ↦ 1)

namespace Box

lemma mono (h : Box n α) (l : n ≤ m) : Box m α :=
  ⟨h.thin.mono l,h.easy.mono l⟩

lemma unit : Box 0 Unit :=
  ⟨.unit, by simpa using Easy.point ()⟩

lemma bool : Box 1 Bool :=
  ⟨.bool,.bool⟩

lemma prod (h : Box n α) (k : Box m β) : Box (n+m) (α × β) :=
  ⟨h.thin.prod k.thin, by simpa using h.easy.tensor k.easy⟩

lemma reindex (h : Box n α) (e : α ≃ β) (w : Wired e) : Box n β :=
  ⟨by
    change Fits n (fun b : β ↦ b)
    simpa using Fits.map (h.thin.fits e.symm) w, h.easy.reindex e w⟩

lemma pi {I : Type} [Fintype I] {δ : I → Type} [∀ i, View (δ i)] {b : I → ℕ}
    (h : ∀ i, Box (b i) (δ i)) :
    Box (∑ i, b i) (∀ i, δ i) :=
  ⟨Fits.pi (fun i ↦ (h i).thin.fits _), by simpa using Easy.pi (fun i ↦ (h i).easy)⟩

lemma fun_type (I : Type) [Fintype I] (h : Box n α) :
    Box (Fintype.card I * n) (I → α) := by simpa using pi (fun _ : I ↦ h)

lemma bits (n : ℕ) : Box n (Fin n → Bool) := by simpa using bool.fun_type (Fin n)

lemma fin (n : ℕ) : Box n (Fin (2^n)) :=
  (bits n).reindex _ (wired_finBits_symm n)

lemma bitVec (n : ℕ) : Box n (BitVec n) :=
  (fin n).reindex ⟨fun x ↦ ⟨x⟩, BitVec.toFin, fun _ ↦ rfl, fun _ ↦ rfl⟩ Wired.finBv

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
