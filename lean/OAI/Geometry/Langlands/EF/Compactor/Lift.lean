module

public import OAI.Geometry.Langlands.EF.Compactor.Pairer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse recursion for pairing

Lift a pairer for a shorter vector to a pairer good on sparse masks.
Each of the two sides compressed into slots separately with peeling,
payload routed through the resulting sparse matching.
Combine with the greedy step.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Compactor

open Finset

variable {n m : ℕ} {α : Type}

section
variable (g : Edge n → Fin m) (b : Edge n → Bool)

/-- Active slots. -/
def slots : Mask m := route g b (fun _ => true) (fun _ => false)

@[tv_rule] lemma tc_slots : TC (24 * n) (slots g) := by
  unfold slots
  tvolume
  simp [Edge]
  omega

variable {g b} {x : Mask n}

lemma Matched.slots_eq (h : Matched g x b) :
    marked (slots g b) = (marked b).image g := by
  ext j
  rw [mem_marked]
  constructor
  · intro hj
    by_contra he
    have hj' : slots g b j = false := by
      apply route_none
      exact fun e be eq => he (mem_image.mpr ⟨e, (mem_marked ..).mpr be, eq⟩)
    rw [hj] at hj'
    contradiction
  · intro hj
    obtain ⟨e, be, rfl⟩ := mem_image.mp hj
    rw [mem_marked] at be
    exact route_single be (fun _ hf eq => h.clash hf be (.inr eq))

lemma Matched.slots_card (h : Matched g x b) :
    (marked (slots g b)).card = (marked x).card := by
  have r : marked x = (marked b).image Prod.fst := by
    ext i
    rw [mem_marked, mem_image]
    constructor
    · intro hi
      obtain ⟨j, hj⟩ := h.full hi
      exact ⟨(i,j), (mem_marked ..).mpr hj, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact h.active ((mem_marked ..).mp he)
  rw [h.slots_eq, r, card_image_iff.mpr, card_image_iff.mpr]
  · exact fun _ he _ hf eq => h.clash ((mem_marked ..).mp he) ((mem_marked ..).mp hf) (.inl eq)
  · exact fun _ he _ hf eq => h.clash ((mem_marked ..).mp he) ((mem_marked ..).mp hf) (.inr eq)

variable (g b) [Bits α]

def compress (p : Fin n → α) : Fin m → α :=
  route g b (fun e => p e.1) (fun _ => bits.symm (fun _ => false))

def restore (p : Fin m → α) : Fin n → α :=
  route Prod.fst b (fun e => p (g e)) (fun _ => bits.symm (fun _ => false))

@[tv_rule] lemma tc_compress :
    TC (24 * n * width α)
      (fun p : (Edge n → Bool) × (Fin n → α) => compress g p.1 p.2) := by
  unfold compress
  tvolume
  simp [Edge, finsum_eq_sum_of_fintype]
  exact le_of_eq (by ring)

@[tv_rule] lemma tc_restore :
    TC (24 * n * width α)
      (fun p : (Edge n → Bool) × (Fin m → α) => restore g p.1 p.2) := by
  unfold restore
  tvolume
  simp [finsum_eq_sum_of_fintype]
  exact le_of_eq (by ring)

variable {g b}

lemma Matched.compress_apply (h : Matched g x b) {e : Edge n} (he : b e = true)
    (p : Fin n → α) : compress g b p (g e) = p e.1 :=
  route_single he (fun _ hf eq => h.clash hf he (.inr eq))

lemma Matched.restore_apply (h : Matched g x b) {e : Edge n} (he : b e = true)
    (p : Fin m → α) : restore g b p e.1 = p (g e) :=
  route_single he (fun _ hf eq => h.clash hf he (.inl eq))

end

namespace Pairer

variable (Q : Pairer m) (g : Edge n → Fin m)

def rounds (n : ℕ) := Nat.clog 2 n + 1

def lift : Pairer n where
  act x y p :=
    let b := peel g (rounds n) x
    let c := peel g (rounds n) y
    let w := Q.act (slots g b) (slots g c) (compress g b p.1, compress g c p.2)
    (restore g b w.1, restore g c w.2)

lemma cost_lift [Bits α] (c : ℕ) (h : Q.Cost α c) :
    (Q.lift g).Cost α (c + 7000 * n * (width α + Nat.clog 2 n + 1)) := by
  unfold Cost at h ⊢
  dsimp -zeta only [lift]
  tvolume [h]
  simp only [Nat.add_zero, rounds]
  nlinarith

lemma peeled (hg : Expands g) (x : Mask n) (hx : D * (marked x).card ≤ n) :
    Matched g x (peel g (rounds n) x) := by
  apply matched_peel g hg x (by omega)
  unfold rounds
  rw [pow_succ]
  have hn : (marked x).card ≤ n := by simpa using card_le_univ (marked x)
  have := Nat.le_pow_clog (by decide : 1 < 2) n
  have : 0 < 2 ^ Nat.clog 2 n := by positivity
  omega

lemma sparse_lift (hg : Expands g) (h : Q.Full) : (Q.lift g).Sparse := by
  intro x y eq hx
  let b := peel g (rounds n) x
  let c := peel g (rounds n) y
  have hb : Matched g x b := peeled _ hg _ hx
  have hc : Matched g y c := peeled _ hg _ (by rw [← eq]; exact hx)
  have h' : Q.Good (slots g b) (slots g c) :=
    h _ _ (by rw [hb.slots_card, hc.slots_card, eq])
  intro i hi
  obtain ⟨j, he⟩ := hb.full ((mem_marked ..).mp hi)
  let e := (i,j)
  obtain ⟨t, ht, hp⟩ := h' (g e) (by
    rw [hb.slots_eq]
    exact mem_image_of_mem _ ((mem_marked ..).mpr he))
  rw [hc.slots_eq] at ht
  obtain ⟨f, hf, rfl⟩ := mem_image.mp ht
  rw [mem_marked] at hf
  refine ⟨f.1, (mem_marked ..).mpr (hc.active hf), fun p => ?_⟩
  obtain ⟨p₁, p₂⟩ := hp (compress g b p.1, compress g c p.2)
  exact ⟨(hb.restore_apply he _).trans (p₁.trans (hc.compress_apply hf _)),
    (hc.restore_apply hf _).trans (p₂.trans (hb.compress_apply he _))⟩

/-- Pairer existence with absolute cost constant. -/
lemma exists_pairer : ∃ C : ℕ, ∀ n, ∃ Q : Pairer n,
    Q.Full ∧ ∀ α [Bits α], Q.Cost α (C * n * (width α + Nat.clog 2 n + 1)) := by
  obtain ⟨d, hd⟩ := reduction
  let c := 7000 + 8*d
  refine ⟨2*c, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hs : ∃ Q : Pairer n, Q.Sparse ∧ ∀ α [Bits α],
          Q.Cost α ((c + 7000) * n * (width α + Nat.clog 2 n + 1)) := by
        by_cases hn : 2 ≤ n
        · obtain ⟨Q, hQ, hcost⟩ := ih (n/2) (by omega)
          obtain ⟨g, hg⟩ := sparse_graph hn
          refine ⟨Q.lift g, sparse_lift _ _ hg hQ, fun α _ => ?_⟩
          refine cost_mono (cost_lift _ _ _ (hcost α)) ?_
          rw [Nat.add_mul c, Nat.add_mul, Nat.mul_comm 2, Nat.mul_assoc c 2]
          have := Nat.clog_mono_right 2 (Nat.div_le_self n 2)
          gcongr
          omega
        exact ⟨empty n, empty_sparse (by unfold D; omega),
          fun _ _ => cost_mono empty_cost (Nat.zero_le _)⟩
      obtain ⟨Q, hQ, hcost⟩ := hs
      obtain ⟨f, hf, hf'⟩ := hd n
      refine ⟨f Q, hf Q hQ, fun α _ => cost_mono (hf' Q α _ (hcost α)) ?_⟩
      calc
        _ ≤ _ + n*d*(8 * (width α + Nat.clog 2 n + 1)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
        _ = _ := by unfold c; ring

end Pairer
end OAI.Geometry.Langlands.EF.Compactor
