module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Sharp

/-!
# Baseline

To supply the global all-plus entry when old margins are fixed,
first construct a baseline. In a sharp situation this is already
the correct answer forced by the margins. The local binned
construction will therefore provide just an additive correction,
guaranteed to vanish on any separated pure tuple.

This is an alternative to the MS midpoint-fraction-case switch
in assembly. Use axial gates in each single slot — the output
pixel gives the total mark we shall test at, so we can compare
this slot's input mark to the appropriate fraction thereof.
Inclusion-exclusion gives the baseline: one minus a tensor product
of (keep - drop gated slot). This only uses smaller margins,
the full-size term cancelling out. On a pure tuple separated in
one slot, all terms cancel as if using only this slot's gate,
thanks to sharpness of smaller tables. Gate ties in other slots don't
matter. As everywhere, these gates are internal kernel operations.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Function (update)
open Air Mesh

variable {P Q : Type}

namespace Ground

variable (a : P → ℝ) (F : Tile P)

def recoil : Shuttle P P := fun p D _ w x =>
  ⟨_, .sub (.single (.keep p x)) (.single (.drop (gate D w (a p) x)))⟩

def base : Tile P :=
  F - F.weave (recoil a)

def rem (s t : Finset ℕ) (p : ℕ → P) : Loom :=
  F.part (recoil a) s t p p

def partialBase (s t : Finset ℕ) (p : ℕ → P) : Loom :=
  F.see s p - rem a F s t p

variable {s t : Finset ℕ} {p : ℕ → P}

lemma final (s p) : (base a F).see s p = partialBase a F s s p := by
  rw [partialBase,rem,Tile.finish]
  rfl


lemma rem_empty (s p) : rem a F s ∅ p = F.see s p := Tile.start ..

lemma empty (s p) : partialBase a F s ∅ p = 0 := by
  rw [partialBase,rem_empty,sub_self]

def kick (r : ℝ) (i : ℕ) (g : Loom) : Loom :=
  fun D k w x z => g D k w x (gate D w r (x i)*z)

lemma rem_insert {i} (hi : i ∈ s) (ht : i ∉ t) (p) :
    rem a F s (insert i t) p = rem a F s t p -
      kick (a (p i)) i (rem a F (s.erase i) t p) := by
  funext D k w x z
  rw [rem, Tile.pass _ _ hi ht]
  simp only [recoil,Pi.sub_apply,Combo.call,Function.update_eq_self]
  rfl

lemma insert_base {i} (hi : i ∈ s) (ht : i ∉ t) (p) :
    partialBase a F s (insert i t) p = partialBase a F s t p +
      kick (a (p i)) i (rem a F (s.erase i) t p) := by
  rw [partialBase, rem_insert a F hi ht, sub_sub_eq_add_sub]
  unfold partialBase
  abel

lemma kick_solid {i} (hi : i ∈ s) {g} (hg : Solid (s.erase i) g) (r) :
    Solid s (kick r i g) := by
  intro D k
  constructor
  intro _ _ _ _ C x f z _ hx hz
  rw [← Finset.sum_erase_add _ _ hi,add_assoc]
  exact (hg D k).preserve C (x := x) (fun j hj => hx j (Finset.mem_of_mem_erase hj))
    (C.mul (C.gate (hx i hi) r) hz)


lemma rem_eq (s t p) :
    rem a F s t p = F.see s p - partialBase a F s t p := by
  rw [partialBase, sub_sub_cancel]

lemma partial_solid (sub : t ⊆ s)
    (h : ∀ u, u ⊂ s → Solid u (F.see u p)) :
    Solid s (partialBase a F s t p) := by
  induction t using Finset.induction generalizing s with
  | empty => rw [empty]; exact .zero
  | insert i t hi ih =>
    obtain ⟨hs,sub⟩ := Finset.insert_subset_iff.mp sub
    rw [insert_base _ _ hs hi, rem_eq]
    refine (ih sub h).add (kick_solid hs ((h _ (Finset.erase_ssubset hs)).sub ?_) _)
    exact ih (Finset.subset_erase.mpr ⟨sub,hi⟩)
      (fun u l => h u (l.trans (Finset.erase_ssubset hs)))

lemma solid (h : ∀ u, u ⊂ s → Solid u (F.see u p)) :
    Solid s ((base a F).see s p) := by
  rw [final]
  exact partial_solid a F le_rfl h


variable {c : Pixel} {f : ℕ → ℝ} {x : ℕ → Air c.D} {z : Air c.D}
    {b δ : ℝ} (nn : 0 ≤ δ)
include nn

lemma forced {i} {r} (pos : 0 < a (p i)) (d : Must δ (a ∘ p) f i r)
    (hi : i ∈ s) (sub : t ⊆ s) (ti : i ∉ t)
    (small : ∀ u, u ⊂ s → Solid u (F.see u p) ∧
      ∀ y e, Row c.v u f e x y →
        Taut u plus (F.see u p) (fun j => F.see (u.erase j) p)
          δ (a ∘ p) f c x y)
    (row : Row c.v s f b x z) :
    c.eval (partialBase a F s (insert i t) p) x z =
      if plus i = r then c.eval (F.see (s.erase i) p) x (x i*z) else 0 := by
  induction t using Finset.induction generalizing s b z with
  | empty =>
    rw [insert_base _ _ hi ti, rem_empty, empty, zero_add]
    obtain ⟨full,none⟩ := gate_decide c.D c.w pos c.pos c.stamp_eq (row.left i hi)
    unfold Pixel.eval kick
    cases r with
    | true =>
      have lt : a (p i) < f i := by simpa [sg] using lt_of_le_of_lt nn d
      rw [full lt,ite_eq_left (by rfl)]
    | false =>
      have lt : f i < a (p i) := by simpa [sg] using lt_of_le_of_lt nn d
      rw [none lt,zero_mul, ite_eq_right (by simp [plus])]
      exact ((small _ (Finset.erase_ssubset hi)).1 _ _ |>.z_reg _ _).van
  | insert j t hj ih =>

    obtain ⟨js,sub⟩ := Finset.insert_subset_iff.mp sub
    obtain ⟨ne,ti⟩ := mt Finset.mem_insert.mpr ti |> not_or.mp
    have ji : j ∉ insert i t := by simp [Ne.symm ne,hj]
    rw [Finset.insert_comm,insert_base _ _ js ji,rem_eq]
    refine Eq.trans ?_ (ih hi sub ti small row)
    simp only [Pixel.eval,Pi.add_apply,kick,Pi.sub_apply]
    rw [add_eq_left,sub_eq_zero]
    have i' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨ne,hi⟩
    have y := row.trim js
      (y := gate c.D c.w (a (p j)) (x j)) ((row.left j js).cut _ _)
    refine ((small _ (Finset.erase_ssubset js)).2 _ _ y i' d).trans ?_
    exact (ih i' (Finset.subset_erase.mpr ⟨sub,hj⟩) ti
      (fun u l => small u (l.trans (Finset.erase_ssubset js))) y).symm


lemma taut (pos : ∀ i ∈ s, 0 < a (p i))
    (small : ∀ u, u ⊂ s → Solid u (F.see u p) ∧
      ∀ y e, Row c.v u f e x y →
        Taut u plus (F.see u p) (fun j => F.see (u.erase j) p)
          δ (a ∘ p) f c x y)
    (row : Row c.v s f b x z) :
    Taut s plus ((base a F).see s p) (fun j => F.see (s.erase j) p)
      δ (a ∘ p) f c x z := by
  rw [final]
  intro i hi r d
  have := forced a F nn (pos i hi) d hi (Finset.erase_subset i s)
    (Finset.notMem_erase _ _) small row
  rw [Finset.insert_erase hi] at this
  exact this

end Ground

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
