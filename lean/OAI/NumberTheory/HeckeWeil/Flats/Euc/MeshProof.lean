module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Mesh
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Polish

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Box

open Finset
open scoped BigOperators

variable {n b : ℕ}

/-- Numbering. -/
lemma transport {r m : ℕ} (cover : n ≤ r * m)
    (center : ∀ p : Price ℚ (Word n b),
      (∀ x (a : Ports n b m), p.d x (x + a.val) ≤ 1) → ∃ y, (𝔼 x, p.d y x) ≤ 3) :
    Nonempty (Mesh (2 ^ (b * n)) (Fintype.card (Ports n b m))) := by
  let e := Fintype.equivFinOfCardEq (card (n := n) (b := b))
  let g := Fintype.equivFin (Ports n b m)
  exact ⟨{
    step := fun i x => e (e.symm x + (g.symm i).val)
    back := by intro i x; simp [add_assoc, bit]
    walk := by
      intro x P hx step y
      simpa using walk r m cover (P := fun _ z => P (e z)) (x := e.symm x)
        (by simpa) (fun i z hz a => by simpa using step (g a) (e z) hz) (e.symm y)
    center := by
      intro p h
      obtain ⟨x, t⟩ := center (p.pull e) (fun x a => by simpa using h (g a) (e x))
      exact ⟨e x, le_of_eq_of_le
        (Fintype.expect_equiv e _ _ (fun y => Price.d_pull ..)).symm t⟩
  }⟩

instance [Laws] : MeshAPI where
  mesh k k0 fail r r0 start := by
    let l := 2 * r
    have l0 : 0 < l := by unfold l; positivity
    obtain ⟨q, q0, h⟩ := small_mean k0 (A := (l : ℝ) ^ 2) (by positivity) fail
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp h
    let m := q * (s + start)
    let n := l * m
    have large : s + start ≤ n :=
      (Nat.le_mul_of_pos_left _ q0).trans (Nat.le_mul_of_pos_left _ l0)
    specialize hs n (by omega) (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    refine ⟨l * n, (by omega : start ≤ n).trans (Nat.le_mul_of_pos_left _ l0),
      Fintype.card (Ports n l m), ?_, transport (r := l) le_rfl ?_⟩
    · apply (Nat.pow_le_pow_left (degree m) r).trans
      rw [← pow_mul, show (n + l * m) * r = l * n by unfold n l; ring]
    · intro p h
      obtain ⟨z, smooth, near⟩ := polish p (prepay p l m l0 le_rfl h)
      obtain ⟨x, avg⟩ := hs l z smooth
      refine ⟨x, (expect_le_expect (fun y _ => near x y)).trans ?_⟩
      rw [expect_add_distrib, Fintype.expect_const]
      linarith

end Box
end OAI.NumberTheory.HeckeWeil.Flats.Euc
