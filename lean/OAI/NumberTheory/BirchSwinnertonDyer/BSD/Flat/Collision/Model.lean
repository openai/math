module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Collision.Expand

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

namespace Collision
open Finset Polynomial

inductive Block
| A | B | C' | D
deriving DecidableEq

open Block

abbrev Site (m : ℕ) := Block × Fin m

variable {m : ℕ}

abbrev letter (b : Block) (i : Fin m) : Jet (Site m) := varJet (b,i)
abbrev zlet (b : Block) (i : Fin m) : Poly (Site m) := C (letter b i)

def vec : Block → Fin m → Spin (Site m)
  | A, i => ⟨1 - X * zlet A i, 1 - zlet A i⟩
  | B, i => ⟨X + zlet B i, -(1 + zlet B i)⟩
  | C', i => ⟨zlet C' i, 1⟩
  | D, i => ⟨1, zlet D i⟩

def edgeAt (m : ℕ) (b c : Block) : Poly (Site m) :=
  edge (vec b) (vec c)

def kernel (m : ℕ) (b c : Block) : Jet (Site m) :=
  ∏ i, ∏ j, (1 + letter b i * letter c j)

def localUnit (b : Block) (i : Fin m) : Jet (Site m) :=
  match b with
  | A => (1-letter b i)^2
  | B => (1+letter b i)^2
  | C' => 1-(letter b i)^2
  | D => (letter b i)^2-1

def unitInv (b : Block) (i : Fin m) : Jet (Site m) :=
  MvPowerSeries.invOfUnit (localUnit b i) (if b = D then -1 else 1)

def mask (m : ℕ) (b : Block) : Poly (Site m) :=
  (∏ i, C (unitInv b i)) ^ m

def rest (m : ℕ) : Poly (Site m) :=
  ((edgeAt m A C' * edgeAt m A D) * (edgeAt m B C' * edgeAt m B D)) *
    ((mask m A * mask m B) * (mask m C' * mask m D))

/-- The four-group interaction with invertible local mask. -/
def model (m : ℕ) : Poly (Site m) :=
  edgeAt m B A * edgeAt m C' D * rest m

lemma edgeAt_ba (m : ℕ) :
    edgeAt m B A = (X-1)^(m^2) * C (kernel m B A) := by
  have H (i j : Fin m) : bracket (vec B i) (vec A j) =
      (X-1) * C (1 + letter B i * letter A j) := by
    simp only [bracket, vec, zlet, map_add, map_one, map_mul]
    ring
  simp only [edgeAt, edge, H, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, ← pow_mul, kernel, map_prod]
  rw [sq]

lemma edgeAt_cd (m : ℕ) :
    edgeAt m C' D = C (kernel m C' D) := by
  simp only [edgeAt, edge, kernel, map_prod]
  refine prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => ?_
  simp only [bracket, vec, zlet, map_add, map_one, map_mul, mul_one, add_comm]

lemma localUnit_mul (b : Block) (i : Fin m) : localUnit b i * unitInv b i = 1 := by
  apply MvPowerSeries.mul_invOfUnit
  cases b <;> simp [localUnit, letter, varJet]

private lemma four_local (i j : Fin m) :
    ((bracket (vec A i) (vec C' j)).eval 1 * (bracket (vec A i) (vec D j)).eval 1) *
      ((bracket (vec B i) (vec C' j)).eval 1 * (bracket (vec B i) (vec D j)).eval 1) =
    (localUnit A i * localUnit B i) * (localUnit C' j * localUnit D j) := by
  set a := 1-letter A i
  set b := 1+letter B i
  set c := letter C' j
  set d := letter D j
  simp only [bracket, vec, zlet, eval_add, eval_mul, eval_sub, eval_neg,
    eval_C, eval_X, eval_one, one_mul, mul_one]
  change ((a + a * c) * (a * d + a)) * ((b + -b * c) * (b * d + -b)) =
    (a^2 * b^2) * ((1-c^2) * (d^2-1))
  ring

lemma rest_eval (m : ℕ) : (rest m).eval 1 = 1 := by
  have mi (b : Block) : (mask m b).eval 1 =
      ∏ i : Fin m, ∏ _ : Fin m, unitInv b i := by
    simp [mask, eval_pow, eval_prod, prod_pow]
  have mj (b : Block) : (mask m b).eval 1 =
      ∏ _ : Fin m, ∏ j : Fin m, unitInv b j := by
    rw [prod_comm]
    exact mi b
  simp only [rest, edgeAt, edge, eval_mul, eval_prod,
    mi A, mi B, mj C', mj D, ← prod_mul_distrib]
  refine prod_eq_one fun i _ => prod_eq_one fun j _ => ?_
  rw [four_local, mul_mul_mul_comm, mul_mul_mul_comm (localUnit A i),
    mul_mul_mul_comm (localUnit C' j)]
  simp [localUnit_mul]

lemma collision (m : ℕ) (δ : ℤ) :
    ∃ u v : ℕ → ℤ,
      (∀ j, u j ≠ 0 → (j:ℤ) ≤ (m:ℤ)^2 + δ) ∧
      (∀ j, v j ≠ 0 → 2*(m:ℤ)^2 + δ < j) ∧
      readout u (model m) + readout v (model m) = kernel m B A * kernel m C' D := by
  obtain ⟨u,v,hu,hv,h⟩ := gap_exists (R := Jet (Site m)) ((m:ℤ)^2 + δ) (m^2)
  refine ⟨u,v,hu,fun j hj => ?_, ?_⟩
  · have := hv j hj
    rw [Nat.cast_pow] at this
    omega
  · rw [model, edgeAt_ba, edgeAt_cd, mul_assoc _ _ (C _), mul_assoc, h,
      eval_mul, eval_mul, eval_C, eval_C, rest_eval, mul_one]

lemma mask_bound (g : Grade (Site m)) (b : Block)
    (hz : ∀ i, (b,i) ∈ g.zone) (hw : ∀ i, 0 ≤ g.w (b,i)) :
    Bound g 0 (mask m b) := by
  refine Bound.pow0 (Bound.prod0 fun i _ => Bound.invOfUnit ?_ _) _
  have t : Bound g 0 (C (letter b i)) := (Bound.varJet (hz i)).mono (hw i)
  cases b <;> simp only [localUnit, map_pow, map_sub, map_add, map_one]
  · exact (Bound.one.sub t).pow0 _
  · exact (Bound.one.add t).pow0 _
  · exact Bound.one.sub (t.pow0 _)
  · exact (t.pow0 _).sub Bound.one

def leftLo (m : ℕ) : Grade (Site m) where
  zone := {p | p.1 = B ∨ p.1 = C'}
  w _ := 1
  slope := 1

def leftHi (m : ℕ) : Grade (Site m) where
  zone := {p | p.1 = B ∨ p.1 = D}
  w p := if p.1 = D then 1 else 0
  slope := -1

def rhs (m : ℕ) (b : Block) : Grade (Site m) where
  zone := {p | p.1 = A ∨ p.1 = b}
  w p := if p.1 = A then 1 else 0
  slope := -1

lemma disjoint_lo (m : ℕ) : Disjoint (leftLo m).zone (rhs m D).zone := by
  simp only [leftLo,rhs, Set.disjoint_left, _root_.Set.mem_ofPred_eq]
  rintro ⟨_,_⟩ (h|h) <;> simp_all

lemma disjoint_hi (m : ℕ) : Disjoint (leftHi m).zone (rhs m C').zone := by
  simp only [leftHi,rhs, Set.disjoint_left, _root_.Set.mem_ofPred_eq]
  rintro ⟨_,_⟩ (h|h) <;> simp_all

private lemma neutral_a (i : Fin m) (b : Block) : Neutral (rhs m b) (vec A i) := by
  have t : Bound (rhs m b) 1 (zlet A i) :=
    Bound.varJet (g := rhs m b) (i := (A,i)) (Or.inl rfl)
  exact ⟨Bound.one.sub (Bound.X.mul t), Bound.one.sub (t.mono (by decide))⟩

lemma expansion_low (m : ℕ) :
    Expansion (leftLo m) (rhs m D) ((m:ℤ)^2) (model m) := by
  have hB (i : Fin m) : Charge (leftLo m) 0 (vec B i) := by
    have t : Bound (leftLo m) 1 (zlet B i) :=
      Bound.varJet (g := leftLo m) (i := (B,i)) (Or.inl rfl)
    exact ⟨Bound.X.add t, (Bound.one.add (t.mono (by decide))).neg⟩
  have hC (i : Fin m) : Charge (leftLo m) 0 (vec C' i) :=
    ⟨Bound.varJet (g := leftLo m) (i := (C',i)) (Or.inr rfl), Bound.one⟩
  have hD (i : Fin m) : Neutral (rhs m D) (vec D i) :=
    ⟨Bound.one, Bound.varJet (g := rhs m D) (i := (D,i)) (Or.inr rfl)⟩
  have h := expansion_four
    ((mask_bound (leftLo m) B (fun _ => Or.inl rfl) (by simp [leftLo])).mul0
      (mask_bound _ C' (fun _ => Or.inr rfl) (by simp [leftLo])))
    ((mask_bound (rhs m D) A (fun _ => Or.inl rfl) (by simp [rhs])).mul0
      (mask_bound _ D (fun _ => Or.inr rfl) (by simp [rhs])))
    hB hC (fun i => neutral_a i D) hD
  simp only [mul_zero, add_zero, one_mul, Fintype.card_fin] at h
  unfold model rest edgeAt
  rw [edge_swap (vec A) (vec C')]
  convert h using 1
  ac_rfl

lemma expansion_high (m : ℕ) :
    Expansion (leftHi m) (rhs m C') (-2 * (m:ℤ)^2) (model m) := by
  have hB (i : Fin m) : Charge (leftHi m) (-1) (vec B i).rev := by
    have t : Bound (leftHi m) 0 (zlet B i) :=
      Bound.varJet (g := leftHi m) (i := (B,i)) (Or.inl rfl)
    exact ⟨(Bound.one.add t).neg, Bound.X.add (t.mono (by simp [leftHi]))⟩
  have hD (i : Fin m) : Charge (leftHi m) 0 (vec D i).rev :=
    ⟨Bound.varJet (g := leftHi m) (i := (D,i)) (Or.inr rfl), Bound.one⟩
  have hC (i : Fin m) : Neutral (rhs m C') (vec C' i).rev :=
    ⟨Bound.one, Bound.varJet (g := rhs m C') (i := (C',i)) (Or.inr rfl)⟩
  have h := expansion_four
    ((mask_bound (leftHi m) B (fun _ => Or.inl rfl) (by simp [leftHi])).mul0
      (mask_bound _ D (fun _ => Or.inr rfl) (by simp [leftHi])))
    ((mask_bound (rhs m C') A (fun _ => Or.inl rfl) (by simp [rhs])).mul0
      (mask_bound _ C' (fun _ => Or.inr rfl) (by simp [rhs])))
    hB hD (fun i => (neutral_a i C').rev) hC
  simp only [show (1+3*(-1) : ℤ) = -2 from rfl, edge_rev, Fintype.card_fin] at h
  unfold model rest edgeAt
  rw [edge_swap (vec A) (vec D), edge_swap (vec C') (vec D)]
  convert h using 1
  ac_rfl

end Collision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
