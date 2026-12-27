module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Swirl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Crystal

/-!
# Edges, tokens and reflections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open Polar

variable {D t : ℕ}

/-- Nonsingular positions: trivial stabiliser as far as the sign character
is concerned. The open subset we will work on. -/
def Bright [NeZero D] (M : Label D) (x : Fin t → Tor) : Prop :=
  ∀ g : Swirl D t, Swirl.sign g = -1 → g.apply M x ≠ x

theorem Bright.apply [NeZero D] {M : Label D} {x : Fin t → Tor}
    (hx : Bright M x) (h : Swirl D t) : Bright M (h.apply M x) := by
  intro g sg e
  apply hx (h⁻¹ * g * h) (by simp [sg])
  rw [Swirl.apply_mul, Swirl.apply_mul, e, ← Swirl.apply_mul,
    inv_mul_cancel, Swirl.apply_one]

/-- Torus linear combination plus a torsion label. -/
def tracePt [NeZero D] (v : Fin t → ℤ) (P : Tile D)
    (M : Label D) (x : Plane t) : Tor :=
  (∑ i, v i • positions x.2 i) + spot M P

/-- Oriented incidence matrix, with vertex 0 suppressed.
Edge j takes vertex j minus vertex j+1 (indices cyclic). -/
def arc (t : ℕ) : Matrix (Fin (t+1)) (Fin t) ℤ :=
  Matrix.of fun j i => (if j = i.succ then 1 else 0) - (if j = i.castSucc then 1 else 0)

theorem arc_apply (j i) : arc t j i =
    (if j = i.succ then 1 else 0) - (if j = i.castSucc then 1 else 0) := rfl

theorem sum_arc (i) : ∑ j, arc t j i = 0 := by
  simp [arc_apply, Finset.sum_sub_distrib]

/-- Parameters for the edge units. -/
structure Token (D t : ℕ) where
  big : 4 ≤ D
  k : Fin 2
  R : Tile D
  off : Off (axis D k) R

namespace Token

variable (a : Token D t)

abbrev h : Tile D := axis D a.k

def offset (j : Fin (t+1)) : Tile D :=
  if j = 0 then -a.R else 0

theorem sum_offset : ∑ j, a.offset j = -a.R := by simp [offset]

variable [NeZero D] (M : Label D)

/-- Edge coordinate. -/
def wire (x : Fin t → Tor) (j : Fin (t+1)) : Tor :=
  (∑ i, arc t j i • x i) + spot M (a.offset j)

theorem wire_trace (x : Plane t) (j) :
    a.wire M (positions x.2) j = tracePt (arc t j) (a.offset j) M x := rfl

theorem sum_wire (x) : ∑ j, a.wire M x j = -spot M a.R := by
  unfold wire
  rw [Finset.sum_add_distrib, ← map_sum, sum_offset, Finset.sum_comm]
  simp [← Finset.sum_smul, sum_arc]

/-- The total intersection of shifted axes is empty. -/
theorem not_all (x) (n : Fin (t+1) → ZMod D) :
    ¬∀ j, a.wire M x j = spot M (n j • a.h) := by
  intro hy
  have e := a.sum_wire M x
  simp_rw [hy] at e
  rw [←map_sum, ←Finset.sum_smul, ←map_neg] at e
  exact a.off.neg (∑ j, n j) (spot_injective M e.symm)

end Token

private theorem arc_cases (ht : 0 < t) (j : Fin (t+1)) :
    (∃ i, arc t j = Pi.single i (-1)) ∨
    (∃ i, arc t j = Pi.single i 1) ∨
    ∃ i k, i ≠ k ∧ arc t j = Pi.single i 1 - Pi.single k 1 := by
  induction j using Fin.cases with
  | zero =>
    refine .inl ⟨⟨0, ht⟩, ?_⟩
    ext i
    simp only [arc_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
    simp [eq_comm, apply_ite Neg.neg]
  | succ i =>
    right
    by_cases hi : i.val + 1 < t
    · refine .inr ⟨i, ⟨_, hi⟩, by simp [Fin.ext_iff], ?_⟩
      ext k
      simp only [arc_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      simp [eq_comm]
    · refine .inl ⟨i, ?_⟩
      ext k
      simp only [arc_apply, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega

theorem arc_ne_zero (ht : 0 < t) (j : Fin (t+1)) : arc t j ≠ 0 := by
  intro h
  rcases arc_cases ht j with ⟨i,e⟩ | ⟨i,e⟩ | ⟨i,k,hik,e⟩
  · simpa [h] using congrFun e i
  · simpa [h] using congrFun e i
  · simpa [h,hik] using congrFun e i

variable [NeZero D]

private theorem flip_reflect (i : Fin t) (P : Tile D) :
    ∃ g : Swirl D t, g*g=1 ∧ Swirl.sign g = -1 ∧
      ∀ M x, x i = spot M P → g.apply M x = x := by
  refine ⟨⟨.flip i, Pi.single i (P + P)⟩, Swirl.ext ?_ ?_, Signed.sign_flip _, ?_⟩
  · refine Signed.ext (by simp) (funext fun k => ?_)
    by_cases h : k = i <;> simp [h]
  · funext k
    by_cases h : k = i <;> simp [Signed.on_apply, h]
  · intro M x hx
    funext k
    by_cases h : k = i <;> simp [Swirl.at_apply, h, hx]

private theorem swap_reflect {i k : Fin t} (hne : i ≠ k) (P : Tile D) :
    ∃ g : Swirl D t, g*g=1 ∧ Swirl.sign g = -1 ∧
      ∀ M x, x i - x k = spot M P → g.apply M x = x := by
  refine ⟨⟨.swap i k, Pi.single i P - Pi.single k P⟩, Swirl.ext ?_ ?_, Signed.sign_swap hne, ?_⟩
  · ext <;> simp
  · funext j
    by_cases h : j = i
    · simp [Signed.on_apply, h, hne, Ne.symm hne]
    by_cases h' : j = k
    · simp [Signed.on_apply, h', hne, Ne.symm hne]
    simp [Signed.on_apply, Equiv.swap_apply_of_ne_of_ne h h', h, h']
  · intro M x hx
    funext j
    rw [Swirl.at_apply]
    by_cases h : j = i
    · simp [h, hne, ←hx]
    by_cases h' : j = k
    · simp [h', Ne.symm hne, ←hx]
    simp [Equiv.swap_apply_of_ne_of_ne h h', h, h']

/-- Reflection across a translated edge. -/
theorem arc_reflect (ht : 0 < t) (j : Fin (t+1)) (P : Tile D) :
    ∃ g : Swirl D t, g*g=1 ∧ Swirl.sign g = -1 ∧
      ∀ M x, ∑ i, arc t j i • x i = spot M P → g.apply M x = x := by
  rcases arc_cases ht j with ⟨i,e⟩ | ⟨i,e⟩ | ⟨i,k,hik,e⟩
  · obtain ⟨g,hg,sg,hy⟩ := flip_reflect i (-P)
    refine ⟨g,hg,sg, fun M x h => hy M x ?_⟩
    simp [← h, e, Pi.single_apply, ite_smul]
  · obtain ⟨g,hg,sg,hy⟩ := flip_reflect i P
    refine ⟨g,hg,sg, fun M x h => hy M x ?_⟩
    simp [← h, e, Pi.single_apply, ite_smul]
  · obtain ⟨g,hg,sg,hy⟩ := swap_reflect hik P
    refine ⟨g,hg,sg, fun M x h => hy M x ?_⟩
    simp [← h, e, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul]

namespace Token

variable (a : Token D t)

theorem reflect (ht : 0 < t) (j) (P : Tile D) :
    ∃ g : Swirl D t, g*g=1 ∧ Swirl.sign g = -1 ∧
      ∀ M x, a.wire M x j = spot M P → g.apply M x = x := by
  obtain ⟨g,hg,sg,hy⟩ := arc_reflect ht j (P - a.offset j)
  refine ⟨g,hg,sg, fun M x h => hy M x ?_⟩
  rw [map_sub, eq_sub_iff_add_eq]
  exact h

variable {M : Label D} {x : Fin t → Tor}

theorem wire_off (hx : Bright M x) (j) (n : ZMod D) :
    a.wire M x j ≠ spot M (n • a.h) := by
  intro h
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · refine a.not_all M x (fun _ => n) (fun i => ?_)
    rw [show i = j by fin_cases i; fin_cases j; rfl, h]
  · obtain ⟨g,_,sg,hy⟩ := a.reflect ht j (n • a.h)
    exact hx g sg (hy M x h)

theorem wire_ord (hx : Bright M x) (j) :
    ord (spot M a.h) (a.wire M x j) = 0 := by
  apply ord_eq_zero.mpr
  exact ⟨by simpa using a.wire_off hx j 0, by simpa using a.wire_off hx j 1,
    by simpa using a.wire_off hx j (-1)⟩

theorem wire_ord' (hx : Bright M x) (j) :
    ord (spot M a.h) (a.wire M x j - spot M a.h) = 0 := by
  simp only [ord_eq_zero, ne_eq, sub_eq_iff_eq_add, zero_add, neg_add_cancel]
  exact ⟨by simpa using a.wire_off hx j 1,
    by simpa [two_smul] using a.wire_off hx j 2,
    by simpa using a.wire_off hx j 0⟩

end Token

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
