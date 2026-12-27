module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap

/-!
## Centrality of scalar shifts in a cone
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology CAT

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w : X} {r s t : ℝ}



lemma dist_sq_submod (z x y : X) :
    dist z (x ⊓ y)^2 + dist z (x ⊔ y)^2 ≤ dist z x ^ 2 + dist z y ^ 2 := by
  simpa using dist_sq_sort z z x y

/-- Equality in sorting energy around z forces lattice distributivity through z. -/
lemma distrib_of_modular (hx : Near z x) (hy : Near z y)
    (he : dist z (x ⊓ y)^2 + dist z (x ⊔ y)^2 = dist z x ^ 2 + dist z y ^ 2) :
    z ⊔ (x ⊓ y) = (z ⊔ x) ⊓ (z ⊔ y) ∧
    z ⊓ (x ⊔ y) = (z ⊓ x) ⊔ (z ⊓ y) := by
  have u := dist_sq_submod z (z ⊔ x) (z ⊔ y)
  have l := dist_sq_submod z (z ⊓ x) (z ⊓ y)
  rw [show (z ⊔ x) ⊔ (z ⊔ y) = z ⊔ (x ⊔ y) by simp [sup_assoc, sup_left_comm x z]] at u
  rw [show (z ⊓ x) ⊓ (z ⊓ y) = z ⊓ (x ⊓ y) by simp [inf_assoc, inf_left_comm x z]] at l
  have hu : z ⊔ (x ⊓ y) ≤ (z ⊔ x) ⊓ (z ⊔ y) :=
    le_inf (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right)
  have hl : (z ⊓ x) ⊔ (z ⊓ y) ≤ z ⊓ (x ⊔ y) :=
    sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)
  have dl := dist_sq_add_of_le hl inf_le_left
  rw [dist_comm _ z, dist_comm _ z] at dl
  have e : dist (z ⊔ (x ⊓ y)) ((z ⊔ x) ⊓ (z ⊔ y)) ^ 2 +
      dist ((z ⊓ x) ⊔ (z ⊓ y)) (z ⊓ (x ⊔ y)) ^ 2 ≤ 0 := by
    linarith only [dist_sq_add_of_le le_sup_left hu, dl, u,l,he,hx.pyth,hy.pyth,
      (hx.inf hy).pyth,(hx.sup hy).pyth]
  have k := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (le_antisymm e (by positivity))
  simp at k
  exact ⟨k.1,k.2.symm⟩

variable [CAT0 X] [Zero X] [IsCone X]

/-- Squared norm is modular in cone, on near pairs. Sorting around 0
gives ≤; around x equality by Pythagoras; around 2x gives ≥. -/
lemma Near.norm_sq_modular (h : Near x y) :
    dist 0 (x ⊓ y)^2 + dist 0 (x ⊔ y)^2 = dist 0 x ^ 2 + dist 0 y ^ 2 := by
  refine le_antisymm (dist_sq_submod ..) ?_
  have e (a : X) := pair_scale_left (by norm_num : (0:ℝ) ≤ 2) x a
  unfold pair at e
  have ex := e x
  rw [dist_self] at ex
  linarith only [h.pyth,dist_sq_submod (scale 2 x) x y, ex,e y,e (x ⊓ y),e (x ⊔ y)]

lemma Near.pair_supermod (h : Near x y) (z : X) :
    pair z x + pair z y ≤ pair z (x ⊓ y) + pair z (x ⊔ y) := by
  unfold pair
  linarith only [h.norm_sq_modular, dist_sq_submod z x y]

lemma distrib_scalar (hx : Near 0 x) (hy : Near 0 y) (t : ℝ) :
    shift t 0 ⊔ (x ⊓ y) = (shift t 0 ⊔ x) ⊓ (shift t 0 ⊔ y) ∧
    shift t 0 ⊓ (x ⊔ y) = (shift t 0 ⊓ x) ⊔ (shift t 0 ⊓ y) := by
  refine distrib_of_modular (hx.symm.shift_right t).symm (hy.symm.shift_right t).symm ?_
  simp only [dist_sq_shift]
  linarith only [(hx.symm.trans hy).norm_sq_modular,
    congrArg (fun u => t*u) (vol_modular x y)]

variable [Based X]

lemma IsInd.sort (hx : IsInd x) (hy : IsInd y) : IsInd (x ⊓ y) ∧ IsInd (x ⊔ y) := by
  have au := sup_le hx.le hy.le
  have al := le_inf hx.nonneg hy.nonneg
  have bu := inf_le_left.trans hx.le (a := x ⊓ y)
  have bl : 0 ≤ x ⊔ y := hx.nonneg.trans le_sup_left
  have u := dist_sq_le_vol_unit bl au
  have l := dist_sq_le_vol_unit al bu
  have e := ((bound_ind hx).symm.trans (bound_ind hy)).near.norm_sq_modular
  rw [hx.dist_sq,hy.dist_sq,← vol_modular] at e
  exact ⟨⟨al,bu,by linarith only [u,l,e]⟩,⟨bl,au,by linarith only [u,l,e]⟩⟩

lemma IsInd.inf (hx : IsInd x) (hy : IsInd y) : IsInd (x ⊓ y) := (hx.sort hy).1
lemma IsInd.sup (hx : IsInd x) (hy : IsInd y) : IsInd (x ⊔ y) := (hx.sort hy).2

section
omit [CAT0 X] [IsCone X] [Based X]

lemma pair_rect (hx : x ≤ z) (hy : y ≤ w) :
    pair x w + pair z y ≤ pair x y + pair z w := by
  have h := dist_sq_sort x z w y
  simp [hx,hy] at h
  unfold pair
  linarith only [h]

lemma pair_mono (hx : 0 ≤ x) (hy : y ≤ z) : pair x y ≤ pair x z := by
  simpa using pair_rect hx hy

end

omit [Based X] in
lemma Near.pair_sort_self (h : Near x y) :
    pair x (x ⊓ y) + pair x (x ⊔ y) = pair x x + pair x y := by
  unfold pair
  rw [dist_self]
  linarith only [h.norm_sq_modular,h.pyth]

theorem IsInd.pair_unit (hx : IsInd x) (hp : 0 ≤ y) (hu : y ≤ shift 1 0) :
    pair x y = vol (x ⊓ y) := by
  have hsup : pair x (x ⊔ y) = pair x x :=
    le_antisymm
      ((pair_mono hx.nonneg (sup_le hx.le hu)).trans (by simp [pair_shift_right,hx.dist_sq]))
      (pair_mono hx.nonneg le_sup_left)
  have l := pair_rect hx.le (le_inf hx.nonneg hp)
  have u := pair_rect hx.le (show x ⊓ y ≤ x from inf_le_left)
  simp [pair_shift_left,hx.dist_sq] at l u
  have by' : Bound 0 y := Bound.of_window (a := 0) (by simpa) hu
  linarith only [l,u,hsup,((bound_ind hx).symm.trans by').near.pair_sort_self]

lemma IsInd.dist_sq_eq (hx : IsInd x) (hy : IsInd y) :
    dist x y ^ 2 = vol (x ⊔ y) - vol (x ⊓ y) := by
  have h := hx.pair_unit hy.nonneg hy.le
  unfold pair at h
  linarith only [h,hx.dist_sq,hy.dist_sq,vol_modular x y]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
