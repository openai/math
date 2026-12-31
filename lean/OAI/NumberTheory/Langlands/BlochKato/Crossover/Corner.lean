module

public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.NumberTheory.Langlands.IndepPair

/-!
# Rectangular product cell intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Crossover


variable {L M N : Type*}
  [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M]
  [CompleteLattice N] [Ranked N]

structure Corner (P : IndepPair L M N) {f a : L} {g b : M} {l t : N}
    (i : f ≤ a) (j : g ≤ b) (k : l ≤ t) : Prop where
  row : P.rect f b ≤ l
  col : P.rect a g ≤ l
  cap : l ≤ P.left f ⊔ P.right g
  top : P.rect a b ⊔ l = t

namespace Corner

variable {P : IndepPair L M N} {f a : L} {g b : M} {l t : N} {i : f ≤ a} {j : g ≤ b} {k : l ≤ t}
variable (c : Corner P i j k)
include c

theorem turn : Corner P.swap j i k :=
  ⟨by rw [P.swap_rect]; exact c.col, by rw [P.swap_rect]; exact c.row,
   sup_comm (P.left f) (P.right g) ▸ c.cap, by rw [P.swap_rect]; exact c.top⟩

def box (x : RankIcc i) (y : RankIcc j) : RankIcc k :=
  ⟨P.rect x y ⊔ l, le_sup_right, by
    exact (sup_le_sup_right (P.rect_mono x.upper y.upper) l).trans_eq c.top⟩

theorem boundary (x : RankIcc i) (y : RankIcc j) :
    P.rect x y ⊓ l = P.rect f y ⊔ P.rect x g := by
  apply le_antisymm
  · rw [inf_comm]
    refine (inf_le_inf c.cap (le_refl (P.rect x y))).trans ?_
    unfold IndepPair.rect
    rw [← inf_assoc, sup_inf_assoc_of_le _ (OrderHomClass.mono P.left x.lower), sup_comm,
      sup_inf_assoc_of_le _ (inf_le_left.trans (OrderHomClass.mono P.right y.lower)),
      inf_comm (P.right g), sup_comm]
  · apply sup_le
    · exact le_inf (P.rect_mono x.lower le_rfl) ((P.rect_mono le_rfl y.upper).trans c.row)
    · exact le_inf (P.rect_mono le_rfl y.lower) ((P.rect_mono x.upper le_rfl).trans c.col)

theorem rk_box (x y) : rk (c.box x y) = rk x * rk y := by
  have e := rk_sup_add_rk_inf (P.rect x y) l
  have e' := rk_sup_add_rk_inf (P.rect f y) (P.rect x g)
  rw [c.boundary, P.rk_rect] at e
  rw [P.rect_inf_rect, inf_eq_left.mpr x.lower, inf_eq_right.mpr y.lower,
    P.rk_rect, P.rk_rect, P.rk_rect] at e'
  simp only [RankIcc.rk_eq, box]
  linarith

lemma box_mono {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') : c.box x y ≤ c.box x' y' :=
  sup_le_sup_right (P.rect_mono hx hy) l

lemma turn_box (x y) : c.turn.box y x = c.box x y := by
  apply RankIcc.val_injective
  simp only [box, P.swap_rect]

lemma box_sup (x x' y) : c.box (x ⊔ x') y = c.box x y ⊔ c.box x' y := by
  apply RankIcc.val_injective
  simp only [box, RankIcc.val_sup, P.sup_rect]
  rw [sup_assoc, sup_assoc, sup_comm l, sup_assoc, sup_idem]

lemma box_inf (x x' y) : c.box (x ⊓ x') y = c.box x y ⊓ c.box x' y := by
  apply eq_of_le_of_rk_ge (le_inf (c.box_mono inf_le_left le_rfl)
    (c.box_mono inf_le_right le_rfl))
  have e := rk_sup_add_rk_inf (c.box x y) (c.box x' y)
  rw [← c.box_sup, c.rk_box, c.rk_box, c.rk_box] at e
  rw [c.rk_box]
  linarith [congrArg (· * rk y) (rk_sup_add_rk_inf x x')]

def leg : BoundedLatticeHom (RankIcc i) (RankIcc k) where
  toFun x := c.box x ⊤
  map_inf' x y := c.box_inf x y _
  map_sup' x y := c.box_sup x y _
  map_top' := RankIcc.val_injective c.top
  map_bot' := RankIcc.val_injective (sup_eq_right.mpr c.row)

-- In a modular lattice, if l decomposes over A,B by meet,
-- projection along l commutes with their meet.
omit c in
private lemma through (A B : N)
    (d : (A ⊔ B) ⊓ l = A ⊓ l ⊔ B ⊓ l) :
    (A ⊔ l) ⊓ (B ⊔ l) = A ⊓ B ⊔ l := by
  refine (eq_of_le_of_rk_ge (le_inf (sup_le_sup inf_le_left le_rfl)
    (sup_le_sup inf_le_right le_rfl)) ?_).symm
  have e := rk_sup_add_rk_inf (A ⊔ l) (B ⊔ l)
  have t : A ⊔ l ⊔ (B ⊔ l) = A ⊔ B ⊔ l := by
    rw [sup_assoc, sup_assoc A B, sup_comm l, sup_assoc B, sup_idem]
  rw [t] at e
  have f := rk_sup_add_rk_inf (A ⊓ l) (B ⊓ l)
  rw [← d, inf_assoc, inf_comm l, inf_assoc B, inf_idem, ← inf_assoc] at f
  linarith [rk_sup_add_rk_inf (A ⊔ B) l, rk_sup_add_rk_inf (A ⊓ B) l,
    rk_sup_add_rk_inf A l, rk_sup_add_rk_inf B l, rk_sup_add_rk_inf A B]

lemma box_legs (x y) : c.box x ⊤ ⊓ c.box ⊤ y = c.box x y := by
  have d : (P.rect x b ⊔ P.rect a y) ⊓ l = P.rect x b ⊓ l ⊔ P.rect a y ⊓ l := by
    apply le_antisymm _ (sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl))
    have h := c.boundary ⊤ ⊤
    simp only [RankIcc.val_top] at h
    refine (inf_le_inf (sup_le (P.rect_mono x.upper le_rfl)
      (P.rect_mono le_rfl y.upper)) le_rfl).trans ?_
    rw [h]
    exact sup_le_sup (le_inf (P.rect_mono x.lower le_rfl) c.row)
      (le_inf (P.rect_mono le_rfl y.lower) c.col)
  apply RankIcc.val_injective
  simp only [box, RankIcc.val_inf, RankIcc.val_top]
  rw [through _ _ d, P.rect_inf_rect, inf_eq_left.mpr x.upper, inf_eq_right.mpr y.upper]

def cell : IndepPair (RankIcc i) (RankIcc j) (RankIcc k) where
  left := c.leg
  right := c.turn.leg
  rk_inf x y := by
    change rk (c.box x ⊤ ⊓ c.turn.box y ⊤) = _
    rw [c.turn_box, c.box_legs, c.rk_box]

lemma crop_left_le (x) :
    c.cell.left (RankIcc.cut i x) ≤ RankIcc.cut k (P.left x) := by
  change P.rect (x ⊓ a ⊔ f) b ⊔ l ≤ P.left x ⊓ t ⊔ l
  rw [P.sup_rect, sup_assoc, sup_eq_right.mpr c.row]
  apply sup_le_sup _ le_rfl
  exact le_inf (inf_le_left.trans (OrderHomClass.mono P.left inf_le_left))
    ((P.rect_mono inf_le_right le_rfl).trans (le_sup_left.trans_eq c.top))

lemma crop_right_le (y) :
    c.cell.right (RankIcc.cut j y) ≤ RankIcc.cut k (P.right y) :=
  c.turn.crop_left_le y

end Corner

end OAI.NumberTheory.Langlands.BlochKato.Crossover
