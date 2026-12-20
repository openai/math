module
public import OAI.NumberTheory.HeckeWeil.EN.Tensor

/-!
# Circuit API

`Trip x g y r`: pay distance ≤ r going through g from x to y.
The combinators below, and notation `≫ₑ` for sequential composition,
make long spectator circuit prices convenient.
Compose to infer a total gate, then prove it's the desired one *once* at the end,
by extensionality + simp. Examples in EN.Shear.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

/-- Sending one state to another via a gate; upper bound on distance error. -/
def Trip (x : G A) (g : Gate A B) (y : G B) (r : ℝ) : Prop :=
  dist y (g.act x) ≤ r

namespace Trip
variable {x : G A} {y : G B} {z : G C} {w : G D} {g : Gate A B} {r s' : ℝ}

lemma zero_iff : Trip x g y 0 ↔ g.act x = y := by simp [Trip, eq_comm]

lemma exact (e : g.act x = y) : Trip x g y 0 := zero_iff.mpr e

lemma mono (t : Trip x g y r) (h : r ≤ s') : Trip x g y s' := le_trans t h

lemma symm (t : Trip x g y r) : Trip y g.symm x r := by
  rw [Trip, ← Gate.dist_act_eq, dist_comm]; exact t

lemma trans {h : Gate B C} (t : Trip x g y r) (u : Trip y h z s') :
    Trip x (g.trans h) z (r + s') := by
  rw [Trip, Gate.act_trans, add_comm]
  refine (dist_triangle _ (h.act y) _).trans (add_le_add u ?_)
  rw [Gate.dist_act]; exact t

lemma ten {h : Gate C D} (t : Trip x g y r) (u : Trip z h w s') :
    Trip (x ⊗ₑ z) (g.prod h) (y ⊗ₑ w) (r + s') := by
  rw [Trip, Gate.act_prod]
  exact (dist_tensor_le ..).trans (add_le_add t u)

lemma left (t : Trip x g y r) (z : G C) :
    Trip (x ⊗ₑ z) (g.prod (.refl _)) (y ⊗ₑ z) r := by simpa [Trip] using t

lemma right (t : Trip x g y r) (z : G C) :
    Trip (z ⊗ₑ x) ((Gate.refl _).prod g) (z ⊗ₑ y) r := by simpa [Trip] using t

lemma id (x : G A) : Trip x (.refl _) x 0 := exact (Gate.act_refl x)

lemma pay (x : G A) (y : G A) : Trip x (.refl _) y (dist x y) := by
  rw [Trip, Gate.act_refl, dist_comm]

lemma act (g : Gate A B) (x : G A) : Trip x g (g.act x) 0 := exact rfl

lemma zero (g : Gate A B) : Trip (0 : G A) g (0 : G B) 0 := exact g.act_zero

lemma anchor (g : Gate A B) (t : ℝ) : Trip (anch G A t) g (anch G B t) 0 :=
  exact (g.act_anchor _)

lemma move (g : Gate A A) (x : G A) : Trip x g x (g.disp x) := le_rfl

lemma shear (x : G A) (f : Value A B) (y : G B) :
    Trip (x ⊗ₑ y) (.shear f) (x ⊗ₑ y) (disp x f y) := le_rfl

lemma assoc : Trip ((x ⊗ₑ y) ⊗ₑ z) (.assoc _ _ _) (x ⊗ₑ y ⊗ₑ z) 0 :=
  exact (Gate.act_assoc ..)

lemma assoc' : Trip (x ⊗ₑ y ⊗ₑ z) (Gate.assoc _ _ _).symm ((x ⊗ₑ y) ⊗ₑ z) 0 :=
  assoc.symm

lemma swap : Trip (x ⊗ₑ y) (.swap _ _) (y ⊗ₑ x) 0 := exact (Gate.act_swap ..)

lemma last : Trip ((x ⊗ₑ y) ⊗ₑ z) (.last _ _ _) ((x ⊗ₑ z) ⊗ₑ y) 0 :=
  exact (Gate.act_last ..)

lemma first : Trip (x ⊗ₑ y ⊗ₑ z) (.first _ _ _) (y ⊗ₑ x ⊗ₑ z) 0 :=
  exact (Gate.act_first ..)

lemma inter :
    Trip ((x ⊗ₑ y) ⊗ₑ z ⊗ₑ w) (.inter _ _ _ _) ((x ⊗ₑ z) ⊗ₑ y ⊗ₑ w) 0 :=
  exact (Gate.act_inter ..)

lemma ctrl (p : ∀ i, A i → (B i ≃ B i)) {u t : ℝ} (h : u ≤ t) :
    Trip (anch G A t ⊗ₑ anch G B u) (.ctrl p) (anch G A t ⊗ₑ anch G B u) 0 :=
  exact (G.control p h)

/-- Change total gate and bound. Can also close displacement inequalities directly. -/
lemma finish {h : Gate A B} (t : Trip x h y r) (cost : r ≤ s') (gate : h = g) :
    Trip x g y s' := gate ▸ t.mono cost

/-- Close a gate identity or emission. -/
lemma close {h : Gate A B} (t : Trip x h y r) (cost : r ≤ 0) (gate : h = g) :
    g.act x = y := zero_iff.mp (t.finish cost gate)

/-- Remove spectator on right; if applied via `apply`, goal is a trip with spectator. -/
lemma strip (z : G C) (t : Trip (x ⊗ₑ z) (g.prod (.refl _)) (y ⊗ₑ z) r) :
    Trip x g y r := by simpa [Trip] using t

lemma strip' (z : G C) (t : Trip (z ⊗ₑ x) ((Gate.refl _).prod g) (z ⊗ₑ y) r) :
    Trip x g y r := by simpa [Trip] using t

lemma stripEq (z : G C) (t : Trip (x ⊗ₑ z) (g.prod (.refl _)) (y ⊗ₑ z) 0) :
    g.act x = y := zero_iff.mp (strip _ t)

end Trip

lemma Emit.trip {x : G A} {y : G B} {f : Value A B} (h : Emit x f y) :
    Trip (x ⊗ₑ y) (.shear f) (x ⊗ₑ y) 0 := Trip.exact h

/-- Sequential composition of trip estimates. -/
scoped infixl:55 " ≫ₑ " => Trip.trans

end OAI.NumberTheory.HeckeWeil.Ent
