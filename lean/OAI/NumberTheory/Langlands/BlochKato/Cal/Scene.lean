module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Ground

/-!
# Scenes

Deterministic asymptotic interface to fogs at spots. The constant
confusion radius dapple keeps error bookkeeping simple; it is negligible
even after all the convolutions in play (it only pays after aperture
displacements have already been secured).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter EN Lab

variable {I : Type} {p : Run I} {g : Ground}

abbrev Fogs (g : Ground) (p : Run I) := ∀ i, Fog (g.G (p.k i))

/-- Confusion allowance. -/
def dapple (k : ℕ) := (EE 0.4035 k)⁻¹

lemma dapple_pos (k) : 0 < dapple k := inv_pos.mpr (EE_pos ..)

/-- A faithful reading at a spot. -/
structure Focus (w : Fogs g p) : Prop where
  lon : ∀ᶠ i in p.f, ∀ {A} (x y : State (g.G (p.k i)) A),
    |lon x - lon y| ≤ Real.sqrt ((g.G (p.k i)).rate A) * (w i).gap x y
  sharp {A : ℕ → Lab finiteKit} {x y : ∀ k, State (g.G k) (A k)}
      (hx : g.Lit x) (hy : g.Lit y) :
    ∀ᶠ i in p.f, dist (x (p.k i)) (y (p.k i)) ≤
      (w i).gap (x (p.k i)) (y (p.k i)) + dapple (p.k i)

/-- Joint scene, for two consecutive depths d and w (decreasing).
We only require use of phase-independent states. -/
structure Scene (d w : Fogs g p) : Prop extends Focus w where
  drifts {X Y : ℕ → Type} [∀ k, Finite (X k)] [∀ k, Finite (Y k)]
      [∀ k, Nonempty (X k)] [∀ k, Nonempty (Y k)]
      {x y : ∀ k, Node (g.G k) (X k × Y k)} (hx : g.Lit x) (hy : g.Lit y) :
    ∀ᶠ i in p.f, Drifts (d i) (dapple (p.k i)) (x (p.k i)) (y (p.k i))
  slides {X Y Z : ℕ → Type} [∀ k, Finite (X k)] [∀ k, Finite (Y k)] [∀ k, Finite (Z k)]
      [∀ k, Nonempty (X k)] [∀ k, Nonempty (Y k)] [∀ k, Nonempty (Z k)]
      {x y : ∀ k, Node (g.G k) (X k × Y k × Z k)} {u : ℕ → ℝ}
      (hx : g.Lit x) (hy : g.Lit y)
      (ht : g.Lit (fun k => toast (g.G k) (X k) (Y k) (Z k) (u k))) :
    ∀ᶠ i in p.f, Slides (u (p.k i)) (d i) (w i) (dapple (p.k i)) (x (p.k i)) (y (p.k i))

section
variable {s t : ℝ} {G : Geo finiteKit} {d w : Fog G}
    {A B C : Type} [Finite A] [Finite B] [Finite C] [Nonempty A] [Nonempty B] [Nonempty C]

lemma Drifts.weaken {x y : Node G (A × B)} (h : Drifts d s x y) (a : s ≤ t) :
    Drifts d t x y := fun e f => (h e f).trans (add_le_add le_rfl a)

lemma Slides.weaken {x y : Node G (A × B × C)} {u} (h : Slides u d w s x y) (a : s ≤ t) :
    Slides u d w t x y where
  heat g hg := (h.heat g hg).trans (add_le_add le_rfl a)
  keep := h.keep.weaken a

end

abbrev clear (g : Ground) (p : Run I) : Fogs g p := fun _ => clearFog _

lemma clear_scene : Scene (clear g p) (clear g p) where
  lon := .of_forall fun _ _ x y => (abs_lon_sub_le x y).trans (mul_comm _ _).le
  sharp _ _ := .of_forall fun _ => le_add_of_nonneg_right (dapple_pos _).le
  drifts _ _ := .of_forall fun _ => (keeps_clear _ _).weaken (dapple_pos _).le
  slides _ _ _ := .of_forall fun _ => (slides_clear ..).weaken (dapple_pos _).le


end OAI.NumberTheory.Langlands.BlochKato.Cal
