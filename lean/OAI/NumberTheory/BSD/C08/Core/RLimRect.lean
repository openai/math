module

public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
public import OAI.NumberTheory.BSD.C04.RLim.Basic

/-!
# Rectangle law through rank limits

Lift lattice homomorphisms (`RLim.liftHom`) under a length criterion.
Lift rectangles (`RLim.rect`) through three simultaneous rank limits;
the scale factor of the product lattice is taken to be the product
of the individual scale factors.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open scoped Filter

namespace OAI.NumberTheory.BSD.RLim

variable {ι : Type*} {U : Ultrafilter ι} {a b c : ι → ℝ}

variable {L : ι → Type*} {L' : Type*} [∀ i, ValLat (L i)]
  [ValLat L'] [Strict L'] (r : RLim U a L L')

section

variable {N : Type*} [ValLat N] [Strict N] {f : (∀ i, L i) → N}

/-- Monotonicity and a length criterion suffice to factor through `r.lim`. -/
theorem map_mono_of_len (hf : Monotone f)
    (hl : ∀ x y, r.lim x = r.lim y → len (f x) = len (f y))
    {x y} (h : r.lim x ≤ r.lim y) : f x ≤ f y := by
  have h' : f (fun i => x i ⊓ y i) = f x :=
    eq_of_len_eq (hf fun _ => inf_le_left)
      (hl _ _ ((r.lim_inf ..).trans (inf_eq_left.mpr h)))
  rw [← h']
  exact hf fun _ => inf_le_right

theorem map_eq_of_len (hf : Monotone f)
    (hl : ∀ x y, r.lim x = r.lim y → len (f x) = len (f y))
    {x y} (h : r.lim x = r.lim y) : f x = f y :=
  le_antisymm (r.map_mono_of_len hf hl h.le) (r.map_mono_of_len hf hl h.ge)

end

variable {M : ι → Type*} {M' : Type*} [∀ i, ValLat (M i)]
  [ValLat M'] [Strict M'] (s : RLim U b M M')

variable {P : ι → Type*} {P' : Type*} [∀ i, ValLat (P i)]
  [ValLat P'] [Strict P'] (t : RLim U c P P')

variable [∀ i, BoundedOrder (L i)] [∀ i, BoundedOrder (P i)]

section

variable (f : ∀ i, BoundedLatticeHom (L i) (P i))
variable (hl : ∀ x y, r.lim x = r.lim y →
  len (t.lim fun i => f i (x i)) = len (t.lim fun i => f i (y i)))

include hl in
theorem liftHom_aux (x) :
    r.lift (fun y => t.lim fun i => f i (y i)) (r.lim x) = t.lim fun i => f i (x i) := by
  refine r.lift_lim _ (fun _ _ => r.map_eq_of_len ?_ hl) _
  intro y z h
  exact t.monotone fun i => OrderHomClass.mono (f i) (h i)

variable [BoundedOrder L'] [BoundedOrder P']

/-- Lift a lattice homomorphism through two compatible rank limits. -/
def liftHom : BoundedLatticeHom L' P' where
  toFun := r.lift (fun x => t.lim fun i => f i (x i))
  map_bot' := by
    rw [← r.lim_bot, r.liftHom_aux t f hl]
    simp only [map_bot, t.lim_bot]
  map_top' := by
    rw [← r.lim_top, r.liftHom_aux t f hl]
    simp only [map_top, t.lim_top]
  map_inf' x y := by
    induction x using r.induction
    induction y using r.induction
    rw [← r.lim_inf]
    simp only [r.liftHom_aux t f hl, map_inf, t.lim_inf]
  map_sup' x y := by
    induction x using r.induction
    induction y using r.induction
    rw [← r.lim_sup]
    simp only [r.liftHom_aux t f hl, map_sup, t.lim_sup]

theorem liftHom_lim (x) :
    r.liftHom t f hl (r.lim x) = t.lim fun i => f i (x i) :=
  r.liftHom_aux t f hl x

end

variable [∀ i, BoundedOrder (M i)]
  (R : ∀ i, Rect (L i) (M i) (P i))
  (hc : ∀ᶠ i in U, c i = a i * b i)

include hc in
theorem len_box_lim (x y) :
    len (t.lim fun i => (R i).box (x i) (y i)) = len (r.lim x) * len (s.lim y) := by
  apply tendsto_nhds_unique (t.tendsto_len _)
  refine ((r.tendsto_len x).mul (s.tendsto_len y)).congr' (hc.mono fun i hi => ?_)
  dsimp only
  rw [hi, Rect.len_box]
  exact mul_mul_mul_comm ..

variable [BoundedOrder L'] [BoundedOrder M'] [BoundedOrder P']

/-- Rectangle law in the limit. -/
def rect : Rect L' M' P' where
  left := r.liftHom t (fun i => (R i).left) (by
    intro x y h
    simp only [← Rect.box_top_right, r.len_box_lim s t R hc, h])
  right := s.liftHom t (fun i => (R i).right) (by
    intro x y h
    simp only [← Rect.box_top_left, r.len_box_lim s t R hc, h])
  len_box x y := by
    induction x using r.induction
    induction y using s.induction
    rw [liftHom_lim, liftHom_lim, ← t.lim_inf]
    simp only [← Rect.box_eq_inf, r.len_box_lim s t R hc]
  len_bot_left := by
    rw [← r.lim_bot]
    apply tendsto_nhds_unique (r.tendsto_len _)
    simp only [fun i => (R i).len_bot_left, mul_zero]
    exact tendsto_const_nhds
  len_bot_right := by
    rw [← s.lim_bot]
    apply tendsto_nhds_unique (s.tendsto_len _)
    simp only [fun i => (R i).len_bot_right, mul_zero]
    exact tendsto_const_nhds

theorem rect_left (x) :
    (r.rect s t R hc).left (r.lim x) = t.lim fun i => (R i).left (x i) := by
  simp only [rect, liftHom_lim]

theorem rect_right (y) :
    (r.rect s t R hc).right (s.lim y) = t.lim fun i => (R i).right (y i) := by
  simp only [rect, liftHom_lim]

theorem rect_box (x y) :
    (r.rect s t R hc).box (r.lim x) (s.lim y) = t.lim fun i => (R i).box (x i) (y i) := by
  simp only [Rect.box_eq_inf, rect_left, rect_right, t.lim_inf]

theorem rect_cross (x y) :
    (r.rect s t R hc).cross (r.lim x) (s.lim y) = t.lim fun i => (R i).cross (x i) (y i) := by
  simp only [Rect.cross_eq_sup, rect_left, rect_right, t.lim_sup]

end OAI.NumberTheory.BSD.RLim
