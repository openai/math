module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox

/-!
# Box differences

Wrappers for taking an extra difference of maps on boxes.
`b.raise δ` is a box with one fresh axis of length |δ| (clamped to `(0,1]`).
`b.join x y` joins the cubes along this axis. Also given a budget and δ
nonzero of allowed size, `EvValid.box_raise_iff` characterizes gauge bounds
on this new box in terms of bounds for x and the difference y-x.

We also give a simple closure lemma for face coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Ultra

namespace Box

open Set

variable {E F : Sort*}

/-- A fresh axis for `b`. -/
def newAxis (b : Box) : ℕ :=
  b.axes.exists_notMem.choose

theorem newAxis_notMem (b : Box) : b.newAxis ∉ b.axes :=
  b.axes.exists_notMem.choose_spec

def raiseLen (δ : ℝ) : ℝ := if δ = 0 then 1 else min |δ| 1

theorem raiseLen_pos (δ : ℝ) : 0 < raiseLen δ := by
  unfold raiseLen
  split
  · exact one_pos
  · exact lt_min (abs_pos.mpr ‹_›) one_pos

theorem raiseLen_le (δ : ℝ) : raiseLen δ ≤ 1 := by
  unfold raiseLen
  split
  · exact le_rfl
  · exact min_le_right ..

theorem raiseLen_eq {δ : ℝ} (hδ : δ ∈ Ioc 0 1) : raiseLen δ = δ := by
  rw [raiseLen, ite_eq_right hδ.1.ne', abs_of_pos hδ.1, min_eq_left hδ.2]

/-- Add one axis. -/
def raise (b : Box) (δ : ℝ) : Box :=
  b.extend b.newAxis (raiseLen δ) (raiseLen_pos δ) (raiseLen_le δ)

theorem dim_raise (b : Box) (δ : ℝ) : (b.raise δ).dim = b.dim + 1 :=
  dim_extend b.newAxis_notMem

theorem axes_raise (b : Box) (δ : ℝ) :
    (b.raise δ).axes = insert b.newAxis b.axes :=
  rfl

/-- Cube value joining x and y on the two halves of `b.raise δ`. -/
def join (b : Box) (x y : Cu E) : Cu E :=
  cjoin b.newAxis x y

theorem join_fst (b : Box) (x y : Cu E) : b.At (b.join x y = x) :=
  cjoin_zero b.newAxis_notMem x y

theorem join_snd (b : Box) (x y : Cu E) : b.At (cshift {b.newAxis} (b.join x y) = y) :=
  cjoin_one b.newAxis_notMem x y

theorem at_join (b : Box) (δ : ℝ) (x y : Cu E) (P : E → Prop) :
    (b.raise δ).At (P (b.join x y)) ↔ b.At (P x) ∧ b.At (P y) :=
  onCube_cjoin b.newAxis_notMem x y P

theorem map_join (b : Box) (x y : Cu E) (f : E → F) [CIdx] :
    f (b.join x y) = b.join (f x) (f y) := by
  unfold join cjoin
  split <;> rfl

end Box

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Valid.box_raise_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) {b : Box} {x y : Cu E} {δ r : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    p.box (b.raise δ) (b.join x y) r ↔
      p.box b x r ∧ p.box b y r ∧ p.box b (y - x) (r * δ) := by
  unfold Box.raise Box.join
  rw [hp.box_cjoin_iff b.newAxis_notMem, Box.raiseLen_eq hδ]

section

variable {B : Budget} {δ : Hy ℝ}

theorem Box.raiseLen_bound (hδ : Ev (δ ≠ 0)) : Box.raiseLen δ ≲[B] δ := by
  apply Budget.Bound.of_abs_le
  filter_upwards [hδ] with _ hδ
  rw [abs_of_pos (Box.raiseLen_pos δ), Box.raiseLen, ite_eq_right hδ]
  exact min_le_left ..

theorem Box.bound_raiseLen (hδ : δ ≲[B] 1) : δ ≲[B] Box.raiseLen δ := by
  by_cases h : Ev (Box.raiseLen δ = 1)
  · exact hδ.trans (.of_ev_eq (h.mono Eq.symm))
  apply Budget.Bound.of_abs_le
  filter_upwards [ev_not.mpr h] with i hi
  rw [abs_of_pos (Box.raiseLen_pos δ)]
  unfold Box.raiseLen at hi ⊢
  split at hi
  · exact (hi rfl).elim
  · rw [ite_eq_right ‹_›]
    exact (min_eq_left (le_of_not_ge fun h => hi (min_eq_right h))).ge

variable {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
variable {R : Hy ℝ → Hy ℝ → Prop} {p : Family (Gauge E)}
variable {b : Hy Box} {x y : Family (Cu E)} {r : Hy ℝ}
variable [hR : GRel R B]
include hR

theorem GBound.box_raise (hx : GBound R (p.box b) x r) (hp : EvValid p)
    (hd : GBound R (p.box b) (y - x) (r * δ)) (hδ : δ ≲[B] 1) :
    GBound R (p.box (b.raise δ)) (b.join x y) r :=
  (hp.box_cjoin_iff (.of_forall b.newAxis_notMem)).mpr
    ⟨hx, hd.trans (.mul (.refl r) (Box.bound_raiseLen hδ))⟩

theorem GBound.delta_of_box_raise (h : GBound R (p.box (b.raise δ)) (b.join x y) r)
    (hp : EvValid p) (hδ : Ev (δ ≠ 0)) :
    GBound R (p.box b) (y - x) (r * δ) :=
  ((hp.box_cjoin_iff (.of_forall b.newAxis_notMem)).mp h).2.trans
    (.mul (.refl r) (Box.raiseLen_bound hδ))

theorem GBound.delta_of_box_raise_map {F : Hy (Type*)} (g : Family (F → E))
    {x y : Family (Cu F)} (h : GBound R (p.box (b.raise δ)) (g (b.join x y)) r)
    (hp : EvValid p) (hδ : Ev (δ ≠ 0)) :
    GBound R (p.box b) (g y - g x) (r * δ) :=
  (h.box_congr (.of_forall (fun _ => b.map_join x y g))).delta_of_box_raise hp hδ

theorem EvValid.box_raise_iff (hp : EvValid p) (hδ : δ ≲[B] 1) (hn : Ev (δ ≠ 0)) :
    GBound R (p.box (b.raise δ)) (b.join x y) r ↔
      GBound R (p.box b) x r ∧ GBound R (p.box b) (y - x) (r * δ) :=
  ⟨fun h => ⟨((hp.box_cjoin_iff (.of_forall b.newAxis_notMem)).mp h).1,
    h.delta_of_box_raise hp hn⟩, fun h => h.1.box_raise hp h.2 hδ⟩

end

/-! ## Closure lemma -/

variable {E : Type*} [AddCommGroup E]

theorem cdif_closure (P : E → Prop) (hsub : ∀ u v, P u → P v → P (u - v))
    {s : Finset ℕ} {x : Cu E} (hx : OnCube s (P x)) : P (cdif s x) := by
  induction s using Finset.induction_on generalizing x with
  | empty => rw [cdif_empty]; exact hx.vertex (Finset.empty_subset _)
  | @insert i s hi ih =>
    rw [cdif_insert hi]
    exact hsub _ _ (ih ((hx.shift (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)))
      |>.subset (Finset.subset_insert ..))) (ih (hx.subset (Finset.subset_insert ..)))

theorem Face.In.coeff_closure [Module ℝ E] {b : Box} {f : Face} (hf : f.In b.axes)
    (P : E → Prop) (hsub : ∀ u v, P u → P v → P (u - v))
    (hsmul : ∀ (a : ℝ) u, P u → P (a • u))
    {x : Cu E} (hx : b.At (P x)) : P (b.coeff f.axes (f.pull x)) :=
  hsmul _ _ (cdif_closure P hsub (fun _ _ => hf.pull hx))

end Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
