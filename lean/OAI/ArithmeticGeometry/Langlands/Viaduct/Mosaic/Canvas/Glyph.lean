module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Measure
public import Mathlib.MeasureTheory.Function.L2Space

/-!
Hilbert space of the array. Vector representation of words and events.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory OAI.NumberTheory.Langlands.Grid
open scoped RealInnerProductSpace

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic

namespace Canvas
variable (c : Canvas)

abbrev H : Type := Lp ℝ 2 c.μ

open Classical in
def atom (A : Set Pattern) : c.H :=
  if h : MeasurableSet A then indicatorConstLp 2 h (measure_ne_top _ _) 1 else 0

variable {A B : Set Pattern}

lemma atom_ae (h : MeasurableSet A) :
    c.atom A =ᵐ[c.μ] A.indicator (fun _ => 1) := by
  rw [atom, dite_eq_left h]
  exact indicatorConstLp_coeFn

lemma inner_atom (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ⟪c.atom A, c.atom B⟫ = c.μ.real (A ∩ B) := by
  rw [atom, atom, dite_eq_left ha, dite_eq_left hb]
  exact L2.real_inner_indicatorConstLp_one_indicatorConstLp_one ha hb

lemma inner_atom_univ (ha : MeasurableSet A) :
    ⟪c.atom Set.univ, c.atom A⟫ = c.μ.real A := by simp [c.inner_atom .univ ha]

@[simp] lemma atom_empty : c.atom ∅ = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ), c.inner_atom .empty .empty]
  simp

lemma atom_compl (ha : MeasurableSet A) :
    c.atom Aᶜ = c.atom Set.univ - c.atom A := by
  apply Lp.ext
  refine (c.atom_ae ha.compl).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm)
  rw [Set.indicator_compl]
  simpa using (c.atom_ae .univ).symm.sub (c.atom_ae ha).symm

lemma atom_add (ha : MeasurableSet A) (hb : MeasurableSet B) :
    c.atom (A ∪ B) + c.atom (A ∩ B) = c.atom A + c.atom B := by
  apply Lp.ext
  refine (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  refine ((c.atom_ae (ha.union hb)).add (c.atom_ae (ha.inter hb))).trans ?_
  rw [Set.indicator_union_add_inter]
  exact ((c.atom_ae ha).add (c.atom_ae hb)).symm

lemma atom_disagreement (ha : MeasurableSet A) (hb : MeasurableSet B) :
    c.μ.real (symmDiff A B) =
    ⟪c.atom A, c.atom Set.univ - c.atom B⟫ + ⟪c.atom B, c.atom Set.univ - c.atom A⟫ := by
  rw [← c.atom_compl hb, ← c.atom_compl ha,
    c.inner_atom ha hb.compl, c.inner_atom hb ha.compl, Set.symmDiff_def]
  exact measureReal_union (Set.disjoint_left.mpr fun _ h g => h.2 g.1) (hb.diff ha)

def vec (u : Word) : c.H := c.atom (u.eval light)

lemma vec_modular (u v : Word) :
    c.vec (.sup u v) + c.vec (.inf u v) = c.vec u + c.vec v :=
  c.atom_add (word_meas u) (word_meas v)

@[simp] lemma vec_bot : c.vec .bot = 0 := c.atom_empty

lemma inner_vec (u v : Word) :
    ⟪c.vec u, c.vec v⟫ = c.r (.inf u v) :=
  (c.inner_atom (word_meas u) (word_meas v)).trans (c.word (.inf u v))

lemma inner_top (u : Word) : ⟪c.vec .top, c.vec u⟫ = c.r u :=
  (c.inner_atom_univ (word_meas u)).trans (c.word u)

lemma inner_self (u : Word) : ⟪c.vec u, c.vec u⟫ = c.r u := by
  rw [vec, c.inner_atom (word_meas u) (word_meas u), Set.inter_self, c.word]

lemma top : c.r .top = 1 := by simp [← c.word]

def target (e : Edge) (b : Bool) : c.H := c.atom (blink e b)

lemma true_eq (e : Edge) : c.target e true = c.vec (.var e) := rfl

lemma false_eq (e : Edge) : c.target e false = c.vec .top - c.vec (.var e) := by
  rw [target, blink_false]
  exact c.atom_compl (word_meas (.var e))

variable (i j : ℕ ↪ ℕ)

def shift : c.H →ₗᵢ[ℝ] c.H :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (c.mp i j i.injective j.injective)

lemma shift_atom (ha : MeasurableSet A) :
    c.shift i j (c.atom A) = c.atom (read i j ⁻¹' A) := by
  apply Lp.ext
  have m := c.mp i j i.injective j.injective
  refine (Lp.coeFn_compMeasurePreserving (c.atom A) m).trans ?_
  refine ((c.atom_ae ha).comp_tendsto m.quasiMeasurePreserving.tendsto_ae).trans ?_
  refine Filter.EventuallyEq.trans ?_ (c.atom_ae (m.measurable ha)).symm
  exact Filter.Eventually.of_forall (fun x => rfl)

lemma shift_vec (u : Word) :
    c.shift i j (c.vec u) = c.vec (u.paint (Prod.map i j)) := by
  rw [vec, c.shift_atom _ _ (word_meas u), preimage_word]; rfl

lemma shift_target (e : Edge) (b : Bool) :
    c.shift i j (c.target e b) = c.target (Prod.map i j e) b :=
  c.shift_atom i j (blink_clopen e b).1.measurableSet

def plane (s : Set Word) : Submodule ℝ c.H := (Submodule.span ℝ (c.vec '' s)).topologicalClosure

lemma plane_closed (s : Set Word) : IsClosed (c.plane s : Set c.H) :=
  Submodule.isClosed_topologicalClosure _

lemma vec_mem {s : Set Word} {u : Word} (hu : u ∈ s) : c.vec u ∈ c.plane s :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, rfl⟩)

lemma plane_ind {s : Set Word} {x : c.H} (hx : x ∈ c.plane s) (P : c.H → Prop)
    (vec : ∀ u ∈ s, P (c.vec u))
    (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (a : ℝ) x, P x → P (a • x))
    (closed : IsClosed {x | P x}) : P x := by
  change x ∈ ((c.plane s) : Set c.H) at hx
  rw [plane, Submodule.topologicalClosure_coe] at hx
  refine closed.closure_subset_iff.mpr ?_ hx
  intro y hy
  exact Submodule.span_induction (p := fun x _ => P x)
    (by rintro _ ⟨u, hu, rfl⟩; exact vec u hu)
    zero (fun x y _ _ => add x y) (fun a x _ => smul a x) hy

def free (e : Edge) : Set Word := {u | e ∉ u.inks}

abbrev avoid (e : Edge) := c.plane (free e)

end Canvas

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic
