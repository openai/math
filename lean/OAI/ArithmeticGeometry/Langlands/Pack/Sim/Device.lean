module

public import OAI.ArithmeticGeometry.Langlands.Pack.Pad
public import OAI.ArithmeticGeometry.Langlands.Pack.Transfer
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite simulation: interface

For any finite configuration of linearly independent
slots in an auxiliary residual field, watch-scalars on which to realize
phase patterns, friendly scalars needing growth upper bounds and one
lower bound witness: demand an ordinary, finite-digit realization with
costs according to the linear-algebra ranks. This interface goes by
`Simulates`.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim

open Real

/-- Data for a finite simulation, using slots `X`. -/
structure Device (K X : Type) where
  radix : ℕ
  [prime : Fact radix.Prime]
  Copy : Type
  [finite : Fintype Copy]
  [nonempty : Nonempty Copy]
  coef : X × Copy → K
  box : Box K

attribute [instance] Device.prime Device.finite Device.nonempty

variable {K X Y : Type}

namespace Device

variable (d : Device K X)

def g : ℝ := log d.radix

def unit : ℝ := Fintype.card d.Copy * d.g

abbrev Word := (X × d.Copy) → Fin d.radix

variable [NormedField K]

def shift [Fintype X] (w : d.Word) : K := ∑ i, (w i).val * d.coef i

/-- Simulation with tolerance η (nats per entropy unit) and
minimum digit log-size G. -/
structure Valid [Fintype X] (η G : ℝ) : Prop where
  big : G ≤ d.g
  cap : (Fintype.card X : ℝ) * Fintype.card d.Copy ≤ d.g
  coef : ∀ i, ‖d.coef i‖ ≤ exp (-20*d.g)
  shifts : ∀ w, ‖d.shift w‖ ≤ exp (-10*d.g)
  box : d.box.Valid
  mem : ∀ w, d.shift w ∈ d.box.pts
  scale : Fintype.card X * d.unit ≤ d.box.m
  upper : d.box.m ≤ (Fintype.card X + η)*d.unit
  err : d.box.err ≤ η*d.unit

/-- Growth lower bound. -/
def Lower (rate : ℝ) (z : K) : Prop :=
  ∀ cost, Thin d.box cost z → rate * d.unit ≤ cost

/-- Growth upper bound. -/
def Friendly (rate D : ℝ) (z : K) : Prop :=
  ∀ prec ≤ D * d.unit, ∀ cost ≥ rate * d.unit,
    d.box.Small prec cost z d.box.carrier

/-- Phases attainable on the columns (`a y * d.coef (x,j)`).
The row space of attainable digit values can realize all zero-one
partial patterns attainable via linear functionals on the original
vectors `v (y,x)`, and independently for each copy. -/
def Watches (base : PhaseBase K) (C : Type) [Field C]
    {F : Type} [AddCommGroup F] [Module C F] [Fintype Y]
    (a : Y → K) (v : Y × X → F) (budget : ℝ) : Prop :=
  Fintype.card Y < d.radix ∧
  ∃ rows : Submodule (ZMod d.radix) (Y × X → d.Copy → ZMod d.radix),
    (∀ (f : F →ₗ[C] C) (j : d.Copy), ∃ r ∈ rows, ∀ i,
      (f (v i) = 0 → ∀ k, r i k = 0) ∧
      (f (v i) = 1 → r i j = 1 ∧ ∀ k ≠ j, r i k = 0)) ∧
    ∀ r ∈ rows, ∃ θ : K, ‖θ‖ ≤ exp budget ∧
      ∀ y x j, dist (base (θ * (a y * d.coef (x, j))))
        (ZMod.toAddCircle (r (y, x) j)) ≤ exp (-20*d.g)

end Device

/-- Rank price attached to a set of columns. -/
def price (C : Type) [Field C] {F : Type} [AddCommGroup F] [Module C F] (v : X → F) : ℝ :=
  Module.finrank C (Submodule.span C (Set.range v))

/-- Joint slots (for lower or upper test). -/
def plus {F J : Type} [Mul F] (w : X → F) (h : J → X) (z : F) : X ⊕ J → F :=
  Sum.elim w (fun j ↦ z * w (h j))

def effects {F : Type} [Mul F] (w : X → F) (a : Y → F) (i : Y × X) : F :=
  a i.1 * w i.2

/-- Finite simulation principle. Arithmetic in an `F` viewed as a
`C`-space; scalar pairs `R` (e.g. along an embedding). -/
def Simulates [NormedField K] (base : PhaseBase K)
    (C : Type) [Field C] {F : Type} [Field F] [Algebra C F]
    (R : K → F → Prop) : Prop :=
  ∀ (η G D : ℝ), 0 < η →
  ∀ {X J A Y : Type} [Fintype X] [Nonempty X] [Fintype J] [Fintype A] [Fintype Y]
    (w : X → F) (h : J → X) (z : K) (z' : F), R z z' →
    LinearIndependent C (plus w h z') →
  ∀ (a : A → K) (a' : A → F), (∀ i, R (a i) (a' i)) →
  ∀ (y : Y → K) (y' : Y → F), (∀ i, R (y i) (y' i)) →
  ∃ d : Device K X, d.Valid η G ∧
    d.Lower (Fintype.card J - η) z ∧
    (∀ i, d.Friendly (price C (plus w id (a' i)) + η - Fintype.card X) D (a i)) ∧
    d.Watches base C y (effects w y') (2000*(price C (effects w y') + η)*d.unit)

end OAI.ArithmeticGeometry.Langlands.Pack.Sim

/-! Finite frames for rank prices; restriction to subfields. -/

namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim

open Real

section
variable {K X : Type} (d : Device K X)

theorem Device.radix_pos : 0 < d.radix := d.prime.out.pos

theorem Device.g_pos : 0 < d.g := log_pos (by exact_mod_cast d.prime.out.one_lt)

theorem Device.exp_g : exp d.g = d.radix := exp_log (by exact_mod_cast d.radix_pos)

theorem Device.unit_pos : 0 < d.unit :=
  mul_pos (Nat.cast_pos.mpr Fintype.card_pos) d.g_pos

end

section
variable (C : Type) {V X : Type} [Field C] [AddCommGroup V] [Module C V]

theorem price_nonneg (v : X → V) : 0 ≤ price C v := Nat.cast_nonneg _

theorem price_card [Fintype X] (v : X → V) : price C v ≤ Fintype.card X :=
  Nat.cast_le.mpr (finrank_range_le_card _)

private local instance spanFinite [Finite X] (v : X → V) :
    Module.Finite C (Submodule.span C (Set.range v)) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem price_le {Y : Type} [Finite Y] (v : X → V) (w : Y → V)
    (h : ∀ i, v i ∈ Submodule.span C (Set.range w)) : price C v ≤ price C w :=
  Nat.cast_le.mpr (Submodule.finrank_mono
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr h)))

theorem price_map [Finite X] {W : Type} [AddCommGroup W] [Module C W]
    (v : X → V) (f : V →ₗ[C] W) : price C (f ∘ v) ≤ price C v := by
  unfold price
  rw [Set.range_comp, Submodule.span_image]
  exact Nat.cast_le.mpr (Submodule.finrank_map_le _ _)

theorem price_comp {Y : Type} (v : X → V) (e : Y ≃ X) :
    price C (v ∘ e) = price C v := by
  unfold price
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]

/-- A minimal-rank frame writing a list via basis coefficients. -/
structure Frame (v : X → V) where
  ι : Type
  [ft : Fintype ι]
  card : (Fintype.card ι : ℝ) = price C v
  basis : ι → V
  indep : LinearIndependent C basis
  mem : ∀ i, basis i ∈ Submodule.span C (Set.range v)
  coef : X → ι → C
  sum : ∀ x, ∑ i, coef x i • basis i = v x

attribute [instance] Frame.ft

theorem Frame.span {v : X → V} (f : Frame C v) :
    Submodule.span C (Set.range f.basis) = Submodule.span C (Set.range v) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr f.mem)
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x ↦
      (Submodule.mem_span_range_iff_exists_fun C).mpr ⟨_, f.sum x⟩)

theorem Frame.nonempty [Finite X] (v : X → V) : Nonempty (Frame C v) := by
  let S := Submodule.span C (Set.range v)
  let B := Module.finBasis C S
  let u (x : X) : S := ⟨v x, Submodule.subset_span ⟨_,rfl⟩⟩
  exact ⟨{
    ι := Fin (Module.finrank C S)
    card := by rw [Fintype.card_fin]; rfl
    basis := S.subtype ∘ B
    indep := B.linearIndependent.map' _ (Submodule.ker_subtype _)
    mem := fun i ↦ (B i).property
    coef := fun x ↦ B.repr (u x)
    sum := fun x ↦ by
      simpa only [map_sum, map_smul] using! congrArg S.subtype (B.sum_repr (u x)) }⟩

def frame [Finite X] (v : X → V) : Frame C v := Classical.choice (Frame.nonempty C v)

variable {C}

/-- A coordinate extractor for an independent list. -/
theorem picker {v : X → V} (h : LinearIndependent C v) (x : X) :
    ∃ f : V →ₗ[C] C, f (v x) = 1 ∧ ∀ y ≠ x, f (v y) = 0 := by
  obtain ⟨g, hg⟩ := h.repr.exists_extend
  have hr (y : X) : g (v y) = Finsupp.single y 1 := by
    have z := LinearMap.congr_fun hg
      ⟨v y, Submodule.subset_span ⟨_, rfl⟩⟩
    exact z.trans (h.repr_eq_single y _ rfl)
  refine ⟨(Finsupp.lapply x).comp g, ?_, ?_⟩
  · simp [hr]
  · intro y h
    simp [hr, h]

end

variable {K C F E : Type} [NormedField K] [Field C] [Field F] [Algebra C F]
  [Field E] [Algebra C E] {b : PhaseBase K}

theorem price_inj {X : Type} [Finite X] (v : X → E) (f : E →ₗ[C] F)
    (hf : LinearMap.ker f = ⊥) : price C (f ∘ v) = price C v := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hf
  have t := price_map C (f ∘ v) g
  rw [← Function.comp_assoc, ← LinearMap.coe_comp, hg] at t
  exact le_antisymm (price_map C v f) t

theorem Simulates.restrict {R : K → F → Prop} {R' : K → E → Prop}
    (sim : Simulates b C R) (f : E →ₐ[C] F)
    (rel : ∀ {x y}, R' x y → R x (f y)) : Simulates b C R' := by
  intro η G D ηp X J A Y _ _ _ _ _ w h z z' rz ind a a' ra y y' ry
  let v := f.toLinearMap
  have ker : LinearMap.ker v = ⊥ := LinearMap.ker_eq_bot.mpr f.injective
  have key {J : Type} (h : J → X) (z : E) :
      plus (f ∘ w) h (f z) = v ∘ plus w h z := by
    ext (x|j)
    · rfl
    · exact (map_mul f _ _).symm
  obtain ⟨d, dv, lo, hi, watches⟩ := sim η G D ηp (f ∘ w) h z (f z') (rel rz)
    (by rw [key]; exact ind.map' v ker)
    a (fun i ↦ f (a' i)) (fun i ↦ rel (ra i))
    y (f ∘ y') (fun i ↦ rel (ry i))
  refine ⟨d,dv,lo,?_,?_⟩
  · simpa only [key, price_inj _ v ker] using hi
  · have he : effects (f ∘ w) (f ∘ y') = v ∘ effects w y' := by
      funext i
      exact (map_mul f _ _).symm
    rw [he, price_inj _ _ ker] at watches
    obtain ⟨card,rows,rich,phase⟩ := watches
    refine ⟨card,rows,fun l j ↦ ?_,phase⟩
    obtain ⟨g,hg⟩ := v.exists_leftInverse_of_injective ker
    have hl (i) : (l.comp g) ((v ∘ effects w y') i) = l (effects w y' i) :=
      congrArg l (LinearMap.congr_fun hg _)
    simpa only [hl] using rich (l.comp g) j

end OAI.ArithmeticGeometry.Langlands.Pack.Sim
