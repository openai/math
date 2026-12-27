module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
"Nice" modules, in the essential image of Freyd-Mitchell; their real lengths;
rank statements for linear maps whose images are nice (the domain and codomain
needn't be nice). A calculus for computations on finite windows.

Caution: even a submodule of a nice module need not be nice!
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- In the essential image of Freyd-Mitchell. -/
def Nice (V : Type*) [AddCommGroup V] [Module (R C) V] : Prop :=
  ∃ X : C, Nonempty (El X ≃ₗ[R C] V)

/-- Mass (length); set to zero on non-nice modules. -/
def mass [Length C] (V : Type*) [AddCommGroup V] [Module (R C) V] : ℝ :=
  if h : Nice C V then len h.choose else 0

variable {C} {X Y : C}
  {U : Type*} [AddCommGroup U] [Module (R C) U]
  {V : Type*} [AddCommGroup V] [Module (R C) V]
  {W : Type*} [AddCommGroup W] [Module (R C) W]

/-- Rank statement. Only asserts something about the range. -/
structure RankEq [Length C] (f : V →ₗ[R C] W) (d : ℝ) : Prop where
  nice : Nice C (LinearMap.range f)
  eq : mass C (LinearMap.range f) = d

lemma Nice.el (X : C) : Nice C (El X) := ⟨X, ⟨.refl ..⟩⟩

lemma Nice.equiv (h : Nice C V) (e : V ≃ₗ[R C] W) : Nice C W :=
  let ⟨X, ⟨i⟩⟩ := h
  ⟨X, ⟨i.trans e⟩⟩


variable [Length C]

lemma mass_of_equiv_el (e : El X ≃ₗ[R C] V) : mass C V = len X := by
  have h : Nice C V := ⟨X, ⟨e⟩⟩
  rw [mass, _root_.dite_eq_left h]
  obtain ⟨i⟩ := h.choose_spec
  exact len_iso (isoOfEl (i.trans e.symm))

@[simp] lemma mass_el (X : C) : mass C (El X) = len X := mass_of_equiv_el (.refl ..)

lemma mass_equiv (e : V ≃ₗ[R C] W) : mass C V = mass C W := by
  by_cases h : Nice C V
  · obtain ⟨X, ⟨i⟩⟩ := h
    rw [mass_of_equiv_el i, mass_of_equiv_el (i.trans e)]
  · rw [mass, _root_.dite_eq_right h, mass, _root_.dite_eq_right]
    exact fun k => h (k.equiv e.symm)

lemma mass_nonneg : 0 ≤ mass C V := by
  unfold mass
  split
  · apply len_nonneg
  · exact le_rfl

omit [Length C] in
/-- Model nice modules and a linear map between them. -/
lemma Nice.model (h : Nice C V) (k : Nice C W) (f : V →ₗ[R C] W) :
    ∃ (X Y : C) (i : El X ≃ₗ[R C] V) (j : El Y ≃ₗ[R C] W) (g : X ⟶ Y),
      ∀ x, j (ap g x) = f (i x) := by
  obtain ⟨X, ⟨i⟩⟩ := h
  obtain ⟨Y, ⟨j⟩⟩ := k
  refine ⟨X, Y, i, j, ofEl (j.symm.toLinearMap ∘ₗ f ∘ₗ i.toLinearMap), ?_⟩
  simp


private lemma test (h : Nice C V) (k : Nice C W) (f : V →ₗ[R C] W) :
    ∃ d, d ≤ mass C V ∧ d ≤ mass C W ∧
      (d = mass C V ↔ Injective f) ∧ (d = mass C W ↔ Surjective f) := by
  obtain ⟨X, Y, i, j, g, e⟩ := h.model k f
  rw [mass_of_equiv_el i, mass_of_equiv_el j]
  refine ⟨rk g, rk_le_len_source _, rk_le_len_target _, ?_, ?_⟩
  · rw [rk_eq_len_source_iff, FM.mono_iff_injective]
    constructor
    · intro hg v w hv
      obtain ⟨x, rfl⟩ := i.surjective v
      obtain ⟨y, rfl⟩ := i.surjective w
      rw [← e, ← e] at hv
      rw [hg (j.injective hv)]
    · intro hf x y hx
      apply i.injective
      apply hf
      rw [← e, ← e, hx]
  · rw [rk_eq_len_target_iff, FM.epi_iff_surjective]
    constructor
    · intro hg w
      obtain ⟨y, rfl⟩ := j.surjective w
      obtain ⟨x, rfl⟩ := hg y
      exact ⟨_, (e x).symm⟩
    · intro hf y
      obtain ⟨v, hv⟩ := hf (j y)
      obtain ⟨x, rfl⟩ := i.surjective v
      exact ⟨x, j.injective ((e x).trans hv)⟩

namespace Nice

variable (h : Nice C V) (k : Nice C W)
include h k

lemma le_injective (f : V →ₗ[R C] W) (hf : Injective f) : mass C V ≤ mass C W :=
  let ⟨_, _, e, g, _⟩ := test h k f
  (g.mpr hf) ▸ e


lemma le_surjective (f : V →ₗ[R C] W) (hf : Surjective f) : mass C W ≤ mass C V :=
  let ⟨_, e, _, _, g⟩ := test h k f
  (g.mpr hf) ▸ e

lemma surjective (f : V →ₗ[R C] W) (hf : Injective f) (hle : mass C W ≤ mass C V) :
    Surjective f :=
  let ⟨_, _, e, g, i⟩ := test h k f
  i.mp (le_antisymm e (hle.trans (g.mpr hf).ge))

lemma injective (f : V →ₗ[R C] W) (hf : Surjective f) (hle : mass C V ≤ mass C W) :
    Injective f :=
  let ⟨_, e, _, i, g⟩ := test h k f
  i.mp (le_antisymm e (hle.trans (g.mpr hf).ge))

omit h k
variable {S T : Submodule (R C) V}

lemma le (hs : Nice C S) (ht : Nice C T) (h : S ≤ T) : mass C S ≤ mass C T :=
  hs.le_injective ht (Submodule.inclusion h) (Submodule.inclusion_injective h)

lemma eq_of_le (hs : Nice C S) (ht : Nice C T) (h : S ≤ T) (e : mass C T ≤ mass C S) :
    S = T := by
  apply le_antisymm h
  intro x hx
  obtain ⟨y, hy⟩ := hs.surjective ht _ (Submodule.inclusion_injective h) e ⟨x, hx⟩
  have : y.val = x := congrArg Subtype.val hy
  exact this ▸ y.prop

end Nice

namespace RankEq
variable {f : U →ₗ[R C] V} {a b : ℝ}

lemma nonneg (h : RankEq f a) : 0 ≤ a := h.eq ▸ mass_nonneg

lemma unique (h : RankEq f a) (k : RankEq f b) : a = b := h.eq.symm.trans k.eq

lemma equiv {T : Type*} [AddCommGroup T] [Module (R C) T] {g : W →ₗ[R C] T} (h : RankEq f a)
    (e : LinearMap.range f ≃ₗ[R C] LinearMap.range g) :
    RankEq g a :=
  ⟨h.nice.equiv e, (mass_equiv e).symm.trans h.eq⟩

section
variable {g : W →ₗ[R C] V}

lemma of_range_eq (h : RankEq f a) (e : LinearMap.range f = LinearMap.range g) :
    RankEq g a :=
  ⟨e ▸ h.nice, e ▸ h.eq⟩

lemma le_of_range_le (h : RankEq f a) (k : RankEq g b)
    (e : LinearMap.range f ≤ LinearMap.range g) : a ≤ b := by
  rw [← h.eq, ← k.eq]
  exact h.nice.le k.nice e

lemma range_eq (h : RankEq f a) (k : RankEq g b)
    (e : LinearMap.range f ≤ LinearMap.range g) (hle : b ≤ a) :
    LinearMap.range f = LinearMap.range g :=
  h.nice.eq_of_le k.nice e (by rw [k.eq, h.eq]; exact hle)

end

variable {g : U →ₗ[R C] W}

omit [Length C] in
lemma factor (e : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ p : LinearMap.range f →ₗ[R C] LinearMap.range g, Surjective p ∧
        (Injective p ↔ LinearMap.ker f = LinearMap.ker g) ∧
        ∀ x, p (f.rangeRestrict x) = g.rangeRestrict x := by

  let p := ((LinearMap.ker f).liftQ g.rangeRestrict (by rw [g.ker_rangeRestrict]; exact e)) ∘ₗ
    f.quotKerEquivRange.symm.toLinearMap
  have hp (x) : p (f.rangeRestrict x) = g.rangeRestrict x := by
    have hh : f.quotKerEquivRange.symm.toLinearMap (f.rangeRestrict x) =
        (LinearMap.ker f).mkQ x :=
      f.quotKerEquivRange.symm_apply_apply ((LinearMap.ker f).mkQ x)
    unfold p
    rw [LinearMap.comp_apply, hh]
    rfl
  refine ⟨p, ?_, ?_, hp⟩
  · intro y
    obtain ⟨x, rfl⟩ := g.surjective_rangeRestrict y
    exact ⟨_, hp x⟩
  · constructor
    · intro i
      apply le_antisymm e
      rw [← f.ker_rangeRestrict, ← g.ker_rangeRestrict]
      intro x hx
      apply LinearMap.mem_ker.mpr
      apply i
      rw [hp, map_zero]
      exact hx
    · intro k
      apply (injective_iff_map_eq_zero p).mpr
      intro y hy
      obtain ⟨x, rfl⟩ := f.surjective_rangeRestrict y
      rw [hp] at hy
      rw [← f.ker_rangeRestrict, ← g.ker_rangeRestrict] at k
      exact k.ge (LinearMap.mem_ker.mpr hy)

lemma of_ker_eq (h : RankEq f a) (e : LinearMap.ker f = LinearMap.ker g) :
    RankEq g a := by
  obtain ⟨p, s, i, _⟩ := factor e.le
  exact h.equiv (LinearEquiv.ofBijective p ⟨i.mpr e, s⟩)

lemma ge_of_ker_le (h : RankEq f a) (k : RankEq g b)
    (e : LinearMap.ker f ≤ LinearMap.ker g) : b ≤ a := by
  obtain ⟨p, s, -, -⟩ := factor e
  rw [← k.eq, ← h.eq]
  exact h.nice.le_surjective k.nice p s

lemma ker_eq (h : RankEq f a) (k : RankEq g b)
    (e : LinearMap.ker f ≤ LinearMap.ker g) (hle : a ≤ b) :
    LinearMap.ker f = LinearMap.ker g := by
  obtain ⟨p, s, i, -⟩ := factor e
  exact i.mp (h.nice.injective k.nice p s (by rw [h.eq, k.eq]; exact hle))

end RankEq

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
