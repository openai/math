module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Data.Finset.Union
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# The common axis set for elliptic markers

Axes remember their color (curve type: original or auxiliary) and
whether they are a divided mark when divisions are enabled. The tag is
an identifier: `ℝ` to supply enough fresh labels even when families
are indexed by cardinality continuum. Statements about finitely many
variables are typically indexed by a scope (a finite set of axes).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD

inductive Color where
  | E
  | M
  deriving DecidableEq, Inhabited

instance : Fintype Color := ⟨{.E, .M}, by rintro (_ | _) <;> simp⟩

@[ext] structure Axis where
  color : Color
  div : Bool
  tag : ℝ
  deriving DecidableEq, Inhabited

abbrev Scope := Finset Axis

/-- Is the mark divided? `t = false` for the all-ordinary stage. -/
def Axis.isDiv (i : Axis) (t : Bool) : Bool := t && i.div

@[simp] lemma Axis.isDiv_false (i : Axis) : i.isDiv false = false := rfl

@[simp] lemma Axis.isDiv_true (i : Axis) : i.isDiv true = i.div := rfl

/-- `f` renames the axes in `I`: injective there and preserving color
and the division tag. No condition away from the scope. -/
structure Renames (I : Scope) (f : Axis → Axis) : Prop where
  inj : Set.InjOn f I
  color : ∀ i ∈ I, (f i).color = i.color
  div : ∀ i ∈ I, (f i).div = i.div

namespace Renames

variable {I J : Scope} {f g : Axis → Axis}

lemma id (I : Scope) : Renames I id :=
  ⟨Set.injOn_id _, fun _ _ => rfl, fun _ _ => rfl⟩

lemma mono (h : Renames J f) (sub : I ⊆ J) : Renames I f :=
  ⟨h.inj.mono sub, fun i hi => h.color i (sub hi), fun i hi => h.div i (sub hi)⟩

lemma congr (h : Renames I f) (e : ∀ i ∈ I, f i = g i) : Renames I g := by
  refine ⟨h.inj.congr (fun i hi => e i hi), ?_, ?_⟩
  · intro i hi
    rw [← e i hi]
    exact h.color i hi
  · intro i hi
    rw [← e i hi]
    exact h.div i hi

lemma comp (hg : Renames (I.image f) g) (hf : Renames I f) :
    Renames I (g ∘ f) := by
  have map : Set.MapsTo f I (I.image f) := fun _ => Finset.mem_image_of_mem f
  exact ⟨hg.inj.comp hf.inj map,
    fun i hi => (hg.color _ (map hi)).trans (hf.color _ hi),
    fun i hi => (hg.div _ (map hi)).trans (hf.div _ hi)⟩

lemma of_left_inverse (hf : Renames I f) (h : ∀ i ∈ I, g (f i) = i) :
    Renames (I.image f) g := by
  constructor
  · intro j hj k hk e
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
    rw [h i hi, h l hl] at e
    exact congrArg f e
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [h i hi, hf.color i hi]
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [h i hi, hf.div i hi]

lemma inv (hf : Renames I f) :
    Renames (I.image f) (Function.invFunOn f I) :=
  hf.of_left_inverse (fun _ hi => hf.inj.leftInvOn_invFunOn hi)

lemma swap (I : Scope) {p q : Axis} (hc : p.color = q.color) (hd : p.div = q.div) :
    Renames I (Equiv.swap p q) := by
  refine ⟨(Equiv.swap p q).injective.injOn, ?_, ?_⟩
  all_goals
    intro i _
    by_cases hp : i = p
    · subst i
      rw [Equiv.swap_apply_left]
      symm
      assumption
    by_cases hq : i = q
    · subst i
      rw [Equiv.swap_apply_right]
      assumption
    rw [Equiv.swap_apply_of_ne_of_ne hp hq]

end Renames

lemma exists_fresh_axis (c : Color) (d : Bool) (I : Scope) :
    ∃ i ∉ I, i.color = c ∧ i.div = d := by
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset (I.image Axis.tag)
  exact ⟨⟨c, d, r⟩, fun hi => hr (Finset.mem_image.mpr ⟨_, hi, rfl⟩), rfl, rfl⟩

lemma exists_fresh_rename (I avoid : Scope) :
    ∃ f, Renames I f ∧ Disjoint (I.image f) avoid := by
  let bad := I.biUnion fun i => avoid.image fun j => j.tag - i.tag
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset bad
  let f (i : Axis) := { i with tag := i.tag + r }
  refine ⟨f, ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  · intro i _ j _ eq
    have hc := congrArg Axis.color eq
    have hd := congrArg Axis.div eq
    have hr' : i.tag + r = j.tag + r := congrArg Axis.tag eq
    exact Axis.ext hc hd (add_right_cancel hr')
  · refine Finset.disjoint_left.mpr ?_
    intro j h hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    refine hr (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨_, hj, ?_⟩⟩)
    exact add_sub_cancel_left _ _

/-- All marks in scope admit division. -/
def AllDiv (J : Scope) : Prop :=
  ∀ ⦃i : Axis⦄, i ∈ J → i.div = true

/-- A scope consisting of divided marks of a single color. -/
def Uniform (J : Scope) (c : Color) : Prop :=
  (∀ ⦃i : Axis⦄, i ∈ J → i.color = c) ∧ AllDiv J

def UniformDiv (J : Scope) : Prop :=
  ∃ c, Uniform J c

variable {I J : Scope} {c : Color} {f : Axis → Axis}

lemma AllDiv.mono (h : AllDiv J) (sub : I ⊆ J) : AllDiv I :=
  fun _ hi => h (sub hi)

lemma Uniform.mono (h : Uniform J c) (sub : I ⊆ J) : Uniform I c :=
  ⟨fun _ hi => h.1 (sub hi), h.2.mono sub⟩

lemma AllDiv.image (h : AllDiv I) (hf : Renames I f) : AllDiv (I.image f) := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact (hf.div _ hi).trans (h hi)

lemma Uniform.image (h : Uniform I c) (hf : Renames I f) : Uniform (I.image f) c := by
  refine ⟨?_, h.2.image hf⟩
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact (hf.color _ hi).trans (h.1 hi)

end OAI.NumberTheory.BSD
