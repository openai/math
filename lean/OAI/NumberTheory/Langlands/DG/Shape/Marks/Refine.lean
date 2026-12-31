module

public import OAI.NumberTheory.Langlands.DG.Restrict

/-!
# Adding marks to a shape
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG.Shape

open CategoryTheory

/-- An additional marking. -/
structure Marks (K : Shape) where
  mark {i j} (a : K.edge i j) : Prop
  arrow {i j} {a : K.edge i j} : mark a → K.Arrow a

namespace Marks

variable {K L : Shape} (M : Marks K) {D : DGCat}

/-- Add marks. -/
@[instance_reducible]
def add : Shape where
  __ := K
  marked a := K.marked a ∨ M.mark a
  arrow := Or.rec (motive := fun _ => _) K.arrow M.arrow

/-- Canonical map. -/
@[instance_reducible]
def incl : K.Hom M.add := .ofMarked K.rid fun _ h => .inl h

/-- Diagram satisfies the additional marks. -/
def Holds (f : Diag K D) : Prop :=
  ∀ {i j} (a : K.edge i j) (h : M.mark a), IsIso (f.arm (M.arrow h))

/-- A shape map inverting the marks factors uniquely. -/
@[instance_reducible]
def lift (r : K.Hom L)
    (h : ∀ {D : DGCat.{0}} (f : Diag L D), M.Holds ((r.pull D).obj f)) :
    M.add.Hom L where
  toHom := r.raw
  inv a ha _ f := by
    rcases ha with ha | ha
    · exact r.inv a ha f
    · have e := h f a ha
      rw [r.pull_arm] at e
      exact e


lemma lift_incl (r : K.Hom L) (h) : (M.lift r h).comp M.incl = r := rfl

lemma epi {r s : M.add.Hom L} (e : r.comp M.incl = s.comp M.incl) : r = s := by
  have := congrArg Hom.raw e
  exact Hom.raw_injective this

lemma holds (f : Diag M.add D) : M.Holds ((M.incl.pull D).obj f) := by
  intro i j a h
  rw [M.incl.pull_arm]
  have : M.add.marked (M.incl.map a) := .inr h
  exact f.arm_isIso this

lemma both_eq (r : L.RawHom K) (f : Diag K D) :
    Equation (coBoth r (.id D) f.tau) := by
  let F := coBoth r (.id D) (f := f.ob) (g := f.ob)
  have d : (L.Co D _ _).d (F f.tau) = F ((K.Co D _ _).d f.tau) :=
    (bothMap r (.id D)).d _
  unfold Equation
  unfold F at d
  rw [d, ← both_conv, ← map_add, f.eqn, map_zero]

@[instance_reducible]
def back : M.add.RawHom K := K.rid

/-- A diagram satisfying the additional marks promotes. -/
@[instance_reducible]
def promote (f : Diag K D) (h : M.Holds f) : Diag M.add D where
  obj := reassign M.back (.id D) f.obj
  tau := coBoth M.back (.id D) f.tau
  deg := (bothMap M.back (.id D)).deg f.deg
  eqn := both_eq M.back f
  point i := by rw [val_both, M.back.map_point, f.point, map_zero]
  mark a ha := by
    rw [val_both]
    rcases ha with ha | ha
    · exact f.mark a ha
    · exact ⟨f.armZ (M.arrow ha), rfl, h a ha⟩

lemma promote_on (f : Diag K D) (h : M.Holds f) {i j} (a : M.add.edge i j) :
    (M.promote f h).on a = f.on a :=
  val_both M.back (.id D) f.tau a

lemma pull_promote (f : Diag K D) (h : M.Holds f) :
    (M.incl.pull D).obj (M.promote f h) = f := by
  refine Diag.ext rfl ?_
  intro _ _ a
  rw [M.incl.pull_on, M.promote_on]
  rfl

lemma promote_pull (f : Diag M.add D) :
    M.promote _ (M.holds f) = f := by
  refine Diag.ext rfl ?_
  intro _ _ a
  rw [M.promote_on, M.incl.pull_on]
  rfl

lemma injective : Function.Injective (M.incl.pull D).obj := by
  intro f g e
  rw [← M.promote_pull f, ← M.promote_pull g]
  congr 1

open Diag

lemma bijective (f g : Diag M.add D) :
    Function.Bijective ((M.incl.pull D).map (X := f) (Y := g)) := by
  constructor
  · intro x y h
    apply hom_ext
    intro i j a
    have h' := M.incl.eval_pull x a
    rw [h, M.incl.eval_pull] at h'
    exact h'.symm
  · intro x
    obtain ⟨y, hy⟩ := (co (f := f) (g := g)).surjective
      (coBoth M.back (.id D) (co x))
    refine ⟨y, ?_⟩
    apply hom_ext
    intro i j a
    rw [M.incl.eval_pull, eval_eq, hy, eval_eq x]
    exact val_both M.back (.id D) (co x) (M.incl.map a)

lemma Holds.of_iso {M} {f g : Diag K D} (h : Holds M f) (e : f ≅ g) : Holds M g := by
  intro i j a ha
  let τ := armNat D (M.arrow ha)
  change IsIso (τ.app g)
  rw [← isIso_comp_left_iff ((vert D i).h.map e.hom), τ.naturality, isIso_comp_right_iff]
  exact h a ha

end Marks
end OAI.NumberTheory.Langlands.DG.Shape
