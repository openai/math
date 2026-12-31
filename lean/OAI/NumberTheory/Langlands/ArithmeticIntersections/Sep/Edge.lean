module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.BuildAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.PolarCompare

/-!
# Transition comparison and sticky projection equality

On small pages, polar recovery preserves equality on forks of
the small category. Moreover it preserves the costed inequality
on all forks at transitions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Ac
set_option autoImplicit false

namespace Fabric

variable {C : Ac.{0}} [Tensor C] [Rows C] (F : Fabric C) {A : Row F.C}

@[instance_reducible]
def dropFork (π : A.Fork) : (F.drop A).Fork :=
  ⟨_, _, F.same π.same, F.dropIso π.iso⟩

private theorem dropFork_both (π : A.Fork) : (F.dropFork π).both = F.dropFork π.both := rfl
private theorem dropFork_either (π : A.Fork) : (F.dropFork π).either = F.dropFork π.either := rfl

inductive Narrow : {A : Row C} → A.Fork → Prop
  | drop {A : Row F.C} (π : A.Fork) : Narrow (F.dropFork π)

variable {F} {A : Row C} {π : A.Fork}
namespace Narrow

theorem both (h : F.Narrow π) : F.Narrow π.both := by
  cases h; rw [dropFork_both]; exact drop _

theorem either (h : F.Narrow π) : F.Narrow π.either := by
  cases h; rw [dropFork_either]; exact drop _

end Narrow

theorem toll_drop (T : LMS C) (A : Row F.C) (x : F.pull T A) (π : A.Fork) :
    toll (F.pull T) x π = toll T (F.view x) (F.dropFork π) := rfl

end Fabric

variable {F B : Type} [Field F] {s : Assay F B} {A : Row s.C}

theorem smallFork {π : A.Fork} (h : s.fabric.Narrow π) : s.Small π.proj.hom := by
  cases h with | drop π => exact s.small_arrow π.proj.hom

namespace Deck

variable [NumberField F] {p : B → ℕ+} {U : Ultrafilter ℕ+} {v : FinPlace F}
variable (D : Deck s p U v)
variable (R : ∀ i, (D.panel i).sym.volume.Realization)

def Fixed : Prop :=
  ∀ i, Polar.Repaired (D.panel i).sym.volume
    (fun x => toll (R i).S ((R i).point x))

theorem offset_eq (i j : Step) (A : Row s.C) :
    (D.panel i).sym.offset A = (D.panel j).sym.offset A :=
  D.sticky i j _ Assay.Page.small_base

theorem whole (i j : Step) (x : s.Page p A) (hx : x.Small) :
    (D.panel i).sym.volume.val x (.refl _) = (D.panel j).sym.volume.val x (.refl _) := by
  rw [Sheet.Sym.volume_val,Sheet.Sym.volume_val,x.proj_refl,D.sticky i j x hx,D.offset_eq i j]

theorem rank_eq (i j : Step) (x : s.Page p A) (hx : x.Small) :
    rk ((R i).point x) = rk ((R j).point x) := by
  rw [(R i).value,(R j).value,Charts.Volume.v,Charts.Volume.v,D.whole i j x hx]

variable {D R}
namespace Fixed

private theorem compare (h : D.Fixed R) (i j : Step)
    (good : ∀ {A : Row s.C}, A.Fork → Prop)
    (gc : ∀ {A} {π : Row.Fork A}, good π → good π.both ∧ good π.either)
    {c : ∀ {A : Row s.C}, A.Fork → ℝ} (hc : Polar.Super c)
    (price : ∀ {A} (x : s.Page p A), x.Small → ∀ π : A.Fork, good π →
      (D.panel i).sym.volume.val x π.proj ≤ (D.panel j).sym.volume.val x π.proj + c π)
    (x : s.Page p A) (hx : x.Small) (π : A.Fork) (g : good π) :
    toll (R i).S ((R i).point x) π ≤ toll (R j).S ((R j).point x) π + c π := by
  have r : Polar.Stable (D.panel i).sym.volume (D.panel j).sym.volume c
      (fun x y π => x = y ∧ Assay.Page.Small x ∧ good π) := by
    constructor
    · rintro A x _ _ ⟨rfl,hx,_⟩
      exact D.whole i j x hx
    · rintro A x _ _ ⟨rfl,hx,g⟩
      exact price x hx _ g
    · rintro A x _ _ ⟨rfl,hx,g⟩
      exact ⟨rfl,hx.mul hx,(gc g).2⟩
    · rintro A x _ _ ⟨rfl,hx,g⟩
      exact ⟨rfl,hx.mul hx,(gc g).1⟩
  exact Polar.compare (h i).toCandidate (h j) hc r ⟨rfl,hx,g⟩

theorem toll_eq (h : D.Fixed R) (i j : Step) (x : s.Page p A) (hx : x.Small)
    (π : A.Fork) (g : s.fabric.Narrow π) :
    toll (R i).S ((R i).point x) π = toll (R j).S ((R j).point x) π := by
  refine le_antisymm (aux i j) (aux j i)
where
  aux (a b) : toll (R a).S ((R a).point x) π ≤ toll (R b).S ((R b).point x) π := by
    rw [← add_zero (toll (R b).S _ π)]
    refine h.compare a b s.fabric.Narrow (fun k => ⟨k.both,k.either⟩)
      (c := fun _ => 0) Polar.super_zero ?_ x hx π g
    intro A y hy π' k
    rw [add_zero,Sheet.Sym.volume_val,Sheet.Sym.volume_val,D.offset_eq a b,
      D.sticky a b _ (hy.proj (smallFork k))]

theorem toll_edge (h : D.Fixed R) (cost : s.CostLaw U)
    {i j r} (e : Step.Edge v.toPlace.weight i j r)
    (x : s.Page p A) (hx : x.Small) (π : A.Fork) :
    toll (R j).S ((R j).point x) π ≤
      toll (R i).S ((R i).point x) π + r * s.cost U π.proj := by
  refine h.compare j i (fun _ => True) (fun _ => ⟨True.intro,True.intro⟩)
    (c := fun p => r * s.cost U p.proj)
    (Polar.super_of_rules cost.rules (e.nonneg v.toPlace.weight_pos.le)) ?_ x hx π True.intro
  intro A y hy p _
  rw [Sheet.Sym.volume_val,Sheet.Sym.volume_val,D.offset_eq j i, mul_sub, mul_sub,
    sub_add_eq_add_sub, sub_le_sub_iff_right]
  have z := mul_le_mul_of_nonneg_left (D.price e y hy p.proj) p.L.dim_pos.le
  rwa [mul_add, Assay.unitCost, ← mul_div_assoc, mul_div_cancel₀ _ p.L.dim_ne_zero] at z

end Fixed
end Deck

namespace Deck

variable [NumberField F] {p : B → ℕ+} {U : Ultrafilter ℕ+} {v : FinPlace F}
variable (D : Deck s p U v)
variable (R : ∀ i, (D.panel i).sym.volume.Realization)

/-- Relation given by simultaneous images of small pages. -/
def link (i j : Step) : LMS.Rel (s.fabric.pull (R i).S) (s.fabric.pull (R j).S) where
  has {A} x y := ∃ z : s.Page p (s.fabric.drop A),
    z.Small ∧ (R i).point z = s.fabric.view x ∧ (R j).point z = s.fabric.view y
  zero A := ⟨_, Assay.Page.small_base, (R i).origin _, (R j).origin _⟩
  act := by
    rintro A B _ _ ⟨z,hz,h,k⟩ e
    refine ⟨(s.charts p).act (s.fabric.dropIso e) z, ?_, ?_, ?_⟩
    · exact hz.proj (s.small_arrow e.hom)
    · rw [(R i).act, h]; rfl
    · rw [(R j).act, k]; rfl
  shift := by
    rintro A _ _ ⟨z,hz,h,k⟩ t
    refine ⟨(s.charts p).shift z t, hz.shift _, ?_, ?_⟩
    · rw [(R i).shift, h]; rfl
    · rw [(R j).shift, k]; rfl
  sum := by
    rintro A B _ _ _ _ ⟨z,hz,h,k⟩ ⟨w,hw,h',k'⟩ e
    refine ⟨(s.charts p).sum (s.fabric.same e) z w, hz.pair _ hw, ?_, ?_⟩
    · rw [(R i).sum, h, h']; rfl
    · rw [(R j).sum, k, k']; rfl
  mul := by
    rintro A B _ _ _ _ ⟨z,hz,h,k⟩ ⟨w,hw,h',k'⟩
    refine ⟨(s.charts p).mul z w, hz.mul hw, ?_, ?_⟩
    · rw [(R i).mul, h, h']; rfl
    · rw [(R j).mul, k, k']; rfl

variable {D R}
namespace Fixed
variable (h : D.Fixed R) {i j : Step} {A : Row s.fabric.C}
variable {x : s.fabric.pull (R i).S A} {y : s.fabric.pull (R j).S A}

theorem rank_link (k : (D.link R i j).has x y) : rk x = rk y := by
  obtain ⟨z,hz,a,b⟩ := k
  have e := D.rank_eq R i j z hz
  rw [a,b] at e
  exact e

include h in
theorem toll_link (k : (D.link R i j).has x y) (π : A.Fork) :
    toll (s.fabric.pull (R i).S) x π = toll (s.fabric.pull (R j).S) y π := by
  obtain ⟨z,hz,a,b⟩ := k
  rw [Fabric.toll_drop, Fabric.toll_drop, ← a, ← b]
  exact h.toll_eq i j z hz _ (.drop π)

end Fixed
end Deck
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
