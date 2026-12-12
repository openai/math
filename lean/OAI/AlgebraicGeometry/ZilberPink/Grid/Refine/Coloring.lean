module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Pair

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice

class Side (M : World) : Prop where
  frame : ∃ f : Bool ≃ two.E, ☆(⬡(f false) = false) ∧ ☆(⬡(f true) = true)

theorem Side.event : ∀ᵂ M, Side M := by
  eventually M =>
  obtain ⟨l,r,a,b,n,c⟩ : ∃ l r : two.E, ☆(l=false) ∧ ☆(r=true) ∧
      l ≠ r ∧ ∀ i, i = l ∨ i = r := by
    transfer
    exact ⟨_,_,rfl,rfl,by decide,Bool.rec (Or.inl rfl) (Or.inr rfl)⟩
  refine ⟨Equiv.ofBijective (pick l r) ?_,a,b⟩
  constructor
  · rintro (_|_) (_|_) <;> simp [pick,n,n.symm]
  intro i
  rcases c i with rfl|rfl
  · exact ⟨false,rfl⟩
  exact ⟨true,rfl⟩

section
variable [M : World]
scoped instance [Side M] : FrameIx Bool := ⟨two, Side.frame.choose⟩

variable [Nonempty Arena]
abbrev Color (e : ★ Engine) := Roll (engineArena e) rig two
@[implicit_reducible] def picture {e : ★ Engine} (x y : ShortPad e) (z : ★ ℂ) :
    Color e := ☆(x.graphValue y z)

variable [Arith M]
def stroke (z : ★ ℂ) : Matrix Bool Bool (★ ℂ) :=
  .of (fun i j => if i = j then 1 else if i then 0 else z)

omit [Nonempty Arena] in
theorem stroke_det (z : ★ ℂ) : (stroke z).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [stroke]
  · rintro (_|_) (_|_) <;> simp [stroke]

omit [Nonempty Arena] in
theorem stroke_ne (z : ★ ℂ) : (stroke z).det ≠ 0 := by rw [stroke_det]; exact one_ne_zero

variable [BandRules M] [Side M]
variable {e : ★ Engine} {b : Base e}
def twice (X Y : b.Orb Unit) := stack (pick X Y)
def canvas (X Y : b.Orb Unit) (z : ★ ℂ) := play (stroke z) (twice X Y)
end

variable [Nonempty Arena]

theorem rep : ∀ᵂ M, ∀ [BandRules M] [Side M] {e} {b : Base e} {x y} {X Y : b.Orb Unit},
    b.Sound x X → b.Sound y Y → b.Sound (couple x y) (twice X Y) ∧
      ∀ z, b.Sound (picture x y z) (canvas X Y z) := by
  eventually M =>
  intro _ _ e b x y X Y hx hy
  obtain ⟨l,r⟩ : ☆(⬡(toIx Bool false) = false) ∧ ☆(⬡(toIx Bool true) = true) :=
    Side.frame.choose_spec
  have a : b.Sound (couple x y) (twice X Y) := by
    obtain ⟨f,k,u,v⟩ : ∃ f : Files (engineArena e) rig (ixOf Bool),
        couple x y = f.stack ∧ f (toIx Bool false) = x ∧ f (toIx Bool true) = y := by
      transfer [l,r]
      refine ⟨pick x y, rfl,?_,?_⟩ <;> simp [l,r,pick]
    rw [k]
    apply sound_stack
    rintro (_|_)
    · exact u.symm ▸ hx
    · exact v.symm ▸ hy
  refine ⟨a,fun z => ?_⟩
  obtain ⟨g,k,u⟩ : ∃ g : iMat ℂ Bool Bool,
      picture x y z = (couple x y).play g ∧ ☆(g = upper z) := by
    transfer
    exact ⟨_,rfl,rfl⟩
  have m : asMat ℂ Bool Bool g = stroke z := by
    ext i j
    cases i <;> cases j <;> simp [stroke,asMat] <;>
      transfer [l,r,u] <;> simp [l,r,u,upper]
  rw [k, canvas, ← m]
  exact a.play _ (m ▸ stroke_ne z)

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
