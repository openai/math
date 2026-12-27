module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeFr

/-!
# Insertion cubes in the negative-width range

These are bloom cubes where the inserted spokes have mass greater than
the width at their leaf.

* `Sweep.primal`: basic wide cube of any sweep.
* `Negative`: the geometric condition. `Negative/Reveal.lean` proves
  exactness below the top degree and detection in the top degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log

namespace Ribbon

variable {ι : Type} {J : Finset ι}

section
variable (X : Corners J → Ribbon) (f : ι → ℝ)

/-- Activation cube overshooting the widths. -/
structure Negative : Prop extends Bloom X f where
  gap : ∀ i ∈ J, (X (finish J)).width (f i) < ((X (finish J)).star.spoke (f i)).mass

end

variable {C : Context} {X : Corners J → Ribbon} {f : ι → ℝ}

namespace Sweep

variable (h : Sweep X f) (hx : ∀ s, (X s).Valid C)
include h
variable {s t : Corners J}

theorem primal_restrict (e : s ≤ t) : Restrict (X s) (X t) :=
  ⟨(h.trim s t e).le,h.root s t,h.coeff s t,(h.base s t).le⟩

include hx

theorem primal_link (e : s ≤ t) : Link C (X s) (X t) :=
  (h.primal_restrict e).link (hx _) (hx _)

/-- Cube on sections and bands simultaneously. -/
@[instance_reducible] def primal : Subsets J ⥤ Wide (Place ℚ) (Raw C.R.A) where
  obj s := (X s).wide C
  map {s t} _ := res C (X s) (X t)
  map_id s := res_self (hx s)
  map_comp a b := ((h.primal_link hx (leOfHom a)).comp (h.primal_link hx (leOfHom b))).symm

theorem primal_obj (s) : (h.primal hx).obj s = (X s).wide C := rfl

theorem primal_map (e : s ⟶ t) : (h.primal hx).map e = res C (X s) (X t) := rfl

theorem primal_fits (e : s ⟶ t) : ((h.primal hx).map e).Fits 1 :=
  (h.primal_restrict (leOfHom e)).fits (hx _) (hx _)

lemma static : Wide.Static (h.primal hx) :=
  ⟨fun _ _ e => h.primal_fits hx e⟩

end Sweep
end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
