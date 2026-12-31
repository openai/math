module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Cloth

/-!
# Latch control by hotter ovens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements SG Filter
variable {D : Type} [Finite D]

namespace Epoch
open Cuts

variable {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N]
variable (r : Epoch p N) [VerticalSystem] [TestAPI]

lemma oven_mono (S : Shelf D) {x y : D → ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    r.oven S y ≤ r.oven S x := by
  intro s
  rw [oven, oven, weave_eq, weave_eq]
  refine iSup_mono fun d => State.pull_mono _ ?_
  exact mono_fire _ _ (hy d) (hxy d)

lemma latch (S T : Shelf D) (g : GA (S ⋄₉ T) (S ⋄₉ T))
    (hg : ∀ᶠ s in haze.f, ∀ (w : S.flat s × T.flat s), (g.rep s w).1 = w.1)
    {x y : D → ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    let z := bothClip (r.oven S x) (r.oven T y)
    ∀ᶠ s in haze.f, (z s).pull (g.rep s) = z s := by
  filter_upwards [hg, r.oven_gate g y] with s hg' h
  have eqn : bothClip (r.oven S x) (r.oven T y) s =
      (r.oven S x s).pull Prod.fst ⊔ r.oven (S ⋄₉ T) y s := by
    rw [oven_prod]
    unfold bothClip twin
    rw [← sup_assoc]
    congr 1
    exact (sup_eq_left.mpr (State.pull_mono _ (r.oven_mono S hy hxy s))).symm
  have fst : Prod.fst ∘ g.rep s = Prod.fst := funext hg'
  erw [eqn, State.pull_sup, ← State.pull_comp, fst, h]
  rfl

end Epoch

namespace Belt
open Lab

lemma lock (B : Belt D) (X Y : Lab finiteKit)
    (g : Gate (X.prod Y) (X.prod Y)) (hg : ∀ i j, (g (i,j)).1 = i)
    (e : GA (B.register X ⋄₉ B.register Y) (B.register X ⋄₉ B.register Y))
    (he : e ≫₉ B.mul X Y = B.mul X Y ≫₉ B.gate g) :
    ∀ᶠ s in haze.f, ∀ (w : (B.register X).flat s × (B.register Y).flat s),
    (e.rep s w).1 = w.1 := by
  have h := (e.mark.seq (B.mark_mul X Y)).ae
  rw [he] at h
  filter_upwards [h, ((B.mark_mul X Y).seq (B.mark_gate g)).ae] with s h k w
  apply ((B.plot X).see s).injective
  funext d i
  have wire := (h w).symm.trans (k w)
  have k := B.see_zip X Y s (e.rep s w) d i
  erw [wire, B.see_wire, B.see_zip X Y s w] at k
  exact (congrArg Prod.fst k.symm).trans (hg ..)

end Belt
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
