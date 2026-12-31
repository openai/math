module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SysAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Ribbon
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Scale
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Simple areas

Both elementary subdivisions and formal faces admit covers by ribbons
with overlaps given by shrinks. Transport exactness and Stone through both.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Filter Function

lemma scale_ribbon {s} {r : ℕ} (pr : r ∈ s) (k : ℕ) :
    let B n := (Fan.star s r pr (Win.scale (k+n))).area
    Ribbon (Area.full s) B B :=
  Ribbon.tower (fun _ ↦ Fan.area_le_full.mpr (by rfl))
    (Fan.star_scale_cover pr (tendsto_atTop_mono (fun n ↦ Nat.le_add_left n k) tendsto_id))
    (fun _ _ h ↦ Fan.area_mono
      (Fan.star_shrink pr (Win.scale_mono (Nat.add_le_add_left h k))).le)

lemma simple_induction (P : Area → Prop) {h : ℝ} (hp : 0 < h)
    (short : ∀ D : Fan, D.Short h → P D.area)
    (step : ∀ A (B C : ℕ → Fan),
      Ribbon A (fun n ↦ (B n).area) (fun n ↦ (C n).area) →
      (∀ n, (C n).Shrink (B (n+1))) →
      (∀ n, P (B n).area) → (∀ n, P (C n).area) → P A)
    (A) (a : Sys.Simple A) :
    P A := by
  have fan (D : Fan) : P D.area := by
    refine D.cut_induction hp (fun E ↦ P E.area) (fun E _ ↦ short E) ?_
    intro E c _ l r m
    let B := Ribbon.once c.l c.r
    let C := Ribbon.once c.m c.r
    apply step E.area B C
    · have b : (fun n ↦ (B n).area) = Ribbon.once c.l.area c.r.area :=
        funext fun n ↦ by cases n <;> rfl
      have d : (fun n ↦ (C n).area) = Ribbon.once c.m.area c.r.area :=
        funext fun n ↦ by cases n <;> rfl
      rw [b,d]
      exact .pair (Fan.area_mono c.l_le) (Fan.area_mono c.r_le) c.sup.ge
        (Fan.area_mono c.le_l) (Fan.area_mono c.le_r) c.inf.le
    · rintro (_|_)
      · have le : c.w ≤ c.r.win c.i := by
          simpa [Fan.Cut.r,Fan.atLeaf] using c.split.le_r
        simpa [B,C,Ribbon.once,Fan.Cut.m,Fan.Cut.r] using Fan.Shrink.atLeaf le
      · exact .refl c.r
    · rintro (_|_); exact l; exact r
    · rintro (_|_); exact m; exact r
  rcases a with ⟨D,rfl⟩ | ⟨s,⟨r,pr⟩,rfl⟩
  · exact fan _
  · let B n := Fan.star s r pr (Win.scale (0+n))
    exact step _ B B (scale_ribbon pr 0)
      (fun n ↦ Fan.star_shrink pr (Win.scale_mono (Nat.le_succ _)))
      (fun n ↦ fan _) (fun n ↦ fan _)

namespace Sys

variable {R : Type} [Ring R]

public lemma ses {X Y Z : Sys R Area} (f : X.Hom Y) (g : Y.Hom Z)
    (xs : X.Sheaf) (ys : Y.Sheaf) (zs : Z.Sheaf) (sx : X.Shrinks)
    {h} (hp : 0 < h)
    (ex : ∀ D : Fan, D.Short h → SES (f.app D.area) (g.app D.area))
    (A) (a : Simple A) :
    SES (f.app A) (g.app A) :=
  simple_induction _ hp ex (fun _ _ _ r s b c ↦
    r.ses f g xs ys zs b c (fun n ↦ sx (s n))) A a

public lemma surj (X : Sys R Area) (xs : X.Sheaf) (sx : X.Shrinks) (D : Fan) :
    Surjective (X.res (Fan.area_le_full (X := D) |>.mpr le_rfl)) := by
  obtain ⟨k,d⟩ := D.star_scale_expand.exists
  intro x
  obtain ⟨y,rfl⟩ := sx d x
  have r := scale_ribbon D.rooted k
  obtain ⟨z,rfl⟩ := r.surjective_res xs (fun n ↦ sx
    (Fan.star_shrink D.rooted (Win.scale_mono (Nat.le_succ (k+n))))) y
  exact ⟨z, (X.res_res _ _ _).symm⟩

lemma ribbonStone {E : Point} {A B C} (r : Ribbon A B C)
    (X : Sys E.R Area) (xs : X.Sheaf)
    (b : ∀ n, E.Stone (X.val (B n)))
    (c : ∀ n, E.Stone (X.val (C n))) :
    E.Stone (X.val A) := by
  have bs : E.Stone (∀ n, X.val (B n)) := Point.Stone.pi b
  have cs : E.Stone (∀ n, X.val (C n)) := Point.Stone.pi c
  refine bs.sub (E.equivar_linearMap (r.parts X)) (r.injective xs) ?_
  have e : Set.range (r.parts X) = ↑(r.diff X).ker :=
    Set.ext fun y ↦ (r.exact xs y).symm
  rw [e]
  exact Point.Stone.ker bs cs _

public lemma stone {E : Point} (X : Sys E.R Area) (xs : X.Sheaf)
    {h} (hp : 0 < h)
    (fin : ∀ D : Fan, D.Short h → E.Stone (X.val D.area))
    (A) (a : Simple A) :
    E.Stone (X.val A) :=
  simple_induction (fun U ↦ E.Stone (X.val U)) hp fin (fun _ _ _ r _ ↦ ribbonStone r X xs) A a

end Sys
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
