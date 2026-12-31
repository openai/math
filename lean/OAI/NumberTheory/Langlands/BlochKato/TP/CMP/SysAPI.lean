module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys.Extension
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring

/-!
# Interface: extension and omission

This separator is infrastructure used with actual section systems,
independent of the join estimates. See `SoftClosure` for discharge.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function

namespace Sys

/-- Areas of either a single fan, or all tests on a single nonempty face. -/
def Simple (A : Area) : Prop :=
  (∃ D : Fan, A = D.area) ∨ ∃ s : Finset ℕ, s.Nonempty ∧ A = Area.full s

end Sys

class SysAPI : Prop where
  unit_bijective {R : Type} [Ring R] (X : Sys R Area) (xs : X.Sheaf) {h} (hp : 0 < h) (A) :
    Bijective ((X.unit h).app A)
  local_germ {R : Type} [Ring R] (X : Sys R Area) (xs : X.Sheaf) {h} (hp : 0 < h) :
    (X.germ h).Local
  extend_sheaf {R : Type} [Ring R] {h} (G : Germ R h) (l : G.Local) :
    G.extend.Sheaf
  shrinks {R : Type} [Ring R] (X : Sys R Area) (xs : X.Sheaf)
    {h} (hp : 0 < h) (tr : (X.germ h).Trims) :
    X.Shrinks
  ses {R : Type} [Ring R] {X Y Z : Sys R Area} (f : X.Hom Y) (g : Y.Hom Z)
    (xs : X.Sheaf) (ys : Y.Sheaf) (zs : Z.Sheaf) (sx : X.Shrinks)
    {h} (hp : 0 < h)
    (ex : ∀ D : Fan, D.Short h → SES (f.app D.area) (g.app D.area))
    (A) (a : Sys.Simple A) :
    SES (f.app A) (g.app A)
  surj {R : Type} [Ring R] (X : Sys R Area) (xs : X.Sheaf) (sx : X.Shrinks) (D : Fan) :
    Surjective (X.res (Fan.area_le_full (X := D) |>.mpr le_rfl))
  stone {E : Point} (X : Sys E.R Area) (xs : X.Sheaf)
    {h} (hp : 0 < h)
    (fin : ∀ D : Fan, D.Short h → E.Stone (X.val D.area))
    (A) (a : Sys.Simple A) :
    E.Stone (X.val A)
  omission {R : Type} [Ring R] (X : Sys R Area) {b h} (p : X.Palm b h)
    (J : Finset ℕ) (i : ℤ) (hi : i < J.card) :
    Bijective ((X.project (.full ↑J)).H i)

namespace Sys
variable [SysAPI] {R : Type} [Ring R] {X Y : Sys R Area} {h : ℝ}

lemma Hom.promote_germ (f : (X.germ h).Hom (Y.germ h))
    (ys : Y.Sheaf) (hp : 0 < h) :
    f.promote.germ h = f := by
  ext D x
  have z := SysAPI.unit_bijective Y ys hp
  have e (y) :
      (Y.germ h).counit.app D ((Y.unit h).app D.val.area y) = y :=
    Y.res_self y
  change (Y.unit h).symm?.app D.val.area (f.lift.app _ x) = _
  refine (e _).symm.trans ?_
  rw [Hom.symm?_eq _ z, Hom.app_symm]
  exact counit_lift f D x

lemma short_ext (ys : Y.Sheaf) (hp : 0 < h)
    (A) (x y : Y.val A) (hyp : ∀ (D : ShortFan h) (d : D.val.area ≤ A),
      Y.res d x = Y.res d y) :
    x = y :=
  (SysAPI.unit_bijective Y ys hp A).1 (ext_evalShort _ _ _ hyp)

lemma Hom.ext_germ (ys : Y.Sheaf) (hp : 0 < h)
    {f g : X.Hom Y} (e : f.germ h = g.germ h) : f = g := by
  ext A x
  apply short_ext ys hp
  intro D d
  rw [← f.map_res d, ← g.map_res d]
  exact congrArg (fun j ↦ Hom.app j D (X.res d x)) e

lemma Hom.bijective (xs : X.Sheaf) (ys : Y.Sheaf) (hp : 0 < h)
    (f : X.Hom Y) (bij : ∀ D, Bijective ((f.germ h).app D)) (A) :
    Bijective (f.app A) := by
  let g := ((f.germ h).symm bij).promote
  have e := Hom.promote_germ ((f.germ h).symm bij) xs hp
  have f₁ : g.comp f = Hom.id X := by
    apply Hom.ext_germ xs hp
    change (g.germ h).comp (f.germ h) = Hom.id _
    rw [e]
    ext D x
    exact (f.germ h).symm_app bij D x
  have f₂ : f.comp g = Hom.id Y := by
    apply Hom.ext_germ ys hp
    change (f.germ h).comp (g.germ h) = Hom.id _
    rw [e]
    ext D x
    exact (f.germ h).app_symm bij D x
  exact bijective_iff_has_inverse.mpr
    ⟨g.app A, fun x ↦ congrArg (fun j ↦ Hom.app j A x) f₁,
      fun y ↦ congrArg (fun j ↦ Hom.app j A y) f₂⟩

lemma palm_extend (G : Germ R h) (l : G.Local) (t : G.Trims)
    {b} (bp : ∀ i, 0 < b i) (i : G.Inserts b) : G.extend.Palm b h where
  width := bp
  horizon := l.horizon
  sheaf := SysAPI.extend_sheaf G l
  shrinks := SysAPI.shrinks _ (SysAPI.extend_sheaf G l) l.horizon
    (G.counit.trims (counit_bijective G) t)
  inserts := G.counit.inserts (counit_bijective G) i

lemma formal_short {Z : Sys R Area} (f : X.Hom Y) (g : Y.Hom Z)
    (xs : X.Sheaf) (ys : Y.Sheaf) (zs : Z.Sheaf) (sx : X.Shrinks)
    (hp : 0 < h)
    (ex : ∀ D : Fan, D.Short h → SES (f.app D.area) (g.app D.area)) :
    Short f.formal g.formal :=
  cell_total_short (S := (Plan.full Set.univ).scene) f g fun s hs ↦
    SysAPI.ses f g xs ys zs sx hp ex _ (.inr ⟨s,hs.1,rfl⟩)

end Sys

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
