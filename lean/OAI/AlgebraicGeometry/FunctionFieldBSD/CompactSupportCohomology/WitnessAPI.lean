module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Witness

/-!
# Transporting permutation witnesses
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Function

namespace Witness
open OverPoint

variable {U V U' V' U'' V'' : Scheme.{0}}
variable {g : V ⟶ U} {A : AbSh.{1,0} (EtSite U)}
variable {g' : V' ⟶ U'} {A' : AbSh.{1,0} (EtSite U')}
variable {g'' : V'' ⟶ U''} {A'' : AbSh.{1,0} (EtSite U'')}
variable {R R' R'' : Type} [AddCommGroup R] [AddCommGroup R'] [AddCommGroup R'']
variable {w : Witness g A R} {w'' : Witness g'' A'' R''}
variable {i : A.Arrow A'} {j : A'.Arrow A''}
variable {r : V' ⟶ V} {s : V'' ⟶ V'}

theorem Align.comp {w' : Witness g' A' R'} {ψ : R →+ R'} {χ : R' →+ R''}
    (h₂ : w'.Align w'' j s χ) (h₁ : w.Align w' i r ψ) :
    w.Align w'' (j.comp i) (s ≫ r) (χ.comp ψ) := by
  unfold Align at *
  rw [← AbSh.Arrow.comp_assoc, h₂, AbSh.Arrow.comp_assoc, h₁,
    ← AbSh.Arrow.comp_assoc, EtSite.map_comp]
  rfl

theorem Align.of_comp {w' : Witness g' A' R} {χ : R →+ R''}
    (h₁ : w.Align w' i r (.id _)) (hi : i.IsPull)
    (h : w.Align w'' (j.comp i) (s ≫ r) χ)
    (hb : j.base.comp (EtSite.map g'') = (EtSite.map g').comp (EtSite.map s)) :
    w'.Align w'' j s χ := by
  refine hi.cancel ?_ ?_
  · rw [AbSh.Arrow.comp_base, AbSh.Arrow.comp_base, base, base]
    exact hb
  · rw [AbSh.Arrow.comp_assoc, show _ = _ from h,
      AbSh.Arrow.comp_assoc _ w'.ev, show _ = _ from h₁,
      EtSite.map_comp]
    rw [← AbSh.Arrow.comp_assoc]
    rfl

private lemma at_bij {S T : Site} {B : AbSh S} {D : AbSh T}
    (a : B.Arrow D) (ha : a.IsPull) {x y} (h : a.base y = x) :
    Bijective (a.appAt h) := by
  subst x
  exact ha y

private lemma at_congr {S T : Site} {B : AbSh S} {D : AbSh T}
    {a b : B.Arrow D} (e : a = b) {x y} (h : a.base y = x) (h' : b.base y = x)
    (m : B.stalk x) :
    a.appAt h m = b.appAt h' m := by
  subst b
  rfl

private lemma at_comp {S T P : Site} {B : AbSh S} {D : AbSh T} {E : AbSh P}
    (b : D.Arrow E) (a : B.Arrow D) {x y z}
    (hb : b.base z = y) (ha : a.base y = x) (m : B.stalk x) :
    b.appAt hb (a.appAt ha m) =
      (b.comp a).appAt (show (b.comp a).base z = x from (congrArg a.base hb).trans ha) m := by
  subst x y
  rfl

/-- Transport across a cartesian square. -/
theorem exists_pull (w : Witness g A R)
    {f : U' ⟶ U} (sq : IsPullback r g' g f) (i : A.Arrow A')
    (hb : i.base = EtSite.map f) (hi : i.IsPull) :
    ∃ w' : Witness g' A' R, w.Align w' i r (.id _) := by
  let c := AbSh.Arrow.const (EtSite.map r) (.id R)
  obtain ⟨e,he,he'⟩ := i.exists_over hi (EtSite.map g') (c.comp w.ev)
    (by
      rw [AbSh.Arrow.comp_base, base, hb]
      change (EtSite.map g).comp (EtSite.map r) = _
      rw [← EtSite.map_comp, ← EtSite.map_comp, sq.w])

  refine ⟨⟨e,he,fun x => ?_⟩,he'⟩
  have hx : i.base x = x.push f := by rw [hb]; rfl
  apply ((at_bij i hi hx).of_comp_iff _).mp
  let d := Lift.equiv x sq
  apply Eq.mp (congrArg Bijective ?_)
  · exact (d.symm.arrowCongr (Equiv.refl R)).bijective.comp (w.bij (x.push f))
  funext a t
  have hy : e.base t.up = x := by rw [he]; exact t.push_up
  have hz : w.ev.base (d t).up = x.push f := by rw [base]; exact (d t).push_up
  change c.appAt (show c.base t.up = (d t).up by rfl) (w.ev.appAt hz a) =
    e.appAt hy (i.appAt hx a)
  rw [at_comp, at_comp]
  exact at_congr he'.symm _ _ _

/-- The identity-cover witness associated to a trivialization. -/
@[implicit_reducible]
def trivialize (a : A.Hom (AbSh.const (EtSite U) R))
    (ha : ∀ x, Bijective (a.app x)) : Witness (𝟙 _) A R where
  ev := a.arrow
  base := EtSite.map_id.symm
  bij x := by
    let : Unique (x.Lift (𝟙 _)) :=
      { default := ⟨x.hom, Category.comp_id _⟩
        uniq := fun t => Lift.ext (by simpa only [Category.comp_id] using t.fac) }
    apply ((Equiv.funUnique _ R).bijective.of_comp_iff' _).mp
    exact ha x

end Witness
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
