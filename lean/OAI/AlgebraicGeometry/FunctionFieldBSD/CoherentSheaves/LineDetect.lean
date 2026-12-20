module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.UnitDetect
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.NumberTheory.Transcendence.Geo.QC.LineDuality
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.ModSh.Determinant

/-!
# Detection by line generators
-/

open _root_.AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {ι : Type}

/-- Injectivity after restriction, testing by multiplication by each s_j.
For flexibility, permit any family of maps through which multiplication factors. -/
@[expose] public def LineDetect (L : X.Line) (b : ℤ)
    (H : X.Line) (s : ι → X.Raw) (f : Y ⟶ X) (i : ℤ) : Prop :=
  ∀ ⦃M : X.Mod⦄, M.HasBound L b → Subsingleton (M.H i) →
    ∀ ⦃M' : Y.Mod⦄ ⦃u : Map f.map𝒪 M M'⦄, u.IsBC →
      ∀ ⦃D : Y.Line⦄, f.lineMap H = D →
        ∀ ⦃N : Y.Mod⦄ (g : ι → M'.Hom N) (h : N.Hom (M'.twist D)),
          (∀ j y x, h y (g j y x) = (f.rawMap (s j) y • x : M' y)) →
            ∀ z : M'.H i, (∀ j, (g j).H i z = 0) → z = 0

variable [Fintype ι]

private lemma detect_line {M N : X.Mod} {D : X.Line}
    (s : (pi (fun _ : ι => D.toMod)).Sections)
    {i : ℤ} (hi : Function.Injective ((sectionTensor s M).H i))
    (g : ι → M.Hom N) (h : N.Hom (M.twist D))
    (eq : ∀ j y x, h y (g j y x) = ((show X.𝒪 y from s y () j) • x : M y))
    (z : M.H i) (hz : ∀ j, (g j).H i z = 0) :
    z = 0 := by
  let Q := pi (fun _ : ι => D.toMod)
  let e : (Q.tensor M).Equiv (pi fun _ : ι => M.twist D) :=
    (Q.tensorComm M).trans <|
      (M.tensorPi _).trans <|
        Equiv.piCongrRight fun _ => (M.tensorComm _).trans (M.tensorTwist D)
  apply hi
  apply (e.toHom.bijective_H (fun y => (e y).bijective) i).1
  apply (piH _ i).injective
  simp only [map_zero]
  funext j
  have he : (proj _ j).comp (e.toHom.comp (sectionTensor s M)) = h.comp (g j) := by
    ext y x
    exact (eq j y x).symm
  rw [piH_apply, ← AddMonoidHom.comp_apply (e.toHom.H i), ← Hom.comp_H,
      ← AddMonoidHom.comp_apply, ← Hom.comp_H, he, Hom.comp_H,
      AddMonoidHom.comp_apply, hz, map_zero, Pi.zero_apply]

public lemma line_detect_thick {k : Type} [Field k] {d : ℕ} {t : X.Raw}
    {L H : X.Line} {s : ι → X.Raw}
    (h : X.CMPure d) (f : X ⟶ Sp k) [IsProper f] (ha : L.IsAmple)
    (ht : L.Reg t) (hn : ∀ x, IsRegular (t x))
    (hs : ∀ j, H.Reg (s j)) (hu : ∀ x, ∃ j, IsUnit (s j x))
    (b : ℤ) {i : ℤ} (hi : i < d) :
    ∀ᶠ m : ℕ in atTop, LineDetect L b H s (X.thickι t m) i := by
  let P := pi (fun _ : ι => H.toMod)
  let p : P.Sections := (piSections _).symm (fun j => H.sectionOfReg _ (hs j))
  have split x : ∃ l : Module.Dual (X.𝒪 x) (P x), l (p x ()) = 1 := by
    obtain ⟨j,hj⟩ := hu x
    obtain ⟨r,e⟩ := hj.exists_left_inv
    let a : Module.Dual (X.𝒪 x) (P x) := proj _ j x
    let scalar : X.𝒪 x := r
    exact ⟨scalar • a, e⟩
  filter_upwards [detect_thick h f ha ht hn (.pi fun _ => H.vb) p split b hi]
    with m hm M hM hi M' u hv D eq
  subst D
  let g := X.thickι t m
  let v := Map.piMap fun _ : ι => g.map𝒪.mapLine H
  have : v.IsBC := fun x => IsBC.pi fun _ => g.map𝒪.isBC_mapLine H x
  intro N
  exact detect_line (D := g.lineMap H) (v.sections p) (hm hM hi hv this)

end OAI.NumberTheory.Transcendence.ModSh
