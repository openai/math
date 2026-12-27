module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Plain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Depth.Net
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# Maneuvering a depth mark through the mixed rows
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

attribute [local instance] Abelian.hasFiniteBiproducts

open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)

variable {C : Type*} [Category* C] [Abelian C]
variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {A B : Sample p}

/-- The same tape, viewed over a fixed root. -/
private def fixed {a : Subtype p} {J : Finset ι} (t : Tape a J) :
    Tape (p:=Fixed p a.val.root) ⟨a.val,a.property,rfl⟩ J :=
  { t with
    good_piece := fun i s h => ⟨t.good_piece i s h,rfl⟩
    good_overlap := fun i s h => ⟨t.good_overlap i s h,rfl⟩ }

variable [LinearOrder ι]
variable {j : Join A B} {ℓ : ℝ} {bw : ι → ℝ} {u h η l : ℝ}

private lemma art_root (j j' : Join A B) (x) : (j.art x).root = (j'.art x).root := by
  induction x using Join.casesMix with
  | source => rw [j.art_source, j'.art_source]
  | row => rw [j.art_row, j'.art_row]; rfl

namespace Depth.Guarded

variable {T : Depth p C} {a : T.Level A} {b : T.Level B}
  (g : T.Guarded a b j) (R : j.View T.L)

private lemma tie (v) :
    Stitch.Tie (r := (fixed (j.tape v)).rail)
      (T.rootMark (B.stars.obj v).val.root (b.d v))
      ((g.mark R).whisker (Mix.row A.block v).monotone.functor)
      (R.legs v) := by
  intro s Y f
  change (T.net (R.read _) (T.weight a b (Mix.row A.block v s))).Factors f ↔ _
  erw [← T.net_adjust _ _ (j.art_row v s), weight_row]
  exact T.factors (R.onRow v s) (b.d v) f

private lemma row {fee : ℝ → ℝ → ℝ} (m : T.Motion ℓ bw fee)
    (d : Drift ℓ bw u h η l j) (v) (i : ℤ) (hi : i < (A.block \ v.val).card) :
    ((cubeFr _).cochain (Mix.rowDiag (g.mark R).diagram v)).ExactAt i :=
  (m.draft _ _).tape (m.epic _ _) (fixed (j.tape v)) (d.piece v) (d.overlap v) _
    ((g.tie R v).core (R.core v)) i hi

/-- Source projection lift. -/
lemma to_source :
    ∃ f, f ≫ a.arrow = g.arrow R ≫ R.source (-1) ∧
      ∀ ⦃ℓ bw fee⦄, T.Motion ℓ bw fee →
        ∀ ⦃u h η l⦄, Drift ℓ bw u h η l j → Edges f (bnd A B) := by
  let m := (g.mark R).whisker (Mix.sourceMap _ _).functor
  have hom s : MapsTo (R.sourceIso.hom.app s) (m.spot s) (a.mark.spot s) := by
    change MapsTo _ (T.net (R.read _) (T.weight a b (Mix.source _ _ s))) _
    rw [weight_source]
    exact T.pure_hom _ _ (j.art_source s)
  have inv s : MapsTo (R.sourceIso.inv.app s) (a.mark.spot s) (m.spot s) := by
    change MapsTo _ _ (T.net (R.read _) (T.weight a b (Mix.source _ _ s)))
    rw [weight_source]
    exact T.pure_inv _ _ (j.art_source s)
  let e := m.restrictIso a.mark R.sourceIso hom inv
  let θ := (Mix.sourceMap A.block B.block).offset (-1)
  refine ⟨θ.resWith (X:=(g.mark R).diagram) e.hom,?_,?_⟩
  · exact (θ.resWith_naturality (X:=(g.mark R).diagram) (X':=R.diagram) e.hom
      R.sourceIso.hom (g.mark R).arrow a.mark.arrow (fun s => (hom s).restrict_arrow.symm)).symm
  · intro _ _ _ mo _ _ _ _ d
    exact .rows (g.mark R).diagram e (g.row R mo d)

lemma to_target : ∃ f, f ≫ b.arrow = g.arrow R ≫ R.target (-1) := by
  let m := (g.mark R).whisker (Mix.targetMap _ _).functor
  have hom s : MapsTo (R.targetIso.hom.app s) (m.spot s) (b.mark.spot s) := by
    change MapsTo _ (T.net (R.read _) (T.weight a b (Mix.target _ _ s))) _
    rw [weight_target]
    exact T.pure_hom _ _ (j.art_target s)
  let α := m.restrict b.mark R.targetIso.hom hom
  let θ := (Mix.targetMap A.block B.block).offset (-1)
  refine ⟨θ.resWith (X:=(g.mark R).diagram) α,?_⟩
  exact (θ.resWith_naturality (X:=(g.mark R).diagram) (X':=R.diagram) α
    R.targetIso.hom (g.mark R).arrow b.mark.arrow (fun s => (hom s).restrict_arrow.symm)).symm

lemma via_direct {a' b'} {j' : Join A B} (g' : T.Guarded a' b' j')
    (R' : j'.View T.L) (ha : a' ≤ a) (hb : b' ≤ b) (dir : j.Direct j') :
    ∃ f, f ≫ g'.arrow R' = g.arrow R ≫ R.res (-1) R' dir.arrow := by
  let θ := (Mix.inclMap dir.arrow.source.sub dir.arrow.target.sub).offset (-1)
  let m := (g.mark R).whisker θ.functor
  let β := R.compare R' dir.arrow
  have hom x : MapsTo (β.app x) (m.spot x) ((g'.mark R').spot x) :=
    T.direct_same (R.read x) (R'.read x) (dir.arrow.le x) (dir x) (art_root j j' x)
      (T.weight_le ha hb x)
  let α := m.restrict (g'.mark R') β hom
  refine ⟨θ.resWith (X:=(g.mark R).diagram) α,?_⟩
  exact (θ.resWith_naturality (X:=(g.mark R).diagram) (X':=R.diagram) α β
    (g.mark R).arrow (g'.mark R').arrow (fun s => (hom s).restrict_arrow.symm)).symm

lemma kill_roof (roof : T.Guarded ⊤ ⊤ j)
    {Z : Subtype p ⥤ C} (α : T.L ⟶ Z) (zero : ∀ i, (T.J i ⊤).arrow ≫ α.app i = 0)
    (S : j.View Z) :
    roof.arrow R ≫ R.map (-1) S α = 0 := by
  have h : (roof.mark R).arrow ≫ R.change S α = 0 := by
    ext x
    apply T.kill (R.read x) (T.weight ⊤ ⊤ x) α _ (S.read x)
    rw [weight_top]
    exact zero
  let F := ((Mix.cell A.block B.block).offset (-1)).cochainFunctor (C:=C)
  change F.map (roof.mark R).arrow ≫ F.map (R.change S α) = 0
  rw [← F.map_comp, h, F.map_zero]

end Depth.Guarded
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
