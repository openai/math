module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Rig
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Meter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Splice
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Rewind
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
import OAI.NumberTheory.Langlands.DG.Exact

/-!
## Spinning a run
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}

namespace Spindle

open Bench Thread TriCat

variable [GeneralizedBooleanAlgebra M]
variable (d : Spindle K S M)

variable {d} {l : d.Stock} {h w : Win}

omit [Serre.Available] [Wires.ExtensionKit] in
private lemma bolt_sq {C D : Type} [Category C] [Category D]
    (F : D ⥤ C) {X Y A B Z : C} {X' Y' A' B' : D}
    {e : X ≅ B} {e' : X' ≅ B'}
    {f : A ⟶ B} {f' : A' ⟶ B'}
    {s : A ⟶ F.obj A'} {u : B ⟶ F.obj B'}
    {g : X ⟶ Y} {g' : X' ⟶ Y'} {q : Y ⟶ Z} {r : Z ⟶ F.obj Y'}
    (t : f ≫ u = s ≫ F.map f')
    (b : g ≫ q ≫ r = (e.hom ≫ u ≫ F.map e'.inv) ≫ F.map g') :
    (f ≫ e.inv ≫ g) ≫ q ≫ r = s ≫ F.map (f' ≫ e'.inv ≫ g') := by
  rw [Category.assoc, Category.assoc, b,
    Category.assoc, Iso.inv_hom_id_assoc,
    Category.assoc, ← Category.assoc, t]
  simp only [Category.assoc, F.map_comp]

private lemma narrow_target (press : d.Press l) (w) :
    Band (d.price w) (l w).target :=
  ⟨(press.slender w).1 (by norm_num), (d.price w).low_mono (press.slender w).2 (by norm_num)⟩

theorem run (press : d.Press l) (r : d.Rig h w) (lights : d.Lights l h w) :
    Nonempty (d.Clutch l h w) := by
  obtain ⟨k⟩ := r.x
  obtain ⟨y⟩ := r.y
  obtain ⟨_,hs,hl⟩ := lights
  obtain ⟨p,m,c,a,b⟩ := draw (l := l) r
  have ex := (l w).s.tgt.exact
  have sp := splice_cuff r a
  let P : (l w).row ⟶ (l w).row :=
    ⟨(l w).s.src.h.map p, (l w).T.map p, fun z => (atV_nat ((l w).s.cash z) p).symm⟩
  obtain ⟨θ,e⟩ := squeeze hs sp.chain P sp.pq _ (c.cuff.map ex)
    hl (meter ex k r.xr r.steady r.xp h.2 r.le)
    (narrow_target press w)
    ⟨r.shows.high (narrow_target press h).1, r.shows.low (narrow_target press h).2⟩
  refine ⟨⟨r.le,_,_,θ,⟨_,c⟩,?_,b.rewind r.yr (y.into.mono fun _ hi => ⟨_,hi⟩),r.shows⟩⟩
  intro A f hf
  have sq : d.skim w _ _ _ hf ≫ d.trim h w d.box =
      d.trim h w A ≫ (d.widenY h w).h.map (d.skim h _ _ _ hf) :=
    (d.castY h w).naturality _
  exact ⟨_,trim_cuffed r A,
    bolt_sq (d.widenY h w).h (e := (l w).rent) (e' := (l h).rent) sq (e d.Ω)⟩

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
