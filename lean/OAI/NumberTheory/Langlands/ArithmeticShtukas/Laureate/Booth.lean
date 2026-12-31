module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Porch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Dock.Title
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Luff
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.BasisProof

/-!
# Booth: retitling for a repriced lamp
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I : Type} {U : UFrame I}
  [Serre.Available.{0}] {x : Brine K S U} {z : Galley.Bow x}
  {F : Face} {L : Layout S}
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
variable {A : Dock z F L}

omit [Serre.Available] [Db.Law] in
lemma safe (i : Zone F) : i.val ∈ (Lab.orthant F).tube :=
  fun j => zero_lt_one.trans_le (i.property j)

abbrev docket (A : Dock z F L) := A.planOf (fun i : Zone F => i.val)

variable [InkLaw] [U.CI] [S.Pulls] [Probe.PricingAPI]

lemma brilliant (o : A.Open) : Bright (docket A) A.batch.obj := by
  intro i j e pos
  obtain ⟨w,he,h,k⟩ := o.slight₂ i.y j.y (half_pos pos)
    (r := fun _ => 1) (fun _ => one_pos)
  refine ⟨⟨w,fun a => (congrFun he a).ge⟩, -(e/2),?_⟩
  rw [show -(e/2)+e=e/2 by ring]
  exact ⟨h i.X,k j.X⟩


variable {T : DGCat.{0}} [Stable T]

structure Booth (A : Dock z F L) (q : Zone F → Price T.triCat) (u : Enh A.D T) : Prop where
  speed : Speed (docket A) q 1 u
  cake : Gateau (docket A) q u
  basis : Basis .direct (docket A) A.batch

lemma booth [SealLaw] [RoofLaw] (o : A.Open) (t : A.Titled)
    {q : Zone F → Price T.triCat} (c : ∀ i, (q i).Complete)
    {u : Enh A.D T} (e : Speed (docket A) q 1 u) : Booth A q u := by
  have b := brilliant o
  have g := t.retitle inferInstance safe (fun i => (c i).direct) (Speed.one.mp e)
    (fun i j => by
      obtain ⟨k,_,x,y⟩ := b i j 1 one_pos
      exact ⟨k,_,x.1,y.2⟩)
  have b' : Bright (docket A) A.batch.diag.sketch.obj := by
    rw [A.batch.sketch_diag]; exact b
  refine ⟨e,⟨_,A.batch.diag,g,b'⟩,?_⟩
  rw [← A.batch.sketch_diag]
  exact basis g b'


omit [S.Pulls] in
lemma glowing {ap : Aperture z F d} {m} (h : ap.Inked A m)
    (i : Zone F) {q} (pos : q ∈ Probe.upper) (e : ap.stencil.route q = i) :
    Pace (docket A i) (x.metal.tariff x.good d q) 1 (ap.lamp A m) := by
  have t := Pace.of_rep_shows ((h.shines pos (e.symm ▸ safe i)).shows x.good)
  rw [e] at t
  exact t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
