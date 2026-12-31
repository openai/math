module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Slide
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Exhibits.Along

/-! Motion of sensors under same-face slider. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
variable {Z : Type}

open Lab Probe _root_.Filter
open scoped Ac

variable {x U c F m} {n : S.Records}
  {wide wide' : Qty → Prop}
  {R : Recipe U (x.lamp m) Z} {R' : Recipe U (x.lamp n) Z} {z : Z}
  {σ : Type} [Fintype σ] {d : σ → ℕ} {st : Stencil σ F}
  {a : Wheel x m d} {b : Wheel x n d} {r r' : ℝ}
  {v : seed x U F m} {X : (x.venue U c F m).C.Obj}
  {u : (showSeed x U c F m).obj v ⟶ X}

variable {f : (program x U F m).seeds.Map (program x U F n).seeds}
  {X' : (x.venue U c F n).C.Obj} {u' : (showSeed x U c F n).obj (f.obj v) ⟶ X'}

theorem slider_climb [CanvasLaw] [CastLaw]
    (snd : Sounds x U c F m wide R z)
    (snd' : Sounds x U c F n wide' R' z)
    (cross : SlideCross F wide R R')
    {L : (x.venue U c F m).C ⟶ (x.venue U c F n).C} {rate : ℝ}
    (showL : ∀ ⦃z⦄, z ∈ F.cone.tube →
      L.Shows ((x.venue U c F m).P.price z) ((x.venue U c F n).P.price z) rate)
    (peg : (showSeed x U c F m).post L.h ≅ (showSeed x U c F n).pre f)
    {cap cap'} (prod : (program x U F m).Production F.cone cap)
    (prod' : (program x U F n).Production F.cone cap')
    (val : a.Valid (program x U F m) st r (.id _))
    (val' : b.Valid (program x U F n) st r' f)
    (sl : Slider (M := x.machine m) (R := (x.machine n).R)
      (program x U F m) (program x U F n) (.id _) f a b)
    (ent : st.route.Enters (orthant σ) F.cone)
    (cov : st.Covers F.cone)
    (hu : Bears x U c F m wide R z v u)
    (hu' : Bears x U c F n wide' R' z (f.obj v) u') :
    Align (L.h.map u) u' (Graph.Rep.isoAt peg v) := by
  have rp := snd.reply (v := v) prod val ent hu
  have rp' := snd'.reply (v := v) prod' val' ent hu'
  obtain ⟨mth,bridge⟩ := slide sl (val.loaded prod.toSetup) rp cross
  have res : (showSeed x U c F m).Resolves (.id _) :=
    ⟨fun i => ⟨i,.refl _,.id _⟩, fun e => e⟩
  exact Exhibits.along (A := x.scene U F m) (F := L)
    rp.ex prod.valid.ready res cov showL rp.high peg rp'.ex rp.far rp'.far mth bridge

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
