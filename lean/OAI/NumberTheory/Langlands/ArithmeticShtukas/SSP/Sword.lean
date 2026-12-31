module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Prize
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Tincture.Dilute
public import OAI.NumberTheory.Langlands.IntegerDb
public import OAI.NumberTheory.Langlands.Probe.PricingAPI

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
# Positive probe comparison certificate

This criterion supplies the PP mass equality. It only asks for a
spelling on W (and not on targets J), and that the sensor arrows
themselves come along the probe functor.
-/

open scoped Ac
open DG Press _root_.CategoryTheory

variable {A B : Ac.{0}} [Tensor A] [Tensor B]

section Recipe

variable {S T : Store.{0}} {X : Stock A S} {Y : Stock B T}

@[instance_reducible] def Gate.recipe (g : Gate X Y) : Recipe X Y where
  obj := g.j.toAF.obj
  map := g.map

@[instance_reducible] def stain (X : Stock A S) : Tincture X (Db X.C) where
  enter := X.realize.seq (Db.embed X.C)

end Recipe

variable [Db.Law] [Probe.PricingAPI]
  {Λ I J : Type} {U : UFrame I} {V : UFrame J} {Ω : Store.{0}}
  {X : Stock A (Depot U Ω)} {Y : Stock B (Depot V Ω)}

/-- A high probe comparison, over active coefficient hearts. -/
structure Sword (g : Gate X Y) (core : Ω.Region) (P : Panel Λ (Shelf Y))
    {ι : Type} [Fintype ι] (d : ι → ℕ) where
  F : Enh (Db X.C) (Db Y.C)
  dilute : (stain X).Dilute (stain Y) g.recipe F
  z : ι → ℂ
  upper : z ∈ Probe.upper
  complete : (Db.price Y.C).Complete
  test : P.C ⥤ (Probe.cat ℚ d (Db Y.C)).Obj
  exact : P.C.Exact (D := (Probe.cat ℚ d (Db Y.C)).triCat) test
  scale : ℝ
  pos : 0 < scale
  mass (x : P.C) : (Probe.price d ⟨_, complete⟩ z).mass (test.obj x) =
    scale * P.price.mass x
  W : (Probe.cat ℚ d (Db X.C)).Obj
  sink : Λ → (Probe.cat ℚ d (Db X.C)).Obj
  u : ∀ l, W ⟶ sink l
  page : Level ι → A
  tag : ((stain X).probed d).Tag W page
  fromW : (F.post _).h.obj W ≅ test.obj (P.C.unpack P.W)
  fromSink (l) : (F.post _).h.obj (sink l) ≅ test.obj (P.C.unpack (P.J l))
  square (l) :
    (F.post _).h.map (u l) ≫ (fromSink l).hom =
      fromW.hom ≫ test.map (P.u l).untri
  spells (f : Λ → Shelf Y) (h : Fixed core f) (l : Λ) :
    let t := (tag.change (dilute.wash d)).carry fromW
    t.Spells t (test.map (P.play (f l)).untri) (fun i => action Y (f l) (g.j (page i)))


class SwordAPI : Prop where
  equalizes [Db.Law] [Probe.PricingAPI]
    {A B : Ac.{0}} [Tensor A] [Tensor B]
    {Λ I J : Type} {U : UFrame I} {V : UFrame J} {Ω : Store.{0}}
    {X : Stock A (Depot U Ω)} {Y : Stock B (Depot V Ω)}
    [X.Sound] [Y.Sound] [Finite Λ]
    {g : Gate X Y} {core : Ω.Region} {P : Panel Λ (Shelf Y)}
    {ι : Type} [Fintype ι] {d : ι → ℕ} (s : Sword g core P d) :
    g.Equalizes core P

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
