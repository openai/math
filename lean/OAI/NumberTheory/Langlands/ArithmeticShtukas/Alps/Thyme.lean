module

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Joint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sponsor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hearth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Juice
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Irrigate
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
public import OAI.NumberTheory.Langlands.Closing

noncomputable section

/-!
# Joint solver from a common turnip
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory DG Cart LatticeModifications PIT Wedge

variable {I J D ι : Type} {M : Machine J} [AddCommGroup D]
variable {eff : D → Prop} {T : Hedge M} {G H : Graph}

/-- Greenery data per plot, with a fixed turnip. -/
structure Plot {C : Type} [SmallCategory C] [Preadditive C]
    (X : (T.grove.seeds eff).Rep C) (rad : Turnip M) : Prop where
  quiet : X.Quiet
  plants (d) : T.grove.Plants (X.row d)
  cooperates (d) : T.grove.Cooperates (X.row d) rad

section

variable {C : I → Type} [∀ i, SmallCategory (C i)] [∀ i, Preadditive (C i)]

private local instance piAdd : Preadditive (∀ i, C i) where
  homGroup P Q := inferInstanceAs (AddCommGroup (∀ i, P i ⟶ Q i))
  add_comp _ _ _ _ _ _ := funext fun _ => Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := funext fun _ => Preadditive.comp_add ..

private local instance evAdd (i : I) : (Pi.eval C i).Additive where
  map_add := rfl

private def union (X : ∀ i, G.Rep (C i)) : G.Rep (∀ i, C i) where
  obj v i := (X i).obj v
  map e i := (X i).map e

variable {rad : Turnip M} {X : ∀ i, (T.grove.seeds eff).Rep (C i)}

private theorem joint_plot (p : ∀ i, Plot (X i) rad) : Plot (union X) rad where
  quiet _ _ := funext fun i => (p i).quiet _ _
  plants d := {
    same x y e := funext fun i => ((p i).plants d).same x y e
    id x e := funext fun i => ((p i).plants d).id x e
    seq x y z e := funext fun i => ((p i).plants d).seq x y z e
    sums x y e := by
      funext i
      change _ = (Pi.eval C i).map (∑ _, _)
      rw [Functor.map_sum]
      exact ((p i).plants d).sums x y e
  }
  cooperates d := {
    unit x e := (isIso_pi_iff _).2 fun i => ((p i).cooperates d).unit x e
    agrees x y e := funext fun i => ((p i).cooperates d).agrees x y e
  }

end

variable {A : Type*} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}

private theorem crops_all {u : H.Map G} {Y : A → Picture G}
    (h : ∀ {I : Type} (p : I → A), Picture.Crops (Y ∘ p) u) :
    Picture.Crops Y u := by
  intro a
  by_contra! fail
  choose p miss using fail
  obtain ⟨b,k⟩ := h p a
  exact (miss b).false (k b).some

attribute [local instance] piAdd evAdd

-- Defeq through Poster.scene
set_option backward.isDefEq.lazyProjDelta false in
theorem varietal [SealLaw]
    (basic : T.Basic) (soil : T.Soil) (rad : Turnip M) {peel : Prop} {g : Guard M}
    (strong : rad.Strong T g peel)
    {X : A → Poster L (T.grove.seeds eff)} (trim : ∀ i, Trim (X i).scene)
    (tiny : ∀ i, (X i).scene.Tiny .direct) (plot : ∀ i, Plot (X i).pic.gen rad) :
    Varietal T peel g X where
  basic := basic
  soil := soil
  trim := trim
  joint {G u} test := by
    have lift {C : Type} [SmallCategory C] [Preadditive C] {Z : (T.grove.seeds eff).Rep C}
        (p : Plot Z rad) : Z.Resolves u :=
      test ⟨basic,soil,p.quiet,p.plants,rad,p.cooperates,strong⟩
    constructor
    · exact fun i => Scene.dense (A := (X i).scene) u (trim i).ready (tiny i) (lift (plot i))
    · apply crops_all
      intro I p
      exact Picture.crops_resolves (X := fun i => (X (p i)).pic)
        (lift (joint_plot fun i => plot (p i))) (Pi.eval _)
        (fun _ => Iso.refl _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

/-!
# Activation of the bare solver
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT Teller Wall
open scoped Ac

-- Defeq at platform.bill
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} [QLinear B.N] {g : Foundry B S}
variable {s : g.Shop} {Flt : Fleet B.rates p}
variable {c : t.DayRights s l y Flt} {μ : Mist l y t}
variable {I : Type} {U : UFrame I} {x : Rise l y I} {f : Face}
variable {d : Deck U} {r : x.Forms t}

variable [SealLaw] [CastLaw] [CanvasLaw]

omit [JacketKit] in
theorem Arena.Radish.varietal
    {D ι : Type} [AddCommGroup D] {a : Arena x t s U f D ι}
    {β : a.Ballot} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι} {G : I → ℝ}
    (h : a.Radish β G) (cl : a.Closing β L) (peel : Prop) :
    Varietal (L := L) (eff := a.vase.head.eff) a.hedge peel (a.rd.guard a.v G)
      (fun ρ => Poster.ofScene ((a.bill β ρ).scene L)) := by
  have basic : a.hedge.Basic := ⟨(cl.basic β).guard,cl.year.scenery.regionSeed⟩
  have soil : a.hedge.Soil := .mk_stocked (cl.basic β).stock cl.year.scenery.rolesSeed.has
  have prod ρ := (cl.polished ρ).toProduction
  obtain ⟨rad,strong,all⟩ := h
  apply Alps.varietal basic soil rad (strong peel)
  · exact fun ρ => ⟨(prod ρ).valid.ready,_,(prod ρ).valid.bench _⟩
  · exact fun ρ => (prod ρ).valid.tiny _
  · intro ρ
    have gt := all _ (a.vase.crew_watch ..) (prod ρ).toSetup
    have co := gt.cop (prod ρ) .direct
    have green := (prod ρ).greenery .direct basic soil co (strong peel)
    exact ⟨green.quiet,green.plants,co⟩

public theorem scent (h : x.Stay t f d r) {H G : I → ℝ}
    (cl : (h.bare c H).Closing (h.bare c H).beta f.cone)
    (rad : (h.bare c H).Radish (h.bare c H).beta G) (peel : Prop) :
    (h.rawD s c.mood.charter).Scented c.amber.valid U f H G peel :=
  rad.varietal cl peel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
