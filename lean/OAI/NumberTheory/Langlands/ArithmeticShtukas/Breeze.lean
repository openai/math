module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Oxygen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sunday
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day
import OAI.NumberTheory.Langlands.LatticeModifications.RushWeather

/-! # Oxygen supply -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

variable {Flt : Fleet B.rates p} (c : t.DayRights s l y Flt)

namespace Alps.Rise

lemma Climate.fire {x : Rise l y I} (h : x.Climate U f) (e) :
    x.Fire c.mood.polished s U f e := by
  have a : f.Nonempty := by
    obtain ⟨i,r⟩ := h.unary
    have : f.slots.Nonempty := r ▸ Finset.singleton_nonempty _
    exact Finset.image_nonempty.mp this
  have fair : Rush.Fair (x.band U f) f (x.T e) :=
    ⟨h.good.season e,fun ht => ht.2.mono fun _ j => j.season e⟩
  exact ⟨c.house.sunrise (W := x.raw) a fair (h.spans.mono fun _ i => i.wide),
    a,fun _ h => h⟩

end Alps.Rise

theorem Timbral.DayRights.oxygen [SundayKit] :
    Tyrol.Oxygen t c.mood.polished s l y f where
  fire h := h.fire c
  fuel h _ k := by
    have v := h.of_layout k
    exact (v.sunday c (v.spans.mono fun _ i => i.wide)).can

end OAI.NumberTheory.Langlands.ArithmeticShtukas
