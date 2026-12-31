module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Glove
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Zero
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Status.Marks

/-! Absolute damage of slips. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

open Timbral Flares Lander Rise Ember Dust
variable {H : Fleet B.rates p}
variable {R : t.DayRights s l y H}


namespace Arena.Chilly

variable (b : a.Chilly R)
include b

lemma ice : Glacial a.old.st a.office.lamp := by
  apply glacial
  intro A μ test v ok
  let r (i) : (t.issuer (x.host i)).Voucher s (a.r i) :=
    ⟨(v i).root,(v i).rest,(v i).fee⟩
  obtain ⟨_,se⟩ := b.pages false
  refine (steamD R b.cover test (b.freeze se) r
    (ok.mono fun _ q => ⟨q.principal,q.rest,q.mint⟩)).congr fun i => ?_
  exact (a.factor_aperture i _ _).symm

lemma neve (k : a.Trail) : Glacial k.edict.st k.office.lamp := by
  apply glacial
  intro A μ test v ok
  let r (i) : (localA R).Voucher s (k.n i) :=
    ⟨(v i).root,(v i).rest,(v i).fee⟩
  obtain ⟨c,test⟩ := test
  have ge : ∀ᶠ i in (x.burst U).f, TestWord f (a.r.tray i.1).kit c (A i) (μ i) := by
    refine test.mono fun i q => ?_
    rw [← b.status.tray_ep (b.ok k.seen) i]
    exact q
  refine (steamA R b.cover ⟨c,ge⟩ (b.freeze k.seen) r
    (ok.mono fun _ q => ⟨q.principal,q.rest,q.mint⟩)).congr' ?_
  filter_upwards [ge,b.status.charge (b.ok k.seen)] with i ok ch
  have fee : k.edict.st.unit μ i = (a.r.scale i.1).unit (μ i) :=
    ch _ (ok.marked.subset.trans ok.valid)
  rw [fee]
  exact (a.factor_aperture i.1 _ _).symm

end Arena.Chilly
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
