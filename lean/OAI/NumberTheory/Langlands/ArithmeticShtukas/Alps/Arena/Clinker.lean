module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Cast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Crimson
public import OAI.NumberTheory.Langlands.Sunken
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Flue.Oxide

/-! Epic endpoint price cut abbreviations. -/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

open Sparks Flue
namespace Arena
variable {A : I → Tokens} {μ : I → Marker}

abbrev dTariff (a : Arena x t s U f D ι) (μ : I → Marker) : Bill U := tariff a.old.st a.office.lamp μ
abbrev Deeds (a : Arena x t s U f D ι) (A : I → Tokens) := Bowls a.office.lamp A

namespace Trail

variable (k : a.Trail)

abbrev aTariff (μ : I → Marker) : Bill (x.cabin.burst U) :=
  tariff k.edict.st k.office.lamp (fun v => μ v.1)

abbrev Titles (A : I → Tokens) := Bowls k.office.lamp (fun v => A v.1)

abbrev shore (i) := (k.twins i).fleet

abbrev Title (i) (A : Tokens) := Sb ((k.shore i).Plain (a.j.level i) (deg A))

def dPrice (H : a.Deeds A) (i) : k.Title i (A i) :=
  (k.shore i).priceD (a.j.level i) _ (H i)

abbrev stack (T : k.Titles A) (i) : (k.shore i).FareA (a.j.level i) (deg (A i)) :=
  fun j => T ⟨i,j⟩

def aPrice (H : k.Titles A) (i) : k.Title i (A i) :=
  (k.shore i).priceA (a.j.level i) _ (k.stack H i)

def Loan (μ : I → Marker) (H : a.Deeds A) (T : k.Titles A) : Prop :=
  (a.dTariff μ).Close (k.dPrice H) (k.aPrice T)

structure Safety (A : I → Tokens) (μ : I → Marker) : Prop where
  echo : (a.dTariff μ).Echo (k.aTariff μ)
  lo : k.Loan μ (fun _ => (⊥)) (fun _ => ⊥) (A := A)
  hi : k.Loan μ (fun _ => (⊤)) (fun _ => ⊤) (A := A)

lemma loan_iff (μ) (H : a.Deeds A) (T : k.Titles A) :
    k.Loan μ H T ↔ a.old.st.Melts a.j.factor μ (k.dPrice H) (k.aPrice T) :=
  ⟨fun c => ⟨c.le.cost.tendsto (fun _ => gap_nonneg ..),
    c.ge.cost.tendsto (fun _ => gap_nonneg ..)⟩,
   fun w => ⟨(a.dTariff μ).cheap w.1,(a.dTariff μ).cheap w.2⟩⟩

lemma safety [VelocityKit.{0}] (h : a.Ground) (p : a.Permafrost)
    (w : a.old.st.Subzero A μ) : k.Safety A μ := by
  refine ⟨?_, (k.loan_iff ..).mpr ((p.frost k).lo w), (k.loan_iff ..).mpr ((p.frost k).hi w)⟩
  obtain ⟨_,w⟩ := w
  exact (h.unit k (w.mono fun _ t => t.marked.subset.trans t.valid)).mono fun _ e => ⟨rfl,e⟩

variable {k}
variable {H K : a.Deeds A} {T S : k.Titles A}

lemma price_fits (k : a.Trail) (h : (a.dTariff μ).Fits H K) :
    (a.dTariff μ).Fits (k.dPrice H) (k.dPrice K) :=
  h.cost.down fun i => (k.shore i).payD _ _ _ _

lemma titles_fit (h : k.Safety A μ) :
    (k.aTariff μ).Fits T S ↔ (a.dTariff μ).Fits (k.aPrice T) (k.aPrice S) :=
  h.echo.cheap fun i => (k.shore i).payA _ _ (k.stack T i) (k.stack S i)

lemma Loan.switch (h : k.Loan μ H T) (e : (a.dTariff μ).Close H K) : k.Loan μ K T :=
  ⟨(k.price_fits e.ge).trans h.le, h.ge.trans (k.price_fits e.le)⟩

lemma Loan.balance (w : k.Safety A μ) (h : k.Loan μ H T) :
    k.Loan μ H S ↔ (k.aTariff μ).Close S T :=
  ⟨fun g => ⟨(titles_fit w).mpr (g.ge.trans h.le), (titles_fit w).mpr (h.ge.trans g.le)⟩,
   fun e => ⟨h.le.trans ((titles_fit w).mp e.ge), ((titles_fit w).mp e.le).trans h.ge⟩⟩

lemma Loan.capital (w : k.Safety A μ) (h : k.Loan μ H T) :
    (k.aTariff μ).Match (fun v => rk (H v.1)) (fun v => rk (T v)) :=
  (w.echo.compare
    (x := fun i => gap (k.dPrice H i) (k.dPrice (A := A) (fun _ => ⊥) i))
    (y := fun i => gap (k.aPrice T i) (k.aPrice (A := A) (fun _ => ⊥) i))
    (fun i => tendsto_const_nhds.congr (fun _ => (k.shore i).cargoD _ _ (H i)))
    (fun i => (k.shore i).cargoA _ _ (k.stack T i))).mpr (Bill.Close.gaps h w.lo)

end Trail
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
