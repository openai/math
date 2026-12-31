module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Rinse
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Fire
public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Rennet
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Pins
import OAI.NumberTheory.Langlands.DG.SeqUP

/-!
# Crispness of a day on fire
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications Cache DG

open Supply PIT Emission Cuisine Cache.Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {M : Type} [GeneralizedBooleanAlgebra M]

namespace Banco

variable {h : Perch x U F G m} {t : Trolley h M}

open Rees Filter
open Cache.Pane hiding Tint

attribute [local irreducible] tw DGCat.instCategoryObj DGCat.instPreadditiveObj


section

variable {X Y R : DGCat.{0}} [Stable X] [Stable Y] [Stable R]
 {P : Price X.triCat} {Q : Price Y.triCat} {j : Enh R X}
 [RoofLaw]

omit [Serre.Available] in
private lemma crisp_pins {K : DG.Shape} (H : Hearth P j) (q : Q.DirectComplete)
    {B : Enh X (K ⤇ Y) → Prop}
    (sub : ∀ f, B f → Pins P Q f) : Crisp j B :=
  fun a b u v => (H.pres.up _).bijective a b
    ((sub _ u).realizes H.dc q) ((sub _ v).realizes H.dc q)

omit [Serre.Available] in
private lemma crisp_self (H : Hearth P j)
    {B : Enh X X → Prop} (sub : ∀ f, B f → P.MapBounded P f.h) : Crisp j B :=
  fun a b u v => (H.pres.up _).bijective a b
    ((sub _ u).realizes_pres H.dc H.dc) ((sub _ v).realizes_pres H.dc H.dc)

end

private lemma crispy [RoofLaw] (day : Day t) (fire : Fire t) (safe : t.Safe) :
    Crisp h.j (SB h) ∧ Crisp h.j (TB h) := by
  obtain ⟨z,hz,w,hw,_⟩ := safe
  obtain ⟨D,lit⟩ := day.existsLight
  have H := fire.hearth hz
  have qc := (fire.auraY D lit.mint hw).dc
  exact ⟨crisp_pins (B := SB h) H qc (fun _ u => u hz hw),
    crisp_self (B := TB h) H (fun _ u => u hz hz)⟩

lemma burn [RoofLaw] {P : M → Prop}
    (day : ∀ {Ω}, P Ω → Day (cart t Ω))
    (fire : ∀ {Ω}, P Ω → Fire (cart t Ω))
    (safe : ∀ {Ω}, P Ω → (cart t Ω).Safe)
    (cuts : RawCuts P t) :
    RackCuts P t := by
  by_cases e : ∃ Ω, P Ω
  · obtain ⟨_,p⟩ := e
    obtain ⟨s,x⟩ := crispy (day p) (fire p) (safe p)
    exact above cuts s x (fun _ q => (fire q).realizes (safe q))
  · exact ⟨⟨fun m p => (e ⟨m,p⟩).elim⟩, fun _ _ => ⟨fun m p => (e ⟨m,p⟩).elim⟩⟩

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
