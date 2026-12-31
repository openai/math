module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Rent
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rivet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rivet.Load
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-!
## Running the toll backwards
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

variable {d} {w : Win} {l : d.Reel w}

omit [Serre.Available] [Wires.ExtensionKit] in
private lemma rewind_core {C : Type} [Category C]
    {A B X Y : C} {e : X ≅ B} {q : X ⟶ Y}
    {s : X ⟶ X} {p : B ⟶ B} {t : Y ⟶ Y}
    {f g : A ⟶ B} {n : A ⟶ A}
    (r : s ≫ e.hom = e.hom ≫ p)
    (m : s ≫ q = q ≫ t)
    (a : f ≫ p = n ≫ g) :
    (f ≫ e.inv ≫ q) ≫ t = n ≫ g ≫ e.inv ≫ q := by
  have h : e.inv ≫ s = p ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, r]
    simp
  rw [Category.assoc, Category.assoc, ← m,
    ← Category.assoc e.inv, h, Category.assoc,
    ← Category.assoc f, a, Category.assoc]

lemma Charged.rewind (rv : Rivet (d.pole w))
    (hr : ∀ᶠ i in d.U.f, (d.R.bench i).S.Bank (d.r i))
    {δ m} (h : d.Charged l δ m) (a : d.wr) (f : Arr a d.box) (hf : Supported d.r f) :
    ∃ n hn g hg, Stamp d.R d.U n δ ∧
      l.plate f hf ≫ l.T.map m = d.skim w a a n hn ≫ l.plate g hg := by
  obtain ⟨p,hp,h,e⟩ := h
  obtain ⟨n,g,hn,hg,s,t⟩ := trail hr hf hp h
  have sq := rv.stitch_square d.clear d.sat hf hp hn hg t
  exact ⟨n,hn,g,hg,s,rewind_core e (atV_nat (l.s.cash d.Ω) m) sq⟩

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
