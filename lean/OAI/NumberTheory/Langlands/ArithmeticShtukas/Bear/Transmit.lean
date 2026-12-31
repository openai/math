module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Basic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Peg
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.TideActive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample

/-! Sensor outcomes through air, inclusions and sampling (unary UV). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Cuisine.Tide Filter

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
variable {F : Face}

abbrev antenna (x : Years K S) (U : UFrame I) (c : Seal.Mode) (σ : Bay F) (m : S.Records)
    (r : Recipe U (x.lamp m) (Set Unit)) : Sensor (Arch.W x U c F m) :=
  radio x U c F m σ.Wide r (Arch.vertex x U F m)

structure Broadcasting (p : x.Buttons) (s : ℕ → ℕ)
    (c : Seal.Mode) (σ : Bay F) (m : S.Records)
    (r : Recipe U (x.lamp m) (Set Unit)) : Prop where
  every (v) : Bears x U c F m σ.Wide r Set.univ v (radio x U c F m σ.Wide r v).arrow
  chant (e : Arch.Note x) :
    ∃! f, Arch.chant x U c F m e ≫ (antenna x U c σ m r).arrow =
      (antenna x U c σ m r).arrow ≫ f
  incl {n r' ρ} :
    x.Incl U p s F m n ρ →
    Primed U p s F n → ULit σ n r' →
    RiseCross x F m n σ.Wide r r' →
    ∀ peg : Arch.InclPeg x U c F m n,
      Align (((bareDepot K c).incl U x F m n).h.map (antenna x U c σ m r).arrow)
        (antenna x U c σ n r').arrow peg.iso
  air {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
    {q : y.Buttons} {b : U.Branch V} {k : Shift x b y} {n r' ρ}
    {plug : (k.projector F m n).Plugged} :
    k.Air p q s F m n ρ →
    Primed V q s F n → ULit σ n r' →
    Cross plug σ.Wide r r' →
    ∀ peg : Arch.AirPeg k c F m n,
      Align (((bareDepot K c).emit k F m n).h.map (antenna x U c σ m r).arrow)
        (antenna y V c σ n r').arrow peg.iso
  sample {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
    {π : (W.bind V).Reindex U}
    {r' : ∀ j, Recipe (V j) (rowLamp π x m j) (Set Unit)} :
    x.Choir π p s F m →
    (∀ᶠ j in W.f, Primed (V j) (rowButtons π p j) s F (rowRecords π m j)
      ∧ ULit σ (rowRecords π m j) (r' j)) →
    SampleCross π x F m (fun q qs => σ.Wide q ∧ qs = fun _ => q) r r' →
    ∀ peg : Arch.SamplePeg x π c F m, ∃ B, ∃ v : peg.seat ⟶ B,
      Align (((bareDepot K c).scan x π F m).h.map (antenna x U c σ m r).arrow)
        ((x.repeatBook π F m c).bup.q.h.map v) peg.iso ∧
      (∀ᶠ j in W.f, Align (((x.repeatBook π F m c).bup.eval j).h.map v)
        (antenna _ (V j) c σ (rowRecords π m j) (r' j)).arrow (peg.rowIso j))

theorem Broadcasting.bears {p : x.Buttons} {s : ℕ → ℕ} {c : Seal.Mode} {σ : Bay F} {m : S.Records}
    {r : Recipe U (x.lamp m) (Set Unit)} (h : Broadcasting p s c σ m r) :
    Bears x U c F m σ.Wide r Set.univ (Arch.vertex x U F m) (antenna x U c σ m r).arrow :=
  h.every _

class TransmitLaw : Prop where
  broadcasts {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {c : Seal.Mode} {σ : Bay F} {m : S.Records}
    {r : Recipe U (x.lamp m) (Set Unit)} :
    c.up → Primed U p s F m → σ.Sound → ULit σ m r → Broadcasting p s c σ m r

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
