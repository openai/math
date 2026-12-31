module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Routes

/-!
# Recore and EP movement criteria

We need the horizontal arrows compatible with the Rail. At EP
the square for scans uses reassociation into a sample of bursts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory Filter DG
open scoped _root_.Topology Ac
open LatticeModifications Place Supply Emission Rush

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

set_option backward.isDefEq.lazyProjDelta false

namespace Alps.Rise
variable (x : Rise l y (Σ _ : I, J))

abbrev row (i : I) := x.pre (rowIn J i)

/-- Row entry into burst. -/
abbrev boothIn (i : I) (j : x.cabin.Rows J) : x.Rows := ⟨⟨i,j.1⟩,j.2⟩

abbrev leaf (n : x.Pages m) (i : I) : (x.row i).Pages m :=
  fun j => n (x.boothIn i j)

abbrev foyer (U : UFrame I) (V : UFrame J) :
    (U.bindConst (x.cabin.burst V)).Reindex (x.burst (U.bindConst V)) where
  toFun w := x.boothIn w.1 w.2
  tendsto' := by
    apply tendsto_def.mpr
    intro a h
    exact h

/-- EP burst scan # using exactly the reassociation reindexing. -/
abbrev ushers (hp : m.Polished) (s : g.Shop) (V : UFrame J) (f : Face) (n : x.Pages m) :=
  fun i => (x.row i).theater hp s V f (x.leaf n i)

abbrev burstScan (hp : m.Polished) (s : g.Shop) (U : UFrame I) (V : UFrame J)
    (f : Face) (n : x.Pages m) :
    (x.theater hp s (U.bindConst V) f n).C ⟶
      (Lab.Venue.mix U (x.ushers hp s V f n)).C :=
  (Tyrol.depot B).scan (x.burstYears hp s) (x.foyer U V) f n

end Alps.Rise

namespace Tyrol.Rail

open Alps Alps.Rise Lab.Venue

variable {M : Model t hp s l y} {f : Face} (R : Rail M f)

section Epic

variable (M f) (x : Rise l y (Σ _ : I, J))

abbrev mixEpic (U : UFrame I) (V : UFrame J)
    (r : x.Forms t) (e : Bool) (σ : x.Orbit) (n : x.Pages m) :=
  mixMap U (M.booths f V x r (x.ep e σ)) (x.ushers hp s V f n)
    (fun i => M.epic V (x.row i) f (x.form r (rowIn J i)) e
      (σ ∘ rowIn J i) (x.leaf n i))

end Epic

structure EpicRules : Prop where
  passport {I : Type} {U : UFrame I} {x : Rise l y I} {d : Deck U} {r e σ n} :
    x.Port t f d r → x.PageOK m e d n →
    ((M.pod U x f r).v (x.ep e σ)).Passport (x.theater hp s U f n)
      (.id _) 1 (M.epic U x f r e σ n)
  step {I : Type} {U : UFrame I} {x : Rise l y I} {d d' : Deck U} {r r' e σ n n'} :
    x.Incl t f d r d' r' → x.PageOK m e d n → x.PageOK m e d' n' →
    Theme.Agree (x.deck d) n n' →
    R.hop U x r r' (x.ep e σ) ≫ M.epic U x f r' e σ n' =
      M.epic U x f r e σ n ≫
        (depot B).incl (x.burst U) (x.burstYears hp s) f n n'
  scan {I J : Type} {U : UFrame I} {V : UFrame J} {x : Rise l y (Σ _ : I, J)}
    {d : Deck (U.bindConst V)} {di r e σ n} :
    x.Choir t f d di r → x.PageOK m e d n →
    (∀ᶠ i in U.f, (x.row i).PageOK m e (di i) (x.leaf n i)) →
    R.scan U V x r (x.ep e σ) ≫ mixEpic M f x U V r e σ n =
      M.epic (U.bindConst V) x f r e σ n ≫ x.burstScan hp s U V f n

section Recore

variable (M f) (x : Rise l y (Σ _ : I, J))

abbrev mixRecore (U : UFrame I) (V : UFrame J)
    {k : Cabin} (ρ : k.Reindex x.cabin)
    (r : x.Forms t) (r' : (x.recore k).Forms t)
    (α : x.Reads) (β : (x.recore k).Reads) :=
  mixMap U (M.booths f V x r α) (M.booths f V (x.recore k) r' β)
    (fun i => M.recore V (x.row i) f ρ
      (x.form r (rowIn J i)) ((x.recore k).form r' (rowIn J i))
      (α.pre (rowIn J i)) (β.pre (rowIn J i)))

end Recore

structure RecoreRules : Prop where
  passport {I : Type} {U : UFrame I} {x : Rise l y I}
    {k : Cabin} {ρ : k.Reindex x.cabin} {d : Deck U} {r r' α β} :
    x.Port t f d r → (x.recore k).Port t f d r' → M.paint x ρ r = r' →
    Policy.Recore ρ α β →
    ((M.pod U x f r).v α).Passport ((M.pod U (x.recore k) f r').v β)
      (.id _) 1 (M.recore U x f ρ r r' α β)
  step {I : Type} {U : UFrame I} {x : Rise l y I}
    {k : Cabin} {ρ : k.Reindex x.cabin} {d d' : Deck U} {r r' w w' α β} :
    x.Incl t f d r d' r' → (x.recore k).Incl t f d w d' w' →
    M.paint x ρ r = w → M.paint x ρ r' = w' → Policy.Recore ρ α β →
    R.hop U x r r' α ≫ M.recore U x f ρ r' w' α β =
      M.recore U x f ρ r w α β ≫ R.hop U (x.recore k) w w' β
  scan {I J : Type} {U : UFrame I} {V : UFrame J} {x : Rise l y (Σ _ : I, J)}
    {k : Cabin} {ρ : k.Reindex x.cabin} {d : Deck (U.bindConst V)} {di r r' α β} :
    x.Choir t f d di r → (x.recore k).Choir t f d di r' →
    M.paint x ρ r = r' → Policy.Recore ρ α β →
    R.scan U V x r α ≫ mixRecore M f x U V ρ r r' α β =
      M.recore (U.bindConst V) x f ρ r r' α β ≫ R.scan U V (x.recore k) r' β

structure Valid (n : ℕ) : Prop extends R.RailRules n where
  epic : R.EpicRules
  recore : R.RecoreRules

end Tyrol.Rail
end OAI.NumberTheory.Langlands.ArithmeticShtukas
