module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny

/-!
# Safety kit

Within the system of movements: no ambiguity from paths of returns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
structure Street.Safe {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
    (w : Street g K L) (S : Finset Nat.Primes) : Prop where
  road {s n} {x y : Palette g.clock mainU} {i j f h} :
    (w.G S s).ByRoad w.D (g.district s _) n x y i j f →
    (w.G S s).ByRoad w.D (g.district s _) n x y i j h → f = h
  motion {t : Maker (w.G S (Stage.last g.N_pos))} {z f h} :
    g.Fixes z →
    t.ByMotion w.D (w.traffic S _) z f →
    t.ByMotion w.D (w.traffic S _) z h → f = h

class StreetSafetyKit : Prop where
  safe {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
    {w : Street g K L} {S} :
    w.Sunny → g.S₀ ⊆ S → w.Safe S

end OAI.NumberTheory.Langlands.ArithmeticShtukas
