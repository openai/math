module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Trade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.G3
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Micron.ReelSplice

/-!
# Microscopic criterion from traffic laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

namespace Traffic

open Micron

def winder (u : Traffic R G s) : Winder g K s G.script R.script where
  weave b h := (u.weave b h).cable
  flight b h := (u.fly b h).cable

variable {u : Traffic R G s}

namespace Trade

lemma low (t : u.Trade S) : u.winder.Low where
  weave_restage _ _ _ := rfl
  flight_restage _ _ _ := rfl
  works hw := (t.woven _ hw).stable.works
  flip {I U p a m n} hw link := by
    have splice :=
      t.splice (b := .id U) (c := .id U) hw hw.inv Config.Weave.one
        (by
          change g.WindNear s (.id U) (p * p⁻¹) 1
          rw [mul_inv_cancel]
          exact .refl)
    have works := (t.woven (.id U) hw.inv).stable.works
    filter_upwards [splice, works, link, t.tight U] with i sp w l tight
    intro k hk
    have forward := l k hk
    obtain ⟨_, h⟩ := w.lifts k (n.plan i k)
    have e := tight _ _ _ (sp.reel _ _ _ _ forward h)
    exact w.congr e.symm h
  pre {I J U V b p h h' _ _ _ _} hp hh hh' near l l' := by
    have chain := t.splice (b := .id U) (c := b) hp hh hh' near
    have sp : ReelSplice (.id U) (u.winder.weave (.id U) p)
        (u.winder.weave b h) (u.winder.weave b h') :=
      chain.mono fun _ hc => hc.reel
    exact sp.link (c := b) l l'

end Trade
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
